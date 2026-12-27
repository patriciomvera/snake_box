import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 61030076801067) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3440955) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844155546) (lf 12080611380) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972369477)) (node (node (lf 1433735) (lf 140203907735727) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3457387) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371810785588751483038) (lf 125358687682646) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709622509721)) (node (node (lf 87421443301523) (lf 14020088513050138345532) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 15436128358) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3293455) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 1785873) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755211) (lf 61029808136231))) (node (node (node (lf 172037) (lf 68727060930667) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3375433) (lf 125905692598437) (lf 125905692598437)) (node (lf 95509714830349899919622172) (lf 105565599039546) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 119311307415701)) (node (node (lf 1812111379) (lf 132507192074449) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 3408249) (lf 58827831861283) (lf 58827831861283)) (node (lf 869299194305118384) (lf 126458870415456) (lf 869299194305118384) (lf 869299194305118384)) (lf 9150562459341049888920)) (node (node (lf 84628054144109948558278664) (lf 8523817073) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106114751766697) (lf 12080701492) (lf 106114751766697) (lf 106114751766697)) (lf 1646665) (lf 123710025212121)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136297) (lf 17046683665) (lf 66524279136297) (lf 66524279136297)) (lf 15906480325) (lf 66527500755045))) (node (node (node (lf 40134926082057) (lf 132507057873069) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 3473749) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 14631305280) (lf 35738356211759) (lf 35738356211759)) (lf 12617996333166656798742)) (node (node (lf 29139004497941) (lf 811091) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064422562) (lf 3473791) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734143692867) (lf 139653412798566) (lf 46734143692867) (lf 46734143692867)) (lf 68725987057693)) (node (node (lf 6789122479188201341064) (lf 14167666970339222224960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 92484965266054652776169490) (lf 15033491552) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128107668906183) (lf 6913040483)) (node (node (lf 35736342732825) (lf 3211559) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719513) (lf 136349643374616) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 62129453998121))) (node (node (node (lf 1417361) (lf 69826438324327) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 3514795) (lf 1384489) (lf 1384489)) (node (lf 140200686117051) (lf 131954818023496) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882073)) (node (node (lf 7822122132367603810436) (lf 1693419987324829752) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 12482723845) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 1008927826794610844)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 11274616849) (lf 103366442524836) (lf 103366442524836)) (lf 1486230763086635074) (lf 13134550210374361710628)) (node (node (lf 8265006124671624741008) (lf 3375413) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150418326558640242840) (lf 136350717116456) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132506252353743) (lf 136904835899561)))) (node (node (node (node (lf 1204357) (lf 109412288176132714901618730) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3244351) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 109963377180726) (lf 35738222026805) (lf 35738222026805)) (lf 46734814781461)) (node (node (lf 1695919) (lf 140203773485231) (lf 1695919) (lf 1695919)) (node (lf 101716705222793) (lf 3285391) (lf 101716705222793) (lf 101716705222793)) (node (lf 35738356260913) (lf 136353804124246) (lf 35738356260913) (lf 35738356260913)) (lf 136904298930389)) (node (node (lf 118208171548823) (lf 8523604031) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 16643981317) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 12684894365) (lf 3178773) (lf 12684894365) (lf 12684894365)) (node (lf 12819292327) (lf 15301640209) (lf 12819292327) (lf 12819292327)) (lf 7315529805) (lf 13208364209916567142438))) (node (node (node (lf 1220741) (lf 68726792478797) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3539273) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665325) (lf 14631256122) (lf 103916399665325) (lf 103916399665325)) (lf 120960776315028)) (node (node (lf 5570224147) (lf 132507057856689) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (node (lf 869298094524989600) (lf 15033401440) (lf 869298094524989600) (lf 869298094524989600)) (lf 121510733373595)) (node (node (lf 84628054252200188107194376) (lf 8523751489) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7084346957107568115856) (lf 12483354682) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57730333745221) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3178785) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023605) (lf 100065759117336) (lf 66524816023605) (lf 66524816023605)) (lf 5436465227) (lf 62129454243913))) (node (node (node (lf 110512261243017) (lf 132507057823917) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 3408215) (lf 127004935774371) (lf 127004935774371)) (node (lf 34638576148511) (lf 128655746220096) (lf 34638576148511) (lf 34638576148511)) (lf 14430036119)) (node (node (lf 83417800140907063963435012) (lf 2089209) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 1106053) (lf 3288703013) (lf 3288703013)) (node (lf 46734412161093) (lf 139653681234026) (lf 46734412161093) (lf 46734412161093)) (lf 12839492374438441746460)) (node (node (lf 7969822190145161576584) (lf 3195139) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579221) (lf 15436144742) (lf 31339638579221) (lf 31339638579221)) (lf 114912455598217) (lf 7181492323)) (node (node (lf 106113677910173) (lf 3408169) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703145) (lf 100066832859176) (lf 106115288703145) (lf 106115288703145)) (lf 14966972615) (lf 128108608659657))) (node (node (node (lf 1679533) (lf 69826438324271) (lf 1679533) (lf 1679533)) (node (lf 31338833174537) (lf 3457381) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117039) (lf 117661971955796) (lf 140200686117039) (lf 140200686117039)) (lf 66526426865737)) (node (node (lf 1237015) (lf 136904835801273) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 13422862408) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 981871590655615122) (lf 3227913) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 12214255633) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 130307766132901)) (node (node (lf 6644080675) (lf 3506485) (lf 6644080675) (lf 6644080675)) (node (lf 34638576115755) (lf 102266661453876) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353737) (lf 132506789159081)))) (node (node (node (node (lf 1335431) (lf 131407411765419) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3547567) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 123157516910646) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293)) (node (node (lf 270353) (lf 9372026984762097385646) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 3359091) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691389105) (lf 15302606948) (lf 106115691389105) (lf 106115691389105)) (lf 136903762026649)) (node (node (lf 7895918115861830975622) (lf 17114718399) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 17046683653) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 14832607389) (lf 3211543) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 15704342545) (lf 35737953558581) (lf 35737953558581)) (lf 14027432139) (lf 15638257863))) (node (node (node (lf 188423) (lf 62129722662957) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3293515) (lf 1368103) (lf 1368103)) (node (lf 864795044787683500) (lf 128655343566906) (lf 864795044787683500) (lf 864795044787683500)) (lf 1761367)) (node (node (lf 10403094675) (lf 1085498367919587504) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 3391869) (lf 129205167038635) (lf 129205167038635)) (node (lf 5570601027) (lf 131956697071716) (lf 5570601027) (lf 5570601027)) (lf 122060556427418)) (node (node (lf 119307817394327) (lf 8389599297) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 13422878792) (lf 3959857203) (lf 3959857203)) (lf 99135754491495030974873608) (lf 123709890896033)) (node (node (lf 10671579287) (lf 3391779) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023593) (lf 116558433779736) (lf 66524816023593) (lf 66524816023593)) (lf 5302214727) (lf 57731273269289))) (node (node (node (lf 237585) (lf 1067481769849749676) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3539287) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672815) (lf 139650862661696) (lf 69823216672815) (lf 69823216672815)) (lf 48934106603593)) (node (node (lf 99516339626131) (lf 2089191) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 10200743941) (lf 7315365933) (lf 7315365933)) (node (lf 97926090784102505085681668) (lf 16644014200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 121510733455565)) (node (node (lf 32437539397651) (lf 3285391) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 16643981319) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119311039013001) (lf 7181459491)) (node (node (lf 123708011454623) (lf 3244331) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614280873) (lf 116559507521576) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 132506789404841))) (node (node (node (lf 647185) (lf 132507192090855) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866551) (lf 126458065109076) (lf 140200551866551) (lf 140200551866551)) (lf 66526963769369)) (node (node (lf 47830836387863) (lf 8389615675) (lf 47830836387863) (lf 47830836387863)) (node (lf 3154468903) (lf 14362386518) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 12913288357932668928030)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 31339772698647) (lf 12885426193) (lf 31339772698647) (lf 31339772698647)) (lf 120410416439491) (lf 129757943210148)) (node (node (lf 6644129827) (lf 3424567) (lf 6644129827) (lf 6644129827)) (node (lf 94905178115550791936065562) (lf 117659824472116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8855446076609772716176) (lf 8855486620552901755048)))) (node (node (node (node (lf 1597603) (lf 129758144315562) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3195205) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311925) (lf 131953610063926) (lf 68723839311925) (lf 68723839311925)) (lf 12544200348022960848916)) (node (node (lf 1319057) (lf 7584194665) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 3506547) (lf 1400875) (lf 1400875)) (node (lf 106115557171361) (lf 16644784248) (lf 106115557171361) (lf 106115557171361)) (lf 136903761928345)) (node (node (lf 1253401) (lf 8523849849) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 10200743943) (lf 132503030849709) (lf 132503030849709)) (lf 8486430125394151096454) (lf 6510338141)) (node (node (lf 2214846487) (lf 3408153) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558569) (lf 16643981329) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 15503777959))) (node (node (node (lf 1237127) (lf 110016382146554406048989228) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 3342673) (lf 56628003282983) (lf 56628003282983)) (node (lf 864795044384964764) (lf 139650460008506) (lf 864795044384964764) (lf 864795044384964764)) (lf 47834326425623)) (node (node (lf 29138736029715) (lf 1085497268139327664) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 3359103) (lf 129205167022243) (lf 129205167022243)) (node (lf 13624713411) (lf 128658296356966) (lf 13624713411) (lf 13624713411)) (lf 1810525)) (node (node (lf 101715094446217) (lf 8121098337) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405347) (lf 14362402902) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 1013431976714764448)) (node (node (lf 14966579351) (lf 3260709) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 125354526933016) (lf 106115288719541) (lf 106115288719541)) (lf 7449862223) (lf 66527500738601))) (node (node (node (lf 368669) (lf 69826572574827) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 3318163) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96114251527134608588390430) (lf 123158724870216) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 66526963769431)) (node (node (lf 117108525703317) (lf 1892535) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 12080021509) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 1008927827197329612)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 17046683655) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 123708011454617) (lf 3244337) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184537) (lf 125355600674856) (lf 136902151184537) (lf 136902151184537)) (lf 114912858317001) (lf 136905372803301))) (node (node (node (lf 1302673) (lf 140203907735783) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678565896) (lf 3539303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551833759) (lf 14228095060) (lf 140200551833759) (lf 140200551833759)) (lf 136903762043093)) (node (node (lf 47832447049751) (lf 8389501021) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 15033475168) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 6241361941) (lf 3162383) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947558) (lf 14227767313) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053955576194228418) (lf 1892455)) (node (node (lf 11476983971) (lf 3178809) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 126455917625396) (lf 103916399583387) (lf 103916399583387)) (lf 5839151171) (lf 1925227))))) (node (node (node (node (node (lf 548883) (lf 109412288176133265261609034) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 3522875) (lf 29140078338083) (lf 29140078338083)) (node (lf 103366643761306) (lf 139650057355316) (lf 103366643761306) (lf 103366643761306)) (lf 48933972369429)) (node (node (lf 1695879) (lf 131407411994831) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 3539307) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588483047582) (lf 126458199326806) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 136903762043081)) (node (node (lf 100615582834835) (lf 2089087) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 15704563818) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 140202833862815)) (node (node (lf 12684861595) (lf 3326223) (lf 12684861595) (lf 12684861595)) (node (lf 12819308727) (lf 1786001) (lf 12819308727) (lf 12819308727)) (lf 7315497035) (lf 13208364209916567371846))) (node (node (node (lf 303109) (lf 68726792478821) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3408201) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187765) (lf 109963645616186) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253)) (node (node (lf 3422724115) (lf 132507192074417) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 3449251) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 869299194305118368) (lf 128657893703776) (lf 869299194305118368) (lf 869299194305118368)) (lf 9150593986187843141784)) (node (node (lf 84628054252200188107210772) (lf 8523817057) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030833321) (lf 12214255623) (lf 132503030833321) (lf 132503030833321)) (lf 48933166964805) (lf 123710025212113)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136281) (lf 17046839422) (lf 66524279136281) (lf 66524279136281)) (lf 15906611405) (lf 57731273498697))) (node (node (node (lf 79790579942186610048679940) (lf 130307900350669) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 3490133) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 123158187999296) (lf 35738356211743) (lf 35738356211743)) (lf 12617996332616565440534)) (node (node (lf 46731190542357) (lf 811059) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 3178881) (lf 1417261) (lf 1417261)) (node (lf 55530236715075) (lf 131957099724906) (lf 55530236715075) (lf 55530236715075)) (lf 68725718556749)) (node (node (lf 7969714099905612644488) (lf 14167666968140198969408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 15301640199) (lf 1482805) (lf 1482805)) (lf 119310502125705) (lf 7181475939)) (node (node (lf 53330676293657) (lf 3227943) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184567) (lf 10201563160) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 66527500509225))) (node (node (node (lf 1679505) (lf 61030076833871) (lf 1679505) (lf 1679505)) (node (lf 31338833174565) (lf 3375461) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691372719) (lf 136352864600136) (lf 106115691372719) (lf 106115691372719)) (lf 53332287332425)) (node (node (lf 7822230218758660702340) (lf 16712016089) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906218149) (lf 12483338298) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1826911)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 11275477032) (lf 103366442524820) (lf 103366442524820)) (lf 1486246156383649867) (lf 13134568224772871192612)) (node (node (lf 1335331) (lf 3391797) (lf 1335331) (lf 1335331)) (node (lf 9150449853405433495704) (lf 11275305000) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 123709085556937) (lf 128108474212521)))) (node (node (node (node (lf 1335429) (lf 131407546245323) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3277119) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311931) (lf 116560447045686) (lf 68723839311931) (lf 68723839311931)) (lf 51133264076869)) (node (node (lf 927837191354318982) (lf 9372026984762366017742) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289417) (lf 3309935) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356162593) (lf 14362312790) (lf 35738356162593) (lf 35738356162593)) (lf 123709622493337)) (node (node (lf 118209782161559) (lf 69826438225983) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 16644087928) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 14832378013) (lf 3195157) (lf 14832378013) (lf 14832378013)) (node (lf 12282290327) (lf 15302008932) (lf 12282290327) (lf 12282290327)) (lf 6241755205) (lf 13208364209366475784230))) (node (node (node (lf 1351813) (lf 68726792478765) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3162443) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665309) (lf 123157785346106) (lf 103916399665309) (lf 103916399665309)) (lf 118761551593620)) (node (node (lf 5570256915) (lf 132507057660081) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (node (lf 1597507) (lf 139653010145376) (lf 1597507) (lf 1597507)) (lf 122610245001371)) (node (node (lf 88520954929301) (lf 8523620417) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 12885426183) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57729259970569) (lf 123710025113761)) (node (node (lf 10805829783) (lf 3211553) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 102264782405656) (lf 31339638497305) (lf 31339638497305)) (lf 5436465223) (lf 62129454243881))) (node (node (node (lf 6198790635083801870468) (lf 1080994218402152652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3424599) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705591) (lf 131954281152576) (lf 69823216705591) (lf 69823216705591)) (lf 999917878962077846)) (node (node (lf 83418980732527781374738436) (lf 2040039) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094042157) (lf 1187845) (lf 4094042157) (lf 4094042157)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (lf 123709890978005)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 15704580202) (lf 33538661834773) (lf 33538661834773)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 123705863954589) (lf 3457321) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288703129) (lf 102265856147496) (lf 106115288703129) (lf 106115288703129)) (lf 16040714439) (lf 128108608659625))) (node (node (node (lf 918828892453732484) (lf 69826438291535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727112241161) (lf 3506533) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117023) (lf 14631469140) (lf 140200686117023) (lf 140200686117023)) (lf 48933972287513)) (node (node (lf 30238247673875) (lf 136904768684216) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 14227767301) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 69825364418639)) (node (node (lf 1286173) (lf 3326217) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 12215001142) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3522869) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124558541550665770) (lf 105565196386356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8265082710607389065360) (lf 136904835670185)))) (node (node (node (node (lf 1597575) (lf 130857723322570) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3457347) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860077) (lf 125356540198966) (lf 68723570860077) (lf 68723570860077)) (lf 12544200349672429731908)) (node (node (lf 401425) (lf 9372022478413690945710) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 3391859) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691389089) (lf 15436824678) (lf 106115691389089) (lf 106115691389089)) (lf 136904298930377)) (node (node (lf 7896026202252887867526) (lf 17114587327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737416605737) (lf 17046741118) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 8117414157133615939732) (lf 3227927) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 15704662122) (lf 31339772813353) (lf 31339772813353)) (lf 13758980293) (lf 15638257831))) (node (node (node (lf 319495) (lf 68727060930605) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 3342667) (lf 30239321546787) (lf 30239321546787)) (node (lf 864795044787683484) (lf 131953878499386) (lf 864795044787683484) (lf 864795044787683484)) (lf 52232775721031)) (node (node (lf 10403111059) (lf 8892402629997261095088) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 3416479) (lf 102816082649251) (lf 102816082649251)) (node (lf 6644342851) (lf 136354743648356) (lf 6644342851) (lf 6644342851)) (lf 999920078253801626)) (node (node (lf 88520954912905) (lf 8389533793) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 14227767303) (lf 3557187619) (lf 3557187619)) (lf 99135754527523827993837576) (lf 123709622460577)) (node (node (lf 12819095707) (lf 3178789) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023577) (lf 117657945423896) (lf 66524816023577) (lf 66524816023577)) (lf 6375989323) (lf 66528037642341))) (node (node (node (lf 368657) (lf 1080994217999302828) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3277149) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672799) (lf 116561655005256) (lf 69823216672799) (lf 69823216672799)) (lf 66526426882133)) (node (node (lf 117108525670547) (lf 2089175) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 10201636888) (lf 11879686315) (lf 11879686315)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 121510733455517)) (node (node (lf 32437673615379) (lf 3293443) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363464596172608782356) (lf 16644104312) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 106113677893785) (lf 3309867) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614280857) (lf 117659019165736) (lf 136901614280857) (lf 136901614280857)) (lf 53331750412361) (lf 136904835915977))) (node (node (node (lf 385055) (lf 140203907735787) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 3424615) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551866543) (lf 128657088397396) (lf 140200551866543) (lf 140200551866543)) (lf 66526426767385)) (node (node (lf 47832447000599) (lf 8523833451) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243499) (lf 1785861) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 123710025195735)) (node (node (lf 4093911069) (lf 3260685) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 12886089792) (lf 34638307680279) (lf 34638307680279)) (lf 129207314800843) (lf 127558718357668)) (node (node (lf 87650737709102135901454371) (lf 3473719) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178124557991190806554) (lf 14631206964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5839167571) (lf 9150634525732254580904)))) (node (node (node (node (lf 873787397950718084) (lf 130857655943338) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3342661) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810925) (lf 136351656640566) (lf 68723570810925) (lf 68723570810925)) (lf 12544200349672429617172)) (node (node (lf 1450129) (lf 132507192107241) (lf 1450129) (lf 1450129)) (node (lf 58827026571307) (lf 3539315) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115557105825) (lf 1785980) (lf 106115557105825) (lf 106115557105825)) (lf 9150593986187843240136)) (node (node (lf 13745439023113) (lf 8523849841) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 10201653272) (lf 106114751783081) (lf 106114751783081)) (lf 8486466154191170060422) (lf 6510321745)) (node (node (lf 4228128799) (lf 3424537) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558553) (lf 16644186232) (lf 35737953558553) (lf 35737953558553)) (lf 14832771277) (lf 1071984270166769830))) (node (node (node (lf 1368199) (lf 110016824881924623630434348) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 3375445) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (lf 12617996333166656897094)) (node (node (lf 46730922074131) (lf 1007715) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 3383707) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13624729795) (lf 131956831289446) (lf 13624729795) (lf 13624729795)) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 8121098305) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691405331) (lf 1785863) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 1013431976714698912)) (node (node (lf 14966841503) (lf 3309861) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 126454038577176) (lf 101717107974313) (lf 101717107974313)) (lf 14027448523) (lf 57731139051561))) (node (node (node (lf 630829) (lf 69826572574823) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 3342687) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 125357748158536) (lf 106115691405495) (lf 106115691405495)) (lf 53332287348761)) (node (node (lf 117110136316053) (lf 1761463) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 12080685108) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 8265136760400524181660)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 17046757502) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 7084274890716363292816) (lf 3309873) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614182553) (lf 126455112319016) (lf 136901614182553) (lf 136901614182553)) (lf 132505178595533) (lf 132506789388489))) (node (node (node (lf 1433745) (lf 132507192058063) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 3359083) (lf 97318121824421) (lf 97318121824421)) (node (lf 7084410014100092207262) (lf 139652204838996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 119311441764505)) (node (node (lf 84022336846697872777953286) (lf 8389500989) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 15301640197) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 6241624093) (lf 3211535) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947542) (lf 14228267092) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053962173398221003) (lf 57731273252903)) (node (node (lf 93469629776035) (lf 3211577) (lf 93469629776035) (lf 93469629776035)) (node (lf 105015911211163) (lf 128654940913716) (lf 105015911211163) (lf 105015911211163)) (lf 5839151123) (lf 61030211084331))))) (node (node (node (node (node (lf 548899) (lf 109412288176133265261609002) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3178813) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466155389082) (lf 102266795671606) (lf 104466155389082) (lf 104466155389082)) (lf 51132995625029)) (node (node (lf 1433759) (lf 131407411994799) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 3178861) (lf 101716705222821) (lf 101716705222821)) (node (lf 9371806279240076607646) (lf 128657222615126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311441666201)) (node (node (lf 118207768879251) (lf 8523735135) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 16107044869) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 14832345243) (lf 3490067) (lf 14832345243) (lf 14832345243)) (node (lf 12416639127) (lf 15033171985) (lf 12416639127) (lf 12416639127)) (lf 5436448837) (lf 13208364209916567371814))) (node (node (node (lf 565253) (lf 59930565189709) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3457353) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187757) (lf 116560715481146) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315076)) (node (node (lf 5570207763) (lf 132507191877809) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 3473785) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 869299194305052832) (lf 131956428636256) (lf 869299194305052832) (lf 869299194305052832)) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 8523817025) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607917) (lf 12214919222) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 123710025212065)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 92369177608216) (lf 35737953542185) (lf 35737953542185)) (lf 8707854109071898132676) (lf 57731273498665))) (node (node (node (lf 79791760533807327459983364) (lf 130307900350637) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 3539285) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956087) (lf 125357211287616) (lf 69823350956087) (lf 69823350956087)) (lf 14967054551)) (node (node (lf 46732801155093) (lf 679987) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 3211649) (lf 3020251173) (lf 3020251173)) (node (lf 55530505150531) (lf 136355146301546) (lf 55530505150531) (lf 55530505150531)) (lf 68725718556701)) (node (node (lf 7969822190145161576596) (lf 3162371) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286643) (lf 15301927012) (lf 33538930286643) (lf 33538930286643)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 87045020344130017658339344) (lf 3309863) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101717107875993) (lf 139648178307096) (lf 101717107875993) (lf 101717107875993)) (lf 14966972619) (lf 132506789404901))) (node (node (node (lf 1417373) (lf 61030076833839) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 3391845) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691372703) (lf 13422788680) (lf 106115691372703) (lf 106115691372703)) (lf 66526963769429)) (node (node (lf 7822230220957683957892) (lf 16712016057) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 12885426181) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 120409073868947) (lf 3178761) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 12080021521) (lf 101167217803412) (lf 101167217803412)) (lf 113813212455107) (lf 13134568226422339960868)) (node (node (lf 2617548835) (lf 3424565) (lf 2617548835) (lf 2617548835)) (node (lf 1531963) (lf 139649252048936) (lf 1531963) (lf 1531963)) (lf 132505178579145) (lf 136905372803273)))) (node (node (node (node (lf 1597573) (lf 131407546245291) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3309887) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (lf 51133264076821)) (node (node (lf 1187857) (lf 9372026984762366017710) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 3342703) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421881) (lf 139652339056726) (lf 106115691421881) (lf 106115691421881)) (lf 136903762026697)) (node (node (lf 118209782210711) (lf 14093884496544365527102) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 1015813) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 15435874321) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497029) (lf 16040927463))) (node (node (node (lf 1613957) (lf 68727060930661) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3195211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138605) (lf 125356808634426) (lf 106115557138605) (lf 106115557138605)) (lf 120960574849172)) (node (node (lf 82814444134824463330082835) (lf 132506789224625) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102815948431523) (lf 3219847) (lf 102815948431523) (lf 102815948431523)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (lf 122060556427466)) (node (node (lf 101715094462613) (lf 8389599345) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 12886007872) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754527527676485877828) (lf 123709890961617)) (node (node (lf 12819112095) (lf 3244321) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 105563317338136) (lf 66524279119913) (lf 66524279119913)) (lf 6376005711) (lf 66527500755017))) (node (node (node (lf 7379382255801213173892) (lf 1080994218402152620) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3473751) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705583) (lf 136352327729216) (lf 69823216705583) (lf 69823216705583)) (lf 1777753)) (node (node (lf 99516071190675) (lf 2040023) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 1089553) (lf 4094009381) (lf 4094009381)) (node (lf 55531042054213) (lf 16107143280) (lf 55531042054213) (lf 55531042054213)) (lf 123709890977997)) (node (node (lf 1269787) (lf 3227907) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 16107044871) (lf 29140480991253) (lf 29140480991253)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 106113677910169) (lf 3522857) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184565) (lf 105564391079976) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 136905372803303))) (node (node (node (lf 253969) (lf 69826438291503) (lf 253969) (lf 253969)) (node (lf 31338833158153) (lf 3539301) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015911309487) (lf 123159530176596) (lf 105015911309487) (lf 105015911309487)) (lf 66526426865689)) (node (node (lf 47830433718291) (lf 8523849851) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228259887) (lf 14228168788) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 69825364418591)) (node (node (lf 2214830107) (lf 3178765) (lf 2214830107) (lf 2214830107)) (node (lf 31339772796951) (lf 12482723857) (lf 31339772796951) (lf 31339772796951)) (lf 129206375243971) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3359031) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550665754) (lf 109963242962996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8855378520966094717072) (lf 9150666052579048063176)))) (node (node (node (node (lf 1335443) (lf 130857723322538) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3490115) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 126456051843126) (lf 68723570860061) (lf 68723570860061)) (lf 12544200349672429731860)) (node (node (lf 663569) (lf 1974385) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 3424627) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115691323553) (lf 15705260138) (lf 106115691323553) (lf 106115691323553)) (lf 123709622395033)) (node (node (lf 7896026205551489900678) (lf 140203773386943) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494649641645491191824) (lf 1187847) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 1302559) (lf 3277079) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 16107044881) (lf 31339772813337) (lf 31339772813337)) (lf 14832738507) (lf 128108608413863))) (node (node (node (lf 581639) (lf 68726792429645) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 3178833) (lf 56627600613411) (lf 56627600613411)) (node (lf 864795044787617948) (lf 136351925076026) (lf 864795044787617948) (lf 864795044787617948)) (lf 48934106488855)) (node (node (lf 84672462880915) (lf 1085498367919390896) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361715875) (lf 3441021) (lf 129204361715875) (lf 129204361715875)) (node (lf 97322144410151951708749891) (lf 15301836900) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 120960977551514)) (node (node (lf 101715631349909) (lf 8389533761) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 14228185172) (lf 3557187603) (lf 3557187603)) (lf 99135754527527676485877768) (lf 1013431976714764496)) (node (node (lf 14966579355) (lf 3195173) (lf 14966579355) (lf 14966579355)) (node (lf 66524279021593) (lf 14630977560) (lf 66524279021593) (lf 66524279021593)) (lf 6375989319) (lf 62129454227497))) (node (node (node (lf 630801) (lf 1957999) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3244383) (lf 127005875298467) (lf 127005875298467)) (node (lf 96111964126363120197550110) (lf 117661166649416) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 48934106603545)) (node (node (lf 117110136283283) (lf 2089143) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 11274616837) (lf 11611234469) (lf 11611234469)) (node (lf 97926681115943859833552900) (lf 17046683772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 123709890928845)) (node (node (lf 1270031589472165906) (lf 3326211) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363446580124630417428) (lf 1015815) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 123705863938201) (lf 3178801) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288604825) (lf 14631108648) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 136904835915945))) (node (node (node (lf 647199) (lf 132507192090831) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 3457383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866527) (lf 131955623329876) (lf 140200551866527) (lf 140200551866527)) (lf 123709622509781)) (node (node (lf 47830836371475) (lf 8523833403) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243495) (lf 1785989) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 123710025195727)) (node (node (lf 6241394717) (lf 3293453) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 13422362641) (lf 30239992635415) (lf 30239992635415)) (lf 129207314768067) (lf 129757741613220)) (node (node (lf 11208532131) (lf 3506487) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559979) (lf 123157382692916) (lf 105016045559979) (lf 105016045559979)) (lf 5704933443) (lf 9150666052579047833768)))) (node (node (node (node (lf 1089541) (lf 1941613) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3162439) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810909) (lf 12214829110) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237829)) (node (node (lf 1712273) (lf 132507192107217) (lf 1712273) (lf 1712273)) (node (lf 58827831877675) (lf 3252619) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115288670369) (lf 17047437438) (lf 106115288670369) (lf 106115288670369)) (lf 8265118743802991411352)) (node (node (lf 31337759301653) (lf 8523849825) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 11275395112) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489772093574) (lf 53332555735073)) (node (node (lf 6375612447) (lf 3490073) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023607) (lf 1015825) (lf 66524816023607) (lf 66524816023607)) (lf 15906513101) (lf 1908841))) (node (node (node (lf 1630343) (lf 132507057873125) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 3391829) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244535) (lf 116561118134336) (lf 35738356244535) (lf 35738356244535)) (lf 12617996333166656897046)) (node (node (lf 46731190509587) (lf 1007699) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053937981860438178) (lf 3408255) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 111063963566275) (lf 136354877866086) (lf 111063963566275) (lf 111063963566275)) (lf 68725987057749)) (node (node (lf 101715631349897) (lf 8120967233) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840803) (lf 1785991) (lf 3959840803) (lf 3959840803)) (lf 119311039013063) (lf 1013431976446263456)) (node (node (lf 8191210140627843104918) (lf 3326245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107974297) (lf 128653061865496) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 66528037642313))) (node (node (node (lf 9887797121271134814212) (lf 62129856897103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 3408225) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691405487) (lf 126457259802696) (lf 106115691405487) (lf 106115691405487)) (lf 66526426882121)) (node (node (lf 117110136348821) (lf 1144050660230742198) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 12214255621) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 1008927827197329564)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 10200743953) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443753096) (lf 13134568226422340206660)) (node (node (lf 8264866511433774596240) (lf 3195187) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7084382990303170461848) (lf 128654135607336) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573321) (lf 132506789388457))) (node (node (node (lf 1695889) (lf 132507192058031) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751548590) (lf 14631485526) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 123709622509769)) (node (node (lf 84023517438318590189256710) (lf 8389369917) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 15301910628) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 85837127663781805736280084) (lf 3244303) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437233557518980268054) (lf 14362001425) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1679437) (lf 61029808365607)) (node (node (lf 1351717) (lf 3359035) (lf 1351717) (lf 1351717)) (node (lf 104466222637226) (lf 131953475846196) (lf 104466222637226) (lf 104466222637226)) (lf 1744981) (lf 59930565173291))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109412288167125515646877738) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3277117) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (lf 51132995624981)) (node (node (lf 1695903) (lf 140203773485263) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 3342701) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581121) (lf 131955757547606) (lf 1581121) (lf 1581121)) (lf 123709622493385)) (node (node (lf 100615985504407) (lf 8523735103) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 16107217008) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 10805813397) (lf 3522835) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 15033573472) (lf 105015642742935) (lf 105015642742935)) (lf 6241787981) (lf 13208337187768711561254))) (node (node (node (lf 1122437) (lf 59930565189677) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3490121) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187741) (lf 117660227125306) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573102740)) (node (node (lf 1812127763) (lf 132507057856721) (lf 1812127763) (lf 1812127763)) (node (lf 96218878664867) (lf 3506553) (lf 96218878664867) (lf 96218878664867)) (node (lf 869299194036617376) (lf 136354475212896) (lf 869299194036617376) (lf 869299194036617376)) (lf 122610379350171)) (node (node (lf 84628054252200188107210760) (lf 8523751521) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 12482723847) (lf 132504104607913) (lf 132504104607913)) (lf 48933166964745) (lf 123710025179345)) (node (node (lf 6375858207) (lf 3440925) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 98966247473176) (lf 35737953542169) (lf 35737953542169)) (lf 1695823) (lf 66528037642343))) (node (node (node (lf 79791760605864921497911300) (lf 132507057823949) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 3359063) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148527) (lf 126456722931776) (lf 34638576148527) (lf 34638576148527)) (lf 14564384919)) (node (node (lf 46732801187861) (lf 1666398938913718322) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009387) (lf 1089543) (lf 4094009387) (lf 4094009387)) (node (lf 55531042021443) (lf 15704490090) (lf 55531042021443) (lf 55531042021443)) (lf 12839366271999003951132)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579237) (lf 15435874311) (lf 31339638579237) (lf 31339638579237)) (lf 128107132035269) (lf 6778806307)) (node (node (lf 87046201075363972919820304) (lf 3375401) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614297241) (lf 98967321215016) (lf 136901614297241) (lf 136901614297241)) (lf 16040714443) (lf 136904835916005))) (node (node (node (lf 1679517) (lf 69826438324303) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 3424613) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117047) (lf 139651399532616) (lf 140200686117047) (lf 140200686117047)) (lf 53332287332377)) (node (node (lf 7822230220957885309060) (lf 16711884985) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8707709976289488486564) (lf 12885991488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 837756402579759250) (lf 3211529) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 12080783412) (lf 103366241058964) (lf 103366241058964)) (lf 120410416455883) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3473717) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487979) (lf 100067638165556) (lf 33539064487979) (lf 33539064487979)) (lf 132506252353741) (lf 136905372803241)))) (node (node (node (node (lf 1204359) (lf 130307900137643) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3350935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 14631223350) (lf 33539064504349) (lf 33539064504349)) (lf 48933972254741)) (node (node (lf 139273) (lf 8855513644349823500462) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 3482023) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421857) (lf 15034171488) (lf 106115691421857) (lf 106115691421857)) (lf 119311307448473)) (node (node (lf 6715326495144419672198) (lf 17114718431) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 1089660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 8265145767599913156766)) (node (node (lf 14832345237) (lf 3162391) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 15436226662) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 131407277777063))) (node (node (node (lf 73735) (lf 62129722662989) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3244363) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138589) (lf 126456320278586) (lf 106115557138589) (lf 106115557138589)) (lf 990910679573102740)) (node (node (lf 10134659219) (lf 1085498367919587536) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 3375485) (lf 129204227498147) (lf 129204227498147)) (node (lf 5033730115) (lf 128658162139236) (lf 5033730115) (lf 5033730115)) (lf 999920078253801626)) (node (node (lf 88520954929289) (lf 8389599329) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 13422362631) (lf 3691421747) (lf 3691421747)) (lf 99135164195684672269221896) (lf 123709890961569)) (node (node (lf 14966595743) (lf 3277089) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 109961363914776) (lf 66524279119897) (lf 66524279119897)) (lf 7449747535) (lf 66527500754985))) (node (node (node (lf 7379454313395251101828) (lf 1080994218401956012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 3490135) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 12885917760) (lf 69823216705567) (lf 69823216705567)) (lf 53332287348821)) (node (node (lf 117108257235091) (lf 2039991) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 1187973) (lf 7315234853) (lf 7315234853)) (node (lf 55531042086981) (lf 139654083887216) (lf 55531042086981) (lf 55531042086981)) (lf 123709890977949)) (node (node (lf 32437673631771) (lf 3260675) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638464533) (lf 16107233392) (lf 31339638464533) (lf 31339638464533)) (lf 128107668971721) (lf 7181459523)) (node (node (lf 123705863954585) (lf 3195179) (lf 123705863954585) (lf 123705863954585)) (node (lf 101716973658265) (lf 109962437656616) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 132506789404873))) (node (node (node (lf 385041) (lf 110621361578709332567638062) (lf 385041) (lf 385041)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309471) (lf 125358553464916) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769417)) (node (node (lf 30238650343447) (lf 8389615723) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 14362001413) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 12913153249393488019486)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930775) (lf 12483436602) (lf 34638441930775) (lf 34638441930775)) (lf 129207314784459) (lf 129757943210180)) (node (node (lf 3422904355) (lf 3408183) (lf 3422904355) (lf 3422904355)) (node (lf 94905178124558541550600218) (lf 116560312827956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8855446076609906966672) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597587) (lf 1071986469458493610) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3178821) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977629) (lf 128655075131446) (lf 35738221977629) (lf 35738221977629)) (lf 12544182333624451366932)) (node (node (lf 1187977) (lf 7584211053) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 3473779) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 16107913328) (lf 106115557171377) (lf 106115557171377)) (lf 136904298930329)) (node (node (lf 7896026205551422750854) (lf 140203706269886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783085) (lf 1187975) (lf 106114751783085) (lf 106114751783085)) (lf 7896134315035445444742) (lf 1843297)) (node (node (lf 2214846491) (lf 3375385) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 16107315312) (lf 66524279136309) (lf 66524279136309)) (lf 15906480331) (lf 131407143297191))) (node (node (node (lf 1122439) (lf 68726792429613) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 3244369) (lf 30239724216359) (lf 30239724216359)) (node (lf 851282596235411612) (lf 12483264570) (lf 851282596235411612) (lf 851282596235411612)) (lf 52232641470487)) (node (node (lf 1220629) (lf 1085498367650955440) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 3473789) (lf 129205167055019) (lf 129205167055019)) (node (lf 13356277955) (lf 139653278580836) (lf 13356277955) (lf 13356277955)) (lf 122060489179290)) (node (node (lf 119307817394325) (lf 8389402689) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959873587) (lf 14362001415) (lf 3959873587) (lf 3959873587)) (lf 99135754527527676485861384) (lf 8302034753247350751392)) (node (node (lf 12819095703) (lf 3227941) (lf 12819095703) (lf 12819095703)) (node (lf 94300641436780481776779288) (lf 123155503644696) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7449731143) (lf 66527500738633))) (node (node (node (lf 630789) (lf 62129856929895) (lf 630789) (lf 630789)) (node (lf 6715398561535624495238) (lf 3277151) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 96114251527134608856825886) (lf 14631370824) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332287348809)) (node (node (lf 99516339658901) (lf 1892567) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 11275378728) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 123709890928797)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 1106044) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 123708011454621) (lf 3211569) (lf 123708011454621) (lf 123708011454621)) (node (lf 136902151184553) (lf 123156577386536) (lf 136902151184553) (lf 136902151184553)) (lf 101553901350691461298487312) (lf 128108608430249))) (node (node (node (lf 9961593105864873607174) (lf 132507192090799) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582280) (lf 3506535) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551833775) (lf 136353669906516) (lf 140200551833775) (lf 140200551833775)) (lf 119311441764553)) (node (node (lf 47832446984211) (lf 8255266875) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 15033171973) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 4093878293) (lf 3326221) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 13422960712) (lf 34638307581975) (lf 34638307581975)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 11476967587) (lf 3522871) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559963) (lf 125356405981236) (lf 105016045559963) (lf 105016045559963)) (lf 5704933395) (lf 9150666052578913616040)))) (node (node (node (node (lf 73733) (lf 62129722712165) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3211591) (lf 99517413531813) (lf 99517413531813)) (node (lf 95507501207548606221221916) (lf 139650191573046) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 121510599237781)) (node (node (lf 1543675923) (lf 132507192107185) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 3375481) (lf 58827831894059) (lf 58827831894059)) (node (lf 7121298999747529801888) (lf 125359358771296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9150593986187843240088)) (node (node (lf 84626873552489231146975240) (lf 8523849793) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607919) (lf 12080021511) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489704943750) (lf 106389051217826615441096736)) (node (node (lf 2080595991) (lf 3522841) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 1187964) (lf 31339772715033) (lf 31339772715033)) (lf 14832738501) (lf 62129454243941))) (node (node (node (lf 1122313) (lf 132507057873101) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 3424597) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956091) (lf 117660629778496) (lf 69823350956091) (lf 69823350956091)) (lf 12617969311018801217558)) (node (node (lf 46732801122323) (lf 1007667) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064430763) (lf 3441023) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1613893) (lf 15436054630) (lf 1613893) (lf 1613893)) (lf 53332555767837)) (node (node (lf 119309428072601) (lf 7584096321) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840787) (lf 15033171975) (lf 3959840787) (lf 3959840787)) (lf 128107132035271) (lf 1013430876934635680)) (node (node (lf 1318945) (lf 3162407) (lf 1318945) (lf 1318945)) (node (lf 106115288719529) (lf 131951596797976) (lf 106115288719529) (lf 106115288719529)) (lf 14966989007) (lf 66528037642281))) (node (node (node (lf 1286289) (lf 62129856897071) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 3440993) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405471) (lf 128656283091016) (lf 106115691405471) (lf 106115691405471)) (lf 48934106505241)) (node (node (lf 6641530511650192507012) (lf 2039929) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 12214902838) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 995415378645057692)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 10201735192) (lf 103915996881045) (lf 103915996881045)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 8265006124671624773776) (lf 3309875) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433594024) (lf 131952670539816) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178595529) (lf 136904835899593))) (node (node (node (lf 1302663) (lf 140203907735759) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 3441003) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751548574) (lf 123159664394326) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 136904298930391)) (node (node (lf 84023517546408279781031942) (lf 68726792364093) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 15435874309) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 10805813403) (lf 3260687) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 14362484822) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5167996997) (lf 56631493189671)) (node (node (lf 29139809902627) (lf 3391803) (lf 29139809902627) (lf 29139809902627)) (node (lf 104466222637210) (lf 136351522422836) (lf 104466222637210) (lf 104466222637210)) (lf 51133264076883) (lf 59930564976683))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dca734c0c106a536de0628db69ccf24945d14e658e0e2e0a731c96d00b93986371873a9cbf1b8c4864e5d88c2129272dc5f31cb3031430a4e578fae0ed45b14e558f6e394e266875c9a17364c3ae4947928e342a725cb830dee392a728c6f31705393e27f863a9c9339245b54e4d954e365c30a4e4b92322e8a724c467094d391e06283529c8b13343ae8d910c2528ae5558a2a886712e42c984f0886310cc03284309c871d043a18cbd10e233126f2c5e71bc939062ce85990edd38fe2d188509c7b167c2754e3b993e19fc64046838d06316433f8c548d071a0c3498c7e9c73167c278406180c2018c04e8851117138de4668c8d1c6b24746454e338ee62bf2718c3ab1c5f01040944e2d9c5631743dd8bda9c571e8c3d28bce9c53171c2dd88b69c4f21fc2ef88b69c4b0f540ec81489c471a5439e4d439a862382710c6fb0e69367e0ec8d9e9c3f036c34581449c3b0c2c14a4e1b9172386618088ae9c2f1fa414b4e15848a0a4a512ca8f1449384e40e876e9c2336245504d6d9ada1e0a707cd890c353836531885b1573258c55c890c9bd71e743ef87d31bd5382e4b18a6f0f0d382655d8a6294972a8c5254e079a2e18ea702cabb148d37ee6ad8a629bd72bfc6bd8afa941725fc5448a0a9ba737ac6fd80f315ba23546e98b109c07174439d4e0184461f743b84dff89fe1e0a6fec2230fba20f43b84dfb95de234c5888b0d1bd624645844df9879236aa6fbc3c91b3d260e211836092af01dc4ab898292a325fc4a88a570ddd37ae6f580f3119e2b726fac41107d937ce5378abb144137c64f583589bdf0cbc1aa4ded82ca10124e6c84700d525864b089cc9bd723345774de99b2635626bdc025004635ea6f3c4e70edd379642388b89bc7256c4f24d6d9ada29da6f0c7410f05377e27f8ddd8e821e1a6edca6513913766184808a940b28142104dd79566278a6eac7ad11c1374e5848919161937462f487e9064e22da6e7ca2314cb2acc5324dcd99fe271a6e5caa71b9329844ce4dc790c21e2a6e2c6d51b87138c31249a1955626826e0c82d0f3e355a6dfc025004236da6dec87f1b77178445a4db989d201aa6dbc5f30c2d272e4f3827512bb25744e54db5918e278455d8a909b671c142b986b69b6313743124daf92c229126d6c327094936ae19384a69b53108c2514da795662ac26d2c90d1b0627826d1ccff13c136862308cf492b325645384d779aee09d26cfc327095136762ba86b69b371b2c35849eb92c227aa6ccc3d7064e0a526cbc95f148536563b08d938c2e36465348a8f1481363e1aa8d8d9486362e53089e89b132acc51e4d879a62279a6c2c3c904460a3a6c1cabb157136066ad8a9e9aff35144704d7d89fa1e0a6bdc7410ec135e65128a8f1549270e54e89c293fb258c4fe4d77939625746b84d75953e23826b9c02300420d526b8caa511c135be5538d6d8a6635ae4af8a269ad3251c4d081549acf140c31d85b90f05359633e86fd0e79358e6a189e29ac30cc420883509abf0cbc1c9823b06aa1e1c6aec9e11ab72aec5374d59899a1d826abc7410ebd3556216806a942f12bc2bf856109a628ac5558a169aa71dcc3b885a1109201aa6a8c7730ee216842754d498b9635226a7c2b910353536438881a9a971d0c411880294f72aec53d4d49861a022a6a3c59705b201aa4bdc97b194623bc6544d4594ca350e5598aa09a8303e407b8d389a7f0de43c28d3d93e634ee5478a749a7308f411f8cf199e2001a691c0b70c2934460fe877492f732a44bd8d11056e0ae41588b8716822be44768cab191e15d42b9856f0036022c0358d2302ca11d40c883fe9a6f0ffc0dd86b09a4725ec68882b705722e1c5a08af911da32ac64785751a46006c69ac1650d6134ce263875c9a6325745344d2f84162f5a696c0f306f534ae1c78d2984760de2692cbb70d32316268dc63d0c2a345e68d8a4692f7345c6928d11056e0ac45c38b4115f2323c0b1815d1a4625ec03586ad1a4f168c4094d259a4a1adc6474d259a220adc6478b871682345c691c70d0e16022a690c95913c60d4a68dc9631475344e3ba876f0fc2089a681c007041a340a688cb41170e344c6558d1b12f6206c6888c8f0ae6022c68fc4730809346e6898cab1a2211d42024d11970e2d0457c8d110306323c0b18d1912f6345a68cc81510360b942cb806a9a23344457c8b41170e0ff40d98d19102a206c2cb8d1b0036323c0ae857300d6022c1718d1d861207ea68dc575191d34660d98b8716820c3404588871a2f344c6554d1583fa07ea689c8ed195134460b28c8e92f72224443808a92df25ec4a5c05d129625ba687c8570f0934364a380bf1a1725140034d098aea2062683c0c71a0b001c681c05d128a2aac4b64d01800e28d4555894499ff2aec4f64cfd92f22aac51a4cfb92c613fc537878299f315cc67bc70b0d5933d621183fe99e70e3c1cb836117e933c603b8949155a25ea677c97b00ed256e4ad8ab499db2a4455d8a9e99d712e44094ce981b618aa673c3a9180d339663887a718e9338e6718c7f0cde3152671c6590cba3162670cc090cba303266fccdd180e0ea45f34cdd872e0e745f54cdb99b632cc65e879f1995336e66d8cad0f4e32c266dc7a10f6632ea66ccc810cb2327a66bccd719b231a432c8c6c99b319943298c7e99af31dc644864f194d) (ReplayFast.packedGroup 6 0x2d4c0454f0b9192234c6444e758e821d0c65c4daf9cea36bc7574ddb9bb609d268acd151aad25e655589789e13361c1a84edb897215e2762c7831bf61d7273bc8c71b5e18ea558c07701f625fc544899494df0cc41a84a698c2628f66c88760906734f41bc405f97062e7c02f86cb170e247473b40638f3e1d7202fcb9f162e232c5c786db013a026402f80630d722dec37085f30e7a193434b869316be2ddc27f8a69172e1ea45378ec50f0622ec3a5874d10662acc524863f12363b6c5d148338136026451e8ab10c26185449a84c9018a39e45b98b6710660f342548f07880e240276dc0f316d63b6c49a8b729d8b216c73bc8c9174529be2f98a75151e293473b863e94d32e3c2f984ff14d22e2c04e809b00f601f43ec88b9116e20f4464889294d3027404d8741099a1e8c3098a3b147a290455d8ab3151e29bc5118a690f0614cc77e885500822e5c5b187e7116d381e55d8a470c7d28fe5518a3e96ff36443ae4a679546299a58bcb7f162e3b124cdcaa31335289e7038a269e0b082c6af4b1796fe234c58b8ba29e071d244308eb69e030d9c5b349f7942227da77fc92f173d3bf63a0882d1ca53bee42a88149df3133430d4ef787aa127a77ac63b0f063bce69d8a4c9b17088c3e587729487290c6c583529a87350c51e4ef1903e3b9a777c0f307363abc2228eed9c920dea775ccff14753ba63ed88b89dcf1d0c3af437786ee1e22772c37b1a820de24bec97d00ed3b8e27f863e9dc31f143b74edf90aa22d276ec01702ca3a6a76dc09b0132119c1e184a69ccb2e4c43988b48db72e7c36d8e65173624bc76a8b869db321e44398b8f0e922e4a76bc7cf0fb62e3c3a08b8a9ccb23247324ed58d962e0a732ce650db601f403c87130d961c52732ce6517462e7c48c8ec49d0b1d047424ed39122204a768c0db02953b3e4b082789d9b215c765c7490f053b2619783509d4b13d47524e51816e3942763c0d506cd0f7e1ef80db07c5394625f862a9c13082c6ab495f9c1227b236dc06300be257c72886fd0e0e1b6a728c95f1ca22e1c5d189231d8b23345cd4ec38f8e2242760c81d0eb93af66ad8a3a9d7707f475cc0c506a93ade11d87849ca339444af49598476231c3c2895915253ad655f89f1954627c2758cabf14e72a8c5394eab84160d446c38d589cd7042c1e081489c9b19b40628e4d11c1257e03e80791cd62e8c389872112be2e7c48c8b9a9cd7018c02f86e10dee1b7a733c38f1cd539265278e0794c227d26d7ca4915662a4a68dc5f309fe133431d8d170c252c5e48c8b9e92c7026c04c838f074639224afcb7b012e346c04c895f02922d7c5bf86550be61b8c35c809b013201ec03c88cf11922dac5d18eaf148e2e7c4b18a3b1d4203147588b67123e2dcc25384230909257e68d8b7f16f61b8c35c809d0132025c03e8b1700be2b3c1c78e6716ce3aac5af8143078e0f6c1ec80b701ca2dac5b18b73002e0cbc4af88cb11922e3c28f8ba30476156c2228b7706f219444fb8daf1d41257e5bd8b7f013a025c03e8b1700c62b3c7038b8b09e2082c1aa89e912be290c750865116ee1f4c28f85549c0f17cc3ef87c716ee2e3c32884ff1c0e3a82755ce6716ce17cc32a80c51d4228ec4b18a471d553a5e10583589ccf0e3c2f988cf07a60f441e68b6b16be2d8c5b980f30caa18f4527895f13ea232c4648b8f174608ec222837e9caf13d42aa4d1b81d22dec5bf85f30dc61ae404e809b0132025c72b8b671a362e6c329863d1d6a291c05b80c512c62d7c51d8a9f0296184c1c784bf11c21e742ae8b770f861ef43d68b63172e2e3c1ea88b716e621e47334d1b96f61ae43718e5716ce03a45bf85f31d2e2d7c32a80c51a353a5e5b38099012e017c5678e9702060f1c072814a9d2f03a45bd8b7f0be6027404c809700f22c5c0318acf16d6045c1978017015e052c1c783db16c63a5c4fa895f149e18f4321865109ea2ddc2ad87df09e2155274bc37d04763a5a72bc099012e01e458b8eb71cae2e6c467811507a6052a72bc0e916fe17cc04e8099012e01e458b86530c7a291c4b18a3b153e184c25f8e57022a052c1c783cf1d75395e25f8b7f0ca63ae400b810316be3af472b8b77099a2e2c1b2822316c63afe1da8eb29caf027404b807d162e15742aa879d0a3e395c4704ebd813a025c1c783bb1d7723845b1879d0f8615745bb4eb98132025c03c8b170222045c1de814a9d6f03a45bf8079162e02dc0578117119e2e6c3298eb58be6346a759c7c311c13ac605b80c506c62d9a757c0f30c793ab60798963148e18f2751cea306a53aae73b863c9d531bdc39d4ea78be6184a752c8550f053a8e70289e09d4317cc30a4e9f954223824b6c05d0ac228ac4b64e9d9a8a1d7a676c8c719da238274dc5790d6d3a6643087829d2f232c5c74e959b261d8a73bc0f31ced256e480895b14cd3a4e27f87869d2321843c24e8f877212a2746c4cb0eb93a2e2fc89469d1303cc743c43d06f53a1611d87869d0717d42fb8d049d031d0c41284cf0eb939fe0938e7d93da2aec4cb4e7b816e0d9273ccb151596023405d80c31a0939de4678b6a9ceb23dc19b88c69ce70f245b345258c7e14940924e718382030409149c1800e27044a4caad129125be4b780769cdf03cc1be4e6d865e0dea2c1c809100a160c2b04e6b813602641d483971c92)) (q (ReplayFast.packedGroup 6 0x3e462ec85549f1f1a5c349804d052a0a5c0fa825e9f1b076439f4f8b8e761cd40ec86a09f1315cc4094f878b9a16fc45b4f719162170445c4f458ae6220c4094f378ae6173a796c03f052933961ca8d2c8f033cb41938c750f023dc44658c768f033cb4193878118e233947c38c771f12314a796cf2d11a2232c7a24f2d8f021e745bd8aed18e23e1c6298f371f1231dc6728f8b0bd23cb445c84a5084e21327c5cc79125e31b27c4c7810f3a0f5c46488eb18f231ec3498f47923a31b279bcc711f0e314c3c0879d1e8e2cd45bd8aed18de1e8463b83d71ee623ac3498f369f0f1e043ce8b7b15da1ea43d687a318ea31dc637832707ae1284213842500d6213472088b895032a3c5404f858092052a7c1c221052d279655189e494fb2acc53e4f7d82fe128a7b3c6e71e7529d6154830e93c706d41ff478193c631dc7978780948f179c39d499d907e2104035497992f201da2b4c56910251e067a38c0b13c631dc4ce8c5318f6234c634865d1ece0e3c1ea83c917622fbc079832f11c21e045528a9f151e2aec53a8a471ef93d9e4f18c77133a314c63d8f8318da234c634865d1e8e302c59a8b7b15da31e44968c75064e12842538407084607645f78bb1009a0cbc1cb88e101e63d9c3c08aa5153e1f445478abb18e229d45238f349f07278c7c0cc77125e31e27bfc2d905793df64688c711e6b13fc79a4ecb89fe3b2a17cc2f905ee0de27bdc0c1083a0d4a7bcc17906a53dde462837c92a3254403b4f3d83ee0ff24bac05d14b225d24f1c99d1e8e302c59a8b7b15da0f5c4668c6918f23cf44648c7b13c631d419384a1094e101c2118bef123a31b40ec8bb1009a03cc1ca8f669eeb1ab42cb88b89ec31ccc45c4f539162167445b49e393c631e27a6c1af094d3cf663c87e718ea278e46489e29e770cbc079839506fa392432049e3923631ea4cec261090e3d1c605852113c60e3c1eb8c7707aa2ec41e48bef133a3d0a4f6c1d70949267619783e516f22bac59989030f023d3433080f311c22a9454f8aa7151e2aec5308a7513da291c4ce837d06f60bd44688c7114163cd428185011e76066c22b4f3b824e048c02380b912ce25264a480068f03215448b88d311a21b8c6348c710cc203cc4708a9f157627b4523837d0f021902793c2b707f9278e7a38c0b16f62bb47a98f270fc63d545f7832f1e762ec41ca8f61064e0c8463a8f7518ee19844708aa11566278c79e8407084e0d4403581fd09ca1dca79ecf4718163d4c79d8bb101e63c9c7aa8bef072a0cbc3f18f6106420c9c63a8f7518ee19844708a9f157627b41be823106362dec57684a307fe0ff40df817f1e7a01ac14984e5042e1dbc42182bc9eeb23ac464869318f6249c6364f619e8e302c7938f5517de3cec5d883951ea603cc3f18b7b15da12842538407084e10940df806b09ca3d9c79e8c7711d61a4c3b787731e8207744218217080a021415e4f3d8cc223846e58f609e773d1c6058f271eaa2fbc19787e31ea618c45bd8aed00923dcc63b8f3b072e23845508ab313c63cf418d83211eb201ac272876f0ee6210c0fe8217057a0d4420383fc9eb3109c0e984a29e9f02dc1a94f3d89423d6414b4f279e8e302c7a98f27176203cc79e8c770cc20e8c4708aa1153e2a9c5598abb14c2278c4f6899d1e9e0c9c63a8f71925a31e250ccaad14313d3e7a38c0b0942129c2038423037e2fbc7b0832f06a23d2c1be4f3d9e4e3d1c59a8b7b15da232c46487eb11d631ec3498c6d1e6e0c9c4938c749e6f12842538423084e10947a081dd080a02147b68f4f051d3c9e5768f7318ee3c9c1938c751ee2012479b8f3c9e7701245768cd71e6e3cea793cf7318ee01246378f4718163d4c318848707ca2de459984a1094e101c21181d917de0cbc66b83971e4e23827b9c7eb0d3223aa7a5c1fd1e953dc649c8c6c9e6f1a540ec814b1e6e128a793caa1154a2a7c5598a8f1576278c53a89ed06a207f414b828d0fae1fa41188c7118ea0df479383790e8203e442e87849edf02c40c080e49edb07dc1164f6b809205027b4c1f907f93d9e1978297052a07f411883511b460df27b2c0f317613d8e0fe8231051d3d8601f8049176203cc1d181269ebf01242ae4f37815e3cda7aec2d507f9282e11e874d0f09217642e885f08af01dc505845699fb33f403b4f5b85720ff27acc40703fa0d427abc4db0edd3d5611189829ea73d2463b8f4d1e853d462f488b89e9f07e412f4f4d91a631a27a5c23105193d264668c689e8f233c46a8f4598ee3d0e7978c7a9e5b17a40eb8f2c9e8306a40bf81dc9e7f07440b181bc9e7b01240ec869502913cee63b8c690c9a335c3308bb10092389279acf350f053ce648d8c789e6f108c21380e49e6b230431f4f338bd222da798c83f10253cbe48c8c789e5b213445c4f2b89ca1dba794c23101d20e324e6c40507fa060c68c484d90922732425c84b00d2213250ecaab14393c9e3a0885b0f0911fe19b844b07d911f623f808508f93c96079865f0c7d3c8e1b28361031a03826a8cd51005a1dca790c59d0bd539163a08e449e3f0e6419b843d06f12a4e54988c69e3b08ec69fc7491a7d3c6e11d8d3e9adb01046b64dcf9b9e14ca78cc23b10661e0a6ecc03b1bb13c5e18e8881116d3c56014802d0c553c4e59e808a9e230cc41978c049e1f082c7848e089e1b) (ReplayFast.packedGroup 6 0x3ffe7ff8c6d0ca231627ffc64f0cae314a7fec4ff1de93fee3ec87709ff30f644754ff788960dea7fac4ff18ad3c4e227844d12dd17562ea853497072e0c7894ff389a6001c50d4ff193ee0de27f7c33114053fb64a689a29fd723d464e4fe98d763f9e26786129fcb3f941d083ad17cd3f965e3839717912c0e2048b029fc70cdc1bc4fe18556205a7efc5bf0b92156a7eec2b913993f6e549893115353f6606e842f06c53f5e07986409fab3f545e483b517513f561d183a117493f4e60b882318253f461da804104f13f3e65b87b917c93f360d781dc9f97213403584e90ee93f26183830b03f53f1e15c899d10293f164ce88129f8702242e2881b159e0aea7e0c8f111de30c27dfc5c90b8a12f27dec1b902293eee2e4851e9f7323bc64a4e918e923a427dbc43f0896301a7d7cfaf1f6b33244118cb69f67215c4014fb1836a059a7d7ccc91f4e32da7d6ce751f57208c3ae4fa9951e28c47d3c7430eb92d6e5ad8cc3104632c2742ccb717ca33047428c1e9f4b02143894fa3805600a41b24fa1810601fc3894f6d91e223b461c4f0f8372044259ece4906f919c63388b3c9a371ed43df8cb2809f025c0274b5b904220b46574b5798262c945f34b53976a03cc60746718ce231fc3308bb6969f18ac0c7862496431b6c3688b20969723c46144b4986560b7c5a2c2d3102919c632c867117652d0625c84dd16512c7600a8b1c967b329c644865b17812ce65fa8bf10cb22ffa59ac06702cd2cc65018787165b18e41be4b2990262b3c4294ac983ee2b22592c20b1ac12c8635286d3159e01aa58ec0d516370d941b182e104512c3e2ba856f0d4a13b43124b0386620e94105835095eb15d425e4acf90260b6440d4ac985aa089a55dc2091aad2ace3d28f0e955b194468d401b960e006a551caf115452a765768a9c95372b9c54d4a9995be2a6254bcb0f152d2a5657c8a9495272c2c5494a9196262a42547cb03151d2a265748a8894c32b6c5304a5995a62962527cb01149d28c657e8a30945b2b5c5164a1595c62852507caf5141d022e567808a806f009c01b4aab80563db2027c027009d012e013804a809b009c0264045811e0112021c08f0085011e0478046808b00bc0224043805e010a023c02f008d022e564808a8027004c04540118022022a007c00f0115006e5a7801a95472ce400d4a9d966a006a54dcb2d00352a66592801a952f2d5c00d4a959682006a549cb5300352a465ad801a951f2d2c00d4a899662006a530cb210035296658d801a949f2d2400d4a31968a006a516cb1d00352856594801a941f2cf400d40818102006a03fc07f003500f601e801a807700ec00d4037806e006a041c083003500e601c801a80bb283c02e4007941e001a4deca0f137925ae507896a80ef296403b495394b2254a509ca59146125ce544897292ab2a244aa494f9512253a4dcca891371253654e894c936f2a744db4993953a264a4c6ca9d131925a654e896886832ab41a04a11955a28b24e7caad139d26d655689b493172ab44c549bf955626fa4c7caab131d269e55189a694072acc54941f3956607ca4ffcab313fd261e55d8986815b284405649df9422280a4cfca11133d2606530898092ef29844bb49dd94c2293a25aca8f0969231e54d88c693632a6446349a7952a231a4c3ca91118d261654b88c6896b284c25a4981942a12d21a0c9dd068125fe4ef834083e726c40f9417d934e05f2056c987015925de4c280ac80ef260403b497392fe01da02ec97700b925c64b8805c92ab25cc02e400792aa001a4a9c953000d253e4a78006929b2534003485d90b62172755c7bb1d553b163a08ec49c8b1e8c7224d418062350269cc0331a713bf63d48efc9c9b0ebc726494580462512738c3a71ce1018604d80609b8f1d246e34f7387b63dca704c7a51c1103f601880fc862b024c18a41c5812207120e3c091038d032e01080ca841f008c10742118046084207fc03101fd03ee01880fa848700cc121424180660902282c0350a09134e01284d2942f009450b44d1804a134226ac02509a9011600f80448087007c02145d7812a175a023c01f008d032601080c89a9723bc6a54f6d85aa3db27cfc3cd13053d561e48f549e4302747904e3d805a38f271cc02d1c71147e01e851e8a2f00f428b451b807a146a28ec03d0a39146601e851889df00b4277404f806e013a2f8c09d0be117ae04e85ea8bdf02742f745ed813a17b206fc02901bd038e01480e281c300a407040e580520392195c09b06550ca604d8328865b026c19641db8132076a0f0c09903c1012e01b804a809b00dc02641dd813207726a4c03d1a91043e01c810e822300e4088411580720452089c0390225097601d825c84af00ec12b41178072045a275c02d09d5039e01480e6845f00ac11741df8132077a12dc03b04b5097e01d825e84b300ec12c44f1805a13c2276c02d09d913ce01684f2845b00ac1164229805608a2115c02b0455089e01582269e8302647a04f6f80523dba76dc5931db510ce01684329f3b085410f82bc928b1d043a5874d000e08444a28aab13653e6e3308eae9f1f01a421c47818f02116c22e846118f63e6c63c8327166a2dec5768919123a31dc63683d711961f9c7c788ea9f371e042308f9998f63ce679c8c749f2f01240a44f958ae61ab27c9c5731031))) (q (q (ReplayFast.packedGroup 6 0x190a8b0cc8d071e047c09281c30caa32ac63d85e909b222e428f82890ab5070606081c1023d05f620c834312ce252c0b580c1038245940a688f902f943a666087410ea6307c1978ba116b22f9411d820b0f4a42345318a6d1ab633fc4b08e850f0a0df413a84ff0a060be407c80f321d1457e4678c1f065e0d0c4658cc111ca0e3c66a915f07b60f645f28c510476458420c835113ce27844ae8d3b19fe0de421d843d187245bc65b874115661e9440e882d04e21e14667831110aa22c28b7c773200a086c56483fd080a45b60c18438a2d729c43c2516183fa082c8b051698caa396a8b3c37b22c734844f751618ee632da8afc8e7178a457c4668c8d119e307c079832f0686232c66088e5071e33548b189e122c233fc63d837d06f618ac5a7823b0876426c5f283d722ca314421e8c38a2cb0ffc20282d70871458e4678c1f065e23941c7835506a607f420c877318a232dc1eb820b17c9458632a85f313c227a47028dc90c7e049427a84ff007e1564633515d87fe0b5c202515b919e307c4658cc1071e2e845ac915d10ba456a8afc0b7018a18ac63d485d865e1e7c3a08e09156608ec53184191ab633fc3c2837d06f2068c42e515da2ba300c1e69158a2bb233c60f8337119633041c784111566456e5f283d722b324d4628515785e207ac151515587fe100c1828f7ea2a7088c3b84ef18e8643cc778515186f60bd42218978a29f299c4f2914d8ebe452e4618350a29343fc365909b0d622c3c35a5147835e076a8a2d0f30eb9450e478897b185545065c38011001e2a52681c2051a0544fe3a38333140544e601a894b227136361a98d8d0c2944f61e58982a27706c408751398b6a069c67742f586f60bd41be44f78bf213dc31f513781720cd41a94db98c5218ac0c88db89aab3f646aa4d0f8e92343a89ac7690ed61692899c011002600e2898c1d9029544be0c68436a25b064421b512b83fa3582710c5e11c4144a6339865f1911449e1aa8d87211944962748ee0a247179c39f512183b20f040a5511f894a1cc445c511d864a129288dc325116944666b18352a22f194c81b511583ce0b1415251138f662f62888c1eb04e1443e8489036a027076480950cf8be602fc30690cea21b1b143618f12a0270f04809510b8c2e44266cb89b0a20f076439c4e47874e391a882c5f317a1440e2dd85eca20314ec25b84eca1ff1b2c31450fd82ea071a87dc4bb0b86145a87cc7390e7e16fc2f650f78ea22532778c20b1de143d66c68616a1e734c44c250f1841609d2877c1870e7d43b6264852c8db743b404c809d0db61cfa735c1d90d0239aa876c099013a1cf2875c035006218fa874c97921cf259402250e584f209d41758314a1c71d2450150e18ba21cfa831c331081e418a86fc4cf105e408286ec81f0eb9436e0e884a4a10b1974842509993a6029c84c50d9875a0e9462650d7818a185a86ac6870d9641ba869c783118218ea868c27704ea0b2418a50cf81f618f2866c23b1fc5432e3a682350f09428e8518814a19312e4863c59309d9431627f852c92d325a44b850c3a16614b2860c74f129942fe27b90b4a17b027c07e42ed85da09da85dc7710eea1f7c27550b98756391a85bc8cf183142d62fc863aa167381451050b19196233c60a50af8be618ea856c3ab1cd240044a550ab8d1a41ba854c5c30af1427684e86aca14f20f43b750a595922062851cac90ee1428666287431965427e0208532a13b06d435a41c5838a25cc4d7509b830202c406f45d5806a00bc2ea8b2e9ef30cc42078f78a1330a941f9509783fe0d52734c331081e39a2226c44f089a33ba2e9c5d309f614d284ac83715753fde19b8ff6a12716442f54b6796ce003c009801114c142460cf80a702a9066e0d1819b024d423e0d386e519dd42363a087a50ec1422e4f28a008d8f1b1c4aa8a52a1130044516508780222a4a842c6410c7602a407d5083816e0d5a840c09f0bf618f283fc325094d41f619288b8a0f7218465e50798042007c6e98124a0ef15bc2f5507589ce1dda839c62918ed41c64f48dc9024941be2738624a0db29bc800906b83fe3412834c4e10c49419e4d28154a0cb375c7a7cf4f0c51418e0638356a0c317dc05f8614a0bf34ec4c2505d8e823aaa82dc5b70c75416641b88351a09415e3a3874512914156650905390c2328a828c7db116140fe2fa85f7129103fe05380fe8e3b27a46e48d9713ce289469880c50cce0104266903f1c621c7429b504f897e1dca826c1f90575412e4d18154a09317cc646504798a210f460f504594863a82821c98714c61d7a820cd310ebd40fe26687bb0c2623046ac42ef85de0bdc13844b38966280a81ec4cd0ec940ee2fa874f134d40e61578814a06f17cc31e50358be6269a819c331081e40c60638352a05f06bc252502d8026003c01d502b808209da814c83d2045409e4228774a04b010429b50238f8a1dc2810c20b0ec9407e2e28edaa03b0eb4800c3312001406e1aa8609918218243b0501983fe081c74150179b0e0d526c7c0c51b1e396280ac5f50bee251a809c10b028939663338e58907720ec02e8a8683e70a840f95011971a2d1c4b7500f84163942806c7c318b539465328dd70ec239441aa500b816e18aa804c239046a33c2803c67b0c4940163b9876f05c6089a801ce410bd54006206820706a1) (ReplayFast.packedGroup 6 0xc0419551bb87aa2b5a8dcc6531d4146de2c285871d4d46d60bd81771d4146ce4968a96a363093418d830ea207076439c873b0d2a440a8d7c24b08c60e328d6c62b153946ae15b8814a353003400580090dee283a8d3c931152d46962228378a347076425351a1804e00ac8cd519f8bd215728cec1bb036a10028cdc327052d466654e8a0f0c5a1b2c8cbca97232b24bc57c51938e8208ec7f189ef13e629944ae8a251a761d7413b85370f0a207476fc3110ba23b7a8c8c7450e8e251a38ec20b0e3a0d52893c20b224d463e4cf8128a31b383c53850f5899a35641aa88c121e9462e521861a9e133c2481051899236006a8c3c7450e8e34128c2c4ff00821e7406286550be6279c4f089e9144a38146cb8dc90a6a393c30a8e312307174437186b9037e1cea838d07106a945c63ec917115f946064d8917f93ba3c928bec4ff1d993a8e2f98655018a3a8c7574eef8caa3bba8bdc4cd22f3082c53451758f0e03c48045171801a002c00487cd0fce1f945278a2d20ba2ba28b7c0c722db133c2638d04a2c31f9472cc9330035345e32785f31d5e345c72c515f8e923bd28adc5c50d69456633a86289dcf08347735151908a210c03550e984761d2c1be80f71299435e1e990b381b60d8a851c06700ca2142847c63f1de61e1a738c4ff0f6201043c38df39be614d2245c23b01e613fc3d880411e4a2934528895d133e27dc13b812709160dfa513c7e50ab918d627f865f00823c948598534888314042818cf086270dec137c9f7118d047e8af84bf119e307c19788cb1982233464688e511ce0e3c66a811f196e09bc40e877108822f14079863507ae0c4c5f28c670476139c1be8c7b13de17cc32a80c51b12185a31acbc5097e307c1978343071e2e8c5898c5107ba106410b822102fa31ec27484e100d62a4406986290da63272220c11f196e2394137881d0ee207f466a88cf183e0cbc1a188cb19820e3c1ed83d917ca2b24628823b08320d444f08cff06f210ec21e8c39080a0ff4170916c84df33541378ccf144e11044f7811f196e33548af84bf119e307c19788cb1982233464688e7071e2f14079837d04762f941eb8c51083218d40be8c6709ce31ea220c11f196e33548af84bf119e307c19788cd191a239c1c78d891ce22f142208c510626319c2738c7b1e9f17cc32a90d688831064220817d18f539c61378ccf19aa289e1ec915884df047c65b8cd522be12fc4678c1f065e0d0c4658cc1119a323447288e7071e09bc63384ff0626314431a83db17ca08ec3d88a2714e229dc6c484411ad6277463d85f30ca23a9c296863b0d721af42e886e30e6a32aa513c7890f0e21543a48cc9107a428a31ac41909fe0cbc1a18ba116b22c445e280f30cbe05f463d844113de29241be82f506f618fc27b8fd7047a17ec4a486e3193a423c65590ff0d96426c35844418832375c8b88f4e8627233464688cb198213fc8af84bf119e307c197838f07b20f5c5e28be501e6197c11d87b100820df4513853284df047c65b915f097e233c60f832f119633044668c8d071e139c63d85f304de31441ec83d7178a2f940798655018a08ec1be8eeb0c2d09be4668c8d22be047c65b84e718f617cc26d84e519aa12fc4678c1f065e0d0c4658cc111ca239c1c78ba3162610640be8bc507b62f9411d8e71016e031c31a81fd15920d444f389e10882257467f82c306260df41bc806b04de03a421d843d007e30e40a1817f080918d65d18b130ee2354c41e8cc911de1d244d38ab5120224dc35c8cab0bd2075439f44418be62e845ac8b1113ce27844f489e51a7633fc7028d97156a0df41bc80f9088218d430986b90d861af44a58cab19de17a428187350dc618ea31ac6350c1a193c4808cab117623bc2f4878b1992215441e88ae9ce30e3c646817d178a17cc1a989e91b2e185c30c864f0d7232ac2f4873f0e6a04f47dd855a82fb17cc32a80c51486185a08fccd522be12fc4678c1f065e232c66088cd191a2394473838f17422d643a090e907ae0f6c6288bc5083203cc8b7820d22ea0d4c4f389e11a6233fc702837d22b6333c0be875d0f461dec633811f22c200fc4b291510b4e45cc0e08cab0c8717a42ad417d99aa0e3c46788cb119a32348af84bf21d20f5c6288c1f07b62f14079832f0832239c66088e522de45d41a989e119fe0dec21e8c39087627a46e48e0513ca08341028ba116b22c4441a817d22c2319c27f865f1e4a39c42fd8642a2c30e3c46788cb119a32348af84bf21d209842908047023d456e416915a838312dc28f411f919e307c1c788cb119a32348af84bf21d20f5c62883db178a03cc197841906a6278467f837b08860bd44f48dc911ca239c5d08b591622070408f8125037e070c32a8cab18f645e440e882d106a333c4a591610b4e33ba8bcc38f119e232c4668c8d22be12fc87483d718a2239c8ad9171199e45de2f4873ea2eb02dc0628c7b22e218a28b9c65b0dca3f5a8b8c937193a1b2c655464393ba1d04411883500ba25c4519894d0bf2140432189810b66158a8b7cc8d01e63354628841904c233043a084bf065e0e3c5d08b5916220d444f389e113d227946988cff1c0a37243b1876106fa0bd41bd881d105a20dc41a87a30ef608f421d843d0886333c6338c3902fa011c0e0894b1cc633bc2d391610172251c2fc84b50b66)) (q (ReplayFast.packedGroup 6 0x367088616801703146c940098012002c0068a97003a474c5898919161547563498b00a3a7235400e51d18fce23aa8e7c93500352c2e4678b0aa39b22148d545ab808240942d58532a38706c408851a7913a1cea6c9c7bb099a364c87a51a1841a0d628cfc7a509fe133484f519986622aca8c1c41d01820d62898c1d1094d43d610590f511863562871c4c30e8a1d82835c5e1115d070e0e18122a06325940214ff18d7a3a9a79dc5f314053be62f9863e9cc324b400d4e5b8d5a380e2e688129a3f04a429a81bf1c052c1e1e081d9093d2bf60e8873683db07b40f2835095f30dec724863e95e30cec2fb8a028b5716ac2eb4aed808227bc4f989f51b1228946e489dd1d4e40940939183206d2ba60df8e6095cf1ae439a4ae391de438a56fc6551d5d2b6e4b889b704212b4e4638a6184763fc2292c30d09050076292801d11922c4a529c2b71a3d0076006800b00120074573891f152d110e1978391088603e41bd4a43840e41aa20bc417206128b637584fb0c75149600e800d001600242928a928d93255452986c88e3b06ac08b4525a34e2b9a045c5f30caa03140be835313c227a47028dc90a4900ae06286551486396a014c66b1df10076006800b0012007454b4027818a1c7200ec00b001200348988b0b01162c4c00e8a9d233200a4006800b00121a2487f8a0e803b44c4585808b16260074326802b15e2193c32a802680570034004800b00562a245838a590cce2be451691c3231128b6006800b001200b63f2918880571934331866b004f2be45718ad2803b002c004800d00562b6c8988b0b1f3e298456f832f003a2bf40138a59072a03140168ae91e761f843e38a2d149e010411d8aed20b3049473e837c9e7700b42fe800d0056354256bc23b22d52b3611d8ac789fe3cea016c02d00561f7c3b94027a2622c2c0458ac7162500760058009001a00ac56d913116163e7c530808b16262b7c197801d14da27ac0138a2d0726082c1aa80c515a62b1e5639198804f0034005800907ae2b3200ec00b001200340158adb22622c2c7cf8a6101162c4c56f802715a60f645838ae9003a2b5c566d1cf23112b1e34b8ae2803b13341978acd158e00741c9820b0f76356487a90210e8e1d1406380bf20b12c1e1ec800d0016002434c918916031f94475402795be002c004800d00562b6c8988b0b1f3e2984197808b16260e5406291cd1602468451690f515121f4c0168027123a246c57c8b070d26467a87ac20b0f7643d28d0c00d001600241eb87d5234246228e6c91b160e473456b83d7239f1f9c8d051cd8e8203141ca832f041608ec3d2835513ce278469d8cff0f0a241c1bc51cb90ce25e2898c08b1626246489851c788a603bc1bd51c3805a009c2f4867d0ab946b63ee8776940f26c44638a031b2e27ac550861706aa1d6447044218842255450351a993ee2aa44705131801a002c0048a9695b70024005800d15b62a5a576c0f3119a2a8a571c3d922612b6e571808b15be46a45768adb235a470c58551ad811624645894aed96260034005800915da45c648c8a9295db471c2088b1308960cdc006800b001245c433f86890d2e2bc45768a5901e603148b35171a38e2c4c2258337001a002c00491ad23120034005800907ae0f6452c91c7066e45c4006800b001228b48e38343066e00b44668af101e640141bd8afd13de47266eb8b24a2e310440168029001a002c0049170a35b10440168029001a002c00488eb239245c68b891aca3932c4c006800b00124622898c029004e44c28e3c029004e0e3c1ca839715a62c2c34b9130a353022c5899199923a2be28cac365091a0d9a7d1c4af0ac1022e004800b001a2a5c04588c9152646a48ca4e3393ee0df2045c08b15be00a4013800d00160024015919914c20cbc48b843b08d211ac46488d31526234457881171f4638cc527825f238e238454f8cff06f20dec11d80f315ae2b4c1ea828d092a05028ddc0f90c794666014802b06ca0d9c246891681172b7c014800d0016002401588c91526022c56d88d315e223447198fa306ca0d9c8e38a4f07920f2c2118a2d14b22b8c11d80f3066e238454f919799fe0df220fc955140e107a045c00d0016002404588d31545022e04591969c670034005800911a238cc52751978016003400488c91526002c0068009232d3c5638686ac81172b7c0459199001a002c00488c915260e5c23588550e0623445278e33238e238454f8e0523762a7478a868b0d0e296457484ff1e4946ee56f839711c22a9469d8a0b153e381467f8aa703a218c41978195159a2b1c006800b003a00248e491bb14b2044c07980c5037a0bd431f814d12ee11028ddc029004e1a5457484ff0c7e1e24074823b237605028e4c39711c22a7c7028cff154236241978acd158e00a4013801d0e721ae4726906115a6050c07482f5088218fa8e3c02d0052003400580090c9a194c8d64e33805a00ac3ce87a11c653bc63da8ef0a38700a401591c2a33300b4014800d0016002446488d315262bc42f99198a37f1eac8df51b3930e2a7a045c08b001a00240058881003600340058009119246cc5494fa3871e0e5c7d151c58c9a23827d1cfa315b5470e1e683648117022c4648b0a8117022c006800b001221fc8d9801aa383108c1fe51b3801a002c00491b2a37f215c3a48958a37b) (q (ReplayFast.packedGroup 6 0xe541a94b8b879e0d92166c2cd059609c25c3c32f12c738cc53c405f92c62e8c464805e96f70e4c10590211b0e29ba5bbc1f704512dce15c881480bf2e6c02f8eff170d2dbe00a80e496d70f3c34780db1f092d8e5328dd722992176416885c96bf0cbc1be4b41865e2ad44f8837c962f278467f8fe2962b1d1c0f2875e938327041204acb93c20d4250bc37d1b9a09d2509c32f19c925fe00b80de92c72e7c02f891d170d1b6e51381c10ab50f9e6eb835886db1d043c241ef845e07ea04fc8e30c49027614b829503ea08b204dc4bb0a310266373865b1a5a01f67248fd680f71064197835280f30bdc677406189c22d0202fc06100be2dec5cf807b00f201f436d8689173624647548ba280c3017c76a8b7a80bf2e7c02f80611746246436d86971735025e0d1863c811b1b0c264861280c3017c5cf86db0d2e2e6c030892d172d018603088d1171d0186030809900be1b6c34a8b770d2e2e6c58b85f30c9a2e7c04e809b011a22d440e8e45012e2e2c3a4883d172502665cf809d01321ae491a873a812f026c04e88b5103a13fc3ce85f31c8a2e2c41e87dd0ed22e4c5b18097149229c45508e4f0f0e2384371823b0762245c5b5846716e5025e4778d891b4e2b8c30a8901016e0d2c2038f00811b017c36d869516ee2c5c27f80610f3a1a5c5cd85f30c9a027404c809710aa3b6477a87830dc629c453b8d3b0e7636244ee8aa50d7218fc470861501d20e3c05b814080c32c5c02f86db0d2e2e6c34a8b770be619345cf809d0136026445c88b7103a215443c88731db22e3c5c984ff0f5a23bc77a87830dc629c453b8d3b0e7636246d38a7d15c6277455286b90c262014401863f11c2185448084c9098207bc1f385b30ac2027c733836d142625fa02fc5fd173e026c58b86310db6017c5cd86a1125a24645cb8ba300c22e3c3e788791e6501865af8b9f00be2e6c48c8ba312622dcc4b1892d172e2c5c2fe86db0c621a8432a807b00f201f4030879d0fb63b5c3f488e117162d8c5508e6514ca36246ab875d1576080426384cf1cf247e4750406196be2e7c02f8b9b12322e8c4988b7312c624b45cb85fd0db62c5c31886a10a4217cc32a809d0136026404b8f33117221544398ed9103a2e4c03088ef0ea6023439d86b911aa2dac0798acb142e27bc5248aa10c7e238427a87af0ef6155c5b1837d0eda0cbc7398296942f362453e8613100616cc50b4acb91de3abc6d78a4916de369c7838e5c811b2e7c02f8e4b1735017e36d8b170be62d7c32a8b9f013a026c04c807b00fa017c349873b16ee1b8c4648ba312362e5c04688b9116e20744658b8f1126393c41e8a49171629943a087a31ca502363ce8b1716be195458a808d15961a4c3ec87e70f9a2ddc5c58b63171e467c27f9175144149661cd80c508320cbc8b19258a4c7255c52d86f0a4c303c4376863ca0b716e482d525f843a0d9a92ec4bf0edd496e0708366a4b3111469652578aea1ab292ac7a90e92485a929c16508054946411875ea49f04ec073524d846a253291ac07b00f201f435e9235170d3ff632e8ffca49717cc7fe524982ca1ad2923c6e3248b38147274e65813a026c40e88231cc9397604d80991cb9490e1c98ab2a4832994524523f86620eac559523d866e417a91dc3372473280c4f78d2ca46f292475752358dee2e0a84bc333212d48ce0a58149015e045a918c0db0c5148be2ad81c10ab948b642184df1026172c25e522b87720d8a914c32711612cb64628b2ca18f33ac8635227802e0382912c2b9103148761b28361031a4872911c361244310a4215806aa43f0d941b087710ee606342d0921d85ca01aa68ec80b05c634744e6521b87fe10140c882d700d545d66ad8e0521a618ec320886b118217e42fd9174a1a7356c70290d2a4330f441e9804aa42f197c7fe52158b460644035521382fe059a908ca6713ca452c3b0520f853e2022906c5e90d0e1cd2746c8351d19072690584a3039201aa905c32509412a665b58011001e004c54c4a8393be2a0a904c6cb22b1481e9028c4f124a3352902c91912623142901caf106722532543c05d150e20e2900c0d501ba05a28add15b0d6147fe5af80110026003c52c51fd865e0e441bc51fb831a037a866d0b506f20dec11d80f3177542d664190cd184d35562a58e3c895b12b485a400980123552899c0092265454600491509b7300246dc502d801240b27e5c0091f953f1e0048fc69fbb00247ee4081801202027d0c0091f413f160048fc496430024590407f801201fa01cc0090071020e00480828077002401d403d801200f2426c0091099273600489cc933b00244ce4f2380123c8a6a3c0091a8d354e0048d529a270024689406b801201aa68cc0091a3147e635c8ea99706027404c8ea8a3ef06440c2840090bb0e4c42e51f58b4213b28f9c68f01bd47c63478142a3df164c2bb51ed8306059a8f5c2d5057547a64908a90a3cf061c25251e5831607728f1c36306ce0f441144d03899e131c68151e183b61cea4c0c8710f35158e6b385010ac626028efc63f0b6a18f28eccd5715764762177c23905de1e128eec0f10c7a06740914ae98c7a2ba409151db841247661008d04a3af17cc30b820b1626131c1aa835911860cd48da875f129a0b444b851d3865e235454c4b13840a0ccc1aa4b0b877e0e3200ec0f30245) (ReplayFast.packedGroup 6 0x3ff29a8c0d706c54d3e217842d00d54d362d0806aa6971ac4356815d0ade01aa1d9c3b3175a0e745d443b387660e8c60351478e7e451c39a534991ee30a29a3cd8716494d1616b82bea687041c0de534187e60fbc19e833f082a104c682533f8dae267299ec21506c14cee58187411b694ce60258554a66f0ad4008533594020faa12ac255048e1fd2999c427084a01aa998c32f15c54cbe1b083df06cd2b2e4c38acaa65b13fc73b532b855a0ff2994c87510ee003a993d32517b21ebc65653258f421ee45ed4d1d996a1ee45f1405f80be34720e4c05f0391485602f9214a433017c90c521b80be486a90ec05f2439488e02f9222a43f017c90f400980be00228a8c05f22a136e602f8db89f97017c7e54fc780be3f1a7eec05f1fb93f1602f8fc48023017c008400f80be003a009c05f0025213602f884c939b017c4e6499d80be26726a3c05f1a8d354e02f8d528097017c025404d80be01326a4c05f1a9101ae02f806a9a33017c68c53238f4208346ab82d106a14c863a087a10eb94c7e02f86d30da201aa98ec67b0c554c6e0c490b29dc7197477152518e86494298cc2e10459421e02f8013210d3c3602f870b0e1a3c3298bc05f0446454c3b985a124394c566ad8cff25d2230c1be5313982208ec65053118e721cf42cd85eca443017c910530f85c2064421a530d85ca0b8c1b4530b81ae0f2c1b1508980be004c8445309830a49aa983d307125a24bc6525307994e24cc6654ddb925a24c46254a05815e043a4f1c1bb13c512266ed908c85970e4c11d87a50e82082c3b08a6314da356c67f896113d60db43c3837906fa0bbc138835106aa16dc0d182cb091205dc4bc8a04a187430c31f53058c5218b434384eca607017c36a86d700d544ee45f913a924f33544938ca8a60324a462752ff8da21ad297ecc9d11da326a97dc81910260c1c15d4a1580be0044007801314294be64888812a5ef0e7477252f5860a0aea979d20719a14bc63f588eaa5df017c273906f0ede1dcc5a785a305c601aa976c8c918064744975cbfd12363002974c23b0f621e1a8e8c3d723a14b9e27f865f205a4b967798640817b017c2b7806b0d9e055c35840ad9296252405e815101594b8e00b8110a4d706c493552e19232300296fc6690f6e133429652dd82fe1cea96dc15d08054b664308bfaa29b1fa48a652d7809248ca96ac6010ec14b4e1d18be6a5a308ec11e820ea59f083c4a989baa59b076439e52cb8fd222e2676c74319d94b26235846916cd4b1e19b8ceca3670cdc8d952c5836e02d2961c81d2583174445746db8db64afe02f828900954af61ed8f84a12716ec8494eed88960cdc77652bb88960cdc1c052b9820201fa909c1b10166484a95bc91d18054ad6444887725254ace48d8bfca56322c41698328a55f017c39581d7133a22d2956c29910094aae1248292a553247c5f55281899a4a02953c44b254b280c55e890ca54717246ec52a185c20ff294fc4ff253b2184762529b80be15d42b7815d02ca01ac68e8080a533017c349891f12362fac5fe87e50bd22c041ec83d700961b6a94bc05f0d26247c48d8beb17fa1f945808f3307b20f5c18f804b1fbe2d9a94ac4cd0ca217cc3a08e4f251a29227d5c7431f554a4e5fe92919236300a947c4cd0ca217cc3a084ff0f464a345248a711c9e24143c1528d94ca36243ae88f90c254a2e27f88231d894a2602f87e50bd21a4c580873507b20f5c0258a270ab64a1e25b8e38a50b1334941c4ff25031e8c762527f89261cf293ec5f30ca2391293dc7e50d26154a93ccbe9066e2f9a93bc5950af13a1e1c88e86a4eb30cc6168bcb185e2db46028b2710b949ce616820b17952d5e5ab8bc8a4e306dc23d526f8d6e1ab40c28166a4db0194370526b8166059a934c7a30f3e3182933cbfd17de2fe477e8beca267017c0079132a4cb1d0403152558bea081468352358b7616442f7522d88661adc35681850b3e1b82766d05f1d99070e06283a70385480e0c68438a3f317cc3278e77118e140c28089f71dc947ae19785f301e6031432a83951a5a27bc4fa8d891b92277430a86b915d1458e8b18d2ca3b7017c0088013001e2a5a8e1c51f235f15642ad859909e1467e0fe8dc0a2fb012414b514d80920a527d6c30b1ce7017c73940278756009a245c65f09153a8e1978ea29dcf1fe47d6488d904e3b9a445c05f030201aa36ec88b0112223236cc6d900ce1b7289dc8c32405433e06290cea1eb1eec87a40278f76009a892c02323b5340e0118d0289170e642454441806a110280cc0232031402601990089ffb1eb47fe50df90ae49522b2c565245939c632f8e709d470e5475141c581220712808caff2021425642391248f6b1ed486f45d38cae174a55dc7a515753f0e2e68fc29fa31f0c7e84e998e923a62826c7a5212940b63d4917c88ff23d423f4f07877e46ba08fc8c9023d03fe0cf80fe9e030c0c826409b8b86026a77fc1f723d53b66059913a9daf15642de855c9dab017c008800f0026293a764c05f0022003c0098a9a9d5302cc8e14e7997c2093c65e4dd980be3762739c0112059399e00c82269ccb267c5224e5d83fa12fc3bb4e539542375c5374e4b866e0df26e6c44b1fc5339600a821d1e452e8e20c8b9f87223b225cdc0b906a92e5e56483fc939701044e58eb89727005c0b34b8f818a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f946648cd5196e32346608c1f178a13fc773823b01e60e7c98a8a62a8131f343f380892811415655f890d123a4152a17ca6714e650aca16d401284150ae6578c81195a316c27f8e98a8431d847738bfb04162f720efc79504aa077ca1094298dea5072a13c8ed11e6331aa12c4911169248e48c8922a8470f2c859542184aa1e548ad81df02ba1ab42b385c70b7601aca0fd11b25e5506e6a28faea0f741ec66243df995e218465641dfa2b6057404380190e1633dc2b385bb09da152c2a687e911a61cd4238806b08c2077c31483df2466426c9fbc21924451e5612a80190f2a1f943ec84ee8f2b095400c941f0fb61f743e284eb00d216643ca93f70e0a506a9fbc255283e1e5400c87db09d6164c3e287dd0ed6022435983fb03f6097422d92f3a7464bca3cac7db0e1621fc9fb8794a83f095400c84f1086613bc03485990f9e1fa4a0f493d99a232a449e8c4ea83f1ab4382870b28371734a0d541da83a5066a0c8cd11247248c654541d9956334c4978cd4a8370224a09845b11b94f969f29419923224746535417998a3b9c6595413865222d2a07c1fb071223729f2ccab125e334a12ac08904aa456c1fd88cb27ca4fe63b587e1280d4f9612a93f91196456c1fb815d07f64f941f28015097e504c38285c50dea4894a0b854b0a9a1fac271862900d6503c10c88cf27fe0b2aa0bc79d27fb4ff4493541587a24cf29fed3fd253b2d6c6678cbb198632c4643940b2539504e12a93f91196456c1fb815d07f64f941f28089010e006400a84bf0d5a159c276806b119a152c2a687eb0c52503c10c80df119e120c165910327fd0b2e65a8b55173a32fc5f18c1d18020cbc165541199aa322c3738ca8a7e34fc4640485d97422d645f28cb71982300c42e8c1ea81f022404382e7065a124424a845b1f3e48cc06f53f984aa022400c93f90fbe1dac3e387e109d6164ca04540d990e333c65d8cc32816457e430915ea1bf31946668c8b198e32fc86f8bc2a81732ec27f8c60a8131ad41fd9407919e09740fd53f984aa4f9400c84f1086613bc2cc853b0fa64fe4a02c6f528074ffc493c9271999500673a8caf0e9232b29ffd3fd199e247465253fd92364f829fdccab18f6193c64653e383f60e2412e53e1926632aa3c9cccf123e312a3c7c8ed11de332212ad3e5010e4f843b5878f22b6139c27483fb07ee05740fd806b0f2609549e482e706421fd23c7d3f327c24f8c3c753f9a44a1b742e7478fa7ee1dac9f2801909d61e542c992250d661b741fd878f03f54fde3b580890032236c35686b111ae159c1fd84eb03f61f8c12e53e18032456c9fb85670d5616ec9f084eca7ef4fcc35653f599b232ca9f9c6f5260d4fc63738c9ea7df0d841b383cf01c14fb66668cd5124233429f2c8c927c924fe6668c4f127e32a29f5c9351266310a333c66727d62ec432d8c6ca7d7193c32a8bb68ccf31fc634866717654f969f2876b27d6456c27384e907f60fdc0ae88d10fea07ec035827f05cd4fae9f2876b0e1611c404488d127d61f8c12e81fb07f61ac29f5c01909d6164c35653e9999a313c49d8cd0a7cf30046ed8bfe8f2b1dac00c84eb0b26166435985cf07f6146c3ca81faa7cb1c2c46887ed27c7151c9f0c54b27bf1cd4983d307199a334449c8ca8a7bb1be40d68736a7b715149ecc59909d54f5e2c086c6a7ab05740c68402a7a734e41bc53d182ba233435886f30e124ddc00791411246421a9e7c06b0ade3f129e6c815107e267496dd22125b54f2e0db81b108094f261848482a78f06c40598116a78b13fc2f9852d1ad626c29e1c06700d210da9e0c7db1bcd4efe332865319561bcc64653bd871e2384903866d07962f129ddc447089233ba9dcca7d14e137561d78dd4a76f08e44328784a6f3076434083cb26f212a46fb831f064a4ed439c873d1c46179c027806b031e052a9dac6ff0df64dda9bcc3cb0d0207649a7842d0bce448c39e92150dfe1bec9bb831f094e4de445a537780224dda9d9c5990b3e1cfa766c7491d994ec618d93af88c6129a9d6c3270fa20a5292ac4cd14ca36247408d5920c2186c92a8612a757456c76d86b4a75324b466a53a7916a22bc17d82d30fba0ca29d2cfc5133a431a9d1d2052743313448f8cd2a73f135c2ab859109794d46035934f26a14aae10a92aaa73b1054480539b8f064e666c088e0a72f167c9a74e238bd2388a9c7c687271d4e5619f8986a727085c6a84a0d843e0da222cc077141a11629c8c0db26394e3e3e492eea71b0f041c6538b809a0a329c4c62b169e037a9c3c31b0519145628a803ca70b19b43348baea6f34dd49bc538388b60ffa9c0cfcd09494dfe2f6873ea6fb24b4667537b85fe22d29bcc1bb0b9a0c349bbc00f00262a429bac5cd03760c340085373916e22bc16f8328a6e321e448b536f8aea4bea9b6c013001e0044551536b926232fa9b4c965008d4d9e025855aa6cb01ac27486249b97372c092536385b60caa2dec5bd0a2d4d8634593030c514d7e1b28363163644d49a7535d844a48743ba4d178a1a192a05ec6f901791aee1ea81d90289070e68b80f31d723a8c35e86bf0d76070c1068420a6b71e841cb88e0a6b317cc73b5355a6aa12940c5806b26af0b641fe53558b460b7c035818507fd472e1eb84a109460c840c5806aa36f21a48e550eda36e43b29a9c8610e92) (ReplayFast.packedGroup 6 0x120ca5983e5097e1e7427884ef00d21f4c3f582291f3e503ca0182cb0dea246ca5bc00f003552d646794aca967501400954b18cc631faa57ca9723122a42a12c1df166a5144a568fa907ca10cc13f946d097e1e743f287e70f9a13bc279804f002601a435a86ad0e0a1bd42e682290dc622d4194849508b63e7ca1293c71ede0b2c0a09431293b2474a4e8c6ca95b3ea4219827f28d650a4a55d377294b003ca51d1db29332464843546b88661ab28b8ca9722e22a42a34cd451dcd3ea6219827f097e1e74238846119ee2a647648013001e476c2778a8f1462208c7d48a631ab624c484387e50fa61fac00d90891daa08ec6875451966a10cc186845d08e60bfc23694510d59339e6738c1b07223132673ccdd19cd5146a3684bf0f3a51a4a2892f30fa61faca3554518fca1f3c3f49450a8d31e7445a949925e6232ca3491e39992333ca418c8d1982319c5318d5b20592cd68f18b349273333c655893919a52cd6219827f29465294a408b350d5a52a637a9429294f1f94a0154a588661ad2a51c43319ee528635a8b358026003c59a84f0a7c333549f08ccea93f13fc9ac549d923a31646508c9f252a31faa4dd4290026003ca45d37722e2476aa43d48711ea23cc6185487987223dc66451e3810a10cc0ef86b5057e52042a586ad061a51b425f879d290e524c489948b08c64fb43e987eb28e6500c39f86f3091e075c0b3801709e201a48f19297186e32d46638c79199a30745f18c8b18020cdc778c5f31de14a5e48d9445252d0afe05882bea9331bcca01548b88661ad43568913010a520425f879d25e61f4ca45549793be231aa4ad43d292a24d461e5495a87a17cc49a8c3ea9273f0461b88f7198d524619b948f8be646faa46ccb718f6319c66092951919522e3f5946928e5437665a8cc721ba33329f6d3ed26fb4df466994899236332aa43c30d05fe51b445a548598be19a463954839f5e3352a40c4ef09e6005c59a546d8a8e166427954678b3222d2a31c06700d210d212ac53b096e13ba0efc1df28ee004412a94630ed651b2a31c25503be51dc008847308ba0bfc186801928c651f4980d45726023352a2bd46728ad51fe65b8c03183e2f946608c511f6a0cbc1c98419156551f63f288b50b3213b2a31c25503be51dca31425583be51dc00883051bb209543b581faa8f731946638cbf191633345e192e718392b3665d8bdf18c230645df8acd190d51e6a3c937d92324df2973c0f325cd51e666a8921199951de0dd947583661ac2a39d45908c6503aa38c8b50fd9207e5ad881f196951be17f830d11690956a2e808504aa006400a93ab02ce0afc0339455a88e13b212ac1df00320954a2a876b28b651b4008816303761abc76d856f057213ac40a87c90fb62242a36c30928cb0acc0fd545b88e611d4008545584aa077c00c84bf0f3a13c421984ef0b3248942a594550376004422e847308da516ca3287eb0fca51aea079469a8ce4c069808ccca8cf246c3c9481f998e207c66654658376518e008847308ba4bcaa2dc7d325e5515635781630022117423992f30fca1cd4a01540f97ca33546608cc9199e307c7d7823b14c6356c68753dd8f1e515212ac1df281e151c2a5945b0ed61f7c3ed82551db6517400893dd260d517e7b688f5186d517618683051029095612a945f03765172a30c6f7260d517e357815728bb00446ec830503f5516e00c84f10866019c12a545999aa515e6288935199d5156a138cd4a8a722d498353bfa77e31eaa28c8b50fdd503e00c84eb00ce164c12ac25504ff06ec0d986ae84ab00540b386b483bf077c12a827f0a96021c00a915b057e18a282ad43b01ba086403542bf8302059a13fc1df04fe41543b582bf0dea4fcca0e42bf9f2a021c044848511b200548ad8167119e236c03282bf281d513e6718c631912195c6535055810e077c00c801509da019c0b3915a9a5f247482a8d2f285551366468cc11d26319aa25cfaf285a512648e8c9ea56f4adc5fa427f84aa077c0448087002a1c2c67c86ad22b6159c0b380650302060c0bf82bf04fe511e2a586289beb0cc46fa5445998630cc6588ccd17be3064a20c82316f710445bd427f803213b43b5944111a2232413f87f4a8872fe45f88bfb205a2fb213fc1fb11aa0a0413f84a908f551063ee87c50f2b07ec46a825c84ab00643ca876b04aa159c2dd85c521764f7e275854b0fb64f7aa1fc7490f0950f663a85f3190d50d6639874918e14f8e9898bd684ab1e543b581df010e006400a93e304aa42ec03381670d661bd49f9c7d9280509560ef825527e650d2a1dd34f28730ee41b05437984e17cc6125435810e006400a86b302ce019c0bf84eb0a96151ca044255810e077c9f18795003200543ed84eb00ce059c12a53e38f2a1dac0ef80870032005438593e302ce019c0bf90bb09d6152c2a387db28131cdc983479583be02240438019002a13c4219806702ce4f8c24288cf03be021c00a801909e2019c0b38794a7c71c2c3594795886633dc12ad4290d65077e044825522b60fec0ef876b0fba1f149f141df8f2a456c1fb8255003210ec25f879d03be1f943f387cd09da01a42c9922519ee1ab437187050dea50240fe822f21ae233ca18942720aa319465a8be3183a2f0c65f823b073e01042445055a0aa50cea008a6714e61d84a15543198ce)) (q (ReplayFast.packedGroup 6 0x3f0c009800f21ae1f7c3ed801b23b606ec007892d210d473e24090c728ba077c92b90d70fbe1f6ca3a91cf1f2b3e5400751cf952e398454950d7a9ee435c27550c783be12048e79477288e52240ef9477218e530e24288cf2935431ea44848128ee33e48ed81df0902473ca3b948919f2004c0079447122a1bdc8a090c72942458454954a1802653ba863d0c71025511e35686b121920afca235489a8ba120288cc3312231501617f830d116a4fb29efccd3291233428e7c43304fe2cd48e78fc30d59473e21994a0a1af01a497d4b35861a204a240c1df09021dac59a94c321ae473c27093ab298e0594489949b0fb252ba8e7c1df09021dac59a94c321ae4f7c3ec87df29ee49248e794af00265014a6351cfa492118467b8ec90026473c8ed53df83be12043b58b352986435c9ef94e1a936531e69a93eb0d594f7e23093dea987022418282ff1db6492435a808107ee057426f94e0a957003c2e29248a7bf435c23993df0e163c34764893123b54f7e23990d71a6a4fac67b8ec923b624c48434b35a1ae1204a7993df166a233c24280891db652ac46694c70e2552aea5594b98d124fca59ad4f327da12049ef84e909ce1384a798b3521ae1dac0ef84bf0f3a1f743e2950f090a0c3417f808129721b8c763941d0de652ec45a86290ba21cac05b80cf1ce20f8425484072986319c646865d1add3b1e9a78ec6a973435ca5c8484aa1f53cc59a90d703be118ca4d81df166a12049ef84e90d5a4eac76d85c70b764fac0ad9503a23601aa6b6ccc518c632f45f08c8917821d2443084ff1ad935be6698c6717ca300c6608c8d178a13fc6ea80411add41e662f8bdd1972321483c8bbca7bf53cca498b3521ae12043b5843b0f3a4f7c24280891db6540c3ec87c70fc21f7c02788e511c6233435686b50dc60afc9e39195028e51eca47891b2a1554366638c1d197e3c0c5f1550b998630cc6438c1919762f7c5fe940b06621d24430950987263c62a47cc39199231ec6678be5180633046468c1f0662523aa81d4f321ae4f7c24280891db60bfc1868b3509021dac25f86ad0d6a0afc8ca93ed0dc6524c3ce87db0f8a507437988b50ba25414a838c7718c632243289502aa0f2464a838cc6aa0b53e4a82550798f2322c65f8c650be64d4a738ccc518c632f45f08c1b19122f043a48e70aa0731dc61a8cc518c632f4644950317fd541661c8cc918f6319c6018cc1191a540e198874927894f7ea798b3521ae12040ef8463119e526c9ef55018fb64fb2a7fc6f3283953f63e293eca9f719743298c52a9f3539c63d54f78b2612e427554f3966a12043b581df08d20b04a7984e709d24eac46889111192244c3568edb0b764fac0ad806b22361fd419082e7091e53d639d9306a9e7232448993df8d5a3b6c2c984b90b764f7a85acc0d216a2f4aa78d34f06cd53be4979140a9db442475354eb986a2ffc19883eca9c30b9c0354b35966a1204a7094e98fb24c02a73cc670ca23232a71ccc918ce333c6468cc109fe17cc3a488571de9538659a92f2a0f313fc84f4ad1a0f22b4259ac913166952fea1b8c21184e30146118c2f1796122c5d554a398e631a46058c5318e22ec49738c74a8e3476c8a0892f1e194ff617f9452a1af021c76d827e966b235435886ad03663b6c55cc08908f512060ef843b097e1e7459a947709024eac0b2815d27d61ab437190d708ba11849ee947129463e8437a93770026476c5478a3111963b9c76a8a6310c22ae27d0c4bf0f3a1c4c7d085cd0b7e136426e806b1196446c9fe54a3a83a1bd4a519376a8e31bcc38293770026476ca19c91d1529435e59a848103be4eac0b293eb0d5a1b8c1fb815d07f651dc21d84bf29c2538c241852501120bfc04084d909ba01ac173947125e6232c980940103fa4f743ce87e7116a08ac2e890d7286250cc6458c1d18ca32fc5f18bc31ce308ec7385433a866247c55f94bea9cb218448654718de6235ca2888cd28e1538e356847319ee1bdc00991db1d9224dc54a54e188e2536aa6fd37723b6537648f8ec8a9b7233c97953eb9db612e40414481966a51dc9f5848128064fb4a63c689298d532e9398be8a993299c539875d285552aea5586aea5b34b645fc4481966a51dc9f58481090a0c34a5c94cb05fe5322a6cccb3198a33446318c89197a4a7e411929ea987246461b8cc7183a30046458cbf18ca0cdc1cb88610cba13fca618352a9af331c60e8c01191632fc5e1886114263ad448654d5983e0e5c60154ab857e18a2240d4cb09024faca3b8463119e535437a94aaa9ab2cd4a65920d21921ab2a69ccb719aa32346338fb51982534627f8ec4a9974faca3b94cb090a533e044830d05fe5092a65d3eb299534bea2592b714c629b46ad89eb1a5e533665b8c39178a2f941d58b24a997233ca0e4481a7d64c0459a947727d61204a5c82ff061a0224a1294c9a976531e31494c5857e4eaaa61d0d313c15306622891f196d52fe48694bd9892218462354bb8e4e22d2a5cc089296b3b6c35654b3896e145a059c0b30221505e48c9416a95b331c4308cbea84b514445a53eb92265092652d3eb189624dc652546b98b6304c6578cad19024b9c5dc5455879e0d8aa28c5470b3217aaa12cb35275606cc15f86ad0b2612e4a2a4fa98be63bd259ad451166a10cc13f81df1f5252b4a12946b296a) (ReplayFast.packedGroup 6 0x4db400791ff23d62a72a12c8d51d8611ec9a7927f06c14fce0168431091a11dc9f984e7263e2344a1287dd260d509621887f510e6204c40a857305a650929f9c477005a431e71e87db260d376e49791da8e430ec49bd448d802e15d4863443188ee1dac016859f08761e746ed86e30376547c26d84e12a42521ca9387d90f8e1f84027952b27e61bd436787250e42004c035830505fe0b9ca96843108c61234a47950b2466246ca6b552d919e4d3c23e552b8de64fcaa94cbe5180642e45e25527aa42547c6ed802d27da06eca0e95258dea1c8ca378012aa471b3c035551f805a11dca8f86cb2a424fcca90802d27fa547aa90c9131bb5547e6ed802d08ee1dac2cf8e3d21761f6ca8ed46127d9522663c85f31915376e01694891bb5546e1b38361077a0382a8ccc771912318c3288c77186a33146448cbd17fe17cc753874906624422a8bc919191a300c5f28c7b075a4dea88cc919187233045e28c0318ce31ec06283af22323752a87d43b25e546560c7819106cd376e0168ddb232a543ca8ac6cb280545860439160aa270eec1b2550fa32a00b46ed84770d961f64a0e51959bb6465446490dd0059529e61380f31755510ea218bfca8e7331c6328c8b197e40b46665195805a11dc6ed88d528ae4c7c31186d309ce1b2c3b5843b097e1e743ee87c50fb2013c469944f28e61744a2888ad011216ec23d86b702ce49ac8ca801505820b9c247848d028239c47f288e1154a2a7c5128cff216a529c4978c65218a32faa53cc59218a3282a39d31f294e11a4a549472a94f515ca37847aa7d3234c28d4ddb88ee1dac016859f0f3a38f46aa90bb0a8e1f243f187db1bb64fb29e8c66d0ca62eca9bdcd431d4d376e2cf90bb260e1b3c9e8937b28ae0afc35b8edb011211ec39e81d90926123c1b080e6926b376c49a53d191a64c1c35c937b08761cf49f4849303b2123c1b493d1292a31e46458c1d180247ac5e15495925a31d45df943d1c9a2ff29f4d49327d252546ed8c35198a2f8465e8c1b1996514e19b91bea7a331dc6448c1b17fe47ac5e0537b88ce2cd62408cd1126b332c49a8c4c8903376c627893b199911e61de836488ef00b4240847903761a9459a847719d639662e6801288ef120401684790d4a2cd40dd937b263e3e4c365859f09da151c23b94030d9606ec3858e5888ef06ec7c987e5293606ec48a870b223611dc23d537b9c7200647e1801288f300b487793d10d9611e49bd94029f270abc7c98010a6f71b2c3f2941c88f300b49e8847926f539668ed800f1cb245029bdc8c921bb1b2c9834e0d8822102c5f54479805a120487785470b3e44044398ceb09e21b2c311931f1e6e40e488d88c908ee11e423d9271036602d403f447990e64dea23bc47908ee476c0079141125e421a240c02d09021b2c86e94a70376514ca878e0caa234d3c1b1550f919a514aa53d0dd005a12043659453294e00b4877c59f219243bc27654f3a9e632a44958c4ea9e7247c48e8c42a8a700b424090dd27fb1b2ca0e51618112121286ec02d09021b2c2cf945303762454385945127fa4374009800f23b600448a0916109d924fe652893ea7fb1c2c48a81bb27fa530e8ed94a11e19514e01694532913005c25c90c6a8a71204a2b802d263e1b2c2cf84ed0a8e514ca3988c9291252a498354ab9952196464554a990fe446aa44c8d508f551cea2b8edb001e431aa2bc08703663b6c35b5453805a12042a386cb061a437617f88c928a538363898089119e1212534c5f314d11206016859f09e638e4a368433097e1204a4481bb1c1a52a40094e0d8dc6524c21d879d280a1f943f587d328e65004a2b8ccd21ba383465f5457a802207ca49945727fe246c23186f3186632c4a1e8c1929330cdc8a25489805a4f462198e3921df005c863c1df0d6d3b0e0d6873c8903005c0ef89130d6d077e0c281b302cd00b60ef8481218e00b43b5945d1d861384a3b84e709d25224a4c94ab0106526c3ec87c70bda224440a82b100d64f44471871321de18a2a4cd48928ba34d49a586b101060ac41fb881505ce228c3c68890a913244c9a582b112222052761c481005a51740ef9489293206ec76187df29353b0ea4c81bb090200b4a2e948903be53dc40985cd1d86526aa4cd489090200b43b592570d5a15bca7b90bb2a01522648990c708ea1184240802d28ba1dac0ef92571a6a1ab40418a970ade53dc85d87db1bb6421a8e7d22106cd00b6a6191cf28ee431ca4c9489295612040ef94f309b22a4454b802d293553ce86486b507f62062a61d477218e5264a44848108c2245438586f71d9233ac8a0893723b5217642e8ccea93351dc863848103be495c69a86ad0102020c86491db29862a4448d801b0fca5262a61c1df0902431c69a92570102020ca3b91db0a96151c9a582b108c2205443987351949473e863848103be10cc13f92490d5a473c40989150b9a004c2778083293651d63f287d31121473e1868ceb0101431e86391cf09c2077c27394770902517427494751f86003c54b94c3239e51dc24090c728ba077c27084e709d251d47e1800f122a1bdc40a945122820aec16988b51cb151d6a2e86b10d5a3e540b3857300ca05fc97a8815152e51d4548891915263b0e3ec8ec2a8eb3e54356857310e617b400d873b126645028e7c481218e51740ef91cf0376))) (q (q (ReplayFast.packedGroup 6 0x533a238c3e910e600b467c84710a8e533c48b911b116a1c3418f881500220aeaa67c4710a96151ca67893caa2740e403f5279857e0d9a840cc8b197e393c6324b1d9e2249e22a6c44b181510c60da82be84fb23643f983bb2a2609f41c643e98a9a1e7458e954d0862152c2a387cf0fd20fa267dccb3198a2f846688c1b197a54dc7734b2d9ab633fc596878687d3500437994050dc6521c25f8cfb25e61cfc0df81d921022c245a88b99186a32cc6628be119a232f46449417104621845318ec51b06356c53d85010a0624348658805089a0fa44a485fb22894206a008919186e32d45868b55173a32fc6638be319162f0c43083b50cc223845508aa5153e2a9c5328d3b1b0638148ba8dc90ec20db448685010a0609942279009210204a267dccd3191a520c5f28d31154a4bcc39f81d9178a0ed433088e08863153458e954d0de61bd437c94050dc6521c25f879d09da019c2cc954f2aa61f44a00843125e60c9c45a88551d622464a0b8c63197a322467d8a629d63319465f8c8b2a8237fc758890caaab2ecc32e8bae8863534c9bb88550861554e37a86f90fe64bcca9295518022526aa92c87d2a49553e37a8edb0df223643f986b524d654c478392f2aa9b1534a0e4cdd99ba339c5f35541986e112c60e553faa7e112caa04b1d8a9a54f4a0e94052a851c760a58b1d0e3a051aaa5d40528394a2e6598cc518c632249458cbcaa9330dc6328cbf19a230746458bc3066e112c6ff83a31a7a34b2aa3cc3719a230746458bc3066e112c7ea91a91a593eae48c8cb31f563312aa2ccd3183e520c5e28d31074635c2aa1c54b0a8e1cd2aa0d541185954fea9f8c12aa833eac618553f982e3f4c7d3553da19213b42cf86acaa77082c600454d88e2152c2a394cf11aa00b449e854d23e254e64409525863e22d28f8c70b0e1a530a2a6c8d30fd21534916891709c6220443f88a325fe3b6c36986230d6e4f1ca9295310352129c8f883e0aa63003c0b35525a69e508c7a084a4a99f1bdc39a94058d9638e297fc6ad288e021c76d4fa18dee24f2238c8d1219213b427787f300ce16642cf92ff19ee3c540b3800f110210c618e88b4865b10f4622402d897e1e7421d802d0b3e10c41968471097212dc72c94571f421dac26d84e10fb21f1c3f088cf11921b74027940500ca533c0098483084a3e7c37086f50d6e173c1fd85d10e5a1cc41738491119a48cc6528635123631e46328be3183a322c6008bc30726194450980f315d918d665d8c6117be321c60c943d0c6a2efa42cd52510b6216465c5525997621846614ca5994a300aa67c45d26013e86196802d2a4a1b2c9f38431065a11c40169525119e4c7c31186cb1cb2515c00c87e71192533c24184251f4208aca93c3cd06c53e860169525263e10c41968471119e3964a2b84b9096e232436594cf090623343698019002e3e84a985525886211c472c9457096e12e4196802d0b3e13cca3687e50fa62324a0280650dba1b84980845d0026542637a85cea80b01ac367940288e300b42cf832d08ee11c43b590bb0d964f9e4649402994b33046338ccf183e32346648be50e9213fc42b832f2a1111c6016859f065a11dc21883e5097e13c427686cb0c461fac3e993e7280611c42308ca505954f9e91088e506c511de3ec87e509d90cb623b940509c2136c3b584311cb2515c25b84b9005a167c25f9525260e1b3c035832d27d9244618282ff05cd0cb636780170d721e74239847108c254e400986b707f60fdc173832d0516244446993ef0b9e045c9f380e50e5a1cc40a18ce7126a31e46688c8b270a4deaa92d4050ed610c423b8e5928ae12dc25c802d0b3e549c367806b2a4a54c635b83fb07ee0b9c4569530aa4f5014016859f086211dc25c84b71cb2515c270941d08e6549c00985bf0bc21adc0c286e09cb312e440c945d19d60fec35b81bb1cb15016218940527da118459a553988e61c2c009552198260e5c5fb5405805a501421886cb2a425072a97c2b110315016016859f09e61f3c2188477097212dca3695270a965014916952f0d6d54de6fd8f02aa673f54a9a891918f254cc645553598f63234a99d3d126f554c6173946f1146173c009552fa5e6116c966952b11b950162188477097212dca369527037650a4a028012aa4f11cc23a80130e1621fc2e74477805a11dc3659527283954b63ee87e909d9515e0dd9456aa573b643255527805a11dc36584312a43118449ed5011279547e6458c01183a284c5e1550b8e16221c79b5501aa02313449b8ca6aa0324bc4988c4288ef00b471c8e3d0fb611dc9f65425a8ba0ac440a881927e715cc4484f93836e44ca48ac3e1095111de0168e391c7a1f6c3f185470ed63554218879d11a6167c35c84bf260e1bdc238846108ee24d463c8c8b19a2194c7f2937a88ef1184238922124460d9c1f181350e7910c6016859f08ee1dac218945d122a4fcc7c987d92a2a42ea563cc2b180a2f2c61c8be9184630bc6138bab04761b9c32b8ac6a7e700642468fc30376004a7c9c02d27e61b2c7c953f3805a245423b95011c794b2635288130b9a22426aac61d1aa93e4ea0e8915886200b448a88c91f252456352891510253e4e21884770ed600b42cf88d3091a4fcc36786cb1c7a35542a3806b28ba509446a8ec328ba10ec23d8f93259a4be42b992c91532) (ReplayFast.packedGroup 6 0x234c2a387e30fb63c5461a8cd1197a2f8463b8c89126a23549668c1b296a2f0411d83371d4e03cc1cf919714753c562cf86cf00d61b2c37b86b9097e1cf448b88d509024b340e894b51faa23845508d891ade4d3c1b38361057e127435b82e71022552a6b7d4952ad51ace78a83e9097e1e7435995b92b4e1f6c3e287dd204a5714a8795cf2832573c6b78c35198a318c5f08cbd1836322427f88610e92112c19b92f31e3243841c9839f0c9a2ffc9188bc09adf573c6b789192b825554aa355d181e63fdaae7ccd3199233045f28c67183e32343a483a10cba566627f9598ab8b0fa4ad387db1e2a53dcae2941d2b9b1bcc35655cb91c22a9469d95c992325432accd59911c157161f495a70fb6409478a87c50fba1acca49879d2b6a50643ce86b329260fa4ad387c50fba3c5481287db2b6a5714ae3cc35198a2f8465e8c771836322419b8f030e9217cc82f55c589d6166497995070dc63e2aadacc39199233045f28c1f20920cdc11d87492b6a2612812c8db2049543ea62941ca04b3c541f495a70d6600b4812941d09d21f143ee87db0ed612fc3ce950f25e635bc6318cd321c219348948629178203641e081d920fe3f2a870ccc5197a322463184ff1d3229dc6b58d6d0a5a1a2c0ec90e09adf35bc48c8cbf19162f8c6328c01198e21843a4865d27370eb4832c4ff273535be61c8cd517ca319c6468c03075a1974208833111c235bc550868b20c9570e45684a6aaab5554894866118a957063459230a04b3c54a0e83e92b4e1f6c275859929ee3c543e287dd2b721acca49876b005a4094adf92f31f161b8ca838c35198a318c65e8c7719122ffc19887490be6194499655bf9872334c6648cd519822f9463394f92092300c19883ad15c62a847595025a04a0afc35786f525e60ee4a31831f116a3eb47e480af0719518e7399133071949166608c7b18ce53e464690490c2e491451d502588f21a84a314d799af24092a62d4c52411125e1b2849706cd56f69a783c906c156ee2a3853b0a961bcc39b864b03ae49ac35855b98d66021c76d909cab6f0f842535047a08e30e2adacd3b289956c661b8c2b0d7a30920d8c1b9036156265528bc5144a4092aa6c91d185506c60d886aea093412463d46b387d21acc2748f152b4e1dac01695b1283a396c979948b102a5564ac486b12a9a446c16b83252b671cac252554d8576553418f94bb0c51522e43b932929155626ac48fcb055654c2ad8c3e90d6613a478a95a721ae50729d3d3a71029435e37c86b12a2606a4450873a8d670fa4ad387db1e2a53dc27590d7102620642cc8875266e507437c86b303521ceaad7c0d926c1396e2b98e5aab5b0aacad5c31705cd380e2b98e02aacf559c15f55a987760d82ad3cf1527d9569616e8436aadf53dc27590d710262064aba8067002a55bc0438890ab474d841f1538b877e003c1258f070636040c9c5559f8ae61bd43564afd8df22bf2ac0c6b10d6a1c2c76d5557994237fc62c54f598da31fc5fa8db7176d52d69e88c8918ee19545e053d1a7a231a43308bb0854b0fc41f682f30549419e47895569e2b419c38683e925ba52d44688085010e1dac78a86b10b2606a40b0951300fe20443ca87e30bda53d2a5ac70d010e52d296ec70d010e3c5435885931db621cca89506787d200b4ac084e909ce419c37b86b10d5a5674acf8cf90bda568496e8166ab43003c0ad9565aaca01aaacfc6f72b061ab2acec6f72b0651c64398916a0cf51c49834d7392aa419a56ccd7315b1566e8698a9ea8e351c467c945107d221ccaac8815116a4e9c192831f057551c6a3893069efb060c7be5471805a24f4ac186ad0e16514448788b5063e51c2acccaa52b2f34ec9745595986a33146318be1197a32246268c1b066e1d2427f843d25d20fb44ef8a78ab2713fc9745591984e303461f843d2169563e6048e4f1829431660490c518295606ac086f70d5a550ca7b558d89fe1d24ac5c3371ced479e0c691e6ab1301940ad80810575561e63f86bd18d15606ac09306ab0b128425283d51e81560e76d954b0e16245aac0c3e90fb653dc27586ad0d6a019c2cc870b2a6255fe44088b5063e24f2abec337183555ee07b8440815f02bc01c5579aae64f444705577818a475aab8c3c906c955be0b393370b9a1aca1f4c3e92ade55c49f6557590260c1c40c5573872e0ebc5d45571a80a1bdca9e86ad0d62152c2a384330e6e06a4a23556f87d24c1a8c4c00f23b600448c49376aadb0aacab68080a56b4ad4600556d848a07eaab5cc8b18f230046db8bc2aad30e3c2535567810a2244a89556591120aac40a556382c201faab0c21f06c1557e48d8c18aabb0c6c250554f8be6451297fd2ff275610c4314554b8b8e3b6aa31c36506ce518c24c873e88e330842228c0487d311c4aa5954f08e20fa484e90c90a965074aadc1d122ed533e37c941c87d3553c23883e9299e54b43f4832700ce164c277953d0d6a54dc7d88629265252eca0e555788220fc2a67c47107d2533c43b932910ea522e008948aa99f0fa4a67854b08e2555c2719447102a18a4a9b85732ab25534155949aaab34cdc40a55578866204aaa9c2af1031544e0ab81612a2601aaaa7c47125e5553603582bb01a60202a9bc6ad08621ad2a67d0c90fe621c4409447187d221cc238859f1c724c7c27685472236)) (q (ReplayFast.packedGroup 6 0x296601683e904aa34bc314869b01aa296486487f72a7a427437b86f51fe22a4c8f4801a9fe30854124946494b334bc314869b01aa037491884bf0f3a138c910806b07fa0ac415688d71526531c52c801b1546236437b866112425512697c6290d3603549188d2f1fe243243f9804d2a7a427449f86f51ffe496e040949a9fff085400882b3048a0c741fe835b05193fc631480dd0a8e138ca22922100d60ff41ff82b105520ab40b194e09a5f1a6c06a80dd0fda138c910806b07fa0ac415694af0dee531a34dc0dd09d2488403583fd07fe0ac415482ad02c6531c37b949a84ab0fa401682550b3e38e471e92210fbe1f6c1ff816527d509561f4802d1a5e09542a584ef0c8a492427580670ed644f47f88fff0d35191632286ac9fe309542a584ef0ed60fa40168d2f24923fc447486971e453fc601683e91a5e492412a854b09de13ac033876b227a24fc9794b7f8dea577a49fc6f70d5909561f4802d1a5e492425f879d24b613c4277946d04aa019caea87e50fa6578c49f94af11a62dfa49fcff1084624fa7f8c3fd03ee1aca5bfca9d149e28c400d8a97152a2a8c3a0882d0c9e2dfc7f855e3a4922324ae294af244a1b74a84918905660ff42119300abaf32d44978c9eabab496caeb95d4abc3004412982b30f1a0c3aaebc4ef0f9e538aaead5d52bae5072aefc01128ca3f2417e88b4abbb00441289464abaf00b41f48d2f24925754aeb95db19ee4b7400882b307fa108c49e4ead9d5a2a7aaedca932bb32a5c4978a94abaf4c1caead25b09e201a41f4946d09de00b4aea87e9288a575c11481f707fa108c97955d787d200b4697924924b613c4aea84ef28da5114aeb80672bb245dc21181d92a860ff407086f506d2127445a830711255766a2292f2abaf48948b855d5a4b651b4a2293ecab8b058c37c86aea4b70fa43b5925b0fb23e7caddc8c92601496e3b5925b2046538e46893eca8cb5194008525b87d200b469794e324921dac3ed84eb00ce44f492d9249227a4bca92dc7db09d61664a22893ca27b108c89e925aab4f21cc9e754e387d200b4697924927d61fd47aa94e325e555be91280832acf204caba8890a9c70fa40168d2f24924fac2758599260e511637b8734a7d71dac2729221239e0ff41ff815d11160384156913d09022a4a697c593086648843b583fd07fe473c0b2888b05620ab49f54afd8f9a500a0d8c1b102210fa61f494e321be511457e4ac7ab8a2b1c48e8d2f089630427d2c0891f4951163f290c908ee167c471939a81330cdc04c539baa6e18a257ed39b15fa500a95ac8e529d20b841b14afd87d2232c57e5297a88a2ff257ec3e929c61a2487f90df280a2bf43f2927495fb0fa4a71868921fe437ca028afd24eb4324a9b4afd87d2538c34490ff21be50149cd802d097e1e742a387eb09c6559cad395bb119e2bf4aa1873f0dc61bd40eb81d9231201ac06f8317002a096c5bd945f252e2c74155830f10aa4ad493a8cbf196a2f8c60e95410e82082c1c9890d1ca22af293ac91b24ea32c465d8bdf190e30645df874104160e4c2258d2d1ca227ba5bdccb7187233546678be518062dec60f5567a9c6138c1f4868921fe00b406e806b2b4e0f349a784a105b60d82a71d0df27360fa427787e52806559c1f490df09de1f4c3f587e50a9610cca368e39273612fc3ce956f2b762bf4aa1873f03b2233ca718ed328be1b8c94bc6dd252e5716aa094d6aadf0fa486f84ef0fca569aab3c3e921be13bc3f2939b28060fa486f84ef0fca13c4033843328da38e49cd930126bf1fac1e695432a6e1ad49af80151f61538e65b8c3919aa33046678c1f0e8220b47b683372b9a41248a254b9a9c631ea86fc3e90fb24e6c86f9515297153a64728364a973437c27483e90fbe1f843e387d9273655bca7495672972561c31455b9923651eaab3d5670d12500aab3c8cf163a396c2f68629016e559c35886e328061cfc37981d92b8a2b3448d8cbf18ca2f8c6458c01183a56e45e14acd98c2321c5fe8bbf0cbe2b32ae2d5c51919574e5e38eb717cd57166608be518ce300c60f8bc52b7308ec020839301e6197c82c55a7a7364c02ac3d53727563b6c04382beaadf437c27483e90ed653a41e6950fa69e0d8204cc39f01313b4eaba8e5b1da553a61f4939b29d1437e1f487df0f8e1f643b5939b217638f4ab790dea963461420890b8a1bf524c03387df29ee38f43f0804f0f8e1f643ce94e9296254dc35686b511c6233446788e50dc649ac0a3948f28f6437ca51c91b2879437e86f94a3123631846438651281952c63ef94f70ed60f34a9b8364a73723241f44b7b905a2dea86eccad17b6311c5818bf8a18f128425283d903b93ffe3ec893e9e333ffc62a94b118d13c56ac38c8a8d670d9c1b083d301c10fa635983e91e2a1f143e490dd1c793c5635983e91e2a50749f686cb0fb638f278ac6b30b3e0fa43b5802d0f3a3c5486384e70da6188c98f88d3289e4c1c49e87dd204a2154440887310fe3c64ac182d7269e465c78686b72a621e540b08a92a32f4e6c4978cbf19162f8c6328cc7232e30029cdcc5918fe32846518bd717ea465e3a4939a9e3f08ec78f4f19864a129425082e729e2235478c90e1839a0f82812d11b122e16fca284f19910221cc43f801105813c563598d550d720fa43b5802d097e1e7436586f71c7a) (q (ReplayFast.packedGroup 6 0x39bc5d8432d865a30b2a70c3b906d1531e37a84a5063e004aa4dc281061d3ea627f86511f5151ae5f7820b17a10a1e0f184b903de1ad40ae909d003200b4a8e9467283a4bcca4d831f045e54942cc872b26661292117d46b28ce5074379801929365474979831f0dc612fc3ce828728da22d442a822f09ae534ca8394d8845f5474a4d92f3063e08bc01694b9a6660ff2143d46b0032519ca4d951d25e60c7c01684d909ba1fcc035933328ca0a1c250546ba8ce00643b584df28ca01aaa33d51d0e161bdc009893d28a254e2a32d2f329364ccca03546188323aaaa25c0f316bd504e54f8e052101503e2129407855256aa94fcc7918d2314c94f8c70a7f319a462c532b94ce3b9a92dc5f31c9d396e1058be096ff0e741d08bcc902f0bec117c2a9060e519c03541efa13a396caba801283c70fa40f181ef1a6a1ab4a09859308ee2324a01822f2a86531c76d90c911960ab404493f8845f0fa42c98477005a4c045bf84251eb507be0f188c907d2078c0f7901f0d6a057484e92490dc60f940d8802d097e1e749ee8817119608bc98094030dba1bd4379801105660ff4999925b103e500496e87f10a96138c9d9849b061e0944165940f2532246c658943d18320cbc8a252dd86364caa92dc79d0fc21f7c27488cf009e238c47280e5278e051c566947b12364936a7c94b8845f0fa40f184bf036207bc80f9249102e232c84e879d0fb21f943f3847700d21664117924d2bbe0224a03524d87ca0acc00888cf0e0a1bd4165944b14c6356c7a28cc118ce323427f8e849e8b247465193e31d22328240bc79d151e2a5c548891b123a006c54a87d90fca1f343798a311512293c94f8aa283df078c464802d07d23d140f181b1249a07bc92d8816a49b1f643f28477219213bc2cc9249152e2a4448f891d15362a543448f8d22913e8660b8c851d462ef25bfc59308ee52ba0f7c02d07d23d140f78817a49252ba0f7c1ef005a0fa40d885930d5610cc86493330a9618a40c6916483df00b41f481e303621f7c5bf94f70b261aac20293330562238c8b2818d1b71078e1f4802d03c607bc40b951d2696109459a4817a7da493448b86ad10220ff20f7c1e307d200b496e88170d624d2c1fc842503de4bca40bc02d07d2078c96e8f451f42492435a909d01020fe440b887329353e862c993331f424bca96ecf5b249a34d49a58a93152e0ac448c81ef152149367ad924d24b71aac1ff4f45a44a1aac12a4b7f8d6a0fe440c41ef90e620520f1c3e928ca407c35a815d213a1b8ca308f4525ba496c0f18b7f036200b425f879d283a4bcc37a86f300220acc18f83fd084a01ac2cc88b510aa3eb40f782610fd2534ca6c8919161a2d5465f8c8b18ca300466393530cba3b2c27f85fb0bf229dc69d89491ad62a944b385331baa010aa32d2dd16fe54f4aa1941ca657091418752dda4b62dfc7a283e9005a56040b1932b28ca1fcc96e85470e161bdcabf8010a8cb1fa48648cf7002222041598245063a0c3a96ec3e9005a504c15692a125b92dfe7a2876b24b651843ee92dd07d200b4a32901f0d6a42745bf82ad07fa0b74a3588dd2bba51f62df85cd116951aeae6870528d52dfe0ae806b0b322dfca0e54658d5a504c76d954b055a16ec1fe82dd11694b761f492dd28ca1c2c37b946ba8a2577aa32c6ad28263b6c15680890f29518699593eca8271ab4358859327d70574035532b805a560ca3086aca4b70fa4a63901f249b492484e808129362a4c37b95d8a3d349344b84f459e8a0fa4a7187cf2a7a432484e81b10fa24924468925b09da01a4117942904a53f6e1c9804101e6285a129d46504a600427aec2ad03f53d163e294e29d7b33045f28c67191a307c628848b178936a6a398ebd2ad52e2e6678be5183e0cbc8df4a599976246c660493f865e3b323fbd53b17c51a6e156806a84ab0ae420241b187d200b412a81b10b3e188c98f8645a44209f67ae91ce836306c447181b1119a06c41f4825504fa1a6c918802d0c521914a9e90c91192500c06e8fcd09da01a484e8713011217343f388e528fa36a4194478da8d632c2322c0d501ba2324322469b84aa06c434490ff01aa037401688c92b820fa413e8645219213b4a9e909d00d2166437a869b295e1f9c1148f9f228d1a6e00882b307fa108c8a3464589c61f94910806b265652ba13ec76b09d2239491141b187d20954016869b0a96188452c90c909da54f492480690b3206c413e893f0c8a020454b82bd07fa108c7ed4645a13a191446886a30f1a1c4c0448f450fee08545c547f7a8261fda7a2c423284524fe84e8f4511a21914389427d8fe609f410a95da84fb1fccab8893c8363095434d854b07d2188452c953d09da166403490c9213a492401695c10cea06c413e893f0dee4fb43e891e904522c6c1b3842307c547a637b86f5002254949794fff988a208c624493f84aa0fa434d854b0c42296486492492a7a42743f9893f24b60854ab892f294b31dac27491ce8d371a6c52c8ff191a2507252cc69b04aa18a406a95db07d2095401692310c52037406a869b1fe229642c984e3009a1fcc84e93071ffe33dca0e4a59a44229640354ff1a60e1dac2748fcb244229661fe82ad2bb51a6e12a862901aa037491883e9005a1a6c6978a590f9e4324276953d213a24fc2cc925b0dea5784008831f228d) (ReplayFast.packedGroup 6 0x2ef2a50c87f122d0fa67d8802d11aa078c2cf91970d964c7c25f83e9036213b4a9683e52436151c165816502c624f4a9c94a92942421a8cbc1e30d964c1c0f184e10362139c365802d1f62234c1f4876b263e1b4c2cf87dd2436059435481632a5e465c49e54c78e921e1a8cbd44f0f3a4094563885510fe465c843546786464cccac25465807a00e43254e0384561f36192933305cd08be0f1859f045e1f3470187d38f8e1f4c2794e03845e23240f1859f045e1f34a17802d2806519427984f10fd6380aa32c22f03c6167c3e6942f280600b43b587e12176380e00c86a50d9e1bd439292ed260201acab386dd1c0550be3ec87e509e51f3611781e30d961f34466942e8f9b1f344689402a85f08bc46481e30d964c7c352802d2862500c7d2832528fa5144389911b035e224c25293fd85ae20629afcd3d1e3d4b9699984009f573b2c27f92e49c070c5c46784a504b60b5c187481798462f3c62e8c091e3e30ea117c22f26be205a117d51d0de61bdc0f1859f0d9e01ac3928723102e4bb437c93fd1c061ae401684bf0f3a0c6445a887d285e13cc3f4822f25e6531c253934f080e0e3c46e83c1296a3eac9a3422f83c6167c40b92ed0e461b3c0358319116a21f470186f9045d50be40b8e030dee4f7437986e32b56078c2cf86cf00d6205c3b586f70df20064a32535fa6be50729fec8171f624d7e38694669f634ff40f14e03902e078c3528e032aea4bb47d88012a68f54d46694fb18e1a507240bc1e3005a0fa42cf82878d4e486a0f1c1e309720a1c35646799e3230dc6328cbf191632a460e8c7909fe1b9c19b935886e71a2439c4287850e232433c837303c612e40f78287005a205ca014b7b81c22c6a40bc817268e12e425f879d0de63ec4a36942f0a961fac980873f03ae4d7c4678b7aa85f0214a175297a80253225bdd49316f64a5c58e94d29f634d1c04484b9002e136c26f85ed26023ec435a5481879a0d827d8cfb1290205fc474873e902f500c3448816a68f500c976c6f50df2004a33cc373050e19e49f3402798ca31e45f18cb51952009c5e147d5a68e006411587f109ae2b1a33cc1e309721ad40ae909d06e61b8c0f78287002e00b43ce88c90dea1bcc00993010cf25764ac087eb0faa0f5c18d924d094e128439481d9080e4bb47878f072b72576aaeec1d91789560698095d92b01576e63a8c8718323a8c5df5581ab024c02aecc423079a5232ac0d347003208ac56384d729e7232c3f854d392363bc66638c7917c6322c65a8ef118015276a4e8fa717f552767d3902117b952361fe82fb0941510639484a2a80f317c5ee8c8517f631cc5de85f320f2002a9a3c76b09be2b1e999940700d519e626e94b9055201aa1b9d34706e60a1c3f287d903c612e40f78017005a19e456384f2a4170c7c2524ac780ce3ec435a4679919250c400c84dd0fce1f6456388c9119e1f9c3ec84bf0f3a19e461c8cc919aa32dc5f28c032882307a563d34f079a482c11483608cf31f343f387e50fb21b8c25f879d291a1a4433c8ac6a91b1f6497f4ac7a9262b1aa40cf7d1f614d1e14388c906e64d1ca18d4f319aa32ac49b8c50a68f0a1c3ec934711921f343f286e30f3a50c463d8cd518ce32dc6609295119a3232a18c2870fce1f640f180190fca4d1c279806904523e7c1b987cd097e1e7446683e50dc6527446782caa68f078c14384b9213a232435a815d03de0dcc3e687e70fca1f6425f879d09ba233c03593470d2219e4a18871328fa0c94a79534783c612e435a815d09ba0a1c46788c903de0dcc3e687e70fca1f6401684bf0f3a23349a394f319aa50c4918947ea68f01ac999832511ca12821b9c1e309721be437a80132aea0a1c3f287d906e64d1ca17d4810d694d1e3ec868925fd205e25c939a86e7078c25c86f90dea004caba86f3005a0a1c46487cd0fce1f943ec86e3003212fc3ce86b502ba4d1c395881709e601a4114837328435084a468cd4a843500494f8cc718ca31e465f958119154a7e48f8c45187a30fc623929518750dce39583e527ba1b8c18f81d91f3e22d442a94d3119e5004165942f157e2434aed88c52bba508494f8a6314d6356c7028d6b06e641e462a866b176541e63288655175d0dce83c95d9118a0dcaaeecc5b190232b490b8bb8abb75004aed95dd2842298c53589871b2e4a7c2f985ff0c0631540148bb2a53f4a7c63955dd98b631bc3358bb8abb75004a4f942114c629ac6ad89871ad641e494f85f32bb32f4c6418f031819527e62d8c6f1902527c6564817902e0f9400c84bf09ba233c03594b90632076c45a95c110aa08ac16594d305ce247c2038c451892301c6238bcd17d6208c1c9832f15654d1e25c86b502ba1be437a80130fb24d1ca3688e30e7d575648f8c45187a30fc623958fa51e30ea1b9d03706e6563a9a3c7cd0fce006434484dd119e1cfc035825b115a228453a5279a69e49e41b3836102ae0f2c070428783c612e414386ac9f57394c61a8cd119662f845ff93471f55394e48c88e1186e300465a87f71ca549e68f69278ab574bcc3ce876b09b6138426f87c50fba541cadf943b2b69541ea838cc5197a318c63b8c890e9256064308fa8850f547414381e30972005c01686b5213a3ec48f6946702fe5074a6392f2aaff02dca78557198ee17cc644466f98a619bc636553b9816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7448c8cbf198e2f8c6328c8b1786218427f83b500823b2c53b8dc91ad6347a936c775044a0874445856b152545c62b88082a1bf15c4009466f80d249b2332c66f0cca4fe26e5cbd719463c0c60845118a2250724e5c6b70b2a488448ac3ff08060c1415e45118fb61f74096851125e6272c7c585e71229272e97985111a6a1f6c3ee812d0f3a573457e86b102ba058c4e54d6f923231e465f8be318ca2f0c1d680411baa03146e549cb8136236c3ba810f03fa192c32689cb044a0874035856b22e1272e6b78fe511c22a9469d95c9198231ec5f28c67183e300c4e58bc4922b4ccc48a8fb1a7d61ac26b7ccbd18ee2f846318bff18362f041c989cb865e08ec4e54afd8d02441a534c91f198d1f5617084388a231f7409686cd0d9e01ac9799333122a1f7409686cd26661b3c03588db0eea086c1128ac90faa4a2c201845d02ca1aa42889464922b23743ba845b044a2e5a3eac6cd0d9e01ac1929333127e1cbc340845b1229144625e851103611f4e170840087d332f474c8cc4845f0f3458d412d825a2324016812d03c6167c3e986cb15f904b601688d1025906c600981630d6d04b67d8812d03c6167c01684f30f9e4fb2096d4fd005b06c4464802d07d2078c2cf812d09e613c400b854b28da10cc117922d0d6e1b3c534402d87d2078c2cf812d09e606c43f5942f09e251b42199101045e00b491686b70d9e058c035952f0dba173c00993012bb21f520d8c3e9025a078c2cf84f1002e13cc2a5946d086608bc91686b70d9e29a401681e30b3e0fa409684f1045e48b40d888d30d9e01ac21986b709e6152ca3686b9097e1e740b1952f2802437c3f7881f166a4ccc3c092cd0642235425094b5071e0f246b78cb319a2331460d8c8917fe23bc197954e9adf350c6b750dfa942004c67dc881122d06c60f1859f07d204b4278822f245a1b3c21986b7002e13cc2a5946d036229a60b381a90e7906c69f681b103c6167c1f4812d086608bc91686cf00d654bc279854b28da1ae401684bf0f3a1fa49799333259a0c94a5a84a1071e4d1c53483b92a6633ea534d40121be31dc5f08cb319122ffc1058a68a1bf545ca3441b183c6167c1f4812d086608bc91684f30a9651b488088db0c961adc76c92cd25e504b60d888c903c6167c11783e9025a437c25c84db036250bc00b802d0d6e06140b3806b0dc2021c0d49301262223a425182dd094d49e64719310960f3edc823493f8d9e1cbc31ad11d00d506c609690df0972005c11781e30b3e00b435b818502ce01ac0438085035206c431a893f1a120b5c16984a5166924fe44789168c6b04b486f84b9045e06c446986b7002e078c0c28167035202141f4859f0dc201ac0a684db00321dac35c802d097e1e743ee94c929260b0448b88d510aa2284451873d05ce19342038635094e49e41c7951911c22a9469d872126f631cc6388ecb18a51c865e98c83190a303411d943e8c6b524caca8635126231e45f18721191518d661e8c3f180e2dfc9bd41b1a7da04b486f84b9045e1adc00b81e3030a059c0d483e90b3e01ac26d84b700321dac016879d036233ac68488a305ae129497941b18d6e06140b381a9010a021c2cf806b0d7212fca4382c1112606c49798325116a129c17385d1071e4d3ca82951911ba0f04a5a88e11542362448c956a8363167c0c286e100d649ac325872d283d04b631a88c90c6a04b411781e30b3e00b449f854b0a8e136c3f181b1166a4c1c99986cf00d6235496683fd07c229d616984a0927f18d4096876b07d208bc0f1859f0d7200b425f879d29ee13ac3fa80170d6e061403586e12a5e234c49f922127dd24fe59a933311aa1e0419084a503b22c1ca4a8cbd18c6332c6628c8917fe306c27f88ef0be624fa31ac12d0ed60fa411781e30b3e12fc53a87e10fbe42eca7b8017096e233c35b818502c601aca978da90c69534e8248ebc8c6b061400b80e50dba013c3ce86e127ba23349e39301158e004c2e785d10e5a1cc40a18635160e246c52c8cc9180641245c54da9a4421aca583cc791b5241e46454a75825a4fb212dc731094904b61f4822f03c6167c01687d90fba1f6c09684eb0032235490d94a104b606140b1801300d6220418c8a74825b0fa411781e30b3e1f6ca7b84eb002e12dc35b8185160e1dac91091cf2a36488c070813b025a192c46e4b0787d2078c2cf87db29ee08bc35b81850dc201aca9787dd0d7200b425f879d25e60c94999928b0942236c583838f296a4d1c6b6891928d331e49bd8c8aa8cf2f4411d8c0aa8a3247c624528b864a4ccc25284a103b20f828cbd43f0f1213fc62f44778bc254221f4c3e9119211da832c21f06c911de0f186cb28060fa411781e30b3e1f6423b80170fca4324365931f0da600b435b9065232e059c043808528a2224c88d9430a32f50c41929333094a12841ec8f40a0cb0fa43ec87e5219208bc35b81e30b3e11dc365931f005a33ac684957510ea228c16b801303521294a1850258e8237fa1f4c1e30d964c1c7d881e3232e234c365931f0da608bc01683e9002e12e426c86b728ce059c0d494c9127a50043f98323289e12fc3ce9025094e21541c7928b19a2322c6329065197d4a2ea27928b125e238464f9469194553264398ceaa8cf00b411781e30b3e465c1f484b9263e13643f986b70d96519c49e54a981e6) (ReplayFast.packedGroup 6 0x2d5458688e1076a2f0c0ec959518f2541c2f986ed1dc6483c50140fb81f605026b6cbe3186e32fcae48c1d2a8229e41d0823b13ee3f8a26ac7db0fba013c44a88330ea61e7448c8e1f11b613546318cbd198a21846448ecb1a762b041dc94930dd62434a83843b1fb21b2c426862d0c4a54dc06a926d0eea1ac41af944089ab2464631959b197a33144308c891d9634ec560804f1c3e0ee41b58c35292613546b695ab8dda2432acdcc89225219445e0959518ed35b66318cbd198a21846448ecb14ee27745388d8909fe2d445848717009e35b408c81d92b2a31dc2f98ae30c7e483e19e80e902820cfc07dc0b701f6185c4c884c1129135b66318cbd198a21846448ecb14ee35ac5388a7d09fe1d245f08b9916a22f046b680410a6a16142eb8a35145625e47d1920e89ab24646318cbd198a21846448ecb14ee27745388a7d0e9230d45cc8b51292624242269507143217f4365862d2b821894a9b864d0abe35b485f88031052135270fcc3517c2331465e949318360cdc781823b089629e44fb837907020e3c1cf80e91782076470f81490d02571aacac6cb2b8141b62be806a9e5310ec7944a6197960e8460248338ece00b20f1c7db0fba14443ce8a6110661d9c0f148338f3a14443ee87db283a29844198cd317ca319c60183ad20da565455088e10cba236c646559599a6300c5f283ad19aa30e420883311bae0d4c05b88db0c5a56fa836ccd5180630e42088c6719a61e74979941d14c2573c37995cd15fa1ac404d8bc51db219cc3258675223120ce419906d19a2331c5f18c6518020eb4aca88e10cba5602acaccbf10c231945528d3b1d965602836c91920da32f46628be118c62ffc61a86250d16218419884110c5a19d45e080b719120eac7658d5d06a52986530941d0d96565446d95beab2b524c8368cbf19a230dc6638be318ca300463c83310e920eb43348eb31542280c2f9958191b6322a836c919197a33146318bff186a31dc43083312b0229c4765906cab032b8c2f9906d91b63222530c6b929262c74a0e86cb10662e845888b591982334c61c8cd519922f946338c03183e535463d8749082219a47598aa11b4e375c5718af1120240cc2fa882920d920ce58e88331fca572448c8a79197e2f8c60e954114c120ce58e8cbd198a2f845ff8c1b186a0e4c781823b089620ca288c51127d950a69999382915310949ab45118a2220f43ee87db1092211c42688a902ba4bcc99995952706560467a891513c61174a148010ab034ccc0ae958103761174acd931f0d6a456c0098578ab371b8c3ce941d0de6541cae7559582ba1ac4ac2d42f2839560625084a503a60f82aa8d31f0d6154cea998c64aa6b3604765553398a61af462c517191020c7c1874cf7a2e233daa96c0110579548e2f9848aaa37319427f8c8aaa2f21fc45a550588de11b400851a584763c0c1978d3d234953fe2ba84bd1026172cab354cfa44a0ae40fd8573102a0c2c44845118a224fb2a50d31f0c59272e0b289cb1a69199698f942f0cc9521e35886ad02ba15ac0354f6982ca34d48ae83ff0d6e4c7ca1781910b2a1b826b7d42f0a9d1f4e2128f691eb9153e39d854f0e71144609687dd0a223ff48d58d6f26ee533c7fe91ab26ee058c3e98775044a087435886b70ade15d4035921b290e2a423e9cffd23564ddc0b194a104aa1f4c3ba54a188be4bca3e9cac90fa6089a6b7cd6f29421442a64c3cb26a152867fe91ab299e55426b7c51123563ff43ee812d1ade421c0b194a10eea089410e86b10d6e02f498f856f0aea486c3708a93290f06dca4354a19ffa46ac843877502c62b2440c94a10ade4d2c56494a100d6064420154a185c2100a843c00f210d35be288812d1ade1dd4112821d283a2464a178d35292b495c54b5487831e02d26b7c51123563ff43ed87dd283a4bcc48c92e1197e2f8c63291db075a058c22f81d11b3606f463c80e90cd23acc6b78a9f0212381464594698be63b8a8d5c87723553c9ea2e8f26a85f1b34a9152a18d024b32945d2a1044d3ff62b98875102514463ed87dd025a1e7428886e3251633046648cd317ca1d24a0e92f30dea1bcc37c93772b9e11b418f8ffd20921b2c312862d0d161ca4a5d84a5060e108c9fcd09b08093ff66608c67191a13fc32e8e4f1ffa29344ee8855144a34ec55388b5289a23842e882690a694e3622d938ca517144437193dd0fb604b43ce928b27f250bc65e8c63198a32244308ecb1a762b04486941d25e6541c21d86cb0dea1be42118cf50c4a0594394920b210d50be371941d25e6541c48c86cb0dea1be4211862523b61ca4a0fc45d24154fe694585110dc64f743ed87dd025a1e74a8393f9197a2f846318cd1198a2ffc64488610e9213fc7658a711bae29f4a0e86cb0c4a18b4326868b016e3bd484d8bc1118a1ad41d583530abe23ec40153f98f3a1b8ca83812d19c6246465f8cc717c631946008c8b10c20eb427f959b11c1338e3268ce327d71b2c312528ba9fe1446288941c9a3f189431680db0d4527564bc89d5062933f6170931e8a2314443ed87dd112a04b43ce87170d96366c69a86ad0c4a18b4326868b0cea02dc84d926d1a3e2e845ac8cc119922f946338c8d178a1d2427f83b5008223845528aa7144a34ec6e485350a661e0c9db81250b5e16140788cfd0bad347e05b87db0fba)) (q (ReplayFast.packedGroup 6 0x37dab11ccbf18ca31e42669320ac4350bc9a5561f8ade4892b0ec18f00d54b167b492c5001d586e2ba8ffd235606c2b0cc15d0d6d4b6e96d806aabd7179caf5561788520c8c158821f05cd58565ff8411247d584e84394a182c64574aa84f378bd21bcc33e94a11e6e1cf443b81d1210d584619a8d06ac1f48947ad856f2665583643585030f05582e22e845f210d3cde43a85df0a1a3cdab04d31f2695581e6a28ec0ac0b4884af65603907e15bc2f284e30da21692844c00f211158064ce9502abff517c4768c4f23b64cccafec877063e117495784a4abdb0ffc1fe815d2bd957ee41f812d2bd557e63ce934f2be62154451887510ee3adc8ed8c1d03a23a3aafbc23910da0db2afac58f0eb957ce2f495ef2be3210488d55ef80d6075c6b755ed856201aaaf5c83f0ade57a636685a4abcf00d40198786a7d71a1c9f54ec18f3a12fc760802c9a5f1a1c365862509b234baaf2c2d516ed578e26788350eb957862d98fa2800728444e78002abbf168401655cf83b2388aae4c1a92b7f05fc0ed43418bd219f439a40038682000c2b088031012209c8ab55b994361342acdc6cb241952862f4867d0de6446ca178734a917082c928546397b23adc60954418c220d629c2c33508814d7633a8624a687142401e5341a70a2ec43398c52a4db01a49ae46658c9a199439c873503ae49162f3806aa41f308c3348c24a1d330bc4308c30a133035431650858df21ac2841c55f100503d607a93ec9e6b1bcc33e864a830b15d4a7f92570d6e06148a84ce98d1e33a2688c10300711da63b488432439285e3a587828a23061435b43778cba13fc1bb8f34870b2fb41cb8c08833f2fbc1cb8c0a81eb1444419879d0fba1f6c07a883d033e30e45f28c671a221dd40fe8225043a4bec2b7857500d62a440ad80d1016a0e140748cd31982307c46e833704760e840828a1700822f12688ccd518721f6c63387dd107a20cc601941d066210443ba8cd317ca300c1d68ffd0f3a07f45648351102a375c450887715424ddc47086f90c9a19cc9798d01a59a2f120cfc0f5107a1f6c3ee851110661e740cf877503fa089410e92fb0ade15d40358d0117c2318c61a8a9302b6034405a8d11070b0e141b1842f25e534460748cbd1836237419b823b020a2f04020839f142d3406419819f01ea20f43ba82250a22087497d856f00d615d468092f312320ee49a78a9701a20d8a680c8dd25f615d42b786ef00d5296e06e94a08ddf507448c942f0de62a5c0ad86b0833f1444a2f80f5107a1f6c3ee804f10661e740cf8cbd19a22f846318bff186a1044a0e833125e61bbc52d88db1912344484289e5149629cc68083ab178207648418855102a2b243ba5083871e13fc79a878901d2098c8418140a10b2ffc61a83311ffa280455f94eb07d6053414c881510aa228443b890d210e1b8c23281d1037a366c39e81070d41296e5ff8c3519a22f8441e8ffd0876242448388db1912344452d838f07562f040ec84a709460c7c1928437210e060c37c93429a23193432893eb18ed296e27f90d313c2296a52bc957147249b2377cc35283a1c5c5ff833119a210445f08cbd16a22c24a2f8ffd183608ec22583931fc627bc4f989f11bae27fc69d8abf1ac20d4ca7583eb03fe028414c8d09102a2154a458789121a065427f84fd09f21bbc4a78a569a03279452dcd111ac1067e288945f01ea20f43fc87db0fba1e74a0e92f325c224645868b55173a32fc61b8be318ca0cc41d6845911c22a845528a9f1bae27fc69d8cff1c0a400426a88db191613fc52d8855120e241443588152102190485f8299118217ec1f98787033e402252dc4ff1c0a434c8658dff1e6a1e2448486ed0dd61d2c11c8077213240224cac1a5132925ce0e3812889ab3074aa08d2888b319cc32e86691786322c63c86f30d962bf2176c41106620faa0f1c74d21d103ee11c82ec81eb1f6c3ee804f112a14443ce949303c65074979871709aa2e845888b591982334c61c8cd519922f946338749241e0dac1dc88db191a13fc32e80fb10c6219422c897314b62f140ec959518f6412468080e9034a067c07a81411c9e39dc05b8a49067a49146c489ff098213248dc894726821b1414e8e629a03197427f87491dc6423c5248a4d13ba08d46c48ae3144a2a9c046833f11c209a42998535098234042eb4a5b8cba0ed402080f111c22a7c5538e051b9219044cac19d024d25ce6338c8d0cba330427f8b5917421c5c4ab89731472296c4ca86f128822f148429595149229344ee8c7b1b12289455390ed11c2175c29a8d3b04d25132a20c3b5008223845528a2524db14cc29a85850bad11666338c8d0cba330427f83b906d62d645d08487087611640ca81a70346190452689dd1a762a9ca2688e104620ed41c68bc50206076425384a3063e0c948f6934f28c650bc2b386b481f7323432e84ff0e922d645888ecb14e229dc69d8d8913ba2a9447083b5178a0764aca8c7b20922b8c7718ef5067a0cfc07481a501f5483e6608cc90e92319c5f28cd316b22e8424388952b9e307c9bc83a104762f14339804111c22a9454f895d1a7633fc13a8277276e4ba4a1f8fe3059216dc22489d489ab524c3ed87dd009e1e7426a8cd1186e2f8c6b6836b0772236c6328cbf198e21846458ecb1a762a9453b89dd14e23624668865d0e92) (ReplayFast.packedGroup 6 0x1e743f4917717c61a545e19547076a118c2528407269e394a1f3c80314f6298a001cfe101ea2464a0e92f3197e32d463c87410006517c61b8f9507ce331c72b87e918ca19943778e832786179c7c5873b15fa07440268bc32796165cae653cb8792179c3f48c65064e1e7409685a5116a159c7d6828d03fa356469888db154a30741d188e09d0713343a08b9d16aa2c343ce806b269e075c600873b06623a0c2e893c517862bf464546ef8fd219946328327198e30dc63c80f5196a32fc5ce8b55161a1e74b158bc30dde075c0358fb118023a0e7418dd51a8a22327d8c3270792128469085970d5934862f3812d0b4a22d4a37856711251bbe193962b178630dc5ce8b55161a12a46fb838f077e30044708b1d1d060314550840d1a410f9e7ca891901ea4bcca0e8fe12bf6495c1f3806b0fe6075cb1e8739114e228437781830d611bbe9798327283a58ac35088130dde02f4b1d4f959232000c61b945f01ea32d465f874118f22e745aa8b0d25e650747f0879d058601a47ca8cc71cae1fa46328459099a3ec49a78c0106623a0c5e18afd1916420e7c585d127893ec66328cc7064a0b0c61b945f18f232fc5ce8b55161a58ac0268bc31d063004b1295cb1f6208c440e8e911bf6588a741c741066203146ea83af140e2a845328dd71d0240cc5898e829f630c94034964f043e572c488848505ce091c1604e579232000c61b945f01ea32d465f874118f22e7458692f3283a3f843ce87f317c6153c72b81d90c9a19f45e18c8b076a17cc4708aa1154a2a7c5018d3b1c0a0cf419f95f71d3249842204f9580d230dc07a8cb5197e31e43ce884107ce1fcc632963108b230041988f9505ae3ec40e896670e753ec692b88412c762a5c99488149f2b210419287412c56380c5e18dd5075e1ac4550816120363e540fe95ac87cf153caf981d110ea21dc8ed4003923231e465f92f3283a3f8469a80030fd20c9c632845921063ec42f38f8b0e7657340e894870b2e159c54b88b523b60acc1868fad07fa2bf42038423093201345e18c01051a03146ea83af03fa0f9c550518d82ba1ac2841d2f31232507400187e918ca11641938fe11a6a03d465a8cbf0e821e74212962b1c064f7466394ad231a207445396231f16298cae68a7b2105463669a8327084a380c6638bc300d231e426687412c7e30046ea8aa114ca362453e8d592ad607f4ae687cd0abe0a644044e0380ca2674b19949480070f9448c80f5196a32fc3a08c79173a2d54979941d1fc21e743f98be30bd2153c39a81d903ae0744326867d1786322c1da85f311c22a845528a9f1a763814afb960d24c233bc00195fb1c0657ba001ccbf0e82583453e8dd71b1229942f98b9d16aa2c349ee8cc7295a280c7488f031d02432cabb80029c0701a45f18cb50e822674158963b2bf2380a8a0c01322813f868c686a50dc61ae407a89190f3a50749798cbf196a31e437986cf0dea1be4366942f0e4a0c9464591db0ca62ab463287e924aa3f846b68463094a129c203934f071e394a7f0c99d10ee3f8292ad33308ba12928c6c0f52cc61fcc9e586b912321e74a0e92f3161a2d545ce8cbf196a319463c945f0d9a50bc19384590e8213341619665198e52b48c6934f180249545388aa11bfe4d6c645966b91b630728c6cc652c5601345e18e0f18020f2410f95cb06d208c405b918d1d2159966328459064e50bc3678c37197e1ae44ce966518020cc47078bc32c560b5cb348c8b0be653b2b34c681259a599e4508814accb1b3c4ce8327285e1b34b27934f1bee1234b19962d152d406e5328dd72036280ab31c7e927961ae407a89190f3a50749798cbf196a31e4366942f064a1d04b318cc71ada395c33e86950e5e322c5e185f31c9a30049a78e8eacc71b342f487e90d7224643ce95f310ea21dc8ed81d11c461cf45e1864d0cfa551c64584650be624fc726934f25c14f2e48c93cb01ea1fcc35c941d25e632fc65a8c6518f21b3c366942f064e116499984cd2c5601345e18e0f1802593c1e4821f2b96116c22e836904be598600a80e09c1f37540628e0f1541572e1e4821f05194f2e3f480f512324f2ca00879d17c650749798cb518f2331c36693331cae193434a893f1786116c1da95ca9caf17a465f87e917c61e74966804b17860ed433688e115422a945328d3b1d82395c74c53cb81ea4f2c3f9941d25e657ec367942f064e4ccc4ce82b12c66586c9298a96a797507497985e92bf61b3ca179601056221d443b91db02c6117c0e893cb037958be4b3962eacbf30ac1988bf4acbb1b2cae690c90d964d72b2dc095011e2df427f8534abdb4cccaf65659879e2f02b2bc5b70b5e4b7ab2ace8d11820232b29c34d0c2d5946afd964eac9b0c8cb26564f864e0f249a784a0abf7179cafd564d879210b425056179082585a86bc6cb2bd618b415f80dd133a435ab25c2b124a658cc549564981c20da2b23c5a110a159162149560ac872fec2088c30ac834d3cb15563f9a6a0194214821f27dd58f6a17873b02fe1ac2b1dcffd2c7358e4008536f80324dbab1cc8772ab158de2ba84bd1d4a3f12b1ac0690d96366c92b90d7057e4c12b19c213055e0b9ab18c21f0646019403483c9269e5894b1595ad06d23e54070562f808614dab16c1d10e624ca445a562b87aa58a60ec84a8ac4f15d4567562583a2))) (q (q (ReplayFast.packedGroup 6 0x22a4035427d800632f422c8cc510c203d46598cd118ee4bcca0e879d04fa1fcc63183272c5613340268bc1282e53643358a6314d6356c53d8d971d22352c118855f2b9a1ae4a17861b2b9603145ff427d81ea000c6598cd108b2331441188ed25e6507465e879d0fd22f8413e8c351a92571c9ae854f03b22f04b0a800325e650742f480f519a21164659827d186a1e743f48d4911da571c9ae854f03ae074439a8541292a0ee469084a0a92b228c18f8325210e01ac2b385ce9a4350742f480f500064bcc6688459196609f461a879d0fd2352447695c726ba1cd42a0854f03a2075c24a8463210e52540358d210ace4f2aa4ac3b900d21ab42e388b5270b0b8c90e535d99121fa45f08cb3198a208c65e86b9285e0c949ae872f03b207440258bc1296a585419285e918ee1e741dc84a108c6421c9c28555005a10cc9e5c89b0b9d4e1619284f50b960fa445a8a71261a362405b8ea0a6bb12a4747838f24772ffc20891989a9330d45f085e919a233144118cbd0cfa4b340258bc12c2a236c70f427d8fd22f842f48cbd198a2184668882318ee23b43a08b9916121e7413e854f1a6a1cd40ec81d701c2193433e8bc1191247b42f98d4917fe38245318d5b1c0a261c1f495f7219649849c24d4990c2208c476874107fa0a644028a7f14ce29cc9288f0303fa538460d427d8fd22f846688cc5104631dc65e879d0d721b3c366942f064a3524644923b03b22f048f68f6901c209f45ff916925ab364470451ed8876116c60d839f23d948ee25484a51c460e3c21d845b1782306c8f6cf03047603cc845ca791d0727dc1bf4d49a85e1b3c3f48be10bd2331465e879d0cfa1cf496681d11a922ffc7048a631ab63c0c46d8c1a9a931fa40258d4905b222a41719253092659226a4c12d223615542868d49210e2b4e15483fc88b3000c63b8cd111da4bcca0e80f5196632f43a0879d2bf6116437186f30dea1be46449087252a17cc18f887718c64abc3f484a9094a49545f0838f0876118c61a8c1b066e2b4a701c9ef06f11166a0e95fb000631dc66888ed25e603d46598cbd0e8211643f98c6309e60c9cb1584cd009a2f043358e03186a3a0cacf86b1029a435c5ff80c52116075c0e8899d00d654c415591d790ee2052845c331082212a4252838f08760d4c8458df4a1af0c9cafd96511bee58946ec81d72b9601aa741c3271c0630d4b158bc10f3a1ae4367942f133a58cc7298bff08220314198861b147629146ad89eb2c6e0d4c549838f2c5a12a2729d42f064e1b3c4ce96332ca237dcae5848d2c5a00ea701ce0324ae4d2c420964a9c071b3ca17899d2c36592a22cd5fb2be6226c451887510ee3cdc8438c8903a217cc25484a51c460e3c21d960b08ca2f0461a923b1835000e001891901ea1e74a0e92f3197e32d472987f318ca116470190d70dc61bcc37a86f91916476c27f8e8327ba331ca568ecb1f56434c69d80e9153e2b0478388e1121a0dbc60e4e838df21bd48ed86f319161b8c6328459064e1e74afd8877269e4abc6008e83161e2f0a741c4ff1baa3a0c54f84a7276233fc21d8a1318392c3e1938877255e1b2c345873f161e229c40950d79c064bcc48c941d000603d465a8e5318ca11643658cbf0f3a3f8466394ad21ae475c600965d19163b2c69d8aa51baa2f0c883c68b220d475e6328cbf0e821b2c3ce934f0bce1cec39a81d10cea322c7658a7114ca3b0484c91ed1b35435e63286cb197e4ccc211965d0bce3004645873b1d96076469d8bc3154a37527f0d5fb1b364ccc9a78183086e2674b1a4e03a5e62464a0e800301ea32d47298c6508b21fcc1938cbf0e821e74b158bc31c061b8c37986f50df2322c8ed84ff1d0612a4250845d08c60c34a2f8eb1255e52b2741c38f077e238460e8a9f1c0a3f5a701c91925e6507407a8003196a394c3f983272c562f0c6328459197e1d04365879d1c0652b47418fe1180237545508aa514ca34ec7608dff26ba322a7f0d4ad198e0c9cb158c65197e1d04365879d079237dcb1284a103ae3f8464595491d9656a42318a7103fa087c8ed8a651aae01ac2f08ec1103a159c2d24fe18d9619d4a6286249d07331c9ee83272c562f0c6328459196a32fc3a086cb0f3a59743568c8b0abe3b2c5388d3b14fa2a94401880911c2375440e8299071e300425096451a424b6a701c919064e58ac65a8e530d96495c6cd953d1c06435c72bd09b0c59380e1938d351c064d2a729ccbf0e821b2c5ce8b55161a1e743f4959b0bd21a1c5f186e30de61cfc64581d917860ed433088e115422a7c53291751d8213d43324d6d84160eb41a8901b13ce27845508d31130e4b5447046658e52076499c400380061b8c07a89190f3a50749798cbf196a31e437986f50df21d0464591db0ca617cc18f866527ba331ca5695071dea1fa42f484f50a022f8c72b86ef080e3a0c6b68f9518020eb47294f9587724d3c253872903b2012caef85549d0717cc3298b9d16aa2c3499984230afa30041d688e1154229946c48dd7140644fc446961123ad395e48c846308ba35b2377c79d094a128439481d9071e012c47096070aa919969798003283a1bd448c86f923b60c7c63c86f3191617cc32980f5196a32fc3a086e31fc22494afd95ff10ee4abc92a8c370cca1fcc63284ff1cee0cc4970934f1bed199618f92551232) (ReplayFast.packedGroup 6 0xf9465b8cd30f3a108c13287e9064e0f24b158c671b661282132c00318f64bcc07a8cb719821d04669879d0fe62f942a785e9037e07640eb87351a022f14070867d076a323482488e115422a9c532928d1b921d7c82681fd04ca0da430883b9003a307a20fd41d0006335497980f5196e334c66086b90d9a50bc3659333064a116463d8fb5083e300c6f887e92c56319c5e29341099a383a6f8ccb719a633043ce87f317ca17a470483ad1a0235fa20fc00319aa03d4979941d0d9a50bc22c8fb50f1e1b2c63d832505864ccc35c83e5196e334c3ce841f0fd25934b158c671b67116c9a084cd2a89107e97980f5000632dc66987f317ca17a46808265071e0ed4aee84a884cb17a45f28343090e33043a08b1117421e744708aa1154a2a9c5328d891b4e34ec6e48ec12bc61d7c480841f02e605dc8da8c8d26f219f45e2804b0252155413284f51bb90fa669a83e924ae4ccc5488d6f907e587a22cc42510820ac4b0d845908053406326866d1a012c3e263860514060cfc19e894688b31aa40b2955315210fa669a925715220ae47ad8403036605744ce963a87cf58ec9bb8a91056e494a13ec1bb205d04be19788f30e82082c1c98f0300fb406c5384029860a0ffa001c0f5000632cc65e87410f3a50749798cd111da09f401486e30de61bd437c8c89210e0ba418f83e70fe6318c94a84ff18ee01f466294d907d2208c43084c314e234ec5328a7d15824944402890d03fa0b140f3843b08b230d42258c1b077e4e2c1258f07094e0a340978f0e88b32d4458483e508460a8c5ff89d312a617ec19a898480fb1b2c63186f90dea421c18f86f319121b8cafd887724764d3c5ff8b0f178244a422c899d03061ad4407807d2936129a03ec43b08c601f222cc6cb025a52ec31243e78df21bd484386f319121b8c20388ed197a1d043ce87e90bd22f841f38cc51046116461a8d6f1b6607645e08df11e6e48fc5ff4f37a69e138c9f54df1978221844118c8911da1d045cc8b51161231dca5a85f31e6e3bd453f8ab5157e140c4028901121a0a748864db3997a1bd437c90870bd21fa45f083e7198a116461a831f0de6101c3ce91770d0e1504ae38463094e3e541c7919917fd35be20386b90d961b344808c77269e2abc2f98bff12db0cc44c3445990c20c7c3a0879d084a4ccc211960b285e2ffc7048a631ab629ec7488803100a08c42af8299061e226c09685a487cf1fa45f085e90df21bd4843831f080e57ec43b923b26664d3cb0088b5186a2ffc367881d066245dc559869507562f02014c27d080e000c66888ed25e6507407a8cb3197a1d045cc8b090f3a11646318029198a208c4308db303a20f9c61a896d18ee1b2cb2e8c8929b23b2c25f8a710c5a29f415f8d6e87cf32f466288611966208c63188ed0e8210949998d21285e179c63b8f8b099a5734a0b855f07cd36ce0018cbd0052331443080f519663344411941d25e609f422c8c63080e23b43a08b9916121e745238c3512da31dc365965d0e761ce464494d90bce1a2c76584bf269e29c43168a7d213635be401855f0d5d25b6430882311da1d042669281282e13f427c8a631a6229ec55b8803100a240414e86c50d8625b2523c425266650bc5234029a5e6000ca0e827d2bf600a40eb81d1133a01acb1d82d71a122a4c9948d188053507413e95fb00521cec35888a1030601ac6a4c2d71a3100a60018cbd01ea32cca0e92f304fa11646318cd11fc231dc9478c892bf64ccc61a934f17fe0cc43fc87f3064e101c476874116a22c243ce86b90d9e50bc4ce82c305ae0b84b34804d178203140148a3b148229144fe89871a6227ac2fb85f51ab20d4c102838f072a254c253828d1836274c2328dd9054a05346d94459880e33444768cbd0e822e64584879d0fd2566c5f08c7708b2331441188611be230d46a48c891ade07645e094b51e6e29fc55a8d4b1202157c35c86ac9e6f17cc3a08a67149629cc4d38fa71ace4984748833f098e402270fc567279616926b7d59b18ee1fa45f084070a9e35bc71186b9085a2f045ff83ab066200aa6f8c407084a108c6b78bff03b2082c7048bc114da03141d58df088b3566c63b95fb26664d3caf98c3517fe226c43a887706623cdc8438c8903a217cc2a78e23130e1ae45e08a3b22d109f6979941d01ea000c6598cbd0f3a09f422c86e30de61bd437c8c89210e0c7c70f87f318c658ac27f804d178244a486b8cc510c23eac07480f31e0e306a86bc6f90dea421c18f962b17821bcc64486e321ae48ec5ff84a9094a0efc21d807d983601f45094e1f8df21bd4843831f0de632243658cd1197a1e743f485e90d0e2f8439f81d900962f0491d8cc5104647b461a96151c3e0ee423184a0a3db32f44308cd110462f045f088ed0e821e748f68d2f17fe382453183fd14f64ab291dc31f10ee4aba22cd41d04fa000c66888ed25e603d46598cbd0f3a566c3f98459198a208c4308d2198c61b2c6598cbd0e821ab4b2e855f1912200c9dc8eca88b3566c193962b009a1b2cacf925721ae1ac4a9e8e5684fb000c66888ed25e6507407a8cb3197a1e7422c8cc51046218413e86e30de61bd437c9507210e1fa42f4831f17c2348461a95c708c612841c783b92475348663b86f3191217cc37a86e3197a1d043ce960b094a07640eb94b51dea13d4332802d0b42)) (q (ReplayFast.packedGroup 6 0x18a42a586a30fe6074c886c3d5094d435e36990d69fbb11cc7ee8080a1af1ac40ab90d3a88e42fe35882bf0c5941de83b870b0bd5420e03380692b4d41de439891725f23ff483b41ef8aea07ba817c8730bd22d1445a4a5b80ca296a7f7c46922e13f86235870d122d3ec648988d507f61ac27cac10500713d2e453899d108258f21fdd51307f611ea79bc2b1060634245484f35aa6e18b2787c7410c2a28ec52089871a620cd450dc7411aae340c3ae496b92d6286a73dd2350bde17044094e6d97d20ebc5d543038562494a0fcc30303f2097a729c165010537c647a8fee9b671a3c3124d7f81b243fa6b8c5670ad6147a6b6c21f00d5000e00193ec9a5f2b3cb04402d8712036c674802d263d34069c88389272e508a587c245270d2bf61cb8e6c948f0ae40fd4a2b830e06241b1472f8d7250bc8dc821f1cf51bbe33e854f0e6a14fc79a92130d61158e9f793d506cd0eee36685e30e690996643891b1915000e001941c81eb0efc22d838c8167029406540038006158c3f48c6719aa099437180f5196e334c660879d0de61bd437c8c8d26ee197494a8c7b0dde3db461c92f3077623841c780b31806535439795dd276102ce36586f50df24ddc37995c1178a0e8c60f84631e0e594478780b3275642621ddc6cb0dea1be49bb831d0fd2319c66086f3191a13fc32e86e30e821e745508a9f14ca375c70290d31d82393c3208855118a03a41dd8f0718065354208872f06a62f1405b868b0d751bbe2b1800304ca1bd437c9377063a1fa46338cd30de6323432e86e301ea32dc66087410f3a4bcc22e86ef11c20e3c25384a103b2108c5e283af18051bbe22e8c671982323427f8b1117422a9454f8d3b1c0a434ca2690bf0c82215411880e9061e2c2c15b8c1f1992218c6a043bb991a57043128bc5009a52ec079881d183e0eec51545638006335413280f519a61fcc5f285631eda30e4979941d196e33043a0879d0de61bd437c85e9191a4ddc18f86ef148e2bf434386cb0e7e07645e2866111c22a845328ec127d52bf66468cc116b22c445d08c7b277e412422c88e0948f0ed41d08bc5183e0764231956888b31d045508aa5153e2a9c5328da7140634ec702904d2bc64c8419f8459098e240420a91d88ac75074979800317ca03d43f98cd504ca32dc6698cc10f3a1bcc37a86f90bd232349bb831f08ba1bbc2b186870d9634bc8bb8c0303b20eb47048bc51a6219846b8456397ca32dc660879d277e158c60183ad1afe3822377c31f103a3ed443b88b48ac74efc63d86f50df24ddc22e8cb719821d043ce8423291a1bbc9de83b909ea2a9469d8e8484cb0994a0e43898d1e48c2016d30d005909961c4800304ca30e466a8f6d25e603d465b8cd30d96566c3f98c670ac6300c397910717891cbe19884110d9633043a08b5916222e843ce83af0ce623845508a651bae280c7608e8d264644dc7348d6106a6398c10280b7128e189c2fc86751919158eacd86cb0e5e4d3c21785e70e7607442b180172a7a4262515ccc10e822a845528a651a761d7c7a5944c8e5f566c6339595178a19cc1e483270d961e74b128df70942075c3978d31154a23841d18c1f08c655841b1937700d60afc2b386ae8e5f1b2c65b8cc10e823b0484c856382ce366a1c4d41d0712000c63d8265187233547b692f301ea32dc660874119a61e742b187e918ce19a4266872f18060cc45158afd21063232515cc391806104463d8c670cd24462397c00318f603d465b92f319aa09947b68c390712158c3f48c67099a334c3348cc10e821e743978d31154a2384515934f2bf6179c39d8f8b03b2236caa24a2ba5e60f24193800319a658946fb962b0942075c5e283a3183e118c9bb959f1f621e3e035821f28751cbe63d8cb70fd2319c266879d1caa520c40e95fb2c624d3c03581d71bed158e63d8cb719821d046698b5916222e843ce87f317ca153c2f481d90e6a34045e2867d076a323482488e115422a9454f8aa714ca36245018d3b1c0a578c826833d08b24d1c8dc84c701860fa473144598e82280c19e833f14ca578c3628e6314562c3c4a38ee70ac50e260018c7b04ca30e466a8f6d25e603d465b8cc10e82334c3ce86b90712300c20883311ada2f943f48c670cd213347078bc5083e50741938cb719821e74a17962b05ae0b9446d9669183e520c6a2935a883f31ec646904929d90e261c4941c87d340549ca89468713000c63d826525e603d465b8cd30f3a1b34a17934f064a0fa43f4964f2c56319c0269341099a394cae583892a890fa6979942f064a1b349a786b9000631ec1328c3919aa3db407a8cb719821d04669879d0fe62f942f48d0107d207643978bc500960ed44708aa1154a29946c48d3b1d82155427a8e850f060ee446d8855191a22d48dc80b726190fa663d873d1d1e12a433e8c1f277a41248d9426580064bcc07a8cd319821e74a0e841f07d2332413286b12b361ab43f98c672cba43241938c8d0cba1164601878f2666291c2f3859703b222d45e288552a6a37523c7c4592c56395a22cc16308460f24250862d2c8a1174445856726ed09960018cd501ea4bcc20f83e91f6a507465b8cc10e82334c3ce8c7b04ca300c6f887e9064e319c3348e551a622a944708dd5071e53545e2845b234509960018c7b19aa03d4979841f07d23ed43c78d35283a) (q (ReplayFast.packedGroup 6 0x34ec91a885519fe2bac48b8fe1087657cc2d39622a9c30e8c0cf9641176152462f386cd1f154fbe27f865d10462b8c8a28a4914e2130c7718d671a8237721c2c5f30ca62b8c4c38a4914e22a8451d88e107460e14397c4ff27de3b8a1c2c38f064e0e145d7872f2c563e2c4dec5e7269d25de29d949300061e749838b35137a234c46a8ecd21c24b5c9df897729c224b46458c79183a52445f154e1990e3064a708c7517be194c1d088e0a77f30cc4968c36a5af330c4968cc692ef3b343ce874912ee4e544969347183a56a454f88e1071e0e8c96b8bc2a72b321c60c938718ea194c55088e1071e0e8c5df92d78d2a076496b50e1ac223f82766ccbb125a32fa4bbc74912ee24b46458c79183a31942f9833709fe3b324bbcc8718324e1c63a943d2816194c5248a71154218fc2e9d3ef11c114eea4980030f3a30d465e8cc519a21d244bb88d31912174c5f0939521c21fcc659882311aa306c19b823b24862ffc29d885511363adc0968a7919d227dcb1d453b80061fcc313893d2a92435c7f09087277e14ec2a085c32c6218aa870cbe10006234c6448cd1197a30d43ce88330fb6318c27f963f10aa228c44088a110fe226c6ff90872a6a2354538893d1836375c23583370eea07f4a768bff21c20e4c1a8563f986a235448b8c1b0876525411d92e9263e29e442489f70eea3f8c11293bd87262ffa9cac5d317c2000c4698c89197a1d246688c350f3a31dc2f9939519664ef442a88d518360cdc4ac53bd90461d245cc8b0911aa245c60d843b066e08ec571898513de29c46988381276e37746ab80f901ee080422053958006234c6448cbd186a1f6c63184ff11aa306c690c3371383417c97445d38006234c6448cbd0e92334461a8b9916a22c243ce82610fd21f746318cb309fe208cb1e8c771a42329c49e954911aa306c19b89c110aa21fc81294d1210e29c453b84c3032a299453e8a031ad627746ab88050bf6079c14f894d128e25f44b285d322e6010a4e0cc3511aa306c19b9549194e1e743a48c890fd2318c3ee8cb3104658f463b84ff17322c2448b8fe121de421ca4a85a70d721b449ca8a4914e237fc6ee8865046204cc5ff841112022ad453389a70eba27042fc93bca72b29946d38d57120207f420895bd17fd34863658d9b1a421ab442a90c9272958f62f984cd228a0cdcb05c8d5183525de6628cbd186a524c00193071996235460d8337137a31dc4698c8912ee17cc8df8be0937b000c31387ed1066581cb059611122d25de6448261066e33444108cbd10ae1d245cc8b5116121e7463b85f3206a231c4d88ecd15c6261453f84ff0a0614045388d31100620146318a0b0f0a0a7414f87e31a8232cc3ae8d571d023e8c0568a3319de26f402e8007041e031c0a78976a6131ab498486b6ac772f04b1bc0f3073e0df22f8c5f1159e50ba8b3c0f7017e459ab1ac46908d6421a81ad035191158ce1128774ac630afc35b562d8b8e15e2b11cc7116662de46348ee518152ae60438ab8ac3f021c00b857102ce1adaafac58b2be958562e585c7097a020ab08c087010a223ab05c6cb217d581e3659494ac0350bc35855ff910e15cc56795f9a85e1ab27c4c8871f115686a1780bd0d595546a1786ad0ade17b4b1e806aa1ab20cc86a87f52a164c7caa8862d0d5a15bc445550b8442409a9f4d5592b4202022f8c0890ae62b3c40d88130576210c00c85f127d2542a7d9c7491f6553866438cc3183253845ef4acf8ae62b3aaf9ca151daa004c008936d001e2a644788a9d14620cdc2f98741130d189e3658d9b2a86153c0d48626abbf15cc59444359a320b5c21a55dd835a06dc0a455118792544279dc3371e754e1ea1e93871831349e2b78d26ab8f11a423591daab5b0c8424f55a9986e31e46458c1d0be60cdc4c346278d96366c34382bf0c4d55de63c8c8b22d2300258acb15197955264408469122d551e27f95459e3e34f4974508388ea3da403f507790e620f48419077102a55649d3911b2a720aeaa98c6b10e76526e0d4817f2a614386203949b094a438425055358d96366c316873b2a0f06a415f54ed844a4c7c68f54e18e922cc28dad4e11f161ab42f385e123695386a1786cf0d9a21241928dbd23d953662b3806aa98b165435b54bba16a2f4c1d08c0ca9372d9c2088a1485db23c417654958d6218b40d982bea9075174a23c8151dfe1dd2a0bc1370276129a9f7c3710f0d14462b993970a2233e2697c5731a5d4f2e47b9386a77f421c3f985df00064e5c43f8f0d0b9e525486f8567116a21446a382e30f2a3b1c0415243866e104492150efa1de511a9dec5fb0dd234e29cbc99d1ff94e5648b938b836642fa58acf1f183527066448b9916a22c243ce82610fd2318ca2784ff1d96130c7278ddd0c82218c2fd8b151a8227024b6c8f712d94e1e19b8a0296632a7c67f8aa51a762a841d0823b066e2cc29bccfe1217d4d761d68b2482670c9c1e48d1f263e10b410f95cb1bee0da4099804ca68f31e43298c8aa6532e34b2d8b74a5f300440098a309577209c55d52ad8c5a2c6c1b28219263d48fe3c38375130d48d66388c69204a314a909c087011221fc23d8916a3db54c40098e9aa36b437c2bc51b3985a30c46118c25104639528d1c8d319ad46665ec8c451e3e304a8b8c6f70d9e44a60eb873aa233000c46991e70c5a) (ReplayFast.packedGroup 6 0x23c4496943d183232c419b874114064e5455095a103a22384190956887f711a423595c70022003c0098e60805b00240018873122e23542888459005a189c8d988332c0d00b6001800910e6144422c8917005a3d2c1fd812d29061fca22cc917127a55247f095c70022003c0098a95125e421a1fdc8730a22245c7a585e9205e51741c2d42f2a6100b600188d511a61e743f487dd005a30d465e8cd118ee318c6448cb3183623c42f986510e821334b1e8337130e23e451d8ea6805b000c469800910e614443f4851d0fba245c016893d245a55247f095c715ea53ba016c00311a6002443985110fd214743ee88d5122e1e74afd8f4b09e62054a2e8af51dfe00b423d927107f63ec4ad086b905ae40e403f80b5016e0e1422c853b19161cbe4988c3e8a77194c6a191b888b30e3c1b08cdc870b31e44988c3c805b21cc1938fe1116a571caac95f31daa003c9b685d114422a245188a9d09fe4b7a004c0030f3a524c29d897711a62354004838508b21f6c313893d0e3633cc5708ce10e5e3364338865919522f5c651882324862ce41e5802c88b30e14001853b12ee235400488d329261e743f9883319c611646798ae119c21cbc38d4ce1991624bc63f4ae1983a29864978c108e5f1cbc49790ef198d1cbe5eb90d7194511669bc88a12a690e16001853b12ee235400488d329261e741c287db280211646178bdb18e2320c60a83a10be6194c9634459a80246d4498892f2926116466b8bd719e630446708c7e88b3500422c8c31190a1cbc60b4459a80211646138bd315de2df459b8c69181a320461f83372b9e44145508aa5153e29945018af11a7633fc773925109621c84a5d82011292218c9dd4459a80211645708b6d17963094a1b8a61180a308411d86532b9e23845d58aa1154a2a7c0798a0315e234ec67f8e05222e423c19c93b706fe069c2204459a8021cbc7e98c0b18262b745b48b231792301c2f9865308b2573c882472f8e5e4414ae78b7f187a194c47051059faa52d4470472f866e2a84598910514050e1629d879d0006234c46a8009236a24bca49872f194630ac6508c7f070a30428dad493186e322c65f8cc7268e3074877cbe321af1d24670c3a116622382397c0030a7625dc46a80090fe620cc46989310e5e311caa48ee51146228443f889b1f163b54a17846b03a2129417087748e5f14ec498800312ee235400487f311a61e743978c85290a305c5ee8c49074208ec77288e110aa2a9469d91968e5f000c29d88d50012234c3ce87490e5e309c5e58a611846483cacc8c048e5f14ec498800311aa002446994930f3a1cbc61f8385180d1cbe38b80030a7625dc46a80090fe620cc469889529261e7477288551142226c7c5942f2c663f9458e872f18aa1c84634866927311cbe1c28ce118162da45918c09179217cc3974ee5aa923f848da472f89fe1d244c2898715c639dc5128d3b153e29249db878711c2359c7718269034a295a1c2c749066e0e142f98653130a261c5718d3b153e292447083a10e5e2f3a1c2cbd118a60e84598865d11c100261c289770fba50043f4800311a614ec8d9871b19e60024663892f194533ce61b892f18551c6e650892f197d00263f487dd236624f41939549289e524c3ce8cf3196a322c60e8c65066e13fc0998009130a261c5018d3b153e292438d413390aa21fc6ff91db2b8e34ec55288e1071e0e8c25381cd1785002664585f90fd2319427f8b9d16aa2c343ee8cb5289e1e7448b8fe10876571c87790bf0b4e1b4498f81330f0e29e469d89f7154a3b949ad838f18020024ab04133991617ec2fc8c6509fe2e745868ca9289e08c46a08d3902661ba460086411c922bf2679c7e90fba46cca2782610f3a24bc64f8af7167e2e1463f8c591822208c19b93ef0bf217ec67988551bfe29c469d8a6514fa2a946ab880526b60a7415092ce99e731fc3f48c5909fe2e1459f8af70fba327caa4879d122e435c7f0843b21de434c35c86d123da169ca76878714e229e45328da713ee355c4808ee503fa101c67954ed98fe2e1457b944f046235040998bf5072e46a457e51b38d961ab486491b324264de444088a12a614de6b038916a3671b2caa49379114221fca9843858a7625dc3ee94010fd2000c46994930f3a53b41c28c27185e30dca1b91b3184630b453184ff11aa356c7028987180a37741ba8ee2a9db1f74a0087e911a61e746398cb9198e3214a428c5f195e17cc27f84cd11aa4a3460b8a4914e22a8438dcee31bba0dc447043858a7625dc3ee94010fd2000c46994930f3a0e1465a8c8b197e2c345ce88d518f24d1c60e95a918ca13342f9833714c628ec9e287610c26185c8a28e81059e1c6c862c1790d910e1629d89770fba50043f4800311a6524c3ce892f11aa53841c28c9f18fe316463690c5182153866568c71190631748628c14870b14ec49889770fba50043f4800311a6524c3ce8385188a30fc6038c3b187a431641184cd066e553a1c2c53b12ee1f74a0087e90006234ca49879d070a33847e98c0b181a304c6048e5524fa133453586b91ad63e2c2e890c4870b000c46987e929220c9c3ee879d066e0e1462a8c69190219a44118e551a622a94470935b07462fc4b208bb2870b000c46987e929220c9caa487dd0f3a0e146378aeb16f2314c32e93ef0bf253844708aa5153e))))) (q (q (q (ReplayFast.packedGroup 6 0x198c601833104161b0434888cf183e3a141c98e508d8332dc5f2820b1872104419884ff178a533402083ab13ce2acc4ae8a251a76207413c85351dbe4092331cc8d17ca233c60f871d1d0a0cdc11d8bc514f20e7c0798e32883f00243ec86c11192026465b874119aa3db461c87e518ce1f9c5f2879d18f6107cafd88cd29f2412433194bb1805198e64684ff209231ec65b874117ca233ca7793128b13233c60f441f8012232404c8c7b19aa32ac35e87e518ce198c3ec8cb7099a1d047b68c39119a233c60f8337083d026600488c90fce1f643f2879d28be350c61b8b0d16aa2e746328cb517c61d048458373119a32a4a088c8b09fe195c04c8c010fee0cc473b85f90bf616245e18691119e551460e458989fe01041d5917514c6271c4f08a211c1209d48008e690a6a16248f4409997c630dc46791d9183a550404c8bc2a11700243ec8d43196a1d043f28c65186e1b04464945f0fce1e7463c908b2bf6233464585f30ca2472446794ef01594e764668c8aa39330043fb83312739422e00488c928be1f9446688cf0cf11c7606d83d30d221c726a1c0091a860dcc3ec944900121f946a188cd06e623243f3879d123a2f5c62c8c2b18fe13fc84592b7119e4f8c6088ddd07264724538508b97ae1e7446791d927c630445db8ddd0896422aaa2c39325d239467288a70a11703cc1cf908aa3b3036c3489231256a4c7a6a1c0091192517c3ec87e51a86233448f91d9188a30f4a9fd58f187d476600488cd0fb247646378c2d190217cc467953ea9630cc4a58553f8fca1f6462d8c8109fe1f9c5ec8c1329da112c11d8e831771476600487e5119a47646138c25251e308a8ecc8cf23b153863a094e121ab13fc94790d515d62de45998bd117de2ec41d58b2513ce278469d9175120a40928ecc7410fce1f943ce94ed23b251aea3595358e8213fc9478bd11816519c5d8833725d20e7c69e953aa30b461485c4e839e4a03cc1cf8e8314a1542e48f8c3ca3030cdc8c0550793ba26c2a77c3cd269e37a2a35cbd318d230345d984cd0cd6464a7edcbd11816519c5f7946b1fb62ec2a76c7e50fce013c1ec81d90d2e052439e9233036e570aa70cbd318d22ecc5f8833108220eac75554bb8662082c9cec98714c635628eccbaf179e314c62a8c0901e617cc19b823b04de4aea86ac6510cbe2ec27a5c1d90d2e052491981b7094537a6266836306c202dc0fe8de89d6307d401d4d4380121f946a1891d18b231b494788cd18fd34865eb8c7f18da304427f85f31a41350e00487d928911b062f88f4b290a3d2c2f880090fb25004a4987e50f3a1b0466a94ad119a50444678eb08d833d2c2f880090fb25004a4987e70fca1e749f78d4318ce30e46648fb51956233464688cf09fe2e845ac8b1117ca307c74290d5066e29c469d84cb098626145328da70bf64764360939ca6273144aa28c1e9a873d2c9cc88610f3a00243f287d90fce3d2ca0088cd2926553448e8bd718fe555c53c8d3b13ee2b0446793131822112c19b92bb1a862432a42cca1285b330448e8cbea7df512465b5399923a328a8c9c04108960e7c8c9539598ce247462c52df8dce2ab296ccc6d259f247463d52c7998249c665f923d923e311a79dcd891e763a9a907cc3f236b247c64651b398f230f4882c91f18f543be48f8c3aa1af247c62250d590463b9c7628a6310c2356c742502f92ee40ba862c4cd285940e66128c73181631bc5e88bef1046490a817cc55191632146348c8119c613343908dfb1dcd3ec600b810e9e9717c400487e70fb21f943ce88cd06e63d2c6418c55191632146348c8119c613347738a631ab6233c3904f4b9e96233c01643738d96366c34483732a0e18a27a5c8cf12ef5004a498e612b6a25dc7d895411bfe29c469d8a652a7e15342f984cd1e9626122a6c54d18493cee86286169cc318c4a0094932b6a25dc7d88dff1cc229c461b8c791e7630727d8cbcf18be314c6118c090be648f47814e619bfe29c453c8d3b13ee2b044868e610be64a3c5018f4b98260cdc6164e61984a302ca3383370702350e31b898492ef1fb44bb90e910c217cc27f8bdd1a42305a671cc8d10c2321266cd2d9180525de62f886118cd1fbe1ef8cb68fdb31cc4308c7a8c4f1b342b386ac8be3232400440ad986e31945f18c4f2a8e3072016d401292630bc65c94e1197d0026004802d260e02b486a86270fd902b60168b35260e0024001879d015a20cc2f887e32bfe1fbcb1a8917111225dc84347efa60e2cd446a8ecd277e0fec48b88d310aa22244bb936d0fde476a4bbd5a103a2409c3fac2db05c212923f7c8f1125a2c145a68b9518ea2f7c60c865304760e8419b88e1154a2a7c5988d3b19fe1d2c3a687891fc60df428193bb01ee25222f8c0ad106600b498380090fea17c4a8595508be3002400188870ae617c435640ad800600b49838b3511aa00243ce95ff0fde2c245a88b99186a32f46688c771966332c60d88f1105a58d448b88551112421c0ca95a105863c2c19b87410be6261446391451a76133c26387830f0a282c281823f1a8202b467747ef8006002401693070fda57fc3f78b3511aa3b349df83fb122e22244698977190e24b464549778f3a3364496897719bb194c63a4cd98f3a476c63c95a103a20c842a784a70d720e3c1ea83c90a762f0c0628c0092ef) (ReplayFast.packedGroup 6 0x432484e40e78012232407350db9b4e2402073d4bb0012039c3f5927c95db2bb479cc91b19612bb6132891b1e723184a0592808a9f472448d8cb717ca4ce460f40e781322bb43f880e72a86153a073caed0012026498087f10d260eecaf7806501ce38e4219812d002e1adc16f90da8f6b30dc5868b55173a333465a8c7917c6335464587f7022a0cc43a085f328be37c4463898714e22af44f58a632bee583483187b51e26398c48686ed12f143ce19894530e82246c4168be5209243cc704527d830a0264004879d119a500c38b94ff163a1e747788c87199e31d49898cb09de33db4a298741123620b463d8c6720921bbe26691448a9f061404c80090f3a1fc498094bb28061bbc2a781d91de230dc65a8c7917c633546458c1d180204543a085f3047637c4538836c9de34724778891b28293bc68e494030d262f7c6588c1917fa1d041c9924311f24a62073c09900121e7435c80e7103e2bb438b94bb1de21fac4668e9b1e76246ca7f4f3b990e31d4658927d18c13a6e74d8cb69de3061404c80090f3a233458e9493291e216494e8ef1199910d65868b9d199a32d46328c8b022a3cea073c099001210d498083d7086a52ec5768099030a00243f588cd26021b3caa280e694eb0c2412f4115999a216c66a40e78d9e00243f588cd285e02641908a750ae61aa493c81d103b2462408a80e7016a52bc109956c94eb1b3c366942f0d6e4c3453a90db85ca436aa7fcb0d173a333465a8c7918ca3354645885b1e75499e9338bf6a9a355dc5e144358012239421a5299a8062c7494c8be319aa2f0cabb8eeb09a94a660258b1d23924a642ee855509ea534448d8c0308224fcaa68cc7517be32c460c8bbf17fa51d610580c51abd4a6658e91c92532333ca0accb717ca307c6019339905a490a94cc91b2532104499c50db83be436c0b353f398f632340158bc4a673321c63a802b177d10d604c87f1030a0024a5d9403285e4c0421a822b15560b8c16d82e1102a554c25085c7061a51d221ac6cf285e002404c88cd086a4ce424694ff05be0b94250533980121b34a1780990fe21a4ca57930d0ae6147c99c93f305be0b9425453f3a7e60c5ca2e84a6a67307643989338a7e71fc4a3a8b49231220540e882d709514c3635b8b2902c229d416f82e509424196186848494eb559c40c916105ae29d221ac2af03f6097417e830b0612346425041858012232404c8435030a20cca6680089cf708949868774886b0024464843489bb01fc041808123d910d60048e7b030a0264a68800907a21fac04c8435219254f409686ad09ba214c311930c886b00243f588cd07a2026452d954520ca52bc10a941511c61894368931f269e4874ab6955327e610d2832d09901aa419498f554595ea587c28e4e7b801223240c280090132534404c87f1001239ec09684e310a60b8c472921c9cf7026433180090fe21a34a5b8ce90c4a18ac02586d1263e0354472954506c2487416b8e7b29fe20642aa85730a3d5516171821929fe52baa68c84b025a5336a0194b78d9652663448624830b00244648184a88f328c62c87491a414d7e27f85f324db08ec7414df3802252da0c2c6630309249e9a78a2b094517c66f98782830b00242f88833013206149368926830b0614a4980090be21f843ef80990f3a233cada8859253b246c779526d8fbe2394471926d285e1ab48f4c7350b7616442f64ef39866330c3a48ad6830b00242f88099119a06123b4cc27286e2f2c6028bab09fe08ec7928ef30f11061600488cf0fc21f7c027883311ca238c0c2926d0ed21dd410e92fb0ae615bc8f4806b010a020451580d102b648cc08a80b4a3d32244a2351e3815e2c6a845c4cd18cd17c633185f095db0264a014663919a00222f8c00915da17c463c8c8b1192198a76fd35f1d6d198e2f98cb5013233345ce8b0d186e1c5c004879d19aa517c42d8f3b18ca1fac5f18663198e233c76f4f3b8be61334328902529a229c4418882f1e75198e04c908b001117c604c85f1293247a404c80090f3a198c3f58e9b12363ce463084cd25393a6e63d8c67099a478a331c099239247a4a00949315da00243f894bb1d36198ca2c4e9b8d260f341dd95ef269e019495a836105b61284254916103b2074407082bf002e3a6aa5dc8cf001147a600491e911920264a4cccb128a7246c65b51e9801223248f454499866321ca1e8c6128162efc60c88f11e4a4e1c52451e98132472400491e90fd61e744678f6d0e825124416891b18f641246338c1f099a5262a24cc87199e31d4989d28f18c14be62b786cd0d5947a600488c900122bb404c908b8fe2422c98051c986e630e2331c91b0cc5422e34983cd077657bc9a7836104320b5417182db1a12205440c84a1095252bc186857303a2003a76fd45318392b5e5ef8c19270e2b5a625c00f25f124ce4998c2a95db02649f380088cc72f7c60c9387189627bc78f4373923630ca04cc009119202646608cbf0cc60dcc5764d4399822bb648e8ca08cc700243ec8099195a1f9462e8c71099a32fc4648cc10fce2f6c617879d0cc623344678c1508961b04a76923c8d8330bc19b8c830ca22eec1cf80f315da4332331c099197e002465088c9083f24746604099801223243f287e7009e1f643ce809917ca319c61c8cd5196e1d0420f8373119a32ac64684ff0cae)) (q (ReplayFast.packedGroup 6 0x193434988f10d2e52c43a0838f0e2e23248c08fb71e922c741e883129e9317cc3a08a0313de29c469692c3181134966388c6f293e0f0c94483cd07ae0f6458e8c531c563f6c7a4432d804e002447586930cfe1a5c026832d185e30946168bab184e50dc611874109fe1e8c6928c21119e30bc32694bb180a2f2c079823b211d34964758693184619fc6138697175601343268d25119e3012692c7a309fe1d040798f250916423c5248bcb046229946928292865b009c004832d1192233c36050d58be6002e1d5800a8d07104419888f10c9a38ac71d929121aa3234a708682a1ab1d042f989871406278453890b925862f3a71dce2b18a631a486a8c7a8d8323ac33f86970d26013438b94bb0d820c4e71d88f10e8238ac8c0946b18a61a0c5d78c09179e17cc19b844b01e60e7c1894f61864e0a5414b81f5263208b425482e31ec11b065ed8c71195a305462e8cc10f76112c26686c09c7731bc71d8c131772316c65b8bd90be6112c27f926ca9770c9c14a829703ea097c1858309116e1ccc25354b197520cdc948432d804e0024467832d15f3311c48f88c919810cb647586970d26193438b94b118de311471d8c131772316c2f980f3066e0cb41cd84ff15f152c647888eb0d2e19fc3498741293e23248c0891f2a7d46068248c67191a2f1460f84ff2301527e61e891f119231eaa4bcc47278b247c66052918e822ebc5d985f320bf417c961527d923e2f12916c391072a2eb2013c8c9004d34960fe8d58804f500c0139430962f525c23f466f85c201aa013c0270d3a34941c783d707860f64a42866f1952327c6158cab17ea2f5c60893e3164a112c58b466f919a19bc91686bd25213496013869d090e0024475864d119a49f46548af7167e2e1464f8c6d18563284655914317ea31fcb2f84110e8217cc6f88987133229245388a3b13c2349436286c3258654cc34c8bb729ea031493090b906ae2f5c0fe820d1a060c9c14b894b01da00fc4d581c702414b0e2f98741130a34c426687a3204a4f143ae8855258534965fa9169251e349293ec8cd290a002447580270d3a233c35886ad163a49f478a94b10d32527c5868b55173a31e465a8cd5282230045e18c1d2a821d04a2f91f9872a47e2a58d49f297549f6475864d296249f434c83271e8238a425484a7030606cc21b8dd905c20a3aa58d4b1297732d466a874128be19e2a58cb1d1eda19bc48e8cb720924b7c633549f8d7a19ba34ec009079a233447586b10d5a1a74a0a934f0ade165c2c8949e8d3b1a74a3a8363269e15bc2cb85e5293f159c45788b90602224aa3ac0b103020382a0ac363026e0afc0d984a2a7e71e9492853f18e821e94a3a536f9872553461b4027804e50c296fc741099a039a117cc1f1812303496f8c12804f1ae44678027045e0e3c1e683d707b2521498988cd25214c4e64f8c6d19562fd45eb8ca318221e94097422f801208bc1939309a59e4c4c37052cf8b464b3a117c009119a23ac32680272802524c46786b9045e2c74a42927d205e38b465b93f1293d08be004802716ee1b842d185950b361adc45788b90602224c04382bf02ce005411740278012009c19383d726124c4e0c8818b09514c264ce86e1259f166c45c4027919a009a94ec4111d550fbe48e8c38804f002446783ef290a2c7435c802724fa0e3c1ec9291195231b46158bf518fe2edc208802aa5232c74337922d1a4e50dc5f494cb1b1e2eaa916ccd5245a322a93ec8cf163a23ac34c927d195231b46158bf517ae31fc5db8411030a00aa93ecb1d0cde49f4a1b8bcb17d2532c5d581851b1d49f63378b1d1c6e349c66a922daa8248b2693d2b7123a349c60f8be507264fca916cb1d161a2d545ce8cb519aa30745f1941118021d04a2f839323f1349e20892b68cdf4b3c63c402787de0024467804f0cde0f6401392b71801009e58e8027023e350c48e8d208cdf233c33788eb0d3a349c3709397279e165443b86b72612526c7b781409a4f074c0c8818f094612a40a09161063e3e4a1f7c009119e19bc1e688cd11d648b41f7869900962ddc4ce86e1272e4dbc2f2851f0aad2dde217818f06c50fbe32688cd079a19bc35c804f0d3a4d44033883f0b2a349c9cb92fb2aea206435b930910aa0054a4d829916ee05343598141080e02dca428f3b1a420fbc7168c5b230b1ec45ec4d219952327c615914318b21d0469043ef87de46146138c8d089630328c2c5f31d4228ec6ad8e052212247494e8cb687df38dc2f98ea1147627f470291091eda24741f78c38a21350448404f3ba5b231e23b4cf3b1975198e1c98d8e81cf442430940999806319c5f2904922f5002600488c901ce32fc04c8a5881cf002446480e6830b0e4c1d58ba881cf198c00480e710660264a66800901ce1f843ef804f0132061463c8c6517c6335464584ff0be6500c98088cf183a5504988823b1d062f0a0c2c1850012039c3f087df009e0264a0194bb0ed24c449804769963a1e7493e92910ed2104448d8c7b191a319c5f2918517891da661c8c2310b61da2988c69703b20f64988808724654c363a490d2a4fb2ff46198c8718ea2f7c63094b1177d434e82f8dfe81cf0264004927d01ce4f9c36593eb0a8e1cec6cd81a921a549f600488c924f94a768128c66a4fb0264073800924fa500a94cc6e90c8149f636594b721a6) (ReplayFast.packedGroup 6 0x1fb463d4ae780123bc458e88c91eda2c9c5738c69184e30345f88c8d1766112c20880c5072a0d4c4f08cff13fa42d46fa91d1029a3d1a593cef1107a417c7fe876f0d2617a40e0949726cd2b9e00488c91de22c745738db716da30bc6128b27286e2fa46028c3117562b8c32a80c5072a03cc4cc89ef149204948e382f516be18fc8ef8979047613fc9b44db780123bc44648ae7163a1fb46db8bf9182a2eec2088f1588963baa6dbc0091de2232457387ed0be63db458e8db717ce2fec5d3844b15c6195407989ef14920dec31f838f09fe23ac3498bec9b6f17cc0048ef108223c545d48c170caa03143a488c7130e27ac51d8357062636da78ac4110be60024778844b1dd62ef43a48ae3118e27bc4ef8df5029a3c547a3c69325853c5647591d1071e43345d24eeb818a0e548b147ed9eda2c746388aeb16f22ccc5f78c0b0a9a31cc3f68bb10822284c1ca89ef13e2375c4ff8ae3157e44dc6b082ed0bf224340f3829f0dd61bb46784ae79eda2c7461c8c7b1806307c8c08bc508221a4c2f4839515ce00aa6a1d3e71a86322c63c8ca90c9e30746008a69004e00244648cd52822517caa08f15107a417c3b79453097e2f0cab58eeb14253c56aa08cbf198e535c3a494530cf1350e6a193e69c271a6495e4d4394d2009c00488c91a4e384c6a14d27963a20f43b78771097e07f482f9453292e349c5d58c25185656c4a1b8be9180a0e546c74d27963a3d1c78a8d2718fd3d1e95b946b1e8e24746088d25176d525e8e883270a8a22e2a35cc7b1806307c6928bc4a8a71a647fc4e139192384ca23c3ef1855384e4648e1318fe24746464e138012009c5348b1d11923db496c85f31c26514c1ec8ff90d325184193891d288d518698486ad0d6253dc714876f2006213445b8f7d061a224aa29c91d256e30446518bb708962b8c9fdc9ef1425441619383d726121ab43588e291e823b6c254876f03062132709ccab27f6300c66486bd08221d240738987097e2abc709890094d3009c00487b5220a31e464585f314d223249808c4f191632fc8da88cf280a319460e8bc32892122c5f14a69ab76233c3da91051802322c63c8cbf004e002446491b514d2417e82f90a494d33354a2f8c4f186e10242f98cc714d21d245e180ad26bf1a5c9485105804e1ed488288c92602232400491b5119e5014a2494bf1f6f233ca2494d31f6e514c6238c3d187e301c5d68c3b26be2f32a29c8cf2892247ca69544984460f4490f5181998233243a49180a80b1a5c1e988eaa20b4414add520f8e7656fc35751058f6a009c4679104a14b20f43b7877129ee4292534c3311c8e27844c3874914d23322882c009119246d49079105292d4a461ed88eaa20b2c7494892c31ede4f1ca029105184230f45d68c3b180e2fac70680f3072a022aa02c69711d60f6c027814303aa073c42681670ede005ca7b8e3d0d594b0e35886b7285e53dc424876ea52320f482f92f90ede1dc42758ac91a110e6e916839b174d441658e9105184a30e45f48c0524b22eaa882ce0d220a4a4494ec91f183d4a462f9927d1d1227bc6eb8ae31c8e2fea8dac6930bd223ac39e87350db60754a1790d59aa6213416d88b8a15b20f43b7877129ee089410e92faa0bf20f43b7877129ee088410b92fa9aa308746a8504fa9ee4006aba8eff10311ed64649430862707f482741e1832606b40f04027919a0c4c65a8c79197e30dc01387170012322c85688c919aa517c3da8c650f46417c21a47b599aa517c65a8741186e4a243498ccd11d61e7c1c783c3079a0f5cad48c010f6a2f8c4f09000a15b0c4c63c8c37004e00244648cd528be4c046458cb5197e0cb4632905f8a9e0cdc4678c1c8a9f19442f9874120bd0cb634988eb280a1b6a189c8cd06260cb465888c928a50cb618990d5065a0c4c2a74ef18d2e3fe2692c33708220e540be454f91922962196c8cf0e82009c19683130012153c9348d2511d60f341ec8b1d289223247784d258e8223c434b90ac8a9f1d044788027065a0c4c004869311d60e3c1e683d7163a23246929293118e153c4f58b2517bd435646491c8a15b512448d88c923013a2619b839b1d113496a1e891b20910cb6add8313804e0024196838f1a4a0c4c1e19289079a0f5c1ec88cd163a42b46168c1319022fdc5dc8c5b01e6104404550ad963a2be47a48c27286e2fa45e58bab184641e40054af9990641e457c4f498e823d2462a8bf1253a2f4a7a4c74111e238b42f99079130e280c9488a6313c228845248a711e92578c6bd8b57265243ac6b392c327762f3c8568bec95f3320c5fc8bdb1776435462e4313919a233c013832d1a4a0e3c0048313185e30b4a1b8c21180a1d0457c869707a60f6ca028be9163a2f2ca308c2295f330846138c2f00122eac57c8c230d26527a57cc655099a13fc2458f25179629241e88d891b6e2fa2189caf90626311448f88c9196d0c4e013832d062651ac61f88c92369527e46486daa8d71d044788d25001217cca3583d307b62c7450189ef14e2501440b8651258550162f48e230e6a04f4513855b096e5012a35c74111e20e3c00488c90db641e4a5891811f6e3d2458e833707a254d460446db8bd21cf439a818b285e076c04380850db649b645c88b71082224a189c74111e2009c1968d2500121a4c34b8313187e232448f91808627))) (q (q (ReplayFast.packedGroup 6 0x29e35c942f0c2a41841618d0680f3009c03c8cb3137252fc6448c77197a002466880a727da332c61a83310be623c45018a49130a34ec4c389e1155e104438b8b511732240c46a8c1b171e2f040ec88310e72193434a8c6324b61ea4a6648318d7250bc48088971132434c75b8c6317c20c8411092bc814f009c63b8c35066232242f988f1130e278451d841100f232cc4dc94bf00120d0c053883d10622b160628f4f1cba0d5a418cbc10c17573c82f40a7a97e26e40138c77186a0cc464485f311e2280c52489a714fe231c4ef898713c228ec03c8cb3197a2d445cc8b09198a182c66988611062250c5e081d92b9e1ce439d8c63292219342f084ff24b628b431f89090dda37d4176814d014e0a8414f86af12fa15e4255894c928710444788331018a45a485c835711f21b0c3628805058a0a8456d4831a97e26e40138c77191200241a186b90d9e50bc8b4884d064a2f047b888b103b2573c4499519061a12fc25282e10eed182ea5f89b9112a009c63b8c35066232242f988f1130a34ec4c389e11476104403c8cb3090e1c5c65e8b5116120d0c48188d518362e3c5e0860b2b9e1ae463195191dca13fc32884c110aa250c3c59061158a08f44a4460b83b2235460d8c8929961cec6318ee50b82229427f9635094e4ba41ea8be080f326e4a5f8027186a002403c41539502261203cc7530662322463b85f3197a2d445cc8b0919a223c42088987118e26145018a63155e27dc4ef8d3b149201e466593df19b620b4af188310eba240446a86c50c16306c4a58a1b1ace4eec07b8381047e37d40a98cee80f331dc64485f3140629244c28d3b130e265c4f08a3b0a9e318cae785e9178252d406290b91e9e45a41a9835717c2133c35c86c5071e07f43ac8079064e1cec0768297037e00fc0904e878d2a073c39c49b9a97e009c65e800913721d043a48cb3198a4bcc59a8b9f907a21cc48b88af1026520c2f494f69373009c61a94bf1912002463b833119a223c42f988c713be27dc4c389e1189a102465e92f3166a4a1c46a8c1b19ce2c5421e8b9f1d0e47f411e82ed1bea0b1410889b920662694848528798ee0cc42048e4717821d4c581854f17c2318c02485e90d2a532c2ad92870ab953365018a4909fe18fc0d289851a76359c869878705ee498aa65c5e90d2a5112a5fc027197a52fc983874119661d246628ffd283a21cc22c54bf804e335c63b8c35001252fca658895260d532e64494cb19951afe06386bf0c29532e65383310be63344a0e88f108221af4aa4898701ce235451d8aaf13c212fc60d916912022f0440e94cb1ac207f43ad87771965532e1c7839317c20c9c7b890872c6a07342534831906208346ab54bf804e329c6268937004e33420e1c64f038543ce47890f2a84f509ca6b43778f5a0dda707c6691c1d4e9e41e93a6a52b1e8c94a4eeb865e3baa985c42f261540963d19024a7a70dec07c80f727a5070e1ca81c29fb71e8c7ed4679a62619e297fd2ff0c492cc63d78b30a0ef3ff483b52c582ca4b1271bc8c91c6d50561e59414a9630194b10549f8cce53d2876c65121d912263d284888ccb1cac33251a5a9da3bc24eac09313a90e961d291a4a91b1174a46493f8d9a24fa9bdc65326f54c5600991889ddf17cc777529b901e4a6a288c23b2629017e15c805e89031c2c28843fb87f61202a47c45d2bb151ae3d295f68f9b01a43e6464580d21912a33c6232b0d002e335800a9d6719a475953b78e924eda6eac6731ba93a1e1978e869aff1a2c6bf525b8ca2496a7eec8891fb9517e19095caa0cf0cc4833448d891a495a6fac8f11be94ec61df93b0a86f1e8447050138d02404a9d4c921275149ee2f4927aa12f0eb484b4b0787ca2c1a1cdc48707354ed62bf95e099cf0d0c673536991be55529b3c6fd27693e8e2bf8fa2a627240ca2f51ef897247ba90ac2e5242901e66b38b9916a22c240fe8205041608345f0894b1cc60c9c4a392bd0a022f043c387830c7e03c403c52bd87aa45f2949c0c70d7e46e290fc19702a947263a487a11fd24c8c6b38e6312f24606432823f287d3ff641e8ffca09f413c3b85163a802280a866cc8d18722f146289049183e0cdc1378e88a16b4c4c6504f6591723dc42f54f4786a625b44f04f15988e311461f8c49187623dc2a74e8b9eca31a2013c8cd004d2b9e69e87888f571eac3d887a917bd1eae63087ab179d29a63708223052e0a4c18d825e8d3b0a842c14027804e00245348ae7079a1a7477888eb0d263a2c9a786cd0d5a53dc2cb876e9d170d841b1822528ea58026dbcc2518e231a463d8bb1181615346298bd128ce03cc27f92bb1d0627cc46095968d3b232434e94029a8717ec74546e1843a487a34ec009004e29a457383cd11921a745bb884d0dc22db62cf876e95cf233c534802700122c746a187171de22b9c61b8b0d173a31e46458c01183a2f0c32a839501e6232466a95411fee3bac4f7840d081e36248b4956b0b161b22573cae716da321c464891b19192db657388c916da472494980091de23c5458e84111b6e10447788c1f28d62f1425f8655018a0e54079876f208a022c8a886b918ce075c34987389e2b31ec48d8c7496db232457391c911923db457380091de21fb45b692b300123bc458e84111b6f246c60c8f15177d2db6778948f23020f5c34988ea8fdb) (ReplayFast.packedGroup 6 0x10240538c2f18721d043a48c2d186230dc887837309ab1f6459342859872247c61040a78dee1bd437c86e3050a029c65f841114b2320c63886e306864a5a053c8c311760d0c3a087490fda029c26a8eb5207247e4645811518ca496c5258abf1b4947e6208891b272a318492d8a491bae417c0278bdf21722efc0ec83d9274d417e3f088cf1de2576a81cc7411e713ad61a181031d6a233c3ec905f23f13ad60268343196a320462d8bb90822496c5248dd7217240e45ec44d586861a4c67192f11e721f7c4678ef111d60e3c9899541022a2f8c4868eb509a94c4e208891b2bb53ce679c8cb4a5e30f5c97840a786861fb43a6874b0e921d0446188c1191a2d645888ba119aa4ddc65b8cc908224c4c9cc8c6729f2496c5248d891bae023405393db108645442f681d70e7e1a5c5e295291d464ec460f53dba732230c1a1957503de15bca7b90bb0ede07f43f0914b009e54a41c781d9274f1a5c4679232a7331a4c3ef91fca627338c9cc42858dee4b1c37b83430e821d24989930127324d643ec905f05094e6665b8cc90fb2417a989c6f70dea1be498087490e820d0c9899399044e20f4142d451198d089e34987e511d617a470d88b90ee2004416d8285044d4e663a09359a1ae32d2989d377196e332441e8e1a881301e433386f70dea1be43718409198249c465f8c71190630bc1a1841114b24a5e0818bbb1d4642c2948c7e72521102603c86670dee1bd437c86e3081230e48878c25184e0d0c9899297184613fc3289359119e2c7294bcc370686338c1b9510f987243ce6109063923e30da1eec8eb119e0f726f5c90d252e2afa341c69322ed102619880790cce1bdc37a86f90dc60d0c20487ed0d06322c66a85f311ea26c450189dd157a496c6328ce3022a369648688cf2a81338e08187e51c8d1a0e1a186f90dea1bdc37184090fda0cc44788683272a17cc4d889dd24b6338c6d28c6099c723c419893950be6261469d88c713be261c4f08a6313622774208869319c61e743ef87eb1bd6579c8798b95199e2f7c658960d04164134af1876106ae418c7318f130c1e268488783ec99c73bc467188eaa72b323496cc91b190d4a1e2f98e7709fe502c6d2c91b18cd338e1a183d70786576c48d92868d0723c41a184090fda0cc408186830f3a1f643f387e519c63d246404ce391e21044198834319c63234a708c5499c717cc94a8987175e2f3c4f090b88d0723c420883310686391c3418f49191a2ecc64088cf164e3034671844b1b4a2e3a7a4c5f320f226c473b89dd09fe40dc5d788cf01e63022341c04d06621c5c1a187531ec21a0c475838f07863d22943d0491b6a54a2723c6930bd2474471dc04b245d040e77881d907b21a5c7c487e7009e48cc0a58149020644cc072831f08c6479a3f6cc6918f631e444c891b18ea1fb463d891b18ea0c7c3a98e47250e1d4c63d891b18ea013481c8e3a8fdb31bc46787d9164e3bc43f652879de207641ec86970fce129c0278463246540e63f38f6187ae3d848e84e47863e1f943498f3311d6474443b83c3207110268d984091a57323421fcc3f123e322a204c5f3260210246958c4f19aa32d447a843f1be2292455e925b121a319442a94ad0bd24e9a695c5f30662104447889b1130e231c4ee89e113ee496c7238697250e247c6228c3b0fb23dcc46788eb179a2c1c6958c06a50f319c92ec7e523fb047c4754e47a3fa247c5d68ea31607233c6034409a60217cc19884091c8e313c66a88f51be2261c52489e124b62c0c6328f7317c5391e34b85f30662104447892952206261c4f08e47123e30ec3f28e1b1ee623ac40e8bcd071e2aca723cc5118ce2c0c7b98be488134c042f9833124ba313c66a8bc3081223d46da8e46a4bb17cc198841111e24a544c389e123fa247c61d8bad0d2603141a9838f160147f66288e471789440ea6e93769c371f942f48e1a8eff0c743bf4897923e31e2333c079112e341c464936f11821d043a488c90f6a500c3718f3b22063e243338e34a2070d0c88187d920be331c693d3991991199e1a186672206233c3ec91f91a4e33545e18c1d2a823abc7248a12a3f3331c2088fa09e9b0f5c1938f870e2606ec7a65103a7de32d2790c8b71e4222c244bc8971a0f3284464942c912f01e43da88c92806225c61b8c2b07df23241f748978dc6341c77288c91f123c6471a83312206335444b8c64a20717cc19888f11cee13fc9ca4f8987b21a645804ee598f2232496c4d078dc6232479d88cf1a0d39768b48bc49a0f199c6838e35991a38d463f4d079a0e2edc6548c1108223a8a683c3311a0e2c345ce8b5519aa2f0caa08c1d11ea47e2683c5f3066223c4501891d14922b6e5e28eaf183d22660078013113126e6007801300222a2244cc0111539225e27f88f526b120c648f8c3e8eff1f9c458460b8bf2140473b40798012009c65e8c35066252fc4dc80790e821d246598cc519a2104430593ed11aa306c3bf81d910621ce439d925727b61dbc42191030d591dfe6448c770be62f04a5a8b8f01e60e544f08cff1c0a2d7c3bf863e90631b3ca1791511f1258d43fa87708c171d046598749198a31dc1a1883d106227a46cb860b19122f0492e8f4e90633314659883d186a3344208833118ee0d0c3058bc1018a42e41a9835717c20e3c0fe83270eee0a5c45c85490099)) (q (ReplayFast.packedGroup 6 0x194463047ed890e148434992f111d61e743f64993996a04543a092a48fdb17cc19b891b169a2c145ca8cb117be1d0411d8a03130e2b5c4e489ef149229c4531886b25762b7c3c3904d01f203dc4bc89d508822594100804504e51df6aaf8c1c8d8303e4abd42b59f321c7c1e68c8d2092335465b8c1f199e1fb43a08337105a1e7c34992f11406261c8a288eb17ca29245388a63097e46fc56f8e851d6e37046648bc509ea21540fe8af5261653a41b08d19019a0ad4548402d804e1be437a88cf0dee0f34117877d1daa32fc52e802d0f3a1b023bec0270df21bd446786f71326009c37a822f0dee0f3437c877d191632049b68c550f46297481787e70d81297618f8877247612a49a795fb1ea51df601386f5045e1bdc38f86e30be61fb452e925b0ca229245288a4b1b1227dc55f8dbf167a0cdc2258a03121a1d043a5874d0efa21ac4368b8916864aec07c80f719e12cf660e9295182529761e680270dee1bd437c8c0918ca26e422586c1063e1e743f38e61247657ec9a784a88fdb32dca7c8c67183e1d043f64993845e0f3444c88cf18de314c3d18c7918f631a42a686c10fce39846db804f2476135634b923284cf009c37b8c0311ea099c60092b3015a2fbc5f88bf9004e1bd437c86e3119e040c67184d5163a2fec3a48f4884cf009c37b8c03015a1bd437c86e325d62fdc5f78bf117f2338c600929517d902b60568c21004e1bdc8318c38845f1f941b940ad804e1bdc1178267258e009c37b80ad0e924c0401386f70dea1f64a028373215a3edc66340ad804e1bdc98080270dee1bd43ec9405119e0dcc7db944901590dce34985e911d64864917426784ce311c65f80270dee4f12133c22f004e1bdc69580270dee1c7c133874106e51c7e47888f519a9099e01386f726021c7c01386f70dc6233c1334977996e4a5463342678be625dc1338c4f183a0cdc7778a03178627bca028f1f0fce2f8a133c5f3123e3114603929518761f94a028bad0caa099a4bbcc51183e433419b940514061f9c4f78f1f17c91c7e01386f7236508be01386f718064aa460041c98392507411781c919ae01e45ff8c89186a1c7c65e89770e92331498388731ffa3f84333908692ef582c63b8ca7186a1c7c66886bd11e217cc19b898701ce28ec25f8615016e4c1c61a8cd111e231dc2f98337140627bc65e89770dc600243b9876f044608944238be1269e532411d836317820e3c73749778be60cdc5018a4904ce496c5e08c6307961f6c73d876f108e532238fd60b197a0cdc659874118ee17cc6538cd111e21af4501898701ce27bc5388a631476133430a8c63016e4c1c38f8be10f4a08ec3c288552c762f8465983cb26160d941b181fd2bca4fcc68c8cc48e3f31dc6538cd10d7a17cc19b88f1130e28ec30a80b707921fa419395110e3e4c242f286e31ee91c7e2f98337130e28ec30a80b701ce12fc5018a5d149239dc133903709ea2f0407480491ed6155c0df85d10e3d249e11186e10d7f0a5c14982fd04bd08be0e48cd12a02072668387b500f21afc11780270e821d244648927196a331ca0183cd0391249e46494031192511c46780790f6a08bc35f88c90e921d0446188c1004e4fbc3ec8f4d124e38dc63f4927879a1f64475864d004e1b8c4938f89215a349a493c679123a30445db93e317ae112c1cf8eaf1c920de233ccc1f17ca2f1456d823b073e03cc59e41c9907a3ff43ec876f0e2642b427281bb269e0722117cd070d7e2324a0188c926de233c4648e35004e232477286e30be608bc33c48bb8fb20f344578847124e2132117c993004e232438985cd0b7e3b941e686e3045e1f644758f87115e0c9442394c9117508be77288f10be6232401386e312ee1f9c3f28f191a421af411783371cee13fc6d2c91d18cd25de7728993004e232438983cd0dc63d3447588bb1f124c2c690939712ee38ac52fc91d196d22ee32685f31175264e77288c9079a009c0dd81af119e128c253842f269e10b452f8e35004e1b8c2f989930cf332a466a8c1d0cf2193c47a8267164f3e245e14a5f8fb221343b784e529ee167c84e4993864e009c37189930f3a1f9445193cf12ed264e47885f311d6193445d8f891a421af448e822f196e319c4c4c3370a9d22ee4788989123a22ea4c4cc1f04ce2f1245dcc1104ce2eda3f6c33726591afe60088c9256d0dcea608cb4819326240644267866e541c75741c5903a22c2056c0ad191501e603c80a718ee32f461a81c50df21bd437b908700060dcc13387410e9232cc662951d08130c7c41e88771161099e37b8cd311ea000c1988c89197a40d453f8ab50dee334c37c86f5210e1b8c668951d082217cc6f88a4924b6318c19888f5130e278455e8a7105d22d445cc8b09063e17a479988b910aa21dc40e890d198a2404402844b089e1b0c362829d054225d44b88f13138a264c281960d219e1e2c1ab826704810dce0538079038a1bdc97941c5814e32f403c81c50e821d246628373081232cc3868f0d260e199e444831f107a414483b41c5814e335c6538c3518ee01e41b981c50813506466941c59e1a0ba42438331191217cc65e8b510dc6334420888f10d7a40d44d88e772a3a297c55a8d9713ba140c48086bf22d240dc46a881d183654e407c85d1038a1c7a1b9c0a7194e313449b8cd0814f01e41a186670dee) (q (ReplayFast.packedGroup 6 0x246c5df4f4981324c042b2903724ae13ac7a485730bda1cec39a81d711c63f740354f49a4ae34d4ab78f490d5d40de2b286cf285e454415894252a5e1aa4972405f9a6a1ab4acf934b09e6004402f8f2705c2533a594c2251b5113cea57857524ae1b342798b2915ea585428e502f998232346339285196d400e6458c7918ca17cc3d490d29a27203c6894fdd8ee60b8c3b74e9b99823a6c9348cb69f6f058c8424435997e32d493484349f3b1df460f4435886a32fa7bacce302c63da412a807e99c702140438ce29e9b4bac6014b49890a2d2279dcf8928053cde0b2800f016a00a40c6924e95232a44a198a9680fb2f9460f8cb71d0a0e4c105832f00f92bee57d8b43171225ba5a4c8911692128278cc049257a0a5455581f526320ff2737cc01183a0cbc6008c1d178639661ca8eb89c8b0c74720c24b05292b5e65f8cb50e822b5a04cc8cd013138d63598de982ba00a601484029b9722e44578301065136966508bd70f62372a6c7c7b11e0535ee63c8cb518ca13341654b2790462fea56bc7a31ab12ab611686be952b32d46328cc70f46356452fcdfb1d2117be2ad85590b3217ba4cfc60306a5249e4d982108f6b1f841e889268cf31eac65d8bdb0f823172331c6b724ee1ac21c8c39107322f1a21cc2e50871193e2d084f287eb3b4c7a486b48133232471a88c901310f9eaf283fc8133521479d80990f6a0f3446f81c908460d8c9f3948f1f3e0fd41f38c9f195632a43a0864f152a328c2018861104651d49428f8918b1193e1fa8c9f11be07242f987b501323e7c9f38d6f0cc619e41148e2d1e32316403494ee87cf17cc04c87b5079a237c0e4842306c64f9ca478f9f07ea193c1f38a95080651d47c4899f14be1af46d24a959f3a57921f3c64f0be60f342118f9f1ade19e44cf83e70452210448e8f36933f32d435e8c648cf30f3421183631f3e3e24a3a84030cf2579235ec741083f1e8c6f440999192521404c87b527ce0fd446f81c907ca233c79d93dd280217cc20f8bf515ee2e1464f8cab194632a485a8c1110c2208c8e8832f250a19345718985118e261c62c89ef14922a044f58a3b1f12352ca4f8bb70afe0e540798eaf171e34b47bd82f50c7e106c89c441f8be64f74a00864f083e1af452f891d1806307c7da832f1c8a261c6338a3b1f12397204cc099290919e619387e707ae3d349848ad726961ac40348065108210940b191ab117212a473985eb229a077204ccf3b27ce233c1fa87b5112a121c46f81c90be602645fa897b167e327c6558ca918221d041978a03130e27244f78a7114c6198c5eb93e304161e941c9946b209a09c41bc960d08a62752331c3270fce0f5c7a693091a6a495c54a934b0572084c42087cc813317cc9f388cf07ea1ed446f81c907ca193c20f86bd07ce297c3a086630dce300c5f28c1f04161e941c9832f0132363c7c48bc48cc70f9c35e864f0be62ab495b891d18ce3e246bd867887cf0c9c3f383d71e9a4c2492b8ad726961ac4420842502c624741f3441f8c9e17cc6008cb5161a50443a0841f1f12319488484cd0f462924165924b14ca0c9c3f38855038a1d7220fcb9d183a2f0c0e1c32f0be62b7c5248a511bae267c0e143f58f6a237c0e4841f1f3e108c1e6821d044a4f9c3ec88cf1192523c1fa89151cde05944238e410ede22bc26f808311250fd6112821d1ffa34ac41e8e590cc62c9c48e8a9507ea4502593ca9107ea0f9a331ca9707ea476a20fc8c90f6a4f9c46f81c90cc63edc79d88cf0fb217cc20f8ca117ea32ac6518ca917ae4f8c608832f15c60e4c4f78a7116be372c07987b1176e514c62c441f919e193c593841f119e193c59385f30fb23dd495b891d065e33245f2874915c60e4c11d89ef14e22d7c0798bc528a6319c3d8944c9f6f1ed43ec832707ae3d34882945328c13dd64678f74964f17cc9ee8cbf180250446638c1d065e1d244d889dd22122b7c5934663919e1f647fe8d2b107a46ac3b88fdd214a2b247c48eb509b64ccc929902f1f6e198c44c900315393ede8a090031529198e2f9883d0ee207f47db86bd123a300c5f28bc5065e198a817d1db152e400e22f960e9fbb1f641939497200622e27dbcc1d1eeb247460f4f4982ba454272cc4df1cb25812795c33b129935be15c8f0d279a21d40088163080635bc91043f582ca021c7958f4906be494c4f183f49e93059405a8fbd25893cae066810101693c3643b82b727993b96af2822905c2494a1fac16526963da435b83f50ade58741b14eb5908e3caa427c06700ca213a73dc065044a354a737d22100d6057448a4e61a442488c1b1822528ea245271bd24915211596421856f2aea559c76992c90aca1adc0b2956e9c571f84a244dbf8eea04b43b84a17a2ba0af24b5c501142d134e023896b09a535ee1978c1e9a571f648534d279b7e36446bd4d21806a00c4019908e967b11d46904a53967a05945294d2182c60954042870d19c6420a683c6c51d41338e2ba81b0967b222415b8fdd0aea206a56bc5732c324e5a45dc6930fbe23aa15ac0270df21bd446783cd0dee1f6411788eb215a1ca439382b5063e129c18688b6856b224c24288ba805b009c37c86f5119e1bdc371802d262a0ad44c9ca59197d1fb625482ff09450ad617483cd056a09943be844b066e3e6438f85f313261fb481c92871236) (ReplayFast.packedGroup 6 0x21c0b186b1285e1cb4191926c8397026402f87e726be233c0e584830d5617843ab86cf285e0c8c7b882d90b5b10e41fe41cb80be026404381cb1126058c3f38fb70d9e50bc19188b105b210e420141cb8132017c0e5843b02c6021c3f3935f119e10d435895a106460ac493684030ba21cb420388eb0b5a047e08f8c028b5b1114279950b106241e42f985ad1dd6247c5d6478d865e16b65d38bed17f22fdc07984ff099a1e8c86144f3991631e46008eeb178511165568c1c8397058c3f3935f119e3da408981bd0396459221ac09900be1f6446784f30dea1be42228435169216b43c6852505fe0c146f288b110924b6a3c6c78d02ba51d4426864500d6179c70c8de48f1b0ffc202922105f637922d6c6f90fb20f7439385ad0a4a1bbe17f88b6886b111404c84f30df21bd437188cf00be1f64a0290a5086a16b429282ff116e37944588723109a057435a94f70af2006480245ad8b5a05746a987d5172d16b68b284050d9e0acc35a94f7200910d69b689b91132194421a4445813213cc37c86f5119e017c3ec935f009a1ed4355831d1bca1bbc0ae8445080e00a2222c05f0132233c27986f90dea1f649af804d0f6a1aac2d693dd063a3794377815d0d9e1b8c6db84450f1a1494652877e8f1b017c04c88cf09e61b8c3ec935f009a1ed437c86f50d5616b46db844527ba0c746f286ef02ba1b3c3c68ca5903a1ad42af8ca52a16230c71a832f255138d66068c151812305c92d8861100629f45244db798f6323460f8c031d462f12652c4452a162ab44188ca5175a3a8c5f54ca59dde49f2556c91f180d11166278c1d088a509a3c6c77f060e10122d6c83d235513ce467805f0fb2026427985ad011217842418aad0f1a1d5c367942f109a3dc4594c2d305ba0ff2556c5e10fb24d7c3ab86cf285e21341918f708eaf1cecae486b08b5b026402f84f30b5a233c3ab878d155a2d2465286cd0d9e50bc76e8b28994b34d45c58e35043a08946524d139a6a0acc1548ca5a90e02025c5d2210856179c8f04b499d924db44dc88991daa2a648ff952321112ab63c687d90d560f74961815d109a354c3b787d5159253dc1fe86ad0e5a51ba3c6c04f0fb21a5ca0292c302ba4f1c7b7884d1aa6050c3b787d5159253dc1fe86ad0a4a120c17f8731116d1d5e04c87d926be01343da86ab063a379437786cf23191bbe18e87d9109a01ac3bf82211f5a0a42355cec923b64db444c9377153247fc92c8b668b5b34ac41e94f72c3638f427585e70e6a1a5c90744f38fb202640b192c2886b22649bb8013001e00449b689b91daa422454785f309fe1ec48af4213991631e465f8b9d16aa319466394ad23b62f8c5e185f309fe1d2417487b100823a642f88ef514ee16b43768d6b14ad017e04c88df00be029c0568267119e084c1fac02d051730e4619891b186d084e04c88df014e02b413383cd004e1be437a86e315da013467287b50cf236dc145947b04264b6410985f320f2246ca06428b85162d241fa82ff28ba12a40eb915087eb128c25081d706020bec8a8881485174d3c216856f10864bea133c26717d1017e04c805f0dea1be4980828b0e4a1b34a179315062f0c5c92a428b8132017c37a86f92602233c28e86e30e2e0fd498a8f991f3a1174a4784350dde23b413285f3051640dc56f8a4914ca36246eb92671e9e0cbc0628ea3072a12fc5018355080e1d5c3c682b715ea3d6c9298a3085173bc41ec81d90d2e48cc3f8828b094d0fd604c930100be1be446786e307ea2bb45c5948f08ba2bb410984f3155a1aac1eb955c97171be437a86e325da003c008936d13723b5454c91ff00364b9c5474aed9de20f640ec869724661f840274aad8426101c556891b20be2ff2556c213009e1354355c91b159913561ec81d909a90fd6980856526660fd47cf83cd1eaa523c112936306c601ac0c384a887eb4c0402f85652666026437c86f507ea57b4a7b86ab08ba100c00882b11a2521660eb81928f530f647a547698562454440c46ef9982323482494e718ce333c65b8e4f24823bf2109ccc118ce333c3d4924c80bf026438b805f17163e6440f8e9b086a084c35c891b0ed1084e04c871717163e6421a805f1d364f749808d35119e1ac43568f9d02c6057442c9475042619e437784232a4d084e46780990e2e3e6421a83d70426108c1b14213809a3e7474d8f990dba4f74377879d155a4ccc035948d0642437c14b8213295d2ab60348567155a4c5422e82b325b921660ec86970e711bbe13285f32802207c42c8cad17f2317419786ee90b3216440f8aec9717017c04c9301119e418c366942f215a013c9888ca5215a233c83b843b171542b61eb87e1064208847789083809a0a5a83bd333239622a41fe82d3159212844728770a0c71ac4356815d29ee414447191e8a0a33f743b790398b2e01aa730c3d903b21a5c0a24ca5879a33947304b8b8cf213cc65294a317153d269dc880297174f742798f49198233245c58c029e93557c52c88590cf23d24a218bed174e2fc453b84ff22fd3d26197891b190e330c9868c6089e73074600832f27ba32fc66a8ccd198e52b43a4900280bf4c0404c8f4909e61ac40b1805e89e71c5c7cc84350d721b34a17933309e6117c22e93151f325094aef881d10aa1da448d902e89e750bc1818f5b09e52e3e1978b8ea06f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1ca5c411380be026407083e5022621542158245009e233c6bd843505ba0e943ea85e10b8e21d49ee86450f3a226c451812d2bd24ccc250838f0d660ff414c851b0722293a28dcc0b17de0cbc28d4391a8020e440978a7f100a50047e98823190232b45fb85f30d7b0cbc869464580be026408980e108560914467804f086a0b741d287d510ea4f74a0085c707ca35ec42a83031ee2207432284a1071e1acc35e8a7f100a0a641fe46bda80229cc35e8e2d246a40bc1c8d40114e61af47168391025d1af66408c5b195a304cac98bd88d67501c657412f825e2fb2322d2150d5910ae04c88cf0fb23bc402681cb214a224c37a85c7060637947b8933307cf27b44264303864a57e2089c05f013203841098245009e0c0c467842b086a0b747b481131e7e1f5423b90a309de0f9ca5c451b98d231c46298fdb18dd04be62e8c0918be316c0978bce87cf01a436683e688ef178488d812d285e521c39d851b03ae387c0354435a34a1be426a442babf657b2181c0990426091477888cf05ba3da418181131e7e1f542f088b7115e0c94a17885107cf521c2b3847686070b747ba87d50bc210e445742dd8dea1be43ea42458fce3d849af804c8427026446787d91de201340e582130bce4ccc1228b971ff509162f3933310922134455942f03ae05748f38192842722dc4578325108e2134a17933303ae05740c9873b0e7e128c84280e3140a1bd479b41cb87ae52ec8e840e180be026421a81cb01c20b74467821310ee0c1c186830128020ff491085e70d9a191437182450f3a0f9a122d4051172534c40e87570605084e04c805f086a072c16e88cf01c2084c17f8305048a1e74786842b0bce229c91092db122207f435e86b32802435c877950b1ab2298c6ad929f123e24146238dff187d1af6a008c79197e335460e8be304762a52215c05f0132038416e84350396233c109830505fe0914786879d28de2074851830308561b8c3c646b3998231ec82494e718ce32dca6983d30d7910ae182842b24a600a435982e3285e1cd439d86972b9110ae91083f7242a165c357430399aa52b441842459ea622c491092db24a6019421542138132091491085e706061b8c109879d0a3a50821f3c3e70f1b4a7c6608c7b12ee32321f3cc8b18f232fc66a8c65295a3ea2109c099048a48842f39405042509161ff83fd02ba0594af286b28427534c04480850132225438b8245116e22bc37182fb06320f9c851942f228e19341098757a1de4a7c716872da30a32b22d6c2b71399147615b83e71029106685185ac87cf26740ae84048723299c53990c528550c0e322942f05520c6445a921507f9091645b8319285e1912070c1cb086a017c04c824501c20b74467839111420c0c2418f690c8a1b34367922107ce36a2181c89b025a228404383a50a3a224c0d68d6f2bf62bd439d922100fe0c0ca1743918132017c21a81cb05ba233c12280e10722179c2f094df2442058c7db84030d9e50bcaf282b11dba1aca1c8c3910832120c7b484f30c8a22d436686cf285e10ae1718da88833021c20c81ad0e761cf436686cf285e1a5c4748edd1b5208645bd441982c613cc1ff915d080a22d4215942f1a8e57121c8cd6f2bf610e49109605116a586c2418329060601fa16ec43503960f944678d7b05ba330463d8c6718a232dc60f8c0317ca10641c8832f20b919163ab86970e6913be7bf8d470032004423bc51b08ed10e6a58899c85bb0f94aea8d7a848b1bd437c94de81c3072c21a805f0132091446780e10906021c0b182dd1126338c6b784ef28ee01fcaf5942f24420c0a16ed3730bce488420192b105b22a72070c09900be0914a0288cf039610d47b484f305ba0e945a485e11ee221d43ab90a3285e038432242dd9ea622c4910960510a2428c17186b2848b072c21a805f01321e341ee800b119e0914241808702c61ac435b942f0e5a4dcc936889310220b7420142459ed213cc12283a5220617847b884390ead002e6458c79196a31946008be300162f0a418cc8b18f232fc65a928518c91f568ff908918964db44dc889916ce002e2f9800a8f1b072c04c843507ca1a5c46788eb1af6575408f477fa51e30f2279cb29065110e6a17921526ad0e960438f75112509169b98f53116217843da816302ba422476480130022312c76a937715322d9c4ce87a5074a2a3a0e5c05f01321f9c9af804d03961bd437c94df063a09141e888eb052a1c9c18588b6848b017c04c88cf0fce4d7c0e586e30dea1be4a6f831d009a10d4122843b0a4a4f24182877f116e3d4c14885d105c601ac0ae8403080e36dc44b844509e620c483c85f30f1a23b448f8c471876153c622441f85c608b2122c31d0fce107c3bf8f530872459420282b72145072e04c805f0fce4d7c02688cf0396021418e87d507a20a5414b93c9048a087c7b48081154750bca4347d580be072c18e808501321f9c9af804d119e10d43ea852527921dfc7a9829105c62a76a17934b10a11f5602f81cb01321f9c9af804d0fa9293e7da902e912f225c61e47d5863a1f9c20f877f1ea61ed421cc15d00d610e456947b5a4361ac220fc08501120c1c7d6840507fa0a440ae87d48397026402f87e726be233c21a81cb07a223ac32687b509063da4791821f042a50bca438a3115462a745448a4f17161d042f9841e8f6b) (ReplayFast.packedGroup 6 0x40946574757997e322c6328cc70bd63b2a248d3c70eae519c76d95831c5218a42488327092a1a8c02781408eaf0a0435888c91a3e4e2c09dc6b1122e21fca4d90bf0c5a18940ab909b02761d5a396c21b0ee117ae3d087ad18b50a0646888c90e161c3437b872d0faa1b4c98f86d10bd624f4a6183250f6611a4a9c9215109a0b6425087f305023fba3eac6f70e1a1c2c46494c30e5a1bdc464893d0faa1c2c38388d111021ecc18f846907f220c4377884d23ce18b2418c7f322324bfc35183d5094e128409b82e5269a18b23eac6f70e1a1c2c46494c30e5a1bdc464893d08c21c2c38388d10f661f5409688a90b4220cc42847d588c2232418f862d0c4a505c35147b391020c7c79042b380220acca2d83fc8f534d3ca0a43cf879e4c5a3c6cbf9082232fa3abc4a32b4a129a396c8c92a3905860b086628e4333343d98cb48ddf1d9c09646dd9bb6450236dc92d23b51af60e68ef68d673314659882319a11aae3db87b9179d1916126879a8c3f473c21482d508051596385870d0025147622080f322e634e45af451b8e16221c69744778e820cbc974820b1ca110e6067862a886b432440d442b90462aca20cc373118a122a1fccf21116a04b42f5862d0b2254da1fad0dd185d0f7e05b812483bb0afc8f3861f03ba1ad425293c30af1037e8f380de8777296c035439186e613fc4608f2486e713fc11d839f01e6258c974432d910a206a181ca1708090ad64658098850f32346018c1f14262f12133c4cd04162f3a117d53b18d1089e63d8e5d1919084e15888411029029e92880a6815b05940568d3483971e5c459412f80ce3e3a056d4c51db9029e81e8c5e81332324013405fa666128a016c7e726bd009e466800b8132237c005802d014e009c05682670dea0f3411788bb07e900b604c800b0d2604bc02f8b011f121f942f483cd1c8e1bd4944927f0059017e04c812f00161a4c978805f1f3e108c1e6948f26c622ec25483632bca0764a3a840280bf0264097800b0d26233c97883e500be117c22e81cb262a1bd42ee87350e7a49fc35c942f03b223ac3ce8213103a509440f42139f3a3d34197822704260e5481b885c8397117422f86931176072c37a92ed2311072e22e845f24fe177498a405f813204bc005869325e2072c02f884b050e1bd437c9315056a0b7409688e5291a4ccc36685a50e7e35c433242dd8d264bc47788e3a856b178c3959333062e37a40354287825e026400586930396017c42586dd1ed20eec99987b507fa058c0ae8aab00d61f4ca0794af01c24c5202fc12f01323d347cc88cf1f3a017c14386e30dea4c5415b8ded022e0ff420284071ede39846db82651d460a2681b8bc2850f0264005812f0d260eecaf642279f32084c42e903711da4e5452c891b0caa00ac06285f3172a2d34658841d1e1d084e65f8cb517c64b54a6841cb813204bc005869325e21f7c778804b039600b437a86f9245e178c3959333094a0ff417d82d32a5900b634987df25e20eec99987b5005a0ff40ae84db159201ac45490ba83971594af6412f8132002c34993010fca17a447588cf039604bc1b994050dea1b6a0e5c2870df23b0a097c12f0132002c34993010fca233c47585e903960cb437a86f9245e084c3f28f7305121aac45b88b9060e10620e5c7e5236a1bd437c822710922134a17815d0d0606241ff412f8132002c98087e5119e17a40e5812f065a1be4143c5250dde120a097c7e5236a1be409741cb8132002c34993010fca233c47585e900be04bc19686f5245e072c109c3dd027a1a0c366828683971f947b982890d5621dc45b412f9ffa20f411341038e922012070c5dd0a0e437ca844063997e32d466694d10e823644031407d8be62b7a02fc6f91ee900b65cb87728017026446f805f0016029c01380ad04ce1b8c37a86f9079a0ad40168c27185e309461c8c23142a30b432887a30e822974874924a8017026402f80e100163e7c21183cd06c601f422d8103025e0134a3a84032bca1f9c0e5412f9de21ea43f3804e82070f3403e845b08be108c7cf8aed043a0894a3a942f122a1ad4a7b8d2a80fb108c67a84a303b251d2005c0e100be02641f2800b0876117c22d845d020609140278d7b086a1f5416e851b0bc201f443a843908ee044a03ec3a528024f7403e812f19b20f7c6428c1723d62ef2081c0990fb22bb402681cb02061bd408985c706063dc4424884d285e075c8d3410382062262089c5e10dea22dc1928495285e1cea081d1ff26da26e476a8b67153242240798655018a0e54020832f04764162005c05f013203840898089010a040c10982450016233c28d839110aa21dca0093dd074a04bc03e43a59c5a1cb462d412fa80204bc35e8af9218a298c6ad8dff0e410e4602f80e10226084c04c82450112021408188cf0a36002c18f842b0f3a1474a0093dd074a207403e83f909420e3c35983df0c8a0e441188299061d0f7e1ef886115f10fe6a00807d103a101c99992150b2e0fe418782310d5a1b8c32283df0eae3362322c12f2802191435e8af914be431235ecc810be61af203eccc1191a319c60184ff00f91d5e57c88611f411af66408cad17ee1af46094645997232149428cae87f30fe435a43a5863e22d42f383a488570c7c7a988b7074b4ccc92a872b0e62344c1fe4213863e02643ec82131bca)) (q (ReplayFast.packedGroup 6 0x1e146c0943682c3005c0b04ad9832a129425081bf03520e3c1f0866304c218e625588e115422a945538dd7140634ec6e48ad90bf6282c3c187852bce2524281863912ce34e4023812716b9077649e81cd094e0f54140932703b92be652c8a5d119224f4aa48ce3155b23440044a5994ba232452c893c8857243c06f812f0e1a1c1c52e88c9127a4c7c19286d3026623544688913085622c490a8c6e885724f43ce87db0fd207748f295b683bb0a0449e868f0c5602dc09a840703b90a065ff8c35196633443598ca483bb500458e949319c233cc570871b1fca077447093f529562ce432c8ca308562f5a0eecaa11662375c1a98bc6826b129409a84a0825f1a9c36888c9127a118490d40df82662ab4386870b025e2974464893d0266244c312862d0d1e54dc140831f01be005c0ee412f94ba232449e812f14b32be452c412f919224f4230870b02661894316868f21361ad41ff8281025e47ea0efc1612936077c2524cfb99f64d3c31a4cfb8bca165c6b888b90aae0c9c0254cf9aa963b6c2ef8e27115e339e192885099c729740998fe1217e1b4c98f86d1064a389c8f6416182c247b266cc049052104be00b8a5d02660594924847307fe15e42f285972a7204ba657c84d2781329660d8be1248632f2637c4a1094a3f3409f81350c552c161e280491c89297609988c9160a297436586f70d0e366c356856f166a1ce40e88c6f057e43fa637c4612bd92eb68cc8c2c972f01249174b8b996a378465f451d8bf2081428e4b4181e62d025bdcc8b1786300460e83af28952d26043857324dd2ca66738cdf17fd2c56ab992d3174d2c1609988c92a3a4c1c36586870d5a1cd42ee8edb27d52bd6110828e95bf170c25d866295a70f547cb416780ce15ac03f8166955b36cc1fc4a9d843a1dd254ac47315a51e366668bfd082230ca2b2c78d185d0a06386870b0266159400782810af1258e663874319691ece28584bc8bdb2344a00451b8096155a140c06709c618948f9862c8267232409982810bda21cc28d84818902116228dc1330bda21cc28d87b3050223243658d9b25f233e492b896326f2421ca9e883d27d117b628d82810266232452e92f90d9633e42f68b352a62297e2348889122d297646493068a371ecc09988c914a6146c50bcb3d210d1ece140813311a2232452e8873122e120450b845900124be49bc848d0d96366ca9e94770f652976140813311924c1c59a86cb1b3633e435683fb0ade245c2f688890e7657b4a4d47b3907a4fa43d94a1784265822502cc651916377c65a4963a4ae1ab4358856f02ae2674a8947b38ee23bfc40a4757844a409a1fcce570d610a06464870b0e1a1bdca61813311920a04a8e88730dee1c3438588d114a611a433387b3063e2c841fc911913390a0637b88c9127904ee46a8a988267234c14088d1119204cc36586ad0abe1d5c09d896318c6331465e8cd119122ab4665413b8d961ab46cd9549140a002409d4a05aa921b2c88386ad1b3611840b189172b3a437c43f962d002218b403482bd2382426a4b1c28102661b2c3ab910711aa366c0a686ad11a2438456f82bf15ea3b3496b8749277e2c744b1892d190e2e545828c61177e30645fe940b0f5a0e8c6ea841115422a946eb89ff15c634ec89b8df50bf21e0c3c384491409258e6328c0128e62f0c3eacd3b154a37523abc28102661b2c356855f1b3623444648b3514be2a542e885e70bc200242bc8edb00324de442a8881113a2294a4d90df0e72055c326868b00d6013446a862d0ede097c84d87571ce2087c1484757a8020ecc24885eb11c22a845528a7d1a761f543ab8d4b153912469b58c46826723244688281260e24f4a2788d502662c245a88b9918c633146538cbd19a2322460d8a590e92002461a8491066e1ae4369931f0da20c947b2881d242a21341718cb312c62ffca118a5c92c71e8c19b874911de13fc2088901156a299c5258a73134e3b2c3c385f90bf6218c6a09299142d04ce14088c9127a23549839549289e2344670871b15c22be4004949319e61244369931f0da204cc192842d1eca207442682e3280217ac763896310aa21fc36e846b094a12840d4838f07921adc470855f15422cc453e880317b9124646882810012232449e88d5260e552435684910d6104ce4648281127a23545708af919e60cdca4988d100121c6c98386b90da64c7c36883251eca20744269401026624bc64f8bf526b6104486d8aa0826717ac49e88d515c24c1caa48b0d173a31946008cb502660e5ca1b8459122e2a8454f85a70876280c67f85f927a52be6464893d260e5524230891710fe528436e413b95f221fcaa5949b2a6242fc2f388a502ae11ac03584a5085a04ea57cc6cb0d5a4de448b81131db52bd685f85932b063b6c9a785bb06c6124c39d4aed8f4e1eb46304adf8d961ab46cd846102ca245cac185c7111e18943168d1306021a2c1fe842301bd2ab63a488ef10ae20847a4902c953b32b462d8c810f5a37fa54acd9b02c61b2c3568a5f0bce17842bc90df08e633ea52fcd9b0d96511439d868b2b9129765e095bd06e62f8252cc8c92a92118448b887f2c25293e60d8b151d1259645f04a178f464944812820510ca218c6784a0590c634e24bbc3211f05258e45b8f211fc216ec93748978646087c14b4831809a0a423eacc8518be) (ReplayFast.packedGroup 6 0x1d245248daf02662edc1b7c7db07963d4c14088b0825f058449e8469260e2204aa486e3063e0ba459088d101be468c481812f0392524c58e8cf315c21c6c22b8f81125e17cc5ce8b0d198e30041b782b30e920e5c7a988b11b5e23841408bc30f5e0f545f1445798da2bdc5c28ca317ea17cc1598749072e36bc4708bb70f3a1ebc7a988b117ae0f54140412f85d22c8449e8487260e04bc7c085f308ae1f6c1b78cc5183632f46688bff18c623bc3a4832f26590dbe3ee892f1fca0dba22bc31f1ea622c49999255109a00a40e98f4086df1e743ed941311c104be1f28ca118da329c57b8b3f170a25ec6088ca317ea1d242f9832f072e39dc4d888c70c16140c4ee89f7025e4f4c07c845682c324f423493072a921b8c18f82e91642234406f91a3280205840e181c9292633ccaeb8ae10e360cdc3d086631f0224bc2f98d27173a331cac589a7136236bc1598a0113ba2f0c470911709ba0f2c1b780f70942110420382a107d5198e3d0833718da2bdc5c28ca9194617cc1599295130e36bc4708c5914c62edc1c783a124a22f5c0fe80491c2d070e2118cf5291a12940ae83cb1f99058649e8469260e5524371831f05d22c8446880df2346070c0e48ae102c2198c7c041c396422be40e18f809643338464441c387ca500449e93070be6198c5848b99198a306c65e8cd10d6632cc5ff88ef252a0cbc0e1898718c62f045318e0917c20f543f48f188cc717cca0095d715c21c6c49787a11a422e745868cc718020cbc1cb866295f332846368ca715ee2e1463f897b1822327c5fa935b065e0aca0b0cbf5072e32846368ca3193e2fd40b08a9f286d198e9ad8aa1154a2a7c5328d891bae34ec702929309ba47220b3c00f0cc649bc00781670af12b7e4ee863e959f0064331485f8ae62b3c40d8b49002a0aea372c337141625ac6a186e5128e08fc22380f707011c1e42f870695b308ec13b4ab1864e4534556d2bd151707d412f4a5d864e0f246c286e104bd2966606839717e1292e4b8874f21ed244e4b88e63129a1b9407b82f487e3251c4a68e6313460a74206815507e1243e0ae94d88e1b0b5415e46c18a061b02385cfed02a919c665087490ce11c1e11f836c8dd300d40188ef9166d1b964bc894701ee477a360c6e5215d19c663f8c2b182217cc9e5416198fe30ac64f85f302c118e63de87bf179d17b606683e28aa3346c8898be08a97318c2668cb28a932a2c4374545857e1ac228ecd53044201aa1bac3750f0d137637491ba8857330c47b8cbb0e92037c55088d5270d0b060188ab0856717cc5508a9f140638143a690af0d82445a140c4a1094e4ccc9a782e5031210da0efcca10f5a31620eec5eb18ba06a63db8cac82c31d0c4b64133994231b462c925b18fd04be636911718fd037e0998a5d01be1bdcacd40df94ba232406f887302c204bc240416194ba037c43988c9127a3f84099960314a62344aa4831f08d206a43338b21223205820d4ca5d0266580c439831f08d206a445b86d323ce18b42a28628835326740358319116105864ce956481bf297409988c9127a037c0b0954914b206a426c84e305024d3c35686b70da64c7c19282b303bd06a652e816114b2524c464893d11aa552406f813314b633a457c88d30ce2215443c887f0012077498f86d1064a10b48f6846b094a12840d4838f079239ec35b8663009617b42af8adf0032155c160889d05ce07f42158cc519661acc60d8cbd17c2200c3d293b91d6d10aea498ce119e62b8438d95d7264e50dc5508b3114ca2f749288be283bb00246748a5b217e1ab43589495035233ea0b0c0df14ba232449e8133121e244c097831f02c2138c0ee934f0da6508c9c0416194b633a47e684a5094e4d3c1ad86d10c5904be386870b1192530a06fca5d119224f409980df09ce1364271812f2a92235452c949305021ab435b86b90da64c7c19282b308b247b4a4d816110aa21e4a2b807f094a129c0049401080e48549a282e1071e234c45c81fb0f2a152411883d50ce210ac5ff8cd119121acc5e08c1b16822402215c71b1672575a159ca5d02662ab471342818266138c2738a5d155a33e2097c13301be139c25f88c914ba24f4383870b0e1a407c0979493121e23540ee8b1d11a2244c369931f0bda0c9421588b1103a485416c84a509423f341c783d505024c9c67086dd15c21c6caeb932105663fba215c13301be139c48785ed03ba4c7c468901f025e2974464893d11aa2c743839493097e1e7409687e923e2207416c82811fca3fbc6708ae10e36575c99082b3846245145968a6283bb407c09794670266138c2738a5d119224f431485450a9622bc67388b6825f1c34385813309c61364464893d266604bc92482b301021b7454940df9192297449e813301be1ae4369931f0da20c94215954911aa2964a498b1d15f221e443f800923da065423588d31fba50040ee84dd16122e646538bff186a32cc6688c890d662f0460d8cbd08220e5448080f3156a27944f88a4b134e29bc89b82f50a3913762158a5d119224f406f86d10da62964aa48af910fe47b42358133263e0c9446a887911a600247ee81dd02c24e243389401032a215458e94930a4233846798ae10e36575c3d08ad9242a4d1417088b90aa22ce41f08fe50f2a129ca1b84dd037e2cc431c4b398f420a4414b8231071e))) (q (q (ReplayFast.packedGroup 6 0x11ce09786f7043a0ba46df942f231a213222cc5f311de1d245018a7d14ca1e8441193211aae4604263913b13a228bc4be8fa301f2201c1bf82c522ad115e5728b2b01be30f42d3812f0e2e240c25580e122760ace61d8a550565110e056806301be10ac09d892d11a204bc37b88d5126a3b34a1e8c1908c22b8c48b8f69065e17045fe9171084644f479e8442827724b446881c9025e037c76a936d113204ec009800f00223b242f9865300361184181815d08862d9c8e9839715c62a84470935b0f3a1ebc3d68c4b211226e442683271ea1110e211913d0e1a0ff2215c93100c5105e414882b12e10fde009800f00222a3a159d25b28d20694378406391a6331c056812f0dee234465f80630012524c159808707ee21fc46a8917022611ea1fbc12f0dee189c61b874901be31e464585f3268e333459a87a710ae235460e95a9066e2a7c50191bf200623845388be30bba0e5c1d18d0f22e230045e1823100d60124a2f42b380c630dca4980ad01be234409786f70012331c65f874918f2322c2f9934716aa2c345ce87171206476c0ca88d5183a56a419b8a9f140627bc5248a71027e22541598c4f1282571c0e88fe11586215437287af0f5a2f8c6328375864e17a4252836faa62485445c42b3873a3a244708bc30f5a073c7118c64827f438459a4063998e02b406f88d1197e1d249a38c8b16aa2c345ce8c79025e1bdc0e491db0b4e018c2f0887f11aa245c60e843b08c2313c1ce813f0d721b34a1782e9196a1e84a1b82b30a762a7c27a8501016e33fca8492f70d520cbc30f8c0085d321246df82db11690ace2f987a1286e4dec5528a9f098e34ec70287871a8218fa09fc8d5183a04bc37b887f122e1184627839d0bc2169c0e48b55161a2e7406f8c790d5a1ac4a22873b0ace05741fb81db026e01aca65813f06c60b0c6328c010f5a13fc19788e115422a9454f8d891bae289469d8cff082e43b48c0844312dd018e05681c923b604bc37b80df166a118448b8f690b8e170435691710d721b34a17933311520ff415682d505a658546df913d094a12fc40f81d900c5077ea1786ad121e1ac20e4c12f0dee11d40b187b50d9a1ac2056c12f0dee037c46888d311aa02b463b8cc5191232f460d85f319a223bc0e48ccb1102552448b8c4d08e60bfc0048079186a22dc5ff83370bd22b8c63189ef0a9e3c7c5278cb3262e2f820e4ccd111de037c63b812f0dee234c64485f311a232f43a488d5183622544108b3508d2245c1838301061605840048079186a2ffc19b8985237e34c45f083c91b0a0a3c8cf8cb282c31d2409786f707fa4ccc21186cd17fe1ab4197855f134e29fc7d940ad825e1bdc46a88d111a6037c056800902c224b449881c903be2204aa48917189230846038c3d187e0bfc3a483370ca617cc45b8ae30bd229245388aa118761eb427f85d328d1077e09786f711a2058449681c9015a3f0406f800911aa234c0448c3325ae306463a8c87287a2cd41fd833708561d243298917130e2154180830b13c2077c1598ef311c20f241d184a703b22efa159ccdb0f5e36145ef41df98660cdc3c68bfd072e0d444708b8f03fa1ebc5768bbf19b22f7a0e4ccbb2a9212420b0c12f0dee2344056800911aa234c06f8161197e33344409549122e524c60e9347198e313c17f8749073a22dc2f48c650f5a56a46ba4161815a04bc37b88d511a2234c04480df112a24ec96b8c4f1d9a0feca498c1d268e1d243d389172b520c0454f88e1071e0e8c25381d9178502b609786f711aa2344469808901be11cc48b8881060e02b41fe8b351d9a4b5c2039333084610943a486cd15461ab404085911f921cd47c581fd0d2a058449688ef183250f45fe832f072e2b2a0b0cc79199a300473787a71ac655e2099c5f30e922a845528a9f15c634ec702833718461eb427f837528d104be464812f11a604ca097c12f260e47c443984808267037c8d1812f0112021417488d514a622245909307127a234422c831f0cce11a40e486e32bae33cc570871b0f420cdc0998f81125e17cc6938b9d16aa058460081df071e0f2ca1b8ead1785077e09784a7094228ac21695a682c317cc1cb935b15422a7c5328d891bae381499192931fd21b0426e896e826731b457b8b851952450c159929526b650dc62c8bf5071e0e842538bd714561fa44ce9228825f234c46488d51642234449e80df23464c1c09791f1026600240e4949319e62b8438d833702c2077c7c0892f198e1d24ad48a9f08ae575c52e836f17c5115e2a7943718ca0e3c1d083a317c62ac45e141df99e62b8419b871b292631b46548ca30ce217cc3a48aa1130e298c0ef95d714ba2f5c1b7c3a10f5e23820efc7a10a9e50dc9288c59071e0e841d181fd17ae2edc193917c82c31c6c5708cf3164224f498381611f0224bc2f98cc718021d241cb896d14762a7c47087af0f5a2f8c63283271c4e1b74ae381c31786534438c8dae83870734886416198da32a46518bf50ce217cc3a48411072e25b455088e113c21ebc0ef8d61171e2f5c0fe8bb7064e4af2099d1f1127a4c1c230891710fe04cc0b186dd210d04ce5678302825f2c84468893d01be468c983846911020c7caa486e302c204bc0e181c9292633cc570871b02663e0449785f3198e1d24ac58daf09fe2f0c1b78c64826731b465186710be6) (ReplayFast.packedGroup 6 0x5340e78e2318c6153c9618cb28267018c056908711a204fa031c8d3027604bc37b813311a20024117806306ea4b5a031c22f02ce018a117c13b025e1bdc09988d100120dbc1ba822f00c624b4643436f845e1cbc031422f827604bc37b813311a20024117836f06eb21fc089891686df04bc37b822f11aa04ec09988d10012189c031949301be24b476693bf287a30643a49387066e27bc5248aa106de0e3c1cb83a107462ff45ef8bbf269e58ac1598321285d0dbe06f8c750ca604bc46a8c1911c2336c3d78aed17be17748b8806b0642088495e8bbf01e60df43bd863e8567021c09786f70a8a0d8a117c13b025e1bdc099806311aa484c49a413391a6018c09d80ad025e04cc64283f711aa305c0b3846b03a23f84468888f045e0e3c1d084a7064e2f72117c3f7025e30c446a816711a232e47f0888f10aa305c19b80df18e6194c37b822f17ba08ec3d788e1154a2a7c69d8cff232e0df4ae794a8845f0fdc09788d11fc2223c0e8846b1862235460b833701be31cc37b83271bf2070cb218bfb177a00ac07986b9011654c42f48c5e82cf24c462441338276037c056812f0dee10ac46a88d1001204cc634936d1906303461f874908d643840e88fe110aa059c1178bd30f5e3adc69d8aa511c23acc9e895cf18a908be9b6812f03a211ac06f8c690dee0c9c6fc81c3094a2fc45d98407171e375c5508dd506de31520b3cc0d14b20e846fc8bd2826704ec09786f711a20024056842b11aa018ca498167027e0ecc23581d11fc208bc15983850ca617cc7f08855025e074423581950dee04cc20b88e10f5e1eb45e483751811105e5b48add180a1d245508aa5153e2b8c69d8e05163a0cfc6fc8bc90f5e50fc6b3896b201104ce3a486530be63f8442a812f03a211ac37b813311c250dc3d787ad082e2f2c5e78ad516c20cdcae785e9130e269c5d295310e7a28ec4f08a7f128650bc49f842d178d105e3a485f31fc2215409781d108d61bdc19381c3094a129c20383c9163a2b8c4c389a7133228ec4f08a7f15a2105c221836f8bd20dba221cbaf17da2dd44a1441797562e3c5f441338be604bc37b8aa102662b8c2f48b1d2a621cf4366934f127d0ace056813b025e018c21588d511a2059c09f83b303a211ac60a8457015a10ac46a88d1182a08bc329813b025e1bdc031800902ce04fc1d981d108d6524c1598417280239d43a7844317b63acc62e85e92a6245c439e942f1aa60b8449f4443985e305419b8261064e110c52e81c313d22fe42b28bbb1b9203140be802b01e604942c5808b09a5105e32988e1185e0cdc5c68aff0be63f8442a812f03a211ac37b8987134e28ec4f08a7f082e2f6c9928eb318ba573c2f48bbb2a621cf44a1942f127e10b45fc4417864e070c25284a71776101c1e48b8f17f10ace09d88d1185e02b421588d5182a0cdc11785f301be04bc37b80630012059c09f83b303a211ac0ca949315422a7c6c48dd71406458c67f8e050e9e1d442218bdb056639eca1786b12a621ce42f485e70f521a82159cc2f066e2d1c5c68aff0ca617cc5fc8565171e40748198bbb1226573c0468c5c845f02b409d80df025e1bdc031842b11aa23440048167027e0ecc7f0885503a211aca498c25181650d46388417056608bc1c783a1094e0c9c5e8422f845e238220bc12f0dee037c3d787ad17a20dd4629422f98160cdc5998b7915d606545508a9f1662375c53e8ae319fe38145e885f90bf60c9c0e184a7296a2ec4745822f07920bd411e8d3917de11044a68f7b1fae105c2d988028767037c09786f711aa00240b38491184230f460385f30ca60cdc5718aa108ea0e3c66f83b316fe4c5c0e78e231e2911d609786f7286e238462287af0f5a2f3461d85e92a6211ce367942f08b308846a94385871e129c45283250709115e1c783a1094e0c9c5ed4443982a0c9c52e81c317f215945c78bba82cf04bc37b80130022059a159d3d10cba573c629413b91a60724056812f0dee04ec1fb842b1892118448b887f25ad04ee06f8063015a04bc37b88d1125a10ac09d82b308c2245c7b4887f0b8e077c63a8c870d5a22a421286b907fa0ab416a82d32c2a36fc25084bf19b60e3c9bd42b3888602b403180df085604ec46888ef025e235449a8491187a30fc2f0887f0e9217cc329847314920acc0ef806905d23114a1b838f27ee337a0efc12f0dee077a159c0df187a194c2f9887f025e178437b88d5180e072422b8a3b130e0cbc19d833917d60acc0418d3502ca272c366861f05d2033462283b3286d0ace5728b2b01be30f42d3812f0e2e240c25580e1129a0aca22bc87f025e178437b88d508ae116469a8cdf285e50dc1748c4488e71d2443f812f0bc2235460380df187a23bc5328d8914060cbc5f5845908e631143d08823286e355c72a847488b3037c61e812f0dee115c69a816513961ae43668d230c3d115e43f812f0bc2037c61e81c90dee2a6c67b8aa301c21ae41748c3b0c2613346224443815a018c06f842b0276169c46888ef025e1bdc46a81c915422a9454f8d3b19fe381422185e110fe245c21d8461092230f461f8c070e9217cc501832f17d6115c22c8c4505d211cc4e5808288b3301c06f8c3d0be623bc3a48a03065e2fac5728b2b16e229941f2812f0f42208c6ab8e5508b211d60fe8c3b071e0ecc91186cd2995)) (q (ReplayFast.packedGroup 6 0x1240438085039a06e47c280d7081614fc28f84bb0a964b3400481b10db1002600486d88a9706e4a04440b836e15143f587e9081602bc26b855508eb178c983440b836e15140dc87eb0fc61fa400c840b260d110e2f98c7c8817178c2aa8e390e6d0e2e080813107aa01241c580870212041c0e68a6916d6102c00c91c2881704c41ea838b039a3e140808107009206dc35f835f09450e2e1c5810102620f5402480db019a035c095840b015e110c2ac85070a1244cc08b831b1c81102e00c82150dc23854008840b0a1a46ba221c0af09ae4d3c035832108e9040609883d500921f5c27781012266143c22180cd11b2235c08b41018fae0f5402492ab026204040db81cd00fe3e1428580d70ab615642cc8545a69e56b403544ef849a0c6c14a44dd8a1e17642ab448d864e4c1a098c48d07aa04c434a8699092e4c1c1938e27229a37e42358dd8892f1fa4983448d8d2a1a64a0e447588ea0a5424f838704bd11d6044808506360a546ec849e88870f540248f850ab615640e9859908574d3c506806a84cb0994646440b8072045c10a824705250e2e1ea836300920e2c221829487170f541b2821506c6108ca88804904f612340a0838b08ea23441268799273e10ac2058485094d11d61ea836504f6085423a448d87aa0d9413d821506c6544402481d9039a123c7b9848d028e1a1424b84dd0112092c18588dd00c61c3c48b44dd84be2354a0e44d38b4222e49f6449783b23dcc7f8448d809204c4246824d0f3239cc2ec855a891b0e2c12f808906163d4c2f786490a3e120600b811688eb0f540248e1302823e14323838b11ba097c22bc469094d110e193849b1ee63e1421ec695260d10ae1ea804900723ac47b5849b0529105e0db8484881704040e68f6a879f0ebc19a8b9a87671a248fe439d8f921dba1c2c5c10b9a1cf2051c0a302ee3412174ce2b06de0ba41bac3cd1fb10dbe3ef868d25dd0ba646782e9009e0cee06e83d30d224c6c0a542e998ce31445e28c1f17ca232c4668cc11d7a3234460841885ab231419d83390c7e137422042b3856a327212ecd030c2d077e04c8c2882ff018c614416780c64fb209fc43b03b24432099c7cb079d04be61f86531879038663d908b196d037e2a58c7680c7232409786f700c604cc06f80e118ee018c09786f711a232f44698c8911aa306c668813f186a0024478833702ce2cd44398b9f045e245c65995a10a9e421c63182ff1e65059e070812f0dee018c46888d301be04fc03c8bff25f258d452f8167210d04fe070806314a6285a070c063025e1bdc07081338112221c099885e81c304bc37b806311a2037c469813f11aa05fc52f825d01c221cca388fe108c2004c54c8a15001e004476a936d113200245cf88f1066e28c4117854f285e2a242f4953081c304bc37b825d14be235446888d301be31d46438cbb183203841fd8653167a074461988f12b424be40e487f502ce36fc5fe8cb126b61d049c38aa082ff018c46a812f0dee234446980df09222cd4439891703be00242468b9f045e5684a1795a70d6205fc0ad82b30e7624c42f48c3f184230f46038c45187623c44c442b39bb24d1c6278c1d073a32d43d0943723b62a84182945d14ca207468a8a9683bf21cc09786f703bd097666695c728e108be4208b451161077e1099620827f04bc37b806311a2234c06f8895027e23544968b3507f63b349df8c79173a2c345aa8c8b268e307452f89170f4e17cc19b91db10aa06540e895a125f20b0c0b38c01072e23845508aa5153e29946eb8d3b19fe3814819896b1416244c0e487f51b7e32d441784cf2641072616f82e50949059e09786f72b42074452f88d101be4d3c25284a306420b6c16982df092e0f2c3ca8d09015e51d40de4161844a1dc209fca5303921b6a09dc5dd1ebd04ce2b98887025e1bdc6a796210d6e589c72940e1802637ca056c7cb22a5018e09786f700c604cc468813f199621fc46a8917015a00240898ab8815b04bc37b813300c604fc665887f122e10ec06f8c771e1617cc66888d5183617844688cbd010e3314056846103be3134174813b04ba2f849b987f304760e640708161065e2ffc0b382191dca2a4a0b3c0691eba473c91185ed152505865718e028277018c09f8ccb026621fc09785e103be0ba465986b300ca331466888ef01be31dc78585f311aa306c46988d1197a1d2404380ad064622dc45a879d0fd213bc17182e50a9604ec8a2832f17fd04fe46988d501be018c63b8c890be604cc4688cc5112a334441088ef197a215c3a480ad025e1bdc60d8935027e30d4313800900f20cdc5ff8ae3134e46fc9a78a7114fe2f8481681030792318c14c82b3285e087c19082e7257a0a3c4258ce504bd04fe44a80630266334449a80df18ee32242f988d1198a20844778cbd10ae04bc37b8461122e3da40ef816111520a6415682d5020658546df8a7f097e32cc66d932a8277037c92985628267234c03180ad210e072461a88d518360cdc66880df198a31dc09786f7191217cc4688009197a01e43a48ae317fe29c4099813b189a58d40e88fe11bf221545f08eb70f621e946318cb30bd23ad473d917100d504ee0998063015a421c0e48c3511aa306c19b949301be31dc64485f3198a234465e8749134e28046688ae313de04bc37b8009087a102c74483ed1782) (q (ReplayFast.packedGroup 6 0x18923cac08909051dee31286290b42222a2acc7b9291510861aa835102ee0b44210448b907a20521bbc3a10476373207dc8c306660cd44a6900912fa21b43c2403d953e33fc11d83a1154a34ec3d7878511860df41bc81a30e961e248658e0512ba0ddc07980f70882251c87380fa804f00f400794a4801b3754062800c803717a43f4855a80231f444c0400f80260044007802700361ea49bb891b152d1066198933a807b1ea49bb4037883223042454027802600440078a970f524ddca6e87a91ce6004c008800f006e11dc84488cf153200f45b388cb0ab21f943ec89b914621dec76a87410f3a08ec0098011001e13fc6ee8a7713ba283c01391d923fe0dcc4628f248ab339cc0098011001e00dc23b803d16ce0f3446588eb1706009c3448a9088ef1f9c6cc403d8f2a233c54c908907260044009800f007a00dc46588cd1daa4db411d847713721f947c4868d0ab20dbc8ff84bf1462082c3d2811b211911de4678a9907261ec427f839123fe0f6434888eb08ee1f64625439184760e4c19780f3072239245af46438d26190a3d4c06317051e6630783548f2b232c04c8b828c871f9432145558bd215523bdc8cd26d91cde778909b0e5f0f34475471b8bf21d3c50147138e2632a238cca8b052d1c4e38b94308e23064436f470f8b32167c39d46f78d1641a2378c8c5075e0d4a372c3c9262d1b7646688cf1de207648d284d5010e49e236dcabf1219076e91780871fbe1cd439e818b03b51b662e5855a8d831a4c97846bda42a06442cf84b927fa01aa338c7b911c23514928466787925912331c69107b223347c488cb11d647446468c6719821e743ec8be509fe11dc65b464983de38da323cb8100c62e82313cc1f00c6303a30fc6ef296d182e0dc81488bdf53cc77845ed8d1243fa2eec54b0ba7018c2a245c1853e0faa2ddd04900c6110a2c8cf251769149620183fd036614922bdc43b07fa11c68238b0708e115b67e98c1c8ac73f8ca53837e8a973ed466a45459922326c4118c948a832d4c63e453f98ca133465a453d899a342a221c44318d5143664d8509923e310226bce650251134e8ae920307fd125e37a85dd0e6912364798c9488eb558403544398d2210e221ec8cb1981102e04c8c9c8717307c660831b84762d7a0e5c22500d5070e27c84fd19e1046e1978a6314da33fc4b089eb16be09d408d8354826f1bec68b41338ea2280a082cc39184e30146158be91ece2eaa01dcc7b2092185a004c04907aa13bc19393ad257a39cc0e6800905c212a2004c04900060c9c1ea93ad257a092400481cd00d6070c25481b7031a0502004c06700d2179411684e5109a072c2ab400387aa0124004831b020a1f5c27792ab026601ac0018327275a4af409b8e73039a0504066803b0a163ac209bc5e509ba21ec2d088b28007000c34c843c826704143eb838a820b000c34a8699020a150429e9307064e507446a8f1702610416001840b026e0c6c099810501121a5434c8497091a04c495e835f1d1d102e18d8133020a022400186950d320f54024842b092e12342ec81310aae2354269431b80120f5406b81d31ed504ce004804907aa07340a0808500061a5434c8497091a4af4098835f08ca1af2098c3d500922ab414a410580061a5434c83d500920414066800f08560c6c24b82951f5a4c1c2f288b30b42155a082c0030d2a1a6424b804907aa041400186950d324c1c01dc3d50092225c03583d500920c9c2f2914d0aae135c01d400380120f5402481471c4a11d456980cd039a000c09881050816142428685090262002456981cd00920f540a380db0fae04cc2778013235d143629f922f0ab217bc2cc889700d5142600480491c4a14fc0048ad300920f540a380cd02620734082803d0a16004c783831b0d7e0a541af8dd90269102e325850928c90e2e10f8321257904c67b9800900920f540a380cd1c4a125c98383d500920c9c2ef8295257a156c0fa85070075000e00480491c4a000c29f8fde82573274085cc9b0203246c64b400380122b4c0e6804907aa051c0668e25007204149a1804907aa002456981cd020a389401c847500060402082c215161e0042080c04907aa00240a380cd01b6235c46d81010fd606c4507410194d246ba001c0390032004c78388d711a6233438880030d7e4e7c6b640398e1e018c3894009801204240828d0107161fac3f487e302620f54024812b0072212c205930727da152c37e946d259900e60048109020a04041c587eb036204c423a816902160f5402488d30a1a0c6c184828d28be0854035803909ae15b428484bc8a1b44cc242850d0846100c15882b900d600e426b8f90881704c423a800902163404080838b0fd606c43f1804900321424205855509ae4d3c035821f28be244412f447587aa035c0e98f84881751b425e85910b7615ea095c38b0fd6002408481050fd204c41ea80490816152c284855508ea04c41ea812b1f0a074c215412b87aa035c09585448a9700e410a8b0f226614342aa85d92a1d102e1c587eb0fd2102c2a5454fa8be01aa2a5c0091a020e2c3f1946d0fd61fa49f68d65260d00261c580090fd61fa446a93ec8a7f1fac24b40098262002406d862b0712167ca88400987161fac3f4813107aa012400492330817076498341b180c6000a004c38b0fd61fa4080813107aa) (ReplayFast.packedGroup 6 0x1e4e489879319992fbe6c8902097a30cbc1059042977711842514bb18132325a5c6cbb119410f6e5c687e7056a1a2447582b507b60f445d64bb1a0a632aa5d6c5ed296e1b2c84d93aa973f1f9c1eb91d1064e1a3438c80891e412e6e1e8869101b648c4a2a8cfd06c92e3615a884b00c6500c9808689296e0f5c09688ea97072edc1ca8c1096ff24f43cd439b87362ea45f383a7180d2dae25484a1035a4792246c48d16cf018c9ee4b579f72326a246c8c909192d4e21d8d28891b123464e4b498fc24e4a144c28917890e6e1cd922d17d52d16646837317892d067f18c28967b0dcc5f847ef8fde518a0f9c23503e52cd688085ce966323144608c5717aa2ed46078373192515362a68c7a965b19dc45a4affa8022bfc5014419980632dc61c8c5117ca33047f584189643021c0428892816b02d403f4b0f88d61292583cc390662300a57fd34919292be622594e495db40041b247b5963a27943da83f495d71f6c75a4ae58b460b8c4ce884d10a12b465688adf80c62f5222bc31f08ad2b765ee882317b12b562d1921526a92b4e7f288d515a32f9448c8be2959f0c7c9d74acb930e298c51d8d59069e185a561c1d90d2a1cfa55cc0f3073e3bb47574ab180323542556c1bb00712aae3e281b119310346068807e953714e49ec48ed8e0223b24d8c9b118f52a5e2e680389363018c635495f907a3fea491c4a309520bfc19548ed8e06009a44dc5c9101b06e4013480b95be26c22c4c3af072a162466947958ede1dc48008ac923de171c40a467790ea21dc01345658d0e19f42dd44c5810e1e5223ec3930ac909fe4a484c51295046e41e899d103a215443b880d10ea21c444d889f113a202c4398027036606b413f8a970236335465a8cbf08fa23b46008c1d197e32d40d681bb087612a41c7856517c619dc1eb8cd08cef10ec65a8cbf183a30041c7856517c60f545e1832f0f42257c57e951f06f203ac11886771a622a9447089230c9a49fa33bc7a116aa2e740b593211aae286c25f81fd18f20a440268677169d257e65f8cb50f4227bc4f989f714ca34ec55493211716375447084bf09ea319432685528acb0cbc704895f1a5111f63a08c1d19aa100c23e8c371bee2f8c3d28eb71a7612a41e689f306ee334208dc87310e22674420883d101621dc43a802704fe2a5c0d681bb0366227444f880d10aa207421d811b196e330460f87410aca0e3c54d847d18720cdc5558df717ca1e9478d4aab987211f460f8cc1196e300c9218be507ae5074894942f19392a6e43b880d10e621d401381b3101609fc2014565895223b208dc87310e22674420883d101621dc43a802704fe2a5c0d9880d0aca046c476c40308f9046e0d681bb0366227c40e843b08be12a41c78a9b163a046c4768ab513ca27c448c86b715560f5c64c4aab96ae34a45ea48ed91da20745558bf70822240448e86b9234e327a555c38f11da227440e891915560f5c5ff84111202506435c91289557215440e8aad0f4a2aaa556c8ed103a2f1c2088901123a1ae48d38bd695571d0455595d308222aca555ca7114f2375c4fb8d2916ad046e1c78c2d180a2fa448c8c3507ae0f649398bcb17561e94704823b02352a6e44f81ad095206ec44e83cd123250648948a99a85e3262137c33704de3f8a2b2c1ad0376227c656923d08be12a46178a990aca0f3448c8cbc8acb23b440e85651202247435c91a719412a661c78ab513ca246465e83cd07ae2fe45928bda952f1194a6d427f835a06ec90a827f234e326c549cc8f123a3272548c69107a6036c0a34a8f8d223fe2545c5fd05652a26369809881a71a24529862920d2034c03f4a69865e396252fc2b9080529762358469004d29669d08cd094ab4da46448bc10cbe318a529d30326c9293e3b8876f044a13a40354a3181ba285e36b8628942b235ca5a4a0f9c721cd2506c7cb262d272e9a08bc118ee19ac631498988be0ff228ac883110a009a182d2f5060a144e22f802689df2f141d18c1e8103020c2d085a321320f240408249042a11d446594e288eb1f44193828e8103020404185a10b2e0f2403f87b31312036c1af804d1196538c3e8919a8103020c2d0859707920d8c1b080d5042a01fc25e879108e901fe03f808088eb232c04185a1079242cc2cb87b30b4618941b180d506c2085425e8515009a13bc289802708ea538a4dcc9a9038d11d646596250d45020e1e48fd9269e11d2040c0830102009a4c4c3c906c6544490a85a10c592606981873e928320fc2f388ae817b50749f692f310e21f441938dd124523d4c45b883d133a21042f081d7017a004446b8517003212ec6a68941004e0c1442b8df9009a2aac1484941810a25ec15d40bda7da4bcca0e88710fa248a44ce81d7064e22dc2f088411ea63354126802712f63c0440d80bd128125ee999845f094925be0ec869515a5250e062866b04160e4c1978eb91b0e43d238cc7e70d22233c02687190529250664c893f9232327249ec87d10f6009a49dc73b0e7217a43504935889a56ac677491380c6325a487c06319312266343906e911f1bf448b401b8d2a012400d425783ea095a1c4d31f071122267818d3d06ed221e98f8f3490bf00c40198b5f1645215e1ea8daa905f026460747eba80a570406d92b526051f8e6308bbf1ee62f7a3dac9f1134e1d045d647a98b42))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c09a88b50bca4d3a5e5c46308ca009a1d8c26d0ba6309c1d883988a8b1ae456143b1903e233c1d885cd2b9e50721d8c81f0bbe20745e588af03621512136c8d911b632fc40f838f184e32d446787f318ca1acc68e8be312c62074645865d04c631e423c80db03fa09b484684bf255a1512136cc65191613fc5318a6b1ab635ac5028dff04d22154960853484c732fc6328c8b09fe32d429f826d140a098c1348dcf15ad09b65388a7714ca35ac846826d0a650e661d88be30732313a1d8cadd07620e6462243b195ba208c624839987620e645fbcbf70d6530ae04c8544984f30ac56e8c23076a1acc6138bf7919e15b2593cb2717ed30ae613856d17c62f0c1da88cf0d65309e6138be3073e2f0a613cadd073e308e5de8823177130869a784a30942075c602c32500d52ff6476891697d30cdc1d0860a97971f3c2ef88ae8a731c8c312853929652c3e0e88b0e97574b34a9c88ec84ff016c2c7858704fe4084b17486b90d635f2499c7d1245124ae345862e9253076442b43ef906e25c21e1d1b90c2641848b74313878623aa145c771149e089410e8c3c850b3b3c53641df81da02ec30b8e6502490416465810503bd05fe3ef8de6820b233c0828bcb050a3084602817f185e0a2c1b78c2306762eac01b892a850b05fc14582850d120fbc3974285850a24cc619417f985e04145e58c05050a30cc5f4817f187224a4610831317560a2c1b78c23072224ae4668c2687df187c6144313820a0a2c34883ef06de3294615428591920a145f4828b0fb230bc0828bcb180a08ec466836f184e308c19d87b109fe2eaca53839f0082197c28889c7144209d41898532850b30dc14587d9185e04145e58c05050a23346138a8f17560e441b78c22820b04141eb8c21186e247c5fe410585160dbc61188cf0fc230bc47588cd119238ac32686890d22309c61c8c2b009a13fc4958105184208c4638847718650a2e0bf81df185a30bc61c828b186e23344678c05123a43cc615868923a22f2c65d8c8317d21cbc3f28c7299771a248e88f89194b013c26a4c83872608ec34494a718eb2d7c61889ee98e7077c3448c2921fe52dc365927485ab0b541be43ef87de30da638c717126724cc61b4c6f840a22f489f4c6d83b20f042534c538ca229ac6cb8ea698970efc2504c3f866a02fc1aa48bd917a2304462901a97fb05fc61c49c5938a090a13fd0570ebe1d74102827e977f06840d394ea8b830cdc4a6894912fa4eec2e04bb18d1618a483480ce89af135c30a43f191ee0fc25a4c7a323252ce63a08b3881470084051400d8cda0032324c0630c912be60318ed2945723cc57c48e9865e459a45dc019169122263d788889087018c159479f8df25682383c8711f8905963cf87068017018c00540d580c64ea203fc0d500fd05660ac807e82bf057c03f40cf819e01fa066c0cd00fd03960b2807e816302c403f4017802e03920b4c01702d1005600a8168821f00540874111802a044208bc015022d1e363d78bde8cf3036436b84e70c5d153641e8833025723240954115919e0452030c061177d10e6419832b9192327208ac83d106628ac4648115280622ec085811e822b0cac4648833145620f433c89930872300460e8be3022a0cbc1c9823b1a5227cc69d87891fea4e7221cc10119390cae464883d28061e3421c8c3f08762ec44648a2b1066454441e81d70a9a2114421883d26663d6c2529005065646f417d94f710351e3621c843b17622324419884522a2210c41e854d2666500c0eb8923094a23a419582fb011247dc9bf454d993a0404aa044399762232441e87df08723bc4a014439919220f462587df187e10ec5d888c9145620f446684390a9a23ac08f954112364e544848bfd177e30643c68ea28873454442193331eb60ffc80281590871312e3499402987f0dbc5d888c922a2210c41e94030dae1a240eb90f8976323245d8430f856e0c3a61ec6d701a506260c4818706cd302e10e81fa945723245154bb1907a4c02515d151108620f45d8921d145638ac980934f05f312a417c84a2976320f4548c3cd260120ce031883d0e3a500a0adc15b00fd1f8e370879381a20d8a38fc71f1eda30da38ec83d00c64fb4071c845285e038c00a80d30569038e8a880e31196026406e85ec81c7454446580991afe17b48a88187108a50bcacf8843107a038c855868926fd1b7612a93751a9d04de33e81368cdf168c25184a103160b7c035460b8f7233b221cc4db00fd0be617f936283c70e845528a9f007a34ec67f8e050a224ba407c88c11186078c82d82f912f901864658bb10f261a441ec806111d50e2606c86d30c5101864668c87087212fc1c48c61119632ec64b812d10662074658884b00c2215494144d5919a0f640ec84d50c161b7221cc8c90fc6500a19dc0db07a6013c19d8439119a1c7427490b30cde0d9221cca9107a61a4476881ab08724e4408b47e3a96e325a23cc0db08f11a66864869880c304b403091f48d3301848fa8812871342dc3c98c97119602641b78cb107122ff465d86990a42046460587e318630cbc3a083930f4a403a605c793192e232c04c838917fa0cbc031836f1962333c2908cbb023227bc53887e304760e4c3d28c0a87130f641c480db085a0d8a612c23b07261e948784c0b86f2241c1b64bf98846260ca4793630951) (ReplayFast.packedGroup 6 0x10e4a5b44c5912a11b41f2875319d2232c42e446d820a07546338be5119633043a088cf183e0cdc5a24439897e22540ea8c6717ca1f0441687530d12233464688cb19821fc493284ff14c6356c2368e84883307444bd4313897e1d4c63382b7086a21544429283198107564658cc117ca131465b87a50e8207543f28ccf0626300c4678c1f047633544168419119a10e4082833708161fac5e28ced13de29943ae84f3993a12fca5b44398d260f347cf948f08462fe4af29527080626240ec94752402009c3658496883307543f29300862707543f288cf183e333c2628cb7119633045f28cd5267210e20eac8cb19821a4c0ea872f1de20c4c20c8c02898b1a4c3ef939919ee0752236c31328b110665e2804b183e2f943bc841907ca10e43f283b30c864e6463d84f527e232da21cccd506860ba442e84390fbe379c205441999aa106409c93008833041460f8be508324e6465b9243267220746678e1b0fca0ecc9b392888833323460f839304760d0c583810519da0e444f78c671bae4e645928cb6878f205440c85c70aed0b4e7e4889083b70ff4237846d004d075609c95ba827b1a4c46588cd245d04e63f285e90db604e403485a11b9504e636d813903b61a4c3f288eb0bd20b4c3418735027a073c0ea8fdf0c86009c25b8e1b109a13c2169c6db02721a4c3f288eb03b60f1ca0285e91192232c46680990e221b7c03281d51b961cf4169883d19fa4dcc1c2889285a701946e592fd09e2428c16980191f8602247c384c509e50b4e37184430e2a02144f19373083221541694a2780d2168c6e546dba4f617a434987e511d6076c513813d0e7a1724371873f02720f1ca0288c91196233404c8fbb023e4bf42218715003202140dd81b5200a4dcc42a889305a62a2c41f921a85a711c43da86da8273076c34987e511d617a4169862b0272289a169c7e5119a232c0ed869311d617a446484d909c633ec3218139027a17b49b0873d05a633f604480850e290b4e9b983850aee49b4449889f05a6206267dc1c10112172c9b941db8bd21f94349804b119623340ed4a8b8bd2386c27988b885d32a2c63d93e10d120ba44258cfd28b233ec3974cfd85d2212c5458c7b27c21a2460191fd19f7174c64e42e9951631ec9f0868905d233e660191fd0c3e3272174ca8b18f60ba49f0868914a64c042168225290103c607880ed19e133de3978c0299e70224a594adf95be2f92676cc8d2c6e307a674c8cf27d9339e2088b8e99c7131c3b040b581a202d266fc75311be3f3c3d08cdb817a33022e2ccdb00521ac435a85c5004d336e0b18d3699b30ed433980411aed0d961b282251b720d8a661c4ff0cbe3f5a65cc4e10ee932961108290985701ac98187350b321892613cc4f183a32fc5f187411dbd2f1e1868f92967b2f9c5f68ba7167a2f1a611c1d1004d30560c28ba7073e2f9a603cbb5018a31aa5adcb5b026a304c60b8c071846232c3448c1523a2012c5e487a51192307c4308c27181217a43218a2709ea12fc7624c279846309c4668c0c984f232c60a8861250612fca5b8c0e9847304448e8626980f301c48f862697ef1a244754b5b919e2d6c7c48c0711924a725adc8cf11962d6c60386912522232419d891f28fd2d6e4648cbb183e247460846d98db2224a593c7e50bd21a4c45c88eb257e076a17bc78705ee1e0a56ec0670bce167c8a345d3825a52da09ac1350ba51c0e4678a8f0fce0cea2eec0cf028d152e193854a8adb4c0c906454b8bd24b2a136d11b260504d609a85dd0d65098e981910684a354e444085e90fe622c209ac8fb0e0650045ad8c2b17ee308c12888cf0d12309c2b691d110462b7409a8cb90f4a08ec464854b194a2c9c1e688cd23aa098c1364ca58f4a0cbc105835113ce278469d8cff19073adc4838d2897ef30ac5ad88c9119e152c65d8bf698571c0c6154c73865e36d45c747038bba232c35945eb83a222942f3897a8bcb1c0c2f245d38ba617aa638c6fb18931bfc01345dd92321772616c93d1bb21e6a128cc2d04a117ae2a5891f1ffd06a62f581a898670ad41ed8b9e8e131c243828026985f22c47b88892985b174c48e854a984f232c6158c27184632b4a008b5b119e1a242b691d115ba08ec61688cd079a1cbc13691d50f3a098e079826306e6197c27f88c5211d30b66138b5b0d1247440258add119e15b46118cad103a2c9c466826d0722098c3f285e90c860b742e588ae984f30ac5ad88cf1192152c6138cbb21ad309e464854b17ef24741284b1b864a4c0a477cdd711de1044198871b1a1a0d4a40fc93d20d611e22f2c46b26e1151637d86ff08f324f4013831f116104ce19c81328763085423a4399927a22ca128c251193d04d62e9813484a3208c6514135826a094435989190a950bf634a917684db32144118c8084a309441cc8c27103e3e2446588cf067630aa128c13515ba0944593426398be208c62d413597c604d4600825187260eb45fb413597c60e64613881f026a15b41d086b31f120cec4658c65074a31e44668c8b0ca2098a09ac81f071e309c1cc88cf0d66331c40e826d0ba6152c1d88135020e476c56781d9283904d65e588db1916347446788d9197e0e341188e9114e2362409a8085039a096425181f5269e0d9423c85e5016e31e49a38ea10a8a507209acbcb071a3eb48ed825105fa)) (q (ReplayFast.packedGroup 6 0x43fc6204a938c120ad43448dd708220cc446791d1197619fc6b0835303fa02dc87f8bd5164a324450bc6890fb2285c6a9467f868630545e483951749182615a891f1bae1044304891d188619fc64f8a1314de2a4c5eb87e7119e2a3c5c14a938726233c6084a1383fa082c67c8bd68cff182448f891d18862bdc59f82b513fe375c20887d9119e0dbc54788cd182231645db8c7f08fe112c07983950cbe0bb45098d611cd244dc0f389f503fa37244ee8cf909ee2f5c4a680411346487c093460992064ffa15ac2b51196247c4818dd70c1231ac6488c41152619fc5da8ce7119e303a33fcef10fb20402304cc93123e240c47884110662246c3a08a03088631046358c970c122f548e8867f152518266eb8a6504161e943048356970f4454039815496a72d4c5b8891f0c8d2d4e5c38b7916a62e6404780911bae33b45cd8d6103fa33e45b0820b17121f64467836f119a2a3c5b48b7516fa2d7432380f32ba2197c73f4cf9a3a21f9c1eb83270d221a348414ced96a62e64674cb9517f3246c5d1c8c917412e6e4648ba1173624745c24b9b919e2da465d839516b917c627f88610be12e1e5c38b5317312e1e5fc8b8096a72464323484389ce1a1c31544b380c62cea258c4b109651f1e2c6858b12011c7618f81d92c52129c90a946e88e701a403286de81ab018c06a95150569035642188cb00c61b2c0b280d50d1a0c8e8e89430831f39fc5af40d580c6035465b8cc10e82233c0b2931f06461b2c3f38c1f18ce23343d1811f031e300c2398a8f286111ce6468bc5009a0e54079829504622e1ca26418f8fce2e6c0268896823f05941e8811e81ab0354467806327da33dca17847300c6334c0c78cd501aa212419192051ee222e41df8bcb0e62129a239c063283a018c3678473109a4fb2239c0630d9631eca17818f19aa03542398c390e3a300c583841116a64fb41928f7117961f1a5a9c06327451f1e5f28cd319aa4e8c9f6832518da22e45e295290bd219b46eb8c6715423afa38ec0630d9a50bc66a80d5044a50ec9d1447380c650bc0c780d519aa4df49d1832508b6109488f418f80c611cc3e394fc81ab018c06a8473031e3352239c06303622e8c0b244598fea1dda174c66d1789063e0c7806301aa1164239809905d233a498f447380c64df222cc06302ca4fb20c7c06301aa11640c78c031cf656120c7c06301aa11646698cc1183e063c197871d283a50bc3658325109231ec45c85e918ce19a43d688e1153e33fca178849064a22e439886cf00c603546608c1f031e11cc6a98be516a61fd222cc06302ca116404c4a4ba4aa009a38ec06301aa1c7404c93a28e3b018c365943081ab018c06a92f300c605943f08a4b285e11cc11082e90e3a36fa525c0632861116698f86d308b1035603180d519da018ca0e8063285e1b3c1128dbf1066213417493ec81ab018c60f8c03065e03543e288cb19a633e4365847318f6292c5f24cf980c6232ca0e40d580c6333c03180d51196334a525c06319aa063c35c8b1116b2191ca1782c3064a212445888b9103e21c42f585e919924f7461c8c67082219a47598aa11b12369c6eb9061120235848198a4b1052406267bc063283933a611088331b7d2fe62fe82b497471f840d8418f80c6063c4198ba319a60ba442688cb15112e8e0c78063174650bc5b64ba380c6237c66a884926f92db646f941c831f018c0c78c03127236fc110942f263e0ad4a0e493982ca2f941d68cd2831f0e3c031818f19d20894111942f02ca24e45458ba317f248545b64ce999d20da20c7c063031e334c676ce2b02c9063e0c7806311be33b4112806b285e168c2cf893915161dba676c38f06c233a690a8dbe97f32e8c9109215269e4c3c6df4ba3871e0d8a5a2cc1f07422f92545c7c50361292e6c486131406163452549898fa206c2442c45d2aea15bcaf6485da13a00e4356482d8e8e0cf44c346bd8c5218ac35e84ec8f8326ec10846db8d963eda0b9c17302ee04a2279c019078d10f6170818d00d50aae43b881505564f3a205c1651196026408542d58d261cba0eac35d01a245443b84165887a05941b782b282cb335421e816518060acc346925d03aa4ffa0b2c8cb02ca0754a184165919a075421e8f3b191a0f3465b8cc117ca10f40ea8cab17422c445e2865b119e307c1cf80f30476102c3468b01199e335464e882d02ca298c6e0926503fa12fc1b086250da24d3a0b2cd5b19fe38140b282d4898b02dc25f92ac887b2f942628bc518ce2334279843c8cc70b6c7b244f3919e11b63d8846c898b07545f288cf183e0acc19d8c030726131210dc21b00d51316a01866328610d9606d8364876730c453841d597ca075463382b3119633043d883b3119e0cec5e288cd08d90ece0ea8c6717ca10e466782b3119633043d88cd5009e300c1d987d9196e082c4668c8d09fe13cc5e288cf183e13147428c5114e2375c5d144f3999e232c6608c8d09fe0ecc3ec8cb70416010432f84f30f62373c84645ef903a240221cc8cf03aa319c21c8cb705661a244658cc1119a2f943e0846d178a0cec67c44c58d121352236cc1f191a197c23688c1118a0dca236cc8d183e03cc27f823b1e4a423c52888c313ee33b221cccd5119a2254add875303aa17bc44a95bb0ea611b426283cd1f3e108ca938bf92bca100c0e894752402) (ReplayFast.packedGroup 6 0xc342048af51162331440e829d05422404116936118ed08b601086c30c0e11ec4b841f18532076442b8b51032a06dc35d868b0d0231dc64485f3140607c4825894d0e961c6c65e8cc5038b21c424540cb8b3a018419888f10822375c5378357016e1f545818cd316a250749d18021071e2d4c4ff8a6506860f94659898b183611fc1c9839502de02845f08bc1064e07642539161019606540db86bb0d161a0463b8c890be6280c89f87450e15032e5e081d9064e129cb148cb3016e009c6ec830d229a032c3a18741045a331465e86bb00221f4423c84750d02145c00c841e81972f048a68c63196602dc01081c50bfa1a2c065898d17121e743af8e8d07dd2e2614788b1083e485400c91f50c5d07166318cb318ee037c6ac87630f3a0712116ccb30e8232f43e8847908ea235c17281170459262e19888f100c216742088dd714de0d5c05b87d5160632cca0e93a3071e369c532898b17c20eac5e081d9159e305408380270bc22e6c5c4879d0d7249444808cc5103a19dc88d8a98982b05040a28695009d2e6e030859d1bae1044a0e93a314de1f545818cb313162f841d58bc1071e1784549832515322e260ec873b17071bd464c4a9383b22bbcb14498b8b3a018419888f10822375c53783570faa2c0ca0e8717274600841c78b5313fe369c532834307ca0c9c4c58bc1018a03045498b350bc23dc445b881d0ece21d472189010ec610ec66287c705da0a743634b35864e2f2c253876703a2152c013804d1c892a4e4c48c98931701842ce93a30faa0c9c130836b066210446eb8a6f06ae2c0c5a88487283a00841c789ff14ca046454981d92c520edc21d8bcb13f227ec6fa8aef131605bc050879d0fd2032c8c88d5918c52c0ea0e93a3071e0d0c1d683af12322b4ca6a8bc5064e2bfe54981d92c522f2c5778af793123272577c5e11ee222dc7c39215234d2a4e1938c6c926f19dc40a47d58b3a01849be471180c2167444a93ec8b3b018c0308c99014b018c0528491925a325a23dd0c11405072622b88ec814b018c03083f70b3a12446d3841111e2029440e89010d722a4c031833106860f9423d88ed110211a418f81c9116e1d9c1c787108ecf12849e182808e231e74460881d1bae29941a980b70c5a12fc3b3875d192111ee2ce8da7082223c4052881d12021ae4549806300c2375c19883e52a921bf448b846b08ce11ec64c46fdaa921c422cec4911b4e104447880a5103a240435c8a9300c6240c03085bb19321bf44988c412a921674388c87f1846469a2cec0631b4e104447880a5103a24040308c99126231045498903092216ec37e86b91bae223c57b8a5d0bc21cec6078c6b03b22e3c5da449191e20cc40528a0300c6124429cc8d1192512463a48741192a20f464841c991da11a42ce88ab0e4e1cac0e4806b23ce18a223dc0270bc21cd4345873b241a11ecab99129092a0d4c42688b7016e18b486485a1166909463938538814b018c0308c99126e21fc440802700c624c4052846b1881029612888d30149094649b887f1102009c43c82510ff22a4c0318dd708220cc41a183e515c62bfc24881d10aca07f4537838f075a129c1938ad28acb2204476887f0e22009a052c93710f20944031806107ee324c549887f1102009c0e888ed032a018c4818b531bae369c4788411066223546078397225616ec42a87f9072e0d4c05b80a516061a2c2b28aef18ae2ed43d687d51d952bbe59b8aef0b7623043458565176631543d68dd5154a34ec3c18a0b2302070a581c73d0c52228435c8771026a240257bc06300c2119c1fb4ae796a22c2467843f787ee326249bc25100c224dc030806319322a4c46888d511a6018c4818dd708220cc457385bb181e0e5c1a980b715ee23b4a9c87230e4e18a257bc91714ba36f42f08325092a4c0c39d4ae78662018c5718c92926f018c49b425180c6018412889379932018c1fbc9311881094603183f704a232522f2c5e5103d0946549806300c227fc6eb8411066221cc4098ae711a251c45fe89370e0254e418f838f23de1c8c393825106a618941ea8c0695cf10ec1768299102924de439947117fa48ec22b43f7952601846eb841106860fdc0fe8a6f126e331457383af03b22ef2573c343198a0eb41cb83af15a6305c5de846710ad0fde54983f708d611a401388ed1b7a178443f8325092a22bc39d873d26061f6c3ba8d5529ee12dc2e743f795262b9caa49471122e21fc1fb87118eea1dc40e8870f00c6228c4508b0f0e761cf430e871095cf2a4c38088ed11021dd403191ef10263252549c06100c60caa49bc873102a2b24304c7dd245116263ee8327077e0a5a195cc9901ab24bc6474061919203540308c9c81ab232c15a806100c632dc06a8a65198202643a0832b0c4a3b048fe432b80c2375c34494030d222f143448cab0b12059215ac0611bae0ad4195806302ca232c04c86890d2232ac5e294030b1316246b0893703fa33e4628432b80c20caa1cdcd2904762b9a15ac061119205943f091fc80c30ad430486891bae1044198806106a602dc87f839b02010186467839b12063e741ca891b00c10e6e15a86090d12247c6eb841106622a4c1cd8c450fb223ac1c78d6106a607f405b8a168737182415a891f1526375c208833107362f34592839316050e6e3448343005a233c1cd8353016e))) (q (q (ReplayFast.packedGroup 6 0x535457f8bc480f3167403093a30196008c0fe87110b3a01845a989ff1b4e3624478841106860f9403c8919199650740ec819717c20c9c1ea88572c5210ec9e182ed1bea079c16281f1022632cc10887dd136626ec549828f257a37640dd815112ea1f1c0b880ab1932081c63b86c30c31081e365910682e3076442b832707aa1f741478a931bb206546b4415196a205ac0a8884d128e32643bb84ab09d61b2ca3b411393fe01843888ccb03b22f8442b843b1bea05341ea83272c52032c0fe8da711e21044198834307ca1d4c089820702d605c421b890119320b943598755049e280c549828f11620c245e58dd9178e21c435d81bb14ea366c5b7411393fe10ec17682991bea018406581fd0e22332c19388f1066202ac5018c990e86390c1278cc5022620541478dd905ca1e7a103c1f1019627fc0308711199607645f0885708760bb41628df50b3a2d445a98da71b1223c4208833107ca081c141819503760e1c48086b90e72441c326830904ba31da1c3c83509150c2634586812ae10a0e0ec8be110ae0c241ea832716a237642428a931cf20e1c1278283128a05247358a030d16110a0f8c0cb13fe01843888ccb03b22f8442b843b05da0b146fa859d03fa008c5a988f106620f9405b816f014207c4103830907de0e1c20b43ef99662d446c4896f0d761934345868118ee037c6448ea70be61b0c8c38a02840f01845f083d5019607f43888ccb064e0fbc14741f1814205bc05b81d910ae0f5419387dd03e22a4c6ec828e832f1674030941d0e2224645a880790196008c5a989ff1bae369c6c484110662082c10381ff032e0e3c1e08353183611fc225816f01420bb420f8c6308f61934345868118ee32242f9808d12aa25d473189a513a623bc5c3447b8822369c5a980610e22032c03c89190b3a50741058dd70662065c1c78353016e27fc1e08c1b08fe05bc22582ed083e0a6405081d911e217bc6628c99041632cc665883d049e205423d86768bdf02dc0ff820716a2369c2f789010d7208b483945ef96a220a43fe85ef2032280a23dc261009e050c1058cb303fa369c0dc87390d7211e63858900883f32cc0ec8ccb11e217a434a87db22ee1ae4480881d11720c9454c419780c2167406580790e222464665941d04c2082c65981d916a627fc6eb8da71b1223c42088331032e306c23f839306a602dc0b780a1182a03a47fb89f513ba107c2f495cf0d2a1f6c23c91770e3a203220fc261182a03a45a8802318c6013c0a5864d0d161a0463b8c890be613dc0468a42832f018406587111232332c1f7841111e2369c03c80610e222464665859d283a0984065820b19660764567819706860f9420f804f0faa1784549847b064a1a2c4c047d583b22b3c5e5802718da128c0838325225e050220fc1d90d2a11e48bb8bcb18da128c192912c832f39ac02795cf0fb611e462440798b3a01849f680612832121c065871100c22d4c47884110662107c48c8bc100f2065c5e08da703fa082c6598dd7217231dc1d58353016e210c6318041226e3dec2f7870b12021ae42c391591932322452a8767198a17c446c8cbc8be31ec43a485f08ecf20f46df419780c21044065820b1966375c19890b918ee0eac1a980b71086318c02091371ef607fc01189ff183611fc0cb8c988e1720743b8419798ee2d4438b86cb20e648243268c892ba203cc4fa8dc913ba049c27b8197128e26e22f7cc770416081c5a887170046369c5218c990d8e48244808c890e362a1a03cc06112322f0420f807906860f945f0870b18360e542f7470b877e2cd22f7c91900c22f046eb841106620d4c06291371ef6107c03c87170196008c5a989ff1b4e23c460d847f08960bb416285ef12021b1c6d3841111e20cc45a98061019601e420f89191bae2f047bd913706a6031463b89ff183611fc22582ed03ce0b142f789010d7202dc5f0832703fa0d0c1f2857d0e16268c4e88155032a01cc5df91c7004e44544f88abf121a28ac42a8cbd1e660934418470b96a2008c4db894d042212ac3a993048bdf2f8419381fd103a48a42a5804d05223eb40ca848b106a1dc4659448b804635ca20fc919019601841f740798196018403c891907df3264127ca8b1312396c65940799232178406581fd00c2375c208833106860f945e083ef18ee031485c8ce706a62f8460d838f064e0a5c14788b9009a093c3b38387193204dc03c43ef80c22f042f080cb03fa27fc6eb8da711e210441f78c1b08fe0e540a68b83083e32cc5928be1064e38a445c881d12021ae43578c9887df07f41f78be1041632cc5c1841f8bc2107c7b88777064a13a4981912900d50fbe19383bf052e3e1c026959b1931032e2ce80611bae1044198834307ca29bc1ab838f0faa4e8ca0e8b0301960fbc5e08395018a0eac60d8c7717c20c9c3ee8b351ee23e1c2f0841f90922134981912887df032c2ce8061066210446eb8a6f06ae02dc3ea8b03283a4e8c1c781d907de2f8460a83931836404c5678107004e107c555847b91e217846d38a93064a11e45c18a991f1511e62f095cf1586173435c85ef115d107e2f0868b22424b3402785c909ce1f6c2a943ef8b3a0184a0e93a303b2032c19888f10822375c5378357016e1f545818b5100420e3c5a989ff1b4e0c9c3ee8857152610ec1768df502de02840f880271bb2) (ReplayFast.packedGroup 6 0x19ac7184051845a2dc4036806f00a601c402880550406404404a8b6503d202445ba87b1011e2334994408f80da01bc029807100a201541019011045a2dc404a8b6503d202445ba87b11452258404788cf16d1023e036806f00a601c4028805504064044049808f07262b62048c06d00de014c038805100aa080c808808f01223e2446688cf16ba06145be8b6901e608ec0c741e996ca01b4037805300e2014402a8203202219344678b69072608ec0f48f89119a2d745be865501e62de45af836f13de30c457d41e9919e2d945ba81e916d201b4037805300e2014402a820320220e44328865716ba2de465d8b84812b08b45b88261119e09745ba804f012a19340ff88cd09aa2df432f8b5c812b01b4037805300e2014402a8203202208b45b888cf16d209745ba823b056601b4037805300e2014402a820320221ec4049808f012a23244668ba116fa596c2f88a29172225844af81fd04e509763f282d511920972159c06d00de014c038805100aa080c8088afb0e821e944678b6904762dd44668b7d2cb613fc7058a20854b02645c0428389b2189212ecb85123a2e82127cb85123a191a116c91f174508463dc88e084072e744658202840f165440c42039732234448c8ba083ff2e1432b81e9919a2df20f3c9191739065e66a94ad171505c6ab1908482cb432c11a8ddd0b6e14120aac1d10e622cb209fc3cb2c51047e158840282270f244c140d38d0e3712050c06b2606370a007c2b302ca028400786c101a64c02007c00f056503be3b7877109d2085c1108c3d00d5034e050868902ca1f9c08f88ea801f32740508165001e32dc3f0811f17ed02ae10b822101a5003e05094b70d961a240b2875307b64324acf939b213a57340078c8d0626207491286488143500c0b2832311960acc3468691009a0594a1883d727c20c9c23b8b9f06161c6203cc84d109256ba02dc4110662375c030859d00f2016c49c941d06a602dc0558e6920662f1463d868b0141032e3398d791d7d02ae6eb84110662167403c805b12720d4c05b806119a62f949ae8cb7283a1c4466780cb03fa369c4788c9d01561f1c07789010d86161c63d884321fe319c326868b0f86562447040ef90521d9c66440ab8b3a01e46eb806119a6016c5f2935d196e1c446678c9d1516104406581fd1b4e23c423c80cb0046375c2ce806100f2334c02d8be5203a2d4c4aa89a512ea274c731935d196e1c446678c9d151602aca0e871708220cc449c835303fe2d644ff88f10d8e405405f8a03148608b43a58cc9054a33044198155032a207a055c0610b3a4e8a02dc59d00c202ac02d93a28157167403093e480b716743888079199e0c9c0308cd3068602ac2ce80791bae10441988353016e04fc5e280c518f6016c050d0ff1939016e2ce807901de32dc6eb841106620d4c09f8bc5018a31ec3888ccf019607f44788a651b4e0184669824f009a162460f87dd064e0a441188c670e2e044c0118b5314fa19d464680f316be27dc5548dd5198202f48118cc9103a240402d820303d2079c9eb880680b7032c0fe859d0e2201e466780ef196e1f74193841111e229946d3806119a6375c1988353049e04fc0268291178a319c1188589183e031463d8675191a03cc5af89f715523754660824d1aa6075c0b8814d0ee6187405b819315de009c0ca80bd199219cc4fa89dd09ee02840898b5900462d4c4ff819700b60fc209fc59d0e2201e466780ef196e1f7420888f114ca369c06581fd00c2334c6eb833106a6093c63380b7064e044c130802316a627fc6c481d907aa24a4549828f0876376417681b703ce0b140a282110c9a1a2c34089bb18f616ec046897481df167403c841111e229946d380cb03fa01846698711199e375c1988353049e319c05b83270f6e2bdc0778bc503b20f544948a93051e10ec6ec8bcb046206dc60f814506f219348d440ef866223c45a980610b3a032c03c8711199e08146eb841106a605c4050820d15ee29946d381fd19a6093c63387b7064e008c08c8673009a238414b8291153e0efc1188cff183e2d7c1bc813f01de111c1038c8c849f02dc193854b0fd2374440e92bd12022f1435c80c518f6210c3438cb70c5e556c25f893d264233020b8cdd708220cc41a980b70b3a1c4403c8ccf00c2334c0658b5313fe369c53288f107da419c21d829903ce0bcc1628929178a44dc0628c7b02e2074457b824f0a9637444218687103a24f465b890119821ae499084bf0c5d093e0eb843b12522f14193802303fa319c0268673052e0a441df8499183e112409f8c8d0cea081c65b8a53109a0b9a103c23116b21edc4708aa51a76081c46b8cc0840f070c6ee41719bae0d4c4948bc5018a31ec89b8327094e0efc60f81711939065e0f8832719a607f40cb813f191907c62a5921502a1065e33a81970a9648548bb4197864e2f146698c67009a19cc8ac86b90dae4854480922910aa065c6a98cb6832f334c3a98b3919b604d20b8c32719a626243658151027e323437986750e7105463439176827f2f14079866104c22d6401181fd18ce0134148823116be27d44fb89dd155213dc47089470f6e249a089c59d0e2201e4667806113fe375c478841106624e8ca0e832702260d4c734816f178a04fc1f641138b3a1c4403c8ccf00c24e8c193941d19a60d0c055c38f075e)) (q (ReplayFast.packedGroup 6 0xfd41894167919e232c0b3867687df233c1c38c1906261a2451883d316b626741f783f58ba6303a1f7c8cf06261a24464800f0e5e11121e9c7d9073b21345274387919e232400788950ef90c4e46788cb105d0bf60168f89027108ae3d88dfe840f173438a41b9870a1c5439c40618fb20f740b388cd119206e41c2871500c106e6398818b144e435403540618fb20f740b388eb070a1cf4013889d060e1dbc3b8806108e6399c71e40619192003c1c3838f009e233442a93030c460b840a185250af603a458e810500c22f8c60e8cbf2a361ec41cd4061871e2fcc03089ef06f611120b3c697009e135446688c910aa021c59081cf06260bf41c788e503721cf439c889d03e2059c4af876f159247bc40c41f18d96002a0b3c8c9001e1ce49ac88cd087e0e1c39e889d114a179c42a820703e208ac0b34387a1de31920b3d271074a13fc222816726060ac417386bd016e05a4191c74117d63c145e641f1820a1e541d2850903e106e646e8697009e13540e7800f0dc61be40dd81b9036a4bf40a184d308e204144868abf13ca27c45399591102e0c8c08a879486470fd48129198840f006442a88dd25fa04e439e87390bce22742bb84f3040e4894aa9829912be2c74238810526060e940f884430f6a383499a42fd839e1a5c0a482fd11d50c4e0e7869707a650140a482fd914206e439e42f98d5640345ec420783ee081a159d251196a31e44b1853f0ec1081e10384f2845b2f846598cbd27e633120fdcdfb0ebd07c66138cb483931a5428d4167887e059c0b4c91f1935059e6238c45189e1dfc61d40d5aafa30d2066c7e90aa502461e580d5019a042446f816701aa033446f80908213076434281f122ed02460ec86851a02000c1e5809108e607c49f689231aca178c9a740db839a04240a240cd81aa237c469941c802b018c1e584231b4211841918f7d039a05a400a80cd06c503560fd80630626036c221800307960bf406a81d90d2a0724191822d277e0cdc50182b3269e10b49d985e3259a2b0c38092150b2a0fec25391bd10264b5c3a187491d9a244c496839d19690ace031892305f20acc2518473122223b439c432388462eea06ac06301aa326a17ec2fd03f6036c00183cb11be2a841918387260e1f6c01a43878796000c17e81fb01b62a840e4838711c223441bececd0f4e1e32191c32303920df41c3d347125a3374643437d91be23842a88bdf042232c2191c8df19ae575c47082111a3a24bc5eb40db8d1e036ca11934f09c618aa0fdcb6d11be07ec9f6425d991614ec63c41fb87960df41f785e3070e09741918ac30b2a168c34a81d927661cf40348417115e154c1c2889b0e2a05140fd88711f76006497d41fb86be4d14590850b0f2e07ec066441787960fbc2f18ac30daa076434a873d0d720bf4001879d0fb6105c05b81450372120408b91e2870f0f2c19183ef0bc6076434a873d1586168c36a86b905fa000c21184a308be009c2e688af0f3a1f6c1c380b7082f105c29d8f42882f323448c8c8a87df1a549a7942306fa0764a3c917708e653221bec8df06fa573c9f6438786d20514af293c708050df61e586f50df2009c19188df2a390ce622e83fd05f6127a191c69503b217a438e917686270f2c60e831315c10bf617e83a1183a0bf41d08a6105fa0e8460e83cb062507260ec81c88627076448c892d183e30640e4c1c92b9d0bf60018ad0856712a416f892284bb1a540ec9177259a1c7425181f111da45840dd8714812307641e5873901222b0c37d85e3004e4d3c3f641f18bd24b3438e8c708363076417e40998bd2374449e81d103e200c613e873c805f00bc018403595d639eca64402f805e232c5a3402f805e2cdc466803196a200c401a40918dfe3a1a03dc3c901221f74111842f1aa500d62598b58805f00bc59d40338a9a34ac45785e123de204a018c91916a900be5aa802f16a2018c48c8b58805f018c5ac81b10ef2097401782b3169900be04c85ed016e1b2c5fb8b55071e233c591802f2b823bc458f8b2b10be368c03d402f8132233c5918bf7071e17b405b8631006600bc018803516320a94597865f20b204944628e07132d0a9604c86cb0bda1a242f48683092e061c16e914684bb018c5ac8b3f123a2d520d8c779006600c401a879d03622d441528b430e8237745388a7714ca27741898b4d0fca2cbc12e8b331676018c7608b59296e2cfc32b86e70c810c4e0d88b5111922d64159c91b16a90a960d88b510f3a00cc01a87d90fbe2d3459782b3167e195c1528a211ab638143c388c121d50ace0d88b510fbe2cbc3ec8b4d0fc21e740198035119210e442d878914ee277412e8b330c3e2cea152cb2f0cae175212ec6310ca21ba20d8c77911be06c459d424f86723caa116cb4b1935080ea7d8c550cd231a20ffc7e9245107a614a829704924c620f3c6c31fcd063e079837d06fe23140d38eae803f014400f8969008d01465ce824f031e2e640288b61045a2dc45fc8b950fce0f5c1018bf70549063e0f38646830b17847c38734812b1b5489140938fd217a478b88ed1ba2152c193887f004e074458792150e75023e193808e8123088c1b0408f87aa4532038c68b26c20364529406f8f6e2382036c5e708ae11ac47680270e76168ca8b40558fba3792028c64700a2079c5cc4051973a01446744053818a) (q (ReplayFast.packedGroup 6 0x27c8e8800b02fe003c467891d18fe32845eb93e3049e29c453c89f7063224241918bb7151e3e243ec93ef0e0630c45fa432381e60e7c1bf4319849e34ec56088cb119a00e40f888c9001e24746518b8d1942500c005931f28620c943688a89091a05fc4868a2b0876041490d8163084a431a127c8c9001e247446588cd007207c4a019431013e47445eb8ca10016233c7a28da50f4a31641b78c9e813f232446588cd007207c4a01800b263e50c419286d111c6239c348868d1eca48545b54039891a2334465800b02fe232400788cf013e00e4a189301087e17b4a5b868907b602dca3384bf275604e41f2816321920e9435686e30dea009c127959515ba222c1548319064648842bd881d1bd652b448f94bc864704b4475835d06b60b9a127c3a5059643bc48f90d7188e13fc191402f805e093a028c05115cd176e0288a8684ff00bc028827e81e300bc02880f08787014401783c28b8300bc02885c083c700bc02881e28bab014401789348b3b01440178a42838700bc02881c2807b00bc028803c814700bc02880a281f7014401780fa8b1300bc028916c8843014421043f180a200bc1f84587805e0144931457780a24f4a160c051058115460178d428a4b00bc7f9451b80a220ea1f4c02f07d1142602886c88a0b01440178a1a89e700bc4ea44d380a200bc4a844b380a200bc52b4499805e464224bc02f00a246da245c051005e45d223dc02f00a2449223cc02f00a2340a220c051088111ce017903e889b00bc80a4445805e0144226443980a200bc789441f80a21b1a20bc02f12a5001e017800687f700bc4a743f9805e25221fac02f12990fbe0178946878f00bc0288cee870f00bc028897c86730144017897885fb00bc028895680ef00bc028807685a701444ba405d80a20172145c05112e10706028894a835f0144731418180a24022058c0511a7100e646688cb001600e43128629275602c409688eb079a0f6484d40b1919a232c00580390c4a18a4a3383e5275612fc04f88c9001e233c40e884b0ef647441718f9f21360b2c65d8f89123a4adc0c08a13193d00e604f88cd1196002c464868911c6239c3469403016218b40e0915b0d621ad47d28039035e06ec8498893094622bc0c682e52071070646688cb0016027c34488e30d1a2324a0180b10c5a1a4447388cf1e82070484d828b05a6058c2118339004e12a4192806b0ace176c2d242d3919a232c005809f0d12238c34688c9280602c43169537057e424c59088ae85172334465800b0d22027c34488e30d1a2324a0180b10c5a426c473828b054b01a49c2428b903a2334465800b0d22027c34488e30d1a2324a0180b10c5a426c46788e71e8207041c383a50c9a05fc007806b0b2e221c35689830dc607f40c081fb997e322c63294ad198e2f0c0798faa83030e94a0093ef03f63d12058d0c910ba427435685bf152e3e1c45782df2c8d027e46688cb00162324467836f0162500ca1887d9151e0604473809f0c5a4eac2748f41038221346a9866300d507060c1815d02ae3df425482ff0909027e0c088e7119202c4a0187d9119a232c0059431151e18843b78fdd0ee6211c426809f087a222c0c383f922b62ab42514181919202c4a0187d9119a232c0059431151e189431488eb27560f3484d40b1919a232c00588c90bda52dc344861f27561cdc0588181109a4c02058c18120d2294c39680b082e323242d0806b05ca0b8c548836082cf232c46681f12b3e002c36d8027056e038c2f688c903de2be4a2e8f27110a20542b784d3087a0b4c05840e3919a232c0058689296e07c40b380e30c3e41a4274895f01de0a2c564817082cf2334465800b0d12059c01687e717ee0a941e8914882cf2334465800b0d1252dc0e0838905fa059c9d241c1919a232c00594b703e2567c0e086890096190c8a490c91462427433b8fc487771c4c1e68b00813f2334465800b263e027c1e386b52756165c1dd43c7919a232c005931f0ef6238c47386e1078e296c3169051016221747df86ac878f13a43b6921c813f2334465800b1b7e087404f86ef275613840ad8a4e813f027c3b743878fce474461983d7064e2a3c38c804d1c3905fe467817f18390c4e5cf91d107ae0c9c43b868d0e3105fe467817f1822232448e800e82ff233c1c38c1906260fbc0bf83c70a9a01e45d68c0e878f05fc1f788cf070e30641898689119223345ad899d10821b5c5a7862901b206340c387390e7e1a0c2f0889d23ea452438a8435003233f44f182ba82ff233c1c38c190626233446583f5078e05fc2f482fd164e2d6c457887505b90f1e1fa88cf07de2f9c1c38c190626233460690b11192003c60484ff07f61dbc3b880ef097e13a42708ac917921ec40b88c1710c23b2c5388a77056a35ac08281b9115e22c42e882db0a5a01c432f8ba883731dbc27484e102e21dc434488c9119a232c59083c72606294c31493d5030e06e21e3c8c9119e232c17082db0a4a0ff422e8c2e82e3233446583c7102a07c433b81710e5a1e7a1fdc8cf18120fd41c38c1906262d6c1fd8417128208bc0354417a162233c60987a306260e1c60c8b5b119a303427f83ef17ce215433b8de114e2016c08286db181d0fee34488c9119a019c03286d7169e18a427690c9031a06040c3801903de33ac97d83ff037206ec39c43f5919e) (ReplayFast.packedGroup 6 0x3804111884d232a062439d402d855e01aa005c02d0016323c464800f123a326a030c3f5070d00ce1af835b052d00b6466817f0016027c01980ab04c2013c077802d04c2110c0308c7c8157232400580ab001e038c7c4810a81c700cc13080ab0016232400788cd1196012c08586930fca17a48ea8643027a0b742e4849d0e7900ce005802d18d6027c01980ab119a002c016844302fe232400788cf119631f464d8bd517e60f5c3608c5709fe038c45d87e11de201345da86bf1e4a07f45248dd714d1038e3608245020100ce464802d0156038c08a804f01de002c466844302fe232c649803300c32f540308c5681df02ac46780ee822b2324055800b001e04548e8810a822b232401680ab01c6002c00788cf1196238c34b804d02160f341938477052e07d453a825f2c9e0c2c7a940ef8d2e1352071c3cd0d82475420540ab9192003c005850c80e30fbc0d74061976a00de3d88170806723340058c7c805b002c46788cb0d12038c01b836f0fb204b401980ab005a01e4038876f0ee21cb427082db019e22c40308628815700cc09680e3006e1f645fb838f06de1a24005817f1192003c46688cf119601341ee80ef0a9a213436b8629015606340c3873f0e72178445586e30e2a0a444f18231020a11c42b1942713de0ad45f94033813e04b401b836f01c61a24005817f119a233c4658cbb23a204e45ea823b00662fc45d38bed166213fc7414033919a23240bf800b006e0dbc096809f119e038c65d868923a204ac09c8bd50fb22fdc1c792fd001e232c1978d2913de27cc15a8d3b020a00cc08a8c56825704ac5f1413991962334464800f02fe002c01b836f025a027c46780e319761a248e8844b020a00cc0b392fd027229e45f9811518aa317c5988749118d045608a8bd31b1e32120b3c32f17e504e634480e323a205fc464800f0896041401988cf1976027c096803706de233409c8bfb0e922cf209cc9f712c21a2407191d1119e32ec04f80370fb22fdc1c7836f02fe233409c8c55175e2f3c079831a82731a2407191d102fe2324007844b020a00cc21d88cf1976027c01b87d917ee0e3c1b7800b25fa2334465811517662f4c020823b0f6209d413b81fd0622285c8f38d52822b2cc427f8115072227043a48bbc822b13fc5d28bdd01e6197c3a4880a806704b407180370fb2002c4658033022a257c56481b8825b00dc071868914620f4a01bc00b1196324c071816702721a2401b872f0fca04b40058c56825b038c0b38139006e0f3409683612bca07f40bf816904761a2439787e50f3a1fac51888cd039a32046458bb30e8201041cf8275091227244e384bf14ca356ca4c92510f0a2b9477d8c84825b1a2451880e300162324466934f085a0254615812d03a2126ca3e8714839b05fc00588cf11962cc45da817189fe08ec079865f073e3c948478a51118638ca0b4c0e302ce04e40058bd482731f9c1e88bf6806f002c5ea80e30272059c3f5817f119a05a46408c45177200dc62d416982fe232c0718139119e059c3f5800b02e205a462b41719192003c466843e82d31d0459884ff25d229dc4ee8590827b1f942f486431e66172c09e41679192003c005816901c61a24005817f119a233c4658c91192631045f98cbb23a219fc2a08bd5047631d2096d3030f5201aa095cc8b18ca2f0c1c88c0081c7002c095409f9196002c6494039a6661282005c8c9001e2334465800b0072027c34480e3260204b40b892f107ae059c475417197be246c5f14167919a232c00580391192027c071930103e2567c34494b70c3e174c472869921921684429889127360b94a46412d8072027c07188cd1196002c1308171025a187c3f8412d8072027c07188cd1196002c464899304c205c43d581f1260204b434485ed02fe003c46788eb0e6e1cbc1c78d9b22921b8c2a68acd02ce246c42d8b1d2a82546c1cd417191962334005809f03e200e407188c926020984096899302fe08ec344800f1132099414480f3073e05c416a8f4d16be27bc6188f3882e305fc46488cb119a002c04f81f10072038c9808261025a2264144839f04ca03cc06989930476567ca5b85d311ca550c40e88530df2019417282df004e05c4250948d1e9a10ec0828b5f08fa27bc65a8711196104b634494b71de2076430f87f10a8e1cfa04fc8cd1196002c01c88c9001e500ca18831303f6027c34883d9151e3e241c4804f272e2674155812d004e18940e695dd20fe4c7a0fdcbe3123a2f5a04fc8cb119a002c01c88c9280650c4189817f001e233c04f891d18fe32849f18bb701e60e7c0fd8c5906de1a345808c9f079a31d45fa41fb82fe0e7c4668c7f01e6232c650800b00722324a01943106261ec427f80410722197c2888bf5132e28841ba83cd024a14cc1e984c4813f2324a1888cd1196002ca01817f197e322ca088bc3047603cc1cf809f18ca1ec46618391149a300469d837507a6281204fc17f119623340058cbf04762324a01836f0d1a0eec65a8c75180100e646688cb001605fc464800f007207c4a019431013e47441278cbf191632a4a0894ad198e2f8c3a4823b06322f0c32d81fb06de0eec65a8c010f4a30c48b541fb997e31943d881fa8633232c65f817f23a22f8c11d88cf151e3e243ce87d906761e1465a83b31801093e46488cb119a00e40f894032862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca4392877b2a7111ae648809317e602942ec8c971936115c2308c5708d22a840058c990556016c2358c2888c3115c15585d9192e326c052800b1932024c5f98dd117aa11845508a6500b6522c6148c9508d724fc48b95fd17f911861558c9b00da176464b80a5001632641088919193a223c5fe8c7d063e198423084a488af176464b800b19321edc3dc8c571ba22f52155cc9b0bb2325c052809317e60aac2f485e718ae4ccc614805b1542115c234c06d0016326447089190cba32744478c7c88af326c2ec8c97055617a462b800b19321eb4649841f9232234464e42ab880e326c03685d9192e02940058c9901262fcc22b881d242a0aac648884d03ae109c39f8c290c9a016c550891911c232743ce847d116d0aae2ec8c9719360aac03680a5001632640498bf30e2e2bcc2348bd512520c9c6e88bb5116e315c339879d0fa22384649891915421d0464e8a651b4e375c5b18e8d11aa3954480820d181e107c1978f7a88d3326c03680a5001632640498bf30f72082c48c8c9d111e31f45b18aa111c21934330873f08c307645da44578bb2325c64d80a50016326445a831f17fa24fa16ac2110f72082c74e40a58126029416a8c9a814b002c64c80a50a710bfe22e8512814b0bfc21d846708c211ac23488ed1852009c607800b1932024c5f98c9b014a27bc5508afd0922115c45b879d11c2193496688d30a8112460058c990bc2124217fc00b19320bfc64b892d1935115e2bd8c9685ff0bfc0058c9908ae23b429ccc9d1232326a22bc32717aa002c64c809317e6326c49f843b022a11846078c291e22016c4f78d290a71024e0058c991936246464e85390bb2325c0058c991936246464e88d5181e01b40498855110221cc43f88ed192a2974013874903a237e45ea87af1d6e34ec55288e10c9a1cf42f388a5269e2c3a049c5d9192e002c64c8c9b1232327446a8c0f00da115c23584690c3e23b4049864313ee2aa42b68327092a2f5439e87af238915b60058c991936246464e846911da176464b846b0c3e235403685dd116a2384326856d0e6a49fc63586d7242a2b941b040938bb2325c0058c991936246464e845708d6187c46a8c0f00da08ec5ea8327012601ec2ee88b518ae324440e87410c8e27bc4fb8a65155239544708c6b0ce616a45da46478bb2325c0058c991936246464e88d5181e08ec5ea807b19221d040498c5708c230a419b8a5d0b4e10ec155806d15e6191c324c8d318f9191e2bb865d09fe17e4071c0e311c1115e2ec8c970016326464d8919193a2354607806d122e2ff444786e3063e31f42ee8457176a19844708a9f19fe38143238cc30476315c0498bd488af0f2c0ec84568c8f31f4607800b19322ed42a08f771f35190e21d84611681187e2f085e7004e4d3caa48469063e56ca2f7c327079212822f6c835038117763ce85d9192e002c64c88b71ea63ccc9a78c57027e1f0c02684b917a917662bd8c9a8ba751d49c145b181061b5420585a922461cd40e885b1091e172412388db02220e322e4cdb103e116c6041832709422f2c3d4947c8b5307643458095269e508a036c32b05aa0e3c0058c99125a24641fb8c97193a235460783a307422ed45ea81d912520c9c6fb806d269d0b5616a8bf285271a3c3f482928657002c19542d5801632641cb8c0f0016326448c82d48b23234c64e457b801624b464c43fb87f626ba155c2ab169515b60058c990cd219b462b80911769158e3e492ef0d1a4e3c7f8454f8fa601aa0d6c327094237dc91481ad127915363d68eca8a8f1d046ee82f70481146619a80ed017241c2288c4c30eb91436426911a89ab243c9d142aba5fa3ee443982aa898b0ebc0628eb9079e0d6419983ef083606ba25cc5e10bce593c9a78df7035a075c6ec854e891b0ed481543bd83b20ef4211845b094512260bd850888fb0c7c44f8bfc88ef152c49486a088e30cbc17a443f8bd21a1ca9c88ed0ada1cf419281d11b7a009a110c7db09ce1a1c2f484190aba088402544198d0e4c0c837429385262c14013440b8772179c2f08bcb18410f9e193962a87bb1f7419383e724510f6e1fa8a2e87b300bc51b43d7839e041c0a443d3804e178437d92a0802f005c7ca43d1899a1eec7d343cd841629a21ddc37b1cfa04921d9c3f513a1057e0af83fe874b017451c4389a60618ba1bfc1f504b10dd625c876e86df273c1e34071817e031c038435d882e27121add18108810cee4618333066a1d8400395b8863721546f0431984be07e48eb431399c2196464788df19ed0b7616989da85b7143c2ef855a852701241e282dd00d63b5c26c8293048e34442ee429385260b6c14a42dd89c617642ae42d591aa3272155d2fd16ae0aac2d68bfc856b22d42f085e70832009a157cac925150aae97e8b4b08c2002c1fb4241870e270c12040ab918a22fc6ad8e0501550a260e792b9028509961cf8d28849f4b8c03f4245810e021428c801904bd07ee0dd92a283e301fc314416989d205a20e6c2df1949072e2d885a90a6906e64c6828a8313072ca1d418781ba58cc035417f8fb641d20b8c4e90b4905a6423877682cf0854089413da44200a209cc7ef195904b66628bfb072e305a095c0e50d6904562338916821703544c34101905620a40d740ef9fca2f849de8c1a81c72a7c7028aa51a7602ae91f863e813f) (ReplayFast.packedGroup 6 0x1b635a806c8d5b1ab403646b18d6201b20adc15b00d91a96352806c8ae315c403646d18da201b2354c6a900d9055e0ab806c82bb0574036416382c601b22b5c56b00d91b7637c806c8db71bd403646d38de601b2367c6cf00d91b36366806c8d971b2c03645738ae601b22e0c70500d9159e2b3806c8aeb15d4036456f8ade01b213fc58b04fd0fc619883f082cb23dc2e04005800a0592159c753056506b61e481ac8b7f1eec8bd41e38cba078a2d8c3c90b61097612e851284a316fc12845d591ee2fa20efc5f703bd167647a85d48aa72dec289451d8d5e3a12050c687014112363ee851c85071f0c2464071876a0a0a010c02100e1032e3e180ca839307242a940f19ba603c22c4c7c319b1008e011859c80131f5c0044025804a162209dc69502751496012852485b71f3c16d468f8ce63afa337d2150cdd19e6347867888570f24215431780d20c5a0b0c84502c106a629081a88d93337c00740bd883e02f2097c12f0af51b1e39085128d8339b408246bfa68e144a35ed5210801067e0cf846a8d6f535400746b39a3a144a357cfcf001d12de25b8a9a8d572b4c2e246a78d5e01b2351c41f28611a86384806c89ab1adc036418b8fd22c140c543a99802144c1d48c4e8017002c26a469f801641ea23bc00b08ed081e0058206825b002c096469980162ca2077c00b01dd042e005810a81ab002c06a405180160142184c00b061108b6005822c8d2f002c850469380162efa348c00b14b11a36005893a817b002c05e468980162952342c00b14291a0e00589ca81bf002c06f467f80161aca335c00b2069198e00596348cb7002c68f465980163e2a32bc00b27d91926005941c8c8f002ca754643801652d230fc00b265d184e00594188bc7002c97945dd801643622ecc00b1c850f8e00583e28b8b002c5f0459f8016329a2c8c00b161115ee0058c4c8adb002c34f4569801633121f0c00b07c115060058c1a8a73002c665451380163342262c00b18c5124600586a28907002c644447180161a82235c00b18ed11a60058bfe88c3002c5e0445780162372202c00b197910060058cb2878b002c3f94393897e4c821b7c29107aa013215cc00b083e5072149c661178507be3f48b9681c7197427f80e282570fd44ec40e58bc6155a009c01316ce2d5a031c86f05fa2a32009c06d00c61c7c00981630256039415c81ef103627345b9929b0ae60bfca82848283df002c031871f0526004a095c0630e3e004c0b1812b0016018ca0e93ed154619dc109412b8016018c38f801302ba1a9c0f7899d27d9004e031871f02560dbc6ce857500250dbe0058063025615d4ac286b48257002c031871f0256100c15895850b8904ae00580630e3e0dbc979800b00c64ccc2b7941d1a9e1b34095436f8016018c38f836f0ae6204420282ff25e50dbe35b800b00c61c7c1b786dd2b0a04aa1b7c2b108060b9440c4013ac4e1734158952f05ca10048ce830d00250a4e0b1867727d9062e02487e9078a018c2f4869511da0f5c39e87350aba062c2cf82930dbd08ce33686130c2a030c2c4406187260cbc5af91c708e208cc03041f783ee1c32151c36f0545110e20f800e887f1b4c036441f80c601b21fbc0e500d90f762c9862c865715a40354105820a30d2007c00f19a508a619a83f480db326c036832a814b108c1b38363079208a2036c06d00160292155c339206212ca141c6731c5d081e1b383630446568a0f8c28303e102961fb8c9a812717a43ed88b680db01b42ec8c9680db326c052806d113e002c64c8919193a220443f88ed004e1bf490a8b0e80db02940058c9900da315c2a58bd519360aac10386b9193601b462b854b001632640498bf307ba2a846c48dd70886107c21f893e8887326c0058c9900da315c2f48695175624fa20fcc6b001632645ea83ad0bd22ed40258c071c9a19b430d88c5088612fc75c867d0aba082c3ed8c9087bb326c0058c9901262fcc0368c570a962f541d685e91232238464e864d087e2eac635866d1769081e64d800b1932024c5f9806d18ae152c5ea83ad0bd22b0c5da8457040e24644708c9d0cda10fc6354207883e324c22b806d18ae17a45618c9b0a962f5405283dd08c210fc0a8920d03a2081a230cbb501262fcc603846087bb326c00583dd193111860058c9918d619b45538dc9153e38145528d3b1542375c0498bf3075a029442a8af318fa110c4b5853b15d21b0c36280ed0b3a131220fcc9b0016326420f80a488af01b462b8c9b0a962f54052800b19320aae3d7845680db02940058c9900da1eb464988790a7101b60368c9a80ab0c9c02a406d85563254052800b193201b422bcc93083f21e449f406d80da002c64c841f11c2246432e86491939107e0528855001632645528d3b1d9631f41eec9190b210aae052800b193221cc29c40a5814a176464b82ab08ae0f745ea8c9b00163264230841f19261ebc235846918ae11f62f487db115d11ae23080a50bb2325c1558c9b01262fcc0058c991542016c6148919193a245c5fe95390e56507a20fcc9b0016107c64c4461814a176464b82ab08ae326c0058c99109a075c252847d127d115e15585d9192e326c052809317e6002c64c8c9108ae118462b84691542299402d8c2908d6325409a87430ab239545ea891918d60c9c64e84a5122e2ff41ff8a950e56)) (q (ReplayFast.packedGroup 6 0xfce3ee832703a237944bd41a1887624a20b7d16908d1027e20f800f0a2619fc25b824101aa0414a4980230a820dbc2b4809f034205bc3a787510ffa20743e2881f0dba0744414882b08d60fcc50088f9147e11fc05b802108d239ec3b7870f269e01ac3678157032511fe2358619097e3b820b7c44b118e277c1f987fb02de4a921f9c44b11f60faa0b7c9a7157e231c4ef8987147620a441587fb053e23ec47c847f11ae05ba0d0c09f020a1504007844b0ad2144c414882b0cfe12dc12080d52926008c235836f0e2e2074202869f0e922b8c9528987130a231c47d88f914e22af451d89df08fe0fac0d087ff05420a7c0b7863109a616d43c58e99047617142a5807b098a11a41f984c10a52008430a43f38c3212d4010416f8dc611ac2c884830dd616740e0816f0c2a194432183edab9e13121c8d34f0bce4a821c4c1570d4d027e1b7802308d617cc24186d3118204142a0800f0896144c33f84b704820354a4985690b22207404f88d7080a1a7c1c886ad0d62157c0a683ed071205ac080844d05420fcc541880887130414935838887db179c2c992a10ede11843ce87dd0b8a0e7c3744389889615a4035827d091a192c2e2868107120994230439188961b34367806b091a0c942e283891a5209941c7962908c10e264f789f300b634ec23486391cf5027e23585f30906041422594930ad2101c1c8814d03060fb45008a7308d617cc24186d30712179c36693c315d6027c35694f70b8a18e43b7438980d61234170838887231b4c08285130ad21ac43668191269e10dc23482e100b629c424683899aa60dce31c85c485130e54230427d897642a212bc7510041008e01180858016144a011c4b70cfe0dbc12b802300ce01a4529402384ae15a440e867f010a1bbc1b785131052008c3ba82e1087a0e22011cee10ad210143a484c50a82008c23085a907ce1dd43b784690b8a03bc0fe879d04fa120c27f900b1abd09f619781fd03b2401c98e9303016e1fd41aa843b13c233fc69440239dc210142b48023090618ac5a780b7030e11a4469832f072a003c3ba876f091a07f43ce85c506aa357478140239dc213142b4865f004600da12bc81d0cfe021477086ef098a15041b785690c9a19d4345848308c2095c2898829006e0a240114037880a13fc28980371e4a1714524807b266211a2011c513118a17e42fd841f0d9618b405b8023030e11a2011c0f3098a0e5401189e113d233fc6e48d2d024a007421d8041037e36b42e240239ef60d540fe8023204609f42e242578d16118433a848304ae107c007851305124ccc9a7810508d2112c02d93fa85132314460868b08c219d42419095080a0dcc14442578d16118433a848304ae42542028037051301542e242578d16118433a848326664d3c289810508d2016c1ca89ef14925744792800f09fe179420240858cfe1bbc2a0836f103a13a428980850cea1a2c241846104ae4ccc9a7810508d2016c1ca89ef2ba2110a12bc5410d16118433a84830c4213a42628257204653c420284690722171420f827c84af187431084e90ed60a24192806b03ae064c221876b04ae055c40f42899ee222c445c8edb0e4e1ccc252830d004e06cc35340858cfe13a41b786ef103a1bcc042800f0a8a36f45878289004e1dac44088b08a8b0c9418f930300d623b40eb8738851336f45878663004e159425289170e5654e2042c4e9010a101400984c50a8215a4481869f04ae09f42e287b104763c0c53c8d3b13ee2b043b882890b7a01ac17385450c4653c423480ef065e34a437ac43b094a12840ec83e08a8b15140e881d908c20e7c6e6810505520ad401388a128fa1cd22dec1d70dae151625287390876397a144c325115a4c0c7e581d70e7d09f61f387dd064e18240268c2f06160a4212bc90309d21dac12b83270c121234617830d13d9095e3b581fd1206101427484e10a8215a42e287b104763c0c53c896104ae22c4617830d094a12840eb81d9149e0f8212bc311064a09c4035838f0fc603ba042c4e909c21f14811881f03a2021436b93030c46123452783250e5a013c254828907c1021640f81d1010a1ce439f827d0a8a229419385bd04ae1e6a379c36f0cfe150440e84e90a264d3c2349333020a016c55e8569083e1b2c0078629087a408c2028a2b0dc61cd488385e121363b6c35345e58f8a1792377c67f06de05fc25bc4190a2511d65758e7b26a10dbe3098442863b0c9c1b78474849b1f2c43e824d063a1e6c45984b70edd1a763ee8c2f11620c3418383fc85fb0bf40288a330d391ba62258f1c855f158c84a87c50dd223649999023055e117c22e893d04ae2dfc2de88ae855f1f148118f3d0dd20abc1ff8159149d0bce11d963685470bcc15146e989c21dba373c36306c207dea3a81f68c731e743e286388dbf598492f467987723f640c484e90c4a4f0446d849083ef100c01481f68c733c0c20244318d5a10c403640bb8176009229cc63917be1f0c63044198ad2208429c42218e92218c6be417f82fe19e4657417f84421064424817e822b21fc08a414587aa12a40c681448cab0cc47a3427f883e481a0c5c18b0bc5090620f85e280031e1c17b824100020b0202bc05704fd00163d2800485671fe415941ad8fa206b2055c8c30155078e27f81e2806b1f2401a41df8caa077a35ac0650ed1) (ReplayFast.packedGroup 6 0xc7c2a595cf009611f446a867d0db11146026897700d5064601188db032110662a5804d1c8a30ba17ec053024a06642e283312172279c5408d3b0ad210143a484c507c217dc2fa88d304424edc007869f05f90f8606283ab0ca906462fe81ed06de207420c85e103220f8433f4191903a0dbc0f68419010e11440118115001e120c0c88497080a1a7c2b285450cfd15967b883250d9a01aa2a2c5f30fba1f6c2e284c5045629c43669333269e04146f88468892f0dbc2f0881d10f622bc3e2867e88a315a434b87490202101220cc0230ad20f961d9874911b210121d9c48307ca17cc1d943e583da0dbc011846b07ca1064205934f0cfe1b54274873b03a218b415f86b0883311a423583e5020a008c241841f001e2f2c46c829487e7074449e43e583da0dbc99984250daa098c04242958d3e1014011836f0ad219fc289817f00b6131453884ff1bfe08ac6e3879d0b8a08c41df83271252013414a43b38bfa07b4011836f103a0ecc234840b269e19fc36683e18e76196424d8ee8876707b41b783b3020a4ccc1f086cd01090f862f381d90d9a1cea1d9c3430906101c0118bcb03da0dbc2b4881d07ca0cc44b68a3b13c219fc1d9846103b20f046368acf064a009c21b81071efa06f21d9cac521720c063ee85c483db19fc20f836f0a260c043ce87db0f8a10143ee83b30b8a1b4c007847f098a0dbc0118463063e31b423080410ad21d24371881d09061a241158fa90be23eac538846b0ba203a436581ed010a0e3408283b900b611a21d9c36f06eb1b7436d8026860f19347c6868886030dbc0118569103a0934202830117960c1c42a88611162003c18f8bfc860f008c40e836f06022f2c2b48513049a10143a486dd004e0c7c63688b90bd2102c391872b098a11a404293b1020a171402d8a7104561b4c24143018bc21734457424d8dba207a05cc513020a524c2b48591049a10ec2338bcb001e1784894873b0e6a062403581bf092a1934234911b1ee2016c43d879d0fba1f6c4cc8a71157a1014a1f8e990b8a131448690cb04720eac0208e31132a02e40e1424d849a1a9c16e80270af20744252873b115a0dd216ec5e10b8e44a4a81424d849a07440ab8634849b009c2f0912900d62e4c88d962d0d5902161b780230ad2207422d867f0a26107c4158829001e11fc16e83f327060ff40ae808500d60c9415482b5004e173412d4085810a11a42898487049a15a216ec08508d2144c24385692666093602a824d0b890af62b38026849b11841d588950b22236446d8aeb080a120c26286890e9213fc3d88041045629c453b8a791bae35ac4b0909f097e1dd40fe918305ba43920f6c31f061622d2080c7c5103d027e18f83071169021622d83b90846260c2508225043a0c7c15e91c080470dbc40e85410046027c20f800f010a19fc289841908fe040421181ed03d60ecc12641eb8d9a1b3c60281ea849b11840f6841f08a6207c12685e908fa22e418080270db6096e2e386ac849b3d542e28405047615a426287b1287e29dc53c8dc912c209dc1888de5049907b67aa85c50846107c00785690f3a1f143ed8373080a131453c823b12c207b412d806700d20ecc2308041073e09d40fe836728ea598448a43b3884607641e5833905fe128a13bc041073e09da12dc7c503da15a420f800f06e629dc6e487db049a0c9418f806b08a6075c19c8026849b13147aa85c5084604fc24b84610d0606fc0eb8041073e01ac09482252afd07b6211841f0d9a1b3c0358325044a04fca788ac728ea489c15a962d112651f426a4101810a0dbc04f867f0a26106420f800f08fe15042b4881d08d20cbc1d981010d9a1b3c999806b064a07ac3ce87c50fba10142e2823b0dea34fa0f5cf7111720bfc12d41018a8211a4197841f001e02141b7809f0cfe144c23f85691056106447983e5004611ac2c8881d03da10ec080845108c22e3c4f38d3b1502114c12681d706e6207c202874918e617cc24186d30d621ab40f58ed91b8e13d4325867d29ee41421b9c7dd06e509362298339049a009c999831f1bca129c3ee83e088a7058c36e86b088a3107c00788f303b20ce422880270dba0fcc39d85e7266511460d884c503b20c7c92a85e722463794a9283090d021e74202930d09050ce62f086db0e75040620f800f0a8207b42298451087611a4042836f013e19fc2898419004615a42c8881d080e107408083390b4e09340ec941f004e0fce0b183fe849b093401383f303a20f84251424d883e0c7c25083e1049a1a720f6c81d06de027c042867f0a2610641d9854108d2107c007847f0ad2008c23588fb03d90ece234854101de0e543ee832708c23dc417f892883db0cbc28988291056107c00788f30b2220741d98b8f06a6118406381d903620404262898f04ae07b42f9830909061b4c39c41ed865e0d4c5c78987118e4a9451d89f70dc60de41bd873903da069447c864d004242f42608ea684af1d3c12b43b3883e003c47983e50b22279c4f08a811b0633fc486837906f61b8c07481eb130e1d2420287c5103e058c0e8845f037907ae46085f70bea1ab42af880922ae07ac1d94529923e15ea25dd41f004d12d62f48ee8892f49544bd8c2f056a009c450947d0e7511fe20c836f026a15a42c8881d10aa1a7c3e2881f116222bc0ca83250bce125c035816b0201))) (q (q (ReplayFast.packedGroup 6 0x24a4289846902364ccc082805b14e2004c08b854b098a04c4241824f065e269c53f81ed080a21c40968023100507b627f880b06e21e2a08dc6cd02364f0a098c41f026203bc34c817105120e3c0f688d70c9207646cf868101b61b4c39c85930d9e352206dc6811252367c193867710ea2f1c37f845f01b6192c95093c3087a0914450828e873315d4409432d906e08343af41ed91ae1adc09688f3028a05c434c80230c62093c2348289080a1a7c3a481ed020a0cb402d84110c26247455e81d90d0228ac37187390d72240455b8aaf150227f440188050d260e5e2d9829f09a50cb60a2851283db1adc077869902e20c9c08b82890c260764494868105fe11741c282b4826303bc34c8171022e04c414441b583da15bc97d806d0d5a06d41964395856254bc17f86a925c90c2e2b982fe847f282c0e1874b07e9070e50587850f0608fc0e142fd9416070c3c44217842e092452342438ae61ad417e41ffa39a2dcc40985730aea15bc17f80272666057a0f6c8830615021e004808703d905ae40982130ade01aa098c13103fd0516121824e822f093c121841f0c921a64077828902e20e3c19381d9125258a41909215022e10dc08dc33905fd045e144838f0d3203bc0b5817108d20c9c14b89292c520c841c0819f022e1a0424192150a26131485184270306046c082805b14921ac4371872724b622dc3e88404822f0c9cb149215064224a40ec91230e721cfc03581bb0bc2229c0a28dd9051e4c643698116870307643458095073201aa171c4fb0c810a5e02487e9013a0b8c14b4289849e2c541448468865b009c99b832c86ff0f6c7d142639eb221320b5c24f02d6090e1cb841f03a74b84601416b849e03bc34c8469072a118420f86b702e2213430983e7242a060c0b586e30d6105ae40e81710a26107c35b838f0d3203bc1bf8469049e0cbc1ca884d108e20f4009832708c2074c1b7812d0c260f9c20382631202215c17f810500b62af44f792150362060c0b587dd0b2209844868a2b10aa1a7c433886907c201e40cf824305da28044d3903b0ea20e043cd88d721f601b21c0c857046237641c0819500a2235c07b8482848721a414e82a110022c5c36181af134226fc848824307010f8620f86b702e211a4127839508c2184c03c819f11ae0f82131c1710a2611a41bf869901de093c1ca8461109a074c1c7832f083e1adc423883d00260c9c1b7812d10ae0bfc082805b157a184c1f3921502d6212455a8aaf147e27f4176829d053e098c4868801134e0c2403c8739033e1b4c1f0c5f30905098e234805b157a292434c824f072a118407783e7242a06c426285910dc624141318739033e19343408309011a120c51681c10b390ece0ab86b0875b43ec356437f883e0dfa190c32105ca58aa1ccc0652b5d0dfe32b824f01de1a641c783270fba107c1bf839908d2167c1ca8a9308c10e660778699064e093c1c78b15072e2a4c5fa437f8d6e1c5c309436f8876112c24f93330209093e1278626861715cc409424f849e150217ec593054f15cc14ac6db0d59096e2b786ac849f246460e401796de005a098c08f0fd20c9c185813110f600220f6c7e9064e02242ef8399026106f61a183ad0d55064624183af176505c620f865682df0bfc1ff411580fe28c460582a714a5021604284b6821b1b7434640b98dc61ab2042c24100470434235836f0d96043423581ed06de008c40e910708c202140b7811508c62f2c24784950bc222d433f88550b8e05c405c41158046236c0c88569103a0dbc33f816f03a204042028749021a11ac0f69107010a04140118483022a009c20f831f001e128414a83b908d1045624181910ad220741b7867f02de074408084050e92043423581ed220e0214082802301120454007829508d20ee4a1c85ef24560dfc10e824f071906462b4881d06de19fc0b781d1020210143a4810d08d607b424d81910e6a22d433a825b076506462b4881d06de19fc0b781d1020210143a480230bc2236c1d9416f821a11ac0f6836f220e02140118569103a1cec39c85e10cea19fc289841f001e11fc1f2873b0bc22f2c2f3910708c2129418f80b8821b07b41b780230bfa06440b782fd0e76179c2f08bcb094a128c192831f078201ac013868d021a055c0de42fd832220741b7816f0cfe17f40f6802303ae07440ec8461010a041408083e108ce118c5e58495092630bc2f088b50f3a1f743ed87350b8e1a0c23882fd08d20d8489a818887c3075c2fe83e108d2102c0c488db15d619621f0c569080a1d240ec8461037e144c2fe805b0822266424b873508ee171402984c50a8a120c2f983e088ef236c23b449783b211840eb81bf0bd2179c262806b00a60c9462585c482df06441b78023103a19fc0b784970f8a207c5e581d10aca12920b7c5130cfe06441b78023103a15e426288db02dd1596192859285fb17141d580c5098a0104289801300b610444cc82fc82df15a420287490d72120c2d385650fba17142da8855114608ac5388d8902de116c082805b0d9a1b3c0c4846882df31b42508461077205ba2dad11b0b271b342c945a78bce17843988bcb094a0c942c9c6cf00d5159645c88af063e159446a88928af319fc1b7881d0bd21f6c23e88b9063e15e420f88928af320742b2c6cf0ac9156e2ad85cb245d15163ed85e91172) (ReplayFast.packedGroup 6 0x23fc15141c98d720ce208dc00900ae003c28984770a5100262f8801300ae1a5c042846b090617cc00784690802144c04b800901be07242e288d90a820cbc48f857b03b20c9c1ea892907ce046c1b793330b4e04120e4c013098a1a5c042846b0be610043dd8bd1014f23642a04009801e144c34a80a700920b6c48f80090af5029e00985e90f9e120c2f9800f0a26171410588d90a820cbc48f89850af634c4ae787630dc612fc0e48e7680af107c7a188d704ce235c02b83cd05a2015c0e985f1014e246405e86c9191a03845f288e126f6082c55088f911fa2d8a168c0a708ee178a02bc01303a617c404b8119191632d4a4488d9183a0cbc2198c650a7e1edc037937b15422a945328d891bae44fc5018a250c2e1d1406380bf00ae0084106914b05a21d92219c0a703a617c446c8c1d10e2025c08c85210f9e1a542f4850f0092006c2ae850b08663cc4278450f80260cbc65a8b0d0d662f8c3fb88e115422a946eb8a0312ba30fc24c8965008a09e418888b6814f029c46b826687f7246463342678ca61afc48c8c8c814f17c446b83fb079a004c1fd813503a6025c28780a70fa223642f18919064e0f544948cc90b76038460f8a9308760bfc3a1832f0b4e30e2053c13505f223845508a65014e099ca4e450f812e143c48c85bc87f7074c04b8c8b198e258ca4483fb0be3236406743fb802632d438b817b0a1e14fc63287b707f601ba287c01b0a1e00242f1417b802632d458686b317c61fdc47082d50c162a844128827066629946c48dd707861d84284861102f63a5a04bc41f11ae025a147c0132215025e46c80cf051e144c200846908d6118400784830a8249642bd809710e217c42e283270fa224cc6e888b7133a037c2f081d70c1234940824609884e16ca2f8c94308ee131204bc013065e11ac24185f308c2100432180850ad21a5c04b8a032472242c91b428f9e860a3c2f2ccb5079b246465b428f83a623642f280cf0c860a3c5e280bd17ca307c1e68210851f074c46c85e510e22464147447790e21f3c2f48f33128208bc18f806b0b26075c894833908ed0a3e0678643183a17c42f18dd1051d17c6321853f18ca55ac708806e851f2f0c3598be3051e0f366b183cc8bcb074c7a18013019e17c448c8cb7199216ec5e28c1f0e8617922f8c013183a32d44b18bc32912179619784ca8bb3246460145c78d8a00920b1c16308a645742c945bd99aa32dc5f28cc9041619c2265c66d018a281a0dcc2ff004e074425140b384161d0c5328dd709a61d8453783550996103c0dc80b2858f0f040844139a80204e2151c40108d6037caa7409791e6120c23080f3065e11ac32180c50be6280c463923902a629244f580970896477c5898353058e0a8a2dcc1fd046204c22dacdbb004d11960e88465094d16ce17f84a48b3f1f4451d8a4519fe27ac6e68a690462167a2d3c7d1130a09bc69882310ec6167e0fe831c8af31a1c2ae457189c2056a2a4c75107e10e561ca85730d69144635085108a8b1ae4358451183da1ac40b1802681371ab4358809b2a550fee2478aa080e301040388125038e03b41fd415382a6201227dc20506a1072627a81c889b30f8c3734285850a1d7a055c749015502ee06180ba80c716e4031447b8bee17d45528d3b154229940d7847b143a11346ac800486b7140422083f5053e2194517858281572a845018aa51a762a7c0558af102660d6a269c743104e08243af44b794ca362450196530ec5127e6eb899f1405125e36e8936892b235c241406f8cd201ba233c46b090617cc3218466891f29946c48a032ca6356223fc0210a12411223bc6dd004d119e9308460847f5984a3a915480ef0e1c03b8549047d08a6199822888c7026c325431b89ea0c6a21bc4f50a8d05de0bb8350835306a428843e58ade01b4077c0ef02c619da1edc0f702c9060e0c6818307b618b21f0c7a1196d0f6e036901f0d610a562b8829486e3124431442e38b9201aa170c56b00fd0b5e37582e285571a7c8128404851f24644708c01075e2f0a04ac1d90d160252146c1b1163631b2144c8230e86003c5318a9f0ebe156447081fd17ca1974330832718ce2f143f492bc812f069c04b424f8a82041406a92a6848b13643d941ed8ae61ab20e6c0850ad21314200846b01be314c1e8419f81ba02b43e58d8b09d21384035807f049207320a2c6cd0b264d3c192884102aa12a2098c28d051e1fa4026412da67a01fa08bd00108620da2077c15d07323f1c1fb40cf857204c40a2848302e2093c234832f022e0a240778699071e152c6cf84c5080e004c28980cf0d72164c36786cb05c20b5c0cf86510be604b475380e7147e2ad4480808510323464a7b85d9235a1002096c4bf235a037a067c1450d3205c41c780ef0512367c0ec841f1252144c234811b2666041402d8a711492288c8b081170a96131438b86b70262120c44a8119049e0984096893324521824202879d0d7a13fc6ee8741204a0bdc1b8886b0d3e0e6427681ed0c9a194439c846b0dba18bcaac80ce83db0aac3768640825b051434c8171071e03bc1448d9f03b2107c494851308d2046c999810500b62af48b080130876045c2a586b710aa0c3448680270dc606cc39c91070e761a9c32683091142157ca7b812d0bb21dbc200412d90aa051434c8171071e03bc1448d9f03b2)) (q (ReplayFast.packedGroup 6 0x114c006819108c2119cb0683ab025e15842e2886d1a96374433b8568803f23141a383490662041428986c50c2a29046988d57103a178c2a5845b0b8a0eac23081b10aca31b2002c0130012000420084050e8211ac2348513013a001441b841b041a0d444f389e113ca34c44c38ab50ec618144804005813a00040048405080211ac00287a50b8a003c2f485210e8211a428985910e2e178c48f854b1ba221540778461018a03ec33e817b04ce1b4c1a0873d0d72164c0df88410ad20a5c4f389e91502365c6e48d4b0c3604a42bf801e852f031475c8b130eb2113430d8965148a011c8c74267802603144c3828f13c21d6475c40fb802611ac23080c50a26164424185f31406261c1608999149228ec0f381c1003e26ac233897281df0c9c1ea8296813b00040048405080211ac00287a50b8a1e743a084690a262314198832f020a15042f1854b064e116c1df829705021284253846100d2101c0df80c5013a00fc26b81290d8a26640778dd7234103be0098333066a009419785410662041446285c50a42152c193845b077e20746368281094e12dc230857d037e2664062801f0251001620284690802144c07d80ef0bc605ec0028837083608341a88d871aad05ee009867d0bd2144c20e86c5018e0d4c4f286d3156a0d0439e89010b262074042832502a90016009867d0c6217a429087410a2616440bd86d32b9e0d0439e84610d7206fc06281dd18de2c4c4cc8a7113ce04a469895e30382007c50f800483bb17dc2268025035e186c6c895e281df100423480fb080a1d0428988c5065e0ccc19a85410bc60b1c23080c501de07740128479106e106c1ac8d870a090776009841d0d8a077430a400d8d720032077c0ef0c2d03ee00984050e82144c24185f30bc603ec4c38a631476278413382c10a0a20dc0bd42c1883a1b140638d8c82f7004c3a08987147627841338a630a0a05ec47d84fa84cf02fc83088fd06a505ee0098741130e298c282802511f2039a07dc0130e82144c2c88331065e0ccc19a81050a82116c07d84c7045205ec02c883708360834282914f14da2ad44f59441120105ee00984cf098e0a2c010817b083a1b140eeca45147e27ac55a83590eb624020bdc28b0042341a097c5f30e8216441978333066a1104028863f0a8e131c160820b147a3d3a07dc5f301f611840d889290d7245e42e240fb8be603147a780ef9a16290440e8d310a961d8410585c480bb01740d78a3907de175c26184f90a5900060008f2f1361000620f80010bc9023e0ae899d01dd003636983408003074c004808f03ba000400682d10e82246463380e10cd203ec5508043286d03ee3348a651b12025caf18e551ab217d441b88f9040a008430d400d83ba319429f86690bc60034470804391b6033a006ccbf0e8219a4586871715422a945328dd7012e289456b8e550bee17d41058205041a1b4c1f78965001a2f0c02192a10ba214da006cb0d018a383c378858f091100060ee820301f60b443a08919191a16ec63380e109fe4a540068097144629245388aa10a6651a46b38ddd11c24d6c0d28269000103ee66a948918ca14fc65f8c8b0e82025c5248a711c9e241481240978026123a047c097011e178c36995ce811f074c04b808f001203ec1b7812e811f09040de95cf0036023c0fd8928825f004c48c8b11198232342dd87410ca650dc5508a651b12016c6378a0318720cbc2f18c1f0362116c35c8929078641345f240fb812e074c07d838f075206f46cf81b1242a152a07dc013001232fc3a087a11916522435f8cd5012e074ca1b8aa1154a2a7c5328c6f140634ec702832f2c1a307409780fb032a1bb433b85e3222e07640d883c11ba203a460a86b9016e097207dc32f01f6098421b801a81f71d045868be30fee338c07d412f8e2e065c66384f5003605ea04bc52103a6002438b809711b6033c097826706df1e84168c9191981099e0098521025e24645888cc1178a307c3a0866d018a0cbca1b8a07154217dc2fa88bd14ca375c63783f5041a578c0f4cf7b051504be0098b0d178632fc60e866d018a1e843a0935b065e2a8455384cb203629946c48dd718de2bc46e485f50de21134105820d07ea25940238173051611e4afa861a823719f42f483410e7e48ec63840978026190c04b8cd519822f142dd87a10e820ebc0628e4d099650dc3628335154223f49468dd708f20d6204bc9190026190c5868bc3291232fc64583af018a1e843a09437099614ec5508aa5153e2a9c19983351b1234ec7028dc92ad6583493084c701f608a41fc89ad12ce249402390fd0251015e19383bf08ca04c433b824b0b69002620f88d700ae003c2358469012e120c2f980090ca2131446c80cf0a82046c23584830ca21314007851308ee247c09740118026261c53189e10021046e009832f0802144c0428697123e261c2bd8a63155e27840d886b91202101c1f385c5041600463cc87628013015c241800f08d2144c04b80090236131406f88d9019e150419782670b8a14a43e88469065e21c428981d9064e0f5449483e712822a4c1b788b705fe07a42e88105007e016c4f78a2306f214bc11884f50021099e06f84c508d617cc20085130f76364c13387470e8a0b44010883517de079a168c20b106e106c78442678026131420087bb08d617cc28985bf1d56) (q (ReplayFast.packedGroup 6 0x1f3c2f4857880af1b741d9404982a20fcc6e840458bc2007e0eb8608803720740028134802f0f040ec868b159e0ce41eb802680231f3c34381b12ab6012c49e82db1e66003618f80268003107c00086568017236407780868003000415c4009903a001643881fe8003000423580050016033c00484c50ca20272004c00b019e000423480090af617741d385c503161182004c01100160014000846b08d21004004800d002e1712006c00b019e0034002401780260e3c20287410a26082c3d283ab08c2042424185f3130e298c4f087610ebe183c47d8356802317a400580cf000a1934000800908d200442bd85dd074e171423087e911b6012400d81ef0aba3f7c2838a0e80230004234800b019e001423580090022003604b800c8023004c198810508b60d141a48347118a17a41c78401080a1d0428985c50f4a0eac2308ac32b9e076435c871d0cde128c02b9333097e16540089225010a256c116401184b24e3444d84bd1a21002e20f800500021004004800b01be178c009846b098a194424184050d0619343a0846900ea01142e2892907ce10ec203849f13de00447b7818d002e1b4c23184d480231aec80980e906f61502005c009000a000420084050e8211ac234800b003e1e942e285e30a9603ec40e86010eb2004207dc0010012101420087a50b8a17a4002864d0e8211ac23485130a960c9c04b881d0c86118406280fb03fa236c2a080fd0bfe1b4c39a873d242a164c0e882d90232104408283fd24fe0bfc22e8131026e043c12f411980260d4c6f1890081fb004c2358469018a1d04289898718e628ec47e861881f70d546c38762803f004c00585e90002003c00480050c9a1004202874108d611a4289801f097e18043078a03130e29c44f0891f06aa15ec10585c51ba20c6c066401f801600240028001080210142358469003e01142e285e3012f03bc2a5404580261d04105908d224e298c3018986803f002c0008009000a1934200840508d611a43218461018a449c2e285e30bd2152c6e8881d10aa3b1427a86d3019a192c39a873d1c7206ac46d8fb08017000400484050802001400587a50b8a1e74234832f0a8217a4326800d11b601242ad8dd10bc5002e23483350666148400784050e8211ac2c8800b098e0fbc4b2801f012e046402285e3065e1504198810508b624a463685c50622082c14240978c8601d6197805d91b6150200fc333066a164423584c707de259411489d90c1e0cbc2a085210a26225440e88370eb6009420e835913ce257448f857b0a96171487280450232003646d8642801711a4462800f080a1d0423585130016007c3ae8a6b1b2e186448f86b90af606c40068642803f11a423584050e82002c462800f103a007c34880578362152c35c85c50c32082c51e401f865e1504462846b0a26190c0068619148234c43b0891f00ae15ea005c013065e1504007864d0a26164444a80b7018e0314306834d069611843b0921114da2ad44b08901123e207441b88350bc607042a5912113ae171401f90e4800b00042008009080a1d042358469000a131406f87a30016107c00f80cf01f6004c565401f880a1e8c3a085130b221c5c44a800f003e17dc2fa805d00ea08141fa8097041a0774361828a812f1074362918a80eb405c6ac4057810a20740fe820b00ae171202ec013112a1c5c2c88513001e007c2f984830da617d42fb87a30e82031430384610612236c2a0805d0eba178c69892a103b22adc2f087391202164c2038411064a16cc082405d802603140638837106a0704010899118de08f44f78b5f06f2068c07e401f80261e8c3a0809725be0b044c39145051e288c53886c314c620dc05f886b1ab2081402e400b8f461d04235801f0016110a00fc8c5068e0d246ca400b8f461d0423588c5065e150419881050a26002c6c9853d1b2a171440e808503fa247c2bd845b1252015a005c32f0a8211ac28980b7018a1184005928f2026120a002c41f00120004202846b08d210040078005019e007c03a80fb8be6027646d848280eb004c067838f0e8211ac2348513130e298c04e832d00e902760098741130e278428987a50b8a02741478759123e0d5c2bd840708220c9c250845b0209027600980b7018a118434a80490036236c0a384f5090603a440540758026144c2358741130e28ec0f38a63140629c44e480cf06d61484234889500ea185435c800b071e1d040d88461075617143f4854b1ba20c9c40e88550ebe3d8c1b640758e82144c2c880c7018a02fc1a781c10ec2259c4eb89fb004a011448f83b728d608d418a8272803f003c2f48521080a1d0423585130b2223141988333066a0d1c1a48345003e1e743d285c5013a20dc74a84c704520fbc5048a2f12ca27e425f804700ea15ec1d384610d2a236c09d81ee80eb0b0c2c985c5020a0dac1c78513090e116c2a58dd1064e114c1db8281094e19dc2cb81bf0ad22154243836b00ea266c09080e901ea3eb42e686ac80eb004c41b8a7f157e352c0818fa3276a0a6c03a84551219027620287a50b8a1d04289809d103a152c2f1409d8026027455a89010d8a009474a409d94ce28fc3b185c70c29007e198810506920d1c19a8333118a003c3a0846b0a2616446ca84c7099e08a4517801f004a20dc2828a6314d6356c53d8e051b2e185400586b90362) (ReplayFast.packedGroup 6 0x428c4bf851e80eb002466a86570bc6026c0008005010e001465f87410f422c340008c8b00ea043ca1b8aa5153e34ec67f8e05171658346ee8905120e08c436586410c7603a446285f90aee307458582a71795026e2f18657000a32fc60080090002026c69d8aa5286e043c64586cb0da64834883812118c9043e330865d1786025c632409b800a178c32b8cbf0f4200240008197010e01d204cc5e90a96033440e8392810f19d436586d3220e483446d809a80eb13d40028cbf0e821e840008c8b2a361a1c2f4854b012e033440e8bc3097e19843ae8d45286d00c63438dd12ab619da004c00500024c9c0048031010e195c2f1891919822f943a08075139229c4550943701323234087812f009e319c6ea8bc51cd6307c28e85271849043e42a8eb711b6307a04cc65d0cc2319c5e285e92b9e06c498188412236215433b8eb703760a3460f407592322f9466085e30cae2994704881d00b630e4365807508a60f14006c677115e22c42f0800c810f176400440758d96114c90681510db648ec01340318012001499380012802176432b85e3123224c44968cc917ca16f42ac820b14c629b46ad8cff12c227ac0188c8d11b633041778c1f07160cbc11d8d291d6e068c1a88271059a218c27940318cba19846338bc50d9606c2004c005264e00046008cbf17c61fdc66a87410cae178c49289210062021c61b800900ea29c45509437013231940958c1d0596148c974409982364c0c36a8841064a04640aa897b0ced01d65f18cbf161a29946eb8e09211a163404c4009997e1d045f18c8b001227bc5388aa1286e043c60e832f190500266458cbf1242021c61b892517c62c342fe8a651bae3824846858d084223141978c1d08b6043ca1b8aa5153e34ec70280750012241484040878ff22f8c04389ef15420ddca1b8c1d021e5602097c11b267e0462095c04f18ca39ac090cdd5178504662f4826d0235043e32e866118ca2f0c054d5cf03620a349818bcb10820c94a3e4087961a29946eb8e09211a4074537858d081e146a018ccd5124a178c32b87f7000a300499380010062021c0548a7101fb236ca8640a98062021c6638be3197e2c345328dd71c12209404cc421065e59aa043cc37198e3354a568be3197e4c9c645809914e22a840cb950d286e546c22d8661010d026661b8b0d0bfa29946eb8e09104a10841978c1d08b601d469d8aa5286e19743308c65010f0a345e140758e8208ac4b5833a8063331c66a8cbf17c64c9c4448c1d11b6004c6638cd5197e222460e94ad161a322c0188a7115422af40cb94372a3619843198bc3121a10ec146403180260cc43a08a651bae1c6c6f88e09157629bc2fd8825081e0a2c0f983f480130cbc60e84bf161a17f42908687051a0cec02584ab0aaa147c7dd86cb03d900160028cb51232234465b4005857200c4000841f0cae178c438800511b21f4419389331ba202f445b899d1082246446b85e103ae1824632954119161edc32e88e1153e33fc1c0951e800b00c420f86570bc6000400882f9000a24646018be518ce01d4043841f0cae21c448c8c3904264c0c1058b110bc6121c44a865d04222a845528a651bae2574871809911861d1c8a58355083623ec05b800920422f1425f892a8133197448c8c390cae178c00d82d480eb107c48c85e300b62a84108868f0cba2f1464686cb0da6441a002c031083e000460087f70d662f8c32b85e319aa004402788d70009002602083cf02564392002cc6510e2322c32e82111542375c03a8c3704264c0c00488c322960d5420380b7000a26740ae88588013197400482d480eb3194645865d04222a7c7028aa512ba2a846eb8487112a0cc480e8355016e1b2c03a88c101322f0c34581d9012a441c890862f02861b7404ec48109d9026632e8a2d0b123f4493082eb09e501d61088aa114ca0b543b0858d00e900c620f803080231a1c00840318002192432b85e300622464601810f064e02743db8c670d0e026204ec10f013a319c05480fd11c102a60098c6711b2307c19787d119921d0c5888aa1153e29946eb8a0319fe22347d792511d1a12c40fe8205063a08c41bc8b5f087602a449483f503d22f12087c5bd0c9a004463380fd8cba021e46b8c8c8063178c32b86490002258c6638031010e1edc04e8c64810f195c2f188d919aa30043248001010e207407e88e1021e31943398bc306420e02087c8d700160a4c64540fd9802307419787d115422a7c5328cff0ebe07f404e831d0462235c077409d8d960122043cc1d065e0c9c3e892290a9622e442a893d18ca17ac61b9541021e004c5508a9f1406360c67f890d1fee18dc04e40319802178c32b864900022f8c3fb86b302320b54326801101fa3192008c7cf0bd20044043930305ca0b7c45b893d03a200c208ccbe3103a2094413808718ca013c03a810f91c203f632e809d91ae322a03acb0d090e22545508aa5153e2a9c6eb895d1b9201d407e8c1d0d96027400b8673178503f619781771bdd03ee40a822f11620bec19440ef983a154c0d08378813b1b2c00b809d17863a5c020817281831f4440e813510e248a2059c15f004d027605b80c117861a2c89040878f9e00442f4907d260501d60098ccd1bae29942fe851b05a60a2c3a189db0ec2439425f803f00ea3194871804104521084059898680eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c89486ad109a159c16e40f5864e0154999869d109a075c19c860880af1f7402a86cb0136015c24640d3864e1f7402a86cb02fe0efc05981d903ae1142059c3391796129a04dc83d0019025e43880fa80eb21c441e81fe80a3023c0288427266605ac2b7887700e901460288045063e1a82028c08f008a297c2e086a106320bfc43b830e8093023c12a8815102605ac1cc82b70ae6109c0594045811e13542b9816e806310fc035400b955e04ea002c41f0062001400782b90802000402885e30112002c08280450091002e00288d90a82002c24a40898b8a00443dd84c480a300c43ce8005001e0ae42008001080a1e8c3d284c50b8a178c04b846100a21504044809b02090226234832f0a26016c22589ef1a5a021c24140518572000436580050a2611a400082b90112041402d8abd1ba20efc19384650cee15a43438051030a02767d6829a81370a2404d40898a960c9c1df845b01a60a02018c0310bc50186109832a8063001400780310cad017e22d81d9012a0f0402f400b800a144c234805b13de574423082b90002002c07a405186821b8c515805c807f022443a82b480630ae400284690802144c2c880010d9600c404285690d2e00fc241805100921714008820b291613140278a6314da33fc70289eb1ac2041422988d90a820cbc11683550bf217ec05b809d08c21a2407982d700c1027634581d9012a050c04e862e8093001415c803f090600043658469064e1f4446c80490a8203d40828453127a207c7a988b710a2178416c82ff2362009a07ac32f0fa20c9c289805b089627bc1bc837b1a5a08c40748461063a1a2c04a962b087a1aea028c005057200fc24180310ad2021400086cb08d2100428984050d3e01442e2820b1c12298c5368d5b14f627ac1558e991e06040c6b084c509ea150414c810502a2483433284e326660a4a028c031000a1a7c20282b9007e120c2b480010d9611a4200859100a2041408c84610182150419780f301ea17e404d84c50d120aac7d58a7912121bac4fb8576813700fc00086cb02a248342a5809b03ae1b6c271806b05fe22a207ac005080a120c34b8085057210040d181ed097e026c26240c1800204643658453064e00fc22d83bf0942030407a829702610306229824b048e009c181829507ed01461938005080a120c2b482b908d21004289800100b627bc53882ab1d221314118868703621fa40c28461053657442a0403f850e0002018c00105721b2c00284690802144c1438289054e120c082805b13922924018840508ee131401f80c10b8a082c59289e71a621d7c81090e311821d1c25f80510d161892028c4c5090611843448041145a498413a82790a320bac02840c190e20014289846900b627bc15c80010fa2236411785412ba2053a01fc8710802144c40e80c1102a171414c8b2513c227f4176844b014d00c6002851308d2041402d8a71149210441988483057210040008741026e2acc2e28031007e131442084ff204a1e1c482823105361504661814f8702118209bc00508021d042898469020a016c53884832c1a2724198891b090e164400085fd103a20d401f85c504162c9417789e713c234c44fe818b211a17e42fd8137029e28641fc84d1046a3a4a0a7c51308d204142088445078e053c0d54137964a27844fe820b106a20dc02d89c9026e10e40d789d705da154418a9110807f001420087410a2611a402d8a71090658345248a2313de0cc415c859100020c9c01884c509fe40943c38855120e241411888b50ba20a6c2a08ff7198615dc074846109861a2c712803f0a610a6e19383bf179631b4098838d0942119414bc11126310a4e22d83fc851f41040cb428b8d96114c1538515004e0bfc2d6404590e20c9c3e88933116e01144ce42898d9604aa143c8d7010d004e00982a282a7004c0a9427380260d6a055c0130155093e009824e84e3004cac640e38026038a099c013026509be00989588217004c085426d802620b2133c0132471097e0098692845b004c5e8420d802609ba102c013254907ce009880a83df004c38d41038026040a073c01301cd07b600990d283d3004c1f441e7802619aa0eec0130b0506ae0098646834f004c57841a3802645120d0c0132075065e00989848323004c4d3418b8026261a0bdc013140505de0098e7682e7004c486415f80260faa0aac0131009051e00988028277004c4804137906e17b2002c41f000a1792095c08f02560c2c036412b8242023c99983fe800b107c002864882431b4441f83e4821f023c1ff802905fe1a842b984d480eb1a8426a4005883e0012004c6b90361001632b85e300ea00240028001064e043c095813718061b2c0188c67010e323432e943715422a9402d8d3b18724094229808f10aa048209bc91900e904be45a82b50bce0adca5c412b80ea001416841218d6201b495786db0ade292a087c0050002021c08740cd8bd2374475280cc821f001403a891919821e846648c03001232341448d5b19fe38140878aa1286e198432e8bc5012e319a087c0010d96323466087a11992300c09a94010e2e299402d93211aae30e425f81fd040a026c633854d09fe19740d4822110ca3774118810f02330f9c04a9332821f32341938bc5026203c41df8641050e069c2c3409b80021a1c2f48dd10a96025c066862f0b96) (ReplayFast.packedGroup 6 0x17623585c500a6120c2f980490ad21d2401185130ea614842f487db01ea1184321804b018a01744cc89ef149229c407e85410286155c27a863b0dc604dc74c414389ca136c99994290526057434d83f6826f116c07a86430fb61e2c1358129037e2bac346933315aa07aa07ec32f05e501762f987491b1229f45718f4f22d2051c19983350b1612bc29240538092008c2b4846b0da6027c06d84c50d0611843d8805314e23c0c02e4053818a1d246c48dd714fa040c0a382990abe1ab435c86cf0b26185442687cd118a3aea028c009002e192400280511806178c66a8c7b19821c5c3a980491992039c3a48be50f5e014c64685bb0ca623845508aa5153e2a9c6c48ae31a7638146e48333066a4edc6b380fd18ce496c2c381a51dc503f62dd8c8d19aa31ec38b852101ea2f1411380c51e9e1b0c8ee85250b0e12b2029c7af009233245888cd518f61c5c44a809f01b6319c3418bc5004203140208aa1154a2a9c6eb8a251a76372484b93b70442014c092819909660f1c1c384f908e608a45714051a5c2178c0288919197d014600286490012012400b80511e5e03f448c8c6500ae360401040ff88b607641e0938d159e05042518259031a2dba07ec01700120014324804901ce3cbc02887530a4203d432189191786322ca448be3295a331c06287af0e9209744708aa1154a36246eb817b1a7655ac84b833512d6162c29240f5ab9e07640d886db0dba164c18b8026809320f412182ff009219dc22986cd072a164a028c0090c92001404f805101b6039c48c8bc317c631946ea87af154a34ec07e40e780aa1f7407a93330d9e21340f540db8da6076495086810e72179c2f0859326660bfc88e40518da620f4047805128521b343584009802e192400280091982300c61c8b070bc631ec0078cd500b62a840108c670fb6104404f8119191a16ec66486530e9223840c586550f5e27840628be51ac22f1419381fd257900863d6866911c1002600b8649000a0084289859108d2101423581050662016c5248a71157a178c00484c501b6120c2f9865109fe28b416080e70ad2008c34f87491b8e054c0c582f1053a28ec2ce808d0381039e23584830be6144c234805b1492001400484c50ca2101427f863f01d2496c3718a2d14e227bc4cc84110662242448280e708c211c401586b90e7206fc0e880530602026a073c46b098a19442f9859101fe150469485770b8a1d2c26087dd1252039c04d81b30a8903fe0ec84ff0ca20f0407d85c5182a1ec405b8789208a08c40e48bcb071903ee3ee832708ca026a06dc51308d2041402d8abd14e227bc208833108d6101438b80050c62036c2b480230d3e1d2409b817301f61184062835313ce278454089fd02aa051c12f839681f71b4c0ec868111b61ce42a085931a5237341b983250b8a08c41ea8af481b711ac3698631000a11a40828009098a144c02d8a7113de26642088331080a16443a988950ff220f407d813701b61184062835313c227a44f289fd1b2e2ad40d582ed029a0a6435888150d72164c42a8d8d0c3604ec16188c10bea13242ed883902da2a140948123131e07a42958a0b01fd036e002883d080a236c06d8540826f112c02e40fb800a20f4289846900b627bc19884050d06236c2a0844b01b734a42e287dd24520f5406d40098a2610441988405013e04642418569004617cc3a481e70caa2ad4062813b00121182010c0170c9203ec09b82030e2e24645868c01197e31e46328c8b291230dca8d87ad11c22a845528a9f1b12375c4ff8df1144a381487690330e961d3492d890902861034284802104b9050e8198331161a29bc23f82c502bd04de07d80170c92178c38b800512322c346008cbf18f2522461b86bf06620464a568cc70e9225b40cb8a3b13c22a7c540903311c21ebc5f1854b103a21340aa81470d9e0a740d894d10b02142208cc7db0bd220f404d84b503a21b7419285930e7503ee2f192e1000a192404f80fb002e24645868cbf18f2319461b94ad198e1d243d68669066223845508aa5153e2a9c6eb8df11a76360c6e485f50bee1e1443582310232013c5f1950d030239ac2278bc302e606740294119813e1b4c3ee83270232076434083d50e722bd42c94119809a2f0c75d8290813f1b4c1a0809f0d9e213207dc0050c9220f404f8017123232fc63c8c65186e1eb433488e1153e33fc07d8be306ee59aa07dc7dd01a720f482790a6813f1b4c1a085650969005e00b85e280af32fc6328c8b295a1534663401f8f5e1eb45e740178c921b2c002817f010e007c00b81050a2611a40078405098a120c02d84ff13de288c5388abd00ae17143d88e990ad220f4153809f220e2ec436e9638813f20f42e2817f098a1b2c2308689213e12fc316877521362b2424b86b080af1b2c06980570a8215a451595d10dc6441c2304017800a192400f80870d9605fc38b8895013e2c3466a8c01197e31946458c372a361eb432e88e115422a9454f8dd7144a34ec67f8e99198e015c5f1804f06ee407460e8017178601042458e69213e14d43758585074a175a04fc0050c92007c043817f123233046018c67191a30e43d6865d00b63a7a00fc6cb025603d40bf804f010e115c07d86cb08a6009c18f801f002e116c42681190bce13a404f93f90c590466999806b0552076a07dc6cb0bc2)) (q (ReplayFast.packedGroup 6 0x15600086d303b20f2c34081450e71014e00086d3026a19f42f4800902361cf4021849d02890126000840b07721194021c81d165a04d201cc001043e085498182e280570f8466040238c9200362f180870cad002e1a18001800205c2002c453054e009a000c005019e236420f8005019e0e3c324802308d2002c23083ab074e17142bd8327000203ec02a87dd0832213414081d717962bbc25440018c92008c2348005001611841d3857b075617140158483080a003c28980cf080200342628001055629c4060805b0d8100062008005071e033c1938465090611a428986770002016c082845b007220fc097400189fe1e8c0008005019e29c46ee86cb04620a9c14d400d800211a40028461074e15ec1d585c5064e374434387e9001a1b2c0c2400d800a0e3c067832708ca0272005c5e30056008c2418405001e11a428986490e2e0014067838f112a010c0ec86ab159e003400584c5009e0124235805f1b4e016c082845b01fe098c251810700a6101c0138085039204ea02fc5f30ca21ec427f8a23149229c48578a2d0dda24143c4823904d212ca029c005071e033c0ec8acf0086116c07f84a3020e109c013867700c101260ec8acf0d1602541eb814b004e03642f08385109a540a005c649001a00ac0118483080a11a4289817f036211ac35c85f30092041420881190ad202143a4896d0015012607a8648801b19240ec80430056008c241800f08d2144c00280cf071e0004200868b00be041402d8a71157a0124262804f078a0aac1eb814b001a03644ce4049851a573c054843b0dc61a7c0b9402383a6192400283af037a09040218bc5000a0ebc0de82410086008a01cc45b0071010e1938005019e24a41f381d917962bbc2f087dd00021a2c1c2873f242a22d2015c0430009008e48c8bc2800b107c00240178f5a038a004c1d10bd21bfc33e873c800b192400280090092144c0078017018a14a200bc04908d2144c00280090c92041419884110172065401584c500a61ae4365846b11ae120c32890450be602fc06385e30a26041420883310b22005c011856902762ad45578a3f034206444fe808d0a91014e00480490a2611a4082805b13de003c02980a708c1014e02480050c92002423480b90056003c2f180050f8a235c0e780710dba144c234810500b627bc46c86590a82179c6e6823100a6227435886ad02ae06cca7b845900d5014e3e283ad0f3500ae289810508220cc446b8563090611ac02986b90056039a029c56311ae1b74007851300a6247c2bd81d10d1902e60248469020a001400487c50c9203b405c86cf109a207c2f140b98012012400780b908c2144c234805b13de029e46b84832ba2029a05cc049098a0024289846900b629244f7800f000a1f1432488d700e2120c23585f30ca223642a08dcd04622dfc27a90fb017218ea076c513020a016c4f7800f11ae120c46c85412ba2039e230805380a6178a024c0050012192402485e3018b01e4045c45f02c501e63e2893d0116075c03c408b8f8a24f402e8079909a22bc45885e718090176367842700a30ce425d40498bc6014403c8c8d19aa300c61c805b154229244f78411160e001400487c50c92005c6648049178a19840628c670d1e2f9446c8c1f01e6022c7258c7b0462017437186dd1fae13d45bf40c5991a335402d8a491332104458885e90ac631ec2dd80c502fa00ac160835323ba19542c586b913c21d3c3a88ae913fa03b41f8404980a200143248009002e332403c8c8d19aa300c61c805b154227bc2088b0716221f143bc804900a631ec2dd8c671d662f9446c8929183e10ec7f188e904620c740fe8d6113c227f44b6815f0e9e1d4414f835c80f3235c0044051a5c2002432480510bc501c684a86cb0d1601e431490231762036410d40518e2e0014243801711ae24645868c8b186e331c0288c7929121afc0738c6501de2f0c0388be311b23074aa0859f1dd65344ab5840f081a13242844071818a0cc434787c315422a7c5538e4d1bae07bc7028dc91ef2425c930807081df246400288d71916005c61b805118f2039c63286bf29120cc46638b0d0e2e03bc5f18eb315422a7c6c48dd703de37c467f8e05206640743a88a2d01fa142426488d90c2e307405f8ff71b9a0fe407c8237078d03f68dc8ea70992095a077cc65186e0cc40028017198e322c58687c50ea6098446c83e7183a550420388e901fa27bc52480ef1fee28b411880f9063a07f453789e113fa25b43a7875102c903f61988dd713fe07bc0998a6f02be105c16287c081cf17a40298bc311b23074aa091ea80a717a4ae781b10dba1b3c2c9893d0a19014664580050f8a42542b186cb18ca19740288bc300a61a3c5f188d9091a30740eb95d1067227d44ee805d0dc61b747eb893d004e13d4322405d8d96425424681d706720c9c3e281830d621ab4252815704fa30b2029c00500a22f0c6458a9f19fe574446c8c1c80a31b2c2b187c503b2441c03c86f717620ce436e90230a2e07d45bf40498d961f1488380790499005e3e281c5107a102477f90228013178c00b805108d6101400784690012192400280490ad2008c34f80e70e92171402984830be60174262804f09fe194411587b11dea29c453b81ed0dc629f44ee832f020618fc2a0829901d20a4c07f8425266611c42c985e70e69) (ReplayFast.packedGroup 6 0x4d3c06e843f26160dc4153862d260a075c21a801905760c14905402d800201a440a83992bca53c406e802d00fd03fe0008871010224ca07ec8d70041032e2e880ca81cf107c07340fb8dbe0002077c0010d621ab4a3a81570ade10aa034c0690da206d2073c657083e039c2f140ed9cf60002075c5930dba0e22073c02111a2000415c80210022008c048868511ae246461c8c8d0b762f1460f80e7196e024e00087cf1cf62bac03586cf0125039e000833708ee33242ea874317ca099c1e48dd1064e10ec898893c812700043e78e7b15d601ac0eb88d70022033c19c893d004e0c7c04940e38f9e24f440f8f3321460c7c192806b004e168426e40cf83a2043204dc0011ba20fcc6fb401180020044040854a80472364010c41f0bc6195c00080cf19aa30dc65f802300f62f8c06c8c790c92026c60e8377111227dc6638aa902320084632409b8002008c06780d90c9231e465f840b0162019c46d8c650312080c64594890135036601280d8819f195c000891918722c44660802300f62f943d780cf183e0cdc06c8c7b0c92038c64685bb0ca6238455081e315c6319c08c8cc881c72f9411d83370f5e22545888487013e319c02780210cd22a9454f895d144a34ec67f8d291c96111c22480e901ca2f14071858881cb00040ec83cb0d020522071c28301d6010416484f305fa16dc2d7853481b319240318456819f000448c80231982009463d864911b602c42058067191a16ec63394f90312026e01086cd153e491c32c4025817e009404d40c7800215d408b40c1857e1a9a058c0670161011e06080b9109a031c00084e909c21dac02340c780021b2c3ba862d030e01fc2f3856b2269030600086cb03ae10bc06e81930c5a497c2b840b9873a0002033c0010772019c0eb86cf18420ce45e540b1800201ec058804b01721f6c205884d031212d423e86cd09ca0c7c07285a50b86224a05fc00108160ee47ec86cb109a06242748a9d0b4a0b8431640a38002028c0c440b980020ee43ed86e102c2429c575806b09b64d3c3c940b180020ee43ed8474813700041dc8fd9109a062427486d12782196a00fc01f18ba1f0c5ed40098002002403582250eae13ac91394f080131f6c004809a81531ac42ba815a814f000410e925f232a51d435840a380d245442b792fa812b0004034856f2aea4bec3508019153a38f43564073800239ec0354063800219d45188a5300d206242168225109a0c9465c82e703f253c408a818718e2188c7108c230e710096000802507723f6442681890da219e2023c07f29e1009600083cb0cf60d92011c5e30002008c0128cbf186e335465a8c8b0e821e840238c1d124233343248059178616a40489489002e319202cc66123525742023c001004a32d465f87a10e82008c6458cd5186e0ee40238c7929121afc4708aa1154a2a7c53e817b1a76360c702826d067e192432b840b00b2000465f8c8b0e82583458683f9088a001c51983f50d7e5224039814500c602348404073a95a331c2ce829f03b9018e3a0960d161a06c45e19261070e21b4a3582f702e62f8c13986e30a96331c894899c80b314044b58905215d011e0008025196a32fc3d080231916335432486570b522f0c33088e1154a34ec00083b91fb21b2c02980570d0e028403b862900d24152012c0010046192432b8919125a33045888c8d187232dc3a087a1004a307c0238bc50b5202442dd801718cd011e19b866101e623845508aa5153e05ec69d8cff1c0a17ec2fc8d2d1c960bd4224823d016211043c18fd710c6018a012c001123232dc66087a10e8230e40118c8d125e195c32483b9081602542dd8c7b0ca623845508a9f14ca36246d3928d02f609b4af184c701c2009435c91b900021ae42c98145058604d4051813a804b1e8432988e1153e1d041368b11098e07a44d48965154205ec19f83f91c0a2a9469d8d67099a2994af18aa71b92369c6c4848703622f140128073013a016482688370826071c023813b0c2204a204ec1af0d8a08ca012c4cd098e194c07883c7222e2ba44ca80c3008e413401240958002246465b8cc10f42008c64686570c9216a45e2866111c22a9c6e48a9f1c0a2a9469d8aa114ca1d0449786cb00a604d46648faf1aae12fc3168625016e1a1c63384ff035208846ee82f703ca03c40918641033a161a046c6e30cb101de000868703e1018634385b080a7000436582a717960ee47ec899d18420004368856f08622bb2011c02311b619242f1865700a632fc61b8cb518f20184038c001286e00843368c6501222f0a030c00b183a0cdc65a8cbf0e8231e466a8b0d15422a7c532817b19fe37341bb823d17c611344d9806118ca2b5c72a82cf25a1018600083c90da60d042a5805f854a164a029c5e311b6008c48c8cc118f632dc029805b800250dc010866d18ce02445e240538016246461c88db183e0cdc65b8cc10f421d04588802318f6195c2f1864915422a7c532817b19fe016c7f18d29047a2f9422689b300a6319c72a8d59106e4b42029ccb70e8230e460f8337154205ec004805320ca374202dcaa51a76289465b8cc10e8231ec55081a7066e05ec53287a11622225421d8449088e014c63380e103863b9cb2b807680a7000465b874115422994af18da70da62c44318805306821ae42c9813b0586593420a847b17c9))) (q (q (ReplayFast.packedGroup 6 0x18400a83cb08460244027864903b204fca0f84a308be0f4c06040918002008400a8091077a1922032c0010846043a030c0010042108c1e58d9f0571008620f80210cad00ce000818900ca5322010c5e30066018407b8020806700040708061006600841c787d1064e192407f810d009a12e445b88b9127a017c04085a303a211c4891410d8002026c2a58dd100224d3c2d18101819e24f207fc001064e1f4400185a91252367c9a785e71ea64b3c49e81bb0cb103e6000859b0b32196a05ac0b5000103de5a2891917c60e8460e40e7983a0e8c5e140e191ae00ca068c00104920ec205ec4df1dc1018646c803280af2f8c1da8bc28067178c010838f006630dc66a80bd17860ed41d18be3183a018432480af11b60004a448c8b18f20c9c232840b178631943398cbf00f632d43a087a1161a019c0598cc7295a015c068935303da29c441386e3067e0cf46c486590d7208ca059c677133a22d2057c00101061b542d888db064e11940598729015e3c1c01385670d5902be0888ea925c602bc1ee86a680c300040198cbf004202f45e183b517c601ec65a87a1074630741938cd5186e2c341c7864908ca152c6e8881d10aa19dc663806118f219b446d8c8b291203463a080cd0dd61bb40638a711bc20db4118813103fa0a3c6ab833f067a298c53d8272818f299469980c6819b1d0477a85030a02031c5248a71157a18f41b68f2902e5031e5328a7d02f61d740a3833f067a0dfa030c061000102f6000803319aa30dc65f8021071e031c63287ad017a30741d0833717c601ec65a87410c9216a407380a319165224a8d8177120a07b205ec021071e02f2063c001012202f60248648806700cc01080bd01ed030600085a9063e0c941ba859301ae26f432c40bd80661924010838f0092034204ec0010092019c18f832506ea164c035868d019e126c01385670d4e51d41b1407780021b2c34380770c4a18a427190548093000420581d9159e0dd439d86cd0b264d3c192813e806700cc01080490179017e000934f2c9e37dc8b0830d184501260008033018e1924010838f012216a44948d9f040610bc9a786cd0bce196437186dd090a51bc4ce8919198230e460f8c8d18ce16ec1388cc88067000403d8649064e01240638021071e03e448c8cc1191a32dc5e287410f42198401985bb18f6017c63380e10a7a4a3408e8a4928d1017e0008021071e19242a5805f000219240638919064e00841c784651ba219dc66488550a9601ec0248cc1191a32dc0198c7b0b7603e45e286610f421d0461c8b11016601fc2be85a10b2e027453880cd0e521ab204ecd8914fa4a340bd8155098e0cfc19e829d07de0272019c0010f421d04010838f01f20c9c232840b0d9616c4019808301661ca463384ff01fe298c6ad878310aa22d42d08597018218b207fc021071e1e849908d57097e07f43168131057e092c15e86a681fb1d045508aa514ca34ec6ab85b90f0d01fe033807e81f3000419381d91b3e02cc366934e818f008406388db01ef24645a240d1923203265f283b51789028e000868103b224a46cf80a3037612149a785e70e3a448a063c8db0c9200841c786d3014602f648c84ee814700041c88d9e80ff1e3c0004059800220f4051842f16ee0d8c06380d08067000404186d1064e1fa4271862d0c4a01641af80330262150c123807f0ad612f202cc00101061b44271862d025a15ac218403b8fb63d5a011c5df10ea22ca010c41f007630dc01086570bc6335432480fd01fe032405e8cc70046307419b8c65020e2f8c3e1804f0f8a03b4645865d161a011c2c9948911c201645508a9f178627fc0f7813319fe381406b8ff7145a101c07c83da819300040058c8b18ca19745868cb50f6e23845508a9f1b1233fc46c8c1d066e01647fb8bc301ee16a463c94890a7e05ec7538617093205e406440ff800219242f18657004203fc01a809281ff000401d80fd0cae178c3248021002252246458cd5186e236460e954101220cdc5e1826708ee258a073c0010cd219cc63c85a9178500ee010803b11a2178a01dc171004200ec08380e701fe234448c864917ca319c63d8eb30cd22a7c70280010f8a2344083804f01da164c46c88d7191a16ec075884d085e075c06b868d0dc62b6a075c7c50ede53dc3e2876f01da040436e81d101d61c3c035410780021f1437240ff8042039c01d8047800242549a787c501da01ac06e925f008e10fc1b186290796235c24840bd8f8a03b443881c52052429c7808eff11ae33cc3cd403b883e195c01d85e280df000418986890d96570201dc03b01ce02f448c8cb718f6319c07087b7283601ba06bc001079604fc0ec831f064a0ce42518027036e1b740a0865901ae4912065c0e11f5d02f6000803b01ce008407e80bd01960be44708aa1154e29946e489190c92319c6468adf1f5e16a436584bf178a18b402080b7024a03cc46c8c1e8197000401087d1064e020432488b9137a06b205ec001062616a4344403b883e195c13f841f01ce008407e8019017a00ec4ce80ff08e2192448c81d70d9e1cfc6338be501c2032c5e240ffa616000201dc00101fa039c0108019040602f417c88e115423624438841f102620542b795e5269e0d9c05b891901c200ea05ec021123202f2034c87112650066000887101fe00b441f899d1082) (ReplayFast.packedGroup 6 0x16c0308031002a2f0c63c866d01ce238454f8e050bc6307463c80151786235c01e8c8b282201f2030c6570bc600540178bc300b631e4336803101ce23845528d3b19aa0034010814d00c25432018c05b0062178a02dc5e3001a016c32b8063804205340918563002a1f1484a80ed00d6235c06e82af026e1db4315862d0dae124202dc5e3005e335400686130cae018c00e402f801a24642f186570c9200bc660803d818a0082017c919002a003401085e3029a032432b864900e2016c4708aa71b922a7c67f8aa51a7625745f28bc5162224c449680050062332460f8749276e08ec75b94c710c600f404f8c670082162413b84f921a20b244ec84f3005e066c132403d953e381467f8c7b162232342dd803c80e300840a68be5002a2f140bf804702fe319c05f8cc100c611b2037c7c5036a20f404b40578da215ac3564051821e1f740db8169109a03740b5403d831e02aa018c021024600542e98194804b023c032938308ad00760128456802f045c316400d883e00342f14005800a0494018400d8cae014401e86490e2e005c4b18cc7002a2f0c0068c790cda32d446c80f9183a039c5f188e115422a9c53281a71b923a0426988d71b1200545e18c790cda2c346459489026608cc284817501860072028c0990cad00f60068657007a005c65f86570132331c66a94ad0c92003463c8cb5002a039c0388aa1154a299469d836d2a1a08c40868327026207f41598d57103a152a01ec0210246029422d81ae8063023c08f8004801b05c413f8015002e2f0c00688d71916198420f8cd5004232d409180a111b22f8c02b8c1d042203cc5538dc90c261b2c008845318ca010409381bf00a1003620f85e3002e00c420f8cd5295a008465f8cb5002a2f0c5868613001a322c330803f17c6015c01c8211007a307201fc1230d9600a40b381af07ee0a5417f4031883e0084018803f01c204ac0918113008a10fc3528706802f107c0788919196e192432b85e3002e0054010806f0d0a03e40258be5019208445508a650196022c07140f98042048c00a87d10352043419390a3047e52340dc817d10f63d4a037c91901e2332401085e3024600545e28cb70c92195c00b801111ae02840378c6711b232345f280c911c2010460f80f30ce22a9c0fe8dc907be04da078c0210c92195c00b887104260012014c02906ea1ac2052c01500424e0c149814128ea57940974083824604340b38083014a1b440d9812d0c4215ac2d284bd048a1ab412880f8807f0084070803e81770b6c17f40a18042048c04081a8802f107c32b801701fa04d40508121280200540258f43125e24643248be5196e33045e280c9199208443388aa1154a2a7c55382090402299469d8e051b921d7406593b7097e131c09c85bb191a359c07891170b0e02ec8ee41398cfa236c2aa84f50a39048648c805b802a016a050c5e30142008407e9401026a005c00a80391faa23845508aa514ca34ec09c875d097e24643248be519822f1404386cb08da189434383fa8143178c3268021002a192404386cb03161a2490680a103560dd4156845d032d03f607e8656822700e422b40fd8bc602660108123022601141ba864880b70ba463d403f8242023c0ab840307fe57940b2838302c500c6090808f02ae00a42018511056200c201cc123052657940c84017883e178c01c80150042048c08687810132190c01f94011232195c0a181af0b7632dc5888cc1178a32346648327037e116c60f84ef01e6016c00b8a9f154e02ac6338cff1c0a37240c787e9024e08c47964099804200e43c0810d0246005401f81351232195c32481af196e33045e2832708b619b427788e1154203f453284f5019619f404c403f821a008409181130cae19240a183270372075c4ce803e8227117415b81968073107c2f180390226107c22b4113804204340898123002a116c9c18ea9161609ec2504039883e00842f18649021a044c0a78038814b061405240398cea00e2070c021002a03840b68121011e055c041806b07fe037421f81e0822f1b4421f816b022e01aa000c4d9000106de7008000828b0514000412d825a00020cfc19f000106d66fe80008367172400041af8bde00020d6c4b9000106ae0f88000814b029400041a9835a00020d2c207000106865068000833b102c00041998b5200020b3c167000106260c48000832f47040004195a45600020c9c7e3000101ee03d8000827f04fc0004035806a0002089c11300010646a1c800082c30584000418d83aa00020c5ca310001061e55880008103020400040ad815a0002041c0830001061633380008007000c000417d885600020bcc2a5000105de44b800082df517c000416dac2e00020b5d1cf0001059630f800082c70d84000415fa69e00020adcce50001055e910800082a3454c000414f9fb200020a6cf550001052e6c580008293260c00041439bee00020a0c3b9000104f6217800081bb0374000413b99ea0002005c00b041d04de1b38000825f0da4000412986c60002092c4290001048e2118000823b10b40004117844a000208ac2190001044610e8000821f088c000410d8792000207bc3cb0001005620f8014800b164c000808f0009005600a85e281c30004b0b808f0b26001603680050ade04f2048c6d30d5901860328456802b107c32b80010042)) (q (ReplayFast.packedGroup 6 0x17a003c41f0bc6107c00340098002000c40e867f10e200b2003c1990c91000e20f85e30002001c241801708d617cc0048003001e01ec091801d0ad2184c0058541003e1314027803708c2030409f401f82461f6c07a8050803b00240918024802f001c001801d0bc500262f18001020a001c2418003001e101403d85c5002e15a434f8749001211ac2f98613003e150406a824f089608ec106826f0dc60e7c3d883ed08c1007e0008007090611ac2f9800300f6171420281410092019c058819d08c2062426286cd0f62023490b40178002000c03d85c5020a001c241800f080a002400b88550cee184c08c801f0dba1314069854101aa1ec427f88a108960e6c32c838f0289005e0048003107a001c40984570ade050402c803302b5002606c8002800f178c0008003001e101403d85c5000e184c04f84c50f620024032800b01b615a4042869f0a82118404587491e0608ec1cf8041006229c453c884d14fa25840aa814704ea0a642af81fd0f9a008a004c001080a000c03d85c5001e184c04f84c50f62013c003810511b6150406a823b089600242b4869f1e0634fc53c839f13ee118495d80e901c9002604f86d3107a015404a815f00121b3c05380a90121001e0438648800700043488001001a005420284010e82003c324801708d6000c0028569010a1a7c0058541004217143d28f0314e234ec5328a7d034e2b049f98ee7028e055410084c70532001c0cb8a3308764ed40b940218002001434f80850ad2048c2358401080a0434193814307ce06bca4681d705fe0dd40108483250a13143f4854b1c5208fc35686cd02f90086000800d080a10043a08021098a037c02687a31dce298c6ad8a7b1d22051c118855f02de008e2c98090804304342a580210681002e091814127060124a3a81288007000400b846b0c9210142008741001e0414011854101aa112c00185c50f4a08ec00584830be605ec137820d14e21a7c1c7839f0f0e051423084ff03621312005c001080a08ec20087a5089611ac0058569010a1a7c7818d3f14e20e3c1cf8a6508c20f4408484c48017000420087a508961d0402a846104ca27cc69d8eb710aa002c26280df0d062d22005c5e9023657c42c940038002003c08280230a82112c06a801708d61014200874104c2000c2b480850d3e00ac24181e70be629fc55f810b02a608140a38a63053a0a8414f86eb0b3a26d4508800b1f461d8a015c001001a005400780030d3e02142b4810d004603542a0801708d6192420284010e82028c369802b098a037c02687a3250206b40d18ee709fa13e42fb8a631ab629ec7488a0b028e08c41fa816f145e164c2b0912920d900ae3698dd106821b3402f40038002043401180d50a82005c2358649080a10043a0800f028a00ac24185f30006118432180cf01e619dc0f98dd109fe1312001c001001a000c94784c4805704340a280a30da61ac412d80ef057e057c0944023802a00040068105002e11ac324840508021d0400781410092007c2b480850d3e008c2e287a511b6120c32185f3019a1bb437580c714e22af4a358e9112d616740c08a11067e079c0d18a7f276a352a011c00102820124235840111b6120c94284c50a96008c03f859700563c1c754806c80570dd435640238a960504010c1790b25007e0a08049033a019c0a288db019e0274059401780021924200800f080a066404384610906005c002803f0ad2021434f85c500721e942a0823b1e0629c453c8a7d13ee040c19182990876065a00bc0010c92021c00784570002003408280870906066423086cb080210140a0819d015e01dc18385c5098a38b402080530ad2021434f82ab250629c453b8d3b14fa35ac0818d4b053e072c7d18a111582167200ac0010b210036289800180420054006879d002e000400f8ccd0d8e1efc3de8be318ca0544087814b0076168402d816a803f107c2f1801711a2007c01e8648803f008400b88d10246000400686b3005601740224001802e234432b841f0bc60084030801700ea048c031800d0f3a00040c380ed122a05741fb884d017a01ca000c071003e0184575802102ae01a40318023002a0002038c00d0f3a018400b80ed15d601ac03180150046012c01088d7007a05742b680bb0275007e0308023002e008403a801e80c701840118017001a1e7400a80210ac614e484a802f02ae04a4034806307c501a646c801680c3107c011800d12321aba011c41f0046195a02dc15709b6016c427823e80b700840878017015a052c2d0816b034200343ce8217031900ee010810f002e02b40a585a102d600542b1804d033d008e00b88d10042008c20f85e300760184022c10d00b600540868021002e01349d680d111b2048c032808f00d2011409d8403133a193c4078fbd03f612f405a40618042048c00b805d8136192202dc021024600540a481f7025100ee2f1802b8142005e20f8016804705342f1401f801a1e7400a802102c220f4575803b23561dc4194815700d6044401181590326009c1ff846f07c5005e2f18017001a00ac010814d003e0df43248021024600343ce801500a3022c018884d01f600ec0f583f7005100c60eb805c802f05c4015800d0f3a0084028801f09ce005c017c0dd017100ae20f802f123200ac006402f801a32d43d08cbe801b107c32b800d005e) (q (ReplayFast.packedGroup 4 0x27cc24c8a651b12289451a96550b55004600380030fa2043419381ad02ee22dc2c98100801700040048461000e11ac00e84830be60ae400b8541083e003c00184770d2e002c2e2804b073e038c045810501aa112c133400b8572000c23b8009003a001c04d8dd10a96047449e8e3f019d00260068001003a120c15c80170802001c00180f701fe171400484c5009e1eec060813f024604f40af80d50bce1b3432c86dd008602cc34b8012801303dc2f495cf03621c741ba4007800e000c3e280ed00224c0c004909500d600bc00b800b03060692008c0090d45002e004800300de001a004c003000e158c0234007883e178c00680010c92000c00884c50012001c23084010516235c365801b11b2002c34b84530a821714044893d00620e7c0208019003e07f4af28115050a065c035831105fe179c7a985670db61e442e7401f88a600c4001814904a61b6c19c86ad0926159c2a740198d96114c018812300520fdc14a82ff004e0ff4a0f82a900d6015c39481b28017020404140098bc6000400585c50c920414007800708c2100400180110112131402080170a820354225839f003a120c34480f31a5a0eec4f780090d96006405b8a650ad218b425f8fa6803b235c001401791b2000a005c6490bc6000c3e8832711b2020491488b90bce) (ReplayFast.packedGroup 3 0x41f0cae107c2f1800311a2000400780010012005c2a0800708d6007424185f30572000c00281070b8a1f1407685930016013c075884d027a075c06b868d08c2033c3718ab900f20412005c2b9000a000c01a80928013000400e8483000a001c23580030d0a194401a84c4800b107c2f18001001a005420f800f0802001c2358003112a005c2a082b90e2e0074241800908c21a14079800b098a037c02680110b8a1eec00c8005003615a434b81cd07a2004c3618a6314d638146b584f707b216aa00cc001002a0034003846b0a820e7c02081df0f7617cc44a810501aa112cae8826713de))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h45 h58 h59 h64 h122 h123 h126
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3593,Z849,Z849⟩,⟨(R Z1478 u125 125),(R Z4061 u126 126),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2119⟩,⟨⟨(R u71 Z309 71),Z2841,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3806,Z986,Z986⟩,⟨Z1584,Z4125,Z1584,Z1584⟩,Z2256⟩,⟨⟨Z501,(R Z3183 u58 58),Z501,Z501⟩,⟨(R u71 Z1146 71),Z3928,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2416⟩,⟨⟨(R u70 Z664 70),Z3388,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),(R Z3997 u45 45),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1914 6),Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2755,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3652,Z884,Z884⟩,⟨Z1505,Z4077,Z1505,Z1505⟩,Z2158⟩,⟨⟨(R u1 Z373 1),Z2891,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z3859,Z1022,Z1022⟩,⟨(R Z1635 u128 128),Z4141,(R Z1635 u128 128),(R Z1635 u128 128)⟩,Z2273⟩,⟨⟨Z549,(R u64 Z3269 64),Z549,Z549⟩,⟨Z1200,Z3948,Z1200,Z1200⟩,Z1799,Z2462⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1384,Z4013,Z1384,Z1384⟩,(R u70 Z1950 70),Z2649⟩⟩,⟨⟨⟨Z161,Z2783,Z161,Z161⟩,⟨Z919,Z3712,Z919,Z919⟩,⟨Z1539,(R Z4093 u45 45),Z1539,Z1539⟩,(R Z2195 u59 59)⟩,⟨⟨Z433,(R u57 Z2926 57),Z433,Z433⟩,⟨(R Z1056 u69 69),Z3884,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1695,Z4157,Z1695,Z1695⟩,Z2345⟩,⟨⟨Z574,(R u64 Z3288 64),Z574,Z574⟩,⟨Z1237,Z3964,Z1237,Z1237⟩,Z1833,(R u57 Z2490 57)⟩,⟨⟨Z751,Z3500,Z751,Z751⟩,⟨Z1407,Z4029,Z1407,Z1407⟩,(R u71 Z1994 71),Z2666⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2817,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3763,Z951,Z951⟩,⟨Z1564,Z4109,Z1564,Z1564⟩,Z2233⟩,⟨⟨Z469,(R (R Z3076 u58 58) u59 59),Z469,Z469⟩,⟨(R u70 Z1100 70),Z3911,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R Z2381 u126 126)⟩,⟨⟨Z619,Z3339,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z3981,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R (R Z1874 u5 5) u45 45),(R Z2565 u58 58)⟩,⟨⟨Z790,Z3563,Z790,Z790⟩,⟨Z1425,Z4045,Z1425,Z1425⟩,Z2045,Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3609,Z858,Z858⟩,⟨Z1482,Z4065,Z1482,Z1482⟩,Z2126⟩,⟨⟨(R u71 Z313 71),Z2847,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z994,Z3823,Z994,Z994⟩,⟨Z1589,Z4129,Z1589,Z1589⟩,Z2261⟩,⟨⟨Z507,(R u64 Z3221 64),Z507,Z507⟩,⟨(R u71 Z1153 71),Z3933,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2421⟩,⟨⟨(R u70 Z673 70),Z3412,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u123 Z1366 123),Z4001,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u6 Z1921 6),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2761,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3660,Z894,Z894⟩,⟨Z1512,(R Z4081 u45 45),Z1512,Z1512⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u1 Z383 1),Z2898,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z3864,Z1032,Z1032⟩,⟨(R Z1639 u128 128),(R Z4145 u126 126),(R Z1639 u128 128),(R Z1639 u128 128)⟩,Z2311⟩,⟨⟨Z553,(R u64 Z3273 64),Z553,Z553⟩,⟨Z1210,Z3952,Z1210,Z1210⟩,Z1813,Z2468⟩,⟨⟨(R u71 Z714 71),Z3469,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1388,Z4017,Z1388,Z1388⟩,(R u7 Z1962 7),Z2653⟩⟩,⟨⟨⟨Z187,Z2792,Z187,Z187⟩,⟨Z928,Z3718,Z928,Z928⟩,⟨Z1546,Z4097,Z1546,Z1546⟩,(R u123 Z2216 123)⟩,⟨⟨Z442,(R u123 (R u121 Z3026 121) 123),Z442,Z442⟩,⟨(R u6 Z1069 6),Z3898,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1704,Z4161,Z1704,Z1704⟩,(R Z2353 u45 45)⟩,⟨⟨Z578,Z3319,Z578,Z578⟩,⟨Z1272,Z3968,Z1272,Z1272⟩,Z1838,(R u57 Z2499 57)⟩,⟨⟨Z768,Z3509,Z768,Z768⟩,⟨Z1412,Z4033,Z1412,Z1412⟩,(R u71 Z2002 71),Z2676⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2821,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z959,Z3780,Z959,Z959⟩,⟨Z1569,Z4113,Z1569,Z1569⟩,Z2237⟩,⟨⟨Z474,Z3098,Z474,Z474⟩,⟨Z1110,Z3916,Z1110,Z1110⟩,Z1736,Z2389⟩,⟨⟨(R Z628 u69 69),Z3353,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z3985,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1881,Z2580⟩,⟨⟨(R u1 Z802 1),Z3569,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1439,Z4049,Z1439,Z1439⟩,Z2054,Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3620,Z868,Z868⟩,⟨Z1488,Z4069,Z1488,Z1488⟩,Z2135⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2857,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3833,Z1000,Z1000⟩,⟨Z1618,(R Z4133 u45 45),Z1618,Z1618⟩,Z2265⟩,⟨⟨Z522,(R u123 Z3255 123),Z522,Z522⟩,⟨Z1163,Z3937,Z1163,Z1163⟩,Z1783,Z2432⟩,⟨⟨(R u70 Z679 70),Z3424,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,Z4005,Z1376,Z1376⟩,(R u70 Z1935 70),(R u123 Z2628 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2766,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3668,Z898,Z898⟩,⟨(R Z1529 u126 126),Z4085,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2170⟩,⟨⟨(R u65 Z399 65),(R Z2907 u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z3874,Z1039,Z1039⟩,⟨(R u1 Z1649 1),Z4149,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z560,(R u64 Z3277 64),Z560,Z560⟩,⟨(R u57 Z1223 57),Z3956,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1822,Z2476⟩,⟨⟨(R u71 Z723 71),Z3479,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1393,Z4021,Z1393,Z1393⟩,(R u7 Z1971 7),Z2657⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2804 u126 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3724,Z935,Z935⟩,⟨Z1552,Z4101,Z1552,Z1552⟩,Z2225⟩,⟨⟨Z453,(R u123 (R u121 Z3036 121) 123),Z453,Z453⟩,⟨(R u6 Z1077 6),Z3903,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1715,(R Z4165 u126 126),Z1715,Z1715⟩,Z2360⟩,⟨⟨Z586,Z3324,Z586,Z586⟩,⟨(R Z1291 u58 58),Z3973,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1843,(R u57 Z2506 57)⟩,⟨⟨Z775,Z3521,Z775,Z775⟩,⟨Z1416,Z4037,Z1416,Z1416⟩,Z2011,Z2680⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2833,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z973,Z3786,Z973,Z973⟩,⟨Z1573,Z4117,Z1573,Z1573⟩,Z2242⟩,⟨⟨Z481,(R u57 Z3112 57),Z481,Z481⟩,⟨(R u7 Z1122 7),Z3920,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R Z2406 u45 45)⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1330,Z3989,Z1330,Z1330⟩,Z1889,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3575,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1453,Z4053,Z1453,Z1453⟩,Z2063,Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2751 u113 113) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3633,Z876,Z876⟩,⟨Z1494,Z4073,Z1494,Z1494⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u64 Z2870 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3840,Z1004,Z1004⟩,⟨Z1625,(R Z4137 u45 45),Z1625,Z1625⟩,Z2269⟩,⟨⟨Z527,(R u64 Z3265 64),Z527,Z527⟩,⟨Z1193,Z3943,Z1193,Z1193⟩,Z1795,(R u64 Z2438 64)⟩,⟨⟨(R u7 Z691 7),Z3433,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1380,Z4009,Z1380,Z1380⟩,(R u70 Z1944 70),(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3696,Z905,Z905⟩,⟨(R Z1533 u126 126),Z4089,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2185⟩,⟨⟨Z424,(R Z2911 u128 128),Z424,Z424⟩,⟨Z1048,Z3880,Z1048,Z1048⟩,⟨(R u65 Z1673 65),Z4153,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2329⟩,⟨⟨Z567,(R u64 Z3281 64),Z567,Z567⟩,⟨(R u57 Z1231 57),Z3960,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3493,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z4025,Z1402,Z1402⟩,(R u7 Z1978 7),Z2662⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2808,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3756,Z947,Z947⟩,⟨Z1559,Z4105,Z1559,Z1559⟩,Z2229⟩,⟨⟨Z460,(R u123 (R u121 Z3040 121) 123),Z460,Z460⟩,⟨(R u70 Z1093 70),Z3907,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,(R Z2376 u126 126)⟩,⟨⟨Z612,Z3331,Z612,Z612⟩,⟨(R Z1295 u58 58),Z3977,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1849,Z2557⟩,⟨⟨Z784,Z3547,Z784,Z784⟩,⟨Z1420,Z4041,Z1420,Z1420⟩,Z2038,Z2684⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2837,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z977,Z3792,Z977,Z977⟩,⟨Z1579,(R Z4121 u126 126),Z1579,Z1579⟩,Z2252⟩,⟨⟨Z493,(R u64 Z3172 64),Z493,Z493⟩,⟨(R u7 Z1130 7),Z3924,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2412⟩,⟨⟨(R u6 Z651 6),Z3382,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1344 u59 59),Z3993,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1901 u69 69),Z2594⟩,⟨⟨(R u65 Z830 65),Z3581,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4057,Z1462,Z1462⟩,(R u57 Z2078 57),Z2700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3596,Z850,Z850⟩,⟨(R (R Z1479 u89 89) u125 125),Z4062,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2121⟩,⟨⟨(R u71 Z310 71),Z2844,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z3809,Z987,Z987⟩,⟨Z1585,Z4126,Z1585,Z1585⟩,Z2257⟩,⟨⟨Z503,Z3211,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3930,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2418⟩,⟨⟨(R u70 Z667 70),Z3390,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1355 123),(R Z3998 u45 45),(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1915 6),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2758,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3653,Z886,Z886⟩,⟨Z1508,Z4078,Z1508,Z1508⟩,Z2161⟩,⟨⟨(R u1 Z376 1),Z2892,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z3861,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R Z1636 u128 128),Z4142,(R Z1636 u128 128),(R Z1636 u128 128)⟩,Z2274⟩,⟨⟨Z550,(R u64 Z3270 64),Z550,Z550⟩,⟨Z1202,Z3949,Z1202,Z1202⟩,Z1801,Z2463⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1385,Z4014,Z1385,Z1385⟩,(R u70 Z1951 70),Z2650⟩⟩,⟨⟨⟨Z162,Z2785,Z162,Z162⟩,⟨Z921,Z3713,Z921,Z921⟩,⟨Z1540,Z4094,Z1540,Z1540⟩,(R Z2196 u59 59)⟩,⟨⟨Z434,(R u57 Z2927 57),Z434,Z434⟩,⟨Z1057,Z3887,Z1057,Z1057⟩,⟨Z1696,Z4158,Z1696,Z1696⟩,Z2346⟩,⟨⟨Z575,(R u64 Z3289 64),Z575,Z575⟩,⟨Z1269,Z3965,Z1269,Z1269⟩,Z1834,(R u57 Z2493 57)⟩,⟨⟨Z758,Z3501,Z758,Z758⟩,⟨Z1408,(R Z4030 u126 126),Z1408,Z1408⟩,(R u71 Z1997 71),Z2667⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2818,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z953,Z3775,Z953,Z953⟩,⟨Z1565,Z4110,Z1565,Z1565⟩,Z2234⟩,⟨⟨Z471,(R u123 Z3086 123),Z471,Z471⟩,⟨(R u70 Z1102 70),Z3912,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,Z2382⟩,⟨⟨Z622,Z3341,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z3982,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R (R Z1876 u5 5) u45 45),(R Z2566 u58 58)⟩,⟨⟨Z792,Z3564,Z792,Z792⟩,⟨Z1426,(R Z4046 u126 126),Z1426,Z1426⟩,Z2048,Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3610,Z860,Z860⟩,⟨Z1485,Z4066,Z1485,Z1485⟩,Z2128⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2853,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z996,Z3824,Z996,Z996⟩,⟨Z1595,(R Z4130 u126 126),Z1595,Z1595⟩,Z2262⟩,⟨⟨Z510,Z3231,Z510,Z510⟩,⟨(R u71 Z1155 71),Z3934,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,Z2422⟩,⟨⟨(R u70 Z674 70),Z3413,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u123 Z1368 123),Z4002,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u6 Z1923 6),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2762,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3661,Z895,Z895⟩,⟨Z1513,Z4082,Z1513,Z1513⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z386 1),Z2901,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3866,Z1034,Z1034⟩,⟨Z1640,Z4146,Z1640,Z1640⟩,Z2317⟩,⟨⟨Z554,(R u64 Z3274 64),Z554,Z554⟩,⟨Z1212,Z3953,Z1212,Z1212⟩,Z1815,Z2470⟩,⟨⟨(R u71 Z717 71),Z3470,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4018,Z1389,Z1389⟩,(R u7 Z1965 7),Z2654⟩⟩,⟨⟨⟨Z188,(R Z2800 u126 126),Z188,Z188⟩,⟨Z929,Z3719,Z929,Z929⟩,⟨Z1547,Z4098,Z1547,Z1547⟩,(R Z2218 u105 105)⟩,⟨⟨Z443,(R u123 (R u121 Z3027 121) 123),Z443,Z443⟩,⟨(R u6 Z1071 6),Z3900,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1705,Z4162,Z1705,Z1705⟩,Z2356⟩,⟨⟨Z579,Z3320,Z579,Z579⟩,⟨Z1275,Z3970,Z1275,Z1275⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨Z769,Z3512,Z769,Z769⟩,⟨Z1413,Z4034,Z1413,Z1413⟩,(R u71 Z2003 71),Z2677⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z961,Z3782,Z961,Z961⟩,⟨Z1570,(R Z4114 u45 45),Z1570,Z1570⟩,Z2238⟩,⟨⟨Z477,(R (R Z3104 u122 122) u128 128),Z477,Z477⟩,⟨(R u7 Z1116 7),Z3917,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,Z2399⟩,⟨⟨Z633,Z3359,Z633,Z633⟩,⟨Z1322,Z3986,Z1322,Z1322⟩,Z1883,Z2583⟩,⟨⟨(R u1 Z804 1),Z3570,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1450,Z4050,Z1450,Z1450⟩,Z2059,Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2747 u113 113) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3627,Z872,Z872⟩,⟨Z1490,Z4070,Z1490,Z1490⟩,(R Z2138 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2858,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3835,Z1001,Z1001⟩,⟨Z1619,(R Z4134 u45 45),Z1619,Z1619⟩,Z2266⟩,⟨⟨Z524,(R u123 Z3256 123),Z524,Z524⟩,⟨Z1174,Z3938,Z1174,Z1174⟩,Z1784,Z2433⟩,⟨⟨Z682,Z3425,Z682,Z682⟩,⟨Z1377,Z4006,Z1377,Z1377⟩,(R u70 Z1938 70),(R u123 Z2629 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2768,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3670,Z900,Z900⟩,⟨(R Z1530 u126 126),Z4086,(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2175⟩,⟨⟨(R u65 Z405 65),Z2908,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3875,Z1041,Z1041⟩,⟨(R u1 Z1650 1),Z4150,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R Z2326 u125 125)⟩,⟨⟨Z564,(R u64 Z3278 64),Z564,Z564⟩,⟨(R u57 Z1225 57),Z3957,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1823,Z2479⟩,⟨⟨(R u71 Z726 71),Z3488,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1394,Z4022,Z1394,Z1394⟩,(R u7 Z1973 7),Z2658⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2805 u126 126),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3746,Z937,Z937⟩,⟨Z1553,Z4102,Z1553,Z1553⟩,Z2226⟩,⟨⟨Z454,(R u123 (R u121 Z3037 121) 123),Z454,Z454⟩,⟨(R u70 Z1086 70),Z3904,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1716,Z4166,Z1716,Z1716⟩,Z2362⟩,⟨⟨Z592,Z3325,Z592,Z592⟩,⟨(R Z1292 u58 58),Z3974,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1846,Z2541⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,⟨Z1417,Z4038,Z1417,Z1417⟩,Z2016,Z2681⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2834,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3787,Z974,Z974⟩,⟨Z1575,Z4118,Z1575,Z1575⟩,Z2243⟩,⟨⟨Z484,(R u57 Z3116 57),Z484,Z484⟩,⟨(R u7 Z1124 7),(R Z3921 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,Z2409⟩,⟨⟨(R u6 Z647 6),Z3376,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,Z3990,Z1334,Z1334⟩,Z1892,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z814,Z3577,Z814,Z814⟩,⟨Z1454,(R Z4054 u45 45),Z1454,Z1454⟩,(R u57 Z2067 57),Z2697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2752 u113 113) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3641,Z878,Z878⟩,⟨Z1499,Z4074,Z1499,Z1499⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1008,Z3841,Z1008,Z1008⟩,⟨Z1627,(R (R Z4138 u45 45) u126 126),Z1627,Z1627⟩,Z2270⟩,⟨⟨Z529,(R u64 Z3266 64),Z529,Z529⟩,⟨Z1194,Z3944,Z1194,Z1194⟩,Z1796,(R u64 Z2449 64)⟩,⟨⟨(R u7 Z694 7),Z3434,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1381,Z4010,Z1381,Z1381⟩,(R u70 Z1946 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2777,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3707,Z907,Z907⟩,⟨Z1534,Z4090,Z1534,Z1534⟩,(R Z2191 u59 59)⟩,⟨⟨Z425,(R u57 Z2923 57),Z425,Z425⟩,⟨(R Z1051 u69 69),Z3881,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u65 Z1679 65),Z4154,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2340⟩,⟨⟨Z569,(R u64 Z3282 64),Z569,Z569⟩,⟨(R u57 Z1232 57),(R Z3961 u45 45),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z732 71),Z3495,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,Z4026,Z1403,Z1403⟩,(R u71 Z1988 71),Z2663⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2811,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z3757,Z948,Z948⟩,⟨Z1561,Z4106,Z1561,Z1561⟩,Z2230⟩,⟨⟨Z463,(R u123 (R u121 Z3041 121) 123),Z463,Z463⟩,⟨(R u70 Z1095 70),Z3908,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2377⟩,⟨⟨Z613,Z3333,Z613,Z613⟩,⟨Z1307,Z3978,Z1307,Z1307⟩,Z1850,Z2560⟩,⟨⟨Z786,Z3550,Z786,Z786⟩,⟨Z1421,Z4042,Z1421,Z1421⟩,Z2040,Z2685⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2838,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z978,Z3801,Z978,Z978⟩,⟨Z1581,Z4122,Z1581,Z1581⟩,Z2253⟩,⟨⟨Z495,(R u64 Z3173 64),Z495,Z495⟩,⟨(R u71 Z1139 71),Z3925,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2413⟩,⟨⟨(R u6 Z653 6),Z3384,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1345 u59 59),Z3994,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1902 u69 69),Z2604⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3582,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1468,Z4058,Z1468,Z1468⟩,(R u57 Z2080 57),Z2704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3598,Z854,Z854⟩,⟨(R (R Z1480 u89 89) u125 125),Z4063,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2122⟩,⟨⟨(R u71 Z311 71),Z2845,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3810,Z988,Z988⟩,⟨Z1586,Z4127,Z1586,Z1586⟩,Z2258⟩,⟨⟨Z504,(R u64 Z3219 64),Z504,Z504⟩,⟨(R u71 Z1150 71),Z3931,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,Z2419⟩,⟨⟨(R u70 Z668 70),Z3408,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u123 Z1358 123),Z3999,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1918 6),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2759,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3656,Z889,Z889⟩,⟨Z1509,Z4079,Z1509,Z1509⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u1 Z377 1),Z2895,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z3862,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R Z1637 u128 128),Z4143,(R Z1637 u128 128),(R Z1637 u128 128)⟩,Z2304⟩,⟨⟨Z551,(R u64 Z3271 64),Z551,Z551⟩,⟨Z1204,Z3950,Z1204,Z1204⟩,Z1803,Z2465⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4015,Z1386,Z1386⟩,Z1952,Z2651⟩⟩,⟨⟨⟨Z163,Z2786,Z163,Z163⟩,⟨Z925,Z3715,Z925,Z925⟩,⟨Z1541,Z4095,Z1541,Z1541⟩,(R u123 Z2202 123)⟩,⟨⟨Z437,(R u57 Z2928 57),Z437,Z437⟩,⟨(R u6 Z1063 6),Z3888,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1699,Z4159,Z1699,Z1699⟩,Z2348⟩,⟨⟨Z576,Z3317,Z576,Z576⟩,⟨Z1270,Z3966,Z1270,Z1270⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨Z760,Z3505,Z760,Z760⟩,⟨Z1409,Z4031,Z1409,Z1409⟩,(R u71 Z1999 71),Z2674⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2819,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3776,Z954,Z954⟩,⟨Z1566,(R Z4111 u126 126),Z1566,Z1566⟩,Z2235⟩,⟨⟨Z472,(R u123 Z3087 123),Z472,Z472⟩,⟨(R u70 Z1103 70),Z3913,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2387⟩,⟨⟨Z625,Z3351,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z3983,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1879,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3566,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1428,Z4047,Z1428,Z1428⟩,Z2049,Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3611,Z863,Z863⟩,⟨Z1486,Z4067,Z1486,Z1486⟩,Z2130⟩,⟨⟨Z315,Z2854,Z315,Z315⟩,⟨Z998,Z3825,Z998,Z998⟩,⟨Z1614,Z4131,Z1614,Z1614⟩,Z2263⟩,⟨⟨Z519,(R Z3237 u59 59),Z519,Z519⟩,⟨(R u71 Z1156 71),(R Z3935 u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,Z2424⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1369 u89 89),Z4003,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u6 Z1924 6),(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3663,Z896,Z896⟩,⟨Z1518,Z4083,Z1518,Z1518⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z391,Z2904,Z391,Z391⟩,⟨Z1035,Z3868,Z1035,Z1035⟩,⟨(R u1 Z1644 1),Z4147,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z556,(R u64 Z3275 64),Z556,Z556⟩,⟨Z1214,Z3954,Z1214,Z1214⟩,Z1820,Z2472⟩,⟨⟨(R u71 Z720 71),Z3471,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,Z4019,Z1390,Z1390⟩,(R u7 Z1967 7),Z2655⟩⟩,⟨⟨⟨Z189,(R Z2801 u126 126),Z189,Z189⟩,⟨Z931,Z3721,Z931,Z931⟩,⟨Z1549,Z4099,Z1549,Z1549⟩,Z2223⟩,⟨⟨Z450,(R u123 (R u121 Z3028 121) 123),Z450,Z450⟩,⟨(R u6 Z1074 6),Z3901,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1707,(R Z4163 u126 126),Z1707,Z1707⟩,Z2357⟩,⟨⟨Z580,Z3321,Z580,Z580⟩,⟨Z1277,Z3971,Z1277,Z1277⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨Z771,Z3515,Z771,Z771⟩,⟨Z1414,Z4035,Z1414,Z1414⟩,(R u71 Z2004 71),Z2678⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2824,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z965,Z3783,Z965,Z965⟩,⟨Z1571,Z4115,Z1571,Z1571⟩,Z2239⟩,⟨⟨Z478,(R u57 Z3106 57),Z478,Z478⟩,⟨(R u7 Z1118 7),Z3918,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,Z2401⟩,⟨⟨(R u6 Z635 6),Z3372,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1325,Z3987,Z1325,Z1325⟩,Z1884,Z2586⟩,⟨⟨(R u1 Z806 1),Z3572,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1451,Z4051,Z1451,Z1451⟩,Z2060,Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2748 u113 113) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3629,Z873,Z873⟩,⟨Z1491,Z4071,Z1491,Z1491⟩,(R Z2140 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3837,Z1002,Z1002⟩,⟨Z1621,(R Z4135 u45 45),Z1621,Z1621⟩,Z2267⟩,⟨⟨Z525,Z3257,Z525,Z525⟩,⟨Z1187,Z3940,Z1187,Z1187⟩,Z1786,Z2434⟩,⟨⟨Z686,Z3427,Z686,Z686⟩,⟨Z1378,Z4007,Z1378,Z1378⟩,(R u70 Z1940 70),Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2770,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3689,Z902,Z902⟩,⟨(R Z1531 u126 126),Z4087,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2179⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z2909 u128 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1043,Z3876,Z1043,Z1043⟩,⟨Z1661,(R Z4151 u126 126),Z1661,Z1661⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z565,(R u64 Z3279 64),Z565,Z565⟩,⟨(R u57 Z1226 57),Z3958,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1824,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3489,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1395,(R Z4023 u45 45),Z1395,Z1395⟩,(R u7 Z1976 7),Z2660⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2806,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3753,Z939,Z939⟩,⟨Z1555,Z4103,Z1555,Z1555⟩,Z2227⟩,⟨⟨Z457,(R u123 (R u121 Z3038 121) 123),Z457,Z457⟩,⟨(R u70 Z1089 70),Z3905,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1718,(R Z4167 u126 126),Z1718,Z1718⟩,Z2366⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3327,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1293 u58 58),(R Z3975 u126 126),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1847,Z2548⟩,⟨⟨Z778,Z3545,Z778,Z778⟩,⟨Z1418,(R Z4039 u45 45),Z1418,Z1418⟩,Z2028,Z2682⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2835,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3789,Z975,Z975⟩,⟨Z1576,Z4119,Z1576,Z1576⟩,Z2250⟩,⟨⟨Z487,(R u57 Z3118 57),Z487,Z487⟩,⟨(R u7 Z1127 7),(R Z3922 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2410⟩,⟨⟨(R u6 Z648 6),Z3378,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z3991,Z1336,Z1336⟩,Z1895,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3578,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1456,Z4055,Z1456,Z1456⟩,(R u57 Z2072 57),Z2698⟩⟩⟩,⟨⟨⟨⟨Z35,Z2753,Z35,Z35⟩,⟨Z880,Z3642,Z880,Z880⟩,⟨Z1500,(R Z4075 u126 126),Z1500,Z1500⟩,Z2154⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2888,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1013,Z3854,Z1013,Z1013⟩,⟨Z1630,(R Z4139 u45 45),Z1630,Z1630⟩,Z2271⟩,⟨⟨Z530,(R u64 Z3267 64),Z530,Z530⟩,⟨Z1196,Z3946,Z1196,Z1196⟩,Z1797,Z2450⟩,⟨⟨(R u7 Z695 7),Z3437,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1382,(R Z4011 u126 126),Z1382,Z1382⟩,(R u70 Z1947 70),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3708,Z913,Z913⟩,⟨Z1535,Z4091,Z1535,Z1535⟩,(R Z2193 u59 59)⟩,⟨⟨Z428,(R u57 Z2924 57),Z428,Z428⟩,⟨(R Z1053 u69 69),Z3882,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4155,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2341⟩,⟨⟨Z570,(R u64 Z3283 64),Z570,Z570⟩,⟨(R u57 Z1234 57),(R Z3962 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1830,(R Z2486 u128 128)⟩,⟨⟨Z735,Z3496,Z735,Z735⟩,⟨Z1404,Z4027,Z1404,Z1404⟩,(R u71 Z1991 71),Z2664⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2812,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3759,Z949,Z949⟩,⟨Z1562,Z4107,Z1562,Z1562⟩,Z2231⟩,⟨⟨Z466,(R u123 Z3050 123),Z466,Z466⟩,⟨(R u70 Z1097 70),Z3909,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R Z2378 u126 126)⟩,⟨⟨Z616,Z3335,Z616,Z616⟩,⟨Z1309,Z3979,Z1309,Z1309⟩,Z1851,(R Z2562 u58 58)⟩,⟨⟨Z787,Z3555,Z787,Z787⟩,⟨Z1422,Z4043,Z1422,Z1422⟩,Z2042,Z2686⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2839,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z3803,Z981,Z981⟩,⟨Z1582,(R Z4123 u45 45),Z1582,Z1582⟩,Z2254⟩,⟨⟨Z496,(R u64 Z3174 64),Z496,Z496⟩,⟨(R u71 Z1142 71),Z3926,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,Z2414⟩,⟨⟨Z656,Z3385,Z656,Z656⟩,⟨(R Z1346 u59 59),Z3995,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1905,Z2607⟩,⟨⟨Z845,Z3589,Z845,Z845⟩,⟨(R (R Z1476 u89 89) u125 125),Z4059,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2117,Z2707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2725,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3602,Z856,Z856⟩,⟨Z1481,Z4064,Z1481,Z1481⟩,Z2124⟩,⟨⟨(R u71 Z312 71),Z2846,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3817,Z992,Z992⟩,⟨Z1587,Z4128,Z1587,Z1587⟩,Z2260⟩,⟨⟨Z506,(R u64 Z3220 64),Z506,Z506⟩,⟨(R u71 Z1152 71),Z3932,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2420⟩,⟨⟨(R u70 Z670 70),Z3410,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4000,Z1365,Z1365⟩,(R u6 Z1920 6),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2760,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3658,Z892,Z892⟩,⟨Z1510,Z4080,Z1510,Z1510⟩,(R Z2165 u105 105)⟩,⟨⟨(R u1 Z379 1),Z2897,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1031,Z3863,Z1031,Z1031⟩,⟨(R Z1638 u128 128),Z4144,(R Z1638 u128 128),(R Z1638 u128 128)⟩,Z2306⟩,⟨⟨Z552,(R u64 Z3272 64),Z552,Z552⟩,⟨Z1207,Z3951,Z1207,Z1207⟩,Z1808,Z2466⟩,⟨⟨(R u7 Z706 7),Z3454,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,Z4016,Z1387,Z1387⟩,Z1958,Z2652⟩⟩,⟨⟨⟨Z164,Z2791,Z164,Z164⟩,⟨Z926,Z3716,Z926,Z926⟩,⟨Z1545,Z4096,Z1545,Z1545⟩,(R u123 Z2206 123)⟩,⟨⟨Z440,(R (R (R u57 Z2929 57) u58 58) u59 59),Z440,Z440⟩,⟨(R u6 Z1065 6),Z3897,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1701,(R Z4160 u126 126),Z1701,Z1701⟩,(R Z2351 u45 45)⟩,⟨⟨Z577,Z3318,Z577,Z577⟩,⟨Z1271,Z3967,Z1271,Z1271⟩,Z1837,(R u57 Z2497 57)⟩,⟨⟨Z763,Z3508,Z763,Z763⟩,⟨Z1411,Z4032,Z1411,Z1411⟩,(R u71 Z2000 71),Z2675⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2820,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,Z3778,Z955,Z955⟩,⟨Z1567,Z4112,Z1567,Z1567⟩,Z2236⟩,⟨⟨Z473,(R u123 Z3088 123),Z473,Z473⟩,⟨Z1105,Z3914,Z1105,Z1105⟩,Z1733,Z2388⟩,⟨⟨(R Z627 u69 69),Z3352,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3984,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1880,Z2579⟩,⟨⟨(R u1 Z798 1),Z3568,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1433,Z4048,Z1433,Z1433⟩,Z2051,Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2736,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3613,Z866,Z866⟩,⟨Z1487,(R Z4068 u45 45),Z1487,Z1487⟩,Z2132⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2855,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3830,Z999,Z999⟩,⟨Z1616,(R Z4132 u45 45),Z1616,Z1616⟩,Z2264⟩,⟨⟨Z521,(R u123 Z3254 123),Z521,Z521⟩,⟨Z1158,(R Z3936 u126 126),Z1158,Z1158⟩,Z1778,Z2430⟩,⟨⟨(R u70 Z677 70),Z3422,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4004,Z1375,Z1375⟩,(R u6 Z1925 6),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2765,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3665,Z897,Z897⟩,⟨Z1519,Z4084,Z1519,Z1519⟩,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z396 65),(R Z2906 u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z3873,Z1037,Z1037⟩,⟨(R u1 Z1647 1),Z4148,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2324 u105 105)⟩,⟨⟨Z558,(R u64 Z3276 64),Z558,Z558⟩,⟨(R u57 Z1220 57),Z3955,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1821,Z2474⟩,⟨⟨(R u71 Z721 71),Z3472,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4020,Z1391,Z1391⟩,(R u7 Z1968 7),Z2656⟩⟩,⟨⟨⟨Z190,(R Z2803 u126 126),Z190,Z190⟩,⟨Z933,Z3722,Z933,Z933⟩,⟨Z1550,(R Z4100 u126 126),Z1550,Z1550⟩,Z2224⟩,⟨⟨Z451,(R u123 (R u121 Z3029 121) 123),Z451,Z451⟩,⟨(R u6 Z1076 6),Z3902,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1710,Z4164,Z1710,Z1710⟩,Z2359⟩,⟨⟨Z583,Z3323,Z583,Z583⟩,⟨Z1283,Z3972,Z1283,Z1283⟩,Z1842,(R u57 Z2505 57)⟩,⟨⟨Z772,Z3519,Z772,Z772⟩,⟨Z1415,Z4036,Z1415,Z1415⟩,Z2005,Z2679⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2830,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z972,Z3784,Z972,Z972⟩,⟨Z1572,Z4116,Z1572,Z1572⟩,Z2240⟩,⟨⟨Z480,(R u57 Z3110 57),Z480,Z480⟩,⟨(R u7 Z1120 7),Z3919,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,(R Z2404 u45 45)⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1328,Z3988,Z1328,Z1328⟩,Z1886,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z809 1),Z3574,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1452,Z4052,Z1452,Z1452⟩,Z2061,Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2750 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3632,Z875,Z875⟩,⟨Z1493,Z4072,Z1493,Z1493⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u64 Z2861 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3839,Z1003,Z1003⟩,⟨Z1624,(R Z4136 u45 45),Z1624,Z1624⟩,Z2268⟩,⟨⟨Z526,(R (R Z3261 u125 125) u128 128),Z526,Z526⟩,⟨Z1191,Z3942,Z1191,Z1191⟩,Z1794,Z2435⟩,⟨⟨(R u7 Z688 7),Z3432,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4008,Z1379,Z1379⟩,(R u70 Z1941 70),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2771,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3691,Z903,Z903⟩,⟨(R Z1532 u126 126),(R Z4088 u126 126),(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2183⟩,⟨⟨Z421,(R Z2910 u128 128),Z421,Z421⟩,⟨Z1045,Z3877,Z1045,Z1045⟩,⟨(R u65 Z1670 65),Z4152,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z566,(R u64 Z3280 64),Z566,Z566⟩,⟨(R u57 Z1229 57),Z3959,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1825,Z2483⟩,⟨⟨(R u71 Z729 71),Z3491,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1400,Z4024,Z1400,Z1400⟩,(R u7 Z1977 7),Z2661⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2807,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z945,Z3754,Z945,Z945⟩,⟨Z1558,(R Z4104 u45 45),Z1558,Z1558⟩,Z2228⟩,⟨⟨Z459,(R u123 (R u121 Z3039 121) 123),Z459,Z459⟩,⟨(R u70 Z1091 70),Z3906,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2368⟩,⟨⟨Z610,Z3328,Z610,Z610⟩,⟨(R Z1294 u58 58),(R Z3976 u126 126),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1848,Z2551⟩,⟨⟨Z781,Z3546,Z781,Z781⟩,⟨Z1419,Z4040,Z1419,Z1419⟩,Z2035,Z2683⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2836,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z976,Z3791,Z976,Z976⟩,⟨Z1578,Z4120,Z1578,Z1578⟩,Z2251⟩,⟨⟨Z490,(R u57 Z3123 57),Z490,Z490⟩,⟨(R u7 Z1129 7),Z3923,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2411⟩,⟨⟨(R u6 Z650 6),Z3380,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z3992,Z1339,Z1339⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3579,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1457,Z4056,Z1457,Z1457⟩,(R u57 Z2074 57),Z2699⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2754,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3644,Z882,Z882⟩,⟨Z1502,Z4076,Z1502,Z1502⟩,Z2156⟩,⟨⟨(R u1 Z370 1),Z2889,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z3858,Z1019,Z1019⟩,⟨Z1634,Z4140,Z1634,Z1634⟩,Z2272⟩,⟨⟨Z548,(R u64 Z3268 64),Z548,Z548⟩,⟨Z1198,Z3947,Z1198,Z1198⟩,Z1798,Z2457⟩,⟨⟨(R u7 Z697 7),Z3439,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,(R Z4012 u126 126),Z1383,Z1383⟩,(R u70 Z1949 70),Z2648⟩⟩,⟨⟨⟨Z141,Z2782,Z141,Z141⟩,⟨Z916,Z3710,Z916,Z916⟩,⟨Z1538,Z4092,Z1538,Z1538⟩,(R Z2194 u59 59)⟩,⟨⟨Z431,(R u57 Z2925 57),Z431,Z431⟩,⟨(R Z1054 u69 69),Z3883,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1693,(R Z4156 u126 126),Z1693,Z1693⟩,Z2342⟩,⟨⟨Z572,(R u64 Z3284 64),Z572,Z572⟩,⟨(R u57 Z1235 57),Z3963,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1831,(R Z2487 u128 128)⟩,⟨⟨Z739,Z3498,Z739,Z739⟩,⟨Z1406,Z4028,Z1406,Z1406⟩,(R u71 Z1993 71),Z2665⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2813,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3760,Z950,Z950⟩,⟨Z1563,Z4108,Z1563,Z1563⟩,Z2232⟩,⟨⟨Z468,Z3052,Z468,Z468⟩,⟨(R u70 Z1099 70),Z3910,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R Z2380 u126 126)⟩,⟨⟨Z618,Z3337,Z618,Z618⟩,⟨Z1312,Z3980,Z1312,Z1312⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨Z789,Z3560,Z789,Z789⟩,⟨Z1423,Z4044,Z1423,Z1423⟩,Z2043,Z2687⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2840,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z3805,Z984,Z984⟩,⟨Z1583,Z4124,Z1583,Z1583⟩,Z2255⟩,⟨⟨Z500,Z3178,Z500,Z500⟩,⟨(R u71 Z1144 71),Z3927,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,Z2415⟩,⟨⟨(R u70 Z661 70),Z3386,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z3996,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1912 6),Z2610⟩,⟨⟨Z847,Z3591,Z847,Z847⟩,⟨(R (R Z1477 u89 89) u125 125),Z4060,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2118,Z2710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
