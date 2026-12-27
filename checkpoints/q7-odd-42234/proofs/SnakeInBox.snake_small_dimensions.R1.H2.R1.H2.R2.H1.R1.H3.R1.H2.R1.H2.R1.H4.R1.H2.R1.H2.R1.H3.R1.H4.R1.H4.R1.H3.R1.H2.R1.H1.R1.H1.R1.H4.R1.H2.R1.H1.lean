import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792478821) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (node (lf 101716973658265) (lf 117659958689846) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981)) (node (node (lf 9961593105864873607174) (lf 132507192074449) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 3228009) (lf 101716168335525) (lf 101716168335525)) (node (lf 4228341815) (lf 139653412798566) (lf 4228341815) (lf 4228341815)) (lf 1810525)) (node (node (lf 84022336846697872777953286) (lf 17114816747) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 14362386518) (lf 4228259887) (lf 4228259887)) (lf 1026932878649892996) (lf 15369789603)) (node (node (lf 4093878293) (lf 3260685) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447573) (lf 1187924) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 9076870067985174806694))) (node (node (node (lf 1089541) (lf 139104127639725) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3424579) (lf 99517413531813) (lf 99517413531813)) (node (lf 11584825526706189451290) (lf 16107651130) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122609976631447)) (node (node (lf 1319057) (lf 2056437) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 3424627) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 16980353213) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452263) (lf 17046741118) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 13134568226422340206628)) (node (node (lf 2214846491) (lf 3227927) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947558) (lf 16912621692) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5302214727) (lf 128108608659625))) (node (node (node (lf 1368199) (lf 61030076833871) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 3211601) (lf 56628540203047) (lf 56628540203047)) (node (lf 9224227824150619963546) (lf 15301640276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8120868937)) (node (node (lf 14161191059) (lf 16712114405) (lf 14161191059) (lf 14161191059)) (node (lf 129205167055019) (lf 3441021) (lf 129205167055019) (lf 129205167055019)) (lf 1441185969377509408) (lf 17114587295)) (node (node (lf 720660063086346376) (lf 17114587327) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 1106004) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 8707908163813707907236)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (node (lf 9076653869361651925158) (lf 138548666662936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8781650092566125297862) (lf 136904835670185))) (node (node (node (lf 1286289) (lf 140203773485287) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 3277149) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8389107741) (lf 126458467762266) (lf 8389107741) (lf 8389107741)) (lf 122610379350227)) (node (node (lf 83418980732527781374738436) (lf 9372063017957162926262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 1187973) (lf 7315234853) (lf 7315234853)) (lf 8338874188302428700867) (lf 1810593)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282388627) (lf 16912539772) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 6644080675) (lf 3178801) (lf 6644080675) (lf 6644080675)) (node (lf 3825639465) (lf 100067638165556) (lf 3825639465) (lf 3825639465)) (lf 5704933395) (lf 13355938164705535279146)))) (node (node (node (node (lf 548899) (lf 68726792478765) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3359035) (lf 29140078370853) (lf 29140078370853)) (node (lf 833265998702641304) (lf 128655075131446) (lf 833265998702641304) (lf 833265998702641304)) (lf 5704818709)) (node (node (lf 1302663) (lf 132507057856689) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 3457387) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228309023) (lf 139653681234026) (lf 4228309023) (lf 4228309023)) (lf 68725718605853)) (node (node (lf 118207768879251) (lf 16846250171) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468971) (lf 15301910628) (lf 7449468971) (lf 7449468971)) (lf 56630687899719) (lf 15772442819)) (node (node (lf 10805813403) (lf 3211535) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 14630920282) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 57731273498665))) (node (node (node (lf 565253) (lf 139104396091597) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3195205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105016045559963) (lf 13422461000) (lf 105016045559963) (lf 105016045559963)) (lf 1108007568553951430)) (node (node (lf 1543675923) (lf 2056439) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 3375481) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 860289795624386718) (lf 69825364451359)) (node (node (lf 2214797335) (lf 210015244632158) (lf 2214797335) (lf 2214797335)) (node (lf 3288719401) (lf 10201653272) (lf 3288719401) (lf 3288719401)) (lf 8486466154191170060422) (lf 130307766132963)) (node (node (lf 2080595991) (lf 3162395) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579116744491030) (lf 98966247473176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731143) (lf 136904835915977))) (node (node (node (lf 79791760533807327459983364) (lf 69826438291535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 3424597) (lf 100616656707747) (lf 100616656707747)) (node (lf 4094124085) (lf 16643981396) (lf 4094124085) (lf 4094124085)) (lf 1549285556453179416)) (node (node (lf 12013756563) (lf 16443547829) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 3359103) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 828750302635262088) (lf 17114833137) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959873587) (lf 14630838362) (lf 3959873587) (lf 3959873587)) (lf 1044945627757707400) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3309863) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076653868811560468630) (lf 102265856147496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448521) (lf 9150634525732254580904))) (node (node (node (lf 1417349) (lf 140203773485231) (lf 1417349) (lf 1417349)) (node (lf 31338833174565) (lf 3514795) (lf 31338833174565) (lf 31338833174565)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (lf 121510733439131)) (node (node (lf 99516339658901) (lf 16712130793) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 11275378728) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 120407194820755) (lf 3293443) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 10201735192) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 3422904355) (lf 3162419) (lf 3422904355) (lf 3422904355)) (node (lf 66524279119913) (lf 117659824472116) (lf 66524279119913) (lf 66524279119913)) (lf 6107586627) (lf 131407546245323)))) (node (node (node (node (lf 1597573) (lf 13429788191944845393964) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3350935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1116994424494424216) (lf 139650191573046) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6376054867)) (node (node (lf 1695903) (lf 16175145137) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 3342701) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216705591) (lf 138555109113976) (lf 69823216705591) (lf 69823216705591)) (lf 14832853197)) (node (node (lf 100615985488019) (lf 68726792364093) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702699) (lf 15704563818) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 59930430972003)) (node (node (lf 10805813397) (lf 3326223) (lf 10805813397) (lf 10805813397)) (node (lf 9002857885867424759956) (lf 15436226662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15906513101) (lf 66527500738633))) (node (node (node (lf 1613957) (lf 9298240007368016167116) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3227975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399583387) (lf 126457259802696) (lf 103916399583387) (lf 103916399583387)) (lf 1108007568553853078)) (node (node (lf 3422740499) (lf 2056419) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 3473785) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1144019320927797406) (lf 14967070935)) (node (node (lf 88520954929301) (lf 1720444884026638398) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 12080701492) (lf 132503030849709) (lf 132503030849709)) (lf 99135754491495030974873608) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3293467) (lf 6375596055) (lf 6375596055)) (node (lf 101717107859607) (lf 10201235480) (lf 101717107859607) (lf 101717107859607)) (lf 14966989007) (lf 132506789388489))) (node (node (node (lf 7379454313395251101828) (lf 140203907735787) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 3178841) (lf 127005875314855) (lf 127005875314855)) (node (lf 33539064504349) (lf 125358687682646) (lf 33539064504349) (lf 33539064504349)) (lf 51133398278171)) (node (node (lf 29138736029715) (lf 16712130775) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 3473791) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 9371950412022486253726)) (node (node (lf 50031738740763) (lf 2089201) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 15436144742) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 61029808365607)) (node (node (lf 10625473221738958618640) (lf 3457321) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 31339772813337) (lf 119858042454056) (lf 31339772813337) (lf 31339772813337)) (lf 132505178579145) (lf 61030211084387))) (node (node (node (lf 918828892453732484) (lf 9372026984762366017710) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57728185999399) (lf 3457381) (lf 57728185999399) (lf 57728185999399)) (node (lf 139100905971885) (lf 16107995236) (lf 139100905971885) (lf 139100905971885)) (lf 122610245001371)) (node (node (lf 810733705035423876) (lf 16712114361) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 15906250925) (lf 12214902838) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 7181492323)) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834773) (lf 12080783412) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 131407143526567)) (node (node (lf 12013838499) (lf 3309875) (lf 12013838499) (lf 12013838499)) (node (lf 8120639513) (lf 128654940913716) (lf 8120639513) (lf 8120639513)) (lf 14430134467) (lf 129207851638955)))) (node (node (node (node (lf 1335443) (lf 139104127639781) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3473729) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576115755) (lf 119859250413626) (lf 34638576115755) (lf 34638576115755)) (lf 52232641470535)) (node (node (lf 270353) (lf 811059) (lf 270353) (lf 270353)) (node (lf 128104447385737) (lf 3342703) (lf 128104447385737) (lf 128104447385737)) (lf 69823216672799) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 1711436585126035516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11745452199) (lf 16644087928) (lf 11745452199) (lf 11745452199)) (lf 127007486189767) (lf 59930430971941)) (node (node (lf 14832345237) (lf 3195157) (lf 14832345237) (lf 14832345237)) (node (lf 1499191) (lf 1966225) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 13282196222757233557544))) (node (node (node (lf 319495) (lf 9298226494919463764140) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 3195211) (lf 30239724216359) (lf 30239724216359)) (node (lf 102816351084699) (lf 138551887888456) (lf 102816351084699) (lf 102816351084699)) (lf 5839167513)) (node (node (lf 82814444134824463330082835) (lf 1859763) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204227498147) (lf 3219847) (lf 129204227498147) (lf 129204227498147)) (lf 11806195463340117327904) (lf 14967038159)) (node (node (lf 101715631349911) (lf 17114783967) (lf 101715631349911) (lf 101715631349911)) (node (lf 1080961229026328720) (lf 12483354682) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3178785) (lf 10805829783) (lf 10805829783)) (node (lf 105015642742935) (lf 126454038577176) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 128108474212521))) (node (node (node (lf 368669) (lf 132507192058063) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 3359067) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094074925) (lf 136353804124246) (lf 4094074925) (lf 4094074925)) (lf 12765570287955625001034)) (node (node (lf 46731190542357) (lf 17114783927) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 1105925) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 14966988961)) (node (node (lf 10404369013426501156891) (lf 2040049) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12148170915) (lf 1966215) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 13208364209916567371814)) (node (node (lf 725166411895472272) (lf 3244331) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8120639543) (lf 16107503656) (lf 8120639543) (lf 8120639543)) (lf 1728595) (lf 59930565173291))) (node (node (node (lf 253959) (lf 9372022478413690945710) (lf 253959) (lf 253959)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1135011022429913244) (lf 128658296356966) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 9224371956933029675162)) (node (node (lf 47830836387863) (lf 17114833147) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 13422862408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 918844288368394372) (lf 7181459491)) (node (node (lf 6241361947) (lf 3211529) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 12483436602) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173263995074) (lf 9076870068535266394278)) (node (node (lf 15235080355) (lf 3473717) (lf 15235080355) (lf 15235080355)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 981902380672499858) (lf 9224444023324234301610))))) (node (node (node (node (node (lf 286725) (lf 59930565189709) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 3424567) (lf 29139809902627) (lf 29139809902627)) (node (lf 136901614280873) (lf 119858981978166) (lf 136901614280873) (lf 136901614280873)) (lf 46734814781461)) (node (node (lf 1302673) (lf 132507192074417) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 3359083) (lf 92919941079177) (lf 92919941079177)) (node (lf 4228341791) (lf 16108044394) (lf 4228341791) (lf 4228341791)) (lf 68725718605909)) (node (node (lf 84023517438318590189256710) (lf 17114816731) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 14630469637) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 15772475619)) (node (node (lf 6241361941) (lf 3293453) (lf 6241361941) (lf 6241361941)) (node (lf 134702859493557) (lf 14362001425) (lf 134702859493557) (lf 134702859493557)) (lf 7315497029) (lf 1908841))) (node (node (node (lf 73733) (lf 139104396091621) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3457347) (lf 125905692598437) (lf 125905692598437)) (node (lf 11584834533905444192282) (lf 136351925076026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 118211661586583)) (node (node (lf 1450129) (lf 2007267) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 3473779) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 69825364451415)) (node (node (lf 1253401) (lf 9335178535360133824700) (lf 1253401) (lf 1253401)) (node (lf 16040583343) (lf 1105937) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 13134550210374361710628)) (node (node (lf 2214846487) (lf 3277079) (lf 2214846487) (lf 2214846487)) (node (lf 11437260579666835947542) (lf 17046683665) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989323) (lf 136905372803303))) (node (node (node (lf 1630343) (lf 61030076833839) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3342675) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9224218816401005428890) (lf 15435874388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 5704851481)) (node (node (lf 10403111059) (lf 16712114357) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 3473789) (lf 129205167022243) (lf 129205167022243)) (lf 1441184869865881632) (lf 122610245099727)) (node (node (lf 828750302635278484) (lf 140204310257855) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959857203) (lf 14362001415) (lf 3959857203) (lf 3959857203)) (lf 1044949476249747652) (lf 9003056068993060733092)) (node (node (lf 12819095703) (lf 3309861) (lf 12819095703) (lf 12819095703)) (node (lf 9076653869361651925142) (lf 139648178307096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1513254010252525584) (lf 9150666052579048063176))) (node (node (node (lf 1417361) (lf 131407411994831) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 3211615) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68723570810925) (lf 128657491050586) (lf 68723570810925) (lf 68723570810925)) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 2039929) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 10200743941) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 1712289)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 17046683655) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 128108608643239)) (node (node (lf 2886000675) (lf 3211569) (lf 2886000675) (lf 2886000675)) (node (lf 3825639449) (lf 102266661453876) (lf 3825639449) (lf 3825639449)) (lf 6107619411) (lf 13355929156955920744490)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792429645) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3391803) (lf 55528357437477) (lf 55528357437477)) (node (lf 1116994424628740264) (lf 16107618358) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 51132995510293)) (node (node (lf 1433735) (lf 16175177937) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 3178861) (lf 101716168335497) (lf 101716168335497)) (node (lf 8523341879) (lf 16644964472) (lf 8523341879) (lf 8523341879)) (lf 68725718556749)) (node (node (lf 100615985504407) (lf 16846119099) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 15435874309) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 15772442787)) (node (node (lf 10537361557) (lf 3244303) (lf 10537361557) (lf 10537361557)) (node (lf 134702322458773) (lf 15301640209) (lf 134702322458773) (lf 134702322458773)) (lf 14832738507) (lf 66527500755017))) (node (node (node (lf 1122437) (lf 139104396091565) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3227973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138001528627387) (lf 117661166649416) (lf 138001528627387) (lf 138001528627387)) (lf 999917328870719638)) (node (node (lf 1812111379) (lf 2023651) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 3408249) (lf 1400875) (lf 1400875)) (lf 1144019321196298414) (lf 69825364418639)) (node (node (lf 2214797333) (lf 210015244632126) (lf 2214797333) (lf 2214797333)) (node (lf 3288703017) (lf 11274616839) (lf 3288703017) (lf 3288703017)) (lf 8486466157489772093574) (lf 128108474425541)) (node (node (lf 4228112411) (lf 3195163) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091751) (lf 100065759117336) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 136904835915945))) (node (node (node (lf 110512261243017) (lf 69826438291503) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 3490133) (lf 127004935774371) (lf 127004935774371)) (node (lf 4094124061) (lf 16912449620) (lf 4094124061) (lf 4094124061)) (lf 1549304248285069336)) (node (node (lf 14161240211) (lf 1135043461982748852) (lf 14161240211) (lf 14161240211)) (node (lf 1053944578930204834) (lf 3383707) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 1269787) (lf 2089213) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 15301640199) (lf 3691405347) (lf 3691405347)) (lf 1044949476249747592) (lf 61029942616163)) (node (node (lf 1318945) (lf 3375401) (lf 1318945) (lf 1318945)) (node (lf 1515577) (lf 109962437656616) (lf 1515577) (lf 1515577)) (lf 132505178595529) (lf 9150666052579047833768))) (node (node (node (lf 1417373) (lf 140203773452495) (lf 1417373) (lf 1417373)) (node (lf 57727112241189) (lf 3375461) (lf 57727112241189) (lf 57727112241189)) (node (lf 139100906021045) (lf 139652607492186) (lf 139100906021045) (lf 139100906021045)) (lf 121510733373595)) (node (node (lf 702645114753925252) (lf 16712130745) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15906218155) (lf 12080021509) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 7181475939)) (node (node (lf 120409073901723) (lf 3326211) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286643) (lf 11274616849) (lf 33538930286643) (lf 33538930286643)) (lf 120410416439491) (lf 135805324288167)) (node (node (lf 6644129827) (lf 3195187) (lf 6644129827) (lf 6644129827)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (lf 6107586579) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 132507057873125) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3375425) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (lf 6376054855)) (node (node (lf 1695919) (lf 132506789224625) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 3211631) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 16980353243)) (node (node (lf 118208171532435) (lf 208915598770268) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702695) (lf 1966085) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 57731139264549)) (node (node (lf 12684894365) (lf 3490067) (lf 12684894365) (lf 12684894365)) (node (lf 9002839869819446395028) (lf 15704342545) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832738501) (lf 66527500738601))) (node (node (node (lf 1105927) (lf 9298240007368016167084) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 3342663) (lf 1368103) (lf 1368103)) (node (lf 105015911276715) (lf 128656283091016) (lf 105015911276715) (lf 105015911276715)) (lf 9076798001593970114710)) (node (node (lf 5570224147) (lf 2056403) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 3506553) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 14967070927)) (node (node (lf 84122774184073) (lf 17114816751) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 12214255623) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 130307766132901)) (node (node (lf 6375858207) (lf 3490077) (lf 6375858207) (lf 6375858207)) (node (lf 135802102669479) (lf 117657945423896) (lf 135802102669479) (lf 135802102669479)) (lf 16040730831) (lf 132506789388457))) (node (node (node (lf 237585) (lf 132507192090831) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3227993) (lf 100617059360931) (lf 100617059360931)) (node (lf 68723570860085) (lf 126458199326806) (lf 68723570860085) (lf 68723570860085)) (lf 52232909905995)) (node (node (lf 46730922074131) (lf 16712130743) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 3506559) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 1827037)) (node (node (lf 50031738707987) (lf 16980582641) (lf 50031738707987) (lf 50031738707987)) (node (lf 92484965266054652776169490) (lf 15704342535) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829174300739) (lf 56631493189671)) (node (node (lf 10805829789) (lf 3522857) (lf 10805829789) (lf 10805829789)) (node (lf 66524279136309) (lf 125355600674856) (lf 66524279136309) (lf 66524279136309)) (lf 16174948557) (lf 61030211084363))) (node (node (node (lf 253969) (lf 8855513644349823500462) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 3506533) (lf 26940786647049) (lf 26940786647049)) (node (lf 139100905971869) (lf 136354743648356) (lf 139100905971869) (lf 139100905971869)) (lf 120410684874907)) (node (node (lf 1237015) (lf 136905641238713) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 12482723845) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 6913024067)) (node (node (lf 1286173) (lf 3547567) (lf 1286173) (lf 1286173)) (node (lf 29140480991253) (lf 12214255633) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 135805726941351)) (node (node (lf 15235063971) (lf 3375413) (lf 15235063971) (lf 15235063971)) (node (lf 66524279021593) (lf 16107601972) (lf 66524279021593) (lf 66524279021593)) (lf 14430134419) (lf 9224444023324234498250)))) (node (node (node (node (lf 1597587) (lf 130307900350669) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3522881) (lf 99517413499043) (lf 99517413499043)) (node (lf 11584834534455804051498) (lf 125356808634426) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 47834326425623)) (node (node (lf 401425) (lf 679987) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 3482023) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309487) (lf 16980353229)) (node (node (lf 7895918115861830975622) (lf 1711436585126035516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226795) (lf 16912449541) (lf 12819226795) (lf 12819226795)) (lf 127008023060679) (lf 57731139018789)) (node (node (lf 14832607389) (lf 3227925) (lf 14832607389) (lf 14832607389)) (node (lf 34638441930791) (lf 16643981329) (lf 34638441930791) (lf 34638441930791)) (lf 1695823) (lf 132506789404901))) (node (node (node (lf 581639) (lf 9298240007367613317292) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3244363) (lf 56628003282983) (lf 56628003282983)) (node (lf 7010609527555859234970) (lf 139651399532616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8120885321)) (node (node (lf 10134659219) (lf 1728691) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 3375485) (lf 129205167038635) (lf 129205167038635)) (lf 1441185969646010416) (lf 17114587351)) (node (node (lf 101715094462601) (lf 17114783935) (lf 101715094462601) (lf 101715094462601)) (node (lf 1080961229026295952) (lf 13422362631) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3211553) (lf 12819112095) (lf 12819112095)) (node (lf 135802505322647) (lf 128653061865496) (lf 135802505322647) (lf 135802505322647)) (lf 14966972615) (lf 136905372803273))) (node (node (node (lf 630813) (lf 132507192058031) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 3391835) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094074909) (lf 138552827412566) (lf 4094074909) (lf 4094074909)) (lf 12765570287955625000986)) (node (node (lf 46732801155093) (lf 16577781975) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 1089543) (lf 4094042157) (lf 4094042157)) (lf 14161600707) (lf 1826977)) (node (node (lf 87421711769747) (lf 139654890193136) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170899) (lf 16643981319) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 13208337187768711561254)) (node (node (lf 1335331) (lf 3260715) (lf 1335331) (lf 1335331)) (node (lf 31339772715033) (lf 136350717116456) (lf 31339772715033) (lf 31339772715033)) (lf 5839167571) (lf 61030076801067))) (node (node (node (lf 385055) (lf 16175194349) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3424615) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1135011022429847708) (lf 16108011622) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 9224371956933029609626)) (node (node (lf 47832447000599) (lf 16980599019) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 688133) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 15504023779)) (node (node (lf 2214830101) (lf 3178765) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 13422362641) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 12013887651) (lf 3506485) (lf 12013887651) (lf 12013887651)) (node (lf 101717107875993) (lf 102266795671606) (lf 101717107875993) (lf 101717107875993)) (lf 6241820755) (lf 9224435015574619766954))))) (node (node (node (node (node (lf 286739) (lf 59930565189677) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3473719) (lf 55528088969251) (lf 55528088969251)) (node (lf 136901614280857) (lf 125356540198966) (lf 136901614280857) (lf 136901614280857)) (lf 6241820741)) (node (node (lf 1433745) (lf 16175194321) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 3391851) (lf 128104447402149) (lf 128104447402149)) (node (lf 8523341883) (lf 136355146301546) (lf 8523341883) (lf 8523341883)) (lf 51133398294557)) (node (node (lf 87421443301523) (lf 17114816699) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 14630821978) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 15504007363)) (node (node (lf 6241624093) (lf 3326221) (lf 6241624093) (lf 6241624093)) (node (lf 101716973625493) (lf 14362484822) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 66527500755045))) (node (node (node (lf 172037) (lf 132507057823949) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3490115) (lf 125906229469349) (lf 125906229469349)) (node (lf 105016045559987) (lf 138550948364346) (lf 105016045559987) (lf 105016045559987)) (lf 122609976533143)) (node (node (lf 1712273) (lf 2007251) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 3539315) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 52232909938719)) (node (node (lf 18143619768341) (lf 2089087) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 1187975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7896134315035445444742) (lf 13134568224772871192612)) (node (node (lf 4228128799) (lf 3424537) (lf 4228128799) (lf 4228128799)) (node (lf 11437233557518980268054) (lf 17046839422) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 132506789404873))) (node (node (node (lf 40134926082057) (lf 69826438324303) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 3375445) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227823600260169882) (lf 15704342612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8120868889)) (node (node (lf 12013723795) (lf 16980549861) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 3506557) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 140202699612375)) (node (node (lf 828746454143238280) (lf 140203773386943) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557187619) (lf 14362402902) (lf 3557187619) (lf 3557187619)) (lf 936859236700815496) (lf 9003074083391570215076)) (node (node (lf 14966579351) (lf 3162407) (lf 14966579351) (lf 14966579351)) (node (lf 9076626847213796245654) (lf 98967321215016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027448525) (lf 9150666052579048063144))) (node (node (node (lf 1679505) (lf 131407411994799) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 3318163) (lf 1384489) (lf 1384489)) (node (lf 68723570810909) (lf 16107913306) (lf 68723570810909) (lf 68723570810909)) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 8121032761) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 10201636888) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 122060556337312)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 17046757502) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 135805726957799)) (node (node (lf 3422871587) (lf 3244337) (lf 3422871587) (lf 3422871587)) (node (lf 8120639541) (lf 109963242962996) (lf 8120639541) (lf 8120639541)) (lf 5839151171) (lf 13355938164155175485482)))) (node (node (node (node (lf 1204357) (lf 68726792429613) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3440955) (lf 55528894308389) (lf 55528894308389)) (node (lf 1116994424628740248) (lf 136351656640566) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 12544200348022960848916)) (node (node (lf 1695879) (lf 16175177905) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 3195245) (lf 128105521160359) (lf 128105521160359)) (node (lf 8523341871) (lf 16913399932) (lf 8523341871) (lf 8523341871)) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 9372081034554964132026) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468967) (lf 15436128358) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 8634112179769926238370)) (node (node (lf 12684861595) (lf 3260687) (lf 12684861595) (lf 12684861595)) (node (lf 6936804533563976614036) (lf 15302008932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15906480331) (lf 66527500754985))) (node (node (node (lf 1220741) (lf 139104127590605) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3342661) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399648939) (lf 119860189937736) (lf 103916399648939) (lf 103916399648939)) (lf 1108007568553951382)) (node (node (lf 3422724115) (lf 2023635) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 3424633) (lf 58827831861283) (lf 58827831861283)) (lf 1144019321196298398) (lf 69825364418591)) (node (node (lf 3825410069) (lf 210015244501054) (lf 3825410069) (lf 3825410069)) (node (lf 11215841098488869093392) (lf 11275395112) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8486466157489704943750) (lf 128108474425509)) (node (node (lf 6375596059) (lf 3244315) (lf 6375596059) (lf 6375596059)) (node (lf 105015777091735) (lf 102264782405656) (lf 105015777091735) (lf 105015777091735)) (lf 14027448523) (lf 128108608430249))) (node (node (node (lf 6198790635083801870468) (lf 13503516619794991923246) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3359063) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107771) (lf 17046683732) (lf 8389107771) (lf 8389107771)) (lf 1794139)) (node (node (lf 7748434236364146507923) (lf 17114800375) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944579064422562) (lf 3408255) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 140202699579599)) (node (node (lf 32437673631771) (lf 17114800369) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405331) (lf 15301927012) (lf 3691405331) (lf 3691405331)) (lf 1044949476249731208) (lf 57731273482279)) (node (node (lf 2214846489) (lf 3408169) (lf 2214846489) (lf 2214846489)) (node (lf 3825655861) (lf 11274977320) (lf 3825655861) (lf 3825655861)) (lf 16174948559) (lf 9150666052578913616040))) (node (node (node (lf 1679517) (lf 140203773452463) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 3391845) (lf 26940786663433) (lf 26940786663433)) (node (lf 139100906021037) (lf 126459138850916) (lf 139100906021037) (lf 139100906021037)) (lf 122610245066955)) (node (node (lf 810731505810817156) (lf 136905775456441) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879686309) (lf 12080685108) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 6778806339)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638579237) (lf 11275477032) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 11208532131) (lf 3227955) (lf 11208532131) (lf 11208532131)) (node (lf 3825541145) (lf 125356405981236) (lf 3825541145) (lf 3825541145)) (lf 102157552558725185994768402) (lf 131407411962059)))) (node (node (node (node (lf 1335431) (lf 132507057873101) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3408193) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638710399027) (lf 12482936890) (lf 34638710399027) (lf 34638710399027)) (lf 6376054807)) (node (node (lf 927837191354318982) (lf 8892402629997261095088) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716168319113) (lf 3285391) (lf 101716168319113) (lf 101716168319113)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (lf 14832853149)) (node (node (lf 118209782145171) (lf 208915598770236) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819243183) (lf 1966213) (lf 12819243183) (lf 12819243183)) (lf 127007083520195) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3522835) (lf 14832378013) (lf 14832378013)) (node (lf 9002857884217955877012) (lf 15704662122) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906480325) (lf 57731139051561))) (node (node (node (lf 73735) (lf 8855504637150434525356) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 3424585) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015911276699) (lf 16107765832) (lf 105015911276699) (lf 105015911276699)) (lf 5839167561)) (node (node (lf 3422773267) (lf 2056371) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 3539321) (lf 129204361732267) (lf 129204361732267)) (lf 4228358193) (lf 17114587355)) (node (node (lf 101715094462613) (lf 17114816703) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 12214919222) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 134705812644037)) (node (node (lf 86441664369572614550798358) (lf 3522845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 135802102669463) (lf 119856968712216) (lf 135802102669463) (lf 135802102669463)) (lf 13893198023) (lf 136904835899593))) (node (node (node (lf 368657) (lf 132507192090799) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3277145) (lf 127005338427555) (lf 127005338427555)) (node (lf 68723570860077) (lf 128657222615126) (lf 68723570860077) (lf 68723570860077)) (lf 52232909905947)) (node (node (lf 46732801122323) (lf 17114783975) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 3539327) (lf 4094009387) (lf 4094009387)) (lf 14161584323) (lf 14967087265)) (node (node (lf 10404224882845128286226) (lf 2072825) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282405043) (lf 15704580202) (lf 12282405043) (lf 12282405043)) (lf 58829979639883) (lf 61029808136231)) (node (node (lf 10805829785) (lf 3162411) (lf 10805829785) (lf 10805829785)) (node (lf 3825655849) (lf 126455112319016) (lf 3825655849) (lf 3825655849)) (lf 16174948553) (lf 61030211084331))) (node (node (node (lf 385041) (lf 9372026984762365821102) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 3539301) (lf 57727649128485) (lf 57727649128485)) (node (lf 851282596235411612) (lf 138553766936676) (lf 851282596235411612) (lf 851282596235411612)) (lf 9224371956933029675210)) (node (node (lf 30238247673875) (lf 16712016057) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 12483338298) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782372) (lf 12215001142) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3391797) (lf 11476983971) (lf 11476983971)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 14698569923) (lf 9224444023324234498218)))) (node (node (node (node (lf 1597603) (lf 130307900350637) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3547567) (lf 125905692565667) (lf 125905692565667)) (node (lf 11584834534455804051482) (lf 126456320278586) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 52232641372183)) (node (node (lf 663569) (lf 203416228479026) (lf 663569) (lf 663569)) (node (lf 128104984289417) (lf 3359091) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309471) (lf 16980353181)) (node (node (lf 7896026202252887867526) (lf 1711436585126035516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040452267) (lf 16912523388) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 8117414157133615939732) (lf 3162391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307680295) (lf 16644186232) (lf 34638307680295) (lf 34638307680295)) (lf 6376005711) (lf 136904835916005))) (node (node (node (lf 1122439) (lf 1957999) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 3293515) (lf 56628540153895) (lf 56628540153895)) (node (lf 9224227824150620029098) (lf 14362001492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 5839069209)) (node (node (lf 10403094675) (lf 9224480056518695862450) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 3391869) (lf 102816082649251) (lf 102816082649251)) (lf 1441185969646010400) (lf 14967038111)) (node (node (lf 101715631349909) (lf 17114718431) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080961228892078224) (lf 13422878792) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 128106595147913) (lf 9003074085041039229124)) (node (node (lf 10671579287) (lf 3277089) (lf 10671579287) (lf 10671579287)) (node (lf 135801968320663) (lf 16107372568) (lf 135801968320663) (lf 135801968320663)) (lf 16040714439) (lf 136905372803241))) (node (node (node (lf 630829) (lf 140203907735759) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 3440987) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389107765) (lf 139652339056726) (lf 8389107765) (lf 8389107765)) (lf 12765561280206010400794)) (node (node (lf 46732801187861) (lf 16577781943) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 1106053) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 1810641)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550856883) (lf 16644104312) (lf 12550856883) (lf 12550856883)) (lf 12175328519692063703115) (lf 13208364209916567142438)) (node (node (lf 2617548835) (lf 3309867) (lf 2617548835) (lf 2617548835)) (node (lf 66524279136297) (lf 138549740404776) (lf 66524279136297) (lf 66524279136297)) (lf 6107603027) (lf 13355938164705535475786))) (node (node (node (lf 647199) (lf 132507192107217) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3457383) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1135011022027194524) (lf 136354877866086) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 9224362949183415074970)) (node (node (lf 47832446984211) (lf 16980599003) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 1089620) (lf 3288719403) (lf 3288719403)) (lf 1026930679425286276) (lf 15772459235)) (node (node (lf 4093911069) (lf 3195149) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 13422960712) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 9076843046387410583718)) (node (node (lf 15235113123) (lf 3522869) (lf 15235113123) (lf 15235113123)) (node (lf 136901614297257) (lf 109963377180726) (lf 136901614297257) (lf 136901614297257)) (lf 5704933397) (lf 9224444022773874507946))))) (node (node (node (node (node (lf 548883) (lf 68726792478797) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3522871) (lf 55528894275619) (lf 55528894275619)) (node (lf 136901614182553) (lf 126456051843126) (lf 136901614182553) (lf 136901614182553)) (lf 6241820693)) (node (node (lf 1695889) (lf 16175177961) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 3441003) (lf 101716705222823) (lf 101716705222823)) (node (lf 4228309039) (lf 138554169589866) (lf 4228309039) (lf 4228309039)) (lf 68725718605901)) (node (node (lf 100615582834835) (lf 16846250203) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243499) (lf 15301640197) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 15504007331)) (node (node (lf 85837127663781805736280084) (lf 3162383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 134702591025317) (lf 14630469649) (lf 134702591025317) (lf 134702591025317)) (lf 14027432139) (lf 57731273498697))) (node (node (node (lf 303109) (lf 132507057823917) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3178821) (lf 125906229502117) (lf 125906229502117)) (node (lf 105016045559979) (lf 139650460008506) (lf 105016045559979) (lf 105016045559979)) (lf 135804116066455)) (node (node (lf 1204243) (lf 2007219) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 3252619) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 69825364451407)) (node (node (lf 1677910037) (lf 69826438225983) (lf 1677910037) (lf 1677910037)) (node (lf 1450033) (lf 10200743943) (lf 1450033) (lf 1450033)) (lf 8486430125394151096454) (lf 13134568226422339960868)) (node (node (lf 6375612447) (lf 3490073) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579666835849238) (lf 92369177608216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324271) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3391829) (lf 96218610196643) (lf 96218610196643)) (node (lf 1548349) (lf 1966164) (lf 1548349) (lf 1548349)) (lf 8120770585)) (node (node (lf 14161207443) (lf 16980549813) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 3539325) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 122610245099679)) (node (node (lf 828750302635278472) (lf 9408965512754617893054) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187603) (lf 14630469639) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 9003074085041038983332)) (node (node (lf 14966841503) (lf 3227943) (lf 14966841503) (lf 14966841503)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132505178595533) (lf 8855486620552901755048))) (node (node (node (lf 1286277) (lf 140203773485263) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 3342687) (lf 26940786663461) (lf 26940786663461)) (node (lf 103916399665325) (lf 136354072559706) (lf 103916399665325) (lf 103916399665325)) (lf 121510733439179)) (node (node (lf 99516339626131) (lf 206716307046456) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 11274616837) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 1859683)) (node (node (lf 102815008776339) (lf 3260675) (lf 102815008776339) (lf 102815008776339)) (node (lf 6863008549520194945170) (lf 10200743953) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206375243971) (lf 131407277777095)) (node (node (lf 6644097059) (lf 3309873) (lf 6644097059) (lf 6644097059)) (node (lf 31339638497305) (lf 12080283700) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 138004750246123)))) (node (node (node (node (lf 1335429) (lf 13429720636300764741676) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3522875) (lf 55528894341157) (lf 55528894341157)) (node (lf 1116994424628641944) (lf 138550679928886) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1761367)) (node (node (lf 1433759) (lf 16175145169) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 3309933) (lf 128104447402121) (lf 128104447402121)) (node (lf 8523341855) (lf 17047617662) (lf 8523341855) (lf 8523341855)) (lf 12839352759550854397980)) (node (node (lf 118209782161559) (lf 2072701) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449600047) (lf 15704342533) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 14832345243) (lf 3293455) (lf 14832345243) (lf 14832345243)) (node (lf 9002857885867424759972) (lf 15435874321) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14027432133) (lf 57731273269289))) (node (node (node (lf 1351813) (lf 139104127590573) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3211591) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399648923) (lf 125357748158536) (lf 103916399648923) (lf 103916399648923)) (lf 1108003719927611542)) (node (node (lf 1812127763) (lf 2023603) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 3449251) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1144019321196232862) (lf 12913148743045081579550)) (node (node (lf 84626873552489231146975240) (lf 1720444884026638398) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97318524526761) (lf 12080021511) (lf 97318524526761) (lf 97318524526761)) (lf 1646665) (lf 134706081112293)) (node (node (lf 4228112407) (lf 3277083) (lf 4228112407) (lf 4228112407)) (node (lf 135802505339063) (lf 109961363914776) (lf 135802505339063) (lf 135802505339063)) (lf 14027448519) (lf 136905372803301))) (node (node (node (lf 7379382255801213173892) (lf 132507192090855) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3424599) (lf 127005338443943) (lf 127005338443943)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (lf 52233044189259)) (node (node (lf 1220629) (lf 16712130791) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 3441023) (lf 1417261) (lf 1417261)) (lf 97322144410151951708749891) (lf 140202699579551)) (node (node (lf 50031738724379) (lf 2089209) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 15435874311) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 61029942616103)) (node (node (lf 2214830105) (lf 3424553) (lf 2214830105) (lf 2214830105)) (node (lf 31339772813353) (lf 117659019165736) (lf 31339772813353) (lf 31339772813353)) (lf 14027432137) (lf 1925227))) (node (node (node (lf 1679533) (lf 9372026984762366017742) (lf 1679533) (lf 1679533)) (node (lf 57727649128487) (lf 3424613) (lf 57727649128487) (lf 57727649128487)) (node (lf 139100906021021) (lf 128658162139236) (lf 139100906021021) (lf 139100906021021)) (lf 122610245066907)) (node (node (lf 810733704834072708) (lf 16712114409) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685025453) (lf 12214255621) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834789) (lf 12080021521) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 131407143526599)) (node (node (lf 11476967587) (lf 3277107) (lf 11476967587) (lf 11476967587)) (node (lf 8120639529) (lf 126455917625396) (lf 8120639529) (lf 8120639529)) (lf 14698602707) (lf 131407411765419)))) (node (node (node (node (lf 1597575) (lf 132507057873069) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3440961) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638710399019) (lf 117660227125306) (lf 34638710399019) (lf 34638710399019)) (lf 5839052823)) (node (node (lf 139273) (lf 811091) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 3309935) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672815) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 208915598639164) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040468655) (lf 16643981317) (lf 16040468655) (lf 16040468655)) (lf 118211393167559) (lf 59930430971973)) (node (node (lf 12684861589) (lf 3178773) (lf 12684861589) (lf 12684861589)) (node (lf 9002857885867424645268) (lf 1966097) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906611405) (lf 66527500509225))) (node (node (node (lf 188423) (lf 9298240007368015970476) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3162443) (lf 56627600613411) (lf 56627600613411)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (lf 8120885333)) (node (node (lf 5570256915) (lf 1859795) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (lf 4094042145) (lf 14967070879)) (node (node (lf 88520954929289) (lf 17114783983) (lf 88520954929289) (lf 88520954929289)) (node (lf 797232803100295312) (lf 12482723847) (lf 797232803100295312) (lf 797232803100295312)) (lf 110514274869385) (lf 134705812644005)) (node (node (lf 10805829787) (lf 3522847) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841239) (lf 125354526933016) (lf 105015642841239) (lf 105015642841239)) (lf 14966972619) (lf 136904835899561))) (node (node (node (lf 630801) (lf 140203907735783) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3342681) (lf 127005875298467) (lf 127005875298467)) (node (lf 68723570860061) (lf 16107880534) (lf 68723570860061) (lf 68723570860061)) (lf 52232909840411)) (node (node (lf 29139004497941) (lf 17114783959) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 57349) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 1827025)) (node (node (lf 10404368998033204142098) (lf 2072817) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550840499) (lf 1966087) (lf 12550840499) (lf 12550840499)) (lf 58829979607107) (lf 13208364209916567371846)) (node (node (lf 10805813401) (lf 3195179) (lf 10805813401) (lf 10805813401)) (node (lf 3825655833) (lf 128654135607336) (lf 3825655833) (lf 3825655833)) (lf 8855378520966094717072) (lf 59930565173323))) (node (node (node (lf 647185) (lf 9372026984762097385646) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1135011022429913260) (lf 139653278580836) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 8191345281055680184474)) (node (node (lf 30238650343447) (lf 1121531563521933496) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 13422362629) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 7181459523)) (node (node (lf 1946378261) (lf 3178761) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782356) (lf 12482723857) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173398221003) (lf 9076870068535266394310)) (node (node (lf 12013854883) (lf 3424565) (lf 12013854883) (lf 12013854883)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (lf 14698569875) (lf 8781713157805590528170)))) (node (node (node (node (lf 873787397950718084) (lf 139104127639757) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3391811) (lf 125906229436579) (lf 125906229436579)) (node (lf 11584834534455803985946) (lf 128655343566906) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12617996332616565440534)) (node (node (lf 1187977) (lf 2023669) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 3391859) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 1135028616763637916)) (node (node (lf 7896026205551489900678) (lf 16980484285) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 17046683653) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 13134568226422340206660)) (node (node (lf 1302559) (lf 3211543) (lf 1302559) (lf 1302559)) (node (lf 30239992635415) (lf 16912449553) (lf 30239992635415) (lf 30239992635415)) (lf 7449747535) (lf 128108608659657))) (node (node (node (lf 1237127) (lf 69826438324327) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 3342667) (lf 56628540137507) (lf 56628540137507)) (node (lf 9224227824150620029082) (lf 14630469716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8120885273)) (node (node (lf 12013707411) (lf 16980582645) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 3416479) (lf 129204361715875) (lf 129204361715875)) (lf 1441185969645944864) (lf 17114587343)) (node (node (lf 101715631349897) (lf 17114718399) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466419) (lf 688135) (lf 1466419) (lf 1466419)) (lf 128107132035269) (lf 9003074085041039229092)) (node (node (lf 12819095707) (lf 3178789) (lf 12819095707) (lf 12819095707)) (node (lf 7010591510958326464662) (lf 136349643374616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040845519) (lf 132506789159081))) (node (node (node (lf 9887797121271134814212) (lf 140203907735727) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322021408760414342) (lf 3490139) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8389107757) (lf 125358956118106) (lf 8389107757) (lf 8389107757)) (lf 12765570287405265141786)) (node (node (lf 83417800140907063963435012) (lf 16577650871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 1089553) (lf 4094009381) (lf 4094009381)) (lf 14161633475) (lf 14832771233)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388643) (lf 16912449543) (lf 12282388643) (lf 12282388643)) (lf 113813212455107) (lf 13208364209366475784230)) (node (node (lf 2885984291) (lf 3326251) (lf 2885984291) (lf 2885984291)) (node (lf 66524279136281) (lf 139649252048936) (lf 66524279136281) (lf 66524279136281)) (lf 5704933443) (lf 13355938164705535475754))) (node (node (node (lf 647215) (lf 16175194345) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 3539303) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (lf 9224371956382669815962)) (node (node (lf 47832447049751) (lf 16980598971) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 14362001413) (lf 3288719399) (lf 3288719399)) (lf 1026932878448541828) (lf 15369789635)) (node (node (lf 6241394717) (lf 3244301) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447589) (lf 688145) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 9076870068535266164902)) (node (node (lf 8338730055520019054755) (lf 3359031) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136901614297241) (lf 12214501430) (lf 136901614297241) (lf 136901614297241)) (lf 51132995625029) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c21f4e5f9b66245a72ecdb3125132ae65588e69cb725645cc4e598de21d5a72bc34106e939560a5865a9c47140c7114e2f8142027c1e583d907e238bc5ba4e539c5222f2728c20d1a1d393e45e84dd0a4d393610687229c972de45ba835d087d39263ce88769c8f1ffc38f4e458a361ea42a54e43847a1d62720c48b1b5e38fe1d08e3d959e38ee5578a029c732b3c71bcaaf14f538d641e87f3172938ce38187f29c63033c3064e2f96d238b608781469c570184570810f022a03aa714c01900361c32713c20d06f9389641e88949c4720f43ab4e218bee05ba70fc3fd0789387667787209c37095c3c04e1984ae1df270bc5750cfd34be46b8d2e9c2b1c3445e4e1395aa286e25e897392e6286a708c83f0ead383e1a483a2995332a45374e0d8a121d6a705c83f0eb1139e273871e8bcb17944ae4e0981f6381e24083a29c0b200448a4e03847a1d6a700c6eb100613ac38f4cdb8796334624583a692c32ae44b0496392c6139466d49df99a202024b6c9df0ab225b451f4dff81f60e926fec341074537ee3f287df0afe15626fcc801197537de41f8dbc9beb112425e4df384661d626f8c3e5068611241ba4def84021ffc6874ded84a20f224bdc97b00bd32ae6558aac9bd71e44274871e9bd325445cc495f88fe10f24aec95f12b9379e22e89169bcb036c1bb4d55920e17bc6aa4de3810221344c78a65152d28de55b8a3688f3134c2c484fe88ef11e4035847692eb245c55d8975159232f26f0c0c50231377e12882a69bbb09543be4ddb8bde1a7a6ecc85b04aa1de26e2c5231b89375e2c984f89bab236c2f885211ba61ddc319885b10b2045c04a4dd3803a14843bb877d10b6096a6e8c59309fd37366e68c709b9f1bec3a14dcd986a1e545ec4cd999b230c43ca8bd499b31e1c3c48bca95071a6466c465392362aec4ba8a83153a1f74329889c9b3f14643bb49fd93fa367c4734dcb848e0a926e4c2490789371e35c85170c61371642c87769b8708cc3c04dc184ae0f126dfcb0f10022c1a6dec48b125536ee57f8db98c6e2bea6dbc6d30c5936d64898db39a662aea6d8c9f906f936be245892c949f2abc5274a4d959629326d6ca7714d536ae5858d2b160d36a6455889f044a1ecc39f4da78b8a16626d2c5090ead368e37e88bc8b3f232411287b30dfa204c39f459d8b3a167a6d0c51b0a95367e4b98ab494cf299c4c8c08112da26426cec4530839366e6c389289b3322e43fa4d9782da19fa6b5c5ef1ad5365626885269b2721244944d91920e22f26c7c3f911ed36360b684449b17209403849d392e6274a6c4c8131129273e55789ce9b0f34cc5354d8586fa360e6bf89169b032b244ba8a6b0e4534ae01480271a5520ae414882a9aff32a44fb4d7d8dd21d5a6bdc6e90eb535e612887789aef0d7424f8d5c9aeb29b44e64d738a361dda6b8c31f012935be3538845126135b64fa8a148b3f167c49449f5957e27d26b5c6b10c5929b655f8a6c905720ac03849cb9986272a4d3ca69134d35a641f875e92df25bc5564d6792561d3c4734d6593c226a655b89a89ac71f0469c4d61838e12c26afc92d0b5624aa6aec905087d26260408157131226ae55c89aa9ab734d44964d5988d610fa6abc8d306aa0fe41e149d1889a245a4b8c97113a13556361856f0cfd354e35886789aa320bc0384d4f8a4218ca6a6c9171a972aac6a4cabf1579351e35e862c9a8b330c4f94d4391fa19e26a0c6a10c5934a669489d09a7f112420d4d3d92e627f269dc975159224aa525c35507ea0f124fdca4b14d227ea523cabf148d34e6461840311ed27e653889f89a6f24ac69acaa91a672b2c5644d3194ee2aa2697c6c50c6534b628387569a571ba43914d2995362ac24e3caa7138d349e20d8a0992ea2822692c3431a47009c01283789a43293c5578ace9a3f146c3be4a31954e28c268ec5030ead33b667689f49a37177457d4d1986aa234c1fc83c49a2f236c28d87a90efa22dc3174d15935e276e54a89da9a270d0c229837494ef2b2c53b4d1189d21c8a687c6e90e4104961a08ac9159e25d44b789f31426280c1bb84bd024a0e8a686c7430e7e165441380709a171d0c39f859509f133de2de8cf69a130b0c3fe4d0784961eac3be4d05909e1ff2681c8c31a03233c45e4cff8dd620043ee4cfd8dd6200465d87dd19f72aec67ccacb150533de191809499eb1bac3f24cf38b1a19f2678c8bb085e19e2677ca6d19db2afc5554ceb940a29f654d8a7c99d308043a24ce791ae128c367894699cb10fc0e3867899c705b433c4a7192e229c2670c0fb0745337e11e83a099bb235438188bc99b725840054cc98016083c6644cd98d2e01c266bc46f103d33563fa87fd05ee16340384cd3863e07fa668c98912fb017c4b1897c92bb25740054ccf8e1215c43fd4ccd81ba332e0058cc980be257455b897a998f0e84662caa919872b2c4ff481f9042207c0384cc18ade1b2433a4cbf917222bc64d4cbd892224aa65dc45d122932e628d8628996f144465ac56b09c132ce11f82411963002c040896115722622657c989010132b606780cc9957244c654c96f1581329e26b84d30fe532961fd81469947092c3be4ca1821e18ba64dc2510ef9326664c8c9b07b2089464fc3ef178d32765fe863b1801326e1e5838f19330f641f28be0992f322c638878518f5) (ReplayFast.packedGroup 6 0x14ae021852a8a4f010c29344fd806213f2028c03d00a1339e4828ce68baf02942eb40ed805a03b2075c02d01d503be01680ee866f028c19b433b81460cea19ec0a30679076605081d8809b00f4026404f807a013a67bc04319ed046601f8118823700fc08d411f807e047a08ec03f02390986020826084b7010412d4121807e048227cc03109f103c601680f08673028c19c4231805e08c212fc04104bd098e020826284bb010412e4ccf920e333a27fc03109fd13ee01884fa8a0300c4280422f805e08ba115c02f045508b6017822c845300bc1144f0d805a3c326dbc5891b6d11e601884789ebb0b9419c4f5b86ba3b5a7acc06f08f93d5e2b786749eab15bc3fd4f538a461e027a8c56f0fe53c867908c289e9f15bc38188630fe53d36025854a9e9715bc2e04f498bde18a2776c7b71dd92a2654d8a889e8f012c0a44dc591b637126b9c8db1ae53d1639f84f7106d3d0e1ba89f7955e27da7a0c8db11792a1655f8a849e7f146c2a14f3d85660c9279dc4f70e813ce655e8aaa9e6f070421f4f358bc630f2799c815102e01c2798c2bb0879261e4c380809e5f158c3f94f2d85d60b1a795c5930e893ca62848e589e4f119448b4f25861e0c341d04f2383060dda4c1c05f14ca260a790c63b18793c7e4b788e69e3b06643724f1b917610fa78cc7ff0e893c5e28186289e2b1ba46204f138d6218a24b0c961001536666cc843c94572a9c5154f1186020bfc1d04f0f858210f2514cab914513c3605e818b01dd3c2e0f7822e9e13140c2a54f0783ee07d421e4f05916222e437e8701058e10f2781c04b028d3c06025854c9dff24241634efd888e2af655f8abd12291d1e11f86f50eb11d063a088a30e8d3bee4598ef9915218b277bc83f12513bd62b486749de70b0c21e462b915a18aa778c5910a893bbe4688eed918223da775c4f30e793ba628986289dcf1b144a34ee58bde22f2771c63f17613b862b684e09dbf178c61f4edd902a1fca76dc4f70e79362e222843d031a3352419c8271b1520c6418806f1065394e0658e529db3241c3fa4ed784a20f0276ac8a711ed3b4e1a48491083912b612b83c8895701b40358834878f12b404784aa877f0f1c45783be9af323746bc4ed189323b3e356892c9c331c1c46e8e189d9b1d7453dca7b155e2b3c4954ecb8a4a16bc2de88949d93127467b4ec7887e10ec484831d058d3b1667683748d371a6c34e80709d8701b403784749d83071c2574ebf8f0a239c698875a9d7b0e4c1c7819701d53aee481890b184d3ad62268c1e9a17342c01887429d4f0f54751c3491d4312041d04a9f953e2272743c2190e7d35c60208d709c9f1ebc3a34e4d86860d045fd49f9841a27e47284e43838618ca71ac6790cf6137c2ba4de98dd21bac63c4987956e261a4fcc9f906e936de26985749b131d5c6d6871e9acf0f641d14cdb86860dd25ccc34119c12e56400891294932abc5244b8d86ba22f25b6cca90e4129be5578a6e934b2abc4d24b259d6a2b42564c48b14692ab63f8867e946b0d046f383cd1d7501960328a079cb62e72501c6e90f1239321c5caaf146901965c28ea30716237c03285ef0da63a9a1c5c0650bde1b4c7438b7507b237a45d2848b071527fe378883f1c850e2e1c580f317222dd46f48ba517422e6405280a3010a020c4ff84b114062b0455d8aaf15962ab456488e7125637dc3c18785107a2e546c48b8c940722a445788ab00ca1a04489891713a2379c3ff844716f22dc421f866b1c6a239c3c2878d171a36a45b649ff80ca17bc6db438b97222dd46f48ba517422e6403285ef0da60214041868119b612c41ec8ebd0c5a18a45bc890b14062dd41ec8ebd16f202940518913122e379c3ff844716e23a841ab838b074e27fc5038acb143a2aa456a88e712561e0c712438b9722028c050809f164a021c119823d16da1004153829f02921efc1c58e4e99b72dd46f48ba517420214041868109620f645c086410c8a2df45b48ebd16f2336c223891714072b0455d8aaf1596280c5568ac91ace0e9a75ec9d106923aee5608eb99c760e8a66dc3d9115222bc44f88ab1bd22e9403280a50142027c0308ae10d0210fc335816d1c6a239c3c187850f1a152c5c68b6d0c4e336c07781409d6f28745034eb594fa1d5a70bc01b0186385a759c7f108893ac6064816e9d5f23f440c8e749d5b1bec7544eab91b6006c29081190c653aa61aa88c911793a9e316810f1d4d3a1e46d86290a363a1c5be4ea796d219145c04ea5955a2abc5678dbc9d471a4c0324ea181062c9408c8de1018610fa74fcd3512513a76744892c9d3738e44944e9984961de2032c06100ca3a3434f4e9793a23a566a588e69c6b122c5558aad157e2abc55e8acf122637dc49587ff1c69336e051809f044a1cfc15482a30ffe0fd4119891316ea2b0471d8cda9d271bf4748c90911793a3e3ce87789c9711fc24584851c953a364ab8b989d1724ac744cd3511cd3a1e3208b809d0b235c3144e8386b622f2740cb6d08022dc273fc485125517e600c801d0bf139f637587209317262c0404e7b8f361cf273cc447088539de00d816d1c2d33ee67d87de9ceb22ec2b88ccf087219fa739cb851ce318dc5c04e6f8c6e2e12736c8d70c5939ae22389169cd3114c48b4e038dd2380a733ca77157539965638d3d06e9398e43b87f29cc3)) (q (ReplayFast.packedGroup 6 0xae476c4fef8bb627ba7f6c34308a23fae06e83769fd3005c00980409fcf1f7c2bf87e49fc31bec4098fe09fcb1bf440e87449fc71bec7f0c79b0e7d27f6106879313fa336a7efc20d0e4d262618489889fbb16dc6db4fdb909e1dda7ecc3e9089f0d0c227460386f2225c30187229faf177c2f0895c9fab3f245108fd38bd625927e8c48507de3a72650c8df19413f3e5c78b4f13bd3f363cb8c2e9f97043c3164fc98dee3f1e2f48a209f8b08ec11b8cb09d3f3a7c4734fc39be209d425d4fc18e861cf417a82289f7f043c1e1444f889e3ef610483749f7728dc4bd4fb984b600740f68d0a9f6f25cc56a4fb5933626b27d9c49107453ec6378883f14422b344944faf8b7a14927d6c6fb0f3a233c3bb4fab892a124c4ef4fa991720f0a7d3c15319953e964cd897e97132e2400b8013002a29627d1c34314413e867cb81549f3f26844c54f9d86be09727cdcf031f3328845664f97935632ba7cac3ef07ca2f127c9cf9307ba0fa45f04f93978a0f4c5e34b2388922c8a7c8c34907413e3e15a87f89f1b1b3436780169f1716c42dd854a9f133dc426e862e9f0f120422684ba9f0b0b0c6c543df87be2f1c1f98baa87bf0f7c1ee8ba69f0730244008c049f0331dc3c98bde9eff0c7419081fe9efb09543c04f7b85863ccc3fa4f799e661fca7bbc0930b6e3dd63fe8af505893dce3d287769ee3010c01f862e9edf071408f4f6d8b7614b2705c6f11c153d767ae8f6b890a24b27b2cf651ed332244008c769ecf07040b74f6599123d6c63b4f639bd23d86400871e9ebf322463b844d1c093d766d78bfa9eb71bac38f4f0b990620046384f03892224b2755cc1d180e0d24248841a9cef31dc5ef8c811c0630426eac02f005a0e4a6e9c70b06b222f26acc87f110e1fca5b2c70911792d860e2811a96bb1c143bb4b5986b222f40f9838e80a3027c0284b5596aa2f1c1eb8ba696ab0fb41ea8baa96a330145988be0969b1c245a4c70b003d2d1608a83c2968301b40b74b3d808601043c04b3994421d6c30dc61b07492cd63f98af510752b860f78ae0966308346894b2d87260e44179822a96531ea447b4b2386860f841068374963b15c42704b058f6a23da57ac7f305d61ff2570c2e704512b761058d0e93f31e244fc4ad98e0a3752565c7051ba52afe2f88eaa9573242c73b401f962a007a553cb01154d2a9657e8aa495472bc45514aa1963a2a8254fcb19153d2a765908a9c95372c4454d4a9595f22a52546caed15192a065728a8094d32c345344a659612299252fcae914bd296e57a8a5a94b32c1452c44ad91ba12b255bc8ff1ab101264678048812b2b8404a4a5395be294a01ec02b007900ce56d8032942300845084aaf805e3c2a051c311014501460158050809b00ac026404f8056013a011c0970045011e04b8046804700d40114047806a011a04acadd0129005e00b8094802b005404a40138026025200fcb59003d2a9e5a2801e954b2d0400f4aa3966a007a550cb61003d2a7e5ae801e953b2d9400f4a9b96aa007a54acb3d003d2a36598801e95032ca400f4a6996a2007a532cb4d003d297e596801e94b72ce400f4a599692007a529cb23003d022e045801e8113022400f40438086007a020c041003d00f601e801e806700cc00f4a1195b2007a046c08d003d00fe01f801e80bf284402f400b9422002a040ca65010125a65328968947b299451e49b194ca26c24c0ca95130125ae54a896a92cf2a544b34993954e264a4b2caa712c9290e5538a8094732a9c52949c1954e27024d0caa71341266e553899a93672ae44d94a2595722a32511cab91471275e55c89d693332ae44cc4995956e26524eacab713a9271655b89c4933b2adc4ce49ef955e27ba4dbcaaf136d288655f8a9e93d32afc4f44a1f957e296a505cabf141527b656589ec943b2b2c52c41b5943a06d20c3ca1d030d02e650e80b8941f287450749b594d226d24c6ca6913192616534898493e329a452f44cf9536133a44ecaa5113927be550889c93db2a7444e49eb954622722f6ca430bd9133e51184ce93d3287c26749b79442133a4daca25099d0d4e4f78352936727ac1a9499593d20d4a4c9c9ed06a5263e4f88352836b26dc0da4187936a061a4c6c9b3030d02e64ca80b8930b264c05c4081931e02024c0c98d0101017e4c2805e92ff25fc02f496b9302017a005c96b001525a64b4800a92cf259c005496592ca002a684c70b12123422092c3d10249362e4848d8a9b131ba46c44dd5802e37526e9c0171ba532ce01c8cb29d97010c7654e538192394a70bc5f71c2d3aae00b8eaa9cef17dc73b4d999212366275fc6e91d7d39d64838e749ad31bc46b44ec980863b22256c35f09593b5e2038f029d5b23747ad4e5191ba3b5a727c8c11c9d35661ab8d589bbb23747564dd98f123942683c7071bb134163838ddc820700dc0814cc18e063412196c09b0659074604c81d081c300940704211804e0842109c0270425040601b8100848b00e412242438072090a287c03b0a1d13be01484ee89db00a427645c3920e3302024c7071a0d008e0118048808f008c023409d813a170a06fc02501bd33c645a8cf099bb240466e4eef8f6a3bba785c2e71e15028e0518f5c9b2b010c6ca4dd78062375a6e8c0311ba1378601f8de08a5b010c296452580861492294c0430a51) (ReplayFast.packedGroup 6 0xe82898c011001e003488d8a9f006200ac2a68afd225f190457c512d909e4062895c5d50a9938763c9820d1c3a239a894c1c703821102893d11f154d44963bb877d10b6096a891c95515411bb637686ef12b94486034802b005e0a9415483130671447e016802b205144760e586e4a237003400780112233256400f511795460d5457651158ef21e043d48524a2271f0447b511181ba443e27584e5199544364f68aba923b203422f891c9cfb083c73e510b903a206c038510981fa2592883c50b0a1a32c2238c47108e601c2882c4810746440e75b889ca1fb0bcc87e51018baa152a87fc4d10a5943f60c6847ca1f722a4457843f088a0ba423e50f9841a2f7a87bc43f05d211124fcc34108ba27e287ac1b70dc943ce18281e3055d43c6730844306363cb2877c8c9044a1cfa875c45d07c2083487550ed88c2073c26150eb94de27dc39090e991320dd2873c3f911a634641e080bb093a046a872c905093e10f284ad0950e3d438e45288a10cf219fc0cd858b00e14386377834513dd33261038cc89fb71c0c7ed50df88c6203448a50dd8dde0d1451050db87f20f0286cc03b12fa434286bc8d70d9a43564358946a1a706f408c50d18b4e06cc65750cf87460c2c1d250cd84a20ff415240d181a20d1c1bb50cb8e661ce42cc4f75916a22e47ba50c98f26239a863c015002e00fa862c6a71b25430e4278778a1831e5c47350bf8c8e18f462c50bd8d4e24a285dc4d109f142e62ee865aa16f255c63450b5889e2f62859c2d3083533b66768376a1632e9c31b8fd485a7077c16982b0a02f2f3c31b8bcc9ff719145d34fd5979e27f6358901c83c30784109444f889e27f2693d017195d336e0bc9034889f3f542428b9716262d5c62383e108a60d0c66d8ac1157627dc5048d331a260ddc227841b083a24ac6af820301aa06b4184898b010225944ee8ffa99b7114c1a18e69122a1a2c3468d27130625f45478cdb101e2cc44f98a091a66106c20e892b1abe42be0d68309195d336e1a187d513ee3fd41bb80d519b51f565068acf0fa942b637989ee9fab114c1a18b5716262e5c242892d159e2b346a48a0b1cd22454822841b083a0f840bc858513062a3c4bf89f708a60d0c5988d1306ee203c10180ab0fb225947ea8ff5206942ae3558c588fab106c3ea892aa153181c1bb50a78c6e315a852c637167d428e5078ac69bcb0f8c6f250a18bb62f3269dcd3b1425427e29a84d109f5427631a8c3894cf299c35749fd93fa426e4aa8c8ca13313642da852493fb27f45ec50978d7a1ae47f4509594e227aa849c03500722d2c106827a9aa320b46a85091a00a08345c549858bba0d0c06a81531309423e44f88a50c5141c63788a20a09b1bec82649fd93fa41c41f0834319162d5c5898b97186a1214224879711ce2aac55489f5141634cc2278df106ee107420d8d5f1256080c0d680ab02ee0c240408981195e25844ee89af05623f240ab508b9f6e24b2838cc8b186a1e5c7e84fc38ad2175a4fec9fd1f853ae68388c4893fb0d0c6458b57172e0fa4242844921162ef44fe88e715562aa455a89f5141634cc4b98377083a106c6af892b097a05ec0d68309205527f664583e9089227f463884850d420d0c3c1878d18f61bec8468c5711b635cc28d883d0c6224ac079810f159e3ae4605508d8c6e311a845cc8b0c8a311a844c63718953f0e242892d159e2b544fb896f12e6322c1f488e707d23f0c6455087919e1e8c47b505186be4142842c303061a09f2841c2e11229420611e8f90a0ff1bd411b8758a0fb134c2c484fa9e571bf479586fd0e8a1cfc43f87b1194e13e283dc6f712c941e60548102a0ab0c0413e4f2391f63c8a815d05503a107ae0f5902aa04727dc1bb5017841a408c80b50779a92280283ac8c10e7e1d143da84f8a0e735fc734507187ce3792837cd7f06ed2c964248507164a364a836ca4f0c3d2c164608b04a0d71ea46b94d1d8dce3472834cf670cf9419e2da8574a0af415c33a506590261cf2831cae10ff541862fb83611179417e3cd86fb10461cfa82ecc850dd631ca7e1c4491f85416e1af90598e1622f282bc1c10cf941564c089bca0a709643c0505184a60f02827c78d047a239c6628f9088a30d0c228504d8f3e35ca4c4c34306ee107420d80d5035a2622825c8db19713c8e4628819124511462288f22a09316144be504785563b62822c455122a0b5c20d5043901a2b727d9c3491f65410620d841f06a2055a81fc3491a812dc65b88013002e0054546503d821e237c1e1503b9b6624b281cc6e90f121c8a81bc9f7141940d6347896b14c140ce00a8a5ea063005454f4d278686349a7d2cfa501c140be6548914a05b20fc63e502b8fb20ac2814c10f0289336e66d844f204f080c665502591821cfa811c0d506f5349e22782d71a4e27ca810c7db05613f2e46985ef1f95407e53e89eaa03b17bc7fe501b919e1e0280cc7a51ae5405e37786ed12c140562ef85e112c1404e37e873ea02307d41624d4194022b341d1892d01e63502807c5db18b940362408c10a017237408790098a3618ba803c2570a463fa2802c097013609fa801c41d2003052c33c4fff86060c3413c4f9f87463c947cf81029ffb237c7e54ffb9fea0ac27fcc4e90e4d34560ab8d1505613fde3758c549feb177c37b89ee9fe735b41bb4ff18e16))) (q (q (ReplayFast.packedGroup 6 0x2bb4578834914b644d4550834b069a226c44c8adf15b60084230845f14b22444405897f13362594272916f8c1a191406f4a599a9229b456f8adb006200ac008800f004200344898deb0d021a0c3458a9514b225fc2ea85450cea2594281854f09ca27a28a5c00d001e004400f809515da42bc016802f072a111c578800d001e004457c834914b644d45508dd522de245c560896f1a2e452a8b7c09515da42bc016802f072a111c8a3914b92b22c628a3c00d001e004404a8aed15e22be41a48a5b226a2a8457e868b0d1a45cc590848b1baa2b7c56d80211a2e2aac5548ab51a9234cc4b989151256357c49684bd09760c0c0d382dd13bd44d6857802d005e231c891c46b07292be65788af9091645cc5904af995f2375604a8aed15e242bc1e583d91baa230c58c4af995f23adc55a91351a2f42bc016802f012a2bb489183930022003c0068d16a26f44bc54051238022003c00688c911ce2bf458486410f262a5458a914f15d12be604a8aed15e20044007800d074603cc8918a17142a25bc57c8a9f228e227c45288c915fa44dc5845147812a2bb4857802d0022003c006802f0726345e8a58ae50802297c4738793228e2c2257ccaf1074208cc1d180f3012a2bb4857802d0022003c006802f11860e4c201840514be2a0411e80fb161a2a9c68b8af90c862bf289fc683122d448e8919135a2362c62891c09515da448c4648b0915fa00340078011114a227c57883a301e60e8489a84c122e2239c5559137a27e29646b59136a27f0044007800d0bba288437486410c6e2c3454a9009154d448e57883a3012a2bb4857802d005e0e54223913e9f7b11647de50a988b20dd416cc2d9097502e606a80b89da3227c3164b018582111211cc5a70ead0256034806706d23b4423e912316420034008800f04722a9c46b86bb16022b948b790a915e242bc0348011001e003423f848114b6241421e8095128d45be016802b03aa04340a050a995e20d041e6800d001e00447688aa108ba2c045728239154e448c590916f01e60e8c51a8a0113ea42a457e516f91ae1174016802b0022003c00681411ad6072c57e8a59097a1a0c8b3ca151a92379a891c00d001e00447688aa108ba2c04572823915e20d041e68adf15b600b4015848b22460e8c0798141039612f450b8a1313ee34cc1bb892b1abe12640548f9ea247117456f8adb0042280471d8d4913ea285c5678cbb1bce0dd48bc84bd125a24ac6af82e10b0a05fc18181a713bd3b460068011001e255c00f4d5d86321fd2693c323096108e68ba823922cd2a5e16084a1088908e611c8011001e00345808ae522ea183c8b7840714be2bf42ed8af106820f341b4806900ce122c8918aa108fa45f44958d5f1da2349c54b83a09a4f2b7c56d8caf144a11740108a011a9227d45108cbb122e0dd43e88d2705c21a2c4074a978022003c0068b0115ca183c8b7840714be2bc411e823515be2b6c245917d1abe3b440408a97195e24ac22e8341079a00b401580210746357407e814112c2072c25e8a171fea21328bec45d09160d041e68acf15aa27dc71d897306ea0e848bdc26722f140ee34186a32076379a891c95522e908e6008800f001a2c0457291750c1e45bc2038a5f15e20d041e68487065208e41d08e3b142e448c8bcc45d097545de1638442a2eb2bf4008800f001a18dc54f50278412409a7f5c45b1fd545ce4a88b14a2e30c9c119802b005e1e0c13782a315d137d61e684811be9025618e809510ce0b1a6aecaf10c1e0d041e690af0022003c00680f3024206f41d181c30902122c52d8d5d164145be016802b001a05140a481b9024145b65608916a2d71eac47b5169925a357c5334b018022003c0068b0122962a7a8b2c94d16292c064aa800d001e0044550845d15e2459458080fb06820f3457e80db06ee27cc66183a30916459e4a78b20a2cb2bf406d88d115e20d041e6916522ce0ddc4fa894f1642122c6a051678022003c006845d2245459657e91650022003c00685ef14b21a0c8915165801a003c0088955154211745788341079a036c8b1c37713ee45865608de6a0df41bc48a515f84b61e028aec845130d451e018802f0f061e348a3495f8556257a24cc4990746456e0d8892ca2b3202c7ef91578b02244a8aac0ab02a9454e18c82c6a2a3126407b83a2a29f1efc895c031005644aa8a6c00d0022003c552514b8c8a2bf28a4c989206935166a28376899313242ac514582d6451433f51479b9e2c328a2c7ef0889450e31b8aa4a2830f2c14f513fa26a12f20bec4c102fa12ea89ec8af117618b2898c44d122944be3228aa4a22f117406a8376a15f0044007800d003e0044007800d215e255c55050af8022003c0068aa5226244bc55a89731552330c6998aab141627d46a4911712a22c84008800f001a0cfc56f8adb004242bc52d835706ba2a34578845d1bce32ec24583a307420dd425e817f0d1624ac6af81a3061a0b844ef50af95be2b6c0108485089a39fc4e890451abe107420d84bd02fe1a2c4be90aea26344bc5548d3312a22c84008800f001a36bc4968aa3090a0d7452d512fa22e0044007800d22362a7c473878322622bf42ea912ea22f0044007800d22362a7c1f283d9222d44ee24b8f25125544e616087f4a26f18dc5805135839603cc016802b0252050457251338916) (ReplayFast.packedGroup 6 0xefa903c94f173a18dc05280a1170a019435d86e4a40b1964489854f0ffe1fca901c1f5088948062fa88bca3ff0f5c06d845d068235148f951fd81b60df28fdc5f702da242c33c51f9843e0e525b4c84b1255281e503864516d147de45d85f301d60e528fac45f097547ce2458ce0a3e315c433a4c9b8f42326a8f7c9b903a139ce05280a10dca1ac473951ed872602ec68651eb89ba149a8f4c4dd0a59479e16e84baa3cb0f2414683c2a3c7073425e51e182da110a8efc8010e4147763418912a3b7451c25e51d989ae13fa8ebc16d0cf947565388ac31225474e6778deaa3a3178c7cc90aea39f259c1a951cd8292051c05d8120a3971ffc44a477f91561dfa8e4c8dd1179471e2a590ff0a99471640d84f50fe616f427051c386ae0d548e0c44d17f546fe23583570879186e44d861aa37b2fec61389ff183d46ee1e2895f078546e60cc8dd7236f006c07551b592120b0c3fd51ad87260e3c0cb91aca3670d5c1c791b188ce11a403851af91920d643808393071e1cfc3a181970b2a46b617b807099a71c2c3f482f519a6362a8d5c36306ca2a8a8d4c4a1058221a44a388ab0fe9469e3d58d38a34b22a4457843f088a066c174807095a7100c202804c93e327c456951a38e021d128d0c5f70bea2a8a8cfc597033601c27e9c5e91fa546760c48170a33719d433b890b036e06240b751998baa1e945ba88db0a363cfc8cd919d233213fc23c8595233e46848a786bd0dca06e431851a190b21ae42e0519f90b61dfc1898894a33b466c5ba87a50a36175479f91991ba1466e5ba87a50a36175479f91990a96236c37d904d1b8a1df442d914f0d7a18c40868113009a092c01e519991b600742f884d716ba18a43be885b20513e8632f8659035605e47d0519794de27dc8748722a32b1e9c8c9c24f0ef1139e40584e6a29f2dd400a8013002e2a8a8a6c6ff0e022a8a750c92b1abe393c1818cae872f30947508c0e871b0e5c453838c8e4f00a40138726a26f23743bc87770a2a095c021512795e20d2c4b24a9180be2a4440751218e2a43a26e1c491197a0e8441e8dc2a23f031c5b0511b96d2005400b80131501442e1a083cd0741438e45d88ad07820f140e1811a81db030407650c798a6420460b509787260304686400d801a438a238c00d08e140a60069096a00f00348634d51801a35427f4c00d22153e2600690069f0b00347f44f7b801a3dea7bcc00d1f09022e006808a9ee300347bc4089801a022201fc00d007d0236006808c808300340204f33801a3dc2021c00d00852cf60068b3c9d8b00347c44833801a20ca34dc00d0d35362e0068d8a9d7b00347994d0d801a3af2415c00d10552a0e0068a8299af00346864071801a01c266ac00d19a9207e006881e9997003466b4cc98336063c22049f9879e27e258cc63b15292c363518928961316242b94afd85de0ce2576c18d02dd2ba617382c495cb0f4c1a08ec511cd1b6638188d50f010256381806791b61e02018c4eb09ca3322017c6e900560084016802e8043343c56e8020805f3f14657827905ba25f2016c23b1ffe1d62015c20b004308146654011840e0d141bc400f822e0f0a006c0950022003c006802115da00ac1fc83f7226e2a7a015c02115da0254016802b0022003c006802f153e2bf4322863715ca40a455340218022003c006802107960f9458c8afd224e2a541f0912115d1008604a8031005a00ac008800f001a453488d8a9f0c82191431b8a9515ca2a9c08788df02820084586851b0c621b642a2402180ce2c24008800f001a446c54f914d0c8a2b9404a8637154e447c1fd8a5f0f2608344738aab14da00843049038a243453c3e09120a24f0254008800f001a190c31a912715c941ce8398d12a323242438188652271463e3518fd0a31b06f408d518b8f4e35e222cc459041e0df28c4c6c70c59461e2938632836b054424181b48043019c584820d14da27d46ec903906fa0de4171845b00412b7e0e780d9030d2b6e2308689122d00860338b0915be00842c184e515b625ea8c2c6a91259460e08b83c881af119406b837ca3031aac6c94d5d84ba0c846ae517f907e24aa8bac32711292b6e56d8021068e0d144ae517384663afa2cec5031d7d02762ce809ca2cb20f476c512b891e277a857c6a3125900be857802d005e230c1c950cd8f564332033c011001e0034033801e9dfb19d42df87f29c9f06940d3892c9bab0ee43194b21862a0ce2588c87f128d019e0338afd0022003c00688c11baa2a7a4afc31f04b9019e033912b12aa2c62033c00f001a0044033801e80d31b9c4588759087a3bf453c4067a2ca2c84006800f00222a848958b1922e62a34857806900ce00c40178e4f0f5e11f43ff88130e86373c65d8b110dce22c45348ac3157620fc5448d331cfe1f7c495895f14b545968959165163145ce04a90af005a00bc1fc8392a2e323d41e0514b922a451e6a48a14a26b08cc1e4512b8022003c006801f0022003c0068afd1bab190454a87b12255345e1a38a20962b190455242ff86160bfa57cc1e503ba0dd217fc2ff09752bc61a685e1144129660548cca812b2bc48b98b21091600340078011012a2bb457c834914b644d45508dd52296228445288c311922a7c57e8b091a2e2aac5548d491a6624b43508b1514b2451c48b4a59948e00340078011012a)) (q (ReplayFast.packedGroup 6 0x18947b7531591320e928d8c06123614c4e17b82f507194c468a39130933326644dd530f8f52150a986c061103e1fd2819c061002e40ca92ac06111ba0f143be92550ef14c2e2dc93098bde19fc6978675031e49ca79bc0bb0231274e48284a1087a0c744a344b5838e3cda13cc3cf047a1e24374820d0e4629ac53a8cc313a634f41d08279096a0dd2983c8af11721df45ae93058642096a981c361003234641fc80bb16594c0671c8ba4a5ff122c49752fd8ff61fcc18e82c4a5f71fcc3fc870b25f30c6c162516b919e45aa97bc23d0f1e1d6a97ac5b509b215ca979c01d0ada0b1a978c0610ad201c434a815f0cf14bbe46787ab0ef1347e3d68d1ea5db04541e452eb84323dfa974c08f01264b9e292801b02354b964368946a4e706f4939488b91161b92971c64117c94b86350892ca5bf148c84752d9838e4b6296ec79b0ef14b6e3cf8778a5b306fc6a152d7914e228496ac16508854b369668ba8a5a71e145f752d18a2e18a2967c7bf12b54b363228be6a5972fd41ec8be0a59320fc5f852538f7e494a963c04b23994b165f2864117cd4b0e2ea86e4937f27144df52c192a22fca95ed2bd17c94afe5f4863717cd4af631d8be8a57718dc5f451558cba19640d69154a573044c04452b7838603324b1c35112c54ad62038f46a5672b3465e52b191864a1a8a2c8a7114a22848a252af89220d241d452ad820a0222955c9131b6636ba954c8a7113e07140e383c2a54f0b9419b52a5816a0552951ce7f1b6644c2950c24b05494a0e2749282a53f09643bc4e5d9cba2e5294ec2f308794a6e0f482b0a5174a2c30641af8d5a24b40d7861ea533142494bc83f1b114a5603085710ad205940b6807119a6022a949d131252336cc7b5528f9a9244c2946c83f16e916966998a1d125a24a432c830f0b4a378a945c63901bd4a267b58be2a50f25645f94f618dd63d82942c4e90a124a0e3c38d88a5032f8c1a48be0a4ff162c2ba527d879a381a93dd10d122549e660d820d17912d465a88bc6a4ef229445092758cfe19d40c7816ea4e7030c0b7527180c2004c803526f8dd21d5c3c48bd8a4db0af421e526b821a18b2934c24d0781499e03088a711460b046c55265832e11f2931c3fd088a07d412e526189461124612525f864621ca92ec517211d35166a28ce0a4b7018400a801700262a8292cc5490a96163c27f52578ffe1fcc7855255838633da929c04b054d49461908f84a49f045c3164f8580c23e12926c0610d9e3e3400a8013229e47ce020803f0791370e1a48dc2889f099422751c58e1247127b1c3d723e53b163e78f6297330f445cc4e7d900a39f25a2c8ab1d8921c61b08b448eff01840c580708ef71dfc3bd486f90de024c43851279132449a015c027005500c60138030a20f00ec8834f2b90263caa7e2c0391f8947162af91c4a3ef22948fb50e786ba439a70ec3e91c393f3e5858fcea497104c7ae4fbd87c23ef256ec78915b93dde2df8f769c231bc47084ec5916e3b12565c8db1595410e3c49042a32b216c8ca4a9792122a5a868c03b21a1402646d90089653233c5944f7d8e0e3df25a2c8df168946fe47f91bea36b1c2c8da4f4f920e3d3a36cc8610db143961ae90e483d70b5c0f5501186324042094c5b502512ba60f78ae8a1a7030c869524980c20054009801714d1367e6cf9246a31b030c8c6524780c2004c00b8015167949165ed825118f935c60308d709f0b00547c2524384521d12920c35d11b222f2772c8df1dc948fe46983ff160948f623f892aa47712447c84ee591fa3b9291cc8c90032087c686523788ba395e1e68e56a46b135427c52338f6643ba918c363117948be46c835d093e0f02916c35511be043c1fb83c4a4570d5468691ed003246ea914c9390ce9489e229906ea44b036c1e88376a44710041c9522188a6245290fc8d5120a22f216dc2df05b609e290ec35d1d25486e0fb825aa4331e7446788f69eeb13647ba521783de08aa90ac8c708d6248a909c0cf0281484616187f49a5f17bc697520f94e22ac4473520784920f0277fc01901dd383e2408e0e860312f4261830106593a3600c81ed1a193a061a083a49ce71bbc0ee87209ce3212c495830b1749272e1d289cb04f5396e72f892a9c970b7417184c29c5f0b6c1964e2b91a636864618d8e974b1ba43ac4ba1846207fa5cec3ff02352e461aa90da971b17bc0424b898bde237c3144b8590021bac7028721088e2e06100838e96fb07b41154b7987de43225bac48b0dd21e2411e8a7b0eb1281e15482a703da08ba094c4d90a4d01860308b80814b05fc25e40a1825212f204fc45d06820dda043c171087d021646f8b8c810721dc76c406588c2018e346891680c3481c5d28e5b173a3a345d08a07014a028404f80850106018c03080871ce22e140328e730dca2e2435086830bba2df45c88daf125a2dd423f8485021e0fdc5bc814108fa0d7478680ef1c9610ec00c8efe97233a345d08a07240e2e9472d8b9d0142029473880650dca020c04280871ce62e2434185dd16fa2e147178acf159a25bc6a48da111ce379c5c8878d1d012df63508e71170a0294050809f0292051c0678e2b0c4a2dd43208daf16fa2b3c2a28a49241b138c306520ba2fa36ba737c3ff11ed368673780a5013e38bc32088e716fa1e0c6d0520987b20e9a7cec3c31f3a) (ReplayFast.packedGroup 6 0x4d4648588a509fe1ed49a8895aa86311bc038542f8d6e06ec372542d8b1e13e2897c8db0c5d06560ca8199002e004c01e9271028244bc88d4d538bde354aa15c0710ad23dc2a14c35712161fd440a8ebd25ab46c496a5427838606f422247f9837a030c09047f78ff222c43fb542582923bb40284f7b92123deaa11c785174a34c447354218c6e1ac462e51f1920e17d48f84ce38bee338aa0fc8b70df65076317862d0b7647aa421c23b10861d62a0dc6bd0d724f3e00a93cea247231c1ab9122a833214c42a9270a543085c95054178f664c72a0ac9511815504e600863717fd50461a889eca80b2184a02540f919222f41ac835b0085503645188b907254f5637d824b27a9502e37d87a1281308646855407821a49c2a02c901128d500e0848632a8031bec3d087789f4f053c7d353998a364e629ffc31f04b54ff636786cd1f094d4e37d9352a7f7041c20853e1894e1b044a3524d83820d7422284b505d20b1a7c6cf8d0d9e1b344a0893d2762493445c9246a7631b3c36693b104b24f8445c835f27c61e029f0c25907924f7c3128f7ca7630d84009825925d93e367c6801927964ec425284a727754ec69e58361128e1dd49764f8da762251c97293e1095a4f8c3198f8d11764ee602083c8a7631294253893f27724eec9d8808d0e0a4fa41dc8780a763401c9d853f988a648849fbd0a308394fd61af8088a7e7279c18053f1849a0f229f7c4a5094e005a9f6c24d077d4fae3d68515197d4fa600b851d1f194f9e253811107914f9608583bea7c7148402153e1822e4e4a9efd18307924bb49c9939f27a600fa9eec6450c822eba8c1c4a723054f6e22e84bca7b310441e253d7a4a21df264dc6fb19354f563d0877ca7a714843c053d1822a18b29e7c013002e2a729e6c5bf038e0c8c00a427f85b20cac13f53cb822a17cc31953c990ca218c93853c790b2216c93853c5938225fa9e1c6cf022e129c04784ad0eea3e3431985f301114f064198894a77f15c497e53bd86aa0fd472853bb8a42148c0098042a773095c383801510d63d4a9dbc19303b14ed600b8013002a2a9a9d9c35507ea18c29d8d329248e1d8445b8632a75f09647c486328abf157c2e0858f09c13b9e4818ee6a75b274420e90018d0240029d5c04d0a954ea615382a505da0ce29d3c35507ea49a29d2d3a5033203aa9d2c0eb00da06449d053a388f601b40c9819b2743175c372539f8e0e1c1401f539d9a1a03ac035822aa7371de412c8d9ea7331eb43bd53978b5e1492765c3371d954e566a589d0a72721ac4369270a72301440a3538f9192089c8d687449f1b3e342f88632a71b145c315538b80a205129c4c49f120a251a978c6b725e14e1e42a9385866622528aec84722b938b607483908c63094446e83c48c5718ac3184dc791ce18dc3208c51185e371c1f78bd29b8f012c1ec8c051c5a237c916810f03aa09346e38f84a707239c31b83d307d6314460289fd176d4e06448888705f14dfe119823d245a3012824c6790cea05942b48070937f117417f84bb06ea42a41338245137e084a52cc48b0ea21bcc52c42dd88ba285c5608acf22f212f465d8de705ba3a840bf9048a6fb22cc45b87fd15ea40429bdc5f50bee29a26b6cd6d06e94de61ff83fd00993cc6484846d1e614dde3e0937587fa23da9b9c3f506aa46b29b8c3f107b22eaa9b7c3f117754db687182490081296622e83cd068224ac5678acd15aa27dc71d8d4912e60e841d18de7197642a41bb8af90306161452c536b917e23fc45e536984321d0a9b3c83f1d36382a9b2c41b26c70aac3fa5361842e0e3a7d7c7791f5e1df29afc2bf00294d7655588e6a6b71e043bc879f0a494d6644786e4a6af0f142585355907e314a9a9c79f1b3d4d46491934f88de4d362368070a69715444ef4ccb916622dc68487f519960bdc2c6883a99f71bac702880119f54d265e7879318a14d1e45988ad116e21ac4a385bb0f01435645988ad0d7e43526f1c92b1abe378a8f3c2e323cd0b6616f82d8a68b0f541a5823522654d0e15b843ca683239c99fcd351cfd4cf61e583931f254cee429885500254ce699c87090e16297a99cc90726421fec18e885320654cde45b88ab19714cd699a8bd30f1a31b299ac7850f262f52669cc750f262f72030c06119a5467e030919e95a7018456951a580c246928d6c061235946ce03091b2a35f01848d7400d80c20032238c06108e140a60309028a00f01848034d5180c235427f4c0611fd13e260308f889ef701847bd4f7980c23de27b8c0611ee10056030801480270184009401780c2005a7c6c0611f1920ce03088329d930184764469b80c21a6a6c5c0611b153af60308ebc95b3018456c482b80c220aa541c0611505335e0308cd6809b0184026404f80c2013a67bc06119ed01c6030807099ab018466a481f80c2207a665c06119954cce9588bf5119231ca998c5df0bc232ca663c78d047a331c473532f80c2229c450843d087e0aec0b28070a65b1e141078d0f05c60dd2995c7a510b214643bd532980c23e140098017002a010c3bd53278dd21e1438f4e2d87f638b28efc6eb23bd4c96179822e9f7f0fec7df40d187c60342991c6ff0e022a7a818c061002e40c2990c9070fe54c7e4b0897d068a3ef298ec061044a232487787430b2a46b298dc63718b94c662458c8ea62f)))) (q (q (q (ReplayFast.packedGroup 6 0xaf40ff52cf8942128c00a4ba1a0d20d8c4859435003a11fc271878309fe11e427e806d00de46d42a08535259e071c9e680151ae20af4250849b2956530c3e087bb29a24854a638ba0a9a31a84a67cde9191e53044968acf14de1c7ca64cf0b1919530e0e380150936128415e8d710d4246d41b1890b003211fc3c194c3242a03bca6381ff040208c414b87bf0d6204840a28c47191e5324a658c59299b18e45df54cba6e2239aa64cde915562aa45368d330e4650dc49754c79216228c45b8923085219f2a61d1b508fe1e0ca5a94c30f7e531662386370d62315aa61c78308fe46d4a5a86a106c6242ca57820103fe228c45b867d085251444968acf12de51ac47383cb071d514664a8c7728a250baa55c7a50f523df462388db29214b3e8da8363121611fc3c194470cee19d40b58437116e22b42f780151ae20c8c250849b03fe3df410092cf0f821eec6478de9295653065e98c6d18de30148bf94ad9c7227faa55c72314d634cca53cc7b22fe320a967c783259e5296a5a8de9295a1c8c5358a711a6629dc558942f125a5284a558613188a384462154a196f22f3aa17cb7917bd41a600e8019285e22c445b872b09fe11e403690690ce950bea1a94a50a7e1e0ca5387390f3e1ee43da87b1294236dc48394b3285e0052a5fcc15297b19145d654b386460c6c3fa54a188fe5284a5986a1038e00546b8831b03fe0cfc1ac835f0d6a52ec4968acf12de51ac5ed8c23089e2fd2a5dcbdf19262fe41f48bdf1902324c6638c10a96719dc0af80151ae20c6c0ff88bb116a19d2a53d435294a14d400e84e309fe11e4a51806d2942080403780190f0600540b783230cee4c8435094a7296619f445288ad0bde3df4a5d87bb296337a423f8c8f125a2b3c53794b0a97752ec49189570f8a085c76154bb840211fc3c194b8a96752cc00a54b99bd252d4a5686a10e4629aca5bcd33125a5086a108c4ca9670c8c4548f7d0d42080423f8783296608c43e086b11bd223f4a568f5f0e4552d6a338c92a96737a447e86a104021e0c10b94af0f763d7ca58c72318e13d7e47e8a6b14e234cc561892d1d763d7c64a54af9bd21a843c186b1295a1c8c5358a711a662ac44968bdf16f2324aa56cc4118a231dca55c63728cd52a65358a711a662ac449688e71925529e00c816f128219daa52c01d09fa13e4380873900da1624a50d4a12947071c0df86778cee22cc33d54a1802a35c4a50831b116a07faa50c019002a35c40b7831b0cfa22ec0ff549f894e129400a549d831605baa4dcd3322fd383662e8c811c1a30eaa4cc1890dc9525e1a18d9ca92b3c2c9108bc91fbe306aa3cc93b117951d645e81ff11b20982a1ad4350126024400e94790e021ce4a3a85610b6a16dc83a84f90f6212bca3b9493988e52468538c8aa91f05140a3819101dd52363788758a917311c2ed8c56a90331143788c42a8ef17bc7425475a86a51e40488093290212cca3a86b328ed522660b85db182951dea3b8091003a0064a44947f0cf55226048801d003222cc483867710de05bc03684f90a6a14fc2e05487803a00642f788df0cee05bc03684f9290b14d4314547786be1ce43808093003a3d3c3cf825709f207fc03782c8a8eb0244a1a9479003a00643d884f900da05bca3b8091003201b40b79474a9073254643936718fd5206a1a8091003a0064364947b28ff05bc036818928fb13e429f86e4a8f350d404884790032007427f806d02de51e2a3dc9030d9219eaa3cd47528ef1acc33d547591661acc33b54739bd229bc71b872328dd51c66f4946ca8df31bc6288c6d185e1424708546d8e463b145f8820d17ad51ae7c988e6a8d332146398f611921519e6428c7318fa32448bf8d871d8951466778f64a87750dc495502da05a3212a1bcc6f107e31b2a1ac6b3286e50d43d8945110fe50eaa1ac6b3003a50dc23c887f2869519664a8c9317be31dc7b48e1d17f1514e11e9366a6c3100c9b0544988060e3a94bcf0b191e31ec6418c7118ae517c94b427998ea31fc5ee8c0f17ee0d0413c4d018e0e3402a1bd449286e1ed43599452a8c7323c63d93671905518661c8c5b0c7a2f02a2fcc7b0a1230d2a2ecc3b0c7a2f0aa2dc26103fd50dea249437003a13fc23c84fd0b1e14d43d486b328a937a66f48c6f0de231b2a2ccc5b1896515e31c8bc0a8ab46d443785c0a8a7514439c8701286e0d8c485801d09f250ec2c491b50cf621bc21b876903fd514639c87350e020d8c4858093003a17bc04288bd0cea19e446d8561086e13e40ff87b904c1513e6418bd918e2322c5f986eb1c3951263599437003a51244ad544d8d6619d2a25c8e1117950f61c78395080203aaa1bc3631216024c00e849f0d925124a1e94370e021ed439c879d0f6e09840ff84f9086e162433d54499216511c2b0934f2865511e48586750cf622942148922a87b50f4a1b544597d22fd4a1fc63b17c950f639c87350e021b2424f83631216024c23f8783127e24ec45e85ef287614fc3cf87b909ee1b9413081cb03fe109c15b80710322075c1ca943d287e32446078c7f17ba510e1f294418682331aa1fcc8b1f2a239c55a897327b550f65d48be90c7e2fd2a1dc7390e020d8c485801d09f216242c7867b0b8210dc29494398eda07faa1bc6c9003a24fc23c943589fe13f42c785350b8150ce491873509fd) (ReplayFast.packedGroup 6 0x2ec29ecc0911b6e528a77cc8a9116a549c1e382790e562e8423f84af01260c8c18f8db70cee052ca4e93d90036030c0b183c51df2541c3c088f507961ce439a87832a620e541fb94d903b251f2a98d5332a6a239c5558aa912de282c699892b259254bc5798b3716ee0b74612552f8686112420e53d9895e024c6db8677293a22d439c87350116466c0b784d109e613d40c683952a5e4f643d793a0a7b3256ca4e84af063e0f1c3d980512a624f62a9acc491846321462c8c7d17ea0d0c2ed8f998de23e648bf5533a9aa3132a98c141075a05229ecc8a9116a53e49ec552f97120f1a692cd2515e554b63228c92aa4f2e8448195272a5a17d42fb94b1011212a2a96c6790cea06fca95cdb72a53024c2545527920609e439c872b0e6a2e8425388d92a4a22ec2fa85f7008200f401f9521078a19dca4e816f00da06340c484f920ea0e543dc81410821549645e86790cea0324a9055238d6a19d2a90cdb709a60232a8fcc5d187618ec649551d86aa0e4a93cd27917c5546e5678a6f1c6e1c7ca3752c9a5922fbaa8ccc73190a324461b8c5918fa4a6640092989263321c6078bf718b631fc5e0883f173238f4498551798220f4c5fc5515868628246ce4d898a123622a88c6c311be005c0098f32aa17045428e8042aa0f14d4a805505915222c43d287812a03134429254f98186046aa77cc87299f20fc63f54479e16320c6108c7129de477a591c401072109e65918479299e09e45d094f9288e528ca8554f992ae533e13c8b2308f2528c5d0847f29f25404a8395052a22544ca67515f8f56233c8af54cf8d42138c3c194cf09f95446a80950508f2528ca8895138d66005aa88c47909fa1ea43e0870d2a1a543e2fb801eaa1b234c1ae890b0cfa22f40b688f3007e46eaa82c90b08f25412a83cba1164609e4a80890b08f21eec27e85f509ae19f421a88e8aa0353e423c94a308fe5404a83950b8d66005ca84c013003d541e485950599c619d4a81c5f5003d540627187832a021a843598017002640c427e87bf1ca60fbc8195501921611e467186750bea17bca7a94ff954a53f654f94fb8c6e4ed2a7cc90b08f2528ca6b94f7002e004c93884fd154a34bc9da863720621eec00f42799646242c23c94a3174211fc191831f09420c6c18a849b296219f433a816d0852059421a808b04f2248c45f94eca95f315431c8bbaa8e70f941e68c0c84f3135ca6b84e30f0609e4278807105f20804a3994910f521f04a6854738f761e943df94ae84f31a84a3486b12926406c3c18c8f0f8e09e449688c328922b3c1009472a8d31a843c188e90d621b6c72994690f4e52d4a7883d917fd53c631b94a98c8230aaa34c3cb00a247345aa4e53a95253844968acf12de239ca3448e991d223bc45e4b2397422c8c7298479294612bc23c94f7168253c2a7bc6c90cea53d62fa85f7011953c635a86769ca72c8c7298903037e12ba5a0c01700262d0427f4e53964611e433b89031d812e0644f862e96472e0423c8ba1296219f433a8b231282023ca5c83c729e21ea446988bf1ca62bb449154f1970211e45d094b1164619d4a76c9572923311c3589490a9ab317431b8c92a92b06349394b2388f22e045d094b10cfa19d45919494a99f1ea43e094cea93b02f4a4e549588f252c433e86751282023ca5c85410d420c7c23f84e30f060f1c4ad87a90f8237a464786b1073224b45678acd14de3524646949529e65354958844723860fe468c93030722046c09894ec9647023ca5c8541063e138c3d287bf0f761e0c23f8941296a1a841e38b2328a252bc1aa892d0d621b6c1008acf12de239c1e594ed078a051c44f8b2d017a3432a76c0c3023652740a454b18bea17dc0454b81970253b448183c71162535c18f832311521e046f488fd116a22cc450908908f211fc27187831d7653c4350892d159a352464694d529e652c4223820107f20e3aa79cf0b122953c633b86e511ea466c06183c49d7723f44818ebb192a3da4a7094ef995244c2a76c95917032e04a75c8fd1206256a5c0c8b129ae0c7c19188a90f02023c23f8b811ebf1e0c271890311fa52d423c8b230f7e52e433b86a10d623d7ca70892d159e38dca3794e51d8a53a662594e78c6e316aa72cc3329c7190462254e19eca3252591d4b51bd23e54a3288e715562aa453689f51a6624aca1b9471184a2fdc5918bdca97313f4280801b1681422629f858f0a012e0648183c71162535c18f832311521e0447e8903116a22840478479174211fc271878329c201b403794d929c619dc84486b107ea2e04a5c54e3915222d4450816f24e602f4525822b0729538645894d711521e04459847909c613fc280801b0a7e1efc844919b0dc942263c1890311fa52d4a2888a9116a22843508f5f295e080449686b1159e2b344b78d4911ce0f2c1e291ed29be5284a6e9088a9bf371c62054dd916a22845c294a129b718dc62254d980da01bc23d54d78a6a134427e42799bd21e0c13c87bd191a53567858c8f125a2b3c5668a6f1a921c7c48a89f988ba2fb213cc27913f224b4a608acf14de51c24fccc7717f230445ef8c811ed227e25acc8f511d22d62a69cc39286b18ec62d5069987618ec62e4ba1a86a0074834890b17421c0439c92cf298600540b581c70cee36dc2b482c309f21fd43cf87b110ed530e1b1831f2957)) (q (ReplayFast.packedGroup 6 0x428c20d55a5819a0222ad1c4791ba2006c2fa9596a09f30946078c7f1922413c5ee55a193a2306a840ce3b12de239c6118bdb18fa420460644b3ab3e2e243158db70386024c259559f8c5218ac45492730cfd56761af836101192d06a648b40ab37562c6db80132b2f250c33f558b812206fc6db867e974309e43498ba0aae34e0c5f64ba184f21b4c5d04e49869242525d0c4e304f2164c23c94d7211237442808ba10d021e0c724958b0f761ea4ab8558b8bea006c4a1867f115218a45d0868129fa256c3c187a50f7e21fc00e85c1002e070c23f94b52b1650eaac6cc450c6e3152ac5cf69115222d423f83c723760f2c4738aab15523524699891712563ad440094369c9309e46e885f50b261404a6b84790036250c33f88a909c647645d086810f060c8c18f87811c921eecab8cc8d299211fca1dcde92875392613c8dd10bea535c23c801b128619fc45486291c9253f66258c5b0c6e3242724c47904f237442fa801b128619fc454859323b20c8ca6b831f0f0237a42718ba10d0211fc3c18e49299250ee4898ac1157629bc69994e10e3e50ea724c47904f237442fa801b128619fc454859323b20c8ca6b831f0f020c5418d85010c52138c5d0847f0f061efca5a86811d765294100869500e20be47358ac1157629bc4b78d3311ce24ac1f794371d8a2f5a5d0c01b128617d448189410cfd2d066a489131919250e0c781bf02dd109e791846d08de109c03885890ff509e613c89072b161caca598b411742250ca7e81c72af639243cf87b50f6213cc04688772b1a55d433695969c9353f40e38b4104f2241cac5872b296655ec4a18ba12aa656342df8017152a3924ac254fd84f2241cac5872b29661ce45a08ba123e2338cac49535154a023401f80430ad241d4818862b2ae1250eac5872b0e6a2d0413c94fd128a250cac68ed90cda10cc74954fd9682128c13c89072b161caca598739174247c46719589154a023401f80430ad234bc83a94fcab3346c41ca5597aa2212c2acacc0b17b245f45f9559398ba18fc5e1559187b2239aac5cb4104f2241c5d084792946475cac4958b2b1a25142df801709fa0234ac786b12ae9563e3dd87a910ed563648393210fee22dc21b867cab170c8c653808aab13241c33a8677116e10dc3fd558580263be2724c7af1c912d0613c890716821caca598ba12b0a071c7bb801725f61ed40e38013002e561c259955d2ae9561e00990310d8a558aac2c279120e2d0439594b3174247c497d85350f6a54d47ab803f2aff18acaba4f57920e17dc7ab8012aa6b06fc04485f70cf14beeaa9953509f12d065d08279120e11e4a5193d9168253d433a8f770b7e476403792fa968311e44838b41002e19f427f88b72a6b01bc97e53d986463e3c97d4ef9811a2a7c31d86b1276909e65d082790e723be4a9a93d92afe1ebc3da955323ae007c2fa80170d6655f2ac1ce3922fd560600b801eaaff2e8413c87391df254d49ec957f2b0255eca899574ab0355fc4858ce32afa17d4aba557f8bde1ac4abec90b19c6548433a55359216024c18d8315296236dc8eb867d011610a40b284f52a6955ee00985b723ad55e61ae890b0bea13d445e83af2365475e48585f723ad2c6658c8aa6971b242c5c655778bde55d654f9573954a55c631b8aa6aadf2be44df556d817618baa8bcc932a2e239aab5d17f183a0d0c22987d5244155a66438c0f18fe27fc5ee556797e642d461053f986864fe2ab2c38f071a22d4a4e867ca37b30748de8bc8aac71acc00b80132287450c9da556190ea491aaafcaa716322a7aaaec5ef2a21556ea788f20aab318ecaabc63718515556aa08c4caaa7162426984f8aa1718b4a858b88aa4f49cc33b4d95a4e2365431954b79846324c85a8bf4a18f30048638bce9df34f6413c87390e561cd45d0847f0f06549c1e384af012652c46db8ef90d4252dc47e89230cfa111c0c6814b293a05bc00d83611dca22f447483af2a3a3b0ca9984f9125a1ee45678acd12de282caa1954d9f2a239aaa1cc2317ea0d0c20e553585f201c2a5bd3d92a4e12bc0498db7174252c41e382790e721cd423f8783296e22a446988dd11be0ebc33e814b293a5474a9995312a8654d2a5bcef90d424f64a9384af063e0f1c13c87390e6a11fc3c194b70f5e1e743db87b50d62553430b5551984a325485a8bf68c2f311caa89541125a553c56786350c2e38dc6188e1118655546aa0892d159e293caa785db2a89553e60b90b517d1553668c83f906aa03cc1c784472a92552e625909da13a316aaa4cc472a8224b45678acd149e352448b85fb2a89551e619863518a9551662b945f0c3d550661d863518b952de77c86a127b2549c257831f0646024c13c872b08fe1e0ca5b95412a0e1e04a999535125a2b3c4b788e72a873e543dc83e5288955063588ef8a96f549c77c8ba127b212bc18a831f0646024c1e382790e721cac39a847f0f060d5435895070f0252dc1fb951d078a0394099808b053e13cca9c953f8d425084a788c151fa22f32a9ed31b189952de39593d9095e0c8c18f80932a0e1e041e387390e6a11fc3c1953b079652dc3d8895aa96f1a84a9c88e7296e2aa2a9dc35523da0f1277cd3d92a4e12bc0498db7174252c433a88fd1df154e66498c85186e316463e917f0a1254de71c8e10aa4f2504a93547d8c7a) (ReplayFast.packedGroup 6 0x230c116547984f2164c1d794790e561ce483a551186ba234c45e54799ba209e26adcde9158229bc38f8c7092770d5caef43bb8f5e1eec27d43af9276544427987390e6a12cc48585f527b2562c26b84d304f2164c3c195f70d2a01c4a3c83af0776570c6ad88e1117a10d4212867f2b26544a6adc01b02421a5403885f50f061e840288d5b0962564e18d831505f1356e34a890b08fe10a48d8867f01de51ac35086d50282356cac955798c6a31621ddc90b0d6219fc21b842905f20c5425843af89a6134426b890b0bea562c2798695003611fc24d835d2bd22e34abc8017117a21bca9c80ef0d660ebc1dd85c10dbe050cacd8f20a8f317d448595ed0cfe10d4a3c55f7aa221ce4259893b09a609e42c9869500e21b4c2fa890b0cfe10dc2149380a2ef126c1ae9176aa2312cc49d951127b3135c26985f512161feca598ca7086e19fc0e393d8aa2309e434984b3121624ec2fa958b04f24224a8884d109a61a0427186d32bee256aafcc8db0c5157de3c184a128ee005c2e0886b1bd257d6a6495ef2be7310462895f18c6e31caaf7c71f14e22b0c6468b95190557b625086c9002d57ae33f8435117957a61ae91c8ab8f0aec3fd5511aa221a4c13c551184f2164c28087a5096624ec26984d1211257a43df84d70bea006c485868108fe138c3c195c70cfe1a5421b842900e2333ca88908f27020804a524dad9b5a27faae6c5c1002d544621a8429086e242c45e847f296a544447094a52b9a0804ade5511a8a237a423f8b8d2a22530418a82f904021c8c5358a7114ee2ac4561956916f22e545eb55e98942128c00b86c910ba1702af3c7b30f7e13eaaf2c4b12b17071cac555e391b622f41b283631e653fde7fb8c50a88331e45eb9441181157868bf8807108e3f3aa5dcc1117f20d04a5d55df86c608b2aeec7fb1db215bc41e892b279d5446a8884b10386071c3155511893a2e2436180152a212e6662d8bf7181e2e645e055ad8d92219c7a554778d8a51daaccc3572b3124ee13c8dd11bae1ec449d95acabb7242ca5982bb2bb33b643fd95d78ade21daae6cf9511ce2aac5548d491a66552c31b8be91bce316aa5bc1c324e1486e6a48ba19bce2fca49dc2791ba2375c3d887b90a7e14d439c872b0e6a12cc49d84a10676128c48585930d6a1a54038843328f217dc333893f0b82322c9679142886710cc21282f892771b14ae544b384f2164c5d0872b0e7212cc48394b3243641d449d521b920e0074acb8f77038e005a49dc27912762e846eb87b12b59428ead194b70c6e2516aa78c5c8cc7198c99085bf10ed24ee2598ba10e561ce413c8593128a565c83a893a9eab11348518e68928b198c4a29320927712cc4838ba10e561cd413c85930d021e0cae695970d2a1a4c0388dd70a821e7c3dc893b0bee199c3fd82b92ae924ee0388907296611fc49d8f552436070c0dd840b028e2d54827908115825754acd8c151cd22f9aaeacc231cd22fd290dc907296612a27aac9072966129c46c8f55117a56741b094fe9277573c254893b2ba13376395873511aa3d3c3d08cdd10c2541c90d8780ab2f17d4acb55d387ba331aae8c8bd1ba60d6c04455cf91b23aa2ae6c4b304f217bcae59597920e006c2b89596ab97375c29a9476896712ccae3c6d304f156ee34a8070ab73572c61055879896176c62d4c99915e0d641ad8f329287022cac344b397421ce439a827909c6326400d85f509a6134427989430cfe22d4454890311fa56ec259879d0f6e56e431495a32aaa553c31a8c13216a2f92adcc68108fe56c41e383f92b7a48aca8e84471f96033cad9d5b3122e3232ad9cac115762924699954b0c1a55542ed935592564d5462a554b988a56cc62644b3928619fc47e8903115222d439c87350d0211fc3c195c7096618a4a9c95b72b72552cae5ce6917e512ce3d095cb0d2a12caae5d4b720d256e4aa790b517ce18d45f255c9907a019aae3c3c72b8a27f431983ad1a195716adf95c398923164ae0c635186d56fea788c46ab7b0e541c783f701d556ee64c85f509a609e400d89430cfe23f448188a9174213cc26887830f361ebc2fa86810c5211fca9c95b72b722744aa555b9982a304c31a8c16ab6f2aec69995552b6b5394a7895b3a2fe310aad8c19903360e52ad7c3f52a3932665d087390e561cd413c85930f06375c83a85350a7e1e7c3dc87b1193256b6349895aab5307fc04555a3982a313485a8be6ab37191431b8bb299331a4c64c552b87ee0e3a64cc59320ea51dc34084e30d2a568c067959b2a56176445d95ad191a32642268c22993356b42238c9911ce2aac52395a8aa57240cac5949d2a5619faacdc0cf12061a0427184a511b2566c2ec88bb0bee03bc07583f7071e111cad6d4fd122e2b0452495a98c1a311aad1c59328ee1a54038868108fe56a464695af1176322c99e88e72b5a2aa42238cc3072a431c31b95a2ab5f240cac58c8d0952240cac5847f01260c6c18a8db705f219fc223847702de0324ad683cb072556b648b9081158156a6a3b8903094a2364acd85f70cce56a2ad5c3f72a3956a6aba949f127e1702acdd59b2b3a22f2ad1cbf308a630529ecc5bf002d2e865d0890704f2568c33193d9038e164c6e891d9003a3ddc00b55a39742241cad182789eab241c15c80150e163d52ad3c1c3037e02241b080cca147))) (q (q (ReplayFast.packedGroup 6 0x594e1fa94e0abe30d246065247a48e3df459e4ced99da239aa66cc59299a31226d6c0bb007d10d621a8dd10c3652446d64435abe2241c21a88b70bee374427f908908f201b403787f30ff64bf4b2796518d6e537ab27c90702de4d7c2df867aac9b1fcc18e87faac97306c65e8c04ac93302c7818c20ac8f30747818c06ac8b004cb21c015003d590615a808b2c7f091c0ff563d842a07fab1dc08f10ee582ab1cc08f10ed58de43482b51db158d60b48088a7eb0d849fa540591aa5012b0ec2b5202157c630d827909c61e0ca648435116617bc2fb8dd109fe13f4844847929ae01b4037961d0f5a37a4a6f86a10d6a57c2b0ec5f70bde22ec45988ad116e1e0c3e294df0d421ad435b86b32ac2311ca588f7d04aa53547bf82311c92429cb0c5615ac2a53e612683c107920feca7c5617914e227cb0b5601ac3a548a6c3cd872c0158cea398bf2abe3311ca6a86d512522b3c5378c570e3e57c221ac61b086a256ab18c5b91b6d58be35b962d8d660052b15d4d9072910d648184348c37255c30d4b5189162fea30dc61b120e2d4445b84791ab158a62298420ac4f124466356258e164d7c76c4b519ba22d42b07c70b05721fea5a8cb51294b1efc27e4b5192a2186c48382792c461e945a894a52c1d582e0af81692c1601c2b07c8a7113e583c41e88552676214c9289419279e0054819924914ca0f245ba914eac1f228c48384790fe54fee1e483c127f600fa5a8cb510c36241ca52c47920ad2d46b07861b2c461e945a8883d10aa4cec429801520664924818914f14ca0fbc11e942296a3186cb1187a512a2583c29a85410966241c27f847900da19d433e8f5f26421a840a58eb124e61b9c455870b0c5e5294a10840b1b363d740a28acf159a2d544f78b512911583e30d82792c1d33be67790389ebf19d47af867cac4741f43e4884f0e064c82b07c90709fe11e4036806f0cea19f40e08f671d6249cc00c933b25fa1fdc45590110791582e7f88088ac1329a452f8a5b153e2a8c726c3d91c99529627f847900de536433e822b250352741ca4e4d8902331a6cdce4d2501186e13c84e30f0625446cd88a50bb222b445988bb0bde17dc6e884ff09fa422423c87a50f7e255c30d4e49917622b41e483c107ee447a30dcde900da537c350960f0c36308c6398c85192230344008e488c37186cb05960928d60f2ca6c84b31eba0e3c567820114de5804a52560f8d42514435b86b329c2548c1e5961ca9c30f0c1e0803f04a649c2a6fc67b21ea05ba6cdc9571b3551862488bfea84350846494f5f838252726d6c8fd2bf5366e4a8827909c61e0c7af86a10d6213f43d287bf1b36186c84a8c73190a2f6c6488c0d18fa36b476250958c36582cb04946128d63d742598acf14de583ca6f461b9bd231dc6138c9318ba3254a708f6919022f7c608834914d608f41ee909514ee330c30d875a9b37138ca2886a12c4631cc6428c9118fa3b1441f8d9aac47138c6e886b70d6651446db86a109fe588c33e88a1116a22a403794d92c3a0f2c7ca83c116fa5592b11c06f00da1a847b3949d003208aca6c9621ac3a0f2c1c68f94ac3f0f2c78f561d9ca6239ca3c95ed15562aa45368d331d8a533c4945451a8a2324ab0dcbb30c762ebab0ccc2318e632146488c0d10023c0c6c38f5aac13394c4739609155629b4b00561784b20f22a82c8dd116a5414b0ac013200e3e141e4550590b60964a82561391be18bab08c8df27e1583eaff8ec507ba2f5aa30d4612c160f7c473560d87b251cc5f0560b95562aa45368d332c0a58044965609984a12446075601abfe1244b00560798ee322464a94e119522e52b02cc2518fe321c6079603907e32f2b00d601183557feaff8c04ac033d8460f55ff98123e0c7ad4f5f92a209e46e88f5f2bf711e433a4f5f9ba23d7c27e85350a7e1e943df86e510fe2244afbc4ff08f201bc33b919b0b8206dc00c801304be0b2c19255df9836307c93c86eb0e452d4650589f516a211347694f5f8f06138c75d95df0a7e1e943728f5f2a4557b62428c1a9ebf577c3d2878309c63aec45488b509fe11e4036867724e606dc1e483c303b208cc1e583f711ce3d7c558947914fa382caf5c4851839577e45488b520fa13ec33b806d0b1e49cc1e483c3051a1f24256876d0ed2096402085c102d2004aad0d07d09f6164c33a558b890a3092a91cc23090a52d2a3cc485183d51866118c0d092252d29ecc20d17ed413e009816e896730946488bdd181e0f74240904e886b3744219c4792a450ebead08917172a3ad213cc2790b2612cc48583af28f2006c2fa84d309ae4f64ac584350e6a1ce427987af0f6e5444aef95bb086612c231ecc3518ae18f45de46d598f620fc641443380a2242ca88868108fe0c54ac98433088e10a423688bd0cfe234447686a10daa04840a39461122e2aec699892d191d577e2fa890b2bda2334af544358966242ca3c93d90bea562c26b84d109a60ebc13c85930d02138c3c1850121121eec3e087a9086a21bcaef88bf2bfe11fc24d95faabbf1e0c00e85f5086a577c485868108fe5444afb95faabff005cafec6b30b8157ee64794c928762d0453c9568abef544423684b12b2624ec47455df921611fc541807102ca066c33f917729a110d62fa801d12161284af688cd067619fc0c78437085210d403882f9117a) (ReplayFast.packedGroup 6 0x593cb5e88b3116a22a4b5f87b50f6e1e743d787830c2e251470646178c2e251635895268c2f1ebc3ce886f0f6a1edc3c185292bfa23d41e083c3046659f493994e10cee041c35089450c2e5174b4493672bd55afeb5e88b50e721cd4b5f5527aa4e18b2b5fd4d911ea0e3ab5ec58f0f6a554c6eb87390e561cd40368ee30f6a1edc3ce87af0f065364b5c96bd117a23444698e0cad7b3b8c3d7879d10de1ed43db87830bde17dc29495fd1c1a537cb2896ba9c1b559c70656bb915a5384b3483ff223d5ae6771901f072a17dc7af56b799521c7ab5ac35507f2547445e81f316595ace4a78434a03f0e541c7840501d53b8e45d867d20ae3ac221ad01f0d26407c21a8ee30f3e375a771d01f086a3b8c3d88dd6ad63382c6425291a5222742b57cc232d2f27446d98e7e9dc73b8c4ad567b922e11346f38be2a72b596c9ca9652acb754c460a4ea7847a3a9aae5c8d728ee3b9c2de8526a82b113422e8be29dc7407c21a87390e561cd413c87830d6a375cae585410a6a14fc3dc87b11dc6322a851c10b24e13b8e771868129d21a54a0a92fb214659665608f951e3d505625992fb158225bc473901707ba505297dc9d11841431e6238637218d428e48188d906aa3aa42fb95bc9dc7164c34a807105d2111c35a89030d02138c370847721464bec77195cf0cfe32343fc8917158225bca6588e726db0f2c0a34ee39206176445688bb128e597c43994f503fe098477195ab019e4db4555965391ce57461f79016a6db291c6a4860d122e312a97dc9030d02199c6db95cf0122323448b8ac112de532c47383cb2399428e48195ad0ff63b6433389372ba222f280fc43525f6596480f88fd0e6a248c85187a10f361e0caa984f900da163c645949526da54fc33a536d8bee5254a9f94dea5f7596497d8435203e23f439a892321461e0c9b68c9311fa5a04aa99494a6db596497d8435203e23f439a8923214609e44ab87cb10de1ce439a87832aa613e42c78ec3292a14a4afe906926da1b5464e8ea59d4a56429b6c3552b5e0fd47af88ad0bee594c8f2810b26d952562f786b10ce94beea4a84352cb2407c47e87351246428c39588fd1e9e554c27c92fb2cb601b42c780192ca159e65548d331cfe3082a4ac4352cb2407c47e87351246428c39594950f66593ab36cc130c76305ab15c8fd2c1a238447388bd155259bc6998d430d42492aa4ac8fd0e6a248c851872b2cf21f2a851c8fd0a6a1ee427b87b108e2525485155318c6e305aa92d5691c725812a43c0fb1f65407e21a966d0f625a5c80f547f984632145ed8c7d181a20fc4ff8e39197943d660f8bd72c4e302280fc7832cf610d4b36879b0f665964a4387b11c1a407caa990f51c1a407ca358ab114fa46f47c9953f090a19dc0a59530a03f308c6428bdb18fa31246068c59069227fc37885db203d43d63c196592cf610d4b3687b10f361ecca438e0d21ea13e4aa987390e561cd43c194d92a7e549433b85f728fd38366138c8919022f7c608900f069208f43788e0d13d5521e21a966d0f361ecc3d890f504f258ac35884f900da554c46f85ef290e19dc9398eb10c660f24293809304b95ab6b408c92ad570f0409a83c8ad5320fc6988da4ad4f586c85f863f18555a860bf84c2ac5710d4b3687b109f2554cb2c879b0f6643d4b3d87390e6a09e43c1962b2d415a9600a8b1980262c62b50d55509f201b4aa987832d023e544738ab1155229f469996a10d423a7cb51c92d2d335a64a3c56a18f0619dc0a5927328fe3ac4a9885f728f257ac33a883f0de21d644549134ac5758aca4e86772d3b5a74aaa569f9f0a49c41df569daa7e5a02b4dc3f729995a6641f95eaac570d54b155697aaa613e403685ef0d6219dc33a92731df55496ab283cb11ce2aa46998f5d0d4219dc94088af116a0d64a92569599265a4e62696918c8230eab47cc1f1c163072b46c3e51d3d5a2e2fb9668ad13307c85a8bf0ad0f030c01f568584a63e1287ac4352cda59ec3d890f4ad071adc33b500da01a309ab40cc23090a54e2706ca7d1c1943d60488db709f2163c35b90f50ced59f60e2967cacff06f46b5567d837a19da807d00f189956160099585152959ee21a966d0f62241c3959679aaa6356277ec9070ade3bf2b13c34907ba589aabbc5f72aed59de9af95a8aceb4d7c0ff4d9591be36549e588bd06be022ab39c3e517f159c61aa83f5071d593e483955309f24bec3f987fb2c9a01b400c964f012221dab37c18d1d6152563589494aba322bc1ac835b2ba2022cb2154958bde19e4a4a862aac77513448386b72c7619e2a26c9070ade5132ad4ced924a256a443b566dacb2256ab35c9030cf219f43648db6acd322ec45683c91f0a598402056639206251cb18867aacb3240cb3186cb2cb217bc2fb96690a7e1b940ea94cda99a3b8eacd8ee318790ac6210841d060e0ac2b34c4f92aa601b42c79650ac6f004c0b1963700e1599e6918aeaaccb4c7c65750c7982e300424090c6acc7240c21a87390e5609e435a9659115a17dc4a38b112cbe51fc33d85b92c85596635a8903086a596433a95530f62524ab30c8bb115a094c1e4565f91763dfca58565d80d6058c04582c4acb7554c97d964d0029250e3648942acb3240c36288d70cea5214aa95657a78a0842b2ac4811815186e2408bfe886b10d42f7861b2925)) (q (ReplayFast.packedGroup 6 0x17dc3cf85ef2dc6229421a890b12461e7c27c858f2aa61e6c39c85f7117622dc13c91b52abe597ca8386b30cf610c40ff876d0ed257f2aafc8bb115a22dc48595cb088a07fc3378769128d4d4639c85f70bde4d44aaf95752dc72a9454a8635154d55d621a955309f2163c037806d0bde14a421982792aea5b8623e965f117622dc4858f07295621fcafe5575aaa610d48da965f086613e42c785ef0a521e0c3e58d872bfa20f4a22957519155b7e54287deaaeb55d4b5ec3e511cd55d65588a7d2d7a31ec62b86f128be1d5aaafd35109f2163c2f785292aa61ce42fb88b7086a255c4a5965f0f965b1c43795fd2abe361e45d88b71b0d4d462f785f72aea1ec427b87b90e721cac219843504f21e0cb6f935108695b7e45d88ad12161ad44a3883d2dbe46d433d816500e20adc0ff823319163e544738ab114fa320ca468c7aadbf22ec48596310ce65aa61618444a983301424594c0aaff20f474f4ecd8c764ed2219c43506ae242c13c84330b2637446eb91b10e6a1ce429a87b5087a39841ca838f2b6205b4332877f01d604d415b957e9c931bc4b544d87802a091ca554433886a09e46c387831d9a13fc27e908929ae01bc21987bb0f821ea4724566382d61b2cb314e49a3ae242c90a8357129e597c00f91b51bd221bcafe9645057a10f42238c8f067a1b5463d832504661d646468a791a9253ca219cecd09fa39243d284351216485413c8d8708665b763d2895a8867242c86a8432ad933b146548e04a89732445ee8c7f107e5b22946cc7317a650dcb6451f3802a094ca554e499d9a13fc03784351216485427e82791b0e475c1ab84e30f065254b2f944b0f7e2544a7b91f31c9222ac45b870d0cea07e4af994510d664a34a7083c907ee5a228f9cde906ae242c100822b16fa07bc21e844706fe57cca28872314d629c46998ab1158647cc33a86a112525a1441f8e0518fd5a166428b7917ad47ce45683c125193926271843504f2361c485921523ae3b3427f9495289613f43df908929ee01b4a6b89512cbe242ca4a91d706ae1e0caf994511c9219d43599575002a52ac129928c9c931e0c4a8945123ae242ca4a95f306ae2294456928d2b7a39248f9528dad0a5b6c31b8c53179e31549468c00adb7310c5e68c45251a2ffab42d4672407122c6064e49921652541ab96850cde480c7245685acbe242c33d843110fe07fcafe9684a9ef46d4aba544b886a09e46c3965f1d9a13f42a084ff00de01b448594d72112475c1ab84e30f061f14a25801f236a085c43795fd29ee22dca488674ad074c64605565f82d65a0aa7bd4ab048e5912a25c90b292a475c90a86b50cea19ec37288b7115a05ac4a381d92896597c10b94b129ee21cab2fcde92992100441e88b72cbe0ce414f82332be61c7c5358a77174a31f4b6bcc432d9718dc62955ad988253fe31b8c50a897242cad6964d236a53fa766c43504f2361c8eb83570e6a1cac39c944b0f5e1e743da907500da01bc2c78ecd203d5aee8e68d0cab9710c415e966328f6572a766d1d712160d5c4a794952d8e3b34a88867d08625b2a766c90b292a14a44a7886f2bfa475c1ab96d70d6e19bcb5d84451d9a08cca5596d9a9620b1ab6bc94f115a242ca4a852910de57f48eb83570cf605ac21888f529c25b2e766823303fe007a766c783191e1b547668c0b1b7a2b3c71b8e0b18f53b366198c7918aa30242848ecca8971ce43958735086a09e46c3890b242a0d5ca258fe32d965b52a83c5ef0e721caca8396d0adab1cd439c8fe312b55b4e2458aa2a95752ac00a56d1915a491cb2f9560ad97435490f55cb8d96005286ac8d523ae242c35a90d50cf64b940b59642a89710d41ab82791b0e242cae591d70e6a1ce43d884f900da25442c787b30e565254b6596d10d661adcaaf8015057a11140ff866f04a6512ab68c90b292a14a43c186750cf61b942ec816b03b221fcafe96d102625af4b45951f2d9a3274b6795910de22ac455489ed14fa34cc705839d22fd5b462ec95ab2a3e5b34b2994e5193a2aac5588aa914fa34ccb678e0b22fe0e7483856cf986218ec62956cd981a122ca9c56cb92163562b64c3ef1d3d572e21a890b242a572c4ad56c7921646d404696c5a6425aceb268876ab9710d413c8d8723ae5accae595c4ad873244b60cc4b2d7f190461c56bda9ca3212b5ccc9d18195ace39c873506ae242c27b91b12b3210f4730877f056e007a6c3c3571216162423c91b10e6a1ce421e8e612b3205b43bf82bb056e548221ac43512aa361ab44d67d02353b8e45a8ee2abbf1e8c48394c9116a1eac3c18ebb2c9e3d74b448acf14de577c7ad90b517d9593e46788f52bef09641e04ebb920e3aeaa6fcdad2375361e6c384350c2e13f43e087bb2d66398aa2ecac1157629bc71b8d332bfe32f48de4d87886a185c27e87a90f821eec27f806f00da535c23c90891ba25acc13c878329b2361c46188b12d7207cc1154d8789c6374423c84ff28ba323c037806d29b20cf4a6f88b3120e21bca9295f70d4253446c39648abef3744afb86e4a9bf230cb5c822b03de07b400c87fb2ca2537c43786b3064a5912a2ec8c300de234c1aa83f921b62df4a6c838e8c2f185c4aa84349d9b122c7664e63aace323a4a2c9072c9a3bf47314617886a1ed43ce87af0e721cacb59827920ea375caa9806d0b1e) (q (ReplayFast.packedGroup 6 0x3d9449c95e700de10cc21a890b067251d47ee867d28cb059423e4d5b98ee3224b648c949273356c49c8433086a242c19c94751fba415c27d962306c609e43c19465087a3c1c57081fd2dd951966f494650d42138c223928d28723214b648c90a8eb10d449c8339121657eaa1cd54d155629b46f4928d28da4f643914f6589f624e46ad84352c460d8c19c890b086609e43c194751fba415c7b29439124610f478388a3155e5bb2a1cc279086a13ec49c96231ab60ce4a3a890b1fba415c33e886f0f8a0d8c21896f511561acc358801511c2091ca1c91f2adeb10d4485833904f210cc27d89392c46356ca3a8fdd0cfa1f0c82b84310a8221bc3e2836300321acc35880152c2a091c3fc83250536523ca664f658d420d8c48584e3191a3d94a7984472c5b10f415e962c9ecb2b0455d8a6f1a663d94b72c6d5125151d61b1890b2dca5baa6adc951086a0ce4b11893909f609e43c186b51ab548a66428c912d9231ca79cd4c9191a3ce44734d5b86c6242c27196eb056e10f4223846d299232346ad94f2927348a44ab84fb0e6a1cac39c962324521ecc49c87b1086a242c19c8363117a10cc3c194751fba415c7ee83632dea1acc8f956f592165bcea4a88e0ade33134b77c645178551d6485836303b6104c33a96eb0a9e36dc16793510126166c1198261171a5bbc83494752de2315431d8c32ade34d9cb6756ef96b62e6c6428c9318fa54e4378848f091a382c41f808114f2277454282af0fc951d67ca88e7156225bc53e906928ea2fc45c98b5318f22c3c62a8c871866142416e89270eb951d67ca88e7156229f470596ce927310d4485833906c622f449c8363121619d4b758db7056e024ca3a5229886a242c39a83390e56588c1b188bd0e7213ec914895b124611b4b7586b30d621adc8f988e0addb1acca5556eb921619d433c858902ca01c2b70c48b181159ae7ca8e9ea45310d4485873506721cacb118363117a13ec914966b02ca242c39a872b06c61ce42c48db700e2024c15b94752cc71ee4aa9562389f60ce421a843304f21e0cabe86a11fba475c54f8a8d14d22a6c90586b5153a50ce41f8e9ea41700fc02083cb07a60efc551476bab4222f227dc435121609e427d8f4f23221daca19920b06c60b0c00a95a582d61112a19c7a50f4e588a907c339086a242c33a90490b1211b4a19520b8ed610d400f8cdd88f2475a540c3e91d3d1dae27d8703067210d413c87350ed60d8c7bc87651d251dae19c84fb086a464448587030e6a57a43cf87a100a23d3c219876b1e4611b420590490db61ac435b957b276a4734552863915011dae19c84fb086a464448587030e6a57a43b587a10f363d3c21982790f063374350920f0b1219c4b3188af087e11141748071032e482c0e295a4a4171a84abd8b71279e453c92d920b2065598e74995a186ca007a907d1d726422a7c54e883d1f263a7a66ec339086a242c3cf95530ce91dae13c88d510c23b9c66e44fb86721dac21a890b2dc21e94ad0907d20ae1e0c21987a723ae483c27d806f0462598a907c4e3153e2a345328a9b14be1bac10683e9241e1c8ab74c5bb0b7e1e02b72c2b7087a11b44ad56e18ed60ce421a890b086613fc27e847900de1eb48eb90570cea08c400f96638d6655d61b194d6a9ef19145dd54d78e0e52ac12a8014a6a30adc0ff476b8f3e10d448583390e6a1cac3cd87392aa6475c82b867526a2242ca2a86b30ed5515645783632dcd1dae45e876b2956007a9a8d21f06c6250a19cc33912aa53dc2fb93510672435427e87bb003e13fc03784330f8208c403694d708f2422421a82792cbe11f4a2a54f7929e0ce29a8c3390bee17bc21a87b52aa64d448da96e2a6a30ce44aa88b706721ce483a858f00de01b42f790d50f6a14a4aa987af086a10cc13c950f129e21bc9a85455917622dc485843f1e0e19bca2a94aaa6a322ec45b890b2cbe57f4a55847d1e0d43563ce87a909f90ce619c8957114a10d44858339124643549a884790bee22dca7b93210ff65b1c49e9574a9ef43549a887c5086a535c23c90890bee10cc13c801f29ee21bcb2f95fd1b0e005455782932aef0a1419254f792960ce613c843526a20ce427f806f086613f43df823100da535c23c90892dc255da9ecd3d917b90ce686a935109fa1504a6b8479211217dc45b8433086a09e43c187c50672007cb63886f2cbe57f4b228d87057a091ca1cc29306490ce62f784790bee53dc45684ff00de01b427196632a1e37a42ec890b2872361c04986c906725b466488c7317ea321422e96c886731b940ec847d06723c1c14f83cb07f6239c5f98aab191a29b451083412bfd50e645d890b155e11f421e50d5a6a213fc03794d708f2422427e85f7117622b44528435121610cc13c87830f4a1eb411896e51246111c86a965f28723d3c8da919120662a7c546804114ca4fec1068ae5234150e6b2f85f7115a22dcb7396d10d6650e2b72d35109fa1e94b72895aadcf022c04680892ac15b969a890d589fa1e9423c843504f24352b6ac92705b9572e7949506aabf122c6035507986237dc5fe53518bee17bc9a8879f2dc64d44a83879f2aa61ce421a8279236a557cb6a5439ab9622ec45b890b0cf617042189438ab9722ec45b890b0ed216fc0ff9575886219eaaafc8bb115a22dc48596632abe3c1c9a394aaaa0f) (ReplayFast.packedGroup 6 0x480ca8f88e715562aa45368d33086a10b47ad880129a510d66d78c04877b242c26b85f5119657a402886b10db6102c8e694cc8767224443f81650d4209e4271878319f2111c2178431076648a41de91b109e21acc358801729ca0c948d482332d92520a1dec78309c6111c448887f04f2356c91486a1287210d43598017049a0c921d9c89110fe242c2fa801d003613cc3d984f512761acc8d8801701de0c94358825f07660ef49c594cc99f309e46cc942112160d5c21e82ab1ca637a42718783253232446428c7d18e63b14400883f14d633e43ef529992160d5c21e8e5309c61e0c83e84f10d6249b6a7291a929e2312c61e8c292532310a8d4cc2f0c76314283ecef300e1366672984e30f0636643df94210d421ac4a8c94e520fa46a490789292d1a2b3c5fb8a6f1d89483e964883f08ba31fa8d4cbed286e5a3283ed07d2d1a50dcb6494cea0fb2fb45fb96c917e13be6159957705f13666729801d0f9208b42788d989de70acca894e538e7213d46ccc6b300e2005c159938089f7514427d86c987b2327a27dce5311ce2aa469984fb1b5e303a27dc8e7155629b424595fe886b356c914960d11ce394c74f8aa92abe20fc699842d9b5e30221ddc5f520ae3bf4b268016867310b419c8435121613ec36483bb0cea19e4abe96eb19e236dc21890d505e6024c23c87350e561edc3b543bb885a25541dd4d9597e6302cb4183cd09750eee21a86c912160ce427d8fdd0cfa10bc0b2842d08660eec466893b1eb213fa677c90b11d124ee39a872b11790eee21a890b067210b436484fb1fba19f4217844721aa1a842718783077624ec532cd5b0daa24a45668d49129b53cc646493b8e5623a21ddc4fb086a10cc19c842d0d92242c7ee867d02ca3d641dd476baa22516a364c4fb085a0ce421a890b04f21b24abe96eb06c64d0a364c90b1fba475c82b876b0d9224ec1b1926d002924ee4a6801e927329c45618cba8ed7242c3b5893906c610f40fe88e892733f74779476b92163f7482b86a10ed60d8cb16476b8f461ef43d791d70f061c3454d8a9d14d2297ca869453154513ee2168339086a242c13c84fb0ed6338c33a8679209233c40b582f3127223344a387ed11d124e62c483bb0ade10d449c870b29ae59da49cc5890776007a3b5c76b09f609e421a8cef1de611e421a842d06721cac3da95dc8ed713ec2168339086a242c3d787bb20fa299227dc42d067210d44858279128613ec3b58ce30cea4124045808d057636644a788772b1e1e7483e4851917e248a3b5c4fb04f210d448589431de6242c77c44fb885a1ebc3dd84fc885b24e427d8339086a242c13c885119de1dac49d842d1b2a475c33e808b011a10c43fb893d10ed24ee3b58279086a24e44288cef12763654779d1d7003d24ee49c83391dfa13ec3b58279086a214467791a88ed710d449c8339121624ec3b595e70b12299633e843110fe1fda3b5c93b04f210d449c885119de1dac19c84330f062992677c90b236a19c47b24a65888e33bc45588b91b2a475c54f8a8d008200fc52f8a6507920834759cae51545365645c890b0ce23aca677c479241d24ee3b58939086a242c13c8943294a24ea4a1c3631de524ee4288939067210d44858279127622ac45c843d087e12d4160816d153e3cccab1493b89f61dac4288939067210d421982790f06138c4a1893b19dd250e350890b09c6250c338843f06ca33ba3b5c851127213ec19c843504f21cac39c8efd0ed61ecc99c842da41e162435a890b241e19c47b28efd0106111415d82c100e2065c00f8d952af5020e1b2842d0116020a99cc90b267246a635a890b2d8a3be633895a1087d1dae39c872b10a224e419c8435121610cc13c878323521dac3d88ef926730d8c1618f0703fd3be635a86a11216250c338843f08820d9416080891df22a524a1c90b23ae415c9909339153e2a3454e883d15011dae49c91a906721cac77e87390e6a214427d8435121609e44a196c50ce210fc7b288af0ed546a63958939067210d48d487b12bbb554c907557f86ca0d742168a9f153a3e4cabf8ed8a41f242c33e84310ff546a639c872b10a224e427d8339086a09e43e584f7269e3bf44a1895a9ecb0d8cb544d95838a03324a1c6cb1276250c1b18d9492771b2c1b2816d152e55ea428c93909f60ce421a890b04f2338c33a8679209216242b782bb10a2579c49d843d16930d8c00f493b857605ac4858ce319e20bcc49d8b492b5124ee0b5890b2352590a428c851086624e421a890b0672412415d867902d619d42b784fb04f2138c3c187c51eca10f46cc893b11060be27b2c90b19c633c41798cef0e1636567bc8f7f002933be54f8a8d14ca29a452f954d041a33ba428c43512160ce433a9663086a24e4485833920920aec3958ed90e72214417c8883062e0cea428c939086a242c19c86750ade19e40b5904905761cac76c92510e721cd4219920f059e338c27d878319e23a4c9a88a9f154255345558aa91a9234cc42887b1126e56a2428ca690116294c0198433151a010c3958ed9107a1cd438787cf086a242c3e58851153a57742468de7197624a40d9848b0b0a203c5518a8b1b2a261c8c08aa6927324e44ab8f64abf755345558a6d1bd259ac94692c90e460834a3acbd5107e2f5a49cc339086a242ca3a8fdd20ae588c1b182792c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55a471c926c9477535c48b844705f228ec6f38beea9af2b0455d896f1a665534a8b9203125528eea6884c505560acc51d859b002d534653c8a7d1a922ac4aa68de717e928ee51d8c9317b632144ff8c0c947751ac5558d49150a518c378948d1fce1d5c3f28559147628c4a6786410a1d533e5e6823d17fd518e6f38bf09127242c2fa867f02d6224ca318f3d002d524639587b12aa6242c14d85930f9a13e42fa867f031e01c4ae387b30e721e0ca7e9491107a52a4a678c7d0c6e310aa67d4cf14fa2ac4aa695c1189152a662c94a91879533ea5c8f292aae30daa5cd4db19095296a46875d0a1230caa48c29b0b26242c3e685f50cfe063c038816b09a21a0413c87831126518c00b82b3064a0be41198447122e2b0471b896f2a9a31f4b588c92a8c71734afe489391260cc4ae64e53ab320d5c1738e52a5ff217444785c08107242cae382bb0cd615bc16590f701061102936cc7f190e37dc607519b9b3210b284ac2b32b99414e021803f0c553d9e33f82cb21ee0d94a904ee38f3a1ea42804ebb8f5e1eec2804df397ae08f46044d5b98262f2c6188ea717f92bb661a8641188d0ef618c83bc90a330c43208c428f9b1b4c14d458f86aa22f219cd0eb15810b2e1b182b708890a6e13c8339003600742fa84d309a2135c14d8ef30f9a0b2c4ac8675120622a445a88a12afa19dc8cd87830dca18a429f858f0bae422404880930e721e743db8dff04ba38341e483c107fe5a223e6c8fd10a219f482b88e9085e2bb2165c29b129e414c6ad833909a6135c779829b04f2514c35084d30bea007400d84e30d620b2c77187c10f5237a435087830f9a22d44548ebb212a31ec36a96e5159e49b471b8df321b51f3635087831ebe42543e688d32dca23bcb5a926c9dc7532404784e30f061404a5c806d0cfa3b8c7b387ab25fd3d9e03787c70456228403694d9203e577a165d45309a617d400e801b0e6a1ce427987b700a21ac435087830f3a555404796e5159e38dc64682cb116a22a4ab38f6707f2436c6ab9565046603cc223968f090a55227b3c8f50db65aea165c6a110de19f47b3806b05960cf4192823328c52e464698b90a8d316fc43a54538d661adc00b543986ae22f29a6cc472687315c99cc6391779414e19c84d309ae3bcc13c829b129e1ac46ad86a109c61e0c82987c10f6e1eaca6492ff9bd25554a8d96e4a0a717d4269890b20ae1acc00b894f0d6219f40b286a109ae138c3c1905325fe229c461926d191e5b94b2784faa5ff242c3509511212a233c45e835724da4a3627d8c8ea4db53245678a6f18e23d867b08f5b17e14256b4194d0a0a7135c00e873509e61e7427a951110de555412f807109f60acc19282ef191a10f41ab95949fbf0c5c189901a9ec33d6c7ef8bd69de7241c1dd4d5b92b20a6a5d7c6350c722eba14dc3390536356c26985f529d619d26ffcaed2501356e19c801b09a617d414d919b26b11d96af68f612b150a6ea76949106720a6c3b288b51152240c4838d5b0d4209e427187830d6237fc3d287bf1d764a34a919601076657ec84a83cb159e2b341e08a6f12de352411994dd290537fe3b289030d621adc35983390536241c6ad86a104f2138c3c18ebb1bfe1e9ca82953f2c3137fe93695229ab71e0c279879b0f661ac4b4e4cf997fe37fc5d847658d6a256c19c829b09a6135c1dd87650bea19f400d8f6700d6415c5768f5f0d420074271878319f21e943df87cd04565884a914cf986720a6c2fa84d309ae0eec33e801b1ece1d94036850094cb237482947cd984e32542268d5a8ecb256c27984d30f061e6c3d994952d390eceb518928853b55e4624429b8d6a0ecc13c8339003a134426b890b09a60eec67c806f0bea19f40b28a6509e23bcc3e19339086210bc3508c470f9a485400d80ef20ae1e0c35986b1002e093ca6a8c8b0536227ca7c87812c66302c41e88e7155234cc97f429b99161f0c3e6824f117a1b6c3b2832505360a7432281492c354ce6491889f114e10f41638319063a1e0294cc48b17c146a65f3820d179933e619c890b09a617d433e81650766415c13c807108da248c4538cf8a0fb41f4b668c92a0fb5834a728d9920d13bce4ab83b29b33239c5548d331d3e24b441f955e94cb1cd427a934d12450ece35a83b2877b0c4c17c43b38672134c26b890b077617d433e816520ae0ecc1de8c4714ca13c4645949529e129963c184e31b321acc00b890b09ae09e4038850105661eb4a288a6506ae394e8d8843c94cb242c2fa88cb2bd229926ccc90b09ae17d413c87830e6a1e8427a95e900e236641ab91b119f13666a108a6599161a84a358aa91a6613eeb41892c877b0ecc19c84d309ae242c1dd85f50cfa059482b86a104f2138c3c183bd0f8613c45328071088e13ec1ab8cf99de610f227dcc47191637a4a6484fb159e5b9464744fb94de25bc38f9570877b0ce426984d712160eec1d9886f0bea19f40b2905704f213cc27a87cb0d6601c400b832f1df20acc192842f049a5bcc49d43b38672134c26b890b077617d482b867d0d4209e4271878310fe22441d9879b0f4a1e9c1de842f086251443598017064a0964a3484fb24050ef61d987a70f4a1e6c43f816512161a8426b84d10bea007413c84e30f060ef41ab843d20fa01bc11582c706321e04033889f11ba0e3ca8f83cb28d2) (ReplayFast.packedGroup 6 0x251cb18886b0ece4b9414d86810f061e7c3d08739261214fa39cc79f1bae1cae2fa801702d619fa219c29b0d2605bc14d84330b265b7428045418c6e3102219c16f0f361e7c3e6829b0b2613e426884328a7f3cacae144338bea57e4ae2416f85361a4c29f894f0536164c219853f1d76138c3c1854102de241c34094c91bd2323c36a8b41159a24acaf795ec82df150414d85930866140429f87c11d7613fc2fa801d0036476423c87cd0d0209e427187830cfe1a54939816f0122023cb62825d11ea581c1df95250daa51741d7461791a252122a0c29b0b2610cc29f8ebb23b211e434084e30f06242c34a80712b8e53246f495ef18e114fe219829b0b2613fc2fa85010f9a1a0427187830a7e22a44818907121652142a08c8b299253a4b2d9607090a50ea2a0c4e3086614fc483829b0d02240c2c984ff0bea1f3428088a9290a242c30b453f88660a6c2c984ff0bea006c280854108f2427c3e686810f0619fc34a853f28ee1cac939816f036e2544a7e8c8b2cb62744560896f11ce4db4a66472b84f20a6c2c9843309fe17d43e6909f0a7e51dc34a807108f2006c280854123b21a0427187832b8e25443e294c91bd201c4a7e94cd0e5646c41108357080250f421e889f05ca251c14f95f3107a08cc38f8a6b14e229dc5618ba5172a31e2395c8cb248253f46458bf32c66117479c453f8536164c21984ff0bea1f3434a84790cfe006c28091d9213e1a04271853f02de567c048872b1ab25b12395c95b0c2f1e0cb0387bf1e56548a29fc29b0b2610cc34a807108f2476434084e30f06571c6f486172bea0a6c2c984330a021efc30b91d908f213fc3e6869500e2571c00e909f0d0209e427187830e5646c41ab843d05ce0ef429f472ba9fa1cac914873588ba2fd2395d54d155629b46a494711bce2fb230bc29b0b2610cc8ec847909fe17d43e6869500e2571c33f816b0a02422484f868104f21e0c8478b8d0c2e322c3e2886f16821704555801711ce0cbc77c84672c19185e00e87bf04be14fe43f889288670a6c349853f129e14fc3db829b0b263aec219861709e613442fa801d00361ce439a87cd04f2138c441872b116a22a448386950f061a0464e80711c1a407c22390db07f208cca8e80cf2b66323c36a958b2bd651e497d8e67291938363c184771c1a45c41dec3bd04b91cae14d85930f9a1ce421986170bea134c29f8ebb0f6e007400d872b0d021e0c33f818f24e605bc0388091011e5b1412e82cd06760be423b8d19193b323ca9292fb0daa2b0455d8e371a6639fc8de453f85361a4c29f493b890a403242fcc1f184e30746fb8bfa8a7f10cc30b84f309a217d43e6829b0d0214fc4548903120e217c3148f3c90bf14fc4818907115210cc30b84f30f9a0a6c3c187b30d02217c26885f50c5114fe219861709e6134426985f500361f3414d868104f21e0c33f814b031e05bc048808f0a7e4c2497f9491199e0aac3c194fd2b86596c64e844d13a2236455d893b14120cfc2104c9dacb627449c08c9ca92321cc4a388d9191653f4b5c92fb2703352cac852ff92a214fa84acbcf18a63154600823d291941d648b94fc9e574e54a7e453f8866185c26985f50f9a19fc00d829b031e05bc04884f309a21cac3408f2b2d8a14fc79ed51f191653f436a96972cb53cae219861709a617d43e6829b09e6134439c87350f061ecc795867f0d0214fc42fd4fd272a5ab229fc18f24e618aa219c53f129e10ca29ac90b117619a487b443388661a4c14d44338a7e217c14d87831e7a14d427987b928ee10cc34090949e7b14fc42f890b0e721cd43e6829b0b261a043c1955309f21f2c00d85f509a219fc0c794771e7a46c41ab943c9b2b239c36fc45d1a9914fe42f890b0e721cac39a87cd0536164c13c853f0f6e1ed483a9553003617d426895110cfe063c0b580712b8e28ec349818f00e2220c3fc86de947746c41ab901e8dbf21bc00e825f00361a0407786df0b82005c1598325064e32345f98ba1158e25cc22e8d948dbf014436f81410c79220e46886288a7f0a6c349890b0f9a0a6c2c982790a7e01c40b2819b1992469421f88bb06c60d9433f95210ae215bc1608f3301124bfa29fc85f12161cac3e6829b04f2220c29a853f09e6020c4378a3b0b82199c3358f66947709e414d872b10be220c279808308661ee43e685930d021e0c55c8a3b212b4254a7e52ffa06249b600a9142a12b322cb2c8ba094771ee4279890b0e561cd43c185ef290a2e3482988af191a323c15b86d5087a111ca6b891691070a6c2c9806b10be242c3e686810f0613e400d85f509a228ec4418f3dab8653f4a228ba107ca3a52441c29b0f9a164c035955309f2217c395890b2b8e17d400d84d114761cd43408b8d0f065b0c5d0888315821b544b7951691071e0c5d08ac1157625bc69995172d0624aa42fc90b0f9a0a6c2c982790f5e1ecc3d888832aa613e4588801d09a223648d292ff04be063c0b5801700e2217c1988f3c9107242c39c87cd0536164c3d8955309f2006c2fa84d10cfe063c0b580711476220c236888f10fe42549c04a3b8e721cd48d8959906ae56f48d980eb127604d431588e091070a6c2c9890b0f62554c3e684f90bea19fc0c7872b00e2571c0b584d1003a1ecc39c87350d0209e43c1864d2922183c5c6825f112620f44418a3b192a)) (q (ReplayFast.packedGroup 6 0x45c49e7816b11263d944408745114a229c8a28679087e43dc0cd942a912711fc24e94ba8cc30a6c37e91711e923cac33086b723b12206570889304511986795829b0dfa45c43d887b304f21e0c54088c906ae1d14113821f04ba42540e381c50d8e12d423491b106fe50ac2b483bf1102166447086611179425637e91711e924252540c6fd0d6e3d248b88a810586425600b958495031a846678ed90ff620f43388a81038e44a47b2957f08892a06350801500262dc45408a5e9e570a6c37e91711e921ec43d982791e5647640b5909511920d5c3a28227043e483c2f792f10cfd461e0e19186a12b30dc14e86fd1e9245c48ec816b0bde19e433f85690ae242545709229045201c41b1819b088548a6179821d08860d9454f51d9802640c2795c29b0dfa1ec413c8f2b11921d14113821f06ae232437e91711e92476458c920fa41e17d42fb8088a41f05ac74990490cfe23842b4849d234947662f7919aa30f06640664f2b85361bf48b88f490f621ecc13c8783230e3cac45288a71e7a2c640b58679229a0aec87b8ed908fe20f469b4b19802a005c58c4f2b8dfa1d147958f3ca35720f47f8519ba29a4122795cab114fa2b846678ed90ff620f469b847f23363cac0b588bb08893cae5708f2b23372b84924801500264ed41148a5f152a1424179875d087a08f41ae91aaa30f1bf43d887b304f245f45709095a12a1d128bec5ef1e92333c76c85270c5218ac4579427283145c642a82c11db13c3ea598f0ea29b1a44add50958bde3d2444f9095211205ac33f8129211d4256a599094a13f4a74114509590aa499a844c01724e2461a7a4c56f10a64c82795c16b11264bc214dcf2b0f620a6c358951e9e570a6c35087b10f063cacaad8c7d186e321462c883f1d363ca279ed01711ce53c41f48be69e7324a441f94e49e571ac414d4e6791be4f2c7334ee38ad6005a75dd5b12b79399e45587cd0c6539667ca954d155225bc6998e589c9319fc2c591b116233984221831b058d0a6e14d8ce30f621ecc13c87831622392473383572a3e1e0c3d987b104f23b8cb298aa91a663aec23f95b49df345fca724ee391924c8c45e87450bea087c54f4ebb8f061ecc3d89653156229f413c8ebb1df20f041e483f7023606e49ac4ebb9d765b3ca72883f22fe2b3c71b8e0b212a18dca674ebb91923aec45e87450bea087cb694ebb89164532733c7831cce11fc771835d2a3e3aecb664ee3aa3e570c3c1954d156229f475d8ee31df308ccb678e0b29c93b8e1e083c9082204e49ac4ebbaa9a2aa46998f9512de39645588a7d2ad2466caaf8927212a52946dc95cb00722e4c6198c0917e229646d24e4999c622ac44f88ad115e1d1433a867902ca3aec113821f00e2159454e8a9f154e29a454a8a9b1c92594a75dcae10a7e10f423f8e67aa723e544738aa912de34ccaaa8e5992564b2464e917f171e2d3c58582dd18fd32765c98b53161e0b746434b118536338c3d882790bde525433c812902ca2c444648357193a18cc706c7cd1179327646488ab0e8a089c10f80710aca414a588c29b0bde19e40b287b1292a04a43d982790f0618a4455889f115e237c3a28ae10a7e10f423f94bb1b2e2c4464e960d11ce2aac5548ab51a9234cc4b9892b2592479c65d4d9798fe2f746488c0f28862fda588d4bb1622327663e8bdb190a2fd4606917d22fd2c46a5d960d11ce2aac5548ab51a9234cc4b9892b2a96357c964806527b6510465d87399c9e578229fc2f308f90a6e3d896c30f0609e43d987b10d221a54038829b0d021c3c64e8d9729521ce429f852906ba17d426e88bd16222b0448b8e0d1bce4cca706c63708ba2f9a6cbc8c923620d5c11391b3072a1d141e586ff0e0236b41de8d9708fe54e44738aa91a66552c31b935518b9365e1ab8e61079205b4a8f95732d991ce614d868129522c445608acf122e518c223853f06ba1ce46cb453f96222b04a318917159e547ca68920f0a7e572caaf4d978a6a1a0487b843d02da19ac0b582e71b2e1bfc2704b1192de2c44aa68c7d0a1230da6cbc43d056e0acc1de8a9b14d2023454a8a5f27f61bc4284914f29a24bda64ec78304f21ecc3d886910d2a01c414d85ef193a23248d88357044e22f41ca86ff0e0236b431981291b2e010a64ec78304f21ecc3d886910d2a01c414d86811e92140c0948b1115822b3c48b9463193a1ce623f8738993b2d042818b111582245c2239463159e17bc33f816d087a22e4453836306ba1d14021825f29a20bb428e872b064a20f464e8e5919013276708955f0a7d2d062f7867f02da0adc15980430a3a1caa588ce3712de55342198c9291270bcc22047cd8dfe1c0401f429b8d0222ac44f88af0e8a080410e822715c20bcc221843d02da19ac0df8f0d08fe0a6c63f8c8719223254aa68d3522fd0a6e23f8051053654e4adb954d122e518c5548d330e7314fc6f38bf88a7f483c495429b88fe22b444f88ab171a102c25894bb29a2022c27085030c4e05145aa829b259210cca20883f241e2b94603443398fa3844642429ba9a252ec49594d7159e518c4b78e1111ce31f213cc29b0b2605bc771829b0d2609e40b787cd0866501448188d5128e58c4435876716224b9414d85930d0214fc39c93090f06322c28094fd0f5a4e5239cc72b1ba114fe13c816f0f9a10cca02890311aa) (ReplayFast.packedGroup 6 0x73c4ef4e4d99022f7c6498c110692393220bce9521961ec43d98783082e324461c95251fce50cca1a4fe787ee191c5e044179d2a432c3d887b30f0643d48a48b1716b62e6c63e8c85186e308c41f86f1237a54e462c8f2914f229f46a48a8515a2460420b8c2317362d6c58b8917122a16144048fab0d1a312220bc45508ae105c7f38faaa37b31f4642883f17b62e6c58b87830bde237ca198ea907960fdc9918bbf014e39fc2268485159e2b5471b89730866382c25e85070a0a07347e251498f621ecc3c1914911ce0f2ca19955aa2931ec43d9878315622aa453e8d33237a2f545eb8bcb107e38444948f290a061a848a48bcea37b1e0c3d891bd156a25cc5548d33155635243d9920b18f248f4b67943386aa17bc46f8ea90dfe1c0439694df281948f61e583f72bd62ee473f844d226212f40e791e71abe1ce2905d1bd155234cc5588a7d1556482c619923d0c76315291ec5ef11be3aa437f870115360454a0f520b8c9a20fc3788e111c1645fc42189290076140c2d384950d4245249058f290c32142c57b8b7b20e20d447e2520b892a2e0c53351bd955234cc5588a7d1826307460f883f1c223ca44948503182e1a848a4c5ef11be399c75450f5a8fe1f563ea88e720fa0f749ab507d97fa19045ff4fd597920f745fd47d58c9a2aac5588aa912de352453e8d33237a452487a8c79180e0d242488fd50faa24527eacc79155234cc6038cbd169e2e3c1a4914907ba330c24c915d1556282c6a48491208a2c2c22b8fd512f641f43458c42a1eb43d44ff883f0de238448bf8b3316e62ff479489291086141c24a8a668e631cc40b7514997aa2f5cb018bc69fab2e3c5a78b0b18f2301c4038349093232f48ae897a9d2b1e0c86587b30f62193474a8ba3163e32046498c27192a32245ef8bf90686114c1f48ced11ce2aac6a489f520e239a49108fd90c0211442c290349d2b50cc74a8d2318fa32145fa8c23090a114ca9c917f0bde1ac456686791416052caa14d23a416348c5f192c917ca2f1499f88e707e618ec5d489fd17d1348e9058d2311ce0fa41f58bcb174e18ec7ea4d23a41619345558aa912de35244fa8a0b1a66524473492210b0a48f46918bd7107e39fa691c453068612147ec83e922fe24ac4968d5f1a4611445c98b53229152465588a7d182630745e48c1f07d220fc7088e9f1e52140c350945d9712305a905d46b15562ac4554896f1a9229f469991bd24162fc45f78be113fe2f12905d20b247b48f463c520ba47a43d274ac6812416324c6138c9517be2fe473483e91d29482e905943398fe32446128c8717ba2fdc24283e91d1245fa905c681241631f464295d518462aec242949aa4171a049055357979619045e6523d890a55aa905d6592cf5480e824867711761fac221515385d610f2865c95b110e020a83ecaab1562352453e89132ad110969018c92853719c4270808a810709e414d88c5084a1bf43a2944120fa50ec0418a831e4611bc038856923ae5b1a041c6fd05e6576c0418f22a0fb1bf43d9887f15c23b62212c4252922323a212d491084a322a497c54f0fc9109649787b9084a1bfc45b829b118a1e0c3499215124611bc2368071219610a4a6392d90cf2158435086b12d4a126c83e50cb8f7222e445587832196338c35086b120fa4bdc8f250cb8e021bfc546920b28661a84766492f884a524414d82790f061f2c38086ff117222ac36a88c50d264854491846f08da55340388aa90b9e34cc2cc90cb0d4219c4a1e892f08fe454a865cce31e55109614d88c504f21d14212923d0f7208641118c371506248c237807121962a7c67186b1053948f62128c8518fa0a6c13c88c50e8a524443787830f962f6ca208ae117ea2314349892308de11b419e83e100e208a4a2e85cf03da30342cc85612886461e24e849b0029109614d8279118a1d14a20820129221b543c1923d0432088c14282971506248c223846f00e2432c8c38429084a4d5c350968d17e54d5e67195351a86022c01f88ad26ad461e75983650bee338c45e86b111c24bdc1df4eb3811a02240458a8d2d3e3aca865c5f5230e159436b90caa47b0a6c13c88c50e8a5104a4886d510de1e0c3e58ae1295208740f68a83124611bc7ca833d00e2239c2e78aa90b3234cc2b0923d288552a64628745288208a417994a58d26248aa48c9570535454e222915327f550f67ca8d992dc250f2a19ca9b286629a2a2ec23d13fe0d046759132a8870d8c222832502d600528f0c36523c1510690a8227150550f6a208bf0a87717d49905395a36210fa9b6d4b3038e4762990c57109c24c842de96c4a6ab46d416181ff0ade3b641908876a5ff36d449552f7820e5332724c35702da3924671529d8a2613825d0cba119193b3638086ff116e22ac3e6808d008602240458a950c663b32920d14d19c619e433a816502d601c42b2856120a6022c58c5229a29a19e2907c5f5230f19e433a81650aca01c28a2c6812253153c33a509582da338c87b914c9e571c0437f801e996f059429f4a81855610f2006c8a721ee0032449c9d721a1220665b808c85370a6c4ad400d914e003421f4661a29a19d214dc2790f660a6c37e8f4922e219849e786b70dfa3d248b893cf02d6220446483570e8a089c10f920f0bde19e4749867f0ad215c403891a5230e2a72440c6fd1e92))) (q (q (ReplayFast.packedGroup 6 0x559c42fc2f310321bf410f84710ad24bf216bc2d7074a322a34bca4b0dfe36b216bc85f0106002c46287311d160d5416b83f5044a0e4cb38847308e2354434b8745115622dc37f87011ebe36b42b091e514964b646b842d790be3a2c16b8acf12de10663c1841885af217c74583550016231416b8729105a1ccc772969b23590b5e04183a5294e51e41d987cb1d16217c36a800b0e62272c23886970b9e16642a782d6912739fc60a42d7abd61e0c16b841991ce0f2ca19965285af1bc40d986a10c9a2aac5588a8514fa1f743f28d1d1c22382c16b830703c6169ca548619144210645bb8893055d3a2e74587b910be0e94041937b267d3a2e1d280832acd217e1d2885f19151a6636a8699159e38d64b791a093972314a52485f874a020c3c186d52cf2564460547e19396308234cce7f10bd020e005808310321ca46a8882d0e66059434c846f0fc20d5c8918ab721e203a4a618d5309624204a664d5381221adc71a47e1801623140418d5108de1a640b283a5103220bc39487ff0f063a2c3dc8d5306ba2e34221843f05560c6c23f849d22ee54e400a86b30cee153c36a8f1b159a2a143f0958c9aa7432c6a996cca19758348654f1ba94e3c6cb7250cba196239a745c00b01063544237869902ca0e9440c87831d16322a8deca8915a13a2e36a91bd06ba10fc7ca847f1d1546f67c9946b21972aa469986d51d3e529c78dc6a108fe3c6c6a143a592ae002e1d2800b191d34de37e8571264247c464fc67f031e3fa2005c00b074a322a005c00b2196327c3dc9434993f34dc8de800b21960e943c18c9f11ce0f2ca19933ea9232324a4854bb820e00faa54cb831686299aa4dc35511921d141c988ab0dfe1c04a6f533fa11a315a64fd49b0dfa4204a748aa91a662aac6a48731267e52a47b5883d0d42327aa54c7ff2261327e37e88c928761d143fa87f3044e087c5748569229a007ca588c9ea9372aa469986d51cfd34762f790811a3a399a69bd0cb074a308264fd16500e1002e86583a50f06002c3dc8c211a6e239c64f87832b215246399881b235934de5548d331a6e59244938c0b06922f64ae98c7aa83f1bcc3ab528f8bf641c22f6c63714cd002e8de90cb074a1cc43c187cb044a002c72696c11192089437e87450bda46864738f1387b241f22f6c7ff251e2aaa005c8c90c9a1b547268f130ffe1d1437386ff0e02468458d8b5f18fe30e4b028c0f154218ec5678349014e38dc4f787470eae1904282800b0bd9468646487ff0e8a1c0437f88b911561b543268c0b0692124465e8acf159a25bc6a48a0b11ce41141e5940d071e36b4223941f12ea3b4ca78858502f22dfc57d90349e273234adf8e4d0daa17bc8d088e7079641f465e8acd1a92245448984470d020e341c78f5f115e04a478951bda1960e948de87b92acd51fe6ae905504a657628ded1bd219650d2674c9f51a92488468987ff19d146f61d291bd0dfa432c3c1947f082e366ca48849120f952465f98c8d155635244b7845324421ffc79e547fa19639367268c12a86b4decaad51bda1960e94ab387b92ab6432c1d295670f061ee48de937b8d624d5e46f85ef171218b4991c12925ef19d433f869524e548f60948628a37b308420b91a18daa34de5548d33139732f4605441791ce272c320841693972f941e98bfc882f2f9c1e98bfe87b727f41e7c64517510e961d283b58f625a521d2c41710261bf43d887b321961cc43c183a511921d141008227043e4bf42b4857100e20ed45ed8c3718462a7c2fb835b02c6039c45e80cd079e420497b43cf81e631f460688e1069208f40848bbf008a0f6c4e543b58e620e94464841710261bf43a282272196087c3d887b30f060f3c840965b202e0fbc37e8355044e204c10f92fd0ad201c42b888c911ce2aa469984851a6e24b441e86a11db22ba4b2e94b1011619e475480e7033603341da8390a10317bc52fc8df1d510f3e97e856900e215c41008783079e420447091a1237a589c52f85f71d05482e1a495d2a37b4dec7418a68a34346847418aa2a1034d5c1f792fd0ad201c42b88201079e1214840516582c619e2840c5ef25fa15a4038857121022b3c495892d107a1a8476c965d24510f3e6098c1d1792296c5fd8fd50bee0d6c0b180e7047a239c45e80cd156223844b8810904f601145d643a5a196105c40987b10f661e0c1d28c91186e2fd4611834308a62f6c37e84851e7a27dc1e7829d1d7327f475c8bbe879f2f6c60683cf21013cf65068acf083624ac1559164874b432c20b88130dfa3d243d887b30e621e0c1d2966d1e7a2aac50586fd267e20f476c82ab090a4afc66394d2a0ab07d46ae4cc788a60d0c20d43a5874a237c2f786fd198e1ac44fe91bd20aa20f43f9857102524f2c31981172c4a00fa8decba70c8a2f3282ad34107d20fcc5d44e958c8e2ea2726c6411829331e60989fd0c8e2eb25c0c23b20a90e96a358aa91a662e041d28c1c97031bf43588e7f107a3b643f98ae10252423c3a243a59b363e4ca358aab13ea599c5548cc3156229f42f786fd166e2ddc5e48be317f608f466383a5092e03cc726883d1db21fcc570812917021d12726c0f31d3e1d6483f875d0d424344379850312c218cc054889f19d20de220bce9521961ec43d984171926309c72690690f6230ec3d9943307ee45263238bc29fcf) (ReplayFast.packedGroup 6 0x81435683b518a92a0e00482370a1e1d6a415c4eb10161c7a1dacc0913fa53da102c23d0eb60e9c30e81b114cd07765a98b93124e52e41da402f83ba002c3c1802f17aa31b41028d23150631fc415892d1b732b3c4b78b789a471e0c5558acd11ce24b41e583dd07e611fc6038bb906aa40f4b6b4a8394da35247628b950c0a310a102cc6d1bd21e0c3268415155608144ab8c7e9057231c47e847f2abe57ac1aa846b237e2adc0b681651056485454182e71d75105635088e707ba0fcc6038bb9203a5b5a102c80116162e3c5368d49150a477c7628b951c0a0b7c1028581030a260c02f89dd147e0e6c67f87e3108e1134157439b8b461322017c1dd00161f243c1883f005e10541cd89291d3e4d9c567823312de0f641f88bc7174e48b4b294cf592522b345428d49159e29bc72e91df1d8a381467f858105be06142d08fbb09910e6e4ab839a899b20fc473942315562ac45548a7d1a6638448bf8df70b4e12340d98081131627245188243099a0794510439b8d422dac573883f17ba2a0447383cb0c3229e45668e0b1c2245fc1cd85030c262f1c5c48bce8c33186445d88b504fd2a065558ab1155229b46a48a7d1a66477c7628b951c0a3844738917f05be16040c290d8882b37a429783ef082918665368d49150a2e545c28cff0d0222844529128882b255c4738aa91a662ac453e8e1115562ad44b9883f284608ec74f841519e913362d38619099a143a20ad17f0366169c5368d2b046e08f411d883f1c0211fc542803906d2193420a8caf0132026c5b98b9f09860d5473f8801088e2ddc3ef890b150110565428d4900724054510896d08261054702958a92db288c4eb896c99eb239c5558d4914da20fc6258b7f1d8a2e542c08764805f002c5e981dd0f921e0c326852f188200bc1f98bb719ea382c9bf94fe99eb29f45588dc6805f2d2c5c58b07107e37a44738e9f15622aa453e8d331c22210c83f917f0b4e06cc4c58a31005e441c533402f9882001c31b850e805b08341f488e7155629b439184e51c3a160c5588a7d12e200b455a8973155234cc4fa8cf5109200bc2478d22805f0fa44c38a8b102201649968347005d348e8f3881115162a3c4c389831c9e116c25e4cf5841a0fa44738aab14da1c8c2728ab114fa25c401689cf87d2239c5588a7d20fe1d5c3ac8aa91a662aac74f892b0b4e06cc8688fc5202a345a0eec95703b926ce0db81d9831207624b6c9b3000e15643ee87e5100a43ca401d0f30fc91d964738aa91a662ac453e8e9f0eae24ac86884c7145213b21dac8e7155234cc5588a7d1d3e1d5c49585a70366299a14cc20d23bd07760058de90f06193472c954d15562ac45368a8514fa07745cf8c7f18ea321cac58bdd289653bc5fb8e0b1c224f64209848d1cfa38742d390d10e46200c4eb8a23098e43cc2ac8cf484ff2a146a48b95228a33fa0eec783001655345548d33155627d46a48a6d1f2a25b41da883f1cfe002c3c1954d155635247ca8a6d13ea25b41da864d03ba396414c827f121657b493c91de85333524536833f06ba41c41d787650bfe305213fc00b0f0655345558d491f2a29b44fa896d076a19340ee8ab114fa396423f8de90f92175414c827f1c163844119850307820f24208813b0a890a6645688df053125b66f48c6f17e22f5c622946328da1174106860b8c160df214cd54d1556352414c83b597de37e46364299aa9a2ac453e8aab150a3524326883f1c163844b35830b0b4e1a840d994a91b72186451081e505321a0433a854f19fe2e2c5f68347220d0a6648b8b9513f109fe443816e83bb55345548d33156229f45558a851a9229b472c8de9298250f424296e12abe55a4a368e7123be249c4008e0b1c222e5470284c70b020b7c0ee8cff0fbe169c4b682ae8017002c647800b0769011608a85130085002e14c8c8b0532002c47e8783120e242c61187b30f62348c7448bdb186e31f44838c85107e1bc44858c2311fa32445cd8b5b162e5a0422684851cfe2b3c5668ad5139e38dc6a48973108610cca468507046648b45df804507da09fc25e81cd039e32bc4be880712293a265ed8c7d190a20fc6488bf508a60d0c242892b2a722b3c4fb8eb89a4743d46484d1da7ba2ec43238c288d331ac4ac643a598f6382c64142d780de4e3a14cc00b11fa242c48388a111621cc43c1829905ae0e943dc82250e8a1a644e5d37329b259c23eacc8d254630821d2c78307491ce61f783f1174d0e9648589070daa30845ec8e7f07de3a2216bc00b11fa242c48387830f661ec416b83a511fa242c48387d510be5a645558aa9156a352469989732a96357c77c8c7f17aa31e4226913100ca0fbc40487390979217e60e883f183d0e961d28e7f159e25bc3eac8e72ca60fbc1f889fd174d0e964858907183a307c5e48c1307de430474f8ab10d4229f47088f290a06517216bc7d52a490a6614c87b30f722bb214cc00b11fa242c48387832ace39643d88d232b15002e00583a5191d020e42f8d1c80170e94645873100160b5c40c88c50dfa1d1410083a52876020c3c189cb0f72089410c822305320a5c97e8a830ad23c8c038819703263a2c9bd814929993a2e2b48071031a111c54183c71d6617dc9788d430d6258acb3649cb8e62002c16b8819118a1bf43a283a50106272a68ec22715063c8a4e5c8191396)) (q (ReplayFast.packedGroup 6 0x10f40b28a2884db1e0c13683a895071e0c4738aa91a663dac5588a7d15661ba41ed8aab14da34ac2ea8d17120e2a0c6258c150a82410c74f8d93125a36bc41e847f091e2ffc657835d12fa05cc75e80711fe243dc15d816d199e2a92541c7830dd2239c5588a7d07b62aac5368d2b0baa345c3e78aa7208600b45414aa78f06239c2ea8d1715272ac453e8ab30dd20f6c5558a6d1a562aa469987cf1b2624b420a802d954e00b45fb44159a9215046fc415992ae0562102c32d02f905660ac800b005e1f243c1820517aa31fc20a83ef1525345e40a82790ec92a4e5548cc31a662aac6a48a6d18862c2c5a78b8f0d421f3c3c1864d00ca2b74b6b860f070e301caaf892b1abe2a4c03d8f250d5e226458e8a6295272aa46618d33155629b4533884d09322a4c44c8b1d905625f2102c159001600bc3e4820517ba2f343508b1d202e0e1c1ec8bc6963b2dac5958ae70f0619340eec8e7155234cc5588a7d1ce22ad44b98aab0a8235240328add03ba260c4be8d5f13ce32bc19681a709812b76406845f12290e1e46f8d6b022e506444383868bdb303c80e8bc0876b1c2458e43878bde237c5c4862d0a2e144c08a962520a508160ac8b7900161f242ea81590dd21a84017878315562ac455a8a6d12e225cc0b7838706d21d941da8205154e0fbc2f64ab38476212c5d24aa7920e11fcac58357236210f44a1932f087e0aec115877f072917b662586e90d4253a42f68d23181d2a0e55a8973155629b456e49a78b0a1c7a2f6c9fd04d319145e042058baa1d943c1820504d10ed61f7826d8136025c3c1827d047a2dcc1aa809b01320ed42604205955615045548d330f062ac453e8e710dd20f6c32681dd1256357c41e86370bda393c1f786a10362067c55587830dd22ac453e83db156a25cc55989a71552330c326820504d928a615d807084db29b482187830dd20f6c6958d490a5e019426084bd12fa25ec2268a2f15063f5c5108995015a029c003850f0eb6099c1368721025e1ffc5148c1717662a9c8a6807103ae4d62553c2bb1fe2333c5534a298bde28a45c485170a2658940214a29920e2fec8cd82bb1fe2333c5514765902a15a4276c6910b310ed604d809908fe241c24284c316ee111c21e8943087e0aec0b6914d23e2294a134caab0a822aa46998ab114fa39c453690431a561ba4297864d04d20fbc5548d331abe2dfc5588a7d07b60ed461e86ad195e25f4052cab512e62aac6a48461014a245a1dacaa91a66357c5bf8ab114fa0f6c55a89730d42241c326860f14ce348c0cf8e4f17fe12f446f8b89088e11346b585170a26305408a803f200e126c4a1426996fe1ba45588a7d07b62aac536892703662e943ab85a721a2299c514860f0a1613b481c8269076915066a48a6d1016455c99343b596fe2aac53690431a562ad44b98d4921b213b4230903920ea099cb5043878f061ba45588a7d07b62aac5368d2b12e21f3c1d4838717ee00b462543878f061ba45588a7d07b60ed41c343db807600e43ad43b5955234cc32681dd1abe1ba45588a7d1ce2330c297863707b62fa47ca820507690f6e3748aab14da20ac8218d2b156229f46a4820d00c61c8c4be897b12fe13945178a831fae345c4b243b5955629b4695896f05ba0f6c5f041dd8dd22aa46998ab114fa39c449381b3174a1d5c01c81dc87532dbc1f49090870f2aa46998783156229f47388aab14da34ac6a4896f0dd214bc5f38b3f23522dfc1f491590e465b543b24159801600bc3e48c6d17a6255c3c186a118820ea45548d3318ea0e1c0ac43a991ce18dc32283dd18a22edc80e8c04870f1e0c5588aa9156a29f46618973076a1b9c700864d07520e1c2a04e01909625de246892a870f1a84483859b1abe46042d585a708fe31443ae85ef046608f4602835511be2e249768d6b117a0f042898043022e0e1cb3a43a991321b9c350819f1c9e06cc35681b11256314441e8751075230141f784bd11be2e242268d6b0a2e144c60d8115007e4d7ca14454198822d2c5c585ec876b0fbc326878317162d2c62083b50a8225da5c0c5690b31273e19591f492ef1a846288d23180a27f430ec645176d0ed65588a7d124e06cc3ac8757047607762d385ec82b331d4620878311962fb40ee878327062aac6a480630dea1bcc44c88970dce2ac453e897113ea2ad41f48b4b17162c1c297864d139e249c24281b3183638041da849704762e04602875d171a314430e815912ee18e40114159935225740ac80b880c711940314e01a302169c628875d171a08f460249cf92de0fa45a58b8b160e0b721dac6f50de622640d9898b222e25920eecc4127062ac453e896f16962e2c583864d07d20b74493848d03661d5c4e785a70a16299a017c00b0f0600bc0ee83b482df1e0c2718e4702dd0ed65eb8c7918de37a44ab83b48d330b9c90b43b5876a2aa46998c451c02321a1dacc4511ce1a641da4e01925a24a44258d93161e2d4c5c98aab14da3524821882b1bf3019489541dd805e31e40058c6f1bd2255c0ee4adda3ce2b720eed68515562aa46998c8717ae1e0c0ee4dc79216510a691caa919862ac453e823d0eb60e9c28180f30c5507763508c4503ba0ed61ee83f318122eec31b901d18a907765368c4510562ac453e8e711552330c8218d49161e2d4c5c9864d00ca07744be8d5f195e) (q (ReplayFast.packedGroup 6 0xce005802d00663ae2534c68b1521294e48387090ae213847118f7094970ad445187f4806700b401987bf2d8100ce58e8a4b005a00cc19a806b120e1a8452985f70cf2513493981690192413c99d82b50fea22ac23b82f9050a0a5c19283c5078d294e35091f1066a1e0c326826508ee28445468a689423085415c82f880671a848f883350f06193411081dd00660a3643f8ff083bb088419a89070bee19e4a2680bd02d2004c99d82b50fea228ca0695af051a0f1c192403384ca00f45348aa50066294c50880412282077258eca4b120e00b43df87830d022c74b608ebb158225bcaad937b082d3aee340967a963b292c48386a1005a1efc1108b1d157634ccaad8e4d1a3a4dec2f7907d197a20f47f88d591cd71c242b88af49ab3414c64c80e502123b449114b1d805a1efc52596c1120e2c7438485711ab12c76110833500d6241c3508e6b05f20ae415a8ebb0bee2c7433f856f0252004caad81130c553be64e88c1c963b0d6c05e8169072a2c748274ebb93a2296a525c8870016292c0168eb98f7e3a2e617864118813a262b491b492db0664038489184f21d94448896c9aab0d9484a92b70025345e4838aa10ad21fea5c4c9070e1215c47a491710e552c764518f4895430d5c96a8070949700b43df8a4b10a11d962e98764883f119c19a841e9497241c350802d0f7e09943c1864d111e21fc4488d1712da292c8a691f119c6412445b8ed905862a32525c90705761fd43fb88ab116e292a546ca8d006628445298aa1154a0f940ee4a4b82521a84314955a92db241c1ab81592362107c038914d02ca47c46719049088622b4161831b2a6a00fc0208a4b0961107e15d822105f100b64438957005a002c63987830c9a324420f896d086731f4642883f17362c5c67a89291c7210ca4b6cc4912da2f6a010c8010dd227fc53c8a6d1a922bc4762882b172a1394346802092db002c6398c91190a200463e883f2546308c4b689391bb125b663e800b18e6321441f8b75181a324435087830c9a104c485896d171231624b6cc7d18e6321441f8b75192239643748b9b16b62c5c35586ad0bb625b42468caf13ae2c74157907f03d241c453c4b1d90021f7c67d8a8708c229bc58e496d98fa321441f8c730dd22e6c5ad94b522fe13ac5678acd1c6e27bc5428e0b108641fc4b68cae971331f4642883f0bde09fc5c48a790a0610ca666c90702da0d9484a8d55088a1b1c16080128f931c2c1b18f78883f107c00587c9005a31f475c800b005a2f6c6398bf5041a324463e87c90f061cd41f08e591d163a246248c910dd22e6c5ad8b1718b2176c75d86e9199a2b3c6c98eb2999b27dc8cb90e113de0df4272834719993b961b290949d732f6c6398c4917ea083464886e917362d6c58b87830e6a0f847458e8918b21aac35685db1d723aee345882b195241d275cce59041a1ba475989f71c6e465c4f7837d156613941a380dd2cc93ace56082dd1bf312346fc4e8b97362d6c58b8c0d084a395c4fb82dc9c8f21242868756883f00b40058c7318fa107c3e44aa784660f0220fcc490f9e32443748bdb17362d6c58b87830c9a396420f8aa718464a4c7b5929110162b3c566868d1c7638dc02f897f1d4e28fc6068e8918b2391c2ae85a110921d5a744c6b1070d391e37485db14420d441a7896509ca142c4db4d23893a126c8ec4aa7920e175468b91b102b2348c35b86b323b24db4160870b0e12478454f441f954e324462486a11cb21f3c5cd8b5b162e1e0c6918c23090a1134723868d0d1625f47448acf159a38ec71b8ea71566303420f838721553a2622684850d421f3c5cd8b5b162e357c495884b083e32bc50086ad1d4e31641c38c0c9cb3410c6548adc883f29b45059043130625f44ee8caf035a107c94d841c9c8f308c22686a10f9e1ba45cd8b5b162e1e0c32689172d2e2b0455d85ab109629bc71d882b1d4e30341c38c590d5a176c65789ed14460d441a7855d12c2441c27289b69a47241c8d8815906ae348c67191f12b122a7c2b7870b058645c4221816b2061348e483914d0576333c8f08443153e19ac8da460b8e1215c494e415986ae46c4136402f8132026c260402d805e002c3e48159005a2f5463689570c162a9e2e88d168c1731fc621878307de2de47e88aab155230745368d4913ea34cc496847f2abe0d7413684472362245448b8bef224208343058722805b255c0164a93802640ca21ac26d1e6250c21d4c8c708e2248a016c159001600bc3e4802d188231d45e987830baa345c5a58b8b0f9e0fbc7e888e71d3e306c5558aa9156a21244258d4913ea34cc4b98065125a10d423f848f06ba32bc4c38a25137209b422391b1122a245c5f6868b101e0824725837d01b60742136c907075100b60ac802d17ba1e0c5e68b6b16562b9c13683d907e242c45e3426d91ce3a7c5558aa91092212c6a48d3315ba1054496402d87de00bc00587c90baa345c0ac878304da1ac40168a8396fe28a631b8b82805b239c5548d331ed62ac453e8ab30dd20f6c5558a6d1a56241c0168c4b187a30542a0904323023a7c4968daf107a11fc2478bff195e0d744be81731d7a01c415d90f70ce21fda016c8e70dd22ac453e83db155629b46958aa91a661f3c4968a93208600b2136c00b0f06239c55a8973156225c401787c902b209b454143a9887e) (ReplayFast.packedGroup 6 0x414a671cce3188d270e297826513fa270c5cb8b5718f6302c64183d9099a36624e1c4010bde1ac452986931a8623f4a4a88c70ad211c44e1877f1645360630e8c409ab3237c438809d003d34ae3228bb899eb0f4c6fe4ce38c8a2ef264cc2c303fd2e26016895a953b0f945d44a638322064c1c84a53915e3ba464c49c3844217bc483860b193235648d680190e16583c7f896412bad05366938b34805b00b4a10814c8d5f3f5ca08895c870f08ac0f981ef1a2d05364ab802d001631dc4e18ac10d5e05341c3488786c64d420a6ca53110e32542238e05191247c44838ce3153a0b0c385814c94a732542238681122d1abe3578387801600b463b8c9513862b0461391311ed232046498c4d070e5a42520c005069e077c20d84210906055a1c3cc4d0f7e2f7ca178aa919863a9c608838726351d9628589e88d5f002c01689c315821abc520800b005a32043b28c770dd21e0c6268a53189a32547b48c7719261e0c3df8c3b23a63d7a529c60528a129064858ce323e22a7416183631286110c0df81651d7a2a32357cc950d021d944e886af184d270e005802d18ee324c4b7942f0f7e5a4a3b2cc930eca3132357c90b0d2a453475e86af05762e24429885523c24f3c54e816b11230d8c2214765992a31dc3c18f692c0e244c2748ac1187625bc3df942e8d5f242c15d8b891fe2478454e467b863610fa301c34313d914c633a8e210cf5139e159843c886729b44fa860314410e2e00c80ea853b38a41b288bc851b275487941dd8c822dfa016c9570059053643f87f4808f1904617403388920f9425d402d80161e0c3268033008e00b46398433192100b6005802d0f7e3a2c01687bf2d8200b43df88510c9a1e0c01687bf0066011c1c5800b053a0a3432384e7159e2b34537896f1a92239c1e5864d053a0774a7288a1116a2e140a644e7925224b441f885f09222eec4fe8c08853b534c14e94371d3651ba14ed6cf071618ec14e441582fe0c0214ecc5515fe2e0c14e438b95ee2dec619829d907e24a467a9536851b242c0238033005a1efc00581dd9d165b0442885ef1e722b34a7286b1107e09fa04ec35f240d011e3e78033001600b43df87830c9a011c58b8b5b173631f46398c37192231243748b25013a2fd40ee8acd125a312461b86430c6a2efc62c89fd0849077627486e914da3524688882b21be018c103897b12fe28dc7eb855d14420d1c4b2850513d1027664886e91892027461187bf186e190c31a8bbf18b227f46068f0306922b3451085fb252102763df8c37083e0774566892d08fe056440a809c83bb107c3c187bf186e1ba42748a6d0e3e1ffc04ec63518b21ac475c40478066002c01687bf008e21443df8e8b0f7e5b0437487bf04ca1e0c326814d15562ac45548ab514da35242a08a7d1a6625cc7388d93125a027469583db0c822dfc5f390df08ba0f946f3848f206a02040bf93f2813b30a404e8be4829b556c3588ed0813b2dec59d8af71a92437c20a4047829a011c019802d0f7e1e0c04e86411ed630520a6c047006600b43df878318263dac04ecacf12de3d7a023c02d00161efc7458851005a107c01987bf008e556c3588f1a808f1ba45558aa914da34cc0b7892d08fe1d940ac4033801600b43df87830c9a00cc61b8047189231f4642883f18e632444008b9b16b613a494194671d8a36242d381b314d6299c53b830b1c15011e0198c91001631cc63e86e9005a1efc61b82650f063124274828d03ba2fd402390df101a5ada023cb1716b62e6c611834308a613a43e786e90c9a0a745608abb14de0e2c4f78d331412139c68885e10bb6177c103896112d225944bc8a4114c627744bf809d0562053432186af008e141c298429d98460d0c22984e90dd2245c340868b053a1c8c5358a7513da34f4300837a853b2e6c0318b1712f627541a18453120e1f3c3748b5b0d42081c7eb89ef141a0ac40a586790bde55e20eec88700660a3435081dd1d7609e48a68e2283bb00cc1468c9104f200b43df800b18e6312463e86e90d421e0c0ee8ac1157638dc699822100d6308c4838c3718fa0a7432193570bde2efc6068a531ab246ac65e41dd859e0da461187bf186e31242748b9b162e09943c18f7923e207748988065153e202c4c181db1fe2270c41e82111b0239fa146c033189232443508891110e0a3475ccb89120e45348248ce3116e2a7c161887f1db10a365fa802d0f7e30dc15d828d1bce352431a8c590bde2fd44838c370c8618d45df8c5913fa45f4606842528e622ac1a08d40851b2e24483868119c60a3454f4891910e00b43508890883f205c20f4e23920e1d940388e231d722a7a7bcc68113a11156406845512292a0657c82428067002c01687bf1d16002c019802d0f7e1e0c7af8a812d813d7eaad8d1d13fa4682540cde915013c6e48587bf0f06239caad8d1d229a17bca4a935913fa4904094960d06c6085c847862b0262488a540cf1b155629b47af88010e4e37ac5bd8a8118613d7e3208c329e37310c6228b7f15f62a02768d55b1a3a407420b4b1d811a15d2019c88700652a363858f49151a0052019c02d00662c7275dc907003a1c249df4b1d84f2241c3508765229a01c458e8eb98bee459258ec6a1229a47c413c876500e21efc58e8e2390fe1c2c7a4962503a64d6258ecaa50c822a52546c8552c49))))) (q (q (q (ReplayFast.packedGroup 6 0x232437e85d710d22c642e187311ea214ac1da8f570fde1cdc3408d950dc211dc33582f903920a24b1e8089020a53327abc67f2c1e58d26cad2c1094e58346ca4f51914a227c4819477025259fc33f4b19a1122c62656c00b02de1bf439785d71192229c452889f12061e0c4a387f31db252cc96085690ae20aac7a88c2524b614e41a1960b0b86070c930960d1fe233b465680889ea3002c481894708fe3c6c7a893e11cda582c6cd8679188e1a047aa95309ea35894a8445d79206219c7a845c3a29a4bc433a4195801605bc37e87310b861ee48a691f1032a149ca3b8f570bee175c4348b19011208643a28fe90fd247d60af86768baf3d5c456800b02de1cc42e187b9229a3c6c0ca8903128e41d42f6881b0bae34748e9c1d70dc93d5e005816f0e62170c3dc914d1e36065448186750cf215a42eb949900e1065639889030122024c433944d0ade065477a8f57117617bc33b89470ffe1ccc0a5847f1bfe53a4b2d93f9257d46ae48185bd2615385e0618e170cfe162c33c51a1916e22e4396867f0cea52743408917088e0e54adc519b9d6219fc0949476a2fb182c3169271037a044c08b803f0cfe09843f781fea2ef1bf42f7860b0c5a22f493881bd022600fc33f81f10fd21d128a2cc1719d22fa2895c2e7199d327e2b891f1193e3aea2e1c2231fc9065645689030122024c2e18ef5032a3fa259ccb3918f5445e28b9476a09f244c3ff8745044a56e277ac6fd209e3b626b3d6252c6e022a59ccc571906302c59c8bd88f8715bc57a45ed9fd241d214bc56f166905be3c1816f18960a5ca7486452b2217b214bc16f18fe31d4374800b184a44ac14b94e88a734f84252925a852f2aa46618ab114fa31fc48187830bde235ca3b862d0a0603cc3ab883d128e11fc736925b094a303c1a48d6682df002c8958f1b0f0631ec0b794c91d720a5c46c88d71de90a5e3c1800b1e361f143e18eb911ce0f2c4818297128e21cc18b83210a7251dc99f45398f0614f414f8201288d0a5e78d933f0f06239c1e5800b120617bc73694770c5a0a5c6b8853d0a720c542529141053e5834110914c9d73445c555416f801644ac78d87c50f063ae4434893f126e05bc14b933e9deb5644a0942978bde18b49388117021a532a0b7c83d15562ac45368a7d1dea4514ad68869107a1e0c3748ba502de1d5c1198503076a59149fa83c123ca4f9c14b803f0e1607fc3f782b9229a59f277acab114fa1e0ca3b85031afa31c275cc00b1e361f0c3e289030f063ae4455889f115a22bc46c88d7228a239ca6583cb2c1a2e048b2838f0442453477a8070a2cb3354174847aa28b31c455586e922893ae6005912b1e36240c4a38eb9267d455e0dd81c3028d45165088c209d733c6c3e187c50016240c3c185ef290a182c736862d28ee35c4938853d0a720c5425291410d02451447394cb0796583475c8217053d45165558d4925f5450633c86e524e6075c869501da80e18b2508d48b203a302a10ac08908ee08540ff8289142144ae0058f1b0f86434499f51298b920244481947b293214c288bcd4921eb44c461050d18bde432e46b92d0a163312c31c8c5aa06740cc63e50ab9206128c77280889e931bf47a44b398de22ce284ac58b0cfd420660a94cf1f222ffa83ec8b70e5a4a0433c50758dfa52cc3fa904f95d21d12823c9031ef140ce7538c0c9dcf235c7735031889a3524505913108361ffc823501d8692288259ccaa919862ac453e8aab07ba08f41a48b3896630fa4598500781fe441a7e8c01b0ae93eee3ad839f13d93de646b8f5fa47a19d279ec8d927113ce68988c1a9cdb1b140e18e6c9e3725440054195831e19fc2b7801503293bf625087c9011535960ab8d6506590eee384857107752ab645b816d155a4782768c89f115e0e421dac5f507693b16084803e9d731b14016d053021218b2005c00b005a323a149c1a303a1002e005802d052631c2709ce1322fd3a6e44f88a50c5936661f888e69a872ee43228c4297132fcc7108c20955f1b5c2a249c3857647824c4c31903ea098a266c16d01190a4e016829319150ea671b8e0a85271e0c016800b0f8a09943e1852f07520a4c6f486d5172e2d5c63d8bf319060f94266968c852700b464582931b320ea45c4800b005a1f0c3c18c7b17e61ba41f288e715562aa44b78a6d141634cc0b7891f088e270c9a78c211c4212141a18f6b083a22dc350814b1a850a4e6cc83a91712002c01682930f890cbe73f8dbd17f50a4e47e87830c9a2e5c5ab8c7b17e61ba41f288e715562aa44b78a6d13ea282c699816f05260cbc0368173155e3a6c6108485089239fc7b58d5f1312311a74dc06b02ca53149014aaf91fa248c45188a5114e50ec77e8e212c7630849aa8f0f2a110cbe47e881f1246228c45289451c4215a4610807105760cbc17c429397e623f43c18201155e0a4c6f88d0f18421ffc8f08923199e007c96b8a111d1201c2711c3e517dd0cbe41080a3065e4c343fd85b910ed3886242844906863cf21d4c02d0752322a6ccc69317110ea61d4802d267d36262b085650a592e0620080e903ae3d1a4e1c5cf17010ea65c4800b005a1f0c3e288fd0f061a4ca4a847913860ea46f449c38d2623f4a4a84791386338a1d4c5ef0d62294c3498d4311fa5254463860b0ad211c41d48821103e1dfc0b18395042e) (ReplayFast.packedGroup 6 0x382c8bf823308fe436a654cca91eb536767e5922a9b2b13a4a384d67a8c2305268ac8d119d317bc6b593230c5132b69648bf8967330cc41f8c3a963350dc63b4a5b988a20fc62649a7a5ee35aa064cf1b0192322a49bc349089a44c424093f68fdf3fbc62c47378b7215d2397cc7b0e53302c7538bd88c1731e46048ea717ad17b611295ae8b030244a9440c98192252c00544a985e6063403842c98c5a0b240899270883312ec25e82fd03423452164c60b051300fc31642158b02269a0b7cbed0dd22fba082c44917e5032678d8c8d02de3c6c08287cb0192002c48187830512227c45288c918420854aa68aab1a92282cadc86810cea19e42dc814b24be21cc39785ed190631eca458bf3068641c2144c16f1e3604143e580c900160b241448c2112061e0c25485ef0e5217dc2f785f5117622b420b84191556352497d86810e6e497ca70968b07ee046a39bc5f7117616e4a7a8677043e37fa254cc210f061cdc39488d709511cde20b890306aa573c20c86ff1556352497d91a10d0216e483e872da9b215d2144c2c902de3c6c08280c90e62002c3c18c211f2a55343968aab116e0a22396c417120655345558d49141656e489886810ffe19d433c85b90296497c928872f11b21cb2397c44d1b36595420e472d8e5a22f43a2835f1d6201ac114472d91721bfc38093fa8bdb18b44fe9477022a1044289905100850b260b78f1b020a03240058783184217b445b85f50bde17dc39489030592308439884191556352400f9131043e3c622f6c00b1e3603240828c210f0617b446c88d70e5117b60058f1b02de032408287cb059230843c184a90bda1ca659c96528bdb002c0b780c91e3604143e582c90952240c39895cf0e521cb4b4d949a8953240c868862d14a6385c70642c98e621e0c61084a9116e3e54164954c89531e0c6108731042a22ac46c946b1f260b26555828999d22fca10ac903128e553423f8aab032a2fca082c16f0f725b043c1800b1e3603240b787b9020a22943978737119208541448c21120611dca2282c92d7258344738aab09020652164c417114e229444f82c90b72497c4399615063a0c5c33c82f922990b2645388a5113e49dc33a867f01861a040a591e52b7211fca8a8aba8513240c8d58873063a0c5c23b82f9229a3de210ac8a5113e240c4a3847f258230840ca8aab2d7906561a18d49141656e48008d9c820b05bc3dc80c90e623c6c00589030f06041420b8195115622b445788d911ae5ae4b3694d305120b220cacf1b0952065410a45398b7a16e4270808c842b3c6c99f41958016240c78d80c9020a105c0ca88bd02de1ee410a44178122023c4394195801605bc78d80c90f720414766933f120646ac70b91eb0c6504160b787b92d8205bc3dc87311e36002c4818783020a22ac45688af11b2235cb3696b9059208940ca87450cea16348d684012d4d0a261128745032a19d42c6867905123f446ff42c9882e2aac5f983d319d10a261128745032a19d433c8561293a20dc17b8394832b1a048a6904f05ae587c560410582de1ee478d800b1206251c082819505924f8414484a98bde4cfa144c1bf0016240c0b787310f723c6c3c18e6d0cf20a24b5c42c982de1ee408281951e3635c416488bb09520c6ca58821903fd12a62fa80152a1d0b260b787b9001604140ca89031e3622f410a933e85131a049c0904e842b240c823869523350656005890302de032478d88b71d9a47ac70b8633267d0416005816f0e62032478d8091012612a40828195117653d410c82490e8a07fc17582c8832b024404984a9120622f4ace83b727d24cfa082c16f1e3622dc380950b267d03260b787311e36002c48187830dfa04143e581950192227c45288a70e5e1cdc4648cad10d245f44348903042a170c19d8f952a9a11dc17c8aa90fde415466186751eae19fcacb81bd0792431a064c00b019224dc0b780c900161bf478d81050f96065443482890e62240c8bb94e88513002c064893700160324434816f0dfa3c6c08287cb032a1cc4481878322ee085414485f50bee02242eb8745043e14e22ebcfe90fd21a548fa45398bea17dc04488bb10d21bf448187830e8a0804574821d03da1fec8a685690ce601c40e9893f1f2a553423b8aab033a27d406780ed2d56366c1bc8bf285131bf448188bd0b8620747f282e7044e333c9fa946b1f262aac8469144842b005c009926c8193002c0b786fd1e3604143e5819512060854064828911b212ca144c9470a7212ca10ac6fd0e62240c0478ef50e663fa440e869502be170c8f88677115a22ec2fb87eb27c2516c04440c9801605bc37e8f1b020a1f2c0ca873112061e0c06488ad115e236410a87ff0e663fa434a8679293a063499e839511ce2aac6a4913119762f8a10ac6fd12061d143f98ed91dea15a42b882e71ace48a2064c00b02de1bf478d81050f96065439889030f06251c83a85ed1ae21ffc399869523e2085406488bb0bee52446ff83cb0cee239c3f58aab03fe35248988a5a819347c445e8679067e03246e983552c11085675c954c832b240c433856f0f864534894410582de1ee4b60800b032a32b4434816f0dfa1cbc2eb88c9114e229444f87b90e62240c58c85c31ea214ac1da8f570fde041433c8169042904160ca8cad0016240c452816f0e5e1e0c3dc889f114e)) (q (ReplayFast.packedGroup 6 0x8430d840711ee22a44568c8f18164c64641917f032a2b3230dd07d0c362c2c5a78b8f17de32048688bb8976730f460b8aff17062d0c5f48c5d21a22eca831c9070dfa204c39e873f2aa6418a83ed07d22fa2ffc5778b7316662fec6088be11756434624290d0a2fb0f341eb8ba8a0fb366c83e8c15184e2f8c8bbcbfb23fe2eb283ec44d0c3645dc5778b73166630445f0907d175545de24085db22ee382450089f520e237945f8517797522f0c5718b2716ce2eec7abcf5705b9186e57d8b7f167e31345f38bff0c362ec407d8e02993f1bf464f5145915e4c72894c9070dfa204c39e873f2aa6088c10c92fc8c1738ec4f786f10c15438e10f8d0a993f089498e90ef1a1622ec40e8c9ea18f554c827d64d15d21fea7abc6f113dd2e262028b048fdb16044a341d983b212a64ac8c8c83b325646108c71095217bc46886290a0625640ec8d15120e240c7ab8c7a83b3256463d84a90bde234431485130a2e18b4079850312b200844a78c4717123f2c8638115022e1fb447b90532c8a538445188a11186094c18a831b1cc60a9cb1e853b229a1b940ec86789713323c5898b57172e302cb2a8b89177a380c5f992b1080a23da701c349079a413a5c4cb9716ae2c4c86883d717e63ecc6b18a0517b229f43c48e02895312a44ac8c708953256461084a911d725644b144a992b231ec254895900421ba45c488d307fe23dc4a788c32562522c1a188ea97131ba425489590042253ca458b8921c6012c844840721b623da844c6dd2112153286dc8a9115a19d433c84790ff2436a871c6e91ea1436e0258ed70dc61532475c44d171227bc47b8ac1115623aa254c959095231ea868c44d0686408a704c34907ae3822254c95900421ba425488d3129e431c47b948b1711431e1fe83f91cc52e2645188c3256211341a189ef158223aea7991310ffe2e2464744a992b2315c37490a112b20084254894f11d6431c69c8f50895342844ac8021129e431c46188f7004222b445788a9095219e433f86dd08f2150c26c85b50a59431e6478bbd181647fc5f950a192b2311a844c54b09a2374283ec4852045336e8228cdb083941d61a491031d4d41564f782dca09f0b74823ce3b24f9408e1f180db2003408c16e4ff1869228845008f629fdf0f346a04fe59ed63e8c56644a99ef20e441c994d909513f4646888f69a1b0d542fb85f521c63ae46864f79817a062c0754e83880e23da737c8d31cdd03263c78bd2804303244aa80209bff04548dd48ed986218d462140219bfe008463d46198c6a30c2010c0c9129e008406486190f6e3a0a30ccfd1019218643e08dff11da23442f78d150c52241c2818f57a99231c46cecc8f188e30d436a928291db032430c87c11bfe3d5c48388ed1b393d7e62384e918693d5ea648c8f0daa31c477acc57188e30d4a2f92829d0737fc7314d9d9bfe03244b188d11a6f17bc7af4b59985e18d462848ed8c3237fc010868101921f0468a8c710dd223b46464b198dc2050a531c0912c7123b6610967b15822fcc1a1948b13dd1fb61af8361003d1f862cb883a8fab3134398cc5d0c7b18e45e146199bfe008473142d7ac9631da010cfd100410b263218bc080430b2406480210f6e37fc3c182d7191e1b546418bd9181652b43f042d781920b5c46880210f6e1ed46ff83f906aa3f2c30c9239044e46ec08a8fcb06aa0fe42f788d11186542c9d193a507210b5e06480210f6a3d5a164c0c900421ed41648dff004203243da82d711861cc43f68fe90faa18f23f8c35924711f5620280e903ae509216bc0c90e5a1bf448387b70f6a014439888c3115a22bc4768d3705ae52443a2821f25fa15bc2b487d500e2023c0458a6301ce058c8e6811f01991fb637e89070e8a50ec113821f25fa15bc3ea94b11d06022a3eac8771de91cb637e89070f6e1cc446188d307f20d5475494910bee17d43a2947f043e00fc68c40219bfe0084646461991a2230c1fc8d9c80431f5430c8dff004231c230cc0c911a2240c30c87c119d1186648185ef019223444618dff0f8e18b47428a5325ee145c28988bd11ea185c385872d16b1185e6d68b2c804337fc61080212992320c647883f2545008606480210f821f54164c8d1120e33a2010c7d51bfe1e0c16486191906323c5898b57172e311c5ec802118150b263e385ef0192234431485130a2e294c31686171186241c78d8dd3117a4bdc164825f1b5a1fb43f883c7064a0cf417682ef07291f563ea8dff19191f566ff87d529923f446108f7918ee2c649514fd1929e03227bcc7d51bfe03243c18f790f82311c61a84e9252d3de66ff8c210faa37a47a88619819237fc3c18619191d1f563ea8dff18e11f5606487d50f823d5e6ff896398ae311c31a8c348a63241c036806f0ad21a442e185308fab03244a780c91bfe1e0c61086e91ea2241c78d88b70bb217dc2fa801f03b63d5c3ff86e918ae323c5898b57172e311c3ea92932262212c42486ad158232bc53789ef12c61c7a7abc35511a6241ca3f8d1921b6070ca5984ae9ea32f646058a1114023a9a30cc3f90c32320a71ece3d074d3c6e4698e0c9e331a540774ecd8c6a51f275cc1ed00813ac68508bce9c1b0fe47064e6d8bde220a706c8c31ba60d54b5a88bd23761c246d64dff92b203225c2ca6d1a922e1230cc8d3107e0d5430c8a79159a) (ReplayFast.packedGroup 6 0x23043d7861b2a8d43fe32686a10d6a336c1b4847711321b9c35986b712b2323c7b590b5159e2b343e089f71a921b6c36986d725fa230487f84491bca2f0491f8407258d43fe22991310ffe1cf439f84f721fe13cc10082230432152c1bd8071007a033c0b1819ca5fb1ba463852f394b244ca7f2cfe525e325646104fe592aa008435a86a10686193466d8fe51706317457f8b4318b64a4424284490d161a347b58acf159a27dc4f78d49141617842ef8601208a106c1bd897f03be25927f2c5db12b23f9464752079bca2eda66dc34316fe2bec6268c4b08924a4424292931ed616145668d491416336a7abcdd917b12a36009801715193d363008376952b004c00b801515293c261f18baa951b00545524021804203144ab8c8a94832b3473f4021818a0084645489d89ee01c2298c6951fd100860628c7d113a1bc464289070dd231cc37a86f30dce32446118449068631245ad8b9b162e204c4a88021192638844fb85310d161a344f54531890a5a5c7aa883d26c5008640980c5184600844838951192638844fb8c4917362c5c5ad90d1177e1214753834306d20b3c7de914d1d762f6c2968a0f0c3622947ab85310cf2170c41e8071151a481c3fa4a0f8baa3d324f5c97b12fe25744e080d506ee0dec1f08212913b03146118c9108920d0c62c8c490bb631f45cd8b17004219344f6889d13d62aec4f98a0f14fa37945df891513a201942c286070c6a0ddc1bd8c3707960f8410082e117b625ac4bf804b135e27041528a410466084c38c8c8b0eb6175478452ed890654ba811c45d20451dae1b1876a9aab242c6aa4f8d91b63e32213c819084d4b5646992d487a30d041e84d0d8bde34326ffc0191bfd4ade1b292b6a537237c94d52eb8d8e5572436c4a510d949360e3924c80c30d8c030520f9216483a972c90b1dc9489e481922681730d1c05c4ef38ae23bca8d7c8c3235d386e46e8e1a9f130d847c44069917201a23b5cd010ed54b6e49284fa9aab05b46aa52d9acbe594252cc03914b13a8604d8ea09ecf242c7b352039212480a7aac3431ea94b5e2f79526884f242421352d591865ad2968c9072d8934364528d0c9bff0d846ff52b791725152588c35716214a7604794f8a53753d4a85501f9186407a436c86d27614a5e46f93aea52b23649ef4ccb8586332a926c08f24994a063f5929480c30b0c030527d8f0a39c2878c35721e149de00b96448baf1adc2eb4083920e020a440d4f511012ace3c48ab29e1f2424787472b92161caa729c06f1ca549b60e39534a4c317d4b4551f386be47ca92fc36329551dce3b993c2a4830074a05523d920e50aa421c6f1108541264849048a473241c9785229803a4c1a913c6c52611488e4619302a4330d0c91340b98bc202e2529c8bb14a51f0e48387c29dfb21a477e49c39212270a006c8a100193bce3848ef2a42f2424ae3521591ba57da550c90b1541399e45b8e66a40f0594b2e51f5868658a28f0d57b23f546be1ac9360a35723649f04e1b8e0e386a8d0c6fb25b5460e46b9182a33f230ca24519d8e024baa7dfc8df1f7d466e46a92e4a28b23ec9864f8991be4bb268fc8db1a3d3dee12c8f8892771c2c7bd457d882624ea1cdc57d0735450648591e0928724244a14f6592123d92894c8df2795326e46e8c9aa23f1aeca0d50c781264bca83ec8c12431418e47f9214899315f4264442f885e59ba823c1b72339404e310911e9613134c584500385ee467a7a8c0990136130a7a4c819118a404a753c8131e91363e863873e818b25540624a1194222b3268ac8d10c590d9e48f8f3b08e107662c68834832b234c31680450c51031601081d91182065446885ef129e23dc3168959079603cc06283f906ce241c37e8d1514a622f21b3cc8f0daa308473f8acf1c763ecc60540c5832a23440ec88c1004223dc4ac894f018a0ff473140c5832a17bc468862d01e60764460802112b2253c3148d8f120e1bf468a88bd018a0d9c0f887430e7e14cc40e914d2281363e6cd8c8f18421b5473f8bf3159e411c6054d45986a1e3c5ec45e7844a59c22f2c5e70bc934e648386fd1d51327e10f91ae9767164c39e43d181b60f446a247299c123a9c5e08bdd080a2ecc69c4195832a12a230dd12920c506560ec88c10042065430d88d31b1d186e4ac8c21004207640ca894f12b2186c64f8c8f18f6121437e8f51200639fc5678e3b0e513d4644c8f50a00720f48188a010e513d5e2269002993f1bf448388c10806327c98e88af1ac52ece45591448c37522c305cc7b191e1b5473f92a3159e1ffc605834913de182c37390ee832b07644608021129e06547378bb30c362eb431c8c148c37253c01081d9118206547378bb312b2186c701cbe70c7b18e45d4461b9182234c737861b0c7a313230dd375216906564ac894f03b2366c0ca8e0315e62ddc60e8b372912309c5f18bfb0916186a701c0211c063d5c62b4e03889a1bf46cd88c116162d3c5c78c4317de320460390d12bd642d41e68bb91c060b7420380f313ee395c1bb8201019e1cfc0a181d71fd13d5e5f98c470bb6366c64784851ead400e73f9697159a1a0450590029eaf2c4c5ab8b971816186e1e682dd1c7627bc52c910a832b366c4a7819515e62ddc60e8b372912309c5f18bfb183e122c1e68f56832b25644a78e6318ae2fcc63d81d91182))) (q (q (ReplayFast.packedGroup 6 0x50ee4959429959a3524a14543592160d743a99059003e05b4772867f0ade4e225d0cacd1a922e82a19c6d528635654495542b8daa24ac5668d49191a50a665d8bf2a84b22eca70966907fe4632a0dc5f529ea506a9dccfcb06ba544437f87cd277150860c986e4a83f393c25e541b807e59a2a0cc90b2bb60aec8018442a8231d0c17a873c9b7b1b546de458782d6242c2c3965ea817336c0b5890b23f6528c33c926d0e5222ec66584429f8706ec04894a31f861b92a03c341079a458a9fdc3651d254fde5ff863917554fd666d816b25ca3d940444cdb811e024466d45878dca161c6a953f3880e3bb29f6c16b011e242c1ae849d1422111487b92e5087e042c8a6920f2d12022439481f51aa62e44036847ca7d31f047e853e794b6310a9b6cb0f16a62e4c4ef5357960e2d2c5c589de8b2f165c41b5325a64a10f2889c8d1222507ce46181f2a62f234408783ff26da40f296ac333049a0a9a3dec7bd1fa148c62f7890b06ae22f482c804302da2ab43639317002603341c0867a9f971c04918467b8cf6110a736c62d0c52042428987cd24623cca6ffc4dd1cd933ce67987f683e717bc468890b06ae22f47e583f91bfe48ac0f993610dfe4b5434c8f7926ad38e64958e391c154f8679981090c5d4bae4008bf09a2b23441fe92eb1a2a49a492e93bf822e49c27a6c34108ba122c1e68d411a9227d45108f4d122d41661b19058a1ff08bc87f4d15a5d617bc68a52eb91a20ff493492ea885b10b4aaf892ca71f17bc314862d271e145c9df50238682408a216cef708593f462038fd08e5f1cbc61053df918610147e853dd89160e8a9e5c5fd06ed4f0e68c8d711aad35166a28c7aa77f434c93fc67f24fe19e2937ce3724de31ea26bc54909ae4962975c6c30d8e0054975526986ba126c93453b1ab0638429d7cc6d18de29ec70853a598f22dd45eb4dfd879a37f29d1c2230e8103c60cb80f096930d945a4538f8bde18a431684d921a619fa9c4c49b093a49da9c1c2f304614e06161890b28fe46d43fa92010ade0c8c43b537b9cbe13ea9bac2f708f91f8617b87e09b93043c6e453738b2a14027e5c35d11a23f2c08783ff207a1b0c8c391baa6db35c41e25361807e01041e249458dfa242c4a293630cf938fe71f892a8cc74d84331536382ca3fa2331c6fd103615a433194f525a14d8640d8e88a59f3254a7792cea6b30d344b253578712110a556c16d116e242c5568cf30cfd4b3e63f8c75192a2f745ba8c0e8d972a5c00a92cf0d954d4620187c1275133ce2b491b08fc320ec3f08cf2a67b209476d532f80da4cba99dc8c30e7e1d0c2ca8a3b265f01ac41b532d8bee540a7b7c6fd06ae087c64c4e4986ae242c724816d1ede2c441c080cca64701ac1138cd6a61b46c4485807102ca2c428e2c8c3080a4c22331c6fd1216206c2b4964d25a2251433191c50cfe05b4b63530b8f6e100c98e530986ae46c48d98391044e03a40385307abca1d02981c90b0dfa2064a2092f38e8a09e439f5263a1ee0b1a900c8d306ba0f02855c50b283d415646983fd1dd93bf60b284449de70d041e692f30f5d3b361a089ee9d0725cc2604e1f91a60d7470f4e299c5241825b2c4a30d952a5e5b2836502da2a5a365c16b1eca1b2a6add0eb17a91b2e04786cb19b642aa69cc7c11d05336e2b8872a96cb242c43482c11dfa1c242b887fc9423234c1ae83c324c60f224d8c92d125211fc4b1c83d0f911ebe1a0848b079a41523a9c70924011cb61a0927a84ff09fc56647298ae20b0c044460ba5e24ac49438b6512aa336c06286b512c61bc44ac860b11a60fe45828729186a18d469c8c548e53234c1fc8b05187a30a4a40872d1cde3b32305c96312b2031435093030d6a3dac5668a0b1a92226435986b70afa311c3058b8315fe316c9da89d122621134032904505f61a2c3d7841a8c171a8435a8f6b159e38ec37888970d6618d430589b10ea61ca460747538afa1a847b58acd159e293c71d875293631ed43db8d5a8ea7282c6a48899208a225c37386a10c9a2744898844d00ca40c4340868b0ffe106c20e88771de64b4439f814b05f619b42b48227043e07ac038808b13ba275407380a706b603344d880f302ae187c039875312f64abc577460b9866321c3da860a92c7256450888d307f22c144b14a1192b20314350930314223daa981c0c50d6a4bf64ac8c8e9a731cb469c8e6f1a192d965b28cdb92b231ea5b2d287256225545b2895918ad2d9606286b521421a845b288990dd21bc463a8c7717162c1c9489293090a3dac345868d159a3524505904515212d9685080c50d6a1acc35b86a112b2336c97e8c8d1ed62b346a4835507f2234c93b844d25224a4ca7986810ffe241c5b283bb063e0c8c68c9625003e185c0838d63175d4bf606286b5191d3e6e1a48f9aa58f089464f90ff85520a94189826296cb4e9c1aa83c320a2185ca588b64a0cb1bf48324fe588063bb266dcc8f142213ea30dc3fb27d900860108fe50c364bc25acc6e916b1186e4aa88990d6a1acc35b86a10c9a336c30d8b0b171e49246408c7f05f657ac9489293125a1a2c3468acd1a92282c8228cc70f5f260c4ee81ea8c37193435086b519b6226437383690dd21bc487f861b2aaa42d45ac87b7118242747b58acd1a922b3c4fb84531cd244c43ff873f0402181c1bd461b96b2) (ReplayFast.packedGroup 6 0x34249c0883d0ffe32343b5d43b191d14c622e8bf280d301a49a6411d98ae302c6238bbd09160f445f94069823a023c049806911d625546058137191a323c245872d0d4214c4a19472d991a565427d466b98da2c1c5a58b8b1de62fb2298c2c112164b942988943087a007c45c857123e239d43fe86810ffe20f497f4531a5ca0b0448585310d224534801866b0a6a333c4404531a5ca47c4678808b1ece1c2c7bf87c8826f1f040258407238e1b8c8e6411d80d214c44758955181604743e0876a823b23ac09b895500d214c44858afd10de047493b86b30b924b945a4801f06c61cb421f843d13660adc8a686e48e5b53246f48c0b088e4edc372868119c2403c64a872d17f1338660586d516e2122c72d4b71891647fa5a4c5c90a223b8cafe411d9216024435b816b25ca04740e486e10dc619dc6a98db71b112bf609b895528d649dc359856f25ca2bf400f89431eca51548da4afd8ade1acc4aa80690e1247c4a2186810d2245341369217067e22bc3ff88f7079651643ea8c0b18ae2ef4245891320ee338209bc0690a6223ac4aa8c0b026e1dae1308c8d191e122ca19833b28d649dc35992e50ed60d8c4a182c30e163d9c0ff476b8b921acc00f822d0a221c248f88f4b28861a048a6883d05760be449587ff1b6904de3e0804b080e422447b93a921b658bc13140698a62242c47588d319b204dc047876b009a25545088c8f0daa01a4714811a80d32844a64808f01260d74469890b24c20f24a888233063247a426b878300d12846047809306ba234c48582c10ea611140b6942511034164045476b86ba234c4858e6f07fe25543c183c1078641441198319020e007ca5887532a22532464786d500d332340348c7a826f33641ae88d3121604dc4aa93ed24ee1acc2e492e5023628441e481651366097478381ed03ea11f437281f90a6a1daa09bccd906ba234c4858e6f07fe25541e083c327da09747c28f0703da07d4083944103f21acc2e484470ed6059433493750dca51fc13c8137299231c464785450daa140c646891524de2b02298c8eb0f6a255457e8531009a220404991c70dba1b5c8fd947a910314c457e895511d61ed4440941b04c251b45b886b325ca2d22a0dc95512164fb4a0d8ee50d66004aa0dc95527da234c48593b90236284493089b30cd219bc2e486e4a7db1adc9f648818a622bf44aa890b0dfa198ca3594632a220d742fb941b04da51047b381651fd24d52298cafd12aa23ac3da890b19b22204047811f0a6224c42fb836502da0334078867a926324c4990c6ff0e02022a498c08f012624c404582470432497a498c64d09e61cf4a0887ff229a483c41b86a10af61f5427d8931159a352448a8913030a251457d8b7f08be40d24a2ccbb0c7b18f45f4453192160b04a4294b10a62363404545318dfa242c2b884f3264214c44a2548586c646743e4488191d6336457e89550f6a242ca31946d16e21acc97294891102521410c932f28fa1d0c78384f7110e01c2a44c6ff0e020232a42ce87110151f6997937491032204279808ca8db1ed448586b702d64b9408e81c90dc21b8c6a9965f09ee36266c48542a8c7242ca358b710d66518aa35c6b727e93366469937695fb255447587b512162bf466c946b012651b4a3d801b06ca05b433d90f7088a11f40369467a29a15d4a33547b92163caca3d8363057a10f42228f6702ca4dd439f546d8126242c37e82c128da0c84a3e947b1b1b0d946c6547da8de250aa3dcfc109e6022aa36c2c10dfa362c1b2946ca8e34b940499443011651be1b18f6724bd51b616086fd0f921ff47e084d3011551ae91f82610f6a242c4aa8cd924ee1acc9728b4928c715bc8d28695289245325a4c90b1e5651b45a4946309e613dc39d946b0119518e3a18fc115c2518a5a4c73d0e7e13cc5708b49087951b6a3687430e7a4cbc29f546d89e613dc5a4808d1ece1cfca35c887106d3d9e4858ae11dfb3bf429f4cd98d6e05ac9fa81d525ca161c795914d0a6a3d9ca084afda47e1ed4485804b080e2bf404791cd0db64b94090948e95fb4ea413182191e0e2bf415440c999b20324617546792160af421896d90cf9518e1b1843ca8c346c421490030b1a19daa2fc3571216398421e816502da1a6480f40c9819231b2a2ec92d1b662452a2dca6f1c6e3654a37545582ca4dd251dc2f5147551460b5890b23f6597c6a986790e5222dc3fa544b89163e0a164cc4b059230e29e7c33705ca0bbc21e525b85ea08ba65bc08f0126242c18e9251088a10f465b82a2a3ff316c6258bf707a22f028b8c01d1f8124c6607848b1261446e40986fd22e12dc692d93b5151a4f3c8a7911b23fe2dc2305c0210c15512637e82bb1fd21fea5accc0b188e13ec62b8acf0bb62fcc1a089ef16b231ea70fc35d11a60ff470f8d71078550a6a1496e4a87b504439e858d00e10a5e23f8c471216576c14b87ff107a4bfca1e5363a29a270c48589430a6a14e2912c341244946968f891fb0dfa5b1c9b186768cd722bc455890b04da4694801866b0ff5018648591fb0cea51348248539002a018478782f326a92e865d08c8ea88f089c51d4ba197425a0ca535445a29a4122a21c57123e2453480192168a73007c384857123e21a442808b35076a14e4295544186ba111415e81f514222e74900543d9902317461d928518ed)) (q (ReplayFast.packedGroup 6 0x17bc44188d11a6e04a43488695229a19fc8d8816d203e086c021411d80d21ac40628955121623442f7862d110604746238bf302b2145c28983bb10de0a740218363117a07f40fc84ed0a5b11fc57e44ed86c6242c6e3843d088a0bbca3243bb81e6242c2f79059286a007c6d68c0b199a0d940b681091aaa0f341a0847f0cf60e8c2238a0113ea0bae9128bbc82b301a435880c512aa047462385ef1106140c48588d11a6e1a040ac94c905d611fc0988e7507750bae03486b1018a25542f788830a060474468890b1a6e1a040ac839f299204a433f816d17e60bac6a28c71191a244c5608d9d1ab50e7ea648c47181604c41cf83bb9902367463b439f891639d2098cc9529de04c2175c8d106ba2e341fe809d09ba4d820acc0690d62031448585ef110604a433f816d11a234dc8a68b4112aa0474623850320b250d400f8c0b1bfe333c3fe87ff107a04c40ac8c8118764a0c63b4159891650ea098cc3918fe4a0c63a411d921617bc358888311a23f2c08e8e6d0a2606549c793fb008504762f788d112161ac44aa88830c5a34dc09486810d2a4534a24867f02da1f345c68ba080d3238c034860a81e3242c6c6406992b201a408e813101e205641758c8f181631c436a8c7b16ea2f62175c069026203c40ac88eb12aa0eec997839f236220dca2382eb22810e7e4758069023a04c4078815907761ffc4aa8c8f191a1ed423f890b0af61a442e784f70b1a161c2a191d70962140c2768093115a14b433a84c50d420e7a1ddc7b506ae242c39888ab116e1c047958b89160a05b47248467044e19ec983439fa94e2b3c5668e3b149e38dc6058d4928ba244c0c2872d073e08f46b48c82873f2f3c7588bd70c3e35a41cf907082b325541dd815909e246c441d806b138628ea278c90b0d2215a4b2f91d71a4e12c4684831b003e1c243fe415986ae242c0ac870b0e12007c0b68aad0d661adc93b8d27063633cc33d43bb8dfa198c0ac881d229a2a8416087eb2cbe12c20acc90b2966576c09b8d17096245342fb87292cbd03c6098811d00d20564a2f844708d646c42338c0b191a03c4a798abb1a6636f464740f18d2232342b491d707761ffc6478c0b091603c448a86a11576483c699801f12c624aa1ddc56923ae242c74483bb003d0cf68eb890b07765b1a0acc131023a01a448588eb0f6a25540ac886f09e222ac39887530b9e13dc2a6804d067a323a3a9c3572362454c41b47318e7e1cf410f822709ee4c3219ec6d509e222b445587b512164714202806d00de1a442e784f7193e0cf4a1e873d0a86097c33a87ff1eda1a84a298929064a2b341558a8518f619ac641472d96162d3c5c78c5318862f542ed845f268a187c884897e8cd71bc43ef44f18f6a0d5c4858b89160a13b400c85f702da43dc72444ed92aa0d5c4858f2b117a4cb410f933a82b3198c0ac4131823a01a4475895511a60fe49f68b0509da11fc24d93890d661724278886f29922d246468c8f07f20d5ca538acd1a9253cc48984470d020e3c1c891e10dca3ae487381311a3113c635983f911a60d5c4858f1b0ea615bc45b85f71a1a53d4b6382c328c20e3c221839103da19a468c81310dc913b646988eb07f22c144aa835707820f0ca2f91b108ce1a442e78b7d23da0e4c08381310dca1acc93b94e1142213c42b2883109d904764758cd9188e04746a993428b87515c62d4403921612c404886b702d621dca0594190b8504de48594b32bb612c48a686b72091047603488eb19b2426c08e8c8f12aa0d5c6b188ab261620c4a648c0b1216122ca538acd1a9253cc48984470d02467c73091af044205b400f930d09e2173c2b28598823b358c4558403188e426c60588ad12160564a35806f0d2215a4824944d25a219f435081370ffe3de476884470e6203c6245945c80d301a423f80f1023a255457e411d91d601a4440811d1aa603c448589551816311c6468c8f18ae176c396893115922fcc65d834108ba2b044fb8e3b13de395c33586e9041a2f52564c7ff29661b9c5cb8b5716261ebc5f949318d42323c258809110ee502c3408bf30c2a2b2208ec88100d211fc4aa945907a214c408e40f1910201a423f895501e2323464794330dfa11fc4858d8706460c6ca5987fd0ffe20747f48571229a0594714844728ba24543508ac1209227dca5894c317e608044984d878cc61bf448584b104c2024435b816b19b621dc6c487ff103a45342e191a5240649b445d87eb088e07fc48a8201158227dc5f989319cae302a078c95511d61ed4440806908fe354ca2c8db507a239d434085870962047c18d8d8712620d940b6914101e203322c3c6b70376161a1e8cc4d18ba30445fc8bc308ba0f4273ad4a724362b326dac06908fe22044aa88eb1aa6516448586fd1b6a0c8c18d94b30ffa1ffc40e8fe90ae245340b28d870cf21a84714844728ba1f52714c90b0cf645041b1808a9b0f023c04994b10432361a6dac6630dfa01a423f888112aa23ac6a99459121612c404886b702d6336c43b8d890ffe20748a685c32cbe49b490188bb0fd6086422381ff046624545608e3b17e6442c9fb8c009b131adcaed914d28a1354e025840722ae12c40498136910322049a64ce1a95e3112440c8eb19b201a424d849d08fe48fc1ff895524ee1acc4408afd991e5324a15488191a650d42b788b729ea) (q (ReplayFast.packedGroup 6 0x17bc3a9849d02d6110c22389c3107a0f44a308e8923610f4600688cf0ea606ec0e1847f003a006402488f707960f446468a11a862323a1e8c24b1dae07fca2c820107a224ac56789f717e60dd41a08c0a809306ec0e1847f001a01240288a111f863c640a04a11859250c41e849c385860d8c48588cf073e1d4c0b58443037617bc452801d1a121ddc3bc8ccb0cce14940f68dcf126314cc372439fa7ea0e7a19ec27f05860d8c4aa890b001a233ca22806b067a11fc3a9816b0cf224c4221433da7ea0cf417a957484ff003450887a904fe17d42fb85ef2dc509fe0068a110f3a255448588cf04fe511451d8aa123f6270c009900323212a8655088652b012a8659e8571166928ee4858cdb01120d944744a1192aa0034467876b04fe5114508890b0ea64b9419e8663103a15c400b88651669284600688cf12aa1dac485944500d60aec66d946b011249b423f89c312631a042238cd5107a323472d8c8e906f242c0b6883723f524660368f5891d7233c3bd83ab11ed22fe2b788631a11220e2dc85b51c35220615b8442906f425455c47cd8bea17dcb73476b8bea17dc331475380c235c467b87788e630c8c43a472d8fba46f44954665863e406a331c04100861df230cc90b0cea19e40b5806109b2010a305c519261d157e28f8cb48a730d5c6814289802e0054144452d8a46220a295c53f2ae914a63828707051113c69f18882852f45f414b44ed9ff230ca201cbed0682301219ed2e527ea464400b801500860cf21ddc77d0eee0c8443a43b5919e1eac127877c873f1f244328014867b4f5c92342f78a2a48a214ec87522bd0a5e2458e3e84db242c3bc825503ea5694994414d9216233c80d924703ea5692030c77d24a21dda024c7ab119e1494024806082631e7437d88cf2676087cb7340c98b7216d43bb40c58ef216f43be406989ee4d3a030c52500821df2006c94f001900868be8f08801b238c03492b1001a008435880c4801b256403080690d62032492e889f114a18b400692710262220c28988c111864ac445f88a71142228c623814d08fe349c57e827f288a576c59a806b26ea0a5a0a6cc0b113e1ac4452862d001a49c4972826d051221bc6f482bd09da091c9678f4d191d00360b581c3001904c646188bf114e229445088a3032a345408b918723e62b847b3843c8193018403488a50d62220c281889f1182230c45f88a11a6e04a434086910192256445088a50cfe05ac451839f029a09b2064c95900d2228403086b1114a220c094867f02d6227c69b914d16821a04281862d118222fc45388a3188e04c423f938919ee0ee494d8af503fe58f46f494c9040203246468c8f12261b545b693ae826322fc45086b1114a220c094867f02d6227c69b914d16821a0428188c111864ac4453843d04da111ca64813112322b04537829d019231c46ca90eb17950a761fe811d0a3a3562030c95900c1047609b811c82b32ce4618411da4e2387a030c06911824ac445f80610d420474a648c8d191e5b945668d49197504de1fe9268823b230435b88bf0d6649dc46188a7114a2284451811d0582056427881371a4e0a720acc43d088a0594332867126ea0cf2030c0691182311c958815900c2302c1a08c8f181637a462b85db13de122c56794a680c3056403488bf1182230c2968069117e4fb40ac886f00c2229c44f800d25ca0bdc45f8c8f191a22fc46094c92562229445083b50d02244c5608a6f18e23d5c63d43b58daa19d42a78c7119fa320a17bc3fd2c2a4a7404e8b49003d056603488c1118622fc45388a51142228c0ac827f04da100c09b8323053b20ec17b8b35052f4a0433d426d914a09fc45388a3001a4b940b2826d28864dd429f9355003d09fe0378691209107ce0258407291d056603488bf1182230c45288a1114607cc0ac847f271251342b78691229a2cd4aed883d0ffe1daa0acc069117e4fb403088c3114e2294451800d02ca3c340ac827f289a15bc348914d04da4dd490b427f914e228445192770582499c21e925128e107ce03488bf1919056645388a5113e0ff4b0a83c3289a1b8495a918c80c301a445f88c1188e230c84e80610d421acc35b954124ee2d6408e94c92851047624d88a7113e499c160925101e20f241e083ff16c1018603488bf1182311c84e88c3256201844378c8f1bd2532462b86d5285611fc2458cbb001a4b946058ac102d638dc0ac83fd023a480428182330ebe18620acc6d529923514638945b1dea30c208ec0691182229c452889f11460ff4b0a809d003e15ac2af850109c1018603488bf1182311c84e88c3114e229445088a302b20184294852b023a47c2030c1f300c213c420181370a020b0441d82f505ee0ed4a619141003d0186972946b0a7201844a187c9023a4944a3741f383e613c420181370a020b0441d82f505ee0ed48a0964083e74b94a35853900c20b0c3e4914d023a4944b1e415980d222fc4608c47213a230c45388a51142228c9f680610d2a453415d811d27124d8c97293750a7e510cad4411da29a0aec34a86910d020a5c2b7936326ea1fea034c0690d62031448588d10bde18b4441895512b204741ab88bd09ba056428b8d6303e60a746058c8d0776323c63886d51b7a09fc9d243bb92160d5c45e8dd3155a007a14ec90b117a3a4c70b8f2a82b31ac406283571216) (ReplayFast.packedGroup 6 0x1d4c030890b0a72093c977831d01e2010c28a8131114e1ac4350800d119e23dc2039459027f1f5496d8acd1a92251465d8be682630c744859325138502e6359804992b2003402487030e0e1c1445b80b9106e007a05cc955001a012438186fb0e0e1c1445b88a312160244049808d02da3b948fd867f09621a042dc85b511d61e0c3d587a90ec6488c0f98bf28093256413f88a501720d8c00e800d00920534049809112aa04c43d5879d21aa20c409f829d05e246c4a2f84b111060fe433b838f0722086c3bf42f18ac2369a14ec00d0092024404980b904fe04fc09887a90f3a1e0c1b1814d12aa0a7412b88830cee0bc421b81ff040232345f994c909da32ea178c25711ea480214ec00d0092024404980b904fe04fc4aa814d02621e74418801d21aa1eac1b184b1053a0bc49c181ff086219dc2da85b920350bc61b1890b087a10fc15b81650ce6369c038429d921608cc14e8f06827f0d8c485914d0cd20adc29a844309620bcc12b8886826309fc45280b906c6007400c800d00920534049809112aa242c46780c5019208cc125825703da07d425884451e0e19a409f813128fa1cfa09fc831027e13f414e8da723610a7622394c9191a24545608e3b2d060f4209fc8cf0a32172447b92590dca04fc02642978c8630d213fc90b01720d8c0068d0111de0034024852d121602e41b18d01118214e400e814d12aa233c06280c90466092c12b86750d02374413f94c9067a32344898ac1157638ec699838707a109fe2e4860a81730034485804929ea14e40a68955119e02e43ce883104f2157cb73827f256e22f213fc00d0f521e743d5878312aa4ac48fd868103e731c462394c9191a244c5608a6f1ec20a74274820d179502e64aa800d12160124a7a8539029a166c04980910826233c32680c5019219d433f86810d2245340a5816d1e1a0b3c04684f1098a147c270877709c620f42d9839f03e60cec12d835d2a224ac44608c8d299220c4280822d188e244c17c854b15822b1c21b9379078603cc22e80b883e7233c3bb883d059e1a041198251024207cc45e8a3b067e516413f804f0a02088c39f87ff05e2244c1548ac1079638ec2018baf18ba0a5c600440399f230f213fc54b051623da0f9c4e325622304280854b03e609fc22e9458873f233c3bb883d09c6052c29c8413088e10bc21488bd25622304a6485010a9609fc026825b188e32341ff891707862b0456380f3017302e46478e5b1492522c306848f091a31c401290e1052a1bac5a98b9319610a56537872506e627ba13fd4c904a2012ca2c891715822b0c53789f71512338413f8cff0dd633ec39282070faa396c18382af13ba28f42ac80570916123c599808084ff31042019206829b242c45f856f10c61f0ca7a86608093256402440ef8576205c3fa404984fe17bc0778363003a0124485800d052a1ea4292814d073e55d4047816b10ea110c0fa901a873f0d8c0f681ef073e406a0a6c27f0bde03bc00e800d052a1ea4292804912aa1e74a6483630032111c2959575011e21d40a6901b1c3611fc1198c8d122a2b0471d83d123621a442c343d187a22fca295c447001a0a543d4895500921e74a6487830402323448a84ed958229bc14e429581de0d8c024890b001a233c14a84392aea023c0b58875088607d43bc443986c607b40f78779073f1cc421e429584fe229400688cf0bde03bc00e80490776149447b801912aa242c1cf8295236211a41bf8ad30d22173caba92d91b6e153214ad4c9088e007446783bb0a4a0d8c00c8295270655d4047887504da1de489b847f0466323448a8bf3158238ec1e8d10b18150a561b1824b25de21d418b8f7f0e620a5465b439f803a00644aa800d026251f439f873d043a14fc299914d284109fe07783630092242c00688e904fd0a766238c7123be13b213fc90b003a49fc0b58015057a0d8c29c8955119e1d4c21e801d121624642ba86750cfe1a540b5852a81df012400688cf0f9a255400688cf009220dcb7380ef0f561e744858539045a20c4a64827f19de0d74646829d02d610e4ab0839f0d02453448982f9158e0c9c4b9968317e62f6460583d522f10e7e485920f0cea0be426c8fde853b233c41b96e70f561e744858539045a2554418867f0cf213648a6829d0566564c220427f92aa0034485853900921e74a6487a90f561e0c2238cef19e21a041cf40ef80922554485800d119e1dac1dd8539106e4f8c021861909a2136428a86810d2a4534395867f01de023c3a9827f07a22554418800d119e1de418b883d229a0acc34a868112161dac29c8a11087a0be419f835d040208b43fc8a3b009e0a9c1e58aa10a625162550c7d51542245c72d8ac113ee0dd494c4aa196e2303a51dc4071631284600688cf0ef220f4047890b0a7210bc29f89c3067a0f241e083ff25d1270e18b8cb70542101c02743d19182504213fc2b30a720c4c127827f299220c41168dcd05f2111c1cfcc8d122e2b045378c711ebe3d821c3d555124e4b6a19ecc8d2d06284213fc8c11f81012600688cf04fe006400e833d0f520f442f785250092005443292468093003413f833d07a217bc3d4879d0f5625541cf918705860d8c00e8019121605ac2218ccb107a1da402481ff28c2119c1c343d186c633ba19ec00d12aa09fc1cf82c306c6242c467833d114a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5d4815455f900e20244bf42f19a6e0bc46ac8aa111ae17bc4a886b51206157c51e828911ae1ad4481911719d1157e55088d70bde1ad42af967f0511356669b86b511ae0bc42f78aa102d60a24a3b851712a22bb254dc0170026005454d4d53843e1cfa178c95105e2322a6a2c4e30f061d02550c8d70bde1ad44818aa085e30bc46a289fd12a2338a178cd45129625441788c8d19b7235c2f78c2118160d241ec8cdb1402381c0798d6a99b73084b2a8d4914161ad44818c2119b6302a698c44d17c532de37d940e85e32544641895112961ad448182f11a8a128477294770a063b9c41e88d70bde31ec60586f11a621e0c64b878d106e4c845ec8ccb188e1284773831711ae17bc35a89030c8a2ef473688a7009632da698c7571a6256426a2c951191634de4a88c5712a2423268ccf0d0285345e26c852481bf3ed406f47738ee6460a413c8271129157e04885ef0a46157c2b092268f871bec3cd8776881b0e647c6428980260a22162c56f115622b43e187fd081a00641624d1583ea096a2f6c8c90bd934364518707165933f6112874086cf231c11283672ce10b9e17382c699f30894200838e917f0d5445f4cf384a2500245fc10b117d33c631b8b4299df1c1c12580c495a7322c5698c7099c3322c63887911869337661b84e918e52a8633f8aa10c51336e1a4844d2759333637d92dc99972324a1c4cb980964b1a65accd7044601c25d7c6fb26b52e863ce86fb00c11f363e68c310f2231b25cecd39049e228c97746618f5a19825bec83718f52dc619384c2911b223418887f496db4cd44734b6184920f225accaa10cfd2d2616390e49683012c1514b3d91b21294129835f07912ce61fd804b25a92c765b7909116d52bf602591c695a71e4c5ec440d812215bc93a42a1881a0a82564d47325952ae63dc9368955b12949f84aa18b6a136493f4a3d882e06fc4a34a3b843e468a508cc870dd631d24e1c51509c125163828707011523ce3d682a08a6b236429a48ef8f9a1e2c3c686fd102643bc5e548eb8622225245fc3f7078520de3c58c348ff30cd411082a88fdb1cac5fb47e1913e50f23eac701043a1cfa3e6c7850f1630ba3bfcd5100e2248c179873e8d8b0cd415482f51129161e200931c8abf1b1446a89030126148c2c391290abd05a60b4927e8edf1c1438380888ed753246a48a85191a53cc75a8cff1e711d8e6a48a0b19761caea978c248ce332146398801192119be3c887931795199628a85428cc3093c3bd461989b22d72305c5250eed161e43587ec8abf49d47718883163915668c683c88a6b12944a3453187c22e9a295c45d280d140609880c90cfd13f61ad8d0289e321948c944ed919e32e221cc25107fa4954728442f97c645dc60a4429819213640304403919e1eac12883fd25de1df467b8ed51ca10f469ce8b2c873f1ffc39e94c8870f21943fe40418086010404586630ef61c0c43a433d98423e44605433b880a2ca2178c4a123350a764a780f19216003402480b90e0a1c1c38180f102d6071c13c40f192b203c214dd1bd0fc903c600680b905361d8c3d586fb0e061c1445c804912161acc14e82f102da004c33d890b02da004c91189550936246407890f728cd0a7602486b3001a02e445c890b05e205b4009867b0092003405c86fb0e061a84223895529920a72178c7070e0a007a14dc00d01721c0c383870500921ac4359829b0a4a0bc46b887310ef50bc617893290ef6022c18c80f085e351a418e80f101150a6e00688cf009202e445186d70da61acc37d87030e0e1c1445c890b11ee255414d876f00864ca40b691d70cf63f742ba854d15a6246214dc54b0a86337401e4279811e02241b2813684db341c00a41f39cbe24a209fc48b181d02e64ac80b8826316ec2df87768173255405c8049121600344678131117617d42f7866f027e07cc04781c7088a3d940fa8875222907ce4678015057a11143a983230f5214947be413fa65a04c605c80490d42242c00688cf0a7204c41b18d01118209b4479813f02d6071c9548f6504f104fe00688cf009202e4485853902620d8c68088c104da1eac95886a1002a55d415e813f270610f48c381f284db0d8c14d808f02d6071c7b2887504d90a6e1b1890b0ea60054aba82bd027e3bf421c413f92160bc2098c00d02621e7448580b9009204fc14d82f1a322219416087fd0ce215c43f08e2885371adca299508827f012435b800d02621e74485853901721a844679561027e1db413c951111e6126c900427997e607ce64681f3299232ea09fc131001a1e744188279121602e402486a1027e0cec078829b05e10cee398866485e353242208445088e0d7414ecc8d03e6245209fc319063a406a09bd263088904c6006890b0a7202e402488cf0d621adc0308753026e0a740a6813101e223049dc804309a23f0439e87ff027e4fcca2c413f8d424fcc09f429d9216219416087fd01e215c402141378d6e514c00986628263003446780b900921adc3a980610d62242c29c9561029a03c402184d109b209fc098822d026e0d74a889215173a585a09bc83129920124350890b03e6323448994f30d02111c33e82f902ca01c436b85988263003402486b7119e02e4ab08137026109fe18b83130ef107ce55d8d332519053618c831d0ef104c602494c9001a1adc46780b92ac2) (ReplayFast.packedGroup 6 0x20ea778c5951de1453e17a822aa23304c403051178f42445a84bd4cd11b6451431795f9038a1c0c9e48067049e40a2075c06b05ea4c4c81f956d01d537866f09118a07f229445d90968db31c0c430903f0db14516a66851b228734745df8c490c8630da884c7030b1a4bd488451418e4e2c1a89bc89f115e0e3a895c8632253219401e51258d06313a721d3e300ce390c6b8511f8ef2031443a511991b622ec1ac93e30c5d17d62fb85f50111390e0e38e42a22f1bec98e5115955234ccb248c8ea2131fa43bb50779dce41dc89851018d063132875c8dd04a21e9c84a50db90b6216401e50d5a05218ca861c63f18b5429e28c8f72a13b32bc4c8897d1532150442650958e06430a846cc9103e6324a150cb410541422645488b324d5421e1fb903ca0df41c4566506b907a1df41198e3ea0af1af401e505380962a52824c1ed04b53e962ee927a99d70754372447b81d211ea090c513024127fe1a48cc3255e1d4411f8fd313d90f764ff8ceb07b90606103800500220dd40c08fa4a07f40443fe46638802012c3dc88c9044a161c64f92c71b9e22bc1ad84f30cc51b3e36786cd007940ae01b80391d022cca187c929061e24b280dc4a70079403e04984b0a01b0fe41c8408d91a217c4316408b86ae05c433d84b11cc10226046808b011200f25a2c3570be222f45a28709021a05c458850039f5e136c3be4f858e164d7c3fa42998f260a62799c80908c62452720c68b100e244a1eec3dd047a48ea3aecd931092169c3ae4b1591320d141a389651f8a262c4258758954b23543d086fb0ef92a8e32e857f12252a7e1f282dc9537207c4914a958baa1efc2a54a9392563edc8bc4017802e2c12481c3411205010e24583cd068236f2020c6a31c8100f68068012802f23d436b854a8027005c00a8013003e47640208015002e004c021803d24e22a7c55286370c824ed454a8b4520a61e943d887bf162a1a8488f924909fe11e4549806d15463cccb0988a9229e2a6c1ee8e9e954749c400b80151f0a004c4598a9b1d3e22ec45683cb07ba0f145514b158baa151254dc83d107e3dc454d4a9fa3b2005400b8013153e2c5454a4a9f802a005c0098043153d010600a80170026010c01e87830082492480691d90f16400a806c015002e004c88c4a9f807a4402020c015002e004c8068a9f12b2233c3c18017002600544a78040a01b004c7c2801524e2005c021878322862d1446d877ca00749dc8808a94a00301ac15d91449ff3146c315444183361a7a21dc441116a10ea26bc8db0a36496426b801d09aa2d743be904b064240a2090c04b08020434084812100853fce2d9854a9fcf0d5498e4397872e30941a48c0e9fbf0434084826d007d14a646d8777116e500c2944e8991b618940e280609bc30d541ac8de127c63a22722c51b1c8a41ac2d983ba9f874c447c34fb5919e1bec7d68f8da60a1df27c4c2250e7601342a64f83a012406408693c687d7226c1f583769ed3326c29082510f42236c37d80c519e63e24331835f095a46749df4f67915222bc9ca4f638aaa21043ee4d4d9a9a239a7b0cb8705122e8a719c9011c653d7e0fa835709623c1c222846902e13d666a4903e9eaf230c8434f4ba65649c2305c6190ede0324305476f8e0e1dbc4a2808d26510f4659680bb07a13d0645b85f50bee198c1258fae9e731c1426891249e5747046074edf8bb63fc26acc443087a06fc6934b519dbe356461e457da01a15f45a84f199f06303a784cf6919293c0662f8c691002318a77ecc3909d231d277ac48b18053b7e6ac8ede9b3b367462d4ee78afa3e42772c32f159e38ec6684ee3838e18b276bc72504d60e9a76acbe52432304a6fac3411be93aee22e906e9d6343dc932843e9d1307143144e8597f2304404f8c949beb11247f98df49cfb5a0c5f98dfd181522061b188809ceb043ca474e6b844e01c272fc8a9116200740f68fae8a0f14142838cb0898f131c2874e49917617c475c838e8a7b14f40284e2991be22944538ffd078a0f0c35e86b91ae1387e35c938c9c0f27d451090dd06fa0d1c6ffc95d08b625ea6e3c6f9144136f622e90009b4f229c4518da69b6b1c0c6d3c7ab087136766008937182d365606485749b1b12ec25e83291fcd362628a84f30a8d361e46280711aa23b6a6adc6cd1d09002e144800a9ab317742ed8c4e9a6f37443724121803a085c64f8dcb002a048428b9258824300fc0908d2f842e09241524ce994da477c1038e7d1a921bac5ca8e05042a0dbc2328a2112fe3f4c81a4cdd8df61e7c39e4cdb84fe22525d7c33706220c5421e4a97919e1bec3ce80c5175d269e22e848b1bce0b7456389f71c7625cc1ba917b2265240e1f1848b1ec61b2e71d82dc8d6b07dc45a88af117622e4062877910ca1fa482b8014899b44ac75d41a58df63d020d1c1a503460e8a1ebccdd18910a264a7828915410bc61eb8bbe858b089c39f428985e21ad448189510512024c433856f099a0b1499f86b5120617bc4d345358b923c02266c56f10ce1ad44818d0929ea511433f8e6b09990a264a882f10d964cfc48186b50a6a23642f78a97022e0a225b2d0ef16dd14d64348534952f235c6b546cb85e225444a586cb191a311c66d90a6951b1e8487746cb952e1b2c5b28a8d002e49c400980431a5e53ea178c2f11543254464541758342)) (q (ReplayFast.packedGroup 6 0x1dbc6ca47378a422d7223ac5b910ea1cdc047894508510e260cb82f3071211d2901c31f04c11cce45d88b703fe1ccc7585201807a04343154e75a3fe340445d88d107fe39d46e480508f7b47fc45292010f7a3f4463d520192aa4a1c900895917b148068ff80511cea25642f78c6516262d5c5cb8c47191a302c4a78683134e323a73ac5f307fe39d24d3c34107c2269a8ffc959177a0a5c62351fd8c862f92298d1fd0a622ea28fec3e307da2f128fdc68320e547a668088b326be3a9a8f0c86710d200f28efc1170c5547660ae8444a3af527c2918e1aa3931c04a0451c18496347a55fd1c110ea024455f51c1a7fa51a21adc35506b64f8c7c645558aaa4d2a6b3cd67189946f6048808f10f146963828428a347121460c40cd819a02220fdc18f199210fc0fd82c68223309c1a18bf8807f044401f44ed8f52146c27685bf018536462f78d90a33f1ec499e4dff9a92287c48b865b088e052c21d445997ae20045e94011802211646ff837ca33b1c0c8e44a9b91f62a6a7c6cf8d0eed464e3e48d009b4723ec6d14cb78a4232da871c01d0e02438a4f8c9f10cb1460e27a8070a2fb0bb419b4e7b8df639ea8bdc337112945de1ac835b01111b0607486c0a2e30394360c3f70721039e0738088858b20bc16245338a6650b235fc6bf0d8139ae735838ea2bf23446808cca9c5b10147164fd18f563f42360c6c10079454e57487f686cb0d9404448f384a21e9c7288631038649549e3939f0e0e1dec08a810711e64e5c02786c5045e0a92479c2510f4e1dec995803d06664b54479853b24b622528a7c3fb27c945164c3911b93c20c0288acb090b721fd27d7c0c50efa3ebca8091708ed3007400c8eb90ed21cfa881c85310aa00f222dc45906f200441be834708b6443a703c3e1041a1e243748a6d13ea3764391845906f2160c272889b1c0d425e68081a4a08f06ec0dc83c8a03f233c3d683fd1b4e23da807ce5b1f8f1a0c6324f8f8122403a7bbc6a30d064aaa7a9cd010c593bc63df82a09ddb0d5c2214ee38692440c7c84eb1916622dc744c7f50b721fea6f0c8631ea535566aa890911a2230c1ab8093058219ec21e849b0646434c6f0839507223a24753c8b70be217bc3fa87fd0b1a15ca744c09312120d5c82c88bd0c5e08ac8a78709246201bc2b98f8e9bc30d5c4848f790cf5355648488c306ae37846aa838e9bc3242446888c306ae0fe46f0869905860e5468088bd0e1202246d680bd087e3a24771803c9d13234404884b10d9a18b26f0c90911a210f4221828f037e434c01e86cd10ce18b431588b70b6a1ff26aac69907223de42214d018be617c40444b3588ba47f2580c90909362c02250c091012612ba147c443087a06fc25842858bf234020a4c4a3094200f2043c9592dca24241ae88d30292228c46088c3001a24b449489b108fe20f41e19267020e042c01e80890ada2cd40368919010d0526737895906ba234c006892d125226c423f883d07820f0c81e80f3020e2d44044870911d2362c26f83190fe609743ff93771dda0a3c1428b3500da052480f8447191a24545608a4f2a89052655781491232411c21f4aaf9e1a3ac24a6c6fb1b9e1cfc2ca91ac9123242416188908e53242c37e8ea71026446c07787f30fea00f491e87290bee47ec0cc8d548927212c249892a923f3b6443ed2f50fed20d63798fc68b233244b578c9287bf1c1c12a8f7f0ef10a0e382852101d757e435c80c3a25e3a24afc40bb83721b92033d4cd228a236c8a18067116e22942f885f3011202ec061879f043e4f54826873f009a152c43e8ce28187450c8a294cd11b6019c45b85f10be6022406187a519c602ee2f985f10112236c05d879f0fe24f5470c840e817717cc2f88089116e236c05d80c3a4b21df4125804c81771e946454067a286533446d91450c5e57e435081c50d621ae435d8067007a4e7c08c8de1223229943c187a5107a219439892150796322c4738aa91a6602ec3228929189902ee74f8bc280cf450c8a294cd11b657e431781c5003602ec2c88c8b22860a0c3d694cd11b64514317811507be1e0cafc81c5003602ec2c880eb01860d6c00c86a111ce2aac5548d491a66019c41a88a31142247c33d9114923f00f412d96e8906b236c317804d2bf2071400d80bb06b600641e88395045601bc27f8aae80cf236cafc862f038a0f4403388a1123d019e22381c5123e228c4638067236225349e487f32322158c01e4067838a1a8441a93c91eee1fd4033961d0079247e2078616906b5924a798c9485074514a6688db228657e431781c5003602ec2c880c3022a0d6c1e886a12232496437388b10e06013448f82831069247e00d9145299a236c8a195f90c5e07141e89259009a446438188b111461b9c05d8591018604541ad86a123da0a2c41ad3990b7e4e4c01e8731063a111441a483b978651745e048359842323c6238c65181617747cd459187a21e9486d911924b21dec026828b05065032075d4cd11b6451431780c30176045400c91432bf207141e880eb0b2244643d6804d081e453c1c68ef123611646458870321e211ac41843d18df61e7c88c40eb8032450c8a280eb05ea453c84b87ad106a16542c8854281d7533446d91450c5e02ec1ad801901d6425c41888c7123e0e52075c0bb022a0d6c00c840f01d60f441c688c729b2) (ReplayFast.packedGroup 6 0x14e408580f311862f6463d923f18e21e241ae8107129e323c3518087159e2b345278b850c3e320c28189091e360aa4596801f01d204cc26a81710a8a2c042e492768553230c1ae8acd170a320c5678e3718f60aa411983b912c62e92154c01d11860d7463d8acf159a29bc5c28c8312122d3416182a91bde07fa29cc8c306ba0ffc46983c3078a46ec0f681f9071e10ac00685f911d114b61ae83ff11a6043c84391bb1c3e461a23ac475129e323a23ac0f108ea14060068c6488eb426c610847518ae1a8c94884ed8d06311a23ad09b184242d45f98405124a1134078812311a24f7c23a810f06aa48b41e18e1f2376094c76093c30c5614f48ab4475984212145ec8c7b172e2d5c605872f06920f5411e8e3f140238ec424884b1416285c20e81750979041e00c810723750aa61ae88d3169a022447482c31d621fd443b918720a103c684d80b9929e323c05c8c570e92311ca458635186a13b41b4845d08ea27dc71d8501118231c40788da718165a0c1548e7d079a448430a945c81e327dc22e8369188e323c5cb8b5717b2398c1f0820d01e20df48748c650c12181c14a86a3207644fc400848f0b4a2aea280c94f191e02e462b8c470c6a30d4276836908ea38ec3d488cf1a7239bcb4195951cfa185449644eda5620cec5f94475988e2b044a78c8f17e632ec22e87ff227e3194078847518423c2c3818e2088eb253c64788cf01e24fccab3442fa076426a201c20d085d02e62018475129e02e223ac7a9201208bc1dac109273d02e64aa83b527be1e746468c710ede2f6420184750f06233c61a8c8f059a302c62384e926320f54276868318ca1ac405c95f918421d9c1a4844d1a82352481894f289db1dbc5ec83d5191a31c446784ed0a72242464194c90dd65adc5ca44ed98423d6497d43759b060dd21dac2cd18162fcc1a08c8f0806233c5cb8b5716264c641e683b520fa31c44aa8c8d05ba11746a089f71a92245462391211e9911d630c8761021244ba1dac2cd18162fcc1e693190682323c5cb8b571626101c5ec83b50df631c4106842f21350ed620382cd08060ed2217c2dd08ba3d0a1dac8f511e22f646058bf3079a4c641a08c8f119e35044fa83b518e2083472b956708ba323447f936b2bc6148491443b5981610bc5f98c8f076a559a217c01d0a423ed21dacd0b2bc6080447f83b51cad100e166840307961014605894f17e60d0445b8749191e4c643de88cf0f52146c8358d72880722947e88bd91a0217bc2f988bb1166176445b82cd119e2ca483e8c7108060434311842f0f023df40f681f508ea39241c9819719aa320c375894f0466302c1ea8f5f26323b8c61044758e921ef2217d07d1b9a229445d8c0b0e9220f49c993c90f7a31c46418c8f263224ac5668b852135100e4528b29186a311c83e8c7109d23f446e68051119e23dc0a386db0c56148c3b381d518e2311c2f78c6523d2255464194c9191a32a48ee42cd919e0ffc08782cd1176370468042cd87fe3ff46508523059a071c20188b9262d0b3643882cc880732842918ffd038e4c5c67b835f06c2390a1fec753018a04c41dc9296876b117464642cda7c6189425642c9838e1d4a154cecd18150a1e86d877a82271eac1fe811282d3122c5fc4021801a233c01082a9050e20f45ce87ab080e2ca445188a1119e367c3bc87770496145404486b702d10aa6010800d05920aa43d58093049e4bbc3bd88a30e0a3f4429242a985520084006828901e200f43d588cf19de53d420386b322d6228c45080c90a0219d497b949d16310aa60108407001a1eac467828901220aa47a0895903aa1adc3b7916b114622841dd8b59037a3462164c83d050f256414342a98bde04348c44287804200343d582871b4e39ba143c021080e003414480f125fa45ac144857d12aa532445088a525620cbc566876b0ec6153c0a5867f0da619f2117c4ed1ae5044e8668ddf05da08ba010c959128a003414480f112aa0084089901f25fa53245de82a9050e311a154ca11184a561c62d8ff1181d0a1e6cd8bf301b60f8c75d411380422554a648945051203c4a2c8bf3188e2ef406d864307c63b52010c0210bee006c00c89552992251400687ab119e0a2407886b1209635ac97e852d27a2013c0898e17078e00f4458824f029a09fc19282a3107a08bc037806b0aea4b5c34082c90afa4bfa0b4c5f7003602440b4402192aa32344a28955299220c400688cf0f561cc423a8289076a0074201861910ea4bbc0788b5d0a2a323c1279453059a0a1c0278bf3085e0aa4193857d197600848a39178885f2fcc6cd8201197611740108e64850f0a24078895505020a1c23b857d05f2453433b814b1b3a10bc9fc8bf290eb0a240068731076a100c078894512aa532441e8c8f0afa0cbc5678acd1c7635245cc94f3197634c2201c00d0c321eac14484031af202440478874876b007430c87ab119e4f8c39b83b50efa094455f4d1f87fa369c8b54731801a18644aa94c9128a1eac4678289011233bc125877910ea0c5c398808f001a022412586190f56233c8d38d1f1ad6013c08c83fd054d469e00687ab119e1864044824b0ef220f414480f1023612b497e857d12562b3c5668e3b1a922e64898842f182d25163b7800c88eb0a242b2847486b70d641ad476f919e469a30cc7050e0e022223ac4750c32))) (q (q (ReplayFast.packedGroup 6 0x1cc6473878d17b11b6640c881319191b2e2e485170a851ad60258ca48a032064409850107ce253c82a85f68cdb049449546198d46300a305c3651d2517fe1f1907287cf20644098c8d0a02204c5f9860b0bfe230405f88130ffe1bf430c923f0f6a19b485a8bd9177a319435a80db07ce1a0c8ee8ac1149227dc30684e30e86080459a46b58bb217741318c188cdb204c62346199026311c40986190ccb007c5de461990260a5a305c94f1026323a2ffc813129e206428085f6827f04fc64a416982d22f822fbcb1316ae2e5c6468c8f003e2fcc5de8c0b2632408c6234501929e14022f9c21f03fd140628083570be60fe4a488e2a8be71bf4280881b238a46c448488130a7b14f48af934c8a7b0d5c48486fd0586087c4a194c3051d14062808819017e204c3ff85f706aa17cc3db853c8be723047f285f311ed17de2808819017e230440987ff0dfa4c2c2f9949111ed17ce1fc853d991a14f42a2cfc7188d14f64898ac10a7338ec3974501902613f646884fb803e4d3223dc90711ba418482d8088885f237c438809d0111101e31b8b7e82c7058c0444387993e039c1c840bf802a0a2440c881312b5012610c963e802b20748a68049120e3fa440c86fd118200542fb81630cf2003446784fd117a02fc36d84770339005640e914d120e1bf400a808923e215c4a29800d119e1e740a68386802b0054460881d229a01244838fe90dfa057c00688cf0f3a1ad445e867308f6218c9be80c4802b230440e914d1fd21bf421788ad0bde00343ce84fb0cee15bc3f4860b1d1e3eb420381ed002a373c0e9893089f7241c35b86b30cda11ee01e935f070d10be40e914d120e19f433c944d24721fa4358803d001a101e00e8255152d012614e804905121ac4a9980490d6e1acc7f48165103a453401e842f0d622064350840729f910be483842f296219f2217cf65279a3422203c9070ffe15c43f58365088a110c23f844728b901261448819102601244ad436586c60d921ffc4f30cc90e4e01e88631b3d042644b89130bfe1c7a078c70315ea1b62043c8ab11720f140fc91ba803f25540438c47003e30d431a8c5727be2fcc4a783fe810f253c043408d821e38a2043cc8f0f0603c40068c65188e323434185dd003e30d41ff92b117e61014043863518ae02344688c0b085e042427d937b25222b342238c21143e0d5c48490b9072238b40a580e51dda224415d8b4501110426078801f186a311c0068c650bba32343418783010e0234605842f18f6323c31a8c5711a20ffc5f992b1172e2d5c58986a10d4e1aa41c9862d01e604245a6847518425a5c203884b131511d61ab8e90880f2744b4b89ff15750e4e45b88bb0be234041c985270c56043401e91e91efe085c10f87c6872734042028407072510be6478c7b172e2d5c5898c830daa529c9d88f991cb64bfc566850508c2449c2af4393917610bc15c81ef05860e4c23d838e885f22ec45b873303fe085c3e34407812602442f98d010be222ec459800d1d7207d47af8e4929b2111c80791ad1d621b52046c0f118f6007c61a8c47191e021c31a8c5707fe2fcc9588c8d021e48b420386a11ffa02343158efb116e340428181290a4e16f40fa93b10ffa320a203c35501e2007c61a8c47001a3194647863518ae421c91684050d0624b49488acd1842352424e913f262e111c35c91711c923ff2043c3ff17e610146478c4701e2003463285dd003e30d463d847f090a5a0c6ab8c2101e6043c62b85090d46187c690808687ff323c078800d18ca311c64686830bba007c63d8b9716ae2c4c6f38ac11c76293c7798c0b11a60ffc203847f090a30841ae83c3207a03cc62b86a32a89101e5898b97191a2d5c6478c4701e2003463285dd18f61a0c6f38ac11c763bcc6058abb1a660da400f903b125a315c3508e751ff9100e8368ace84c72424a88408b9bfe2b3200fc0f118f6426c487801f080e022c60588d326ee48fc45292b118e2311c006845d0dd231942ee913f15822aec4a789ef1a66323c1a18c21010e1a843518ffd18ad022e00f87c10096101c07883990806319404593f3258e3bbc4668bf3188e315c6479683085d022e2018c650732007c0258407213603c463d8c710dd2022c23a92b117e6444c69c8c57115622bc4668c8f2d064744351834925564dec61087ff1e16111c78791af04c64d4223ac08b01e231ec63886e92136100c632801f04ca2d5c589845d06820f346f3940706ea2b0456380cf041e081c4f78973256a3f4c0e589e50601100e078800c811703c428084ed2135007e4a78bd901e231ec00f8c0b047a0f5423a909b172e2d5c5898c8f2d06022c46087b505522fcc5c491c527be22ac27b8c57188e003439e8c650ffe3dda154c6cb2215022e00f96832136323c5ec80f118f6302c11e83d508ea14bc4718123172e2d5c5898c710f122dd442486d51096242409992b117e60d5c202800d18ca0aa46238403088e0e441c78e2d01ca1a64045808f051d100e341937b0d52261c528864a85531ba485791d1159e0d2c1a68e3b1c6e0e9c8038d7a82670f541a08402803f2f6484d80f118f62e5c5ab8b13247e31c43c4801f17e611741f0820d1cb2311c0068c650bba44fc3418ac106ea27dc8709197068e041e888837c803f03c484d890f08ea14b462b83ff11a636840068c650bc6) (ReplayFast.packedGroup 6 0x1d9c2918625007a071c08b82cd11ba39243bc46258ece11fc16688dd1e16243c17d8259094a126c78486251d223abe785890f0f4e3abc3d186709d5f243c6908459059a376446e90c115562aa455a80a51a9234cc4b98b351abe24442c2941f1b193a463bc8dcd1c9322dc31646258ece243c2528f0904b211fc29081611bb2237478586a10c4a0f141e589590ce224b4567896f11ce430432387831c9139f670d88dd022a0ee438287809ceb1ae482b4e6f822a18ba732c7a704a21dea3b3c2cd1c36376446e8f0b121e1d9c087811519521cdc3d18e578c8e19c23b3c8dd059a386c680862e859b1d9c7218c550a42058416647679e16436c7218c550d7a477a166c90f1e16215c78482cd0ce2436c7218c55022e20f46ec88dd0ece1dd41e283c9079611fc4958acf12de239c86086471c931e446e08bd2859b390c62a8dd90a5e0b348ff4e439e16256448786710c7637666988f0b12b2243c3388dd91ad735ac62a4e33a1b635c43bd4e2d8b96152a6eccf0b0f4a237428d8e191c5a045c6ec4e2d9e161e9428d8e191a02584a714c251265605c43d28e510c62070c01e90db062a4b54330853b11293886636880118f1385e3e986589beb19c46f7c9591e15376686d873702293736290852311b6045c13681149b8f0d2c6e34dc991b6328c3174dc1921e346465483b50a3636d66988da78c8234e21dac8db194644bc314810d076a4462651c8db116e328c6804da18a42148c46d8fde9b1b360c637880d26d9360e404880126ad35ae31b8d389aaf20044068b9313be31e262acc551002314269ccc4510023102698cc33100230ba690d4c91a6234845ee4cf599ea19c2698c459299234861f78d1992b219c267ac959299133be9758bec99532eec4008bb6982f305c0de8018982f5a1c0de801a973b2ffc8ee8c02971322ac7d44b35a5f633341d742399b26212411c4b29a4aa0f02219d2f1184610cc7264abf87a60d0424c47ab909234b2310c48b153d10e669a90ae886730542198c1d25e2308c310843888671eac3c192f118462afc47383cb166a305431b8645182e10cc5d64abfa5e21eac3a4800b18321e0c6118af316ee2cdc5558ab115522afc5368d4914fa34cc5f188c9118e306c6128c150dd21a0c89f882b12260b8c6108951184e43146a48df900ca24b435489de957f2afc5e487ab0f7e308255fc36925e21eac3a4800b18321e0c61183e911ce2aa46998b290f62254461390c5157e2e16354848f12592ca63d5878325e2308c1f488e7155635241328749001630645ce87c48f5711ec3d58c1d170a309c452889f25e2308c5798b77166e2e241cc8b350afa2ca460d86e90f0a56445558aa914da35246998cc31eba1a84847862d0a0603cc75f93dd19ea08f411f8d9b069a231c6128c1515ba02942a0910f2cae1c8a594cc270732229444f8af316ee23244628c1517c630945948a591e992e269788c2317120f2c21983f117592e265fd87ab183a4bc46118c211712239c3c68bc9182a19145d68ca587f602325c4c7ab183a2e146138aab155235246998b890d421ac477b8d93125a24a41878c19091e2e7460d8d4925e2308c5798b77166e305465288c7184a019456e909c994b255c4654b9d9192231460a8be3184a2e6622e913e971322949788c231ffa52fa5c2c95118412cd697883d918451eae23d84cd8a36229445180ea88f7305421ccc1725e218dc611435f817e11ec266873e82271eac6d38439166a39bc1af8355009e044a23dc70308f52d6624481cd09812d360f68228968b111c25f4b3582e236d2596c51b0bde1ac4afc4b29984e2fec5798b77166e15f41544433811a2fea19cc3391975081e103843321b91ea62d58303130d1526680922d1ffa093481444d791a2358c02687a90a36135c2a44b1984461a6a310cc150c8a2eb45808621266e308486d90188c4330543228bad1602146c46d86a10d721aec01e8c270c42402445b88bb1a0244647be82550f061eb441e832307923f5474f4621982a19145d68b010d7200f43108b1910b6308258cc51b11b63df476287051f063082580c6bd021a3fe257ac0651c8225ec6fc915d12552afe5588a7d155627d4536878d04ca2f8c5798b77166e306c93c86e9156637643918caf0b063054703837909ca037498f4a9782fe446a4efc54124fa277a51ec48f1d9d27fe35086252b9224a24e4c1150c65270e8b983c886f30d1c06a83788867225c44d843292c7272412249458e0a1c1c6d64931916622c427989c291eb22cc458851b01d523c6351929091df00fc0ad80cc91d30fb46c642a9879a0aa2466c92526f522361cc8ee490eb340486a4871879a37d241bc3991dcd20c600e8f388fd7070451e4617a2ee185a078c86101e11fa600e91c887bb1e341ee47c787c62cd23e0c6f11ec50c5e18b888c8f7b17c477447b786be372213cc16704f11dbe47788368ed73abc1b245f386b217ca360c3550d810a0e2f88282832b34040ca476386ba2c023b0c355210d0d864308e3282e34fac0b0c35f02e102260b0808882b7056c044416782ce022208ac1150111038e071808881cb0394044416d82da0222065c0cb011103060608088817b02f4044417186c20222063c0c70111029e05380888037006c0b84019803205c208cc0190231046e00c811a8e671284257832323d1)) (q (ReplayFast.packedGroup 6 0x17d46814107841a0f8422e8de706720dd4560880d068e0d144fb8107232d0bde1aa82f722ed363619b806f123d35ae41e8b5c9aaf1fd43fd85b90ae534e622e8d318d06348635181f29a3f1df40fa8f8c9a3310f46ac828f063e1de2677c43d093a126c01e4ce581265402654c0e50199095645b8d010eee09543bc4c9da136311c3328925193a2fcc06d890f1906211c5cb8b1316ae1b542fb90d108ba0f8c610829d06ba31942ee8683227e458c5608899068e27dc3e3812f1a3e2f6264ecc470cca007c36a883d193a4d348268296993b199464e8c570c72311a64ecc470cca007c36a84d7052d31566a4913e836b123c0e693da81f303e40da45b7920a332a043c35d021e40f48dd80870586461c9c693cd0b6e1ff256dc4e50e452a5e07380cc95272a4c33d86790cfa16dc01e4a9382d633924f1c093048e497a4d2c463210643a2194c7ad1bbd09ce1f08329091a211c549412f840608241f08413172e2c4c5ab812f0d0e1a24813897b0aae27541578267159a2b5454289730fca457424791e284cf2e144c3915d217904be5cb8b1316ae010c605820d18e2082410083e108261f3c48783691bce2b0455d8ac5158e269471b896f1a6628744b98b8513c605cc0e790ed27b62634133827304ea11fc0a583a5025e239c87d86fb01e6322c1e484ad11821e7412c873f26ea3cb421d49e38aaa197432c81550d4e3e5a19dc8c3067523de0a692a71129200e1aa900c8f7701bc41692428ecf241422243d191b6402408683d12bf1095612a852300791b6e33892cd17e919c65f38ba923fa10247018be911a24ac447b87bb17e5189e11e8a7b1ad118962a28de68a931edc2a444598d1225fa122c0cb1c29048619194b680fb230c1ac828480f33ee47d7400b9e16243c68c890f00fa238c3388d31048a01e46f48f0b121e04845558ab11552352453e8d330c4a1e0c00587bf04723c0422c8b8515b61d9a312c6711a623c2c2ea8121156a25cc5548d33156229f4555824500f237a43ff890f0c4a116469093350db608e43b3848f1c9e24ac260883d22e9189631283f11aae32a2312c24502422aa46998e01156229f45558a8500f237a46df86250c4e1e146378b8b286e20248bf8ef71cfe123c36d897b1b1a43644ea85a3100635a236dc121155635240328d388c4f09941228121155234cc7008ab512e62ac453e80791bd218941ed82390db6123c3138d8d195201640298461039e451236dc24502422aa46998e01156a25cc6df8625005e02948f3897d1b1a278c7278dcc8c4f189c13286db19de19c46988f0b1a5e512a36dc121155234cc5588a7d00f237a4122823907b6380455a8973155635244b78dbf0c4a11746f38f51153e123c6c6898700b22a5a313c121155234cc4b78245121e0fec2008f19289633bc6fb8c9c824319c469880791e16243c31387bf0241189e6908b6c824334e43228ca9048a01e46f48dbf121e355c473878516962e2c09083fb08023c6467787af0bfa010a090c6711a623c2c69c85d50c8a32a4025854d0c6e3154507851309fe01bc036807911c6004c6778121028a051c77f80c10db63ff487f41219a7218dc62a8645195201e46f4890f021e189c3118f4d1e31004e2898517009604840a2814701ca075410b8dcb0025355e3388d311e16243c1e583d907ca3c646778d2f809634bc2ea8a0f0a9a134407294bb028934de46f86bd249d19c64878def1b4e19c2186c75b061a1d5a5acc48f283d286e8ed8916938b202477b917f21b238423b3c0791bd209141ed8dbf0c4a36346ab884318dd0b363448f26848b388403cc90f1bea243c03c807d9e1225447854079921e0b3478c83d91e161ffca258079014a564403e87831a621d9c65482451ad514a6230892b1cb62b540bf8a1a848b34dc28d88590d7214a203cc2cd2896243c78c8db5159e2b544b789732b221e0c03e8d3100f209143b3c6451a71091603d8f0b0baa36fc48782cd1e320f64017862523ce25f44dd87ff1952074426093db064e0ca4677889508b21004507877524a501f648782cd1e3256443c183d91e1618ec32390c118aa370422c40799e1637640cf90db00fa01e46df82cd2896243c78c83d91b6a2b544b9802f0c4a479c4be89bb12f62714567896f2b221e0c5668a1f1c761d243ff85d5112a0c9c5ac84c11f0e12ec0d381750526068c3b384471222482419f889b069608cc32d824526563c04132803d12160cc45d74dd99b7e0b34a25890f1e320f646da8ad512e600bc31291e712fa278c4dd8acf12de56443c18f0b0ffe36342cd8dd91a6235ac69bc5d50506146c79f8d370d7a436c01e889506261dea69bc5d51a8e3fe486d81b91a6d376632390c103a2373619684c09b6b0b34a25892b107a243c78c8daf0d42357c3128f0b1b9a363451e8c551a8e36d26e6c2cd289624ac41e890f1e3236bc3508f0b108e538c6988d6b1a8f4cdc80c4b3591521de23b3cc1f1002306a166c2cd1c863152312c80b100e31ba166c2cd0ece14840b08dd911ba3c2c48786251ef60f246e6810f0f46395c654462591ba0b3408b84ad1a02351a166c7670a460b346ec88dd1e16243c23f8625007a129c24e8f091c921e8c3d3876d0ce211646908eaf21820ca45558ab51a9225cc59a8911097539263b385230c4a00f40e388dd1c92095c680924e9c93) (ReplayFast.packedGroup 6 0xdee4fa834308a60dec6a489170c0e27d46f88113189110866a48453122e1a249108585001a282c1a184210c31189e6a484530512254431342d385a6331a313cc650c4b44fc623461983c22882164c00d1a92114c91089170d120b242af45c3a27e2cfa29ed07b14410b262c2800d1416114c1a182c908422882164c6f910120b22298cb5b162e32c2164ca0b1f921f6416444218ca23f4c0ef91f485933e9c21041e185c24f140f0413182620b220f5cd491bce282c242949702f232ec2c2834314421944347411392b20d0c4fa8453188e3794332400d801a2dfa05cc9591735008678f8a16801b352473489f50d062e1c0f58b9b001a008406d8b6712b202e2010c00d00ee01d403980570132014c02a845306860ddc1bd83cb20fa4d5c1068b6b0042044c4388b7282271c0c08941eb8d062e1c4fa8453068619145b381eb0bb618045c1837713fa0f4c5b941eb8a620d0c22986830c8a2d9c5c389f503d603541bb83d316e627f451441eb868628846a4922100ea01cc0298a0b0a7a26b44ec815703d647d229ec343144201544fa89c11be2078638a81e08a6335243418f61244201d40398053141627d4229834307d212141bb8cc7292e03543008157144226bc4ed81ea8a5b1a246a645019a02402a27dd1550c19135e1aa922d12be40f2115c391071a2324115444187f64632204c3f71ef10fe6a968c4c87cf4bf45ef83e919250f7e1ec8c10873f0fc45e14393917647e468043858a1e16842d3865886bf1bbc19dc34f13d90a1646e810f079212b412c822f0079098e46e921521460f0a117cd011a6d065640389c4825f0bcc0cb8070802f005400b833b09ae4d3208fc48b215d005e00a8017188e4bf400688c3003e3194646868325224bc408f883d193a242427d88d11aaa111c23488cd07f248ac7068699116e335208fcc8d25fa4a449788c7b17b231c43c4801f118624a45ba81f31cba2b3c6058447190638dc4018d55174a08cc8734017802a311c97e800d0d422d5c5898b9717b231c43328c65191a31ec3c48e590dd20fb435186a90d4e1a0c62b8a53017e03b44c3897b00fa5a0c493801681db2acc425848d14f502fe40591d5105501f60e784611435005eb4b92f1001a230c1fc81950a5a3a345c8847f201e4bfc2238d55299100563da88c125fa007c00a807d1dde102400b86fd017e0f9c006811f1212559a05fc22f0a363864680401792aa01f400a801f1dde102402692fd002e00345f98c8d0a622f645de9567188e31946418c7b04e6036c1ae85dd0d06117431286f122c62b041a389f7025e1f1a03ec01f002a255497e807d193a02fc14e945901da2fca0fbcdb323b903b662b8c471a72319205fd56725f901f603e88d3002a007c4aa87b511821bf40fb800d053a241c05f835f08ee4bcc66e80ed0bea2b8410e904f09ee3b6403886730cce21940ce81d3072507de00a895525fa07dc97895512b46553c85a8beb04b71a0c47841f792aa1bf403e88d3003e00543da88c104c60d7448485f9023e3f043ff85011fd2138c27980890ec60e4c24e843f088e311c31e8b510b8624545608bbd1492036c31c91250c1901f600a801f0f6a230497e8671081242d4978829d00fa242408f8501119e2c1208fc6fd0e7e355c39e407d92aa005400f84090f6a230497e8c9d160a41f44558c4700fa319200ac01f009a1ed497e8e2b002a327408f800d053a005c9788e7f159e38ec5de8c0b1c12315a08fd2fd002a32743da89551c56007c02688c109f6234400b8c4718ca01f445b8ba117b25a0c6418c0b18f6140c313407d991a2d542ee868317b22ef4b418c0b18f624ac97f823d159e0e7c5248e3b09c601061d381270c19005e46887b50df6391200ac7b512aa38ac14282f7119e1bf400f8b55009a230497e853d0082087c39f83df1fd20e4cad8809103a600543be8fad03ee005c3158233107a03cc4468c0a802b1ed446086fd043e1cfc00a87ff0e86007497888cf0a3614cc03e86e50fce1a84747924b04662b3c5668e3b1a920e5c41b8b9c80831ed44aa8e2b0a7a15f4978801f009a16b414288cf160a0bdc37e8b5511824bf46818fb50a2a146c28c92f50882096c1ca811f044e052c038815b007a21940a68e8f123e08cc3ff8d9d070a31a4607834900810e165aa90770c324a4a12dc6fd070a039c7f4873e823f01342d682f7072a1b8c11388b300e2033408f81b9011e067412d8681234220f41978acd1a922744a2c44418dfa230497e844706fe11043a1873f0a661ffc7f481930dca1a84a2e90b110751b8e37e8395044e413c0388f890dba1b8c0ce453d8f6a007c02685ad1c561bf448491b10a7916b62e784f70a990a164aa86fd07ce1ed4460873f0e7a089c10f828509ee01c42798f8f0b5a24248d880891cc116b600f89550dfa0f9c3da88c10e7e1cf4113821f050a13dc0268c550bae1fdc48f85ad0a95175e2de8ff2850b003497e8b09050a24242eb8c550fee20f4190832317220cbc29cc539159d3156978800d20224be45c88c8d089a1cbc6238c6518aa28025d0c0170c51175e43b9152850b5acc3f941f7919e1bf44608fb50efa3eb45d081f70ed21f9c2eb82849aaf2b8427b84f31aad36d637e8f4910322b8439e91150ff5369e37e88fb1e922064827873d161213dc279809315d2355a681c00d120e)))) (q (q (q (ReplayFast.packedGroup 6 0x253c00a43e78172146c54141dd83ba2dbc1f38b9b09722e7c5bf805500ee015c03a805300e600349b6829917162e5c30c83f885330fa41068793053235d480246198c8a18dc5b38b830a7b2c0486d904c89730f9c5cd81dd16de0fa422884b9084e2e5a25cc78300aa01dc02b807500a601cc006936d118a4d5c8488b7f041a1bac5cb89cd0f4a29b46888b7a88a30fa402a807700ae01d40298073001a4db45cb8427118a4d5c5bf820d0f261bac80289cd14da34445bd8637099a2e0a213c3e900aa01dc02b807500a601cc82f9357041a1e4c21a43e787ce07745b7805500ee015c03a805300e600349b68405084311741f08407a2963d42202c07700ea01cc02b80530ffe360c37d879d204907760ee839d84ee2e6a162cb9b080a3d5c5cb41dd87de238c02a807700ae01d40298073001a4db404d8097084e07745bd8421173e0b149ab87930dd643245558ab1156a25c44b9827d00ce08cc0ee8b7b080e2e0c04d8099245a2dfc5b98b2d170e1774510839d09810b1646386fb00ce1e7c07482c51b0d10860ee8b7b080e2e0c006845116fe2cb45808b870d06108482690db172d108602a807700ae01d4029807308424d5a228c8e300cd109e471809b084e1e0c3c98797172e2e2c5bd86fb1192019c4a6873f233e0fdc3ff88232b322dcc5cf8fc316ed109e0068427173e231c1ca844700423d42213c05500ee015c03a805300e64db44738aab14da35242138395088e381448a8b8b0ffe3f8c5cb442780aa01dc02b807500a601cc9b688c926ae002c5bf8f5b0c0a2e52210c00b0f2632aa164c8db15050036006827717360fbc1648b8b11922e5c4098fe3040210d43cb8b7b03c22a0a164cb97013609dc5cd83ef012e1e4c1648b79156225c413e8233212a108446a8ba284ef25645cb400d972e1144164870304ca213c006827709722e2a13bcb6f04ca1c3c13b88cf17361e4c1f484591a522c7213bc427173e0b2484a823304ee11744b88a1907c23d4225cc8130e823f8c44f88a11fb6329c29988f688b30fa4864400d909e2dbc2138b9f05921c0c03b807500e6015c0298055089e4d5c106853d08b2111c00682770466425446788dd17362dcc3c98ae4801b111c04d8099139a25c40068a1916ee362c23f83e1097114f602a805700e601d403b80530592113c9ab8427173e22bc45a8fdb212a330426c823306ca09dc5bb80b71399116602a805700e601d403b80530592113c9ab884f16de109c5cf870308b208cc13b89cd143e00345bb8909088633040a5854f0fea3af429e816511aa236c5c38ba31706178c351865e8a7b3af40b2910884ef083404d809707c209da22cc05500ae01cc03a807700a60b242279357109e11442138b9f16de1c0c13290950ef607fc45688a9119e23743fa8cc117363e4c3ff88151d7a4bd426c87931956058c101868115262dda228c2c90e0609945708451045a08c40f6806f05ea2e5c427891f0ef511461328ae105922e5c227c7031026213c227906511421fd2227c703109e1fd476c87f71152162497a8fda886b239c6949004884f11445c588c50e060b2440c8427058a020c34d906281073d2404188c510321cf447d904f1b4e554a041c8c52606020a213c265059211445c588c50e06206439e8f4911f62dbc6da8ae10c9a3d3c3fa87fb1ec2213c4328589089e00f45bb86930d6e1dac213843488a32e5c4a98b9b0f2625245d1842187de0b2404d80970132239c5588ab512e225cc13e84c10466122c84a88dd16e50fe63208b7a85930b241fc83ef17350b261648b9b07f31e8c5cb43e792aa2e7a164c2c9156225c41f342c980aa015c039807500ee014c16490c926ad0f9e3c1809b012e09f411982c904ca2c741f388e30e06101c5c18de116fe019c3208b7b0a362c04894878087cf233c46d837b95062e6a169c1dd16f50b263cf8b7b0f3a07745cd42b197864bf41fc42138dfa089c464873e840702dc1f4935c83d741fc11b8d7b0b52143a0f0c703225906ae15d844282f305e43448687130505e648b891308c2202c4c14113989a4bf4a6a40b793ea189c05b817907ce044c7f68c4c8227044c31380b7192605e44fa845306860f9c1bb837b17be080c7ec8b3116c6009c0068d492442245c2c2896b15222984164868f01aa14f20bcc627022602dc649836904ca05e4b39842082f3189c05b8113192627d46a4845306d2245cb398450816f02dc0bc8d4908a6245c4fa83691f2a116430c40b782f23524229891713ea099405b83e508a102de6a4922108a6245c2c2837b004e00341a181e1144212146a48453122e0dec5058cc7292e077c32880b682f33524089922108a6245c2c2837b05c2009c0068a0b06862d6c2428cc7292e077c0bc898312d625ec5478a61035628847eb81ea83570b8438a87d9101d02de1bd8d4924420b8422989170b0a0034013898313ba25fc4e0896b135e282c1a182131c0a0ac405b815700f606ac169461988a210861a1800d06f6009c6a48453122e48842c281e114420b844fa83770c0240d459f842088b30dec6a4922105c2114c48b8585004e003450589f506862cc424283e9292e0ddc2288a910c32180431e442186f6352491082e108a6245c2c28027001a108422c453d804a1a2c300853d12fd18f632890348c3335249108a0b0686288424287d9198d) (ReplayFast.packedGroup 6 0x2d5c2138b5f173227f45a34427918a417a210c0b90c8a2d6a04cc09916c6108459b8aa91a6600ec5a78b3f01722d6c2428b57125624b441e86a11a8e0f6a210c03716662aa4699809916c602e401d8b4f08421d84033442180762d3c46d847f0936127401e852316ae436c70d8e7d1a024b84319403780722aa4661809916c600dc66844078a361eb4651904a880b1eb428d83b487b7190459d439d92b2005e6b1801686f7237c1fd87b685b723243a1874111721c0437f883301ce0e5203bc8251e7500ee01d807716bd08b637f8ea880770dec59780b916b608b45a1803900760b6c1ce8ebe85b70dec59780b916b608b45a1839d013200341bd8b2f169610145998355045a2d0c46f88c9167e02e45ad890f007200d456b803b16c6256c20388e715562ac45238d4912e229f403283db1ad21b9c44b8b53102636449198b4716561a0c89f91dd04f60b6c2238a9104020e542c18e30880f0dec5978355045a2d0c46f88c901722d6c3c1878d165608941fa81dd193e54ec81f91ed049a40a43164405967e02e45ad837b165e08b45a18039006e00ec20287830f161e3404c8b3b16562d8c2459209140a38ec53e8acf1ad236bc3228b530d422c9c37e8a530b0d101605c8b5b007200dc4738ab1155229f4661931507b50e761e583f107de0f645938b2b03ba2cca1bdc37b01322d8a1bdc0b916b60e7453e8ab12d7a0e7453f8eb706f602e45ad822d16861e345958b3f0c8a2c9c1f28ca520550e761bd80b916b608b45a1803915ae00ec6b48b5316ae0e746a489f5080e1e145a588c516be2cfc05b8b3708ba101489f875f168e20f43588728880f0e744fa8d4901722d6c01d80391ad20dec56b8d7b07b62d2c4628b5f167e1016006806307ca379c65d89a514d10e7605c8b5b15565af450080b916b62d5c01d80391ad22d4c1bd88a5045a2d0c3c1878b0f1a1e1459d8b2b1696204c59f8645164e283c2ea8517270e0f9401e8d3720550dee49280b916b608b45a1803900760f941bd8b5712ae2d7c1ce8b531ad220fc53c8a7d016e2ac45688b3711ce24ac1ae878d08fe2cac7df83d1964e191459f439d807600e405c8b5b07ca3afc5a586fd045a2d0c5af895b08ba0e745558d49016e2cdc5c685c3168d0e7601d803901722d6c75f8b4b10261bf41168b4311ce1e0c3c5878d20ca1cfc59d8b2b043217542798d01270e045469b8e1f00790dee01d803901722d6c1f28ebf16962ccc8158a01140a3adc4fa8a7d156a35a4ac88b530f062d5c37e881312ae1cfc5af8201246d0d6e66a82c322c908b68528b5b017325645ab409992a22d5a03bc95716ad01d63cf86fb11b6146c6b984cd0efa150c6e781ed0b663404061407386964d6202bc35504a24ef41fa93b324aa25141c8405585860aec0b3815d00a7159c038402f811e0244677828e80431d0c2688d0a801b0e745cb80b900aa015c039807500ee014c006935706b61e145c7879116f600bc119802116e608b404c848b142e284c71d8d33074e36bc07986a10c2a3fe45c1435b972e08b44738ab512e60d6a006c00d172d0b4e680851b07a100365bf800d16d61ecc03b807500e6015c02980550c6e2e0c320864516f62d9c507851b06f63f3a04dc8b7114a34040f6873e805f00bc169409980422dcc116809b0132122c26043f9916e400a017cb97001a2dac1bd8b8f12a22e8c017883d27322a0a1f3c0f31ff100be0108b73045a122c69d802e86f700345b58b970f7e08b41ad8a17142638ec4b78d3311ce02e43c28b8b00422dcc0068b6b091637dc4958b930e9e204c37e910b16c90d6e0108b73045a026c04c84c1091602e2164c08900e108be1e0844107910086541802111be08b40068b6b07f6043c3db8d01045e3ff435086bb0d722e8c01e861b08fe422c01742c5a3da18a410b8d0085330fd40ee427d9eea058213bc7b91fcd08b61e5800d16d60fc41ec83e516ce2dcc5b78a8303bb237c2a4400d84ee2e6c1f7800c804300845b340978ada00f2006c00d16ce09dc5cd80218c8a2dfa006c277173601cc03a805500ee014c02b800d1f9e1e3447380210132026c7418ab4804301cc03a805500ee014c02b800d1f9e026c04b827717361e340ee8b9712ae2e7c4738ab112e209f411e8b7304662ad44b98435040211fc2428f5100422ddc2238b6f06ae0fdc89b83c083e31e3447341dd972e02e64a88ba2804311747a8400d80ee01d4039805700a60154006936d01720cfc0ee802116de07c45cd8b9712a62e7c22e84211ea2101450b82011e8507c65cb802116de077405c88a703e21e6c11684511fc62e7c3ff845d080d08b60108b6f03ba02e419f820112ae2e7c22e8d6d1ea107c60108b6f0172229c02a807700ae01d40298073001a4db4132935705322e7c21381f1045900861ad82c501720d545b9835716ee077404d80990592120401084c086b709dc5b38b97173602e4132835b0f4a191c5bd435b915e22e417b835b217e2dea164c0b904ca1e0c3cb82f716f5077605c83e116de0d541ea8b72817302e413b8b9b03ba080402a805700e601d403b805326ae1e4c1bd40b9972e02e41648b7b0f2e0774100837b87de10d2164cb9712b22e6c16483e704ca07745cb89590df61e7c3be8f7321b6216c0f6904906f6045c43a43e784ca146c5c183e716fe0fe431b8b9a87f3)) (q (ReplayFast.packedGroup 6 0x12a6541940c802b00542544b918682433a5c7c8c901d22a0c66b4b8da69e3c8c58c8f4897170dec6804a4b97aa3bdc5eb4959839a123c709494f88ba2b045678de7122a13a4460c68913d5199648494488bef2ffca6784fd89160aa2274cb85218a1ca21d1c48b17fd005600a90a08193032468b439d8e0e1c140728d0c85d707dc85740a981520e8a14bc8b7283904764508a4a803f07540858146802f13a43ca8f5a802b256400a82970cc90056487894f003e256400b8015118233642fb401f92b2243c4a7801717e6047400f92f0853b257431c8afe803f253c97e8b13003e25745de411d823a256462b801f2671005e27e8016823b2564487839d053a2714341894f25fa13f45c58bf31bce11745608d4913ee0bac4528b7f171a302c69b811c971b0d042458fee85d733649f482eb1815097e12f826124060c843e44b8b921e0e7414e89c50d062fcc6f38ac113ee007c5de8c7117b208343e3439d929e13f41ce4b87805200943064a2da21a379a469ca2d09dd21b643686ce8b87234c2e1415782ae26ac3b4495586320972254c95509512e0e3ce89d896ff1ae492e497fa07218244bf4b7b82ce10fa5bbcb85061e1da25b9cb7303a11bb6376872296e71bbc4de4b6f8b760f140e38d7096d717b48dd4b67863234525b2c1ed04b92d8e482808f094604da2f8c6ff0be2235c2db4b5f8dfe134c39e435991920d648fc4b5b904a2eca4ebc9d70ed12d5e0c68c1692c7035406e89a68f6f1edc4b14b5587b2302a28ec51d1dc106260a0818901992d4ea5d83c496a31a3c4f34b4f8a3238b25a5c1b7037a051a153c2a505da0a9a5a3c3fb1e8d2d0e3d484c08d6b2d0c61f895918ce1efc5078b390d6a075401e8517167d2d0e61f895918ce043c59fc637189d2cee3df8d2e86b71c2c1ad4b37a60224aa599cae1213d2cc63208c2c965f1d7c596c9c704852cae0ea92ad02812c9e3cd844e963b1ea43374a2d80be28b258ac161022a46ea584c49b20a10b2e565893f128217020dcc1b908ee064c23e8019110e0ee41654b05812621748bd4af588fe4ec22acc49f0ab235da273d59309cd0ec60b083b101992b96035882705da335a56bcec502811de646e87789597129480d4ab382ea12f254fc0f31f652a4e3c68bca9523371486d929f00792a3e9448bf895071bfc38080e494ff23746794a6186ba298401e4077919208941fa8077236529ee58f8b0b107e2c3a534d1b10cf5299e0c287f694c3127409b4a59a66a32aa529c00b122528a66498c772846320250ccc911c0a31ca305cfcb0c1609e2502c42713d927ae40488070cdd277e01e8d71063617ca4edc79d0ebd273678a8c42938b256463249ad879a0b7471d895e89fb256427e49a78ed619ba476ca7914fa35245688065170a1ca4337417991da314a039caff18b6010c5f44035806a01ca006c00d02f114c60068530934b00345484621806a00343104195801a06524c8c035001a45a2133c035001a099a083c00d006a041a2aac00d006a15523d4c00d006a1ea24c5c00d006a277a099c00d006a04ca154c035001a0aa24c3c035001a269a4c1c035001a2bd20c0c00d030100460068035002126060068035204d25fe01a800d1c0d141e01a800d0a0d116e006803508b525f60068035162925ee0068035153d25ae01a800d221d010e01a800d008525a601a800d1b7923a601a800d11d1259e006803519d1240e0068035120505d601a800d02e9259600696568abf00342af45e5806a17924b0c035001a27aa3d7c00d006a1eba4afc035001a3bca4aec035001a4342357c0350d5d254e01a800d1d652526006803514cd247e01a800d1bf123c60068a5891c7003401a8de291a700d40068fa685bb003401a82dc8ddb00d437648d1806a00348ae48cf801a4cc22d2c035001a1692466c035001a3e82461c0351fa5223601a8ea0805700d4006802a806300d40068030911300348834871801a436241dc0352029208e01a8fd69007003401a8faa8fef003481a47e7806a00347cf47b7806a25a23dac03512cd1e8e01a89608f3b00d44b2476b806a25723b4c035001a32ba3afc035001a262a394c00d006a261a38ac035001a2642377c035001a2602040c035001a0202371c00d12d51a3e006898280bf003402f4673801a25fa338c00d12f919be006897a8ccf00347e2463d801a32ca313c78f1b491866006803515fe2fa45e78c5b134e30022e1c035239d159e3378fcd17a510d621a8c7289731b2474b44518f4a23d221acc7d0dd210d463e444191120c9221acc2317b641d46064427abe2308a210d64719010f6e6498c2318fa31cc60686e91f350f468c98474870f1e3463d40b9a2ee02e216acc170c5d09ee03880e9045502ce7c1851b159644bc3838ec4815f003401a8a0b069232f478184911f6644ec24c85ab1f3e020405980af13ba2884769842305aa408205cc0e5045502664649308807345dc1c3403581722d6c59f8035007100ee35e90da806b2cfc05c8b5b07b600ec5a7803516562cfc05c8b5b080a33c201acb3f01722d6c01d8b4f006a1e5c3c98b3b16962d5c04c86370a7a2d0a04cc0b907a22d6a01cc645164d00de3b4877c806b2cfc05c8b5b19e202e45ad83ef01722d6c4738b3f00762d3c01c803515562ac46a4897104f6080401b8b3301322cbc8498421164e) (ReplayFast.packedGroup 6 0x181c1be4097938a0f9c6018c3f18ce025c46f8b3e812f0f9c60189c518ce0774632859d18be270c6308bd10f1a239c4ff835d155234cc7008ab114fa30fc5ce847f091e025c41e9103125218dc6278949022e44d43ae409792120f9c601835d18ca167462f89c310261bf43f987c9118209741e48177189e045408b8096973b2714633853d03ba31941f38c030b3a317c4e18c610f1a239c4ff8909155234cc4b788130dfa30fc581897b12562fac41e8ea90fea0b0c6808cb093ff2ad44b98aa91a6614f461f806503ba30648d1844d13fd270e40986fd11ba213c666879b21d62c9c3e18319089e174c97a87f3114224245748fe28b3b270c5f581dd138a31941f38c03187e21f463386370c8a19046278bb5185a48b40878b93046618ac2ce8c60938707744e28c6507ce300c61f887d18ce334460c835d0c6e19143208c4f176a30b446f8ffd021e2e4c6808e1f0c5631848c38503138514f685b8c6487cf31941f3853d17d527fe25e89150976245c8f38b9f111914f66798c3f138a319c3208c2d0c6e313c3228bb50a7a2ad44b98aa9198634cc1ec887d091624ac6d7883d1a8e318470089911c9e06c42608b9b24120c9c5e882330802494a1f3cc65216e271463383d918ca30fc43e8b030c6e19046278c2d19e6122c3108cc11c7631841f38dfc927b141c3ad48c185821bf46c5487d938a319c6578c651a3631a40ee89c518ce1aec6358e75127a1a8443e87831182300c77a8daf159e2b3456a896f1a9225cc4ff845d17d63354616853d173933560ee89c518ce1e443c590c118be31845e886fb11b646524ffc91509761ffc19386d78dae2252460cd1b18d207744e28c670d7631ac68b86a11606230460c91a31ed63344226929125262b545f5858512e61d8425e91e7176a19140e787f6918321f44e28c671cea345c1ae88c1021e2e72460c8df138a319cb0883c917a2096466a487d9a3631a40ee89c518ce1aec63586b91cea345c35088e71d3e34bc5558aa91dea123c8d18d491a6627fc6948beb1bce32ec43e8d3b0582318c46888c09a770d746778d3996ae111243ec6bb18d6346c4e28c6718d207744738aab1a922fac65d87ff1a2e39d43508e9f1a5e3bd48d18aa91a6627fc1ae88df0d7224f41e4823304b20c641298c6119de34043179367123221f46314d299a2e1aec63589c518ce07743508d2f1dea1d845ce49ff86ba237c458890918c620fc630825913fe0f2268dc95718c9345e63289411a360c7c04981c7127a1a844e28c670da234a469c8c5f1a2e30641e38cd117d648b45ce4d39938a319c3c987850f222f4463093991859345e4e28c6718d61a8468d81c701261b44694895718d2126c601847f125a2b3c56a897313ee1e0c69c8c2d0f2e1e2c5e88d1718c134e64e28c6708fe31ac3508d1b038e024c3688d2912ae24b45668d49159e25bc6348783062a24f42ea88950ffe32ec61f8beb0c8a14f45da4d29938a319c635847f1a52300c1ec8d2f938a3a746334d29938a319c18f849b183233447b58beb159e48b44b78d991769346e73a8d0282ef27140bb8c669a2f2714633874907b22c0c38786fb05522fac03383570b0d0aa622e82a9068255ba49ec93d18d620f43508929159e25bc63289c518ce255c63481dd11ce340c73a885b18c21e2c3c68c2d17a230fc3228bb50a7a283e5078bea973b2e745da463d8646071c2df803c81eb3ecc8a880f50c79158e1a0913a859306cc185894880ab0b0415d8055007a158c86382c89a2b202c3384d0b9c3639f443a41dd987e342c4e28c6707e22ed40ee8b3e9a1b1ba411c898a9a172fac4e283e518cd198e3dc822509523f9c3314d03938a32bc6334cf392a231aa678c4890ed133a6739834b074132e620087b9197133665ab843c99a327146338cd118d6104c8d182fd1cfe11241f28f6b1abe055c25d8303097a393c4c881778c6e30fa0abc4490686285c50a89f714160ddc20d952f061206b4055817702ad0bf6224834307ca2b3c5668ad513ee25bc50589731be20ddc473841b2a5e12f485484bb04ea05ec17e81a10156359266ac78d18c133464a88c64998f19145da47b58f6a26f2662c7b10e8132ce37a879c941f243c4e28c671606239c3208783185a012c2028c610f0a319462f85d5141e16b428b895118d632cc01e8b391806330631089f71c76027c2fe895e99671af408681d50dca05040cc869e8a7b271463381dd11ce1e0c2a4853d17a2012c202840118c24b1c3c28c5e8a7b271463388e716f21e3462f8c650a7a31822a4c9c518ce237c087922d0ec20fdc2a48e1f17a235c43c68b0118c107764e28c6707960fbc1ec8bd103ba300a658c9c5167e319a657cb3f187d3266640828918c10d8e1b18c98994f34043194c9d887610fc4548c9c994b436c6664c9d829a0b1a4a6c8c9129931561dc925488531e7c46e86fb0a36340408b811509e610a42704bb3909e225205dc1c501750c363748d7b061a2cba52ec68714b92e8e46a8ccc95471c0c23a48d3989217748384001800e00044694a5d94ba2b045514ba19a36230a5cfcb9f0d0e1a0c57d8670973f2c0c61f868b0ce12e763228c3e91832304341868d160627aa460cafb118230fa227c6fb089e213c47b4b9b87de1e3411e88e7198a48225cbc6bb1e792e4e46f851b0f4a38641418d011cdd))) (q (q (ReplayFast.packedGroup 6 0xfdc8098f3d0b62167401e45b1802a01349a3885d0b7a16cc3e2854b1a3907ee00a835d0512127c0db890503f21d9c91783cb11b204e40fe88bd03720aac0f784110216497c9a381fb189d062e1ae8289093e06dc48281f90ece48bc1e588d9027207f445e81b9055607bc0de8c1724be01b40c593472b3207ec63143bd802a5b420fdc015023620f442e94c9191637a45b68aab150a1f7c5eb8c6f1c3a2fc20dcc289037235dc1de8c168373127c46c809d07f6404c79e83f506ba0a243b38905027207f40f782b70372066c0fd859d822e17e22bbc0151922321467d8c72877b127c46c809d07f6404c79e835d05121d9c482813903fa07bc0de89b3031e07ee5cf925e83f304dc0fd8cd8836f046c24f835d120a236414483c9036e0944124813712a21fac1228b49003506de46c835d093e0f2448281b7117a07e412e877118c506de46c835d093e0f244828289036e0974145c1f50d6a11144a887ea836f005446c835d093e0f0c48284ad026e032c0db82c7087a063423e83f700cd06de24f84ad11b20d741e183cb02360a2404b806b0036167479e88572992323400a8ad3188e165c3418caa8237127c1ae890511b2046c1e48aad1e0e43946bb83191e5a0b9c0db828b04ba1bec90f874509aa032a145c11b06ba127c46c83c9120a2ab478390e506323cb4163806f00d60b940db828b05ce35dc1e1825123ca0fec3f5873f189e00f445b85bf0b7a319a145c35d093e23641e489050b76479465a88b70dfe182c01e885d1e7a16c444a41b792a22ab4872835d093e236408d83c9120a3c1c18c82c700d601bc1738f2d1aee0f0c14481b70fd60ef400d803d23ca0a2c3a08c4f0bae13e20dbcaad06ba127c46c811b0792439418c81b7007a21ac63141b786ba127c46c811b07922ab487289051e0e0c64163806f051201ac34f88a5114635dc0488b7b0b3a06dc2bb8f3d0eea138427993a0955b0d7424f88d902360f244828aad03ea0c642188136955b25441ae849f120a11140c688d902360f0c1e4828918ca2ab412883fb04921fac627801b007a16fc2de80cb18cf18cc5524c65802a254408d949306ba127c482844511b20f241448c670d6a319404990d704b9319e1ae890511b21fac3b98ce698cb23641ae849f079249445cb45bb920a236412e88570f861e6c79e85bb249a4ca208dc49f06ba2414144811b1a7210f25abc3fb29992a9600a94cc8237046c144890506ba127c0fd831d1e7a254435d8873a67e165e00a8c8a882f1bfc45284d50e8907ee09b82c700d6305a08dc49f06ba24141448139057a046a09cd4270d69046e00a835d0512127c3b3922f12a2046c1fb813900ce2d5a09cc35d0512127c3b3922f02360fdc46486bf1e7a25440f782b70e0200f409c93b723622e7c2c985970e8904e66bb8f7906b1046e48286bf1e7a0adc1ae8289093e1d9c917811b021604e40fd803c823700544a886bf01463cf40f782b706ba0a2424f8767245e104408d801506ba0a2424f8767245e104400e88d9272621ac3b98aa50f42156429282a3033614ec05d411b802a1c0420b88731916046c2de8d1d211e1ee47a28ab898c71afc79e4c61893e0d7446c83c924a2217464646b5887a1ad422241fb973e066c0fd80191aed2cce3a0873d11922cca2f8c8d906ba007425188c90be2573c45f84d50e8a08946ae922f06fe15625bdc36516f501563fa80550fe5317e07180cc989f1afc4a34c3f8d7e501254cc715153130b600a94fc8b8702d42ab85510b85308e12888dd02e21bec594495b802a256a60cc3492209300e1448096873b22e41ce4beb84a639d2173c1ef05cd2f464eb82ae851b0a346b44bb596ce4ffc21d4b9f8b7e16cc37242d58576242421e843b11720d9490b8ccf09b20b525ced1e11a4d2d26035818d1691066e0cd847c96af105c0e28f3c8ecf24140fa8f0716ae1d9a1b1c70b06c52e2e1ae890923392dde570853f08752dae048808f14c12da6797807096c743145bb4b53804a009c1be4b3fa5e2308a598d2fd1925269e2ab8551134d16e678787fb0fea0a3c2dc8cee954f1c2c90844b784ca1e342088aa71c1502a605680a885a3121444684b7135619c416890408d830fdc1aa88c708e21b047354b038f622252057cd5f069202bc00287e695071c0437d88ab150652ec1fb8b6a95471d84565810f0d9a4e32507c8c919f127fe4628da2938b0d1c3ce49c391b61dda3dec7bd1d8921f624b8b688f93148c143475d9a020b0c75846b5831a00622cec1c116c5152646a8b5311aa1c149f7851f0f0114f612b909687cf237c1aa87031546340412b82c31bc233ba170c2bb0d3507763af83510f39025e6328cf318ca07744e283e71806319c04b8c631a06183c17088e715622aa453e8d330a7a30b45c98c610de238048bf8ef70472123c4a4453d938a319c3208c3e85c3340c1f38c0318ca30fc4e28c6705c231845c98b3085c3271461f8c670f1a2f4459f89c507ce300c61f887d18ce331c0bbcb8b1ff9025e2ce8c5f0a7a07744e28c6507ce300c6338c3f1386318404b8ac112de190432288e71a0630b45da878d0a92283c5e8409798ca0f9c601859d18be270c63088130dfa1f3c29e81dd138a30fc6338b0300ca025c9198beb1bce32ec34589a502ee1e2c61686b5198d05de65d82e11bce11744738aab13ea) (ReplayFast.packedGroup 6 0xd1400141fd913607f2227c79b089d15664728e84876f23642ac40f9839a03e2059d00b016500e6464803880ab2a9c02a43ad875a0eda486c6ff15050f3646d83cc8da3236c62f466580d61992326c64d0da11a7e326890c8cfb193434f40198c9a006200dc64d003517e632685f88af319342bc45738c9a15ca04bc67d012d19d633a80968cf319e404b49adac6a025a0b6c16d012d058e0b180968ad715ac04b415f82be025a0b2c165012d05ae0b580968cd319a404b45658aca025a363c6c7012d1ade35b80968d671acc04b46b18d62025a34ac695012d1a4e34980968d231a4404b456f8ade025a361c6c3012d15862b080968ae315c404b45698ad2025a2fac5f5012d17be2f7809691fb23f404b490b9216025a483c907012d1a9638288db003a14847c645f1921217c20f5c48b1359060600481ea80271004009408791be021a001c003030116e637d8fae8ac729dc7dd41f991b207e222dc9090b710f4e1e98562889f204c22740298052116a2acc35d0ab103e635280f88167101405947bb918a1eea0dac3e303690ff646e83fc8eff23143bf48f191e213f2639c6771ced2cf66808b3c98df36ec305405592120152635c8db196d31563d98cb4876f0edc62a4b1591be2c524b1c02512c52a4646e8a9080ef1ec403b48ef82c223ba26bc3f709ad2cee1fb8b3a9303009c4c0496b805225aa4b2c02712c931a6a50857698cf50bc59846cd8d9a432a541d17715051476384851c969f1e945a749df8e02277a041c6fd010509de1fa8276879b1c149e94393914a0e4a04fc3cd013d0fe645683f898cb0d7467749e3811e278a12ac8ad04a90ffe3cf83fe80931c0402440f1920203c2631c8dd253d318642c90a698bf1c0c6f04c5987ea3f9a624c8b31d4d30de46490e2982f1e7c6c44b398f7e2ce255cc7011571303648490588edf1e0c3b744f18e0613c2077c90901dd2fd6464932297b72e4c8cc437b87f60dea553c909154d198e20086629747215c5d14b5596aa165a40ed4130b75084e40e8212977f1af484445f38e0217ca5cbc70723811cde46d87369643338c2cb4a8d8df62a3254ace4d167d27f6a7285d691cb59cc598486d91aa21b23fed36f0bad19fe66985b08cef3e04598453389a214ca31ecf950cb918ee31b860a854f012c00f82a6877f436c47942a784a2012c153437b821e0dec68083be8c3719dc04b42a782e21eb431882a725aa3d2a1dfc8df04a218c41df88b902c214849e9863d0c650ca633f8096854f09440b88329054e2c84728431b821e0dec6808ffd194239d4126861b16ae0c6c19188b9116a058426c87fc82732dec1f88ba91c463e5456483cb17e227f404b863b11be043c1bd8d011ffa1a8435d8e752ce632b4126861b24d224a45ab847f17c65054566833f2d2e282c09c8f988c7727f431d92c1195918ee5f48e231f2a025c1f88ba90c764b045fc463b97e22c34567863b1c6e2f9402588e50a062a545f948e591ca38424fec3f117522b244fe92be91e71e9c12888dd1cca50046bc84dd117223ca5bdcbf707ca16c25abc8df021e0fec1e24b498dfe1c0408a441983c6106259ecec518bd270e38189c2962f0c541e444b7847e208a00ac015096d2bf600a902c91a700544694ac9802a2b22569c01515a528a600a8a289433005450c4a05802a2812213c015084d14c600a853087b700541ed4aad802a4172009c0150025164600a8590854300541504aa1802a42324fcc01519c1238600a914280cf005403348cb802a3bc21ebc01507ad217600a944e8fdf005469147eb802a40ca3e5c0150fdd1f1600a8d96884b00542124735802a1cd23b8c01528e51d9e00a95428967005425946b5802a4912207c015081d104600a84108cbb00545ed460b802a2c5a2ebc0151909102e00a840a8b77005460645b3802a232a2d8c0151921167600a8c368aef005462c4545802a312221ac01517e90e0e00a8bbe85e30054470428b802a1f2a144c01518f9097600a8c72848b005464b41fd8cb219740d692a483f7005421a40c981921dda0fcc6cf1a0237544a341b98f7e2bf20c5c01526e20bc460641398ca2107208dc015023604e4465835d0512127c0c58905037207e43b3922f0272229446c83f70706313c6bb8559037a00f42de8d5a8373062c09c849f06ba241446c8289012634ec18c922f037207ec1fb83830ab107ee00a811b119604e20dcc289120a062c24f80931a760c745cb418b92a200540c5835d093e23641e481b704a20f0c1e5811b051253245698c8d0a8a32aa0dbc0151541062e46c835d093e0f244828289051600540c5811b1bd223641ae849f07860f2c1e48233120a04dc12e895107ea53243f58c4f192e20f463081b7150e2b04a7984470e6a27e4872942305561f7c63c41b7802a25bc4738c8a8317005408d88d906ba127c1e183c90272241418c843d0706232a09cc11b093e0d7448288d9051204e4047818b07922cf418c8259087a1114122818d0035062e09c8093093e24141448d3b063a3cf435d801502720a244828093093e34ec18c922f2d36005409c8289120a024c24f8d3b063248bc5ab801502362544a64944e82730d74482849f031610fc22381b7051207e409c82ab023606e42bb883d18c506e61ae8289093e06dc48281f90ece48bc46c813903fa22f40dc811b03f6)) (q (ReplayFast.packedGroup 6 0xd47cc82890f3639ec2688e3283df1ffc07d81b713e2165c67a83571216300c17c81ef087a00bc2218f8f13be13260b2816d00e215942e984f50b3107be17c87ff01f606dc4f8859719ea23241ab890b055613247f18e7b03de17140b28a8da30605b2264c1b7180616c421285d7166215142dd860b09910be63ff80fb036e27c42d88597180633d41ab84250bae2cc448585450b76182c172822705f20d8415584c985122bf43788f9922fe396c1a5834d159e2b342308a49150a27ac30687e5146e1dac2a984c893e31a4c83141b78b2e06dc4ab85b085cb0b94198828e92eb190c2ce41b7951a19740db8b310a8a1a0c2eb88010b2e002c2ee80fb082616ec30587ff084a0f544c3933312ea2bf43e98e7b09c627c44f5817b80ca11845608a1b149205ec30649f1908e234413386a913e125d62128b310d0620242ee85bb0c161ffc4ba8e5b12560a242308acf159a39ec4f58a491c76287c6e384e31352183405489a722a92a360db8b31001615142ee85bb0bae182c3ff8c5f15fa1f4454687af0869317e00581b71662151434187ff18be2a3421287351cb5317e0db85450d06177407d84130bae0a244bacb31101216ec30584251cb624ac2308acd13d626a462f48318c6a167226cc0ab0c1912060af861a88a3136483340fb8b2e03ec56484350b762cfc24085d712ae33d42d8870f016e28545668951046b16c42dd860b16620b748bf89f7055103ee5d185bb167e109c2a285d70ffe232407d85971fc608d432e923312ae22c445b89510b6211342eb82890de212045988afd22fe25d44148acf159a1a043e58a0b0d62107407ec14b0cf103ee2cb82250cba087c11388c9084e2cfc2a285d7046a255c2d880fd22ee113407d85f50d06254441487d10b2108d62dd848105121fac37890751c7617745678c0322fe2cc207dc22507aa087c11388c90b762cfc24084270a8a175c30586fb12ae16c44048807089a03f411a859d12a2467c598807102e6039c33889bb08a215dc2ed8c8b01e603ec14980cd14361a0c0b1445188a2069211ac5d70a8a2cfc21388c9044a089c4ab80fd043e32144a886350aee236c0d28ec50d3e1ac431640fd8b621ffc73d879b07aa19742dd84810c16131427a86a5106201c42bb88d502e6176c59889eb191603f407f876b11a208d471f4c8b9c1e306471d87d1159e32f2642c52f11c130fe4a88b3097a336dc30d4ba399ea2c164ab8596959713dc2384a6587220e54112840e91070fdc64f84d690631bec3cd88310e79162e19486790b1636520a6c365121600f4136814d110529863528ad90d8e2a42311d097034a386431184ac94772374128911e928f236c45088a704f204dc29081bd038218ca4a0c4a50cf124fe3d086fb10b6465412783330ef6225444f85330e7924d619a88268cd317bc485835d11be02147e586690cf629842528e670652145c09449338e023a1a47cc30717a11ef648f917e899b34043de862c806f1bec3cf88db05a6413428d84cd006d220e0b6844490db269c3c0c9a903f91dce4648a3a845b377446f822d16291dc63f286c38a9e19d234cca1d1c2d19a60b686690dfe22f22e2ceed0cf60b9a2d7c08f05ce00ba2a4c8c708d646fc55b8f7907220e541fa869881671e9405944a58d8e1b0c01e43b98e0e578a174c43507961dc41f088f30cb90b2e3418e96857f4b0415f827b0ec2019a15fc1f911f222cc45088b1057e236496082e905960244049886b0ee64d4caad42cb857e07e447c8773059624cc0fc439d97b21e5c61a42cba58207e445882cb11b20ee4532839d00790ee646c8355077200f46318259242a1e7c1e483f725d10ee646c839d917e019a174c7ff11b233d42cb885717461f0c3cd8c6304ae1cf45fa84d105d2149401e919f00e2039c47742e98b5e1e02165c93503f109ee565886b11b221b429191d71cfa329a0fcc94b057e046c3ff92c105d224fc1ce81f900ce1dcc1fb84a7127e129456588d906aa300c6ee8a8d26a617e42a483b92716030426f851f082e0b2c11383890b8a09ea3c0ca8d0f362fd458241f9894a2b2c46c852323ae07e43c0439d927e250456588d9116e1bec1c6839d0a4639f4319439d80162f048618cf4871b1c1c382835507ee52ec318839c85d34b041aa838d05d11dce4a894c8871b236443690d7128e466c3b9803c85d30ba4960436191923f8a174c2e904b21afc17488d9128e21ac92888bf15490ba61aa88d907820fdc03342bf8ffe4b041aa89010e0621843fa82e904b2129490a82bf252a0fdc55242e98ffe1c0c48088610fea0d8446c91ab0d7e30fc01e8f3d0b6a15b444192f915d21e0417483ab071a03940334c7d8a36386428048418de221046964c5f943e371c8388c23869a269c0fe4b6f9a021d740a4894296531a0c2ee8d49143e48124a2c73d0e8a1ee457048298bba443489f43d58d9216ec1ea865c8c2f35c465243ad915222d4459810f19422dbc7fe439d8df60e7202bc7a506aa11cc46e83c507824cac1d681c311461bec3828945007a185c1c8849b1c52015c41494d888e7237438382571651015e1fa93bd21d6308c71483ad2626228c038883908e6015a3e4c7a704a21f22162ce75007a145c5bf82c4863f48b418f87609507075c34a86e494ef39d40bb45f18dfa17c20c0c7890301021e48480868007) (q (ReplayFast.packedGroup 6 0x43c9c844db83b6079468084d39e2e35a2204c60b0bae022c2cd8951166216c44048807051215141878e3714921a0457e859119ea03ec34881ef09a6232423384090cd21e0c794857689a716c459887351542396c246848f0c6a252219dc5d705121bc44a88b3115fa16c4403880919ea022c2e6859b0d0203ec30587ff0f6215142c8830f06ba292419d869103de242c20484350e6a2a8472d847f091e2abc269848d12922d1c31c838289a7242c2cd80930c161ffc32e8273279e252439488950bb627ac2de80dd241a150a204c6811192089c233866905b656642bb84e3019e176c306433b8d0216442a287b10b36024c03585dd13de0c9403b8337112a16f42a58543009a13dc04cc3f701310c962d88b312d2e10d439a8de7068e0d145508e5b15861aa42468a8911f214c42ab87e4863312344a4430f95822b3c3de408b8da6022a159c5d70a8a03ec67a822b0b61022e0458c3e84b30cec357406b80de01ac33e408b811609ec4ab85b10e1e15dc2a2868101f60e642eb822b0d2207bc12c8de7122e274421a9333088e470c59f82270fde242cacc838f081243da12cc0fb0bae16c411582590d561ab449285db15822aec52482b3167e16443e88afd0c061bec3cd8bf508690ace2ed860b0ffe0d743f7890b21ee05ac01e82fb05661ca463289eb05e646c421a80dd0c1a18d42718cc50b3909662d8892525222cfc1ae87ef121643dc0b5803d05660cc46328447154220f457e8259064908ae40485db0732182c3ff86a325222cfc1ae87ef094e10d4218844708c227ac4d4830f159a287c6ff865b0cb2052c3eb8e61144222c445480b50b8648cc0aa81db033e18e401e838305660c641fb96ab04550c3e187826688631a8c6908431122d129e351845d1bce3484218c6991575022e045827b92ae33d20e9c01d0e0a148468084e08117255c045418f8c56136c293408b81f6237c34085d70ffe16c44048807086207bc0c7803d05f225441448b3115fa16441ae87ef03a6043c5a4838304f6129c31485030dba022a25bc5f300921042253c03d1166340415e91f3199231942f9853e81171bc417d88071012151430587ff094e022c18e88ea81175a5c37885dd100e202425b8d690992022c49444c990121a9c35480810e5227744f590f308c2019406c81cf15862b144c68a890cae1f9225bc5dd14f223b43538dfe894f182c3c187b10eae167447686a7164909ee37882fb11be1514305823304a60c841898d010dba18a444a85030f061d5c9b386a711d9074e46f83c904a63d4a0c7c7ff01f610c40f785b10d02175c047811704f6063c33e859312a20a242d888df0bae2cc457e859106ba1fbc1e483c30466074c48b8ac11c6e52346b487830a06026c31941d38e1e111c22e87351e0a4ccc1fa8b650e89063e0cf86810c1605cc0e9818f13d607243f784a7167e2cc4468969684f703ec08b819f011e1ffc2d886810bae182c25b817303a6063c4f581c908fe1fbc13d8b3f166211344688e5a896f1e6c37d843103de16c438786810cfa164c5ad874111422294464933304020b9c29f8ffd18ca0e0c2ff8b3e88631a04037806b1bb619f47fe83831a6e300c598806f0b62183c2a285d7007a0bec17c828915fa1bc42c8835d0fde0acc485843d088e0bcc8d881f31cb6245c21a848f1582036c1f18949149227dc71b83771136169c3ab8d450c190be637d879b15210a6e46e8e7b2a021f0a0f7c6910d2a01c20dbc54b0b7a471a09ec5d9112e17842ef86750a9e1f9487981e3170503ee5d185bb01f62b240db8c03084a175c59885450e1e04f40d2cb050b6104f621a83410c162024403873505ba13f402189f71fea2be406e896081f706dc60184250bae2cc407d85450b76182c3ff835713e233d42d888c90b2e04f434086910d2a46c4038822706c20e541c7828915fa033c1e58e5b05f2118444d89eb096e38fa09ec7ff01f606dc4f88cf51192300c2d88357084a175c598890b0a8a16ec305813d0bb2176c2bb86b1034a19e433a828915fa45fc5678acd1c6e352403289eb1046076c3a3816d0f062d7a09ec7ff01f606dc4f8859719ea23241ab890b03de04f4067839506b2089c26485c483df175c3ff80fb036e27c42d888090b2e33d44648c0306ae1094598890b082615142dd860b088e46c42e9829b086239ec3b9859903de0a2457e85f50aca3e6472d816d06961a34222867913d63584221c9d505f60aba218cc03084a2cc42eb84f70b1213d4218816d043e17cc61b836104661e0c1448afd1c7110c61ab890b1806111404b861b116e17d46b0821f29850a6e8d885d31192300c598890b055610c40f78589012e186c45b85f50d6e1acc10f81f524bd07be2eb8e7b0b320a2457e854f0de20a6c8bf413d8ffe03ec0db89f10b62165c67a88c9180610942eb8b31121615142dd860b03de1a342af84430556134c73d877305122bf42fa86f11f3245fc01a8acd098a2a1409e87e50a9e025a269c5d71806110c1ab84251216134c09e867b1cc23e3c6b08bd0827b23241ab890b086e05940b6816b0e02087c1ac838b1e0e0adc92f838f027a01c42e386b30dc9134e6018b31121616ec30584c50dfe135426984d1006a48cc04b8f9916ce05ac144879b050d110e464835718061094598890b0b76182c21e802f08863e3c4ef816d098a) (ReplayFast.packedGroup 6 0x2a0c20841bd917622cc2fa80cb1cf244fa09dc8b72466086421a85f517321512037c7ff01f6254459888bb115a229445b803f0512175c09d806e831b0c5419186d682771a8401e81c7038a0f0c1e4823326ce1e0c39f828116c901be01f80fb12a22cc457e85d7117622cc45682890de2022c30587ff12ae16c44048807026e00f443c813b031a1e0c44787b10f66167432e806f167e06fc21a8273037a509c22283c902d608cc1d4894e837b22cc0de41bf915a22fc47041bd85ce105c0de81f504f106f645d88ad208e1b920c6c5b112a22cc445d88b3115a229445b85d70de21cfc17381bd167e16bca1382f3081206320dec8a5116e39fc0378acd0b3a02dc2ea843515ca225491983368277254459888b708fe1fbc4958b3f159a01bc05b859d086a17543d8923317ea45ea09bc9570b62254459882890de204dc24d831506462cfc037859d0baa2c0a09bc9570b62254459882890de2182c09d859d00de2cfc05d85770a1206f43c181370ead06f64ab88bb116622b445288b70e7e06fc18e8321037a31920dfc8a5116e1cf426a8957037e174c27c41bf914a22dc39f88bb116622b444a8ae506660c441898baf037b11141e0837f21f904ee45d88ad114a22dc2ea87b10e7a13540de889506220c4c1e483c1018e12dc087813b238d06f645d88ad063a0c841e483c1018e12dc087813b036d04de53e8e3715a246041878544817722ec4568d01057a59841299051021e12da037c8b7089a39fc5678acd1c6e352405b84352466197431385770bde44fc2a2403f8bae255c67a85b10df61e6c15980bb17ea087439a803f0bb217d468085450aee1a0c2188c3e807f255c67a82b30176088c32e86fb0f362fd421a83e105da01bc3ff80fb064a023c1738091040200fc2d8808b026e11440de81bf1142319433a81c10a8906fe048879b0df639ec2688d370a4a17544a881bf112906f6047879b0df616c435f86d708ee06fc73d413792ae33d415986fb0f361ffc07d8325011e02442d888dd0f86215c5988545037a39d409b86b6837b1ffc07d808b12ae33d43cd82b30df60c9405d8bf5044623743e185b1007e023c1738477012239ec6db85450cba10d41f08201037a319433a81c1a3f62cfa0dec7ff01f6022c4ab8cf50f360acc37d832501762fd411188dd0f86215c2d8803f011e0b9c23b80911cf636dc598865d086a0f8410085d7037a2cfc34f84851a26186c4f9814b141254ba098c9ad02ce1a7a05dc7ff12ae33d407d85b1007e1bec3cd82b3064a023c173829b10ae11dc73d83611662237404581c1117608ac3ba9047017604c4372443b8d7a1b92115c5450ffe03ec4ab8cf50df61e6c1598325012216c446e877d1c32026c09b85f483831ffc07d895719ea1bec3cd82b3064a02442d8803f011e0b9c14d885708ee39ec6db8b3111ba022c2eb81bf19361df470c8b4d1bba06f434f86b70c36057c8c189ac837b1514048890b093a1a0c21d822b038206f43198576837f02446db88dd0eea13440b088bd037e1274293843a837f1a7c35b861b02be49cc0df83c888ef215c598883d01221c3c450933318ca12d21b0c7ff01f6255c67a82b3110a0a6e37d879b064a023c04888dd2316333419b8b4d112a23242ea85d31cf60a6c91a8d36864b436c8c58c63007a17348be88948567255c67a879b01f61ffc3a082b305f204bc03783248567255c67a87ff1fc622842d883610e6a10d43cd874101f623740488db708ee46ac66687c305d22cc412b85330566225459f8327090a02dc50a84ba88ef1ffc4ab8cf51fc6229c4508361086a00fc2d880fb11ba20f442b84e10eea11dc59f849d087e149e0de83c888ef11dc59844e192ae215c598883d0ffe33d43cd8741012236dc1b084351fc616c407d8e19056612d659f8477816e2902159c08f0122255c2a288a7114a228401f85b1011603ec25a849d128e19d409bc2b30aed00fe4ab8cf50f3616c404580fb0ffe151401f83611fc61d0423b891911422294453811b166204bc048808f093a138405d8e19128e04dc2bb82b302d502ee46e85330eea02ec1e444e18f361bec46e918b0f864f3c2998894825f1e6c37d88dd21b61f0c6318d9f217500fe4ab8cf50df603ec46e808b0ffe0bcc01f812f09c2436c192918b199a39ec4648b4c89c31ffc07d895719ea022c01f812f0aee0bcc2a285b10122023c173818d06d2377410f82bf0bea2cc4159c68305650636048847708fa0d740c6412f85e61e6c37d8b931b8a0be404786bd05ce04bc73d88a7119211dc23e818d8fde4762097c11711ba04bc27c92351a9d04bea6c891909ea1fbc61b8278807f22cc01f8d3705f100fe4508e7b05e61e6c37d88dd064a02446db803f126213d4268829b00e2326c3be8857031a2d348d8869f0d6e186a01fc2f3114239ec19288b511661e6c37d803f0baa467c0978071032623bc10f8e19126611cc29b84110176050201fc091116a237472f84f9007e536448c87ef08130dfc1e143258f361bec46e90db23161f0c6318d9f2a02147c765408b92ae022c2e680fb0ffe33d4192833b8126024446e88590f364d4c3e18a7f112a147c19b82ed1bae1d02192c5d701f6022c4a8828916622bf4370833b0b3a1bc42d888071012166c04986810c16151418784090bba27bc19286350aee190c1c18a7707ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153214dc04b0f7217247a38f8b1e390a0645287e90be909ee2b787f284e31bec6e2423b80e2059433c423783de17d4117c56f04571acc33a41db8ad219d20e3c165012d07061b483e90c79040637d8c9b0f42540439e40fb8c6a15da058c8df095a329a000c0010b2d01be46f921500dd022e46f862f079218ac5f58d0080df4efc1e1403f844a0fd4a9d400591be1ee44998d010c5e2d247758114800315144a8803f16622bf43ff80fb011601bc13d89570002175c2d88809000a3ff41c188df100e0a2405881011c6e071c269860b04562a241cc81db089a121473f895d15aa10d44b981c10a06399c919865d07da2564474422b95862b4448f892a83b72cfc48586750a9e1bc430581db0fca27744ec830503c61a3c4e38081048611841f68958838f175c07d808b007e0a24037827b0ffe255c2d8800111be20240028ffd07062cc457e80b1020238dc4fb86f10c16071c5668ad51a922a144b9806513d6275478b8d6903b607060e08e1083b72cfc879890b0ee1070622684850382076c32e407f80fe1bc42d385a31c2235a43f290f303c61134242824303b70fb413784ba838f166c46f870f0bae1bc473f892b125208e459f847f0b4e1e0c1ae890b1ad219d41198db707921d045a48201117a1f1c9994101900e2024378860b150e2b04567830f00ca39fc49589290b3601fc2d189eb167e21c43f289d512160aac87982af0cf231946b481db03d2111c53c816d13ea1bfc6f28ccb086902c67fe838301623ff41c188df1a6e18a401e851712e902c62d88b310d065a5c46f880710121bc430582fb01621a9c26488ed09a502c62d886830bba2cc446f83990c163bdc7d88aa1159e2b3422e8e37143e196485c84db0b8500164ab85b105120e642eb860b0d421aec73a86b116622bf477b8acf159a38dc6a48a1f0a8a234c2ee86831732164485c86590936170c6ff81e506220c74a4687830dad00062a28951166215dc07d803f04f6255c2d880050d42175c40388090e1e0a243058afd05363bdc5668d490c6a01942af80011486167432e87991c22140c8298aa4800315dc14486350b3a1ec42ea870f0732182c11580b10a0618e400040b1967e099477b8acf0c6a16745668d4900ca27dc2ed8fb1100e202438783990c16150c2a584f7009a048c000850b013210d439a83e1068a258c1a3898106f9000677b8acd1a9201944f5899d159e293c31a85db1f62187c00080b1091e0402002c03f0bae03ec045806f04f6255c144839912a22cc457e81c70a8a197459885770b62201c40482890de2182c14d8005015b189c2ce40058b622cc432e822b167e15dc40388090e1e0a24378860b0ffe14bc2ea87b1015a140c285850d0a860c3c27184f314921f2c117917f159a3524032855f133600143ce8347014e10d499987011aa500162ed81db000a0d1409b8683251508be59f8b310b62201c404860b091a123c48f8729157627ac6998271161a076c09b40ad8c160a242d88809100e15dc598829b0bb61bc46b4823b046e08bc18787cb0002123c0568280845f2cc430585b11012201c14d8d69046e176c355822f1f6202c41408000853729f471b8ad123020c3a140cb31091e12342ed85b110121bc4305827113d62654394876b08ba46043558553159a07cc30289e884e32cc42478b3f0b621a3423080651a422a84561890b0d562a2433a88f9125d02b62ed88071012001c05880ad045e0c3c3948a49144e27ac277868d0c1908be8c086ab08050006403880922fe4ec45678acd15aa292471b8d4912e635a4032826f04e208dc4f591790976265448880ad00021832115c57705121bc4305844d090a39fc5678acd15aa38dc6a489730a8a1f2c0328351069e27ac3b590ab0a1635a413782710975071e59885770b62182c3ff81c50a8a176c0e38b3f0b2212140e0868d1f32142c4f58351069e1daa0e3c7b30aee01dc39a8d31121619d40e3893316be04da0e3c90b0cf205ac33a835d113e071c09b856b0fde58520e3c89f11460d74124821903fe10dc11741c5837e15da0e0c7b30e1e39fc5678acd1c6e02dc6b48435266608cc87785ed1b5224cc34b41bf8b3a04ee31a8544826f242c0b6867880df255c67a85d70ffe255c2d88807101200fc07d895116622bf409d813700dd04ee3ff808b01f625442eb89570b62201c404803f16622bf445288b70512173409d81bf0e7e1d1443f87b10b3a166c04986f10c161514aa9830f1c6e1d5c79485030aee39d42e041bf8ffe03ec045803f0bae255c2d88809100e04ec04988b312a22cc457e85d905120b9c0df85f51a0215143418577094e164469086a3161a10d42238acd1dda287c72a41bf8402254459881db0432087c32e84350e6a0f842a2859b0de2182c18789f71c6e0df43e3875712c60e0c28585050aee16740878e1e827717342cd809312a2255c2d88b3115fa175c45288b70512182c3c1873f0e7a080417384d50276031c3ea8933043e0cdc32e8435112a1e3c2df859d233e1514038830f13ee1f1c8e983828277229445b87830e7e024c4a88b31117622b4144813b01362d940f68577050248cc2fa83c3086a15140dec47f207504ee45288b70f061cf426a873f0b9a254459888bb115a0f241e2847f094224ac5668d49027619743c7859d233e387c2a281bd0bf21f5410f86b300e2) (ReplayFast.packedGroup 6 0x20f40438c7b0dd204d446f8205170a393c2f78603097a18b42b88105022a231c6e942058dd2239c5548d331256212c55a8973155629b46238b13121e26443b485dd144a3e8c1af8a2117e60cfc1a888c70f461394993872323ce0804408857b08e254ac590413598422c4c605833d0692126414940878a361c0c46d904b1b86340470d8c0a80df21cc01488fb0c4e0c8c09a88e7010e2aa42cd86a71a663a7c4968d93136220f423f968318f614041c582f506ba10440374135848a07645694087810e311c014887306461774638860f0c4e14bc4738e9f15562ac455486a10d5229b453e8d33125611fc98c9683091a0bd41ae875f17e6271c518820518f61ba46be8ba51442131c5018134840b146c82582851c363402043cc71188e2c4c43980290c4e20f425588e7040a2aac5588aa914da25c4699865707a231ec590831b17b2021c1fb8bf3041a25fa191c6bf10420c8a1e8c627005221cc41e84ab18e21f3c3a483d1071618f45f98bd9041a3ffa255c783048a11d628d89c2840b302cb41883d18e2311c439802911ce2ac45548ab514fa34cc66189730cae11d463d884b01021ca44f389b90956191426e81d100b2081226ec4c11c5e12f2255cb9b047a03cc6bd92db0a061a84315447590e600a43e7874907a218f41e98bf28527233c5104243852613020f2c5690b3104d60f282428053189c0148873026a165a236c5ef209504d609a8c8e8717146c23a4135871631c4236813488eb198473a8406826b2fcc610813507ca4d021c5cc71071611b61228ad3080a2c821c5cc47184204d473f8ea5159e302c4b7864516f20ade5de829917b104d664186eb0daa0adc567896f16f2239c09a8bd8856f1b5428d883d18423dac350904b1ff2101c2ec8d0101e62f6470d83ef1832302a09ac3cb16aa0fc41538bbc8053323c313887311fe04d415b838b0002311c5f983e5000209144738aa91a662ac453e8aab0daa37a46388c7b00520e94752892b040e38041328239091e2cba1c5c62711fe21cc09a82b710ba1b54122859718e22fcc63d8ea507ca508c605823306ba2d5c59042b783b22b4c42e8001188e2fccaa68f95155600a64fa8a6d15a6320c6388bd9100a1bac106820706f21c8c4b580dd0051076628d8407172e1eb435e8e750506372433083652d0e045418e8d27088904d62358357118e189c43988ff0b2e04d43ff906313e2076436982b7048a1b546808ea51816237c042862909ba1c3209acc7119061bac2cb88730c4e04d4122886f0daa31ec7528c0b05ea11fc24d849d0e5a4ec473a803d0a9e140c2e485c085eb0d5c2a441358c4e21cc09a81d988d60d5c463906313e21b4c15b8d01209504d6638859710e6189c25581d908da04d46dc8bd883b312ac46d851b08d60d5c47f85c505ea16bc03881d91642165430181d30032032c9f0413588d60d5c46388ff22460e3c1c5813507ee3fe435092da88db11ac1ab88c711fe448c1c7840107150b861ab846b20c60b8422d432391f61a4c2f786030d7e1ac433c85070ae211b415d816b007a05b41b2843d06463e1210dcd01118e248c34d869d043647da1f3c8db09361fbc43185231a161b421e8c8db0e0623ec463835708d60f9c23a83d11a020b0c6ac46e187b23a8a1f3c8fb118e11ac1f345d391be23ec2f786030ae2174a35fc69b11f61ac42f786030cf215a40b28070850b237c432886300de00f41428411022e37b2357c76300791a6635b803c8d2f1904618466582c619e21e8c8c708ea0f446808f8f0586312231ccbcb06362ff21e1c6fd103223141d486930c720f0c2b4934e8caf23ec0cf8b850d621a4c2f786030cf2141c2b48165007a4d3c40f8a9b023a01c231eca99109918e647e8693124518be37d87a114fe3da41918a3a8c4f2bb42cb46038d621a4c2ffc5ef0ce90ade47f89230d361a7415b45498ec215222f9c0350ebd154e2a989f0838b556c0e2413b827615da1c5c38b1ef243c209bc5f5026d177e50593648ba705844ff45c7868a27122e1c15125d916fe281830c8b27048c208427da0b609f445e43b991b657e4316852107723b12269c4d302d6440a2bccbe90d462a3a2b5ce9517c915961f88a9c8aa705946a8452781e607540a04525991e121461043a5874a323a286d65518410f168a48c3a862b025c7ee8678856f23fc15b8881005e0062124c58d0af108ae2b5822a813b0d5410b8249013a0f1414f81c3062a12ba243c48719e114264738aab156229b453e871f0eae31b2283c56f0ce9141600e893b1a1201b42b944f98f6633f2270c8c90bcd108e48385690ff50ab65058fc90d0e17ac32886730f3a0ab421144d58d063e92269c165099224ec0b644c9920e15c438487f2892f125c4258241166d0d862f78360896f1c1c74c44b5816e4aca160c905058221a43fa44a78e8e1d643ab82410a0d11de46190ad0f3910de55391911a020bca218c6fb050219d433c955302d61d0439e8219113e469409b44098432092c1b143e99cea0fa2201c6a10d4615dc1f4cd010506236c01643c3921259348da803d0bea1adc33a43a9921215bc33291b5046d09ee381886304f50d8649d830511561c240164305920e1fcc077856900e10bce73a901c81fb03f476942ed91b60ed46d0862c85cf1ae429186d12bf2092c68042bd9b420ed2159c04b0f72)) (q (ReplayFast.packedGroup 6 0x35321bcc793041a11645558a6d1a9227d410390df00c645641bc866f12d61bb22ccc8db109e1e9c27884b707d116264838edc8b032374483884f0e061e947b990950a2a095c0b085f523390f4e003803b0a9219041e988db016630e461789fd00161bac70e8bcb0f4e0dec1da8bfd1b420d042bdc4d50ac50f4e00386372ab656346168c5118ba3fdc4008e1d179e32ec5608abb1c7634cc2a9881d06822afc1e9848b09aa26422b1c6b10bde18b22a9c3fb054d152601d86370c822fa45f280b396021e9405990db04a900ee4a8803a86c71e44614403b800e00ec1c1854506c616ec21a85b11662182c06d804280772a9496685490aa6001c6258c410052002c70e8bcd007623822a4caa50a92154e0f088e083a715c40e945498c3a4b3455288db04d2002c47086450a362f6c5dd809506821bac26a4269800e09a2236c6b108d90d8e5528b9311c108c6427870321d62e2c0778d010462095c1b14539800e31d40058cba8957229425545258bde3ff228ec451038d143e18f8b652459141e2f784a509b51406340867889b7141c33c816b007911d63d68474898f306c60a8deb182512ae69b8b7f007911c635c92de88df4cfc6238b210c82101461a446b8bba3cd220bc6a318550f762c4857287a3267c3b4810317210f0e384850327c10efe41a8cb314410eee2c093ff003a15ca1d6c5ed044a105c06043a586aa0fd488b40079296001a1c8c9a302050e264278388844f310c5ff822707ba198c5e6438b84660e2646d8ccc86cf18ec57f433f8a3a00f219ec4251255001e4ab800686470d0c22490b31be10bd6af58c1d17de238c495830300650b9e4fa93cb144107c61f781f085c3314c5dc82d5967229da15bc76107ee0eb2151c63718a21e1462942858f0a4ec2113cc1517ce4f9c24282fd1125086e18181748327310460a8c3d179a1e4c8c74119879615947ca863102160efa05cc8450fcd028e6998cc301360cbc6af8b851c024f741d0875f047e1d543a8874f1742158a04dcd3319862e1489d88e2810731045bc8791179a30a401dc40700760e2a03ad2d317d900a662286eb1881006e6348c50803305ac35b8678800f165c43980290c4e243c00380190036020c36c88fb0dfa398c462807511be026c7548d0104362b2c3b940838036001c0418e6280eb1e7c141816100e9020e00d88730032001c3138029118a0d5403a808281371b0426b882d09ee1dca041cc8f18422f6463d86d51cfe0fbc69a873080eb1e7c47a813c8037006400388730052231431387b90172006c47d88190dfa174c7a48005044e413c28985171d8615ca00dc62f003501be35881768037323c623852500dd0066003801b1cc6006c0038627005221cc00c86fd103223ec46287b91266089c7a4873d1d8624841c484f30efe064c671806980962b5a00dc627005221cc00380190036020c3c187b907aa239c5548cc30e5d006e37e881911f641343cf851b11b601d44318f490506025427b8573209d0066003857d10e600a4313801900d2006c6478c4700df2fcc36a892b159a320c6108c7b0de20bf42ee8fa280d315f464786d50a7224aa00dc6270052198c5904019a09a1e7c28d86fb11b61df407583bb1a02026c0488e1f023220bc6a8869b03ae2e7a003c8730052231431388ff000e206437e828505c201a45318019173a52cc042875d10ed006615b83c31032006479189430d361a746808f31115e0b5200cc6fd269e11bc27b87bb00323d92003c02901460a8c003801b1f29001e1518029118a21cc31388ff01460d7409e8007191e1b541ae88df19062f6463d878d0e622ac45548a7d1a660e94708892b0466140c23f806f0029001e1518029118a21cc31388ff014607641ae813d0a5e323c1b488df0732104c36a860f1906311c5ec8c7b0bba1e343988e9f15562ac435086a70d5241c453e84db108638440408715131e28cc003850e854721cc0518b2105270d747df849b14ed076646f85ef0d6202145a4862c827b1e7c28d8e19212d028e31388730052076409e8ac901460f5209ec13d191d089e462892316321cfa09ec1d90daa089c47f841310e62c4c6418c472d06302c63d8bf30de224ac1a08acf159a2b5471f89f713de2a144b990a90bba1a4c358813c83b323fc313887300521e7c03a828309ee0d949a781d8844f23fc3138873005211ac1ab81d90146323c36a8c0b17b231ec3c68ea481470d5c23588ff118a1ee4331822514ca3de455b8eed0cf63e3c6b080a3131200f415181c30c5614dc55c90f10e8107663cf851b0df6236c0ec8d1f1a3102e63dc836680370d7447f83cb118a11ac1498391071e1ce407485c5044e087c2d780b90036154a15bc6fd103223143dc8edb17190a4e23584e083cb173c27b81e480d31bf440c88fb118a40043fa869b128a01a4791428580521bf440c82e1118a189c3cf8cdd1e9213dc279934f171a0d94570845a805300a42cb420587c60f841c1831b0cb904d62b2831b1f29041635385a10cb102562f786b10c51021e28d809480df0d7446f810f1942387c1e491871a0100a6439802916aa0f941f783f1056e2fca014cc71191e189c0148873020a239c0378aa90a4a34cc6af8086820b1e0c1228ad30a361c0c1738ca30185021e6108c470c1e23ec3e788e715562aa455a8d33198625cc7b5892b0d42) (ReplayFast.packedGroup 6 0x29d469e837d01ae118c4b541b5800e0d141a385450c0a18242d8880d0e3a25ac2328d84835f001c21a82890dd216c40d789390e3d06be00384350a8a0a2437481af068216ec2d88001101a202c0da8735040e36c43914207800e175459882890dd216c43058201041a19743df831b0096414c1fd82a50372140c119859b0eb638dc4a941b5800e0d0c59f800112120d042dd889b0a8a16c455280470c1a29248b041af800e16c4303837306e2465c8b640dd87c60e0a05fc5350371027e34580be80db119434680dd22c5011e34086830d62149409940459c22382c8bf830b1111000e01d804718822734001804518862f9c470955b07ca001c625878515f6239c5558ab11552352405b896714fa34cc66190df182a311411c806d13162afc22c8bfe80db24240b982cd08ca3af435885ef1a9a134c2804003800e011c620803b188627345f385b3013e000c022c9511899000e003852f0f0a312c57d88e715562ac45548ab51a9227d42a08a7d1a6625cc86f8239008a226c036805f0cde262c52b8003036a1922001c63f00061792022c0070f0a312c4738aa91a662ac453e823915f62aac4b38c45016e30545108341068e2ffc0d788df008a001c625927d15f6081a0d7c0070f0a312c4738aab21ba2bec5588a7d155234cc93e8d4921be29342a089f5187a06bc6f38afb0fee299c0c18e27147a222418641afa1ba49f46a490df0a8202dc50f86a3059a42bc337898b119a1dac26581ae808b17bc04a8563181a0112103cd4921be150416682a6813f0f945f3406d88ca35340c18cec808f254404f806d008d07060b28ebd09a501b6003809f18ea31dc01d8c6d160e01b42ea81c10f064cd41038645176e012c829854d0a26374427f8595052a280416a8c0512be17f40214295800e31d46a480b70a722e6460d8909270e141a103c09f29fd07060038c75160e18dc6288645176e0f944738aab12de35240e0800718ea237c0878b990ac507063108c04826717bc35885d50dca26cc33c409f807601b404f87cd02de1a5cb5e955b15562ac455480b714fa34cc66188e10c822a5461d8d4900c6437c3e68a6d1b561ba411c898b157e2ff446f810f0526158c0e0813282df001cb5f409f80da00ec2ea816f02460ed43078361040e1e0c99a87850f26012c1708c8116160f442a68c0713ee138c91b809f0e321c4c2fe8294840f00ec036816f076a0d841f2837919021ba458f88e7155629b46a480b7040e20ac86f8063184e19bc4118a2106820d1c608896b052643e4391437987ca00ec4738aab15622aa44b78a6d1a9229f46998dab21be0de403a83d18c1e048c5ea82e10c42301a1b0c007192a31fc00386e90f0a2c6c30783e50246239c5558ab1155229b41038a7d1a66330c11c8361144217742f0883b0d6214946078abf07a10d8600386e904720d041b08c0f08b3043c46f8b850ac50ed603683e500760dd41da87852d950f4e0e5897316e10ed698d88e715562ac4554896f14da352453e8d331b56437c03a96ca86eb001c616436186820d8413285bf20a50d8600386e916362f749ec8adb12f905be036803b2dde09a40b787851a5505be2b288e715562ac4554896f14da352453e8d331b56437c3228bb900eb1ba411c854112a501b6971800717da2fe401d807517de4aec5fb8aeb00da2b245f088e7092e2aac5548d490a8234cc66183cf02de08c489f91dd05c60194153c4e90cdd08c65f08ac90baa183c5fc86b1150605a475e892b132220f424c83611b3505be0038d4914da2fdc03a816f17da002c52982038c0a1c7a036c00717de01d40b78bf917da2bac5fb88df079e043c2b1806d063604d4099c68311ce29645558ab1155220346a48a7d1a6608e45c28065131501b60038bf70d0601d40058139195500ee4a8800700da151421a825d0b6200ec10188db016608c42dd834102661e9c1da85991b420004556857a8267097405981330463001c2ce88db0b62182c1bd810f0cba158c3ca81078d06041a101c00700da2cc42a2843504ba16c401d85770bb618d42ce87a50baa080c2dd82310e06213c099804b20a6153428a842508f213fc81d85888463001c2d8860b155a1eba101c00700da15142bb86350b3a1e942ed8b310b621d242d988dd04061f3c381884f0b02318c34186a31b3e067c39a913f0b4a2aea101c00700da10d412e803b0aa6197410685450b62000455682030e6a24545608a6f13ee1c943048e268267197400385bb166216c430584250265080e1e582a707c21972036c951000e00ec2d9837515f62f9c6208c4b07ca01b40598c290f22239c55589f512ce02dc6228c150b3208c48d4923717fd01b6003837517ce0f946258c4d18822bec01d81230b66556c3d285d507a61c0c427820321d6012c8298bff0a9a145423c84ff09fa01b41198b351ee1080e0038c4b17ce2bec5e6879308b2080c555896f182a29b46a489f522b214142a4c62117fd14160038c4b21be213c3818afb11ba16046308f73059a141428a867308ba029c4cd80e11c4d0f4e0038c3d2ab6312c6208afb0052002c70e8bcd0aa62ffc22e848b0f5e1844a2e4375800e00ec1e9854907ca19041ba80b30b3230e46178af706f22f2a1bac0070c6e15241f283d3185a314462e8aff06f22f3c875881d00e60d0422e86210c0e17f41ba89ef0e26))) (q (q (ReplayFast.packedGroup 6 0x114404a88b11142145c289919f18aa15d434a861b13661b92301c0b7159a28041a1857d0c32301c6af913b157e2522228c5ef0d620b5446f8133012a18b4348869508a249cc194402d8bde1ac460a86090c8a22ac37f8701005a2eb213ed4150bde1ac43e789070c06239c13e8627016e2854566863b16b20bd231dc06b0f1a2f1c5e68ffd1ff5189e60e81f1179109f648380030dfa1f3ca0a85ef0d62183c30480b714022854566827d0afa18646038abf05e9186605b8acd142a124c308cb59132109f62ea87b110264e1c37e88df0956001469b910304f918262ea8c15086619148cf8bad15063152301caab12de35244fa85cf016e59ec69280470c422fea2f2c8df120e17bc358822f0cea04a42b88633022e179408a45fd90261bf46c790648bf71e343c58bca832320cc0c8888a8bcb440c7c245e193d619bc34389128bb32374485816b16d600742c545d3964e2b847f044ff827e13fa2e7c373016e30522e4cbf12dc225ea2e2c06b17f916fe44286e48b6724240778b68896b00640e086af045f241c117406b816e280425a874f2475001e003806a8263001c0984235800e08d22d8c0070d3d1696003867c8b43001c5bd4139800e04e208dc0070235066e003819a8b23001c5bb435b800e0d6a039c00700e516260038618827f001c09f4581800e16422acc0070ab115ee0038efc8a7f001c7954539800e2842296c00729051446003872a8a0f001c3f64505800e4592280c0070a7d13fe00387c489e3001c4e544eb800e53ba269c0072ad1130e00394c88967001c259447d800e562a232c00729b1118e003867e872f001c1cb4459800e43ea20ac0071bb50f4e0038b1a87a3001c4ad43bd800e321a1dac007181d0df60038bf686f3001c5e04373800e312a1b8c00718fd0dbe0038c9486db001c61c436b800e316a1b0c00708f90ce60038838865b001c63a432b800e2f72191c00718490c2e77b9367159a43ccb6f42fd901a345202ccd491bce32ec2c28aa9156a34cc4b99181147a38043b48729144a26e440780591c9618fc0e842df92d204ac9ed420d800e562c8bf820c85a31e144738aa91a662ac453e8e71155615043748a6d1a920af455a897305a2393c24780a516a21372168c7850dd208e47388d0d010211844f384151a990af6406891505be1c82154c78511ce2aa46998ab114fa2aac15484570a590aa66a484550f0a1ba411c85411316200c8c242a791ce2aa469984e90cde0a56230852c84cf001ca69420f868634fa0abc8db120e1c0c128808502ae1b44895803d0936499a106c007184a562c191420991b60af42b141b19a66122c6d7892b1abe06c430a87e682af0d740b581170d8e127482381c880bb001c58d8c252b160d0c22482fd1cfe3dac6af815700662d6425e83030f522784196805900ba42a481b82d08033242c00c420789160aa20dec703109e1fd43d285d5112a0c5c95341b58f4e0a0c46d884f1fb613c425b93bb1cea06be95c862c81c30164104832b1f7a0df4261834703a2266407040d7970a099c468897680eb17543d288f680770614390821505be1fda001c0030b2e000c623800318e2000c01d824500ea300c96083e511ce2aac6a48b99017d01d61228bf307ca239c5558ab1155225bc5368a7d1a6636ac05f8d4921be323c03a8c7a817f001c646403b800600ec05f80d715a627e4083cb21080a4cfa06bc3e511ce2aac6a4863718ae2bb45cc846c817f001c0018c8c8077000c5f94011800e539a001c0070076000c12e84350a8a0a240088ac9017e16741eb87870c6a15dc10283bc817f001c0088ac90006097401d82890dd2151421a85b10c16175405f873507c20f8c32e83830f7e0b544a8804b20a61f2c0dc8b310a9a2834560859b1f1614442da88291432437c6f38cbb1ba2186c2eb868b0ffe052c269891f0ecd02fe2ea801115920f2c001825d00760a243748545086a0d0c1b6836b167e0f841f1865d07061efc149804b20a606e42a681b70a2216d427186c509fe165406d8951166202fc06b40db800e16c4817872481af001c12e82890dd216c41de8723121246d45388237158644fa008c951000e000c12e803b05121ba42a284350b62182c008859d07ae23843c386350aee035c1de83410b76237c18d810f0ac6041c32e40118076000c12e82890dd2151400880d7800e10d42d8873500620ddc8b189f30bf627b2018c6070bfa28b2008c0070076000c2a2843504ba16c430583470062035c27284eb0c121c5c38d8735122a35fc00840d7800e000c01d828904ba00c43c4865d0f0610d41a085bb06862cfc44d85d5166216c405f80d70526012c82983fb037215340db8f8b0a221b146e88735122a281c37283d3158d035e0038545086a16c4552838301b61cd448a8ac114921834341890b008d02fe00382890f1219743c183410b760d0c59f85d50a8a16c43ff80010e32242405f831b0096414c1fd8577037206dc28885b5154e1b143f994bb046e06f45c440bf800e0d042dd889b0a8a16c45528383008e036c3e389fb0c1900c60038435068e0d142ea852f0a8a16c430581af09c613943b58a51036a00c4091864b0c1e0ce432e87bf017d00c60038289036a182c2a284e50b8e27943028609068e16c41c180d7041a083c1b7803112362b1c0e789730601035e1a383451a1e) (ReplayFast.packedGroup 6 0xf1202cc01500b24afc001879b0df611b4016856a80b301641ba8059002a000ca0a8aa52ab6048c3cd85d500c6204c483827b037a2ecc49f8335007a07bc35b8cea80c7596c05b8a15159a56342428033097a39fc4238d5f064e05d441e91cb27f1016600a80030df61e6c023402d8bde236c01640478bde11b446d88e1005b03ac6d08562802b000c0168413121600540d2860b086a2cc41448545008e15dc2ed81eb0b760d7402485d700022bf43788cbb15822b0c55d87cb151234cc1a2866b147a460449588f9055611fc167843d088a05941b0404986ba242c37e881303820ea432b87ef007a43dc7b281ef0bea0062023c015034a1cd41448b31086a00b448580030c1e1ac42f7845b0bae000457e86f1197601145618a15159a2a245ac892b12521f742468602808b352454289130fba1a043614015805a00546408c4d26362fe400186b10bde01145008aab0c82239c32281f118761e0c5e18bdf0baa149454190530096304441985170b5a01c419a8223112a232c119832124a2442c179816b08fe1162022c5ef0d620dbc5fc890b1a92379c34086790382322402280472d2101164fa8bf9182215641a0860120e100560228be7257601141be8bef17ce00b448580030d6217bc22d92c917e2005447386410c8a07c43c18be517522f142ea85251506414c02582b302d220cc28b85130b5a36dc13e836500e20ca4223822302d6139c01e40158de217bc358860f06fa2bac5558ab1155235245428a7d1a660194700892b125237dc23f8169091e0d7446f8ffd129200542d185a70fba1f946b4855f03c62cb2022c00300b20124b6b8375008a018c31d8aa502fe556a031c45d15562ac45548ab512de35245428a7d1a6625cc1b380631976379c7008b590c421614ac6883f1e663bdc0ca855f13d60c3c34786e30f1a271c4ea89e7137a01fc0e88300808b2bec61e8c45008a07c45528bcd2ab205fe2ea87b10372414c02586b30b7a16b4541893500e1011622e8aab15622aa455a8d4913ea29f469989731976379c79991811c0228f42c280810fee279c0c1817f06ee0c041a283470f1a0112024c0030e1e0124621837116161ac43228bb90a4a557c60382dd008627dc3039167040d012602c804906e613ac1de816f0d62000c2ea87b103b219140f8837906561494541804b027e0ed42d6834100e2182471f41d98d622aa46998df7076a149413440498bde1ac402c802d0006076402486411866238422e86f11ffa541c5fe8acd06820b9a024c003005a01640ec86b10c1e242c2ea87b1043a239c322878d08ba0a340998bbb174e1a0434a81ef107e09f40f98833066a088c23f848b091a123c4a488950e822eac2cd91bd24a221e418e84f306ba237c1e4804902290a3622e87b10baa17bc358890b0a4a2a0c26d883f04fa122c1468bc689b72c3c6048043068223c4018428da0a6012c15985170a2616b46db80710652088c0b5816d007a1c044f1421d800600b402c81d90c1e242c2098aab1a9208740238de6843b2aac6a48063156a25cc5548d33156229f454289f512de10b422e8cbb1c022d645a989911292172449385a30b4e1bc479989eb051a1f920ecc60f27ce5204622845d03b230a43c588e71d3e2ac45548ab514fa34cc4b987ab1c022d644a441d98bde1ac448585d504fa122c5ff88df0a4a34dc0ec80950ac604cc4518b7f0a2607bc08a821d23e509f613e8e5a80b300b4001845b2dae000c016845b06ea556c38787cf10260ea402c890b0dfa195c30c84db0c75016661e805903e22a94aac81b91799195e42a913889b7204c1d4803d0d6e136a31dc8e70c6e1e345e7461990260ea40dc8aa489b707044858aab12de35241b3897b1bce11fc3408f650bea136a0dcc5d50371016602c8aaa88b7204c0e086fd12161ac42f7867906521a04348869503de15c418282bb06ca20f4881942708b61114316844708fe127444f8e5b18aa13fa016c003005a3204626836f16622fe461380b714022aac3208c3b0baa1ec4158863703e231745ef86b10a4a012c5418c110b5a01c4751860984460cd41198b40805b00b421a805d8512151402e8b3e8c07168c4a445fd8d02179202ec1a5016e2b3450a84530686182c036895d090a39fc5ac84bd1abe212c5b9402d805a0174aad4451816e596a02ec02d000617543d8805d046300441b9405da57e5054001965b016e28545668aa5090a3dac73f84bb0d4220f41938a83278100b602e802d04624b1218dd1e722fe2692118c05d005a50542f786b10c1e08c454a80b7159a0ecc4708ffd0c0508c602e802d282a17bc358800304622a5405b8aab11ce18ec4284231920e183c3d985fd086602dc56688e1063615f430c8603084101762f786b106fa0dcc02e82650c8a13fc7fe8378805b17543589415005a2f9c5f78be3090a08c49648bf12d2e09f670982738d024472118cbe3120e09cc5e2878d03e23a5c5548681008e34cc6618133092608c2139c00310261bf43d885d50bde1ac49c386451752414c1598a830a2e13dc62a889f05e500b6a0a85ef0d62183c13e802d08a2239c31380b70c7628545668c7917aa57ac139861088a32aac5588aa91a9227d42e780b7157a29f469980631a4a30745e48c1f1c021e340ca402d84fa50542ea86b10c1e000c01680b7159a0ecc30182d511be)) (q (ReplayFast.packedGroup 6 0xc0198681002a009c640836f17f2309c0888c4d08a641cc41482010de205ac644402780061ec40198015004e0f4c1be837106460dcc1a185dd08fa112403684bd097619140e5832706f201ac3c6832b20a6012c28b85130b5a00f42d2819900d2091c10c8b4080d717741a188e719da2aac55480d51f4620d469986f50f462232013c0330d0200540138bef17c62f9c2ee94152cf63534b4b8ac10f1a1d2c4f78bc50c8a366c16a8ba8804f183c001852f00d60d0c05b84531cd241cc8b18acd15822aec5628201004e28240b583b30d5201e4353817f188631e4af588292d2e1f6c107417f816e2b34249817f0ebd01e6091864500f105fe51c89a108a60d0c83c8649130a20a437a847682d71ec42ea86fd1026440c39f889511422dfc18b803c80d70124a5f4033802a00cc03592bd20d2099cb3680b702f22aac56688e7029b3dac3c5841680d700cc00a80030e1e01ac5758bf906fa2fbc5f18be50f16121409dc8e71d2e2aac5548ab5014a1a1c07fcd491a6625cc18d913080d700cc0358c8106de309c61d80b70f164d72035c033002a01ac1e98371064611f41b683430f16239c5558aa9141634cc28385c3218a124c7b5865502a60efc3af406b80662a5405b88e115562b3447388510f1601640ac8e7e80b302dc55588e70f161e3403586388067016495f8059002a54f4552812300061ec42ea80c900660c8a064c00308a2596ca0a8a1500c612148bc8813220645d202cc5d5002a01645fc837d17c62f9ca0a8683090a4a440c68a1a80b3005402c82b1000652fc1a18033282a02dc6a18aab11ce01e434188290e965a5a03cc0b7142a0d0c57d8bb1090a0b7a02cc01500b232041b78c2702223134a0a80b70d0620a474b8a010e9a1e3441b8bdf05aa304202cc003002a01241a18033282a02dc02c8acd0dce1bf441493e7112500ce1a187b10baa0dc423e8373089217740368033097a0c9c0e586e50d423ec41de881322061b5a036ca17142625bc4f78d3311ce1d2c73f4059802a000c0249415016e2b3402c86a11ed501663d885d50dca072c0eb883300b2237c7fe84cd114a1f548cf807080b302dc50a857d097901261918c1d15e63054a0a86830bba35340f5878d17f60b545e440158006005437d879b00b206943058435166201b4485807f030605342bb838301221adc0b589030b760d7402487ef0bb243dc03c81ef02fd01b60368059167e2cc421a81a5002a03241c180ff053a151207fc1a5086a2cfc05b8a0111b617bc69b8563153e16ea064c0590006005421a80c902761672064c1a5167e02dc50a8b310f3617540ec868103de16042429179107a0c9c413406d80b2069421a8b3f016e2b3450a845306862cc43058003002a03fc06486810a8a1604036848516b245e47b5895d27b61ea48f740c9802a436c02c81a5086a02dc5008b3100061e6c37d821d0706088c2dd82f918c601e4064803c8447521c91d838b0aed03260d28435016e2804001879b0df617346e286b30aee521c2dd88dd0ef229fc064877704ae19d430d851f1142058c572822919ad087602c859d002a000c09dc79b0df600b409d40ffa1b6069459f80b7159a2854500845316621e6c37d87490e1e41342bb81e30b7612447d9923b01fe0cbc11a8d5f05fe18f20f1c8dd273507662ea81a5016e2b3450a8b31090a3dac9ed818d8d42447202cc003002a01640c1800300fe2a920bfc16b0d6e242c3cd86fb0032186c45288ad0bea137c8cf8d95102610240de414d830601fc3cd90db029a01e40bf869503de0764419821d049e00f203cc79b115a17d4683807882ff053486d818d00fe1e6c35981e2829b436c485879b0df617540bf814d03de2b94413889f114e0cc419a93cf18c2185a0bfc8ad18c2088a0a6c5d521b6242c3cd86fb0456013460b814d113e467c2e98ae500e205940e3817f0cf108ae86d890b045600f449f8661102620cc412851c8457242c99586b30456092c09b418380fe242c3cd86fb0306023c35b816b050e01e400c83290d2a4264aa9943d10661d0444f88a70a023f6c2d74079850201e2143c1d502d61adc048890b0f3617541ff8a830dca0d94419869103de43dc24e81f3176615d419488a50faa17d20c1c79b21b6060c0ec821d007a088c0c6869503de20cc127c3310dba2252111c8ad04da17d20c6d0db0df61e6c01e8c6303b201fc48581e3031a05940e380c9213222bc3bd8e3316ce11120c6c79b0df620cc36b818d04fe0cc418888af06c210f210ec07f12161e6c37d80930b9a1acc03c81e30d2a07bc4198ae5104e0cec45381f385de0b9203cc6fb114a22b42fa83f904ae01e20f1c90b0df619e433a81650192554c3f041d9a1b601fc485879b0502076401e824f127e0a1c41990990d2a071a0ecc79b0b9a1acc0ec893503dd0766485879b086219e40b288328307436c485879b0df617541ff8175029a227c456919f15ca174c0f780711506071c0bfc6b30ae9053637d8c61029905d62ea90db0f361bec6bc9053009614642a6803d049e24fc199873b054101fe485879b0df6236c35885ef1b8a01fc530814d02d600642c58695109e204c182414d8f361bec30b814c80ff1e6c37d8dc50bde1ac423688db1216465401e816b00320ca434a81ef2aa620cc9d1405980b254f402c8003002a1e6c37d846d005a) (q (ReplayFast.packedGroup 6 0x2e45ef4007800e4b140038851000e0014008801501a201b42fd88e7155635245cc80250066164c0184007800a004400a80030baa1ec40178d430172001a017c0030f621754002808f0022005402c8079000e00bc27f407986e602e4134405980061ec42ea8005011e004400a805900f2001c36d802f882200ba03ccbe701720f3a02cc003000a004400a845d00b2001c208803100f21a0c6a6808b8c8a022a018c08f005f237c08b849d1f39001e3d885d50d7a023c0ea8bbf021a44f4372862b1d36001c0cd8031005e14dc57090650e861c0416340598f62175405c80bb00b203842ee864515c607ac5d540e188ba2ec457d8bff09fa122c3a7866c80b311744738d4d0d06016205dc35d11be34dc08b849d16c2340205cc6bd03aa043402586e5000e00c62d6896d028100160088015000a32041b78bf908ba00c402ecc3b0f1644046a6403186de2fe422e8015000631343418b990c8a35345608bc30f1a27dc5ef805d05aa322460885590de20d040184005800a4b140028015017202ec1b88c3117aa11743cb8d4d0d06310a05dc0b9000a005405d80d186da19041b940bb91c2048c019868308ba35343208a9281730014428800500220054036836d0f16239c5558aa9156a27d469989731c022e1427489b913c202e43238378817309940918293027e0ed41b984dd06823fac0e8406d91c20a4c01285dd0c822bdc0f58bfc804b30a4013878b1e3d00160088413002a0014575837d17de2f9c34185dd004a2f143c681f11a9a32ac5558aa908be11845238a1f1a6638048628b8500930a9c3b485830afe26ac27d4025800600145f38bef002201746568bf1079e1bc400a800317ce17741be868315d6175416a905305662f840b4850309c637dc7cc8e5b0a524bfc567834d0696117c2af879d134e26da002c0030f6217540088015004a350c0028411009a152c28b8513007a01b427f807900921914473808b8f1a2e9a03ccafb0bed01b646f8b0916290016002806b84d20dca002c05d04ca01b434185dd0c8a2eec571845d173220fc0f58ac11576396c5d589f71c6e34cc23f848d091e237c00280bb00d501b602e8bb1188a11740368bff091604946fb406d88ba2ec402e8c4512b22bec13284130732237c00282fb093602ec4a789f71c6e03440358acd15aa352450f8973059a379c65d8f330d0e27ac2aa868f13521ca44f381550d4e0c0432f812b07d501ae8628ef70ebe1a844e386290a062a046b440058f62175401e8e750956145c365800509e621ec12485c080bb1ec42ea86fd102624240b59103270e1fcc44a803d0b6a0a442a5405995f62aac5548ab51a9234cc4b982cd1bce32ec70084e90d021a1c3ff89eb0cde31147259387039639d4372402580061ec40088015004a0164585837118862f5434185dd1732261c55d8c07143a0d7446f810f1c3e00f424d80bb01160f247fe85130642094c18986a10dae196c419814b167901660018015004a004402c832b09fe1e341ae88df021e387c01e849b01760f247fe823306421a84460852c80b3000c00a80250246004401985dd0092239c3c68ae7173207ac55d8bc71a660d7446f810f1c3e00f424d80bb07923ff419086a11182292a024c6830dbd00ce57d8bcd08ba1e340f88d4d15562aa455a868713ea34cc4b98e01170a0384153402582461ec42ea852f0c1e099416a90530a06145c01e82fb0066009463c8b0b06e2310caaf8c070d06117416e83410086286c72d8e3b01aa068c05c4025804a0dcc09f83b5077a17748bf834120dd0096024868300b200942958aee80b317745cc84db03d62b0455d86f11c6e27bc6998d69068a43145c28b2e80932bec5ff864903d613f452885eb0bd208fc3b5403390264e1a013cafb0a9100460198027002a0044640836f17f2309c0889415016e2aac47381f10f162f7c61d8c4d056254f434181d5021a012c90991628023009c0cf8015009201641e9837d06e211f41a1801106da1e2c4738aab155227d450588351a6637c41078511092643140ef815313b5004602c837d009211241a1847d06e20f4c013801506e61774322801100da0de435e84bb097a0754086806b0f1a0cac0bb804b078e050478681c880b3012400a80030e1e505402c8aeb17de121402e8be50f1604ea02ec485000617543d88be70d0644fcb4b8ac7107a4b244b9881322ea12ea02cc049004e067c00a80030e1e02dc5558acd11ce016402e8069029a05e2034c0910d7a34dc08b818e80bb02dc50a857d00ba2c2c60382dd13ee081a02ec0b7155601a44734059816e2b34a0a852f00f2017402c86a31ed5017605b8acd142a0d0ca0a8c432bd60bd434188291cfe1f6c7aa4059816e2b341a18493218a1bbc52a86490d0644fc8b18ac1158a00940bf4049802a2a545f194bf0092596a013c027006710d402e8b30804f0054013803306de0df41b8836d0f160c8c4738aab155227d45058d33092643141068b8513ad00ce01380330d0201645f78be317ca1e2c74b4059804e00cc34080591902309c61d84530f16353202cc0272ab6009c0198681002a183ca0a967b1a9a2b0455d8ac513ee34cc69280c90686458c470885100f20164862878b07661aa40bf40c9983a1e2c60940698f161712013c0270462009c95f80272a7a009c00187b10baa596c03c80c8804f) (ReplayFast.packedGroup 6 0x2382050c003014231b463b8c1b160e57b462080a9266a0a6430e40a991ce3a5c5558aa9156a029434580fe814302846408c4d163e309c3c280a91d2e1ffc00586810d06241c647806102661792050c60f01422c2c60e95eb188602bc12293350f9a191417040af889a239c74b8aab15522ad4052868b1a9234cc4b984551ed639fc5ac8b1d097502863c288e7155629b42a08dab015e0aa403080a100162c84154878511ce2aac2a080a10ffe02dc2f286811d2d02de48385ef11be34dc04a85632206145c2898f85022902be374878511ce2ac453e8aa91a6649f45558a6d1a920af46d58541182a0a9c03094bc81531ba43c288e7155629b44158cab0d0602863c288e7155629b43748d49057a2aa46558915264e115c53384e50cde042412c4079889a1e146038bb9069201e45008a1501423eca03cc44d1a92282c4e89131083a1c443288a2080e702c415490c5180a0b5c1a48491247602bc41a80f480db16ac1818948808730745798c2705a2306a002c369000700142cb8003000a2fca001c005017e01e400180c1000a010c6478ce300de2bb2021c92500da11741f280030e1e03043a4800516265a0c60582dd0682010c27e89f71c762be44df8dfd0152284c09381b080db001499f806d08ba0f940608005188e1a0c3228d4d177a1e0c63e8aec80db01e40368c030182000c0028c8f00e60354236839c80e70304002846f2acd01b61f2800511ce2aac05b85ef1806323c610806d00c201cc61a40d58bde300c060800502ae18ba036c0c100061bec3cf806d093a0ff2065cc0307a1030600285970182032a062c6cd05e503060028c7b00f2183c06092c108ba03145648c03000a2c4c6238c0b17321a0c32283411582353429588291c76035437986f50e9a1e8c1d08e81133e122408140c5800a165c06280cb800a02fa062c07901824b041f28c03000a31ec6238b990c8a2b045de896f0e621aec0bb40c1800a0f4205cc69110360792003c9090bde1ac40f78007047502c624a918480f3001499f40738c8e2ef2036d04d00da20f43508e9e80df1e7c46a82d3209a146c682886b0d9e4802036c51b0f3e386421480b080c317bc3588ffc80630064013c2bb03dd006600c822f0079008646c921d0235001e2f781da800b001456480070e921684010843505d20f841f1883d109e215c86d865d0d6a0e0c0008b31229e12749518b3e804300142d08ac9000e23741e583e502323e542b292c11172229c0b8835d0f4e094487588f306f623945f18cbf018a20f495195010ffe39ec005400792a20014013843501ba00840138577086a001456483e10cba000c00381be804f00142b2802700422fa40028ac91f2a000c003943e804f0f940024021800a2b2401081a5086a2cc41f08735040a19741f1803100de0e0a010c005159204d41f28138802b204c8818894800b2544002401190663cec03840058022044c0108011002a00140d284350a8a15dc212903a800b00840088005002a08c4552874900061c3c01386832ab6207431b848b00e62fa42c48a35019e05d40258526804f11ac5f38c3d15f62ffc01383410d4613f43d7848b13ee36bc0f38fb7137d00860088aa5004200140088003038a1e6c030835d11ba1bec2ea8c61089e0ffc031810b093a12b41e4826304f2059c45088b30762038c2c88cd680c7436c0f140618df635e464d83fb1d923ab2010c011154a00440898005002a000c031802100c215e403684330172556c03c40b988fa42bc1b5406d91ba000c3cd85b904ae556c59f84031ed500863cd86fb1af20fec42c90db021618c4453802080c7048c0088113000a237400a80030baa154c036844f00c210cc0088003000a1e6c00a857906ea505403180798a8a15dc242903a80db005400880050aa6018400185d507fe058446e844f0b621e6c37d919f117a17e406080c701963f0409781d51656050c29b877d0eee0eac41e81c90d4224a40894061959a352403083750d0659ea030c5cf17cd008643d81008023000c002879b00221af4010805d11c1003e24e800e80bb175428d84072755008635e808f0f3609c446d86fb0166075408682f307d218ac4529241004201440f68141199a3bfc0cc85be8023000c3cd827111b61bec86d803d05f20184136904d04aa465413f80510816004447040598f361bec44a85331cf6228459940118f361cdc46d8da1028a18b407188330dad001600a8003002200140d2843516621cd401886fd1026242402c85770d46178c2a286831a622e6441e8abb0fe628742a7865880b3242437e88130cae0a2430581a51cea15142ee81eb0b7600cc03488df1212195c881803d154e1fcc3ae81290ada2722019c9090dfa204c32b87b1095641948cf808509e634043ae8573236900c6144860b034a175c0008afd0de232ec5618abb151234cc33587c10fba2e1477b917f060e155c327875f0b8e194a017c1f7125100963788aab155235245428d3312261f743278ef6800b0014aad8005002a000c95f953d06ea5b5c012802f1732352c31d402f987a18fc019402588d600945cc8ac1154a18dc71d800715fe257c600402588d62bec0f58bff154a001e3d885d50372414c02583fb0b7a16b4362807103ae0a6a002c015000600140038c8106de2fe422e805d06de17543d88c4d0d063534322878d1786))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa064c00305320a2c441404381362bb404d8ce301364cfc00180c90cc6026c02180a318f630842868bd92416302a064c09b0086300c12288e71556352427692fa8173239c6a594f281472a8c001409b92a2010a039d4170005010e03980bf0006026c039836f08fa0c8c1b8804306e6177405183b509660d242cf84eb077a41bc19740a386de0dcc31b836b06e201e419581f1155234cc8bf8e7f077a20f436c816f0143000c37e88df06aa23243d885d520ca084c39f889509e6087c19b8313022a2c5a04dc00300e60dbc23e837100860dcc04d83b50966167c2758ea50f160db4322866306f1026e1b7837100f20cac0f88aa91a6645fc1de80e306e901e63d9811080e70f4400180a1008601cc6408c27089a01e4608857d0692574c5ef859f19121bc44148c4c80f331343418e970f061e340888bde80e7028406a857d00e63074603844d0692310c341913f10525a5c55d8a0901361f6c755407381aa15f405080430172113403c807311ce042455d8a13227e44c44e88afb17fe3114aa591e70d120d2456682ad1f3101e6001844d0e1e1f3c2cf807903e22f1c5e68349227e028c55d40b98006010c06a8bfb017209942cf885f1d4a046406440d58006028402180d5183a310c34186371d2e314c3c186450222220c5dc40d58142010c06a80f500e6239c0f88783022251d45e686832d2d04460018355119208941fa84e10bda31640cb8b8f236e22ac45b8aa5007e47b4470842f1a6e03fe70f8d7081eb000c0218c15017208942f687b3171e52f2039c48515562aa455a80731a9234cc4b9913113a243148bf80b10926479c2c2936c81ab000c050804311921c3c3e786fd1026167c05c807911ce07c43c18bcd0e7e18ec322850f174d01e6242844d15562ad40398d4912e644fc89889d115f601e205cc0a115e630543138bc90d0617745558aa912de1e346a68cab148e34cc22f8461218a2e1470082a70dde29742c189af09b20552050c3d10006010c0508c81184e313405c8c110afa0d24ae98bdf0c82191461d8cb9178502e6626931b00c25bba054c48323c502860508c432d96028460e844d188603fc2be860f0d62035455d8a131df212f4320868103964b0c61840a1800603fc2be8043017202a4050878d02122aa4aad8aa52b1a0464331863b044d028605080a9800603fc05c82f10086167c060883d065e2b3c71d896f0c7602a2060c0031026241c37e88c909921fcc8bb88bd0bea087c3b9873f0f62554a05cc0ff0afa183c35880b901ea1e2c3c681091576284c0888acd01822a544fe815917fa30a4b4b8349251d03062be80430baa046422680c113a104660018c151792191465c8bac82230cbc8bf884b1d6a1842084cd3319860cbc8bf874f10be1b8460440b980061ac407f857d00861bf4409859f02062b3c71d896f0152239c3c1878d0ede191410985d501722e9c54180708207241c35885ef0c1e0cbc7ae8d5f107a212c26487f50fe625242b4856f033e00f49af82b503de199403840ff81fe310cb6580611a5503fe07f955b02061e3407f901700062cec552410381fe010c05080152ab502864738aa91a662ac453e80430e1e03d405083b30203184c7084015800617543d888c90dfa241c40980b920ca084c39f84f300e2087c07385f5046e23bc01e8317002903fe021860f00c2038c07a878d11c2000c07188df0d6217542b18b4904ee2f245eb9475089a121413e40f580861c3c4738ab1155229f469983b301421bc4705917f04720b22050d479183e2c3c05040e38bde1bf4483805a81c30e1c5ec40dd8f1a301a057c5fb18621e5c5ea40a99886359c84040a580061ec446484f7233e174483286e70a8e140c7088df30eb5016e52f80028087010c1ba80432a7a010c02d95ac8143239c74b8aab15522ad40398d491a6625cc898917f00f3479c2c289a480b7010cb6b80430dd21e144738aab15622aa455a8a6d1a9229f469989731b560af493e965b0552016c51e8d0d00e71214052405b889a1214308404380b603742be804318da31dc60d8b07188202a46388783266a1f340018c410c8a03845db404380b603742be8043190231346138c110dd21e1422683491052239c5558aa9156a02945368d4914162bc46618973057a381420d841d08323e42021c00300b603742be804300e62c2c6038c43015e1e0c12293350f9a1754050807901c3004c82940a1889a183c35880a11576284c77c80c184e612f2039c05b01ba010c2be860f0f0a239c5558ab1155229b453e8d33198636ac93e8073015e0302021c57d183a2bcc5fd87850086239c72c8b9b15562ac455480a514fa34cc8ad8d0c81bb016c307837106460dbc1968373076a1ba43c2834911ce2aac5548a210bba028624883491a66330c0508f0281ab30746038491069234cc6618421014344ec6af80a081832ffc6b3834909322642050c4991291016e050832d06e21e14374837306de0c8c1e988e715562ac45548a6d14fa34cc249823908fa02fc73f84eb00b64c9c272857b016e1774058835f03ba288205bc061120e02dc09986951d79016e002832d06e21e144738aa91a6639fc275917f0dd22ac453e823909262ad44b98aab148e29b41b983d323ce03042ee80b109d20d7c5108769132e2a2c1a887a31022139402d821522dd03063ff8061016e) (ReplayFast.packedGroup 6 0x1a4ae8412f8d422a0a08ec3ef179901a600183550a1e237c18f8761021e0234ad5838f1cea12bc0dd91570c5a18ac074846500d214ec20a843a807f000c00d803f07e20de459d81158532556a01fc03f154a000c01f81099676556a01fc00306aa006c1e5829911be042446487b300e6138411285ed0fe200fc37f8b4908ca13c40cb824d085e21d403884f9094247ac29b87f88213000c00d829902120454001801b05320e7c084811d00360e7c46f826507320f2c1f88ae3175a2edc5d88485089a1ba43418e5b122e20a4948884b109220fc5608351069e1a8435487fd1c6e0c343b485030f4618ac31484c5022e1ccc217411d8006006c14c8109000617bc46f829906aa0f2c4708d370ac6025405b82c50a061ff457a93a6822b1e141f88bb682130fc45dc40eb87de0caa043c6b30d31020e00182c51c3d019e00188c90f623baa021c5cb10a6225200dc01b008602fa02ec0670005010e4a88042808f000c46e83f504a24ecc1bd83cd009e027408a4043803602fc00d80d10006010c02e879b0df6232400d836f06460dcc023863706d6236c28d81e1209a1df42d8883d046639fc5678e3b072e0d5409e405d8036034400d836f0646010c3d2804706e6177431b836b03c22f6c059853900ba1a847cd40478036010c23683748037006c576895107a2020c00d80430f36021c02385b1000630dc37d955b1a0231ac07540b180061e6c61b88c91cf6554c05840478106006c021879b0df6011a058c0030f3604940f788c91fc639ec2fa86fb01620c9435b81090c3601c427a8130808f011caad4119920e03c600188db0bde31ac04a408780061e6c09288c9109e2c9c7f0906520222ba41c48ce50ef5020e041801b13f2021a041c9510105021e043801b01e1020e043801b010627e4078c8e702222aaa058c00311ba163a041c0870016006c0218111142a2aac56688e70ace02c407888e113fa556c041913102460dec05e8641157615f461d8bfd141212ec25e8d6f1256086c7694111801629b46a489151d6a113460d86eb098d03c622680b0817b17bc3d388e10d620bb2058cc130f22306a043c01b0086021c4fc88e71556352450580b1000a240443092fb0e0643d40fc80f081630f44043c01b2ab62544043801b017a159c54a80b105963132058c087003602f42b388e71556352454a9131156a25cc5548d330f9e010c3a489d101621a0c4888893090a3dac25d85ab060618f205ec04311b6213c3d384b71a0206d2043c0cb0036021caad408f800613248bb89070fe615a43fa811100e2141415c80bd0729021e0018043010e006c2b388e71556352442789070e06236c2f786b1023a023c3ff93731d7a24540e986950a7e45dc33c88bd029624dc219408f8006241c0218703011e1fcc3fa84c90ad245dc45e8433023219e434084b8823b000c021806100cd0466264811100e2047415c89ad00790446264890702be3e140b1410780061d8491682571ae20394ad340878086006caad87a7109e1c0c46d85ef13861cdc8ca84b7277612940d7401b80364cfc0018043010e04440378066810f006c0218087020e2b4a043c08700160444601801b022713b465540878222006c0218087267d03c63ff8c2112221fd4b2a8c0b05560d2420d4087920221843818c030a36103423a808701e22d9c35d87f5280a16341dd411180360f4207acad3195503563d6851b172e34040754093800617d410b903e811f241c13d401b92a2000c0218067011e1ffc021811901aa15f42ea80b301ea006c23580430e922074ac6965b22620d247e1893715822aec4f681531c7625bc37b86f918de3e4478888e704de1eda00dc5d501aa0464021808f01661ffc00d883315061a84b2d92930225006e40e965b012644c45608e3b12de383c30a801a81eb1ffc2be8813022203d409a891282233af440987ff15061a84049d65b22624a4c088408f8006010c0338043023201d406a857d0baa1e94059808f024a002c09c8092824b000c37d8bf4812715f4005881d024a596c3408e971f8619dc1938e2525fd023e00180430166048c08c807501aa15f42ea87a5025e232437d919f1cf63f8c1ff8071043e05cc053813b08d6023c340881d2b1a596c049844d069224dc50d927b02a21bdc37c81d118de1ed2049c81d2b1a596c226834913a22b0455d89ef14121f6420d408f8006075c07286e5011e0cdc44a90db255a056c0a1837f0339023e049808f0c9904ee0f78a830bea058c35b86b3062a436c01e88a919b504be2be800b025e04e607a83af026b32ac5608abb0cee25bc69990af003504be00581ef024b010c40e81250dca075486d8895064e3f0cb2d41258d6e436c44a83271f8611ea03ac5d50f4a1c0c42781bd176622a47ed807504fe363208cc00300861e9408c812500ce049e00185d50cc6100402587f90a9a165419c4125800604640218ebd1702019a08cc0030086019c085c0030baa1e94200804b20a64a845a78515021603945954111958231dc4b78c668217436c9c2803c81ab000c02180d500cd04260f786b7090103d6341819318990356001804300ae0d5446e85d50f4a0e341fb806308e6023c0ea88bf021611fc76081430dca0394340851507fe3f6c5ae800b107a32ac97f867680af000c12883f500ad026e0a7868508962b7a021c09b0086)) (q (ReplayFast.packedGroup 6 0x38043748b9b0dde2bc41c8402981d60cac8648aa91a6624b4350892b107a009c2ea8ab114fa2a0c01480b306e900a600183b50656006c1ab837109a62e6c01f8ebd0382132407985f51951009e00d80ff06e9007e0189693000600ec0188567003e1b244738ab512e62aa46998ab114fa2aac6a4801b004e00a46a68cab14a6111c3ff82e312120424381884f00aa39847c7955b0223236c21b41099d1629b46d58851170a0422014c1230d061a243438afb18822ffc56e8b850dc619bc2458daf137a24ac0e88b42804f000c2b386c911ce2aac6a4801b121600a40138d4c8053159c36488e715563524536801b0d020064005891500523a2c4fe86051eb5007e018803b022a5a4c02881450222000c46e83f72ab6007c916810f063e04e2088c00307ee006c1ab811109ae237c81e810f063e143c007808d08fe39d41c7862b088e04a467b8e5b1a12214441f89fc828b000c1fb801b06ae1a0c05e88dd1e4248b4087831f001e04e612b8f7b10e9045601880612ab500c601d801b082614bc01881390d92045458f8c770cee319c6268aab1562177434186371a92287c53e891d1956019409a880b05fa320463986e3145e1ba44d783851442132c0fe41158d9214bc01180b3028a04d408a8caa828b1b243418bcd18822ffc61e90c9091610e2011c0030d92048c99a8b6d017a04445558ab1155229643078a6d12e229f46998cc3001636ac3e7802317a631b4602937f170a21f4862848b2266482409ec6ef069a0e42011c6c91a9a0b8c0918b8508c20bf468689792abe2f544718023210a24aa09cc0310076006c05180ff022254f207fc00307ee0d5c91688df207a043c00780fe822302f499a95d12dae31bc5b68cab1a9a11845558ab115520b8c53e8d33170a3434ad640bda66a1a0c3438afb179a310408e8c431cb203b4153402794a6111c0e080270033000c4858357003100c601d81110d9200c458f8c770cee2f7c6338c4d18222aac558863714da352453e8c5d00ca02cc3588c8118e608f437490430a0628a4415862b0b5219c40798487173500c6364803101661e9440e8115017a32ac09ac7ff00ea002a08ac1150c6e4d2208acbcd0f26310205ec681091617544738aab15522ad45368d49150a34cc66189731b5e24ac350883d0dca2a0c0e584bd0982244419388951d7a563401480bd29fd00c600186c90036242c1ab933516da2aac5368d49022a245c5298447038200fc33d8eed0bea00c208ac00312160d5c34081150033070401f8018822b53040058de904065b6a088c01b00760184ae880a3022254f2051c0a300050446001801b12164cd45b68aab15622aa45368d4914fa34cc08a891714a6111c0e08111004f009c77641159b565b5c00d86810222002c6f4958d122a08e48bf802908be123c4c14111807e17d425a410988c23432051c7a511ba0e3405140bd8dd6244c0c2801b08261c9c7ad8215057a017c3478a3f13ba122c6d78ea5073633a442382af0fc5028e0318097893a22fa01dc03b06e6025c0b7403b8076025cb4980bd0f061f34051814d0d06556c320859911b62ff4005848b2556051497f40bd817a0994aad813911ce2aac5548a6d1a9234cc7458add021216640058a5313fa1c9c34480d70bc1042674588e7155629b44288dab05a102f608a8002812f04d404b8c4d0c6e004c62e40978f7e1754025854d20a613446e880030f7e100402587f9170201c42ea854d0b2a414c268810b1676004c09e8f6d103a06dc47386e50916225455a81cb064e3a0a01dc01b00760cb404b8373077a05bc001836f1676042c829813f06e2140c142403b82120444b49803b017a1f320a6c363188100ee05e814c805345046208029007505463d38208817b02f4aad414d8036025c0058de92ab61ac42f7801b121604e442889fd11ce20fc0228aaa812f000c4858357083e070401f81ef003317d404b80190ad229a2088c0030212006c485840100961efc08585d520a61fe42a6850309a207bc23c8111029e3db409b8217054a08cc0a68c7707be3afc64c414d801604d40a6414f8d6217fa09ac10b026a004c151414d821637a43df804b0baa153427190530a06004c09e958d2dae20fc284411180061efc200804b0ff22e04038810b000e070408881b88213000c0308108807f000c0e0803e8147000c200801b06ae1e0c3e68ead04a20e3492a403f8586224438591b1102a108a00dc01b029e338a00dc03f00360534364811d0c82574405183ef179504e609c813c829b006c0a68b55029f254401f414d800600fc4a88299267d04d662187851881041e0018355020d00fe01f83d082231a4435985610c35015e5de83f317b100fe00d8057007e0f7c09e800300361b240c5810b0f4e04d41e588db050616648bb911702222b347ae832f028b1a8441e82ed096e3402085c0030f4e2e040858ebd024d050e00180e5255a050a0a0ca97000504ee46d810d1b423b1486d8b5c80af006c1e5803f0276574400183550f4e015c12893bd2766128492a81c31c660e34973413b80060d5401f801b0796011c39c8107a07a0c7c91684a11d82095c680810f11ba353c08340478006015c9de93b3008e1284090403f807e04ec00d813d87b2207209dc01b0273062c3648f130027000c82987bf002504d61ec83b4807f006c1e5803f0e72) (ReplayFast.packedGroup 6 0x14a0e3c019003603fc57641c587b232aa0e1c019019503d600c86c901e900664a880188007143c00141bf856e000a0dec3ad000506ee1d28002836f1dcc00141b589f2000a0d9c5e7000506c61168002813b027400141af94ca000a0d3c31f0005068e1c68002800b001415f41a18be2000a0cec59f0005066e50780028333198c001407780ee000a01cc0390005065e1c980028327135c001418f85b6000a0c6c2130005062617b8002830716dc001417f9676000a0bec2990005039e073800281cb039400141798ec2000a0bbcc59000505d689b800282e330dc001416f9dda000a0b5c00512c905a62f6800282cf161c00141619ede000a0afcb8100050576768800282b7394c00141599646000a0abd5990005054e9d98002829b4ef400141458fe2000a09fd22d000504f68d88002827700144c94139800a0d4a090cddd0005047e730800281d303a4001411d86aa000a084c38f000503be1c0800281bf001410840dd872a000a068c3570005030e2338002815f11a40014099843e000a04bc22100050226112800280b7085c001405987ea000a024c3f7000500c62008002803f232400140198006006c1ab801f00920064018879b00b608c40598051186e0162018c01901a2000c00d8357003e012400c832b06e21e341b780270baa08c40f88ab114fa134c4098114803300c4b4980030062006c1ab801f0092014400c8783011202ba00cc0030062006c1ab801f0092014400c879b0113016c61b955b00b3000c3cd86fb06ae012446490971b8a236c35283e91a0204ec5df80c301ca216c13f81890ea620cc02c405b80061e6c37d835707ee026446e894d104a025c192401980060064018801b06ae007c024870f00b61b244738aa9198634cc5588a7d00762bec5e68c2917fe310c1d18b8510fa08f49a28cdf11320d3449e405b80060064018801b06ae007c02488c907ee243404c88252ab6135c287922d11be40f4007838f23e607d423f842b088e3a2402d8acf159a25bc6a488e7227e047202dc92b01ba552a00cc0030062006c00f88c91216016c37d879b17ea02247f18e7b043e07bc2fa955300320c540e38a8c8113000c4858813106611a40b280e906b243c202dc03100b6556a039cc29187a296ca408da480b7000c00d890b00620d5c00f80490bde016c36488e7155234cc039892b107a02249f380dd8c820562044c6fd01de001a039c6c911ce2aa46998ab114fa183c00d847f2abe01ccb70842d2a0e21040d9831880e7000c4858357038243dc003405b8006243402d40498006100411284a900e500c6001801f0036104c33180270d921754018808900922c7c5ef8c4d1822320411e85dd0d061e340f88d4d19562aac55884610ffe18dc50f8a7d18ba04546449071291a27ac3e987808093000c00d801f0baa022401880270cc61c3c02480dd01bd022600180270f62198c46483570df604941ff919f236201c4074835901122ed49958109023e213c0908b111166033208fc00311921bec8cf91b10f6204948d080eb11522c42084c00323620d5c7638f672341037e36481230156037c31b803f0c76314a06ec003009200c42ea801f0cc6006c01386c90246104c05980ab0bba1a0c06f80dd02122b3c5668ad5149238ec6a48a1f12e62e1c8ee806523ce1ffc08a811f0f1a4d1463c8e4113d61b8c4d489bd027213041378c23226504e60e881a7034242e208fca1f0036104c5ea8bd720e2371c4f5834d10d9045600180270f62198c46483570dfa084c12f80eb233e019c7b7910300e2057459e41098006007c331801b004e012406e80df006202ac34185d50d921ec40918413170a357c495883d01d651d453d878d18f2035c42389b90ed226ac0848ac712e6273c08f81151575047e0b9817d106645d208aca1d198607442aa84c103fa09bc8994109970a4774404898281d7000c48488130dfa195c109917a81bb03745e3403f800a1a0c2ee801b08262aac554896f148e352450f8d33170e477489f8065170a0b8c01f40df8916557c3c68bc681572f343c68c428093000c018801f0cc6006c01386c90e1e239c5558aa91a9234cc0248c6f0156477489f803b103a1ffc171848b170a01d46af89832b1902ae5ff811f18790126001801f0cc6006c01386c911ce2aa46618d3300621c3c091860f016600ec5e68bff18862e14245887d19be431409e8b9a807700144738aa91a662aac50f8d49148e25bc091801b082617743418b8723ba44fc1718b8500ca00ec01fcd5f1306269452e85830afe18348aa80ab01bd00ee4738aab1a9201945548d33170a477489f82e30bba1a0c5238b87143e006c209848d2abe431402440318036007c018953d000600fc00d801f005200c42ea8663004e1b243d8803b2dae1e3431d8bcc80531ec437d8125005201560f78018807f000c00d801f0062175433180270d921ec4473803b80062ad44b98aa91a66006c48586c9003e0d5c40e848b1b5e24ac350883d150620cc44a832703e612ec2238bae8063000c48585d50f62232435885ef150639b4455919f17ea01c2014c00312161ec4464919f17ea46c4038816501d20d64588402780062324486919f0131007e00f837302de007c1b9832d007603ac19590c9155234cc555836f08c6048c013813f076a357c4968029170a08c435180b306e2))) (q (q (ReplayFast.packedGroup 6 0x2e00c88e1001600940ce8089003e001c3c1801b01a201dc02680dd031e033c271803d0022177430680bf0c8a29146998052802300f4012801b00ee00640ce801f000e1e0c5d88c4d27ce0e8c31f92ff187a1ffc4998010807b009400f801b01a2022402680dd0032002c00387830d021a0c5d8863f187a0044380893313c639d40c84011804a02240038783009a063c27984f70baa007c00d80d101ba06740738dad106631540088e1f11620cd42738879104d002e0128089003e001c3c18019003600f4140817100161a4409e81572372063a005c089003e006400d80d100aa03747bc800a80ab006c485819d0112007c0038783027a02bc4128cd7036a1bfc0b68314807b009401e801b12160674044801f000e1e0c00c80d10baa013406e8f790cf6047c02a8f8f03de21e449a40558036242c00c81331549013600387830036030c0578010807b001c3c18019003605dc0b488b70dfe3de402640338dfe019a012c00700de1e1405e4021810600f2003c01900ba0064035801b004a24146018007003e00640688021023600cca658aab1a92189422381af1ef2047c25181491e6e2a9470f88e080672544012402180360094003801f0032034437e8021006606bc7bc8891154a235c6808182806700944a880190042532c5558d491806111c3124021804a300c003801f0032006c01080330bf2015440d813d03660edc4aa90e480ab007c01088d9093e1bf448280d1058206f46ae8c4f079247840d080c6804b0064012806a801f1e6c09288dd03761bec00f80d105f22e4c24e8117001e1af40b8862307922b646808131076203bc64e4025804a0f4400380190e7201e40c5404d803e06cc0578833033a0132012c01900ba009201fc1bb11ba1bec00f879b109e113c83285330eed009601280368067237c00f80190036034400e8e931036340409e814502c20eac4a14025803200ccacd803311ce001c01f80bf11ce2aa469980070036009401d864500a700645dc8bbb1bee2eaa012c8e71556352452386830bba2e1c032864500322ee40128bba8077237c00f80d1121617bc01d8fcb0dfe2d240b680cd01ce20cc02681b101de19a433d8940809b242c03b81b51bae0c5201fcaab1a92007c3878019003603444848813003a008c89f8447035e3de421f864508fe00fc05f403391ce2aa46998ab114fa2aac54280070032006c068803300a6310c6268afb187a4f9ca408c4500aa01cc7008e0b1c22460451e8b0d21561ec403b82330a06175438a804d179a151c51f866709e637ec05382ab0e0202640ff4025907e0092029c03311ce2aa4699805300ab31341d1954a80a700cc4738ab114fa001c00f801b1886313457d93e72902311474f87570d42140c733803b052a009201dc90b0bde0212012caa91a662ac453e8e01032a0092019c03300322a92019c8e7156229f4019401d8dfa242400f80e3010a34043ae801d036e0f748da40338032001c0ce804d0dfa204c00d8033081e310c62688e10f620294033818d027a00e403840338032006c071803311c1001e00c800700d5008e02a80c3121203440e081ab00a9001e00c805d000d002e48580d10cf6021c33c4007806e25440118007001637a40298c7100ae02e452c8b6d030a2aac5588aa914da35245428a7d1a6636ac15e871f042a19bc51b8c8f0daa5b9401d839b19fe320a02bc01900ad014e02980c4807700ec06b8c78818b001c00580230036242c00c88e1154a04cc340873914b102fe00c96f0800f00646718019154a001c029c02300321ce40298d4d14b20b8c5b68aab14da36ac5548d33156229f4230806f017a00ecb7840bd8032350a037c0191b01014e05e9100800f006c48481c1000e030c15d816e80772e1468640238046254401bc0191641008e00c8aa504ca006401b818b29962aac5368dab004600643228bc3176e0b445dc402380322ec46268c410046310a01bc01b00b2237c93480d1001e00f400c808311c1008e1f882d08033006405f802300324cfa011c0190036034401180530df600dc3c18167073a01bc1e840378036034401180530192031401b801900761b240894053804600640298b7d03320382029c01b0032008c029803700761b2465584ed019500ee01b801b004603440cd8199088e245471a8ac0806f00ec01187ff006e05d2064c01f027e06fc29e40c5921603c201dc0190192038400c8aed0036008c00c80530ffe032c06480c50d923534223801f01a200ec48288d70d76274c73684cd04c222dc0cb8099036e221c074889c8077006c00c802300a6032c06486c9188e006c00c802300a61c3c01d8c8e81930064011819915d9014e07f80c8804700640e181c700a6008c27680f480470064011840515d9014e011801900361ffc261919102ea39d4580904b0eba00f2011c1c3038e008c02940c5803213b2029c019048a311c60586830389008e00c8245038e070c00d80d10ffe130c623868302ea14bc02986c91a9a111c0118c8f11ae1aec5b789d30189014e00c817509861ffc00d80530d7605720bac01915d9057646b803100961334553886723c205245a58f6480a7006464781c30032311c34181c71816006c26189090ffe0914245959107b22aa46a68d33088e4b6c49586a1107a2a9c57680310986057c26688ab02ba05d492b80e5012e) (ReplayFast.packedGroup 6 0xc1c18013001a19743c48e5901da0fb42a285dd0d06027c0108041091608f401e86710cde1da427480f71c79010600c80110dd21e242ee86830042027c1f680ed1cb2010401e86710cde19cc3b489a9146e13a43548acf159a27bc6a48a1f217207f405a813b00122e542ad40418032004472c86e9091e247c3b4875f15822b1c3388a311c6e27bc23081cf01b2061c32180b5030204ea010d0c510922b3c5668e37143e04143ab400d800e004c001802b0512001c00882650706104c12e86e9166215142ee868311c200842dd818b084a003435486a700a2125c425824125fe24ac38b8acf149238ec020405180220064341803d0bba1d7c040876913ce0bf426a91dd006a2b0456384e5149225cc306812b09b900f603e8010801b004400c86830bba36bc9558acf159a2b54406880b149227bc6a48a1f15e225cc1a5800d00ca42e44f3896b0dc618344d7812b02aa01ec26e402181a2237c02c80bb24d20082009c011000e183c01580d1051209743748b310d6217bc4858023007a175c0008afd08fe1094247848d008a237c53c8acd1dee25242d382391ad21e24119865d00b20f02001c00700320044015828904ba1ba459880130cba1e2472c80ed0a8a027c02b85dd0d06000c2dd83d5084a08f45ba883d15fa2124484805107ae019c354876902f619c2033c00700222cc46d78acf159a38ec59483a7115603cc14b4051800e1ba4091860f0a5e0144354875f1472192a028c01112121a0c6d792ab159e2b343ff8e3716522a9c3ad88ab116e0f0a001c00701a20a2407f8049034e043c0bc8193000606fc028808d1cea051c315847f1d9204240eb850306b64ec42eb4057800e00ac144825d0dd22cc4030804f884a00f2009c00700560a2412e86e9166209940be85bb084a00f402786a90d4e004c00380110a8a0974374859d07ae1e1c24b875f0ed2270402b96b723b9015e00c8011101a0bf40328461158220a4537834b01be3442027c011000e151434185dd02fa16ec13286e91b5e4aac5678acd101a202c53789ef1a922bc41a58065002605ac4b5859d0f0e1c8a01ec00700220a2435885ef1216008c2eb800115fa45fc0228acc8057001c0088019051209743748b31167e121401e865d0f123964076804f0706015c2bb802b0d4642bc9499291159e2b5440586891c6e03e43388e470ed100ae0038057007a197412e802b0a89015e0038011007a1974027838307da0974598828901da2cfc242844d0c1e015c2dd87eb03f6280471d8d491416285c56789d11da602a4328899080af001c0088019009e0e0c12e8b31051200f432e8e590f122cfc242844d0dd2151404f80570d0644fc2c09291158e2124354897311d1015e003801105122cfc012803d0cba013c307838307da097459880ed0f12121422686e9016e0f5c02a87ff0bca1a042c080672521015600896b72261013e0038011007a197459f825d1662048c027804d0aee151412d802b8022006400385770bb60a243c486e91662027c0768b3f004a1f3c01585812522274442486ad15822b0c55d87150f960d7c51f8351111214c42ae84e5099d00ae003801100320a243c486e91662027c2bb80ed1cb21a34338802b00a71ab4355876880570064008800705121e243748b31013e3964346866f146e15dc2ed80250f9e3dac5678acd0c0a29bc71b87cb2072391c1a8802b0aba1d92027c011000e0a2432e80ed090a11342dd83d50fd62dd45008e3b1092282c50b8ab31da501360248068807b001c59f828904ba1ba45988545009a0e0c02785bb007a3b7c2bb403d800e0044026804f031616ec59f802505120974132838300a6241c5988485089a183c35885ef007a01542ce8787092e015c340858100cf286c42481cd1291015e00380110bde1ac42dd8b3f004a241c5988485089a0a240a786790252052c86989371da618cc3ff8a0b11562b340814055800e241c2ea81330f7e0152027c04d009e2a9202ac68103de160440b83351c49013e0038059009a0a2412e82650706014c0498b3f004a2cc430788df016e013c04e805500ae1a040f78581102e025c19a883d1092212c14f84c912920934217819f095d015e05b86b1120e053c2f286790ae2058c75e4055800e0044144825d04ca01341c18053167e009405b8b3125264a443ff85fc80a7004400c80070a8a2cc459f8485089a1ba441486830bba44fc1a8834f0b024a445608ac71092212c3548a4912e6026c3af87690a62270417e84e501b6183406f812d05b101360038011003215145988b3f090a1134144825d0dd201342bb85db00a6109c50283db0f962aec35686ab141a2b3c898806508360cbc17e83090ed1014e003817f1061013600380110a8a2cfc012844d051209743748b310c1e05f42dd84271052241c2f786b1006e16743c38497007a0134340858113a2212455d8949141206b4769404d800e004435885ef120e05f42dd8b3f045e053c33c81290ae2052c04a862b211e3b1449b88ab021a016c3ff9103011d00f600380110b762cfc2268f5d25222b343408a0b01f900de2ea87bf20a6012c2a684d108f2374433a4025800e0044598800115fa4a8a00dc00700222cc42eb8afd1cb90066003860a80230694003c00700320172005ca3d11a1001e01b8951003201ac01b800b000e02ac00c808b0179)) (q (ReplayFast.packedGroup 6 0xc02e85bb0a8a0024341825d11b602cc2ce83d7001a4aac48992ff0d4e1aa4560883d14de38ec00a85d7002e3d6c32e8783096e100a00ac007000602cc1eb859d000a16ec12e87490f9e166431e865d07aa3c943ca88990e3d00360038011000a2cc4001805d0b76002412e87ff17462004381884f0b320f5400586a10d4e1aa4006811112121d7423883b8801b001c00880050b761514004868300061d2459f84270b02274431e8ac11c763c92005c007002215143418daf25222b3459f8909165100160038545001a167407d8011000e09740048005001a16742a286830006254400589130cba2b0453780170bae005402e400d800e0014001805d12a2003459840058022001c2a280031746001487581350b3a006400a80fa803301740014015800e01240bc83e7020d0026001800900b9004e003801118062cc449b8fc325264a8c0d6806c8017001c0018153029a011c08b87c90fdd00260038545001215dc4188011000e002460181231662000c085865d026a00341ea8015000e004400c8aad0bae10942dd85450aee176c598825d0016139430292ff255649ec42388450d5a17ca005c00700222ab42eb84250b7615dc598825d0016294c9558ac10c2a29bc71d8ed70e3d002e0038011003210942dd85770a8a1a2c346801b0e3e1c94135820b04ea004c33789bb00162b3c56a8e3b12e6090c1d3400b800e2cc4005833c8037001c00884250aee2cc45358a751a6625cc19e8d5f147a273c42380130ed1005600380110006042c2ea8c031662008c03a8b3f1d7a04bc949400d800e004400187a50216062446e80490346028c2398063167e07540a192a30a2a35aa004c007002200646018b3104ba151400188db016601842f781510b3a0f5c2dd842507aa197404a85630f2a140c2918521021a368476282f30eda00242eb8001155a3d6c04f805514e629d45388a6d167e25cc5618d411216273c0328a53113619cc3408035029e153c4da40098006436c6018023120e3e149af83c70881000e4a8800700222cc40018009001a151400d85770d4600540038831002200640ce86fd0f9e1a8c34185dd003e1c3c3d885d5233e06340758071107a05cc6988b0d005e117c56689a5143e15fc32c401b800e004400485450d061774006841300061c3c59882890036175c0008afd0de200bc8ee92ff09aa1aa43538ac1158611fc212848b091a292454481790ebe1bbc3ef87dd070628ac0f485510aae04e4069860d0c8613ba00dc007003200340018b310512242437e8813033a195c00e865d04c216ec21283d502c208f400d859d0f1e00843f9883d220638fc495819f11320d345678e37094d0086094955311c2340473a862b021a0cfc762401b80060034409801d033a1bf400f87b10baa467c019818d022a04f4038840f007100560008afd005d003600380110012000c5988b3f0a8a1a0c2c0802513a24a4441e8813033a2b04351865d1c7615dc3f5804d01422382004c00716620a240048577001a242c2a285db0046175c0008afd00360054418401b800e004400c86f10a8a03442098b310b76109419e92ff1f322b34345868d0696352454289150fbe111c22f82ab0cde110c1474015800e004400187b10012003448580230bae00045988afd05121bc400f8027002a006c23f849b12561cb497f8087159a153c34080450c3622dc2fa81650132335a00dc13d1216047c0b28f7902b601c200ac5d50f62209434884f7006606dc2a18f6d026d003600c8011000e00242bb80030e1e2cc41448b3f089a12142a280250f9e067432e800d107a39fc72d92a3159e2b34345868d1c7638dc6a48a0b134a1fac8228015113202b2006c007167e009400180090a8a15dc06082f1002a20c2004c00700062cc414480090046175c378803b009d00260038b3f004a00440038b31167e1214226800305121bf4409819d01c6241c32e85bb07aa109c3f5823d1c7e280441e85de8007001c008801916620a2412e86e90056104c0018577001a178c35185450d06006c3e780310cba1e2472c80ed013e00840048acf159a293c6a48a1f23ba019485c865905fa017c3b48a3f0352156c285861e8013004400c80070d0615dc35185e3051236bc51e90af16c61d7c48f8a2315822aec3e58a1d2172196405a855b001204ea018c0110032001c12e80030aee2cc400686a30a8a1a0c00d82890c6a16742ea802b1212104c37487bf006234c4586802f088e117c2308acf159a1ffc40586e30f96287c9c389af2172052c05a811f02aa067c552817f096100c6001883d154a004400380030aee2cc400686a304ba151434186350b3a1efc00d802b01a200c40bf81b920a6012c0af85bb084a024429a84d11d7a24ec2d98daf239a010c07288a315aa072c193815912e62d12006c0070022000c2bb802b08260a2412e86e91662151401185d700022bf4006865d0f123964076809f006e006c5298ac11c6e040201bc01100321a34009868f13ba014c185400d80060034552401380220064345868d0ce1003600382890056008c00080030aee09742a28b3115fa4a142ce87bf0baa242c068803102fe06e4829804b0a6a049c212833d01221acc2de84d11ba2225456a91cd006e04dc19389730396229402d84bf088e0422001c007002200640158413051209743748b310c1e) (q (ReplayFast.packedGroup 3 0x151400485771062000c005805c801b00140018813033a01d2005c011000e0014001879b024a007c37d919f00e21754598802903322a0c59f86a125261ffc03a80008013000c02e8011000e1514006800f0d0616ec00180050f3600240b88b310df60fa4201885b2556002c000400f800e16ec3078003000a1e6c37d802d00fe04640c58b3f0002004a006c003000a1e6c00481711a0204740dd803f001e0be408b81210d7a16c456c80b1135a05044194009800600143cd86fb0baa02cc28d80d5275500164a880070022000c02e8005001215145988425001a15dc31a82eb0b3a042c09a400d8022001c00284251662) (ReplayFast.packedGroup 1 0x80070b2d00064a880070a8a00242bb88310022001c2a2800b0d062cc400485770d464a4459f80050006003400082eb084a009c02e400b800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h106 h112 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3574,Z845,Z845⟩,⟨Z1415,Z4067,Z1415,Z1415⟩,Z2124⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2891,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z3795,Z979,Z979⟩,⟨(R u32 Z1535 32),Z4157,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2329⟩,⟨⟨Z495,(R u121 Z3142 121),Z495,Z495⟩,⟨(R u7 Z1118 7),Z3920,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1745 u106 106),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z650 6),Z3376,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1307,(R Z3994 u106 106),Z1307,Z1307⟩,(R u6 Z1923 6),Z2646⟩⟩,⟨⟨⟨Z35,Z2788,Z35,Z35⟩,⟨Z882,Z3625,Z882,Z882⟩,⟨(R Z1453 u61 61),(R Z4086 u56 56),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2209⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2931 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,Z3837,Z999,Z999⟩,Z1575,Z2382⟩,⟨⟨Z526,(R u128 Z3200 128),Z526,Z526⟩,⟨(R u71 Z1155 71),Z3938,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3425,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1344 u59 59),Z4012,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1971 7),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z3690,Z916,Z916⟩,⟨Z1478,(R Z4116 u106 106),Z1478,Z1478⟩,(R u44 Z2237 44)⟩,⟨⟨(R u65 Z403 65),(R u121 Z2974 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1045,Z3876,Z1045,Z1045⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2418 112)⟩,⟨⟨(R Z575 u108 108),(R u128 Z3247 128),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1220 57),(R Z3958 u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,Z2590⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1370,Z4030,Z1370,Z1370⟩,Z2005,Z2693⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2843,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z3746,Z949,Z949⟩,⟨(R u32 Z1497 32),Z4134,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2303⟩,⟨⟨Z443,Z3050,Z443,Z443⟩,⟨(R u6 Z1076 6),Z3902,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1687,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨(R u121 Z1258 121),Z3976,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2623⟩,⟨⟨(R u1 Z802 1),Z3545,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u32 Z1386 32),Z4048,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u57 Z2074 57),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3589,Z856,Z856⟩,⟨(R Z1422 u96 96),Z4072,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R u44 Z2132 44)⟩,⟨⟨(R u71 Z308 71),Z2898,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z3806,Z984,Z984⟩,⟨(R u32 Z1540 32),Z4161,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2339⟩,⟨⟨Z504,(R u121 Z3149 121),Z504,Z504⟩,⟨(R u7 Z1126 7),Z3926,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1754,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z661 70),Z3384,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z3998,Z1312,Z1312⟩,(R u70 Z1938 70),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2793,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3633,Z892,Z892⟩,⟨Z1457,(R Z4102 u106 106),Z1457,Z1457⟩,(R Z2217 u108 108)⟩,⟨⟨(R u1 Z370 1),(R u121 Z2935 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3858,Z1003,Z1003⟩,(R Z1581 u96 96),Z2398⟩,⟨⟨(R u44 Z534 44),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u32 Z1168 32),Z3944,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1796,Z2568⟩,⟨⟨(R u7 Z697 7),Z3441,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1348 u59 59),Z4016,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1977 7),Z2681⟩⟩,⟨⟨⟨Z163,Z2823,Z163,Z163⟩,⟨Z926,Z3710,Z926,Z926⟩,⟨(R u32 Z1482 32),(R Z4120 u106 106),(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R u44 Z2245 44) u48 48)⟩,⟨⟨(R u65 Z411 65),(R u121 Z2981 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z3880,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨(R Z579 u108 108),(R u128 Z3292 128),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1229 57),Z3962,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1849 u108 108),Z2594⟩,⟨⟨Z735,Z3505,Z735,Z735⟩,⟨Z1374,Z4034,Z1374,Z1374⟩,(R u112 Z2042 112),Z2697⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2847,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z953,Z3763,Z953,Z953⟩,⟨Z1513,Z4138,Z1513,Z1513⟩,Z2309⟩,⟨⟨Z459,(R u128 Z3083 128),Z459,Z459⟩,⟨(R u70 Z1091 70),Z3906,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨Z619,Z3325,Z619,Z619⟩,⟨Z1269,Z3980,Z1269,Z1269⟩,Z1886,Z2627⟩,⟨⟨(R u1 Z809 1),Z3553,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1390,Z4053,Z1390,Z1390⟩,(R u57 Z2081 57),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2777 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3613,Z866,Z866⟩,⟨(R Z1427 u96 96),Z4076,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R u44 Z2171 44)⟩,⟨⟨(R u71 Z312 71),(R u128 Z2903 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z3817,Z989,Z989⟩,⟨Z1547,Z4165,Z1547,Z1547⟩,(R u112 Z2357 112)⟩,⟨⟨Z512,Z3178,Z512,Z512⟩,⟨(R u71 Z1139 71),Z3930,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,Z2542⟩,⟨⟨(R u70 Z670 70),Z3390,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1318,Z4004,Z1318,Z1318⟩,(R u70 Z1947 70),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2800,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3645,Z897,Z897⟩,⟨Z1462,Z4107,Z1462,Z1462⟩,(R Z2221 u108 108)⟩,⟨⟨(R u1 Z382 1),(R u121 Z2939 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z3862,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1585 u96 96),(R u112 Z2409 112)⟩,⟨⟨Z554,(R (R Z3237 u59 59) u61 61),Z554,Z554⟩,⟨Z1193,Z3948,Z1193,Z1193⟩,Z1822,Z2579⟩,⟨⟨(R u7 Z704 7),Z3447,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1356,(R Z4021 u106 106),Z1356,Z1356⟩,(R u71 Z1993 71),Z2685⟩⟩,⟨⟨⟨Z190,Z2834,Z190,Z190⟩,⟨Z933,Z3725,Z933,Z933⟩,⟨Z1487,Z4125,Z1487,Z1487⟩,Z2283⟩,⟨⟨Z424,(R u121 Z3028 121),Z424,Z424⟩,⟨(R u6 Z1060 6),Z3884,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2434⟩,⟨⟨Z596,(R u128 (R u112 Z3298 112) 128),Z596,Z596⟩,⟨(R u57 Z1235 57),Z3968,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,Z2607⟩,⟨⟨(R Z761 u48 48),Z3512,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1378,Z4039,Z1378,Z1378⟩,Z2049,Z2701⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z960,Z3780,Z960,Z960⟩,⟨Z1525,(R Z4149 u56 56),Z1525,Z1525⟩,Z2317⟩,⟨⟨(R Z473 u106 106),(R u128 Z3091 128),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1099 70),Z3910,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,(R u57 Z2499 57)⟩,⟨⟨(R Z628 u69 69),Z3335,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1275,Z3984,Z1275,Z1275⟩,Z1895,Z2633⟩,⟨⟨(R u65 Z826 65),Z3560,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u32 Z1394 32),Z4058,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u121 Z2104 121),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3617,Z875,Z875⟩,⟨Z1439,Z4081,Z1439,Z1439⟩,Z2181⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z993,Z3825,Z993,Z993⟩,Z1553,Z2365⟩,⟨⟨Z521,(R (R Z3182 u61 61) u64 64),Z521,Z521⟩,⟨(R u71 Z1148 71),Z3934,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1778,Z2554⟩,⟨⟨(R u70 Z677 70),Z3413,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1322,(R Z4008 u56 56),Z1322,Z1322⟩,Z1952,(R Z2673 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2804,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3663,Z903,Z903⟩,⟨Z1471,Z4111,Z1471,Z1471⟩,(R u44 Z2227 44)⟩,⟨⟨Z391,(R u121 Z2943 121),Z391,Z391⟩,⟨Z1037,Z3868,Z1037,Z1037⟩,(R u32 Z1608 32),(R u112 Z2413 112)⟩,⟨⟨Z559,(R u128 Z3243 128),Z559,Z559⟩,⟨(R Z1213 u96 96),Z3952,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1831,Z2583⟩,⟨⟨(R u71 Z717 71),Z3469,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1365,Z4026,Z1365,Z1365⟩,(R u71 Z2000 71),Z2689⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2838,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3733,Z942,Z942⟩,⟨(R u32 Z1492 32),Z4129,(R u32 Z1492 32),(R u32 Z1492 32)⟩,(R Z2297 u61 61)⟩,⟨⟨Z434,(R u121 Z3038 121),Z434,Z434⟩,⟨(R u6 Z1069 6),Z3896,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u112 Z2470 112)⟩,⟨⟨(R Z604 u5 5),(R u128 (R u112 Z3307 112) 128),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u121 Z1251 121),(R Z3972 u56 56),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),(R Z2616 u59 59)⟩,⟨⟨(R Z786 u96 96),Z3521,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R u32 Z1382 32),(R Z4044 u56 56),(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2064,Z2707⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2858,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z973,Z3786,Z973,Z973⟩,⟨(R Z1530 u96 96),Z4153,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2325⟩,⟨⟨Z481,(R u121 Z3132 121),Z481,Z481⟩,⟨Z1105,Z3916,Z1105,Z1105⟩,(R Z1741 u106 106),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3352,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z3988,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1903 u69 69),Z2642⟩,⟨⟨(R u65 Z834 65),Z3568,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,(R Z2112 u106 106),Z2750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z3575,Z847,Z847⟩,⟨Z1416,Z4068,Z1416,Z1416⟩,Z2126⟩,⟨⟨(R u71 Z301 71),Z2892,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z3801,Z980,Z980⟩,⟨(R u32 Z1537 32),(R Z4158 u56 56),(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2335⟩,⟨⟨Z496,(R u121 Z3143 121),Z496,Z496⟩,⟨(R u7 Z1120 7),Z3921,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z651 6),Z3378,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1308,Z3995,Z1308,Z1308⟩,(R u6 Z1924 6),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2790,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3627,Z884,Z884⟩,⟨(R Z1454 u61 61),Z4087,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2211⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2932 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,Z3839,Z1000,Z1000⟩,Z1576,Z2394⟩,⟨⟨Z527,Z3209,Z527,Z527⟩,⟨(R u71 Z1156 71),Z3941,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3427,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1345 u59 59),Z4013,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1973 7),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2819,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3706,Z919,Z919⟩,⟨Z1479,(R Z4117 u106 106),Z1479,Z1479⟩,(R u44 Z2238 44)⟩,⟨⟨(R u65 Z405 65),(R u121 Z2976 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z3877,Z1048,Z1048⟩,(R (R u32 Z1613 32) u64 64),Z2419⟩,⟨⟨(R Z576 u108 108),Z3256,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1223 57),Z3959,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1846 u108 108),Z2591⟩,⟨⟨(R u71 Z729 71),Z3495,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1371,Z4031,Z1371,Z1371⟩,(R (R Z2035 u48 48) u56 56),Z2694⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2844,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z3752,Z950,Z950⟩,⟨Z1499,Z4135,Z1499,Z1499⟩,Z2304⟩,⟨⟨Z448,Z3052,Z448,Z448⟩,⟨(R u6 Z1077 6),Z3903,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,⟨(R u121 Z1260 121),Z3977,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,Z2624⟩,⟨⟨(R u1 Z804 1),Z3546,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u32 Z1387 32),Z4049,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2076 57),(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2770,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3591,Z858,Z858⟩,⟨(R Z1423 u96 96),(R Z4073 u56 56),(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2135⟩,⟨⟨(R u71 Z309 71),(R u128 Z2899 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z3810,Z985,Z985⟩,⟨(R u32 Z1541 32),(R Z4162 u56 56),(R u32 Z1541 32),(R u32 Z1541 32)⟩,Z2346⟩,⟨⟨Z506,(R u121 Z3150 121),Z506,Z506⟩,⟨(R u7 Z1127 7),Z3927,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z664 70),Z3385,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1315,Z4001,Z1315,Z1315⟩,(R u70 Z1940 70),Z2655⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2794,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3635,Z894,Z894⟩,⟨Z1458,Z4103,Z1458,Z1458⟩,(R Z2218 u108 108)⟩,⟨⟨(R u1 Z373 1),(R u121 Z2936 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3859,Z1004,Z1004⟩,(R Z1582 u96 96),Z2399⟩,⟨⟨(R u44 Z540 44),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u32 Z1174 32),Z3945,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1797,Z2570⟩,⟨⟨(R u7 Z700 7),Z3443,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1353,Z4017,Z1353,Z1353⟩,(R u7 Z1978 7),Z2682⟩⟩,⟨⟨⟨Z187,Z2824,Z187,Z187⟩,⟨Z928,Z3713,Z928,Z928⟩,⟨(R u32 Z1484 32),(R Z4121 u106 106),(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R u44 Z2248 44) u48 48)⟩,⟨⟨(R u65 Z412 65),(R Z2998 u106 106),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1055 u69 69),Z3881,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨Z580,(R u128 (R u112 Z3293 112) 128),Z580,Z580⟩,⟨(R u57 Z1231 57),Z3965,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1850 u108 108),Z2595⟩,⟨⟨Z739,Z3508,Z739,Z739⟩,⟨Z1375,Z4036,Z1375,Z1375⟩,Z2043,Z2698⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2849,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z955,Z3775,Z955,Z955⟩,⟨Z1514,Z4139,Z1514,Z1514⟩,Z2311⟩,⟨⟨(R Z469 u106 106),(R u128 Z3085 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1093 70),Z3907,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u57 Z2493 57)⟩,⟨⟨Z622,Z3327,Z622,Z622⟩,⟨Z1270,Z3981,Z1270,Z1270⟩,Z1889,Z2629⟩,⟨⟨(R u1 Z811 1),Z3555,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1391,Z4054,Z1391,Z1391⟩,(R u57 Z2083 57),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3614,Z868,Z868⟩,⟨Z1428,Z4078,Z1428,Z1428⟩,(R u44 Z2175 44)⟩,⟨⟨(R u71 Z313 71),Z2904,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z3820,Z990,Z990⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,(R u112 Z2358 112)⟩,⟨⟨Z513,(R (R (R Z3179 u58 58) u61 61) u64 64),Z513,Z513⟩,⟨(R u71 Z1142 71),(R Z3931 u56 56),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,Z2545⟩,⟨⟨(R u70 Z673 70),Z3408,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1319,Z4005,Z1319,Z1319⟩,(R u70 Z1949 70),Z2662⟩⟩,⟨⟨⟨Z88,Z2801,Z88,Z88⟩,⟨Z898,Z3651,Z898,Z898⟩,⟨Z1465,Z4108,Z1465,Z1465⟩,Z2222⟩,⟨⟨(R u1 Z383 1),(R u121 Z2940 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,Z3863,Z1032,Z1032⟩,Z1586,(R u112 Z2410 112)⟩,⟨⟨Z555,(R u128 Z3239 128),Z555,Z555⟩,⟨Z1196,Z3949,Z1196,Z1196⟩,Z1826,Z2580⟩,⟨⟨(R u7 Z706 7),Z3456,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1357,Z4022,Z1357,Z1357⟩,(R u71 Z1994 71),Z2686⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2835,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3727,Z935,Z935⟩,⟨Z1488,Z4126,Z1488,Z1488⟩,Z2287⟩,⟨⟨Z425,(R u121 Z3029 121),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3885,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z599,(R u128 Z3301 128),Z599,Z599⟩,⟨Z1237,Z3969,Z1237,Z1237⟩,Z1864,Z2610⟩,⟨⟨(R u112 Z769 112),Z3515,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1379,Z4041,Z1379,Z1379⟩,(R u112 Z2051 112),Z2703⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2855,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3782,Z963,Z963⟩,⟨Z1526,Z4150,Z1526,Z1526⟩,Z2320⟩,⟨⟨Z474,Z3093,Z474,Z474⟩,⟨(R u70 Z1100 70),Z3911,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,(R u57 Z2502 57)⟩,⟨⟨Z633,Z3339,Z633,Z633⟩,⟨Z1277,Z3985,Z1277,Z1277⟩,(R Z1900 u69 69),Z2638⟩,⟨⟨(R u65 Z828 65),Z3563,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1395,(R Z4059 u56 56),Z1395,Z1395⟩,(R u121 Z2106 121),Z2747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2785,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3619,Z876,Z876⟩,⟨(R Z1450 u61 61),Z4083,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z3830,Z995,Z995⟩,Z1571,(R u112 Z2369 112)⟩,⟨⟨Z522,(R (R Z3183 u58 58) u61 61),Z522,Z522⟩,⟨(R u71 Z1150 71),Z3935,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1780,Z2557⟩,⟨⟨(R u70 Z679 70),Z3415,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1327,Z4009,Z1327,Z1327⟩,Z1958,Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3665,Z905,Z905⟩,⟨Z1475,Z4112,Z1475,Z1475⟩,(R u44 Z2231 44)⟩,⟨⟨(R u65 Z396 65),(R u121 Z2944 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z3873,Z1039,Z1039⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2414 112)⟩,⟨⟨Z561,(R u128 Z3244 128),Z561,Z561⟩,⟨(R Z1214 u96 96),Z3955,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1832,Z2586⟩,⟨⟨(R u71 Z720 71),Z3470,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1367,Z4027,Z1367,Z1367⟩,(R u71 Z2002 71),Z2690⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2839,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,Z3735,Z945,Z945⟩,⟨(R u32 Z1493 32),Z4130,(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R Z2299 u61 61)⟩,⟨⟨Z437,(R u121 Z3039 121),Z437,Z437⟩,⟨(R u6 Z1071 6),Z3897,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1681 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z607,(R u128 (R Z3312 u96 96) 128),Z607,Z607⟩,⟨(R u121 Z1252 121),Z3973,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),(R Z2618 u59 59)⟩,⟨⟨Z792,Z3522,Z792,Z792⟩,⟨Z1383,Z4045,Z1383,Z1383⟩,(R u57 Z2067 57),Z2713⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z2887 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3787,Z975,Z975⟩,⟨(R Z1531 u96 96),(R Z4154 u56 56),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2326⟩,⟨⟨Z484,(R u121 Z3136 121),Z484,Z484⟩,⟨Z1110,(R Z3917 u106 106),Z1110,Z1110⟩,Z1742,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z644 6),Z3372,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),Z3991,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1905,Z2643⟩,⟨⟨(R u65 Z835 65),Z3569,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1409,Z4063,Z1409,Z1409⟩,(R u44 Z2118 44),Z2751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2760,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3577,Z849,Z849⟩,⟨Z1417,Z4070,Z1417,Z1417⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 Z302 71),(R u128 Z2893 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3803,Z981,Z981⟩,⟨(R u32 Z1538 32),Z4159,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2336⟩,⟨⟨Z501,(R u121 Z3144 121),Z501,Z501⟩,⟨(R u7 Z1122 7),Z3922,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z653 6),Z3380,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1309,Z3996,Z1309,Z1309⟩,(R u6 Z1925 6),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2791,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3629,Z886,Z886⟩,⟨Z1455,Z4088,Z1455,Z1455⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2933 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,Z3841,Z1001,Z1001⟩,Z1578,Z2395⟩,⟨⟨Z528,Z3211,Z528,Z528⟩,⟨Z1158,Z3942,Z1158,Z1158⟩,Z1794,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3434,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1346 u59 59),Z4014,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),Z2679⟩⟩,⟨⟨⟨Z161,Z2820,Z161,Z161⟩,⟨Z921,Z3707,Z921,Z921⟩,⟨Z1480,(R Z4118 u106 106),Z1480,Z1480⟩,(R u44 Z2239 44)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2977 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z3878,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2420⟩,⟨⟨(R Z577 u108 108),Z3257,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1225 57),Z3960,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1847 u108 108),Z2592⟩,⟨⟨(R u71 Z730 71),Z3498,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1372,Z4032,Z1372,Z1372⟩,(R u112 Z2039 112),Z2695⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2845,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3756,Z951,Z951⟩,⟨Z1500,(R Z4136 u56 56),Z1500,Z1500⟩,Z2306⟩,⟨⟨Z450,(R u44 Z3072 44),Z450,Z450⟩,⟨(R u70 Z1086 70),Z3904,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨(R u121 Z1261 121),Z3978,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,Z2625⟩,⟨⟨(R u1 Z806 1),Z3547,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u32 Z1388 32),Z4051,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2078 57),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3593,Z860,Z860⟩,⟨(R Z1424 u96 96),Z4074,(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z310 71),(R u128 Z2900 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z3811,Z986,Z986⟩,⟨(R u32 Z1543 32),(R Z4163 u56 56),(R u32 Z1543 32),(R u32 Z1543 32)⟩,Z2348⟩,⟨⟨Z507,Z3155,Z507,Z507⟩,⟨(R u7 Z1129 7),Z3928,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2537⟩,⟨⟨(R u70 Z667 70),Z3386,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1316,Z4002,Z1316,Z1316⟩,(R u70 Z1941 70),Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2796,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3641,Z895,Z895⟩,⟨Z1459,Z4104,Z1459,Z1459⟩,(R Z2219 u108 108)⟩,⟨⟨(R u1 Z376 1),(R u121 Z2937 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3860,Z1022,Z1022⟩,(R Z1583 u96 96),Z2401⟩,⟨⟨(R u44 Z543 44),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1186 u56 56),Z3946,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1798,Z2571⟩,⟨⟨(R u7 Z701 7),Z3445,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1354,Z4018,Z1354,Z1354⟩,(R u71 Z1988 71),Z2683⟩⟩,⟨⟨⟨Z188,(R Z2829 u56 56),Z188,Z188⟩,⟨Z929,Z3716,Z929,Z929⟩,⟨(R u32 Z1485 32),(R Z4122 u106 106),(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2276⟩,⟨⟨Z417,(R u121 Z3026 121),Z417,Z417⟩,⟨(R Z1056 u69 69),Z3882,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2425⟩,⟨⟨Z583,(R u128 Z3295 128),Z583,Z583⟩,⟨(R u57 Z1232 57),Z3966,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1851 u108 108),Z2598⟩,⟨⟨(R u32 Z745 32),Z3509,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1376 32),(R Z4037 u106 106),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u112 Z2045 112),Z2699⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2850,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3776,Z957,Z957⟩,⟨Z1516,Z4147,Z1516,Z1516⟩,Z2313⟩,⟨⟨(R Z471 u106 106),Z3087,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u70 Z1095 70),Z3908,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,(R u57 Z2496 57)⟩,⟨⟨Z625,Z3328,Z625,Z625⟩,⟨Z1271,Z3982,Z1271,Z1271⟩,Z1890,Z2630⟩,⟨⟨(R u65 Z821 65),Z3557,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1392 32),Z4056,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2086,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3615,Z872,Z872⟩,⟨Z1429,(R Z4079 u106 106),Z1429,Z1429⟩,(R u44 Z2177 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z991,Z3823,Z991,Z991⟩,⟨Z1550,Z4167,Z1550,Z1550⟩,(R u112 Z2359 112)⟩,⟨⟨Z516,(R (R (R Z3180 u58 58) u61 61) u64 64),Z516,Z516⟩,⟨(R u71 Z1144 71),(R Z3932 u56 56),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1775,Z2548⟩,⟨⟨(R u70 Z674 70),Z3410,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1320,Z4006,Z1320,Z1320⟩,(R u70 Z1950 70),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2802,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3654,Z900,Z900⟩,⟨Z1466,(R Z4109 u56 56),Z1466,Z1466⟩,(R u44 Z2225 44)⟩,⟨⟨(R u1 Z385 1),(R u121 Z2941 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,Z3864,Z1034,Z1034⟩,(R u32 Z1589 32),(R u112 Z2411 112)⟩,⟨⟨Z556,(R u128 Z3241 128),Z556,Z556⟩,⟨Z1202,Z3950,Z1202,Z1202⟩,Z1828,Z2581⟩,⟨⟨Z709,Z3458,Z709,Z709⟩,⟨Z1358,Z4023,Z1358,Z1358⟩,(R u71 Z1997 71),Z2687⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2836,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3729,Z937,Z937⟩,⟨Z1490,Z4127,Z1490,Z1490⟩,Z2289⟩,⟨⟨Z431,(R u121 Z3036 121),Z431,Z431⟩,⟨(R u6 Z1065 6),Z3886,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1675 65),(R u112 Z2465 112)⟩,⟨⟨(R Z601 u5 5),(R u128 (R u112 Z3302 112) 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1246 121),Z3970,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1866,Z2613⟩,⟨⟨(R u112 Z772 112),Z3517,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R u32 Z1380 32),Z4042,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u112 Z2054 112),Z2704⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2856,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z3783,Z964,Z964⟩,⟨(R Z1528 u96 96),Z4151,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2323⟩,⟨⟨Z477,(R u128 Z3096 128),Z477,Z477⟩,⟨(R u70 Z1102 70),Z3912,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z635 6),Z3341,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1291 u58 58),Z3986,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨(R u65 Z830 65),Z3564,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,(R u121 Z2107 121),Z2748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3620,Z878,Z878⟩,⟨(R Z1451 u61 61),Z4084,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2188⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z996,Z3833,Z996,Z996⟩,Z1572,(R u112 Z2371 112)⟩,⟨⟨Z524,(R (R Z3184 u58 58) u64 64),Z524,Z524⟩,⟨(R u71 Z1152 71),Z3936,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2560⟩,⟨⟨Z682,Z3422,Z682,Z682⟩,⟨Z1333,Z4010,Z1333,Z1333⟩,(R u7 Z1967 7),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3668,Z907,Z907⟩,⟨Z1476,(R Z4113 u106 106),Z1476,Z1476⟩,(R u44 Z2232 44)⟩,⟨⟨(R u65 Z399 65),(R u121 Z2945 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z3874,Z1041,Z1041⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2415 112)⟩,⟨⟨Z565,(R u128 Z3245 128),Z565,Z565⟩,⟨(R Z1215 u96 96),Z3956,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1835,Z2588⟩,⟨⟨(R u71 Z723 71),Z3472,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1368,(R Z4028 u56 56),Z1368,Z1368⟩,(R u71 Z2003 71),Z2691⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2840,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z3737,Z947,Z947⟩,⟨(R u32 Z1494 32),Z4131,(R u32 Z1494 32),(R u32 Z1494 32)⟩,(R Z2301 u61 61)⟩,⟨⟨Z440,(R u121 Z3040 121),Z440,Z440⟩,⟨(R u6 Z1073 6),Z3898,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,⟨(R u121 Z1255 121),Z3974,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1876 u5 5),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3524,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1384,Z4046,Z1384,Z1384⟩,(R u57 Z2070 57),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2888,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3789,Z976,Z976⟩,⟨(R Z1533 u96 96),Z4155,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2327⟩,⟨⟨Z490,(R u121 Z3137 121),Z490,Z490⟩,⟨(R u7 Z1113 7),(R Z3918 u106 106),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1743 u106 106),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z647 6),Z3373,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),Z3992,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2644⟩,⟨⟨(R u65 Z837 65),Z3570,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1410,Z4065,Z1410,Z1410⟩,(R u44 Z2121 44),Z2752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3579,Z854,Z854⟩,⟨Z1421,Z4071,Z1421,Z1421⟩,(R u44 Z2130 44)⟩,⟨⟨(R u71 Z303 71),(R u128 Z2896 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z3805,Z982,Z982⟩,⟨(R u32 Z1539 32),Z4160,(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2337⟩,⟨⟨Z503,(R u121 Z3148 121),Z503,Z503⟩,⟨(R u7 Z1124 7),Z3925,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,(R u121 Z2529 121)⟩,⟨⟨Z656,Z3382,Z656,Z656⟩,⟨Z1310,Z3997,Z1310,Z1310⟩,(R u70 Z1935 70),Z2650⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2792,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3632,Z889,Z889⟩,⟨Z1456,Z4089,Z1456,Z1456⟩,Z2216⟩,⟨⟨Z368,(R u121 Z2934 121),Z368,Z368⟩,⟨Z1002,Z3854,Z1002,Z1002⟩,Z1579,Z2396⟩,⟨⟨(R u44 Z531 44),Z3231,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1163,Z3943,Z1163,Z1163⟩,Z1795,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3437,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1347 u59 59),Z4015,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨Z162,Z2821,Z162,Z162⟩,⟨Z925,Z3708,Z925,Z925⟩,⟨Z1481,(R (R Z4119 u56 56) u106 106),Z1481,Z1481⟩,(R u44 Z2243 44)⟩,⟨⟨(R u65 Z409 65),(R u121 Z2979 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z3879,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2421⟩,⟨⟨(R Z578 u108 108),Z3263,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1226 57),Z3961,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,Z2593⟩,⟨⟨(R u71 Z732 71),Z3501,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1373,Z4033,Z1373,Z1373⟩,Z2040,Z2696⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2846,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3757,Z952,Z952⟩,⟨Z1512,Z4137,Z1512,Z1512⟩,Z2307⟩,⟨⟨Z453,(R (R (R Z3074 u58 58) u59 59) u64 64),Z453,Z453⟩,⟨(R u70 Z1089 70),Z3905,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2488⟩,⟨⟨Z618,Z3323,Z618,Z618⟩,⟨Z1263,Z3979,Z1263,Z1263⟩,Z1884,Z2626⟩,⟨⟨(R u1 Z808 1),Z3550,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1389,(R Z4052 u106 106),Z1389,Z1389⟩,(R u57 Z2080 57),Z2728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2776 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3596,Z863,Z863⟩,⟨(R Z1426 u96 96),Z4075,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2170⟩,⟨⟨(R u71 Z311 71),(R u128 Z2902 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z987,Z3816,Z987,Z987⟩,⟨(R u32 Z1544 32),(R Z4164 u56 56),(R u32 Z1544 32),(R u32 Z1544 32)⟩,(R Z2351 u48 48)⟩,⟨⟨Z510,Z3158,Z510,Z510⟩,⟨(R u7 Z1130 7),Z3929,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,Z2541⟩,⟨⟨(R u70 Z668 70),Z3388,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1317,Z4003,Z1317,Z1317⟩,(R u70 Z1944 70),Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2797,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3644,Z896,Z896⟩,⟨Z1460,Z4106,Z1460,Z1460⟩,(R Z2220 u108 108)⟩,⟨⟨(R u1 Z379 1),(R u121 Z2938 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z3861,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1584 u96 96),(R Z2404 u48 48)⟩,⟨⟨Z548,(R (R Z3236 u59 59) u64 64),Z548,Z548⟩,⟨Z1190,Z3947,Z1190,Z1190⟩,Z1799,Z2578⟩,⟨⟨(R u7 Z703 7),Z3446,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1355,Z4020,Z1355,Z1355⟩,(R u71 Z1991 71),Z2684⟩⟩,⟨⟨⟨Z189,Z2833,Z189,Z189⟩,⟨Z931,Z3719,Z931,Z931⟩,⟨Z1486,Z4123,Z1486,Z1486⟩,Z2278⟩,⟨⟨Z421,(R u121 Z3027 121),Z421,Z421⟩,⟨Z1057,Z3883,Z1057,Z1057⟩,Z1661,Z2427⟩,⟨⟨Z590,(R u128 (R u112 Z3296 112) 128),Z590,Z590⟩,⟨(R u57 Z1234 57),Z3967,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2601⟩,⟨⟨(R u32 Z751 32),Z3510,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1377,Z4038,Z1377,Z1377⟩,(R u112 Z2048 112),Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2853,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z958,Z3778,Z958,Z958⟩,⟨Z1517,Z4148,Z1517,Z1517⟩,Z2315⟩,⟨⟨(R Z472 u106 106),(R u128 Z3089 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1097 70),Z3909,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3333,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1274,Z3983,Z1274,Z1274⟩,Z1892,Z2632⟩,⟨⟨(R u65 Z824 65),Z3559,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1393 32),Z4057,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u121 Z2102 121),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3616,Z873,Z873⟩,⟨Z1430,Z4080,Z1430,Z1430⟩,(R u44 Z2179 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z3824,Z992,Z992⟩,Z1552,Z2363⟩,⟨⟨Z519,(R (R (R Z3181 u58 58) u61 61) u64 64),Z519,Z519⟩,⟨(R u71 Z1146 71),Z3933,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1777,Z2553⟩,⟨⟨(R u70 Z676 70),Z3412,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1321,(R Z4007 u56 56),Z1321,Z1321⟩,(R u70 Z1951 70),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3661,Z902,Z902⟩,⟨Z1468,Z4110,Z1468,Z1468⟩,(R u44 Z2226 44)⟩,⟨⟨(R u1 Z386 1),(R u121 Z2942 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z3866,Z1035,Z1035⟩,(R u32 Z1601 32),(R u112 Z2412 112)⟩,⟨⟨Z558,(R u128 Z3242 128),Z558,Z558⟩,⟨(R Z1210 u96 96),Z3951,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1829,Z2582⟩,⟨⟨(R u71 Z714 71),Z3467,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1360,Z4025,Z1360,Z1360⟩,(R u71 Z1999 71),Z2688⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2837,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3732,Z939,Z939⟩,⟨Z1491,(R Z4128 u56 56),Z1491,Z1491⟩,Z2291⟩,⟨⟨Z433,(R u121 Z3037 121),Z433,Z433⟩,⟨(R u6 Z1067 6),Z3895,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R Z602 u5 5),(R u128 (R u112 Z3304 112) 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1249 121),(R Z3971 u56 56),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1869,(R Z2615 u59 59)⟩,⟨⟨(R u112 Z778 112),Z3519,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R u32 Z1381 32),Z4043,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2060,Z2706⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2857,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3784,Z972,Z972⟩,⟨(R Z1529 u96 96),Z4152,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2324⟩,⟨⟨Z480,(R Z3102 u108 108),Z480,Z480⟩,⟨(R u70 Z1103 70),Z3915,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z638 6),Z3351,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1292 u58 58),Z3987,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1902 u69 69),Z2641⟩,⟨⟨(R u65 Z832 65),Z3566,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1404,Z4061,Z1404,Z1404⟩,(R u121 Z2109 121),Z2749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3623,Z880,Z880⟩,⟨(R Z1452 u61 61),Z4085,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2930 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3835,Z998,Z998⟩,Z1573,(R Z2380 u106 106)⟩,⟨⟨Z525,(R u128 Z3199 128),Z525,Z525⟩,⟨(R u71 Z1153 71),Z3937,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R Z2562 u58 58)⟩,⟨⟨Z686,Z3424,Z686,Z686⟩,⟨Z1336,Z4011,Z1336,Z1336⟩,(R u7 Z1968 7),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z3670,Z913,Z913⟩,⟨Z1477,(R Z4114 u106 106),Z1477,Z1477⟩,(R u44 Z2233 44)⟩,⟨⟨(R u65 Z402 65),(R u121 Z2973 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z3875,Z1043,Z1043⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2416 112)⟩,⟨⟨Z570,(R u128 Z3246 128),Z570,Z570⟩,⟨Z1216,(R Z3957 u106 106),Z1216,Z1216⟩,Z1837,Z2589⟩,⟨⟨(R u71 Z726 71),Z3488,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1369,Z4029,Z1369,Z1369⟩,(R u71 Z2004 71),Z2692⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z948,Z3739,Z948,Z948⟩,⟨(R u32 Z1496 32),Z4133,(R u32 Z1496 32),(R u32 Z1496 32)⟩,(R Z2302 u61 61)⟩,⟨⟨Z442,(R u121 Z3041 121),Z442,Z442⟩,⟨(R u6 Z1074 6),Z3901,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1684 65),(R u112 Z2476 112)⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨(R u121 Z1257 121),Z3975,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1879,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3525,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1385,Z4047,Z1385,Z1385⟩,(R u57 Z2072 57),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u128 Z2890 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3792,Z977,Z977⟩,⟨Z1534,Z4156,Z1534,Z1534⟩,Z2328⟩,⟨⟨Z493,(R u121 Z3138 121),Z493,Z493⟩,⟨(R u7 Z1116 7),Z3919,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1744 u106 106),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z648 6),Z3375,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1306,(R Z3993 u106 106),Z1306,Z1306⟩,(R u6 Z1915 6),Z2645⟩,⟨⟨Z840,Z3572,Z840,Z840⟩,⟨Z1411,(R Z4066 u106 106),Z1411,Z1411⟩,Z2122,Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
