import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2462271 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 16107315312) (lf 11745419427) (lf 11745419427)) (lf 869298094524989600) (lf 12913288357382577569822)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 119859653066816) (lf 12819243183) (lf 12819243183)) (lf 99135754491495030974873608) (lf 13208364209366475784230)) (node (node (lf 118208171548823) (lf 3309935) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 16040845519) (lf 8389435469)) (node (node (lf 6375612447) (lf 16912523388) (lf 6375612447) (lf 6375612447)) (lf 106115557138605) (lf 119311441764553) (lf 16712007896))) (node (node (node (lf 73733) (lf 3162391) (lf 73733) (lf 73733)) (node (lf 15637815463) (lf 126454038577176) (lf 15637815463) (lf 15637815463)) (lf 46734412161093) (lf 14967087313)) (node (node (lf 1812111379) (lf 3539273) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 138551887888456) (lf 16174817457) (lf 16174817457)) (lf 7969930299079227113608) (lf 66528037642341)) (node (node (lf 84628054252196339615170568) (lf 3539321) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953526455) (lf 5704933443) (lf 69826438291535)) (node (node (lf 8191210140627843104918) (lf 12886007872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956091) (lf 14564270233) (lf 2072701))) (node (node (node (lf 1630343) (lf 3244321) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 46731190542357) (lf 3473751) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608782372) (lf 136353804124246) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 16175145189)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594008) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 6644080675) (lf 16107233392) (lf 6644080675) (lf 6644080675)) (lf 106115691372703) (lf 14967070875) (lf 8523849849))) (node (node (node (lf 1286277) (lf 3375413) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 139650191573046) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 15571132612)) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 128658296356966) (lf 34638307680279) (lf 34638307680279)) (lf 1695823) (lf 58830516477995)) (node (node (lf 4093878293) (lf 14228168788) (lf 4093878293) (lf 4093878293)) (lf 68723839311931) (lf 122060287959190) (lf 132507124957392)) (node (node (lf 99517413499043) (lf 12886089792) (lf 99517413499043) (lf 99517413499043)) (lf 4362575905) (lf 16980353237) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 16912621692) (lf 15503581351) (lf 15503581351)) (lf 6644342851) (lf 14967070879)) (node (node (lf 927837191354318982) (lf 3195197) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 131954281152576) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 130857454854310)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558553) (lf 114912858317001) (lf 13429788193593710182444)) (node (node (lf 6375596055) (lf 1187847) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 16711885015) (lf 136904768684216))) (node (node (node (lf 1122437) (lf 3375385) (lf 1122437) (lf 1122437)) (node (lf 12416589989) (lf 138548666662936) (lf 12416589989) (lf 12416589989)) (lf 112713432342723) (lf 14832836817)) (node (node (lf 3422740499) (lf 3178833) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 84122774184073) (lf 3359103) (lf 84122774184073) (lf 84122774184073)) (lf 16711622839) (lf 5839151123) (lf 132507192090855)) (node (node (lf 10805829789) (lf 14228185172) (lf 10805829789) (lf 10805829789)) (lf 34638576148527) (lf 1794139) (lf 16980353213))) (node (node (node (lf 13490135177) (lf 3227941) (lf 13490135177) (lf 13490135177)) (node (lf 102816082649251) (lf 102266795671606) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464596172608667668) (lf 126458467762266) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 630859) (lf 136905372803273)) (node (node (lf 50031738740763) (lf 10201636888) (lf 50031738740763) (lf 50031738740763)) (lf 34638576115755) (lf 118761551593620) (lf 9372026984762365821102)) (node (node (lf 87650737709102135901454371) (lf 16912539772) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911309471) (lf 68725718605909) (lf 8523817025))) (node (node (node (lf 1679533) (lf 3506485) (lf 1679533) (lf 1679533)) (node (lf 846773498580123812) (lf 117660227125306) (lf 846773498580123812) (lf 846773498580123812)) (lf 127008023109831) (lf 127558718357668)) (node (node (lf 30238650343447) (lf 3424615) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437260579666835947542) (lf 139653412798566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731143) (lf 8389533803)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 35738221977629) (lf 1777753) (lf 1085498367650955440)) (node (node (lf 15369347237) (lf 14228267092) (lf 15369347237) (lf 15369347237)) (lf 106115691421857) (lf 139103053717709) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 100065759117336) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 17114587343)) (node (node (lf 401425) (lf 3547567) (lf 401425) (lf 401425)) (node (lf 11216124826914795126800) (lf 116561655005256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128107132035271) (lf 130857387475110)) (node (node (lf 7896026205551489900678) (lf 3539315) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524816023605) (lf 16174948559) (lf 69826572574823)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 136903762043033) (lf 2072795))) (node (node (node (lf 1105927) (lf 3522841) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 105565196386356) (lf 828759099600830600) (lf 828759099600830600)) (lf 125908377182403) (lf 122060556402896)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 136905372803303)) (node (node (lf 119307280507017) (lf 3473791) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184565) (lf 48933972369429) (lf 140203907735783)) (node (node (lf 106113677893785) (lf 14630838362) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705567) (lf 52232909840411) (lf 8523735103))) (node (node (node (lf 630801) (lf 3227943) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151012419) (lf 1876069)) (node (node (lf 117108525670547) (lf 3195229) (lf 117108525670547) (lf 117108525670547)) (node (lf 103366442524836) (lf 138553095848026) (lf 103366442524836) (lf 103366442524836)) (lf 6241755205) (lf 1925227)) (node (node (lf 120407194837147) (lf 12214902838) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 52232641470487) (lf 7584211025)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 12839492372788972978204) (lf 8389533761))) (node (node (node (lf 647185) (lf 3424567) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 8486466157489704943750) (lf 61029942616103)) (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 139653681234026) (lf 105015777091751) (lf 105015777091751)) (lf 14027448519) (lf 7181475917)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 106115557187765) (lf 66526426882121) (lf 679987)) (node (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 52232909938767) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3490067) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (lf 46734143692867) (lf 140202699579599)) (node (node (lf 1450129) (lf 3375433) (lf 1450129) (lf 1450129)) (node (lf 132504104607919) (lf 126457259802696) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 57731273498697)) (node (node (lf 48930482233367) (lf 3424633) (lf 48930482233367) (lf 48930482233367)) (lf 106115288719541) (lf 16174948553) (lf 61030076833871)) (node (node (lf 12819095707) (lf 12214919222) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 136903762026697) (lf 2089147))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 1044936280432230536) (lf 119858847760436) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 125908377247941) (lf 122060287901856)) (node (node (lf 29138736029715) (lf 3539285) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538661834789) (lf 125358687682646) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 16712016103)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526425) (lf 12544182333624451366932) (lf 140203907735727)) (node (node (lf 7084274890716363292816) (lf 15436144742) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405487) (lf 12765570287955624935450) (lf 17114718399))) (node (node (node (lf 9887797121271134814212) (lf 3195179) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 128655075131446) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 57731139018789)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 7181459531)) (node (node (lf 1946378261) (lf 12885991488) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 12617996333166656798742) (lf 132507192074449)) (node (node (lf 10773348923200854310916) (lf 12215001142) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1581121) (lf 16980353243) (lf 3187075))) (node (node (node (lf 1433745) (lf 3178809) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (lf 57730333745221) (lf 13208364209916567371846)) (node (node (lf 87421443301523) (lf 3244397) (lf 87421443301523) (lf 87421443301523)) (node (lf 104465954168982) (lf 138555109113976) (lf 104465954168982) (lf 104465954168982)) (lf 14966972619) (lf 8389533797)) (node (node (lf 14832607389) (lf 16107217008) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 48933972287513) (lf 8121032761)) (node (node (lf 10846928735012479320070) (lf 15436226662) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 869299194305118384) (lf 69825364451359) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 16643981329) (lf 12282290339) (lf 12282290339)) (lf 1597507) (lf 14967070935)) (node (node (lf 1433759) (lf 3473723) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (lf 99135754527523827993837576) (lf 131407277777063)) (node (node (lf 118209782161559) (lf 3342703) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558581) (lf 8781650092566125297862) (lf 8389435437)) (node (node (lf 2080595991) (lf 17046683653) (lf 2080595991) (lf 2080595991)) (lf 106115557138589) (lf 136903762043093) (lf 16712007864))) (node (node (node (lf 172037) (lf 3211543) (lf 172037) (lf 172037)) (node (lf 12416508041) (lf 128653061865496) (lf 12416508041) (lf 12416508041)) (lf 55531042054213) (lf 14967054545)) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 84628054252200188107210760) (lf 3187075) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 5704933395) (lf 69826438291503)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 16711884953) (lf 1024093))) (node (node (node (lf 1122313) (lf 3424547) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172896167501956) (lf 6778806307)) (node (node (lf 46732801155093) (lf 3490135) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464596172608782356) (lf 138552827412566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 121510330671253) (lf 9372026984762366017742)) (node (node (lf 2886000675) (lf 16643981319) (lf 2886000675) (lf 2886000675)) (lf 140200686117047) (lf 999920078253801626) (lf 8523849841))) (node (node (node (lf 1417349) (lf 3391797) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 105565599039546) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 15571132580)) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 131956831289446) (lf 30239992635415) (lf 30239992635415)) (lf 5436465223) (lf 13355938164155175485482)) (node (node (lf 6241361941) (lf 14362001413) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 118761685827734) (lf 132507124957360)) (node (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 96716463925156082222497824) (lf 14832803997) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 17046683665) (lf 15503646887) (lf 15503646887)) (lf 5033746499) (lf 14967038159)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023607) (lf 14027448525) (lf 1957999)) (node (node (lf 6375858207) (lf 1105937) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 14564384921) (lf 136904768684216))) (node (node (node (lf 1220741) (lf 3408153) (lf 1220741) (lf 1220741)) (node (lf 15637815461) (lf 139648178307096) (lf 15637815461) (lf 15637815461)) (lf 117111478853827) (lf 14832836769)) (node (node (lf 5570256915) (lf 3211601) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 136904835916005)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297241) (lf 6107586627) (lf 140203907735787)) (node (node (lf 106113677910169) (lf 14362001415) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 52233044189211) (lf 16980345020))) (node (node (node (lf 7379382255801213173892) (lf 3309861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361715875) (lf 105565330604086) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 7181459523)) (node (node (lf 86321931657363) (lf 3440987) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 128657491050586) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 16712081641)) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 120960574849172) (lf 9372022478413690945710)) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 51133398294557) (lf 8523751489))) (node (node (node (lf 918828892453732484) (lf 3522869) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 47830836387863) (lf 3457383) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437233557518980268054) (lf 131957099724906) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449862223) (lf 7584178253)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 68723839311925) (lf 48934106603593) (lf 132506722107568)) (node (node (lf 15369412773) (lf 14362001425) (lf 15369412773) (lf 15369412773)) (lf 106115691389105) (lf 139103053717661) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 102264782405656) (lf 127005875364007) (lf 127005875364007)) (lf 13624729795) (lf 17114587295)) (node (node (lf 663569) (lf 3359043) (lf 663569) (lf 663569)) (node (lf 132503030849709) (lf 117661166649416) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 1908841)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119897) (lf 14027432137) (lf 62129856897103)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 14564368585) (lf 2072763))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 1044936280432230564) (lf 109963242962996) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 117111747322053) (lf 999920078052524192)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 132506789404873)) (node (node (lf 101715631349909) (lf 3178881) (lf 101715631349909) (lf 101715631349909)) (lf 12416622745) (lf 46734814781461) (lf 132507192058063)) (node (node (lf 10805813401) (lf 15301640199) (lf 10805813401) (lf 10805813401)) (lf 69823216672815) (lf 50033349713947) (lf 8523604031))) (node (node (node (lf 237573) (lf 3260711) (lf 237573) (lf 237573)) (node (lf 1417261) (lf 119858981978166) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 6778806341)) (node (node (lf 117110136283283) (lf 3342685) (lf 117110136283283) (lf 117110136283283)) (node (lf 103366442524820) (lf 139652607492186) (lf 103366442524820) (lf 103366442524820)) (lf 630853) (lf 7449960547)) (node (node (lf 120407194820755) (lf 12482723845) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 12617996333166656897094) (lf 7584211025)) (node (node (lf 55528894275619) (lf 12080021521) (lf 55528894275619) (lf 55528894275619)) (lf 7084410014100092207262) (lf 12839492372788570325020) (lf 8121098305))) (node (node (node (lf 385055) (lf 3473719) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 1646665) (lf 57731273252903)) (node (node (lf 84022336846697872777953286) (lf 3441003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 136355548954736) (lf 105015777091735) (lf 105015777091735)) (lf 14966989007) (lf 7181475885)) (node (node (lf 14832378013) (lf 15704342533) (lf 14832378013) (lf 14832378013)) (lf 106115557187757) (lf 48934106505241) (lf 203416228479026)) (node (node (lf 30239724199971) (lf 15301640209) (lf 30239724199971) (lf 30239724199971)) (lf 106115557105825) (lf 69825364451415) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 15637733541) (lf 117657945423896) (lf 15637733541) (lf 15637733541)) (lf 55530236715075) (lf 140202699579551)) (node (node (lf 1712273) (lf 3408201) (lf 1712273) (lf 1712273)) (node (lf 12953460909) (lf 128656283091016) (lf 12953460909) (lf 12953460909)) (lf 128107668906181) (lf 66528037642343)) (node (node (lf 48932092846103) (lf 3449251) (lf 48932092846103) (lf 48932092846103)) (lf 12416639157) (lf 8855378520966094717072) (lf 61030076833839)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 119311307448473) (lf 1925339))) (node (node (node (lf 1122439) (lf 3522847) (lf 1122439) (lf 1122439)) (node (lf 1044936280432214152) (lf 125356405981236) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 7822338331541218279556) (lf 120960776274080)) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 126458199326806) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 15638257865)) (node (node (lf 7969822190145161576596) (lf 1089543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711688377) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 12765561280206010400794) (lf 17114587327))) (node (node (node (lf 1286289) (lf 3244331) (lf 1286289) (lf 1286289)) (node (lf 368677) (lf 131953610063926) (lf 368677) (lf 368677)) (lf 127007083520195) (lf 6778560549)) (node (node (lf 117110136348821) (lf 3342691) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (lf 14832771277) (lf 7181459499)) (node (node (lf 4093878299) (lf 13422362629) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 12617996332616565440534) (lf 132507192074417)) (node (node (lf 11611185315) (lf 12482723857) (lf 11611185315) (lf 11611185315)) (lf 35738356260897) (lf 14832853149) (lf 3195139))) (node (node (node (lf 1695889) (lf 3211577) (lf 1695889) (lf 1695889)) (node (lf 91277957943850287122169894) (lf 109964048269376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 57729259970569) (lf 13208364209916567371814)) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (node (lf 101167352037526) (lf 139654620758136) (lf 101167352037526) (lf 101167352037526)) (lf 16040714443) (lf 7584129101)) (node (node (lf 8117414157133615939732) (lf 16643981317) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 66526426865689) (lf 8120901689)) (node (node (lf 10847144907794593103878) (lf 15704342545) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 869299194305118368) (lf 69825364418639) (lf 3227913))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 16644186232) (lf 15503515811) (lf 15503515811)) (lf 5033730115) (lf 14967070927)) (node (node (lf 1695903) (lf 3506491) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 126456722931776) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485877768) (lf 131407143297191)) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813337) (lf 1712209) (lf 13429734147099646853164)) (node (node (lf 6375596059) (lf 17046741118) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 119311441764505) (lf 16711876792))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 15637880999) (lf 131951596797976) (lf 15637880999) (lf 15637880999)) (lf 55531042086981) (lf 14967054497)) (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 117661971955796) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 66527500738633)) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 6107619411) (lf 110621361578709332567638062)) (node (node (lf 35736342749209) (lf 13422878792) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 136903761928345) (lf 1024061))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 7181492323)) (node (node (lf 46732801187861) (lf 3539287) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679437) (lf 16712016101)) (node (node (lf 32437539397651) (lf 1187973) (lf 32437539397651) (lf 32437539397651)) (lf 34638710399003) (lf 120960776315076) (lf 9372026984762366017710)) (node (node (lf 3422871587) (lf 16644104312) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 1810525) (lf 8523849793))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 109963645616186) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 127558718357668)) (node (node (lf 30238247673875) (lf 3359079) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (lf 7449747535) (lf 130857655943338)) (node (node (lf 6241624093) (lf 14362386518) (lf 6241624093) (lf 6241624093)) (lf 33539064504349) (lf 999917878962077846) (lf 1085498367650955440)) (node (node (lf 125906229436579) (lf 13422960712) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421881) (lf 16980353229) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 17046839422) (lf 100617059360931) (lf 100617059360931)) (lf 97322144410151951708749891) (lf 17114587351)) (node (node (lf 139273) (lf 3408193) (lf 139273) (lf 139273)) (node (lf 16040583343) (lf 138551351017536) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 6715326495144419672198) (lf 3473779) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136281) (lf 14027448521) (lf 62129856929895)) (node (node (lf 86441664369572614550798358) (lf 1187975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 136903762043081) (lf 2089213))) (node (node (node (lf 1351813) (lf 3473689) (lf 1351813) (lf 1351813)) (node (lf 12416589961) (lf 100067638165556) (lf 12416589961) (lf 12416589961)) (lf 125907571876035) (lf 14832771233)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691405347) (lf 128657088397396) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 128108608659657)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 12953526453) (lf 6107586579) (lf 132507192090831)) (node (node (lf 10805829785) (lf 14362402902) (lf 10805829785) (lf 10805829785)) (lf 69823216705591) (lf 51133398212635) (lf 2089087))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 837765199746654370) (lf 109963377180726) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 7181459491)) (node (node (lf 99516071190675) (lf 3490139) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 131956025983066) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 16175145161)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 1974385)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 68725718556749) (lf 8389599345))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (lf 8486430125394151096454) (lf 57731273482311)) (node (node (lf 47832447000599) (lf 3506535) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579666835849238) (lf 136355146301546) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 100949364644900102929465414) (lf 7584178221)) (node (node (lf 14832345243) (lf 15301910628) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 66526426882133) (lf 811091)) (node (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 9298154428528259072156) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 111063963566275) (lf 122610245099727)) (node (node (lf 1187977) (lf 3457347) (lf 1187977) (lf 1187977)) (node (lf 12953460911) (lf 119860189937736) (lf 12953460911) (lf 12953460911)) (lf 119310502125705) (lf 62129454243941)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 66524816023577) (lf 132505178579145) (lf 62129856897071)) (node (node (lf 14966595743) (lf 12080701492) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 16711885013) (lf 2089195))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 1044931881714614408) (lf 116560312827956) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 125907840344261) (lf 122060556402848)) (node (node (lf 84672462880915) (lf 3473749) (lf 84672462880915) (lf 84672462880915)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 16175145191)) (node (node (lf 101715631349897) (lf 3211649) (lf 101715631349897) (lf 101715631349897)) (lf 16711622837) (lf 12544200349672429731908) (lf 132507192058031)) (node (node (lf 12953329821) (lf 15301927012) (lf 12953329821) (lf 12953329821)) (lf 69823216672799) (lf 12765570287955625001034) (lf 1720444884026638398))) (node (node (node (lf 368645) (lf 3309863) (lf 368645) (lf 368645)) (node (lf 3020251173) (lf 125356540198966) (lf 3020251173) (lf 3020251173)) (lf 56630687948871) (lf 6778806309)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (node (lf 101167217803412) (lf 126459138850916) (lf 101167217803412) (lf 101167217803412)) (lf 761933) (lf 7449960523)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819341499) (lf 12617996333166656897046) (lf 925801)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751483038) (lf 14832853205) (lf 1729450434685173824))) (node (node (node (lf 9961593105864873607174) (lf 3506487) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 84023517438318590189256710) (lf 3457387) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (lf 16040730831) (lf 8389484621)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 66526426882073) (lf 2039929)) (node (node (lf 56628540137507) (lf 15302008932) (lf 56628540137507) (lf 56628540137507)) (lf 106115288670369) (lf 52232909938719) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416589991) (lf 119856968712216) (lf 12416589991) (lf 12416589991)) (lf 46734412128323) (lf 9371950412022486253726)) (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 131954818023496) (lf 16174686381) (lf 16174686381)) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 84628054144109948558278664) (lf 3473785) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107974297) (lf 5839167571) (lf 69826438324303)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 136903762026649) (lf 1925307))) (node (node (node (lf 1237127) (lf 3178785) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3408215) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286613) (lf 128657222615126) (lf 33538930286613) (lf 33538930286613)) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 1106053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 12544200349672429617172) (lf 131407411994799)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 12765570287405265141786) (lf 140203773386943))) (node (node (node (lf 1417361) (lf 3440943) (lf 1417361) (lf 1417361)) (node (lf 499757) (lf 136351656640566) (lf 499757) (lf 499757)) (lf 118211393167559) (lf 13134550210374361710628)) (node (node (lf 6641530511650192507012) (lf 3375461) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 7181262891)) (node (node (lf 2214830101) (lf 13422862408) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 122609976533143) (lf 132507191877809)) (node (node (lf 12148056227) (lf 12483436602) (lf 12148056227) (lf 12148056227)) (lf 4362592317) (lf 139103053766869) (lf 3219847))) (node (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 116561118134336) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877828) (lf 13208337187768711561254)) (node (node (lf 118207768879251) (lf 3342701) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096552431766) (lf 139654889193596) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972615) (lf 7584129069)) (node (node (lf 1302559) (lf 16644087928) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 66526426767385) (lf 1693419987324829752)) (node (node (lf 10847144912192639614982) (lf 15704662122) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 869299194305052832) (lf 69825364418591) (lf 3326217))))) (node (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 16912449553) (lf 12282355879) (lf 12282355879)) (lf 5570601027) (lf 17114587355)) (node (node (lf 1695919) (lf 3522875) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 128655746220096) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485861384) (lf 130857454854342)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136309) (lf 12396716465226540220432) (lf 13429788193594112835628)) (node (node (lf 4228112407) (lf 139271) (lf 4228112407) (lf 4228112407)) (lf 139101174472877) (lf 14564384969) (lf 136904768684216))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 15637733513) (lf 136349643374616) (lf 15637733513) (lf 15637733513)) (lf 97926681079912863791333380) (lf 14966988961)) (node (node (lf 1812127763) (lf 3408207) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 66528037642313)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (lf 12416639129) (lf 5839151171) (lf 110621361578709332299202606)) (node (node (lf 10625612834976808796176) (lf 14227767303) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 69823350956063) (lf 9150562459341049888920) (lf 8389369917))) (node (node (node (lf 9740205138888510980100) (lf 3195173) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 15638241481)) (node (node (lf 50031738724379) (lf 10200743941) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487963) (lf 120960776315028) (lf 8855513644349823500462)) (node (node (lf 6644129827) (lf 16912449543) (lf 6644129827) (lf 6644129827)) (lf 140200686117023) (lf 51133398294605) (lf 8523817073))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 127008023044291) (lf 15369535652)) (node (node (lf 47830433718291) (lf 3408231) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437260579666835947558) (lf 138553901154406) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989319) (lf 7584178277)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 122060220711062) (lf 132507124760752)) (node (node (lf 12148121765) (lf 14227767313) (lf 12148121765) (lf 12148121765)) (lf 106115691421873) (lf 16980353181) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 14967038111)) (node (node (lf 270353) (lf 3522881) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 1071984270166769830)) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953542169) (lf 132505178595529) (lf 69826572574827)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 119311441666201) (lf 2072811))) (node (node (node (lf 1613957) (lf 3490073) (lf 1613957) (lf 1613957)) (node (lf 15637881009) (lf 102266661453876) (lf 15637881009) (lf 15637881009)) (lf 117111747289283) (lf 14564335777)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 131955623329876) (lf 3691405331) (lf 3691405331)) (lf 50033081278531) (lf 15638257893)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 1744981) (lf 132507192090799)) (node (node (lf 12953329823) (lf 14630469639) (lf 12953329823) (lf 12953329823)) (lf 69823216705583) (lf 52232909905947) (lf 8523735135))) (node (node (node (lf 368657) (lf 3211559) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 116560447045686) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 106993846205060452603936802)) (node (node (lf 117108257235091) (lf 3539291) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (lf 663629) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 12214255621) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455803985946) (lf 1761367) (lf 925807)) (node (node (lf 93469629776035) (lf 10200743953) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833775) (lf 68725718556701) (lf 8389599297))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 8486466154191170060422) (lf 57731273482279)) (node (node (lf 47832446984211) (lf 3539303) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 138554169589866) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027448523) (lf 8389484645)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 95509714830349899919622172) (lf 48934106603545) (lf 811059)) (node (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691323553) (lf 1826911) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3391763) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 109961363914776) (lf 11879637157) (lf 11879637157)) (lf 1613893) (lf 122610245099679)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (node (lf 16174686383) (lf 125357748158536) (lf 16174686383) (lf 16174686383)) (lf 119311039013061) (lf 66527500755045)) (node (node (lf 31338296188951) (lf 3408249) (lf 31338296188951) (lf 31338296188951)) (lf 11511308769138242404376) (lf 16174948557) (lf 69826438324327)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 14564368537) (lf 2089179))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 1044936279761125512) (lf 117659824472116) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 125908377215173) (lf 122060556337312)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 119861129461846) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 136904835915977)) (node (node (lf 119309428072601) (lf 57349) (lf 119309428072601) (lf 119309428072601)) (lf 136901614280857) (lf 12544200349672429731860) (lf 140203907735759)) (node (node (lf 12953329817) (lf 15435874311) (lf 12953329817) (lf 12953329817)) (lf 106115691405495) (lf 12765570287955625000986) (lf 17114718431))) (node (node (node (lf 630789) (lf 3162411) (lf 630789) (lf 630789)) (node (lf 368683) (lf 126456051843126) (lf 368683) (lf 368683)) (lf 113812943986883) (lf 7047258149)) (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (node (lf 103366241058964) (lf 128658162139236) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 7449960491)) (node (node (lf 1286173) (lf 12885426181) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 12617969311018801217558) (lf 925745)) (node (node (lf 10773132750418740527108) (lf 12214255633) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 9371806279240076607646) (lf 14832853197) (lf 3162371))) (node (node (node (lf 1302673) (lf 3522871) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 138550948364346) (lf 7449468967) (lf 7449468967)) (lf 57729259986953) (lf 61029808136231)) (node (node (lf 84023517546408279781031942) (lf 3178861) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465954168998) (lf 139654083887216) (lf 104465954168998) (lf 104465954168998)) (lf 13893198023) (lf 8389484589)) (node (node (lf 14832345237) (lf 16107044869) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 66526426865737) (lf 8121032793)) (node (node (lf 56628540203047) (lf 15435874321) (lf 56628540203047) (lf 56628540203047)) (lf 7121298999747529801888) (lf 69825364451407) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 125354526933016) (lf 11879637129) (lf 11879637129)) (lf 55531042021443) (lf 14967087321)) (node (node (lf 1543675923) (lf 3490121) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 136352864600136) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769540) (lf 66527500755017)) (node (node (lf 84628054252200188107210772) (lf 3506553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 6107603027) (lf 69826438324271)) (node (node (lf 14966841503) (lf 12885426183) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 16711885001) (lf 1794235))) (node (node (node (lf 1368199) (lf 3211553) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 8412670170696942895236) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 139269) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622809) (lf 121510599237829) (lf 140203773452495)) (node (node (lf 3422855203) (lf 16107044871) (lf 3422855203) (lf 3422855203)) (lf 106115691372719) (lf 14967087323) (lf 140203706269886))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 138550679928886) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 128108474179749)) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (lf 990906280989769924) (lf 61030076801067)) (node (node (lf 6241394717) (lf 14227767301) (lf 6241394717) (lf 6241394717)) (lf 35738222026781) (lf 122060287959238) (lf 132506789224625)) (node (node (lf 15369281699) (lf 12885426193) (lf 15369281699) (lf 15369281699)) (lf 4362592289) (lf 14832804045) (lf 3227907))) (node (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 117660629778496) (lf 11879702695) (lf 11879702695)) (lf 99135164195684672269221896) (lf 13208364209916567142438)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 104465886920854) (lf 16040714439) (lf 8389533741)) (node (node (lf 2214846487) (lf 16912449541) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 14564384981) (lf 136904835801273)) (node (node (lf 88859811120685952352403462) (lf 16107044881) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869299194036617376) (lf 12913148743045081579550) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2462271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25dc4b583e112ae0a845e443e18d3e256c34d8bcd12ed07f607183e101da07f44a781f107320bf419083df12ad07f6071811702320f84076886b0d26253c0fe897b03ff0ca43c141fd81c60f84076894f03fa07c45ec82ff05f6252c19082a512ae254c1e58bd083fb038c08b811907c203b44358693129e07c40c180e300a624fc01280230006000449b8bd912960b1443087f510fa22ec48389290cde07f44b7884d109e1f643ee883d106a05340a7852516ee17c40ff81a704de0d6c1a5466f8cde19c43b985250aa2259c3da8797130521ae4a781f110d625ec19482fa90d7253c0f8877d122e1fac431802500462f6417d894b06422e82429c7f310d51f8e360866287c307c408b818301c6014c0018001126e258c1f08693174e253c07b8823104e2f643ee87e3129620d4429814d03f207f4152827504de2f9c4bd8b9910c21fd443e8baa974f0f844b18119022e0b8c5f48ba697df0cec150823897d31a4c0f88be712de2fa45f6c95717d625ac3528b7b12b52fae3498027004a008c010868d088a11844ad86a712ee0a845d9894b058a218c3f5889b08fe14143b54be992de1a4c0f8868d0d1211844ad86a712ee1cc45e84be78d261a6c34f897712b62f344ab8be585422f825f1c38700d52f8628c876a979b068c2c38bcc87c307c408b818301c6014c49f8003000224dc1f0894f01ee208441188270fb21f743f1883d106a214c0a681f904ea09bc5ec894b054a2e6443087f510fa0d2c1ad81a697b30c6c17d43e192c6046408b818301c60b8c17283e112f62e0c36786c50d72256c4b5896f0c7a2f625efc53917bb1fc445b4bdb91be19725ecc58917af009c01280210cba237c5eac7eb1136120c222856297a719745e7c53911c3238448288b4978b22dc5e0c8d910d12efe19d878296ab249c4584b53866a1e1a433cb3110cd2c4e21b866887c3258c5a98bc103e224fc49b8bc512de07dc5e7895b0efa24743f7889d07c22d5458943e18042009c3be891d0fde22742418445122a1fd448381f700aa014c0018001106a21640a6814f07c2091c3228b45177e257a1f0c77d122a1fd443e83e106952f463e48982979f2f3c4b14bcb979615825e7c58703461f4c4bb8bcd8a321f2431c8bcb8c1a260a5e2c6890f921f4c4c1873112ed2f060f88bc112de2f144b586c10fa625da5e4c2c512962ece19681eb04652db6495892896a7255c4b181f100a6009401180011766254c0a688350fba20345b68b5312de1df45e2891712d61fac43182c512962ef6196837117852db60f8893f126e2db45e0807503ee25ba5d9c95712c607c4012802317662ef45a9896f0efa245448b87f50fd621f4431834b058a0d644a5832d178a2f1e5e1896a978b18f459d4bc383d60b425a9c02700422d4c4ad877d123a1fbc44e8b7509052ef60f88053127e24dc5b68bc112de07dc5de4bc1804e008c01086af16a625ac4ad8b3b0efa1db448b891d0fd61fbc458889d0a72120c4af8445177f15fc2b14bb392c6014c49f893704de2ecc5dec07516c2202a5dccb4d12292cee01380250cba2cec3be4bb396d209bc029893f17722d845d94bb980a624fc001893703f62d844264b6d96da2ee44b74bbb889a19e25dcc027004a1df448b891d0fd61fbc46f889d16aa256c363896b176f18f432e4bb380aa014c00180011066215c0a78bb3048d2db65a98b6c976b2274482891c97671c6432288e5120e19e4222844d12b62dbc5a2895e97631e4c4bf4baf8b2a1e025d6c7c912ad07fe49f8003126e01d40ff880f10a3244c4284bab86960d6c4ab8ba9864a1e0a5d3c97b174b1a4c5c14ba397221e0a5d0c95707c20b225cfc2a505892e763fa887c97372d844194b99854a2e5e012802305892e561928784972711845b74b9186622e3e162894a971b1aac3c04b658906227e3f8889e96a7009c012802316a6118448b8b6f0fd6257c45888df0a721db432e8b64971716643c04b8988aa154c2758678970f1ed445f891b125d2e161988782970716243c04b7b88c21a325a9cb5316f52e06322877296ff256c227848296fb14942f884550aa52dee3be897a96f30c645af4b778aa62dd6222868c96e72d544ad4b718a3e14e25b7c5810ac52db64ad8b5516d722743f7891d0ef92da63fa8b67922a1df25b2c96b0d5a1a325b1c5870c1a18e25b0c7d9107a069a5aac02700422d525afc38508012d7618f82fa96b71ac43c04b59870a25fa5abc78d12fd2d5624184e3090d2d4e23086b70d192d4638c8678969f0a941b382c0969b24ac4724b4b884619725a4c5a30f092d1e1c0806a968b147c3b94b438b06158259fc4ff167d2d063a084ff01112cfe1468088967b18fc3714b3b91be2ce64938916966f03c40778b16966b21cc599c90511d52cc63f788e0965f03b41744b2b965622ea596c7eb10c60b0a595c7f5115d2ca643082c2963b00240ea8b1c964f249441f4b25901a200602c87dd10012c8e3eb80089643031458fc009163b01643eb89230ffd2c6e495886c963311842af4b1783ea07dc58ac00900ea1f6c492880c96271f74588c80d00e92c3e483892b12292c3608185629617082c3464b09886e1982583ca3d0d362902582c31114952c0e5808a4b062228b2580c307061628c257fcaff15b62b9434a8af295ff2bfc56a869b15b12bfe34b86a115c5) (q (ReplayFast.packedGroup 6 0x8c010894f0232255c5c882dd05ca0b8462e897b0492049441587eb11620d5c1d9cc0913050d5e1d68bb084930e640a18053127e000449b857b0afa19b44af895b13060ecc1d68953029a20d43ee880d00ea13842b48941127200940118b6f0ac2111423084590c1e25bc04487210492252c16288610fea23943bb867e849324e400f837106ae092400e80d3016931764ab8bf786762ff25f5c9570ad231025d5c3310f092e8e49388629723045c071802300422fdc0f882df05c62eac092882b105a20bc3f587ef0fe2218c458889d123e2e444c18ba312f618345f5895b18b3161c2b04ba3804e0084623895b17461a4c24184450c1a16242b24ba3804a008c5d14b91972231644bd4c5b8d3e1df262cc1f118b2256c5f5c77d0d3e1a944b78beb12d531662c38c4f18af257c62acb7112ce314e301856097231624012802317221e12623c58d18192eae5d58569188e25ec2bd857d12be313c4ad4c518a321b341508768989f250449c8b6f0ac213f43078089052a1f1c4bb8c4d8a32312e366876a988f15a4623895f0af2256c624c6cf0f130cec3c44c47804a008c5a185ef0f0a1e0419886cb129625dc16288610fea24a43a787b4987b15a45f88c3c97ef045c5fb8c4706020c345fe897a91bf249c46f4c47804e008c0108125105220ac3fa87eb10da22c41738771055614e44a9895f188a25ec62387991305311e0108023024a20a43fa886d05ce0aac5d8c9530f822ec2622c58318812fde0718569023631044bd857b12be2fdc336898297ef15a4620897b0f8225fc5fb85e11296310e1c287aa98830cec3c24c3f923e30e646c882e8233258c07181191872258a61ec95f0af2256c3068c249757260c3368bab12f530e62b48bcb187230ee3e4897a987315a4618cc3112be15e44ad87cb12ee1b243c04c3192722d0c3c0856309fa30b63e287cb12fe25dc36486b10bc211b42078544984b11842b24c178e2e1a02609c4330a893036367878097a31e04367895b0af2301a48cc66d17a11fb63f689189067248c4194b8f8f9625da336c57b180d04664a78309022e008c0108119024907f63c88966823320a43fa886d01c604640fe878d13060e9417382ab1831046607182e3023207f64bf87cf0f8a30344bd41198f1a260c3e4897b0b1220ac3f58863004a008c3c28335171d045e0c180e3022e04640fe80ed184a19b2602c0270042309c3c1878512be1a4c2cc895b0906113c609466d92ae253c0d18053127e00040d3883d0fb220cc0a6814f0a4a30c41e189830be619b44bd8c0512fe009460b8c23169e252a602c025004630cc4a582a5185919b61e18983180a068c3364c37854230d6288876a8cdb0f0c4c18399004a008c3368c33870a0c6420082d1042e0bea618c94f185f255c19082f88cdb252c15282c510c2218c3fa87eb1176241c49489170aa61dcc3da877d088a19b438586930d0e25ba616cc17058930960fe80ed129e046408b80e3004a008c337897b184a25fc611894b182e0dac1644c2b8b2a30a61948784984f009c0118c14984b038c0128023182e308c4a582c5054a3062611c027004600845ae831f0f0a1e0c2ca859f0d26257c4ad851d0a7222c43f5889b1843120c227820b12dd307e39b85110ecd30760f58c1b8d8e198a60cc79312a5305e013802310d21fc445b83290f0a16544af8c158a3a14e2607c31f05f12e6e3b988611256241a217c7310ec50f7e217854483fb07f41cc896301c60f7c60789571736253c19282f89737060c0718b9a982725bc608c6b9177d2e6e029893f00022eac4c183ad17360532607c96301c62e94606cbab13052e960c18053000224dc1d083a5029a03dc41a892510450f7e0fe89630232045c0c18053127e000449b83df174a2d8607b8b6110412e960c180e305c225ec4ab8399034600940118ba512960b1443487f1116e30244c183ad0f8e1f044a9897712fe0ddc605c2a107f930263cb896716e2301e5f8895e980b1f044bf4be597ca256a5d2c957065a255c1cc81a30286250449c8053127e000449b81a7107a1f644058833029a0eb41d4898300ea183427081a107fe0a5404443e18f6a2db443041fd92c60f844bd81fd0232045c0718ba517fe253a601c5830f09300618f878496e3009c0118b7097ff0ca45fec5890f092fee2c18780974b2fdc4a58ba512de2fe635c8bd697ef009401182a3058a0b9c5f6cb1b10c12f5e19a8782974b009c01285891756260c5eb876f0546252c5a98ba50d8a1b2c4b589770cba1c4446f867b0fd6239a5ebc02500460b9c43687f510c20b144a58b53174a1b3c362895b12d618f45eb4bab8b122fb21f0c96303fa046408b818301c6000449b83e101ee20843ec883d17552fd62f7856097e70c6417c4bf18afe2fb630685609757014c49f8baa97d30a841ff4bcd8c2e159a1f0c053127e00041f082ab029a20cc3ec883d175719bc0d34b3b8cde255c1968371178e1a5c59d486b8f9e2d5c4c143e183460b9c43687f510c224541f0886b12de19bc5d58956979307ac3314bab8412009401182c512960cb45bb89830f821f1c4bf8977174f0e145d0c2a108012dde4a0893916ee186430d808896ef250449c856708d21a1404483c70f7d21ae5f3877c87c31df434983e112de2fb4337cbd10f9e2d5a1f0c77d0d260094011869b0d2e) (ReplayFast.packedGroup 6 0x258c0fe83b3129e19bc4ab831300a624fc0118021000224dc41787eb105604940bf8b60905f218c5cc89530fbb0c8441043b3868e25ec18980f7004a008c01082a3058a218c43487eb0fe220ac44d8917116e04943be80f7068e25ec07480e30cde0ecc4ab81a300ae014c49f802700461f1c3e0897712fe069c41f87dd11a220bc4b7886b106a257a435c027004215fc2f08b930ac618ec59d895a905f1a4c34f8be483fb0d1c4bd81fd129e1fbc4ab80e31296258c5f983c31306250449c83c1077e022418c82fb0f8e1f044bb897f0a220a841c2860b05a2159c10d8b3f0ed11fbe1a3897b10d60d1c61d41fd81c603dc1a3897b129603a40fe898316ae19bc4ab830d12c6014c49f802300422e9409281a3034e183441e87d910161fbc3be87cd0d2625dc417896f111a0e645a2c32d17d120be39887bf078a2ddc34447ef97e2257c30680270046008448b891d0fd61fbc458889d168a20ba446c1a3061a22345b9877d0f9a1a7c4bb895b175b14645b14b73861a24fc49b8915122e24743fa87eb0fde21b4458889d05ce20bc5f381f70b0e2dcc03a4ba590561fac4588c0883fb03dc1a3897b129619bc4ab830d004600840fe812503461f1c3e0897712fe0e145cfc32d174107f641587eb11621f044bf83851722257c5b881fc972317843d54b458b0e14f44ad85c50ace18dc59dc4450a0a11fa48cc37105a12236186876f05562cec4a948358a7a2dc42e8481591ae1fa603a87e9102920be5f88c56868f20bc076894f01ee038c41a8301111a255c01380250f060d1c60886930d8a226c4b7896b0fd618f45ed485986ce0d3241ac0f701c620bc076894f123221644ab883512960c944108953054a009401182c510c621a43f587f1113622dc6024835905e03b44a780e301ee246442c8957064a2fcc41a83c30fea2d144c14859804a008c2ca895f1846252c61388b70fe221a4164836b06b6216248ccc29129d20be4b18589105e31044ab482f81c603dc4b18bcb105e257c3e589770f021a4c364895b18aa009c0108bd5116120be5a1856309fa2fc44c18781127230b2336c40f08d903de07b8963105e25ec48c895701c619b44c1857d12b615ec4af8569189d2e3e246876a923320bc4bd80e31232258a417cbeb12c615a4071882f17a2260a417c56901c630c208ccbcf1695045e2b487808007045c071800301da253c07b8119105e25ea5bfc06b0872199a5b2c027004a2eda417c66f12ae20bc180831312962d664a0893917e62f641df83c30782260c04487c70f8225dc4bf82a1070a1444168821b0ed520be337895705c300840118125105e1fc448f882b0fd6218c19082e112962e64410895285c30c845f98bd90efa0f0c105898312de1f045ac82e091530f0c5f94859983225fa0a6c5190ed1046600180ed129e045c07b80e302320c040a68983111a255c1e1885905fa1fd447288a8911b0c040138021061e252c5ae820b0f0625bc34986cf12b622342278b6511d905360718117000603b44a780f702320c040a6895710b21fd45a2c8e50f06304434986cf0d961b144b7895b12ee25ac2278711125318f433c48a98f06223634981f104161b3c362896f12b625ac227887d8c7a19f242cc301106b22643c183478d26009c0108c110d9e2dfc4b7414d86021e0c3658b8e823718f438886950cf504660118021024a20b43f7889d029a252c42c83590232260c08d8957064a0f0c1fc82fd04421e0a08cc0210046049441687ef113a05344a5885910561fac43180250232255c192882112a60d1c1624821876e0be2406c20b0d110536013802116ba0c7c3c186930d9e30844ad411b8f32254c1ad8c23129504663e2897f0f26254c611894b06b6216207bc0ed129e15a42ba8c2912f5000e08b818301c6014c000893712c6046416d80f71042208c3ec87dd115220d40a680030236250449c880d06020c4c18a894b12ae2f641038bf307860f044c180890f821f1c4bf8977070a182c28882a105a2159c10d84ff0ed120360118021024a20ac41687eb0fde218c44e8b99129619bc4ab8bf30786260c3e389411272015c49f802700422fcc1df83c10112138430585070ace111422e847f12b51f86230868685c31a5c5e3411b800600040298183126e046416d80f710461f7441a814d104a1f84407896301c6250449c893f0ad2046c2bd857d0cda257c4ad898316de11842b084fd12de183c044826b00ea1c841708399174a30ba170c941127215a42bd895f0ac215f44ad8b6f09fa183c04485ef0cda260c01280230f6a24a43fa886105c20efc5f98b9f12950b863368bad1305000e0298183000224dc08c82db01ee208c3ee8835029a258c08b80e312f6000c1cc8345181e252c170880d10b300940118021024a0b245d1882a85c304644bd85691851000e4bd80530306000449b811905b603dc41187dd106a05344b1811700060b84406c30117f90d5e144808885c3008c010812510561fac4318b99129609b62c48c00800725ec0298183000224dc08c82db01ee208c3ee8835029e053441287e1101e216408b80e30ad2046c5ca856912f6258c02a893f000624dc4ab8c0112962e64152835b10c2218c3fa87eb10fa241c494888d06960f8c1368075048e09244c18c3d12de19145a28c06849317dc38e87b48233258c08b818301c6))) (q (ReplayFast.packedGroup 6 0x16844e88c210d261df460387eb13aa2de40884ca993d215a42e289e51952245c48a8927125622c445d85350aa6105c211844f13ea27e4668c6a90cc132766638a0d0ad2026c04c85c5192a17844f48ccb13a216844f287c714021dac36086b51939332e18a830d062627844ec8b7913a9331e04d809900b6017c6658cc70d261e3450485ed0f9a164c50089e516ef1da434f8b7699971e34664c05b00be28242f687cf0b2e278460489d0998f27c429285690b7e016c02f877d122a24ac45d85530f1a28242f687cd0f9e164c2cb8a0113c227944e8844f191227e44ec873119830f0c3df4c858d5630b44fa4b698d7e1daa3facb6910d91ef604c809707860c941ff461f990a27f22dfccc11412332466389ed0b7e026404b805d00b6332c50287cf0f9a278450085d513e21ef466987f50c3e27641e183fd0f320c641cb461f8a4a187c6684cd38602026c04c89150ed61d9c349872b0efa27f42b886ef13ca1afc4fa4cd1920e1dcc155879913b9187e30f8ccf8e621cac4fc864513f91ef604d8099012e1ef2665c5bf199633362ca87849997330450485bf0b2a1e0419d89e10fa21b2c5004cc9998e16fc03d80770baa1872663c5bf0c1a28346608a090f821f0c5028a01198b1654661c6cb0f0133062f085be997f1c3465ec6450cf132ee15182c0997302dc65bc4170a91187e04d80990ecd16fe2df860d0c3d32d6358876899671af43b54cb18a6a2d344574cad8b1a1e1a64fc1d1180b030c162461f941a187c6028a050f0a1e04365833b193e2802655c92f10e3246c4384ca3925e23a648d88e899431ae43c04c9f8f962782602ca0d0b7e180c4f889e90a3e187c64f809b0132328c4ea87c913c232844ec82a3195624543fa89070ee632b44fc8cb313fa18fc4fa87c719623012659c78f193d32c63548caf8f8e2802656c6450f1e27f2655c9e9141a16fc30189f10a3e328c4ea861f0f92278465089d9060e32a42bb89e50f8e28043668c209953026c04c8cab0ef932862e2809b0132328465489d1180e32ae34987c7180932a604b8095194f040c191813e980f15ec0618c070ef9328604b809506020c4c6504ca3941a327c3d487931946026404b807900ee2de41eb83fc994b02dc29d4ca38f922782650c9d1020604fa5bcc099012e2de264fc5bf00be016c30185ec993b27d459589f89937230c46c8874993322f44938908992f0c7c4ea4b2b8a3a113c2118553165614d22dfc07b00ee017c02d85bf0bda1e3430e47eb8ada147404c8097122a245c3fa87eb117622c46448c7b13b2030c4ea8319115210045068385192b1f045044c098132025c180830d1811324e1b883d69923147436186ab13ca27e42b5844f191f03dc63d4c8d80ae2452645c0b701860b4c4ea4c8981da15522e9c8c30ba61df2643c8af01da1fd445d855498bf317c1614c858e561d9a627c359058130b64fe8c2d13fa1e346274c838c0e18da640c51d0a6931fe385867898fb026404a832917a9317e02b8860985b1b9c50089fd0136026403d807918be1ac46164c7b8a3a14da63cc17f13f131de34b8b0f8ee62c3c3be488f84221a323f9c7f3111d31d638b867898e703b4638c2ab05d131be38b867a98db0c642004c6b81da31a61cd82e898cf026c04b807b00ee18dc632c78d0f2218723dec3ff0f7a1d9a631c5210a462c7a4c4c6b10f052506436892b1051022e4c48941011602ec0608b1e98c30aac3b94c5f8dce31766108a0098af155c23a81208fb724943ed4b25964a01d262ac2a305d112d637184c90969313e3778a08987b02fc1614c158186305261dc7c1141930ce18882a506b60b02618c9f9185f1cc43b347ff8ffe0162616c74b0ecd308e2f786369843026c04c876a9647147406185368fb31f645914c19889e154a604cbeb13b1301e48f8bdd0a6d30163b58a0097d70f0c1ff4be781860b0a5f2c23f048616dc2da8147029612cc2568b1e8727104426b844087230e4c032839097c7145c3b54bdb86422f56105823887130e245f14bd189b219825e7c735041e1a225e5c32105ed2f1e0da85e70c6920be234882e976f137421d4bb18b122ae25d2c4dd08812e8639a87689733025c04d89ed0b1218e25bbc73113f12dce15182a514921e645304b65867206dc09f4b618b4218e25acc38505a52d5e22f8686967716142b14b398e621d82593cb390ef9254e3058630926f1acc34448d1836e2e8245fc2a1113b1ad43b5488d85420fe2444c76b05061d82435c1df0cc50806100823690c7080c17d483f920a227241ac60b08ba1592417c7330d0d1fc621b854c8fdf2d5448b45d38fe2247a19bc3370f050ece5aa853c86df07c417d434786021e0a170c7290ec107f648d88be81ef2cac2a94057925622ea02ac5910f09000e02a896e8003038c1a3897b000203b44a7800306260c544a5895706022d6202acb6512d5014e0f587e280070004076894f068e25ec07580f70006038c3f78053129e255c4c183c3185d014e4ab805500a624fc012802300421f044bf81fd1296015c4af8c27116222dc3f587f1105621a409282c91732069c1b7883f124a222202bc97f00ae014c49f8023004214bc3c8879312ce254c29285f31732218443187f50fd6231c41585b7024a174c0d38b2711a107f661981a305c105fe22786788003038c07b834712f6) (q (ReplayFast.packedGroup 6 0x246c0e44895924e3372056c9270159224e49388c890ff249c43f48179256205a404c92b1011224649588c6831b22440c648879122221a418c8911061201646c880490bb2364466484391b2230a206c90508191dce48887729077243c3b9481992161dca40bc9070ee5204e48687728c9f236c32744ed914e13b2206c89508192026449840c84f7217413d41c9908607220c6c83b031902b640b80ac900b20640564075902601d202cc80900b1200e40180588fcf201402c40098fce00223f2c7e500111f7e3ef8008966f00d459b4b17806e2c5a603c313180d1f5e01287d6982f191460b4ce9867e34721e4c04107912d061918ce8852301045a040f5806a03d2048c0910521069e04781a68193008c06441d7804a075a0ecc02503b107ee01b81fa83f300dc0fc4427804e109a022c0210089141e0498506808f008402340c78046031a691c2611a4519b6020866c976f00bc5db4ba5805e2e92238c04108e111ae020846a88df0104237446d808211b221fc02f087d146e04d851a81bb00ac06e40df8056037a070c02b01c106e604b81b8809700ec0254b3f80822cfa086c03d0219043e01e810e822700f4089443b805e10ea10ac03f042911060178440887b00bc21e4443805e110a0f7c02d03dd238626b88e099cb339c6724393805e0e4a6a9c6c50f0d1f5e31e86470c9200240ec87d7124621126a8c5751911353e024813e9a9b14242504d4b836e18ea5c0c6370c6206dc2d34909924e24245c04d498a0213cc3b44d478092129a6a2c305165d350e19d886c91eb241447a4d4188c2161c24f4d3f809205025bac1f116e934f60f4823a9a4b0cec692486592362192687c1e90cc523c649388f09a17059c1fd4d039a162ac468187c11a1d34ee2928aa49a73145c31b480b901601d267fc44f19fd32f62278cbc84f309e413b82e69a6f02fc1b682c2900f016446a88069a6b17cc699c5250aa534c60bb86329a5f18bc3b54d11854603b418282eb19361562685c33b1a160cec4368d11155134b61508c4c9a5706d41fe47db8fb60022694c3591a4f02dc1614d258d9e1e0a68ec6cf1a39348e0e681ee9a43012409c4d1f81da286268ec5a50f0d346e34681f105d534663778aac9a2f07d4324867a9a2b10d43344d138a2a1daa688c6f91a1f1e4c5594d0d885a198267fccff0cf1342e5578d098d961e0a683c2a10ec534163748aac995b1b3c6564cfb955e33ec5594d038f322ad2680c525154d33fe3b6855699fb10d43304cfb8df22aa267cc20b05ed33de15583ad069933d610882fe99e703b45af8cf181da15cc2ab43c987922cfa2f5c5eb0bd201aa677c5e50bce01aa676c06700d20e3a675c2d505a205d406f4ce9878203fc17c4ce78f2e1e7c53c4ce595a61e645354ce3855633861cd82e699bf1b2c5eb4cdd92121dca66dc6bd17050d5e01f835699b30a5c39c876899ab00ac0178548993b108c1e54c998d962e0a64ac265071d321615282a3149131862c1854691d718f431f8ae091cb318464c8c889017248c40548e18822130a413c7731932154a408c02b005e152a079c07501e6204447f882691630a9416043cb8a6a238432e411187960bfa045c05f0bb2017c2ea8a09173232144fc805f0b7e026c04b85c513d2147431c85690b46167c4e889e5089e23944fa811114021a744758c950cf2191c324808b124e22f42ab87c3141a03b44ec87bd0fa22782045c8b10a6a14dc21086ff01153256386879b13f923ae28e88e711d6249c48288b1118214dc2ab80c301da275464e89d8822327e428e844f11ca04444fa48e58136026431e84230d3214d4457892b11ca19e437c870b14021b2c3b44c85990a1e6c02f48b3923622ca642cc85196627f46108a010dd228225cccc95140a16fc5cc4c9599aa28346598c9499af160458c4877912221da66ac79700bd334e0f586669993108c29e4cc786720fda659c5d900bd32be2278ca98aa619e4648cb331181017e02f85bf1917026c04b863898fb08143444c2d8d7e2c22088c09b013232ca02fc9f10b7e016c02f85c5022227b45cc857f0b0e162c50289e90bda27944e8851f199630b44fa8c8b18f92f060f586af0cc922de45b8bc10585322e04d809900f201ec3c6878f0e921d2c354876a98fb281404d80990f1a28343b38cae985b15a435284230a6a2c9e59388b09177245c3be411180b6017c0888a050b2a17b445d89f50f1e30b263cc0ed061232241d28b5f99360ba245dc111140a017c02d85950bda167c4f285a313a227a44f885250ad2171463c8a0d0be622ec4ea8b5f13c231f44ec80ed061232241d288c311b221d417482ab0f26277263ec9d10b8a0c7c3c18c910f52322a45dc0c318f63244457892b117632242a989d9089e31f44fc4c798222281402f805b0b2a31e25afc099012e0cc45af4c9d863e21b63628782822327c402d805f022217cc506886d18f31e342f642e585ca19fa639c2e901c60ce409c480f901e01d25bcc6cd094521b64f881110be628342b485bf013602642c985970bc227944e88a0919921f343e78a0113c221b45bbc69316ed21b63be891d122a241449588eb10da2de43df870b0e62333c63c4b7987320f0c1de89d918e627723f5c44f0aad04464f88525198e283464e854f0ad201dc4c685c50f8e1f243e08a0113c228242f089e91952) (ReplayFast.packedGroup 6 0x1b242544e8d88a6115458a4e8b87160e340354e8990ee1dca706c51d0ade3832743c51d0ade030c742c8b70a713a0e28c84a69d03103c2384e7f8a3218ea73ec2e9048b2cb443741c384de070c1224e7b8ede0b020cac19503712c760e98b1c9cf3190c15388949cef0c7c17b4e7581d22c5a739c3670b9239c61618bc50a6d39be0cb810c84eb0ba413a82ea888f149c22385569cdb082c19482369cd702e415482c2968f26b45a34e698d8e01242524e0188663802733c5ef0c61399600980150079398e0db81409cc31ca43444e5f83a22d3a72ec02b005e153272dc51112a539662b18e5789fa19b272ac57d0ae62b02729c5951729394621c8cd09c9f145c31d4e4d8a3e16da725c0af01b9392614f87669c8f06dc1fd4e458ada367a721c1bd04aa091a61fcc3f023d39060e081d89c7f030c0904e3d9062231271dc6e915d936260db83231b1138e629c8e3797ba20ea71ac1b70c6938ce1878be69c6331842a485df1c5f1234207843c902b17542a3415f82be069a2ffc8150bfd38b65d48a5e9c572f1429c4da38b3e368a714c60f0c16365a713c57f178e387c2b0810901b92e6604b809b173218da712c1b706460fea711c16f0c75322e210847c8b7f16fc6454e21805600bc4b085e10a9916fe04b809b0b7e18ea70fc5e10a8d329e0db858b194d387631f88169c3700b401786669c33147c15280bd0296201270bc039006a155a70ac5bd0b6a052c0a385c7163d373e15283651b9d384e2e385349c23161c707c5e11ba5383606185389633161c58c4e0b8cf21db42a94e098822135c21e4e078d5a2c22702c6f915bd380e227847c9bef37dc23e4dfb888e37ea700c5810a8937fe04f80f49bfb16142a34dfb8a4e154a6fcc6f9143d37de02b88989beb14742a94df39b262b926f8c1d11b2537be576863f15b537b61d68b2e9abb1c746ae4deb84261a426f4c169016203726f3c6ad0fc130f61528365187937961d883af1621359e1558d669bc7275400880150026236a6f0c3231aed377e009890a9bbb027c29485549bb71af45d44dd9853e1daa6ebc71715c900860118021000204826eac1030279374e21b85449ba310c42a24dcf818a0b1a6e6c523017a14da6e5cb331025372627485529b8f1c0458f441d901610745884dc58c7e28fa6e1ca3f0e1e29026e0c423090536fe35987e0883b1ffc20e87da97eb038c5fa4dbd8b4a368a6ddc51d158936e6547839b14c136de45b8c7a9b6b0afc5a54db38b1e11842b14db1842211a46cb4daf884614e2204c40911291076290841d0a6936b629a84170ccd16362c686b69b571c445424da995b21c3c56b4da7950e1c3c5444da58c7e2af26d1c6c30f013686290864b1031367e28e85549b3b0a941b28d9b818a0b0a6ccc19507f9365e00a8011007d365626486e29b271aa43314d5d8e3e35726c8c6491629363e39486868a670b143b685330cb920b641f882c90cf219c1624d8d8a42148c3ec4d8b95061aac5424d89820604ea6c3c52d0fbd36164fb89b7164932e646f8ba30cba32e41624d838b0a360608185609aff192c6bec52b112935ee2c285449af3105c3304d7782060be26bac52d0a56052458a4d73816e35641614be59102232c5f2834a9ae314e41628d6f882e07443324d6d83a2198a6b5c6bd0cc535a619e878a9acf0eb41744d6589fe11aa6b1c5050e161d826b0c6ab0d0d357e35686609abb2c4437888009ab70ec41d78b249ab30d643d54d5786561e126aac14b163d27362ce89cc9a4713543ff4cdd8f1e2bc2637c78f150d1ade35b878093e327c400a80110026231a595c2a51129273619e878493931b9c57a49c58fbe20da451c4b70fbe228a4e0c63d112926f6292855493730aac17349b589e613f425349b1919a1bbc48249ad81b60e0c16949a981da15624d2ca590dde29524d0c2870516073a107c20f0d21267656d89998dde2bb24cac6b30d0d2646020803d0ac526363228c6e93170e841d68a4a93032bc43778ade928b251457589718dde2b624b4c02d00560b524a2c6e90df22b5a49ec54902ee151249cc10905f124ae0338154924f010401f8690924b15ac595401d92f2007248dc9651235244e4b0891292232564488490f92a2243a486c9811219242e4be890a920f2614483490592ea241247fc95d11fd236e4a688da91b3252446c48d592e22352466c96d119923264aa88c8918f25a44634089928a0222461c9451185229e4a188a6807700a401d4031927600c2445c01f1115248e0168d22809700a40254045811a0112023c08d008d01160198044808f00cc0234089927a022200ac0150111004e009808880230044044401d9382007248dc9ad0039244e4d4801c9223268400e490f93320072486c9c90039242e4e2801c920f273400e4905937a007247fc9a50039236e4ca801c91b3264400e48d593720072466c9b5003923264ce801c918f26c400e48c3931a0072453c98b003901fe03f801c80fb01f400e40418082007201fc03f003900ee01d801c806300c400e488b92720072040c081003900f601e801c80b3222c02c4009911600223fec88b0ff901d646a80748fcb23543f247e791fe1f9a3efc9130fbd21264898848904b244c412481f9226207a3fdc9130ff5211e4928846903b249440e48579246215a426c9231099206648d88188393)))) (q (q (ReplayFast.packedGroup 6 0x1f443e58ecc92cb15a400f800f001a002c72e890d1c4225f47748e5312ca1e044ac85730fa223fc36489789c43002c006800f0aea3882731c01f001e00340058e53121615d44a483231cc539762b485e11cb93cde0cb810e9e6b1ad44064f3381d63cca0c6c149073e0632799c5f51b3d3cc608582fe817f0db405f82c89e5f1b347674f2d84fe0ffa731c5971cc53c9e2928f269e570f040874f298836190432e4f278be61552792c5110ec13c8e3fb80449e43038c1cc82f89e3f007c014802d1cdb1ae47364f1d878633e278dc51d0aad2086191810310413c66081858b18a53c363e38f0c9e2f06e431c4f159922155a789c01f005600b418c82d49e23030c46c494d838a06ec160401f80160034007894d1216007c76e4f0f8f923c363c689849e17326c2ab4ec9855e148c44a44e389c6141a58fc419163d254676487be929b25444a68f09805600b419a82d49847068c6114ec98c223b22783c56f19113c1635e87809e07147c2e485369dff16142a44ec18d6a1a226cdc84903b125464a88949003e2564007800d0016366c48d858b1dfe24343e787d11d813bfe3c6898512a22524005800f001a366c48d858b003e25643e487cb1d833b044be4efb90a207ea5a4c33f1691366e4a889490a9e3bfc2d1833f1df50da61b48d9a9e0317ec22585529dff007c007800d0016242c76ecedd12b13bf648a8057123a20fc2278c1908fa17bc28286309df700ac014800b027a05040c881129def1ae43c34eed801e00340058edd8f921f3c766ceeb130933563c8890c92a3254466a898492a3003c006800b12a2242c00f8ecc9c433b7448d4cd5801e003400589511216007c4ac878d0f9e24324a8c9510546007c4ac8303001e00340058cd512ca03b477d8eed018615bc77b8c5f116e0b0c62b85ef0b8a21a447f8c390b3e388277bc01f1dee256262bc51d0ade030c62b4efb92a233544b280ed0546007c4ac8303001e0034005890d06d63bec2b485950b3e25844ae80c30a3a315e74382c310c221a402b8c3918ad3bee005800d001e243400f89590fa23b067608780916f030c2b788b71645388608f81a30c6933562c48cd512c2030c4a882a3003e25641818ef7058638844b68ef98d8a1e0277bc00f001a002c1b5835b1a462432710c58919aa2584061800f001a002c77b8e2112193bde4348bdd001e003400587810d9e25742bc84230a723a7e28f8e96805f1b240174cc98af23322710c00f001a002c3c086cb1d3d348e3c988c8803f003c006800b003e38846914c878a3e15bc59185f3190d3b962ca8c409c4338844be8ee51a8625b24a0c12112820baa77ac59f0f013bc6364878a9dcb38844be86f912f20cec76cc6cb1d9d3b5e38e880a9d330ed407482e8805f00bc01485190b0e12a2710cef1003e003c006800b1a471e4c4864c7390761dcc44a8bdd10a6245c29c82c50cb21df200fc95112ea255476c8e99003e25244c2800f001a002c485890d1db6236c183893b036e00ac0148c7310ee2484691891b0b160ce40a04d238ada1df43e3869312f20ce47674c73836e0034005800f1db6236c18383ad055600ac0148c729277002c007800d1226165c710401f801e0034005890d003e204648985e11021007e4c2800b001a003c486890b061a3b6c46d83ad055600bc016857b018624ec1738d23003e25b436086689a47003c006800b121626144a1c7c7003924ee4378b5517460b0c1ac8ed70f55007e014802d03e2007c1628ba3122e1df43498ee4803f07c44a1893b0052007c01681bb03aa0a8411a86930d9a1df44ae891708462d545d185390a7a36746c68d229d33002c006800f1db224344ba89851d322542774c58319a93a66006800b001e3b6c46d8ee918823a5c4aa83ad0556003c006800b0ad216242d1896511b217cc74c4ef3801e003400585890b46167c4b288d912ba108c7434eed801e003400589130b2a388276cc95512ea2544776894d1de23b644be4ef192ea1f044c24eed930a003c006800b1dda3bbe3e0890a9ddb3ba41b38985075a0aac007800d001631042c485950b4625944b088d901da030c73e4e63805600a47314b5f81da2d7c6444eeb8f1a2432774c307060a25f477389489d673acc43a4ee18a3e3b82773c33d16913a9e3c18d431d4e25b2772c2a104693b8e2278cf09dc3030c7394ed9805600b476c49758016003c006879512ea1e34486802f005a199c377896c9dbf205c48a4edd8afe335276dc02b005a0e1416b4ed986620b5276bc00f001a002c2e285d9118e3b5628f853698f715b463d44cd899613346404ed3840e0efc17e4ed18bba152a329cb55112a194c29a4ecf805200b4150823a9d9b1f244ac4ecb8e721cdc0444ec98c260222763c58917553b1632086430fb13b0e1d988e69d831b2c4bc4ebf916e14f275ec33f0f093a7e3628e9e9bab00ac0148dd49d7719043218b1e9d73164475bc33f0f0d38f671e81209d6b20ec759c84319e13ac62278cbe98bf14742b780c318be3222757c56f18f13ab62f98c789d57167c6064ea98dce0072753c00f001a002c3658ea58df200725e2cbc50a693a8e0628ea1884a107c58f4e9f803a1be44b64e9d8c8a32a274dc0ff02713a66007800d001603b41748875108632242928e978f22231a74ac57f0a8d3a4e06c82d29d23155c648867c9d1f) (q (ReplayFast.packedGroup 6 0x277604d8097196618dc2df807700f62774502858918c9277604d809900f201ec3c68a0d0f8e28043b3876b13ba27d4354878f0e95277603d807900ee32cc3d5878d141a1f244f083851bc60ddc4ee82a50132026c3e38a010ed61a4c2df8c670f221e3c2bf89fd13d218fc04d8097196618dc2df807900ee01ec4f8861d0b16161c4e889e5199633ba76dc75108f93b6616a80af12753b3e17f822505f13b3603c807700f6172430389f09d9715c46574ea78a3a32ba30fc09b01321bbc30f4e9f8b1216fa5ccc9ed0c1a2e62745c8951cf721bc5974e65828204fc05781129cc703642a34e5d894e3a042544e2986320b4a713c6cb03fd2ede0bb8bb71c4b006406f4e218d722d4a705cb4d00ae382a70dc56f164536c62b98cae9b2f160c2a24d878a56361a0b3c5c30f3e063c0b381549a83146435984610b0e35046d88e1b1b2e0e4c7108e251846183c31981910ac93896399860b0a05388639a868f04fe1d926cbc9d90d6611842c38d971c362e4c66b819d0c16308c5e7890f015e151a70dcdb113b21acc23085870a3235046cb84dd174a178c5c98cd700d606743058c2305262e826d8c9d90d6611842c385191b2e129c6f3882f0d1a1cd4611860f0aca041c102803a9b2f006c343855f0d1a1cd44b44cef8a3e15dc5874ceb8a32164c3184ce18afe157a641c6b5187f08243444c2393b2004c0088015121d2dfe150876a96f32d1c54687c915f92d1e3e087cf151d2c765468a7719c2297a4c8c947139e201a4c2c6551cf523664e88013002a004446c497d85460c0c17349798e1a28fa4bac49b176d002e0058b4692db002c7454969801638a24b2c00b1cc925860058db092bb002c6cb495980162dfa03fc00b00fd01f6005807c807b002c01e40818016020201fc00b007d254600589908083002c02049278016249a2f5c00b0bd525260058cee9277002c675438980160e22035c00b00d5242e04d80971905231e1ac82c69187135c260426182d60552126c26104992046408801d11860cc4463890a918724ec1c28c430016230c168826319dd24ee005803f007a252417d800b127601f403f89549293002c49d807d00fe0c644aa493b870a0fe4198890b10220074463c78d0f8e241a408c00b070a01f403f8791127625444638331065e0c6448588d912921e3c3d58955120a1e4c2e283fd04a209a431685e103a207b43b58913119a1a4c28f857b102218fc1e54949870a25224aac78d0f260f5a4a8c385053e252600588c3129124ee00588c3070a01f401f803d00fe24ec14f894999de1eaa49dc3850f260fe43c682fb07ad236e212841f1639204600588cd008200ec20b842311fe14645bc468b8e521a2a3a7c55709ce1552170c5190d660b820c0c0eb0aaa060408f41118aaa308c08f4061801600fc01e82a3054a243c08888c88053074c15382c4803f0f0c007c32105f90036076811e8017002c006800f003e01840148975130a1d3c4858f0d0f9225e448883211e5d1d3e014801f001e0034005874f12221fbe2cf8b948e9f25d44c280290f9625e435bc6c91de9022628c8760805f167c35b402980c2002c007800d1022257470d896d001e0034005874f12161a9404484230a3a0184017801f00520c043be891716aa14e477689111db60c8c78888da80530184007800d00161d3c48580291e1e2562014c00f001a002c3a7890b1c3625b4352808908461474030802f1db6236c01488d90626030c016c77d00571fbc29c4029801a002c00780610e9e242c7868979005600a40db8139003e00a401682a104620bd41ff474f803e1d3c4a485a31aad1d3e006800b001e3c2446d8e1b12da108c044851d005e030c29c88af169a007c70d896d0112003c006800b1e3e0ca446a87830c7a113c34c86cb0cf21d3c00e4061801e0034005801f121a01844ac87cf12fa0ca4005800d001e243403089590f9e25f43e8897912d2236c49d830f1292168c710493b801a002c007890d00c225643e7897d12d2236c3e289850f322554152836b199a25843e889791c3625b43658ef30f150186005800d001e243400f8061130a1f044be83251d4d018e2cf8ef080c3007c7898321003e0f0c044854f00c6018400582f90f320e5c1fd8e250322043a044c00f001a002c48d800d0016003c00f8089003a24ec007800d00161f34786890c811300bc70d896d003e00a4007800d001600b44b28911194e236419082a11db23b3c118890b0d261ad410388d50c7a3974044860b12a20edc1e18955130a1f044868edb1c4e236c4b083130efa0a9448b8e9f11292546006800f00162594488801f06423974014802d054208c41038ed9121630fc48687c1130a3b2c4a84c3f801a003c00589651222007c19082a107fe068c17c80e3005200b411882071cba02243058ed912163b3c3498ca711b200bc76d8e2711b62584189877d018630fa72ec01f0782042c17c4965801e00340058965121a1f3c4be85891c43007c1948dd58d961e2a4b2c01f0f1a26143e4893b97fe25f2017c01f001e00340058569005e25244b2890b1276246c6ea83231db924ee007800d00162594485802f129215b4489893b121a1f3c731891092cb00bc4a485691aae007a017c569003e003c006800b12ca25842b785790af6246c47f897d005e38845ca89109c43003c006800b003a) (ReplayFast.packedGroup 6 0x7627e4c5830abd3f1e7e38a15061628427e3c315061a292a0cac63b032a18c27e2c6e9157d3f0e0d683d101fe06822dfc2ab173a2c6c1a982e9047e16fa666c331199935963448d650d193f063778ab88497092c0094fbf8dd22af21b9c37506e601aa5abc2a312110dfe3568b5686fb0dfc1be806a9f7b12b45924fbb8df22b0a7dcc3b705ed25b6227882680b7016c4b6496980b625a24b2c05b12c9258602d896092b3016c4ac401380b6004a008c05b0021005602d80148bd7016c2f543c980b60f224a4c05b12910e2602d83888523016c148404b80b6012a59fc05b167d01ae02d806a9f6f075412e82c09f6b1acc3998fb388be1a3a7d8c05b12ba004400a801300821a3a7d7c05b0b420ccc48580d90a9206cc16a854709ba079c03547eb8ae21faa005c0d900153eb63c6879115a53eae13381ee9f530c9c6bb4ddf80b600546ef4fa795ee0e945444fa58c6a18e426d851a8017016c74982d50016099c1cac17907293e8e2af85670b1e04327d0c05b19fa25b2776c05b05f61a3477686889f3f1f343e78a889f3b15847cdc0af021937de6fb85569f33016c2ef85e300d5232602d8013002200544644f9796f22be27caca630f9229d27c9c7c10f1e29126eac33b1ba9324622785731a8a156664885589f2313dc20984c096f71aec5bd4f8f82120bfa4d0c1df13413e36041808708d63e2e00c810e9e6f065c79b4f8982de06e27c3c6a90d113e162bb86a5084611f27c1c45d0abd3b863668ee09f030c345164f7f854235227bec6930ec53dbe7b78a40909b21344224f7b8a3e22527bcc6e714753dde0fa81d69eeb06dc31c4f738dd228fa7b8c8570ffd3dbe3738a3e9edb0a4c3b34f6b8c7e2c3a7b4c3c7078a378a7b3c29f08013d9602d8e4912913d8e02d87630ec20a7c28b894907121eaa083c10700f9022e116808a9ec30eb415582ee9ebf146c3184f5d833a067c17c4f5b8c4e1d9a7acc20717953d5e10282369eab16242af4f5384261a227a8c3ad1e9f22547a6c92d0f693d2e27e83569e93108c2b5851d18323d1445e4f47884615ac28e863d089e1a647a288bd11ce30643d786789e8b2d543d185349e87167c19d8ef09e831bbc51f4f3f945e0aac5164c69860631a279ec6f915053cee0cd83d29e7329cc37c8a6c9e6f02cc0aa4f338d321a5454e4f2f80b600444b24979948225e451e4f1f81fa03840a04b218a42074c5904f1382021582788cdcb197d3c3e10382f6879b0f1c1e68a8d06b629da786c2a30a3a03b4061856f060a2cbc437887516aa30e442185370b8a0442122c245165d3c2602d8013002a0044486447188e23bce25284a709b21102776c19b167d3ba6024823a9dc3012411c4ed385162572739c10b0ac1257602d895c9393272456e4c658a3e39ca62fc30918c91d161518c5e8e871d0c04387449c2b147c70a48db804a236a746c0391d1939ce1528e729d971a7c76549fd8e1a27f2766c2a51dc1317e1828c5e9b0b25bc6c24e6f8ade3cca63ac64518e9351634e8eb099071cd4641473b8e761a42667c3211da509362bf8e1e80f313dc03c41cd839a093265dc0b31cdd32d620b849e992f129427884a898e31be457148d580b6004c008801511a9317602d80130022005448849c993922bba5abcb57124d30ee0598f36924f016c00880150026249a618c19d05fd30861058ae486af016c1ab495d80262572604c83111712e66361878296ef0aac1754b2386320f0c17b4a0d875a26e2504c31f0f0524ee00b81e5127528161b58a01860632ea4fcc0b9058927d6081831d05f527b600b80dc93d3163c25449e581860c1416149e181b20ccc16a49dd865a0b424ecc3a512f9275610182f693a3005c0704937873631c2485c3330b36036469f47bd85460baa2dfc7ff01ca1f6204dc3c3179502663988936812f0a8c6a2409580320372045ce8f1d02129a03dc63d0cf501e6209846c80ef0a8c161405f84ee2c4202ec5250be6306202dc05d011627a44ee8a090136025c03c807700f616fc2b485950b2e15fc2c98a0513a227b44f287c10f9e1f3450689e11402302404a877d122a015c485863713e217bc292805a80bb022c4f485d500bd016e04c809700ba016c644855513b2038c1e188a90f320e5c1fe4095813602645bb408b93ba28240458095141a1f042df85a31409187e2e684210a69025604589dd141216fc2d18a05012a1f34500409581360264618809b01321d9c04585bf0b4227945cc844f18421a4c2d18a050a3a15a404d8097012a1c2c6678ca90cf217bc47388ed166618dc5aa8843123a17142ab877d0a6e038c18080b70271022e4ee8a09011628143e08a0d0f9a280461d852f0b7e153c2d387bd0d7e187c4fa47bd93ba28240458a050f9a3172045c5bf187627444ee8a090136026404b808b0b3e18dc4f287bd141a1f0c50086cb0ed51ef62f7851d0ade3b343de89d9191222f45aa85351646105c21189d513ea1b140f586648f7b14742b787bd13c21f445008cb513f2249460c89f5117a1af45aa87831646325a65ac09b01321cc465a4edd8d561e0a74fc0e3181d235e18480c306d60a8c1228c648c031fa446b86009b93030c1644ccb81d617f42aa4cb3864233e2633c4eb1b9130ee4f68c3b1d3e281261dc9dd14122e6461d4c65874a2cba585c6af161527f634e86451b61))) (q (ReplayFast.packedGroup 6 0xc044718981133a29dc56e897f138e281c5778a5f148a2be4514865d03a61df437885bf122926763e0899c91c7238c598889f123a1df454f8ac11c062b9285ac393010604c42a387970b2a3e5a850caef0e2e2b9a777c51d19513a96008801c960b3a9448643938f3e0e4a4d8c9b114ba0c0c54549b196022c12495ca7114da1b9c53943938f220e4a2e0c015002226c47844393a1660e4c0cc892b093617043184393a16a0e4c09485c31dde42ec36490a0a17742d41c985c3033e10fc30280149ddf1e5c0cf8605002a00444838eef1e1140468088afb0f862bca098c0b10261216642c88870ee542e63e88a7ea16f38ec57c50b5a13e0a3414090b30ecd24ae21f8443003224aa859c49909b2110a857c281051a0e0c26c8766841f2bf457a87cb151904a6094900700260a141ab820f0cbe073a808c7c1202132460768c90a15b1f1c57a5007833e066480385c2841f1e6c85686cf041e0a2414290ad0936073c21984990f2e42ba858c6cd20fd42be3c88f9703b618ec0da806aa15b006c21e84d90f2241fc855c281051a1d9a107c79f041d12763e1908a841f04a4107865f093a401e3cd88e0841f04a48558499091a006c20b84410726401c033849d002e05542e1879b0f2e083a4bccafd215e2b7a107c01305020a341cc8791215a1b3c009820f11d6074434986030ece42140ee897915ba2b7c3e08ada92f317bc32e88dd16da42c43da8979190a205c84e851d0f8e2b02858cafd215f1be457b50ad8f220efc3678f96a157006c21f843b0cbe135c24ec49d200f067c0cc85c2893b004c1ab8285039d08461e883cf002504a63cf82110f2e04a424d849d091a10cc3cd8085010e0f5c80383d4a13329b43778a70a00f021c04286050a8e157c00b820306420bec80381db1f96043a848d0a701b60784035413182d20552094c79f0f2e0844848865f0f36021404383d707aa080c84c832105f6012c09481310a8d42661018321200f073c8038230a12302143cf801b002e10f403384d7213113be15288588423006c10884bb09de13e4848843aa153191433d509d955e147455f509b955a191455542118f3e427404280870f2e0f5c84d86050421429e1c190a586320b42851ca690a3a299a108c211010a006c00b879b0b861d0c0aa80670876123424c85028423197c043801b0f361ab4108843b039e01a4127509b8f3e427400d86bf0876021400b909aa1431e6c84fc79120fd42763cf80850726005c00d84412137019c84cc1550c0a170a84bc32f1d2542565768adb0dde2be26ebcdd715d9424e56b871715a93e5e82e8f96a123126c318498193022bf2847c67f1536113c55e4e9d957e2bdc5718aeb211a1c5c74e508d95c6113c54e48eb91d62b5c3228ad4a1172bdc3e28a889c7738ec579508989361264318508785a20b5c19980dea10b2aa455686e7155d420e57a8a8d0fa62be2840c2a305cd3dce5228f73148141fe4a289c89ef329047bc8a3ea0fb2b6c57986f915f141ee24b907989b210ea83bcb1705cd3a9675288cca0eb2b9c2e48ac8a0e7113c28e847d113e20ea838c06700d20e5a837c3a907562c42836c1eb065a0b62835c31318b541a6307860b120f004c483506789b2137431d4f118c8a3c42832c29520c70efc1ff506185421ad411c4b218846237c5aa86f11696373429e8b210a69417e3608760a0bb2d1c54587c515f5416e64085350a3e2ada82cc1dd1ead415e5dc877ca0ab13741c14b618a322d82829c2b3102d4146357886aa09f07ac3578662a09b1614731504b83ce0b62824c55f0ac211a40808f2e9dff036477f504794b61be452f50458d5e1a226aac1471aa9410e52c86e714a941063778a5ea07f049c7cd49a5934a297a7fbcfc115793f4e3df8fd305fe3fdc4b0502584260bfc812855d041d40f6081903b8b16158281cc10306460bf281bc4310cc140d62c08f82a0670f3c1e8801481bb152449e80dc825b152c0968544a05f0c9c8174fb38d763eca818cab31a3334645544fb38e7e3eca817c3d1205b03fc17e4ec18e623b02815cabf1f762ae2814c0c314c631945464fd382163f4a812d02505fe3e3c7e9901f0079409e2bd8577142d40961e88f30a047106470a50218df22bf280fc4670d21407631d860b0a35406e1908fcca027082c19086b52025406628d863aa02f10e480ac3890f55404e7768cb2a0231f3457b500f829602b2806d00915ed402e3118766920f004400a8906a013401457850078536093a802c6e715bd400e1e0835706320efc79782faa0031ccc39a8f2e9fff2a3c3e98af6859b09342f082cd0f553ff602d87aa9ff71bbc5414ff99092200a7fbc61b02161a142b34ff58dde2b527f9c7310f7d3fc618d8cf89fdf119c234801100813fb60b881b892370054008801312353fae18d8fcc9fd31f3c5734961842625842b34fe78e6e3b4a25cc4b90a06136420a49658e721cdc4b244e38906138c2434fe58df22b9a7f1c31b1e1d3f8603584390a893f7e033816f0a3618ca7eeca9715423f6e3778a9a9fb313c42354fd78b2e3e642a34fd584260f3c17b4fd38e7e1d04797484d83da199a137c1bb04de09544264fd1867206dc09d4fcf8d2e0c1c3be4ed78a3a209a645c71f1dad13362668c8a9d971c5c3228eca9f9b082c17d438387060e040354fcb81ae01aa426c1fb109a) (q (ReplayFast.packedGroup 6 0x1e5c3cd86030d821824302801501661ad47cb86931eb22604885c8eb212a1f045778ae70e2e442a868d0d115da2b9454f8ab11582191438b8eeea2ef2ac428e8ac0a1eb3ffc57d8af30f962a2a7ffd0f51ffd3bbe227856b1ddd45d63668442a2e703b43de517194ba0e94545516f8a3a30628b6ca3b1e833d04522418f8f3e063a85ed0c3217945ae52c8abd0e8a288a8b4cf411475459e30390aca2cb26744c0516389e614043b3516195c61f0c5744fa79f4e296a77ecefd0ef9457e541915d8dde2a1a8adc44f1bed456654c85711575063e3c8818ea2a7084c17b418f831e1b2c8a991578f3641fa85ed0bd156945563cb820ea2a71b140c74c9194ca29bc5398a69142629246488a70a2a32d546405135a1aa44d4517418f8f22063a884c0ed1acd39568848e550aea2a4a8a7c5971cc545364ae8f2f05f9452e27e846c8253180c2bf812911c213dc2af51498dd2288a0c7c18f227b1b0489e4db99b7229e20cbc19d032d451e1d28a62832f065c2e14dbb9b762ad28a2c62707f9450e0bd806a801f00f401f800ea283291c1888a8e9b5736ac544513f86360b4289ec797215944ee1328396a2732aec6448a20a26f2a745128a5b211a33c2870d0e115822ac42b78a26a1c3438455285751431091e1a8834d04e2091a89ac36b14c544ce39587be9a1705ac6855131949a306452b512f8556209a896cff903ad44ae1558a5ca25302bc01e418f8f221e6c0c75127865a0b52823d04714a9449618383131421448e0ed8230a243296c52083070585447e5618ab3148a3054514511d83b6073a0a9c15300f9063e0c7907ea237079c168511989f623820c7c79b031d445e53183a5149144560d78e7ea2270d9c1a851118ac602bc4a8510f95862b9c60c8aa0a21b0e6c52f4f3f990a3cfa106c2f905ee00f41068f2e98a70eb4527418f8f221b343cb818f0c0617bc0598693087a136462986b511d626047cb82a10ece1c2c4ce910b95422b9c561843f02fe328e65187b4a213286c2b88a16a20b1cd48824c538c0a18247678f2f040e2f2c7cb443f94ee0eb452f418fa1fe401c3cb80b30d264224704843d087e44242e1806709b23cdc0c78c530b2e260435a82a111d61d9c385899d166b29dc5508ae715f2297c5618a2905560eb40bf830d166a2cba0c7c5c30c66063c0944c538afe314a884ce09087a170c0338f371d9d441e39c910585321d9a880d1010e221c3c570510395c62a7455f8cbd15d54406571871715d543fe26e85d5088143f635e86c908790a06142828104d143ee52a8307147536966d28ab8a1f32b0c5228a5f012e28a287bc19b1e5d25d629f8974a1eb1f243e38a88a1e7176c03550ed9566147456140b3816643b436290f18f2e1e4485650ef85ae0b4418e80dea1db1b0405950eb95622b0454f856b156229d45768ac115ca290c28e8c810c8a0a9471b50b1810a42c2874c31b05a9439e53490e581da284a871caef15422b0c5738d4515e941b61c1906c87db0fb431c50e18af615b450d5083964e32027cfd0831f3e2bcc3e88a8aa1bf2acc5618a5f148a3c3451450dd9f3e2a343e98af4a1b70c7416a40b38f3602ca86ccf3914ed435e0cd8199016a01f286ac36706c228c2869c38305a542c604383d6816702cc2ea80b30bb202cc26e90b1088502ce3cd8791016543463e08aef15662b0c5738aa10a3a3b2a865c8e10b86105c34986bf0cda432c5c0850509b210ec00c81670c6a15a486990d50f8229dc5778ab315862b9c55090d1148943565588a7515da2a7c5728ac121a2290a869ca7915e22ad45518a4715d22b14868c2a50c8a41ca865c5670abe162c65d40b381661b1486550cf8ae215b454850c3a1862ad26e1cdc3148d432e3cb90cb2159433626b8411087542b68088afd215a2be2865c6c1016543263368566a18f13d431b50c587060b5a845ca7514860a941a6420f841e422c24e87d1151d430e551856b158942f65788aa315ee2b14574844f0a3a19143868ca8928f3b6417d40218042251a85dcaad154a293c5488aab1432324455750af8dd22a22655c2a506b60d32493caf10dd22bda2dfc08707a502ce3cf80b287271c5c3da40b38f2202cc83f41558afe4302094c1290b8502ce365839311c61e5c05983d7010e0a3414481550502402c30190bd0ece12642df86270bde0e643498815016e249c2008359215e260484a87c114ee2bbc52f8a4515862b9c55082ab060e1c5c2b8844f21760b0a493c32d067226044ce8aef14be29145618ae714521c5c04b8cab0f6917065308307148d04a60988546816742f44718129077e02cc30285c081670e4c85e8e53077e1e5c471869319d638242e18131102a15a42cb892705420c8486186370ece059c1f4870b01660b4c17d81f11302267456e8a4515f22b9c5148aa100f62ee483550c389b2144400a843c924f249c31b816707de00443998766924f1d642888926a18315842af8f2f0212118c02050bda17a41fa85fc63f14e142f63659006a177382c43050b595061f1456f50078f2e3e5a2dfc6b30b7d380e7fa8ae091c702148034155810e23842e1815520fd16fe348849b881e11aa0aac393010604c42a3849b0ad2050c1408289051a1e5c1cc84170d2642d41df85950afe1d9c2cb850509b218bc21e80190806103c0aa869102ae05ac4758401173e) (ReplayFast.packedGroup 6 0x1f4454151c99e7e2422869c32d21a5471e84e91a114b5471614d83f6a36b2acc5618e1b148946a639c91a5878a1efa8d0c2ab1129466638587bea3272acc2b68ac289d327dc27489e2a307004c00a88cca1a3434454b51678cfa0b8c40b50d195aa2aa48b78ab8a12f2aac55290f11521415604280870e6e0f4c3df5053836a18da7f2c33907fd3e4e07e803c82531e44094489786b20ddc16182a514f11ff63fe88969eb71b9c5114f59945e0c4c509492392461b9278cc6e714e104a609490ac91a73bfc59a9055212d174602c88d30ba13b0e1838c549c6b0c445074e0b95c63f9456a4d99877e3d62094c79102512cd62cd8e629333363482987d8825304a48b3879b130104a63c881289273067c6cc4559854a205a16ec2990e5e3d6a094c12915f2459c56d879b13310a0643782e682531e443e086931f2e2b9c3668aa1233204a42f786030c0a18245618f09089e1e6c57790a1197a15647058b3301c624544988ccf0efa1ed416e8a5e825324e47cb87c10502459c56e86cd154246642ea8ae70d261e6c57790a10f3e2cd45228129158632f4599891d20d628a4631c5971c6904a62ea857f0ac218d40c88128966b2b9c31e85d50d26464c1c185170c6e18c40d783e90afe2cd405991a1021e3b3a49cc7c11f2e459c1408add0d9a0a848dc8a2915424664573863d0baa1a4c3cd90a10f3e24e4522906b123a2ccc059817f23522b0a49cd0a1054246e4573863d0baa1a4c1968b9f236a0fe40da8129166a44fc1df81e71e1201ac28880b30976137a094c5d50afe04a42a242818f220a042f786930c0624e436690d092733e5c14086050f82182478482991566180c561851d0ada459c56e8ae70c7a17bc25f872f1eb62c8453b86cd1542113c41382a51f2612f61c18b9e85b30e1c3d542818f220b648b387c11f2e2b9c56e8ab30c7a1e7c53b82810f362bbc3668aa1234a3b0c63190710a2e2e0431b9183035e0fa40258a29065a145c3668aa105421a4c05984df0ece12ec25e8ed3046207440ee8b4b121a2cc449c891d14be0c343be4c63884618f450389c712fe1a4c0358383036a291431b82a518c614148398a2923062b0a761c6cd234a2a841508aef14ee2acc8b38add15ce281c4e3897f0d2646e45148ec3036a01ac78c8a4518c71bcc6314f1985420cb41fc85170166137c3b390ab09761d2a761c2a1237228a453b8a07138e25fc2008b9f06020c84522877d1e7e318c061891706c62cb2140c7c10f3e29dc8b38add15ce18f45598a07138e25fc7cb82d90d26094c034879b15de1b34550919908460a041c18a45054a318c514918315862e04282907285032a84577829f04a629dc5598ae7140e271c4bf91b9009628a46318a45236a0a02631c63d054a030c835831318e6245c5d186f11b3a00a46314281853e01a48de81e723820a041eb826904060942590c37307720ff216cc5d922ce1b342e287c10d263e5c4bf89c7140e2b9c56e8aa11566175c87982a1233218f421182530f362bbc85082d9070629141d98a291642239c48b817f1f9e2b0c78c8a5e85b32a848dc804b14520ecc522832d03ce470416c81f1016e3b0c4c6453391be2e8c2998894a387005c06f43b3a0d6030c1d98916a3830cb40f38230801f0c844ea8939001d3e1653482a5146d1c1e32e84d30e0d13a6049808d13d6113c24244e589d213947c251bf857614e28dec2a1065a0e0c1fc44bf8a2e12fa8ddc53d0a6a0314631437986f2446a455c2a10ecd138e3fc88ab008a138a8dcc339236f06dc20051b5835e2e7a0b8c1710c6d46ce39084550cf112fe05984be841b0c6422e8459200624e410644bf897e175c26f51b1807200dc33e51af836e2d828d6c5190b0e18c28d5c2a3112946a62bf8544a2cf1e448b35027a04e28642be8a90a34f400c17c51a58ad243cc31a8631036a145c03551a394de1c5c53851a181a6152a8cfc0fb0079467632386788927159c249856085cb15c422782e519fd466e2268c7489971fa445684caa33315f42b8857714522b0c55986030baa460a8cbc367054a0d2a265c483090a132c28351958bfa1ed28c9c5d5229d45c68b88afaa3232a842278ac2a31f1cdc3b34cbf95de32fc57a518d889a2c5a6efc0111bbd462e28e87eaa313004c00a8011123615c447f50f38bae43ca8c3c58b1ee909861dc8260995f15ac65751858e2e32a28c1c58b1c6946063e28aeea27b1f0452241978d5641fa059c0b30bb244f43cd819720fd45ee545836b148544f636280b30bb244f28bac98b1b712d065a0914ca2cf1b04856510d8c5a0ff2885c7c5150d43c631e817ea197443453b50b38e6e1efa2acccbd089e15627ddcfbb157d3f6e39c8f6c832f02cc26e81970d8245d20cbc5d501671e440cb879b01661b1483f4bcd9fb62a5a4cecaaf157e296c3a28a2484c30a641fe41978d9602ca0c7c56b0ade285a0b3c7c522bd02ce878818f0822459c3c887970f361e7c2e1801902ce103c0598f97211218dc31a917b09b21d7c130838307fe065c5e690cb2166165c35a8f970d2623ac4c08321133a442c3d78b34a19710443cb840f032e2f343c8801902ce18dc288863521123e5c3cd879f08621aa42d38b41219545fe18d82d2a2fb0a8419083f6a2f70ff43af8636a2cf1e448b351798dce2a228b3c79f031e459c36685ef22ce))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc8cb8143014e090c12085c3101e130c20187de8cb31e8c70d411da00e022c5588ac122ae0ad42e290f31c360a7c5138c350ec606dc8d7874b21d60a3420b83fd04ce19a202fd007011629d48ab87910ca20a945728af906ce41f45588ac10a3a225445e88131666205c4148861115e04d454f91af0a32289c87080c31c1a386c16182c7084a17142e7830103a2196402f82a10c6e039c11d81a300860472803c791200d486e322920f8f362bb26a3c5a10a32351a803c08b200d0e7e1cf8caaa413031429b42e58d3e0b921d9c577076547367f191cc848b0a8c1225025879e40927d0c6bf1f4143c634c90f0a40f1d34903507785d203c407790768df71a8c37d51cd86664732266c56b0999420e2b69082a04b1d048124eaf8a3a3aba7efc1771fbd41ae2be906a98d30a8c634516f8ad645ba8e0c29b2381481e3359206a2270a948894fc38c263f0a832c32120c9480634b877c9b13162c6c451f18c1a40f28bac34322e930561ec8c1493630ad44d84b5986322d6272ac7751ca912763d6849ca0d318348344bb78a862eda461c4111185017e5c48a03138625ec0e881d303aa20043ff82a10fb23ba42298a270cfa19e42ab80eb00bd3ba619c8ee88e371c6c0fb90a8a3df0d6c5005139a272295a8e3caa514fa28646358a4ea3032b1453c8a2b151e36ec53082ab1d1231aa045c791011545569048a468b4b16943c050ff858615644304e8f8ab221847194d1f9a3e2a92045d1571706022a716c1e503d608ec11b8295042907960f28662996b111465a498b89ba1982045c98b1a86022a702c7c314e5372e3e18aae9ac7358c55a424581860c141224d639e7e2aac4af89e7134e28d45278c53155a47c450c8367012e0c144378871174621fc484892f1cd62d3c8cb85270f6a06f412085fb0bfa2c52638c86f012d262e04591571792262c5228ac315662b9c8ab87970f362a3453b835b0a3a31c47fa8a289317022c4c591571791262e8aa8e27131531c61528e3310c2205c322918115e1262e8ab87971dea31c44c58cf3150931c67478a7e982b317c1848a0e93173cfc3c187810602168c3cd898b14c629f450a8a7b149628c486a91ee93173cfc4c58a6714f228bc52488d71425262e86a922313161f14530498b8a3a358c635886f174624247198a3e8f13098c3b540df9af23a1a045c98b01be2b745598ae714ee455c2d48ac301161e5c3c48aa10d32483c09a82ab1c59022e06f8ab314ee455c3cb820f15862b74573808b154204d415582a514be282452241358ad6147431e8dca8117167c3c581350115037e06f898b8b12262a06fc0df182a2b643cb8e04982b037c60a8c709ad3168c6b4507385560d9c1828e86982b41cc8ab8ba918291e262cf8788a0e7037c8aa4c15982a037c8ab91c71feb168c75b4c6b85560c246354c158b3e262a06fd21b0676455c5c1921b0652486c91080df14da428c524833f14d229bc8ab8a13182a29942cf808a982b15bc211844f19e222f419a8b55182a28ba06fc0df24022ba475ac7951fe933ce3e28ae881bf486c910915701be2a0c52a839b05560cfc1808ab90a3a33cc50f856f01da2cbc43a88430aae113c0458a9699e7167c2d18a97143e113c67940df81be262a747c7c5158904d628c8b610c6204d474784a7081e43fa4c5d1570f01022e28c86390c6205cc0dc808501161daa06fc63d243648848ab859f0b46037c53f87970f8a3ad206fc5690b3e168c839863d06021e5c75a898b01be0cd479f40df8a3a18f444a886f11ce2cbc06f8a4ca4430cec91052238f8a2ad2910caa923fe2ad437787951559487e3c585a30b3e012c90f4d2f854208e411d81cb1f5634bc200521f854208e411d81cb042a0a2c14487690c5e0ffa839ca11055641ca75acdbb15462b145158a61089e3ad2839c63d142e286c28e8dcb9b96037a6b1c7c51455317e1818305142905a6155889510de317a06fc63d08461a648788d6320e502c6058816901bd487631e84231c6d486e8ab8782a433136c3b551578f22455a71bce370a69485e5ca820ea2af04a43629156a42b191490852138f862902908cdcb02fd47be0768c56a2af47bc8ab4e058f863812907c97f140e2bd456e8aa115861bec906caf50e222bf28e3c63d238d482e8da8a28a4132ad456288b71455481e880870d15e147a62ea85950a893a960098ea48dfb108c55146fb8a3a108c2b590f111ce1bf437d91e8a38f1be45398abf213a2a748468a2514b633c48e388bca30700448c1520585562932901c1d1016e0b52900c7c5150947fe3e28a7c9d6b0aac75a51fd908620ea08cc42305a60b4405b81d1023147ee0e5803ea3f317542ca80b30a8947a65aa91e9190147de00c810c98a7314c53351e9a3d214e28facac50e2e2af28f9ca9b0e2e2a8a849d09315bd47c65568717156947be36581289feb2b847fa8ae682531e5c09451ed84c6099c1fe51eb8ada2aba593c56d164e31ea8f4c1630ba1479e28b85d71701479653987cd14ed478e57587cd15dd478657187cd15cd477e2278f10a3bb0a9478851db96aa386a73ec0ef017a39f28ecc8810699475e1e283c71bbd475653e8a31180a2852758ca6f14e629945388eb114d1474e0f590e88b7f02142df51d183ce44fa20ac4ff09f6105404051cf810a020c3a351cda29a03fc76751cb95b2) (q (ReplayFast.packedGroup 6 0x17e3cb805e831f13c431c408ba3e62a6202fc05f0c061e7c045405f8eea12fc3cf805f066e063c19887910bfa2e644bc90d89bf337e451448c994fe292c50a86078a3a3c1a25fc7751d6e1e7c02f808b066e063c2f786050c120cc4303897914d229bc5338a7914ca2324536856b0d3218f425f91a31d4d34be3658d2f1fea012a925c5170ec1492613f8762a48f1474908524384ca1daa75bc7750f3e017c04583370c0a18240c78eb7248625e43c890d8a48b322453952438eea017c19b818f2486012c8ce52438d8a35a2444c33d036e2222920ca9d0f9629ea4f2c2a313c937e66fc8a24a47f07b416b523d85321d8a91dc973137627ec592496b92d626cc4f98b24a473010401e8566a46f291452f82a3148a297c5149235860a3012919c43b0cc148c614b922f840e08e2914cae715ba18f4914522b82163cba914c6991695489651186ef143d487e0f881d10469451e1748d67228d14c629882c2a42721140ec519d8d8a0cd48f3518196ba0d5c6074c55865221b2181c30318a9455e061894090c7040c431514d807a00fc17d502b8d962efa647c51d191d401e0f686629e87199c05986628ffb114c8ce4427808e1ff42134f0f8d7a1982778c2a31031382e01c8035006e3a42679c7031005181e04586050662181c35e878b0f3618943118cf305320ffc146876899e71d2c7874979811618243028eb70f22181c2f78cf31c161e444bc902b208e0eb41558cfb0a3a3bc4692922524561f0c796c56b15393bc656e920d0c7a3d3a4bcc79112f133ce04586090c0a33cc75bc331172a400c17b86251e5a453225fc2990e5e0b742008383097e1d8a679c3310d96487a444c5a31cc9063e0458607148e22243c88a4524260cdc3288a35146e28f404585ef1bb648a47a1879b1e7e28fc322818e9113022c19b85ef1476222452086f92461222651d8a35146e28f43c88f43148a3d245194337866e298c04586070f22222453c45fd8d9217f219bd22f066e1e440458607041e1af45e445fd8b3e2d4a19bc337150a455c045860719e50cde91787910116181c778808b0c0e0cdc31e8eb6866f022c303820f0bfa022c30385ef1c4e460419b8a8d14be0aac757900714510cde28e87c51506292c7a48a7b0d920cdc50a856f11c946068c090078d960cda2fec791011618243029007206233ec39785fca45f022c3038a47245e48c63c88a44a45f1f1451851e783d6079485ac23b046e09fc10a4f0f8d7a1d8275bd0b515b9322637c8a769037322464d8c6a8e8b206c06343e183d63b620a6c2990e5e1d8a02fc05f07c2053453786450f3629c20a6c6070c0a18242f78f0f0f220534573836722c2235455d8aab0bde48a414c8a210e8a295c1928ddb077e23ac16e83fe829b1e4415a8645029a3adc69291e71a86489631e922ea3cf48a49128ddb0f36479a912c04b056a4892917cadd22171f0c56c4eb78c8a3ada787c7910c0e3c3c5748a850f8a2b9a787c6070c8a3adc3cd910b15dd3ade3cd8af087c3017c30383e115562aec5378ae90a3a0a9440b88611d6e455c5558abb0a3a29bc152881710c220ec5ee836722c248a47a18a211532030c70682c308460c044368ad49d6f0a945558a8506b638cc3e58a2115c638162d186cb1d6d0f8602f86070c0a18242f783e114f248bc3c88a67119229a415a8e0514ca113c2b58ed71e7e0c941df8f0e9c0b29dc7a18e04a45f29e43c88d6394c622263e28a7687c31e44152805f0c0e181430485ef056a22240a683e115862bf428e883b112a210c496916f1542167c7a1920d0f6a2e5421f43e1856a182430286070bde22240a682a507c248b428e883b108645bc6928d63153948b656287c3157d48ae28e8827089e42346b1c7c315450f8615a8889029a48a43658367054a3d0c6b1818f158a286c55c8ddb0f3629448fa83ad07c227920c7c51d031e20ec4138843089e43446cf8a171bb603b45264d6380960ad43288d2e829b2a9455a8ab3200e1f0c5578d63156a1f0c5578651029a48a43288ab50f862abc02592249ac72aa46ed86bd0f3635a46b152298d9635a2912c6cb1a5f0cec6978dd4829b0a64364814d0e5e3462444d21b11123bc65628ce994fe1f1456148898a3a083c4448ce9151a2bf456e83a1165622f4496916f0f6a2a843858dbd8a32417a674c51d054a0d9c41d8817108621848b78ef11b7a1f146748a7a9b7b2a8c6de8ade9de3488491386bd0f8a3bd453d4889841e14747788889165622f48b78ce9154122267a4922524521f144448a7aa45333a45514ef1841e14741528ef1151a28a41ad8b9b1c653bc628e82a506ce3d2440b8861244e1f1453d8a150b3e030c16183011de1489e5478e331455489648392238f8a3172444c6c90a322222910ca831c66287a2fec2970bf9486e53e8ab50f8a2aca8f3caef06ce45aa8abc79115cd43ae70d8a2aa16f28ac6448a60a00f004400a900691ff004400a801311fd41f619f886ca00f004c4894659974638ca2d2c6c90b4917f6365876280bf022c572921b00bd04763de86750aad017e3c8808b15f2017c3cd90b6814f0a6c0f48ee880bf1e6c803808b156229d41528ac10a3a225445e8773110e205c457805f15b62b944e18a0312f62bb43cb8afb023a196451381b7235e18d431b8a9f23ce15a4288844f22de3c042ab87b30bfa) (ReplayFast.packedGroup 6 0x2140ce866d1f9104367cd810d0a8e00642f4843c9a9b152406e80af00322d0c8a585629a432a3c68ac36b06b62bf43c98a78889b11242268b14966b0c1c15188d38d4a33ba3f0c64d11291a166c3880e89e71ae43c144c38d72497a25fd2030a71122e245843b08d6150474a44138826128e25f84c2894308e411b829b03dd11c668a806a8853203458583c1167d032e024833925e20a848308ee912ba06ac06582670801032e02480d505420ce48308ee9040a10a403581ef019647ec2168d5e81970ce40658d20885301a428a81ef086a1a1425140d58b42035214ac3e905a5044e19c8049255a08e206ac0d500922d9207dcac701f31be456640d58b4203ec46980fd0206040406a811308e200f422c8fa30b4203e407d88d301aa044c07e8471007a11641c28101020601242148f2f052a46e2214c08709e6085425091c1085201aa06ac33901aa06c60d88d3e89234704035411382261b1c36786cd215a115e3ca907e81f70ce424880ff094a035409380fb0a1a144c79783bf238903ee02483390b42044c24880fb0fc2129406a812708ae1b3c36690ad1eea0f0c30891cc88af0e1423890ef2252079c115806b07ee10a480184571a9912962d0833909491f862d087e08923168424887e181b2152459a84dd21a512462d08339009212440db8e648923044c2d08339009206ac0ce8d3f01aa1f842488f748fc3066c8e287e1225210a428984a08fc3066c8e2819d0d8e006c3f0490b8a3e147455b47e18a2612845d2863288e307741c29086822703e42d083390092044c042810101fe06ac716890b0fc2006c23847e18226168419c81ab1a7e012407c80ff216a066c16783fa8227168419c8113094b06dc69f411381f2168419c804901b2033406a812703ca44a43f084a508ae11647978113052a48ba0f2c01b03ba0794100801325d2117477947e1a25210a41c1806b05364bba07cc5a10672012435d92f101f23cbc22f92eb094e033427a880d0fc2044a07cc6bb0672012482c85a101f2066c0d5807d1a7e116c06a84a7094a13648e2c383238a01aa978c209052a08e2977d2ed04720fdc17a8214a5db021c041829504720d5c1fb52eb8672012469f84a7094a06c426c904b8706412c03552e9807a044c973c1dd040608da972c19b07ad348607c81ab1a414b8e67c820b1dd94b86834815493f30c4c15489f8a5bf13d42808638a5bb147c56952db8ac2040486c43a38d3a0e8a96cc8db0a714b5e187836b0b9222da7f2c399036e3f9296aca7f0ada29f237ecab50dfa2b7a952d2a515614b4e53b8a730fa2298a968ca4b1506285415592b4a59f0c2451352cd8f9a3c22752c0151d494a5e797895d252d4b2e8278a8285032424140467381da0bac3398556a5931f3c54352c79426279451752c58dea1bdc4014905802a00440098904a5872ab42b68abca583144439b8760a57f06dc51252bd8c7e2a0a95dc1ab1fc94ae6349868ea56f219450052b594fe2a1c597863f1d11347e5528a67149e347c78591c6a567210c2ab52b18d521a1a86cc01121b135be6b78c04a55f2bbc57a869b21514ab677481cb04294a9e52d83071481453640187ff0fbe4a9c0778274906f1f643ef87ff106e08fc1b1814f06a140ce1e8903300224532955ca870c8a4a4a4e2c9c5029d40be585820b255240bc14852a984164112936c0ff24d93c6e01c80351e3626aa7d9c20b1f654a9e40587d901de1d3a933c6e7153549969328af315b21a9454e5265a4ce499454f52a5953e108c56d52678d42499a951c04923cd4a864808724a53f198c94ec1e900d50d761ae8800a53718fc4134ea9a532460c4ae873b120a3ec475452998d5613da94bcbd91bc54a5601a80f2a527298c2ac8a30a52349a454c928f8d4a2b52946c8e5144d4a2e31f8558a513126c33052878e262a643538ae297731a5c11a823b03e20c0433d8bb924014a1614e8268a5070c9c0249230a503012472e527f86ae47cc7178690a4fb076c11a823705360d0293dcadd12522b9a8b9cac31452291452f831322e549e64d88b0314853e068928f81141d49de0f482329a9f0ce46a7527595ea29041b38a72a4e72bbc31f8adca4e329043508a3a84fb09f40e6526f83e221f2936c31d05f13fa6599891d20d533fe7f48a848e271a6c34f8a9c8747113c0768cf1088e33fc3b687710a521c4c33e8b2f07462c5a69ec29b1a7949ae14e81e7047549a634b869f152d2ed65da848683c7078c33152678d4e2a5a932c6a315b5498e57a86a115b9498614e8764998f06ac66350e58412411279ec2090d1d3af653490e5149130365448f3d151916762ce8ebc8b3316646064b8b8d862e2a7d8c6b11f611cf639e8c3ea4bf082c194925d9dda33e2783ca6914ce428c5248f07142523264648a7ca4b7198483f525994e626e452d4fb18e623ec2753cea71475495e39f84650d0d2f3e5e78012a4ab304402f5253951a0e9452f5251a49a1d8a927c4fd0a021a1a926c28304fe1a22910cac5148e298404b8a2a92f325e455750eb956a43ac5624ea795523a9c9104da99b522b7a342c6850ec93d6e7ad8a24a3e713dc1ab8b3f0d1100fe01f80410d19436600a8eb7802648e2753ca3b054629525ccc68d0d0e0a2c3a449798e1e2ab22fec32919f113de3468ed30d0d12fe27d84f70d0d0cde34484ff0d19))) (q (ReplayFast.packedGroup 6 0x18f409a8ddf0d260e8c483879713e21494797895d003e308c0998061060e2c3a487c2a10746241c3cb89f10a4a3cbc4ae801f184604d46ef8013002a0044020803b04720cb419c8de311b203b45f088ff11122354398868e91131fac646906a87471eb409a8ddf002a004c00883a3121e24343c788890e9631444a1490f826a1f046ef43a391120e8a345c6b50d15222609a8ddf00260054008804112ba1f1c75287518d6a1a321d1c8ff026a377c46a83a313e214942f98ecb120a1e3c3e08f088d9f005400980110076257411c823506020cb4190833903a2378c61188d9054630121d1c1351bbe005400980110f82335209ac133002a004c0088135003a2fbc48d8c9911aa0e8c48387cb0f861c4462e890d0f1e24143228d2511fe1a740bf88ed1086017474b43a38026004400a86cf0ea2378c1d181ff121d0e8e1d18d431a450e8e00a8013002201845f7891b0f2e27c42928c9911aa233431e889510de22f447386cf17de246c64c88d50026004400a8135003a04cc453888b0f021e0c180833b067e317446c83a30b3e23fa367c6cf12ba3cbc6918b8b18461d446f18bef12361e5c4f88525193223540098011002a00ec227878d1e12222474188d90b2a33c448988bd0b92476a691cc5d0026005400881351a4600726fbc8430aa91d460098011002a04d400e875118ba348e3e88eea8ea32fbc48d879713e214940098011002a2eac7738ccd0b3e2364489875111fd32666918c99120d348e00980150022010494c8135003a1f0c48680150026004446681351a4600723a8cbef12363cbc8c08c2301da004c0088015026a0074099803b17ae2fe48ce869311aa233431e844f084633c46fb88c116661d440bf4805854a14940a580e7017239ac40288689d071e0436280130022005409a801d119a1be43738e831219348e3c792f499330054009801100823aa25f7c58916092e2e19283c305f92c1600a80110026254209ac013002a0044020803b160a00440098015026a2e2c48d901911b232644838bef18ba389c6118133002a004c0089223121a1e444f885250be6206c69152239932241c5f79222a033167409a4c99826a32648c18fb18d7a2eba64cc79713e23ec446a80110026005409a8b8b1236113c2928e27184618f42ce8cdf11b2378c5e2ccf1054647f209ac6cb002600540088bc5119a389c611901911aa337c6f182a3026a326448d4135826a244a80cc013002a0044020895d0d192f1623986bd178a2f246f150038fbe4b125e2c013002a0044020900300be27c435e891317de0ad45e285c50b9224343c987ab19da48ca5e2c013002a004448980412006017c4f8851f1c4e308c46a86bd02662f144869019054635e471b50198c8a3a0e3c78904978b004c00a801112260104801805f13e2147c7138c230d7a2fbc62e813306d6198c0e88f0f1402105c5e24bef92ba0054009801100761b2c5f74b8b8b062542582c8ff0b3e3a0a099cb0511b204cc7528e051c1d2c160998ea50022004c00a85691c1e254448d8041007615cc74188fe82674bcc58288ff0e9a4bbc2b48015002600444a8891b0ae623645c5890d0bc2387c2a2813320ce40625c5d2ef1c1e2c1447f8011002600542b48951123615cc46c89cd0fa23172582c74d1c1e4bbc00a801300222e2c582878d0ad24bbc7078791002a004c00887811e5e01045b7861d0bc242242a252f58dce2412979ce0f0ad21e12977c0130022005497789129d071b2474152ef9c1e15a43c092ef0d9f1b3c47f52ef8ad2383c3c28579067e2362707c01300220054707801d1bbe1f1c3e68eeb120d462683385449c1f377c2b48013002a004470789130ada4bba707ce0f1bbe15a400980150022462446c857525df254448d5189a5de1b348c452ef8026005400880411e5e2cea707cddf0026005400880411e5e383c47f91890aee15f44898b3b11b1383e2b48013002a0044020803b1d0536462c98e0e984b149c3258894966f161c612471581de2cdc33f867d0e2a3642975ca450f9a2902974c1790bd94ab626c84dd0c6d4a8e2cb8dd083cb163c0248333020203f40f28040a4bf1a4c54286970d3e2a0c9518a7a963b2c7453b82ab14bd493635a87310d0e11a42338561179f040407e8bcf007915762ae819d09ed48be92784f7033a158a800c6f915a13e3e6d98dbf0202400267ac77106260b0a178c2f110fe2e8c1cc8c3306b60a940e8834b058608f44d0c0b7039e435a01fcb0b08ce082c357833725523e3c01f8cf5134248aa6d5c8c91b562e1a901c92f0f6947ee72e8085136a47363188639238b05cc0dc4b518e3603c483b8e8d16a139d61518b1b102e3b0c173852d0a5639d21bcc32d06f147064f78797141545d62ca8814a22f09041a5435d86be0d72869c31f131136ee6dd879712153f6628e81689a0311ac7ec90d2921734044858aa49b7336e48ba9116a2972b1c56886ef1595446e781853921df2a842118adca1a71ccc3b04d019216340285ac6b117ad421e54685c914f941668ba89b8974349345d05003a5621ccc94c4b538d962d4a7d3c60d0c613e8e5a1866d010a3e6a086c5630abe06740864e2d9c5a3e6a181cfa7151229041818a5a9de7446c0354b438b062d0a72cc5830b322fec3c2859d0d8a1ae419a83291a9a3bcc5a1ce5916853bce2c1810d1c5b) (q (ReplayFast.packedGroup 6 0x236450a877914963ffc5bc87910f2614643c780531502298c6dc8a8715060aac31f85811116235453e857b0a3e2254437891720b248040f88b7b150923562f0824d01b60652445ca7f0a4a4ad22c0c5870b024ad2166c8d9142a1de45258a7b0afa23547ff8b790f221e4c3c78a8114c62a1c155888b00a62a0c31f86a50efa245c44a851f0a4a29f41668a7e91ab236450a8a7b0afa1dd43c68f9f14f62354525879914c60aac3c68a8d0f2a2a1c3cb8a8114f61de43be8917123a24545998b1b11fe241c53e890d0eda149453f857f0c1a2fc42af80e3088a0bac17481f107323b043df8c7f150924363cc8a6305561e545438895121218fc5428d931505241e48b8a4b0f32298c1558795150e1e5c540852f0a3e27c495e889491b31de452589430f2e1e343cc8795160a2a045468a63150e29ec1558333121a241c2c5800b14fa147c76f88d892872de44a1879115012c163c68795151a2a1c60e8ffa96071acc59c49f981c62fc24f8ca4b0f32298c1558795150e1e3448b8b5514fa421c28f85770a6a242420b8cd11509250e7ff8b7912ba29f428f895d14fa292c3c98a6305561e3c5438a8f0ef20ccc48688170ee6245443b90591ace07c407188d914f6012436685a124d604f411b894912370b3c3d548d98aee1df446ac69311b11de652587751f8e2c0c4d888d516f21e443c98a811236298c6dc8a7b05561de246cc6a517922a0a3bcc78f150e24343c98a630602277c4ab8fff0ef21dec4ae8a7d128623624aec0d912a3165c70f49438a3e0464211881310321bc437983591c6e2cc4440834b0b962d2c0de912c92372a0446a8a8f14962c0c7e383010092246c546878f0f262a1c5318db9121a0aac7ff86cd0b423ebc28c926b14fa252428f87610c62206438585ef2405246e46a8b469227210c79348d59f8e2c0c5258795150e24343cc8a6305561e34546830111aa241a486c6450c7e4b2c54248d59f8e162c46a49078f2a2a1c3cb8a8114fe149440b88af11fe0b544f080b714fa4b5478148ff83d63fea46aca4b16063f1c1808a8d14c60aac0058a7d16f21e5c30687951502157c2b08a87210e147c22280fd02022354542925f0c8a242478888e7151219f44b281f10f7e3cec14b8ee114f615dc90e88d980a62a0a46ac60d249a42ba0f2c45903c9002e7318eff09ba002a466c775119a2a1c3c78f96919b2a3c46687c115192336322869f151e292c4ef89570f2636e43e38a8900a628c4835891d122a2ccc8cd8e749117012c53d879314c6292c1558fc7142a1e34547879115021e3c54389df12ae3ffc4458a85114e2a0c36091e6914f1a7c322857d2402245c48e8915112a35fc5998b1b0a5a263463a8e992319222e3c68fff142a29ec2be804b0f26298c52582ab1f8e1e44540878f150e1ad45e4926b1506252431f86a50efa245c48a88951636147c292905914fa29fc0f8824d0afe1a2411c80db0eba0652408ca8d14fa2a2c53f92d5190217247cb879715011606292851f14fe160453e4751a55200fc1058b0b167e066c17d473b806a00dc3de89968d9f0ce45f4442f8296091a1d1c5252421097e28f85f3195d04e62f99184826b38cc4f28a4a82670f44008411d8846285a030c31f14c100769338a96802b2d546d640138d5e1a32008c013002a004400e890d00c21e34483401d803a317409a87cf1bbd018600e8c5d026a1f246ef404184be08d201dc2a10d6a10ba018c1eb224d007600a80130022007448d811d002a00c400e891b00223ada018c01d123600c447f81351bbe010446a869f00c23a941508133002a004c008803b12ba04e48c186c104720c043be891717461b3c489857f12a104e600e891b0c0627c43d6804111aa0184752803111fe04d46ef8133002a004c00881390b1615fc31288d91226108c28f802b1bc64a5c5cf8c93168904e600e8b05123500ae83580c3005501060308ea500260054008804112ba1d42030c01d12360054009801100c20476834923880c304d43e38dde806304d46ef8013002a0044020803b1e5e161c2b290691286007e28c86cd094d007609a8ddf026600540098011114e00ec44580311e5e25741d189070f2e007c4f88c230a4a04e400e88111bc601841838b8b0efa245c48e8915174622545998b1b00ae1cec46a86470c92047438a81d111fe233446c80ed1aa227e42ab82750bea3a32466c5a116c904761d18907002a004c00881391022378c030879713e2149409a8ddf1e5e257400f8c23060e04cc00e8b8b0efa245c44a811d0c7a233239dc013002a0044020895d0e761a3448286af0c7e23325c5c1351bbe004c00a801100822574349869b0d1a2352487c9490f5504761d18907027220446f181351bbe3cbc4ae801f18460c1c09980130022005400e869b0efa245c030879713e2149444a81351bbe0c1c099869b0efa245402b8b1b123a2ccc292801500260044453803b111600c44ae86470e2a23fc363823706722364076811c8e2b2df434d85251832113c3f585f50e2920460098011002a007409a8ddf10224b3209cc3a3120e1e5c4f885251e5e257400f8c23026a377c09980150026004401d82a1121e1b3435a86c111fe2354466844f1716378c1968231027223641868cf1191a480209cc32d036e46e416781389717243c35a88d5002a004c00886c1119a) (ReplayFast.packedGroup 6 0x265622f899492cb18fc3ca8a2286d32444642896518be242c3d68db9190a20643b98895110224bc4298877117a1ed41b48b970e76451c783835b069a22c409a818303aa28744e7878f14462f9464585c70ffd259631f89650f1e288a4b2ceaf0f1e3692488c90b190a29545278a4b142229243e2830f01860d6c52f82c30f1e218470e916a921b29bc5428a5718d62882466c3fb07fe342c89d48a794d20aac528484f863a35da408cfa717e218342f1810b1e2d1de62a285470866036c035448b8b26374a1a0c57f17e2183431a8191207d0a06484891684f31cc46df40fd8c1a1efa04cc7791496026451882a301fa2a3c7ff8b790f261e3c3c88a631b722a1c5408281150618fc13c8a7f0a4a17cc44a886f125a41643da81f10e161c5c54286910d121114359912f0ae229ea13cc0fd16f21e3c5438281150618fc3c88a81013228c452582a30ef209e45d18811112909e613c80fd0b162de43c78a871ffe1e4c6dc8a63151e1de4525886f125a359c07185610bde183c30587b500221c5c6418a84850303f45bc878f150e3ffc3c98db914c62a3c13c80991462292c1518779068229fc2c5848b10de0a045fa8d6689171e44540878f150e2e8c2458a851212204628f8a7d0bc235cc126448b97462d543c88a811f1e1aa46c98a7b0cc2074420b82c1058a0d6405b87ab049a171453e851f0aee14d21a0c79115021e3c5438a8f14960a8c4ef899f12ae14942f982811746224c6bf8909112a2a143268d9303a20b041ac83630f5617142da85b7095a3552140ca8f149621bc49690590f6a07c438587171f0e2a1207ec279013228c452582a30ef21dd44ef899f12ae1e5c3c687990f2a2a045468f9f14c62a1c86a80fd14fe149414086130c221edc1a08a8512124aac48b88af10c22d3c0e8915d1506199c740848b0d3e29ec00fc5a10092007a245c41714fe1dd43be88110ae210dc53d43419ff6004435492b11742198428c849a85031e5c5408957133e277c5258779013228c413c878d151a1dd47cf879914c61e5454390d501fa29fc29282a320aa122c3df839905022a141a0863f15061aa47c392b123e607c40d689b916c221bc24d8ba31cbe19921a0c79914c60a8c44a886f137207c476042819496026451882a304f21dd43c68f9f0f2a2a1c4ab899f13be1de43cb8a81151a1e6453190d501fa29fc82a848b0f7e0e641a085250c8a242495582810ee621bc45e88e710c207c44a688871d862d3c16184ef0696027c07881d1016e050c11e81cf016a24442018b1716a21ddc5be448b8f2e2a04292870b0e621ce454280110c8a06b45b08a7b0d3e48421a0c7750f1a3e7c3cc90550f2e2a044ab899f13be292c3bc8099146209e45468a630f2a2a1c86a80fd14fe149415180e306821cc439c8a85002224240d688bd16c21fac53d434181c61e5c5408957133e277c5258779013228c413c878d151a1dd47cf879914c61e5454390d501fa29fc29282a30f7e0e6479d8ec3051221bc4848895150a18fc7c38a8281fb0a8c2c5860d0ac2038c07e810112ca1efc1cc8ec310de2e8c43f8d7f169e13bc1a5814b028e06f48014279813228c43bc8775142a09e43cb878d0f322a045468f9f14c60d0453d857d1d9a29f4245860d17e215fc82a855f11161ad4427488b88da19b400c80dc909f1e6439886890f7e0a2479d448b942a0d0453d857d04f21e6453187750f1a3e7c3cb8a810f2a02645188a4b05461de453f888b01da14944448a83150a1aa439886890d0e07c42228f0b05d50d0613c879914c61dd43c68f9f151a1e5c5408795142a0264518877914960d047668a7d0b260b344458c2d15050b3628c82cc8683146450a85690aea0b3453f4279942a02645188a4b151e3ffc5bc87930f2236e4540890d14fe09e42b4857b0afa29f453d85e1049a1464711819484f3292c04c8a31142a2a3c5bc8fff0f2636e43c88a81121a29fc3c78a8714c60a8c3bc8b391ace038c13c85870ac2158c2f7844508c22a1438b87b5125e24b447489f118e909e65bc879115021e3c5438a8f142a292c04c8a3105461de44ef895714f609e454288cd114e2a0a13cc04b14f62854525877916f23ffc3c98a63151e026451882a31b721e44540890d14fe2ce46b380e501c641640f8878f150e1dd41a089df133e255c335848b0efa245c48a8b55174635fc5b68c3d160a06ec3ed87e5109e212c13c8a7d026a030c28f92d906c6076213cc2a30afe15842f787b504f207ea582cb051461122e3c986930d4a1a24346833715061cd42338011046e198430781e90ac225242458b4799da1eaa59cca15146221bc43b8ba312421df44f88a7b20d61a945428a831b260744582d1d5058a02dc12649f18f222a043c78a8712862a1434b89091506147c7088a7c9287320c5bd8b19040a25a2486c57501da23fc04b490781da2cbc47fcc9b1e4d2366008860b239916068e28630859b183447f8fa70c72020c8e24099859a236450a877914961dd42c087970f1a1e643ca8a811f3e298c54386cd0a320aac66c88ff14fe15d4076852511162a0c0f58665082e10dc53e90870a6a38dc457864516362a1417581f10131222e3cb8a8114fe14942ba82ab150e18fc44588e5073222542f787bf122e1cc49008a8491ff14643cc85870c1a415446ac5610c7206440084581859a)))) (q (q (ReplayFast.packedGroup 6 0x4bc17e4211842240ca7c7c39b1a1508a636582289e7716245ca4f2b9592147c5554ded8a3e2a42690ca190a3e287263cc55f0ac604340ce8f9b0a91314e528852514a52efe562852515a52ca66298ab492231cbc3b3436991d62252114c7810b2a1e042d187810b121adc3c183010f261e341148cdf06d2291c562810514562ad437e8e87177e34821b4ccdf0f22242c3c085690f060c043c787930f1a08a45df8e271e7e36e47958f3b06d224445528a691b4a030c1ad8817165124464858ded0be631e44884ded9596294c6f68a6a86d31e4c3c88a19143e286c50e85f306d137b66f680ed10de21d444a88430c7e3c9c5634f67810a020c3a54f5f94924b1c5334f3ba5a2298a6e2cdc514753cb61e383fc820b29e41528a46807b041401e43c9a5ba2ad21c9c3ad072508a61e486bd0cc608a43c143c98d7a1e3c3b587630e160f2404187350e720a3414587910cc2198c5e8841703a21e4c02987830f020c042b48b830b2a168c314890b20f61eac00c83590712043c17f8db91e7e3cac160886110d22db458d8b9d102e2f74910909b0a6a14e43da80c3142a287450985ab19553cae5238a0f146228e45178a37145a125e2f9881a87931af461a87630ed61e3c330878d00a61e043a584970b2a18a41e44f178516492278ad0671c5d3c2e7d2806702e63d7a784c3c7002133f635f8cfc9e0f189c8834ef385320f141ff4eeb9dd62522773ceeb12923b9c31b4eeb870e3d9a773c5110a0239244a48ed18f560f9c8b14e9d8532418a5d3c81711ba22bc15fcb4b057e14e24d0c28300211b0e0db832f174d16ce4a48c4289db06dc2d0863a899f192444a81c50cf9047608e8a1889430d4c06e85ba892b2afc34986ab0d863cb474e448f8d8a2f5a1e4d02b0d7a1e0c33086630f261eac676843b081e086400942f191fa1c22127c48920f1073e30886130021037642e888480831ad45f0820b1b92291c75b8329064e0c84515804105fe038c57d868d0d1211145bc810b158a15d406e8a790f263e5a06ecac515be2bc431f82a5130202d42928fac816b4acc41d40418942372475b8321151e0ca457d832706022b7c5238be115e218fc10586b507320bcc3468689066e320c8f9870b0792066453c82a506b60bc44d084cf18660b0c91381d1016e2ad486b80b5039e093c020804b092a123c06e44cf888a2bc450589cb130621845ce834d06961bbc121823f04822bf47d68d750a5616bc2d984ed099e35524d0c35b054a0e6440c8817110221841a58c33058608f40e889a085e30c041784eb784161ad492e4dc98d6a0c6c97144a184161ad4250831b1dda3fc2250c6b504161a342338ac508b62a8c3448b79081e006c5f08adf148e12845478e2715f615c457d86a51b91331e193902c8943082c35a82a1064212841e0807f00963eac6634dc9958a2bc431f83110dde1df457e8917122a2e8c3c98a79054a15641ad8dbb0a4a0b0c56980b71da1230e00d8d6484fb1d843b18511118609f4372472f8e5a1cbc0084daf8b26161c6dd4dab8326064417f4d0b85563a244dc4c91833e00425c3c36b1b912d7606b81790a8d0f56042808707a91bee35c86cb0d8a0cd45ae878f0a9e165402f890b0b4615a437d8ad9152e2b5450f8ad714aa113c6a280ed1e291bee475859500be168c34987930ad2342c3c688eb0f422e1c37d8a6114a6295c880825e970f153c55a8b8721751bee475854f12161e8408c83851922259c4f78acd1592481c37d4c919b7223ac2a7890b1b5e44045c38dab04be32440b48a209b5f29e45748af70556481c1d14d0b8a9e242c54a8ea914992d762ca85a3066a15a416d878d1a163b6410d8b5d1d6d342e35c854f0d8a16543c682db00be242c3658693066a15a43d08c0f05f60e6410d82d5016e1e3c8069101170e1ed449788b303fa23a486890971b5e3ada5c3c5f32202259c4f78aa7159a3bac54a4b5d8a9e342c35c805f12161b2c36286930f260cd43d089471cee2d740f3839901c6066c4a483d5021e1e3c04380af0c3a0b4c0ed86370a0a2e1c77385f32202259c4f78aa7159a3bae56486fb158d3b9e57486fd22b52e1e2a790bd0aaa44045c34eb78d96153c5268aa30b464904685c335070a2d64168822b04360fe46858b5c9d53285c3c98a6511ca17cc3c68aa29d4b4004566461b8c360042068c5951cea151c6e880d100f938f615192349b3f15bc71e8d9e963f147c2bc8f030a6a187c06080bb163d35f63238d7c9d2f0f1c1e2801083b70fa47f6404183b6010488e449f8856127a741ca250aea2afa740c4671c21395672a8ac1144e15cc54f4e759f323f82731c0db0bc6151a711cba50c613876512857b155d377e6e986bb0ad2377c8708e11a45e157a6f1c6ad09ef493c27b4ddfa1c211846e9d027144e2ac42bc8a9e9b5b06747324d77877600426b9c06b053646e23a4c689066e1d22691ca2b061a2982685c0af1e55335652d8caf861a289241ec70f15e501fe35a82a1046501f603e807e834f20f40d34081865a26b41c18ef280ff020403f80109933172482d4c938e521d8a63fc78f215a3e5c62ec72918471ad46834bf586e60eec1fe4bef836e16846a74be184161ad47304b978b462d6a5c5cab10b922b3a5bcc7350e6600425a8c6370c6a14642d34b398be62b42582cde5232a2c424f8c38907f5) (q (ReplayFast.packedGroup 6 0x2c32492c72117751fbe0db86ce87b731ec29a8dcd1d4501561ed8a49098601521edc055124a1fbc5c28c8914ce3fd45098b8314d215bc87382db21460f6c02a866b13b6266c5178f3f01860c1470d88af11722c6c02b883110a61ef413a874f030238f40dd8efb101d1fbe08492d314c61e3491141099856167c2d1822914ee322453383db00aa284c02590b50b1228bc5348e1b1172214c3f78d2f14c644d40848e6d1ebd1fbe02a90b5145e0f6c5098c8914ce16245348e1b1172214c1148a770fde298c6f881089913015472c8a6d191208a478c8a72991301546448b5b14e539663558bae96b716545ad4d638336005a5c6c4d9215d0f6e1ed8a670b2a01545c68a6d16b629cc90a805507b6299c2ca8b8d16b63ce2615cb5b00a9302631f811887b701545fc83da925714e4604812087b701541ed89258d5629b43588a730df248521edc3db170629a21edc3db14c61fbe608805487b71e042d18a130fde29942b5851d07b629dc3c1832914923cfc3c8878d14d63ab453c47ef805e01521edc5c914d61e5c911405580aa368c02a8c5516920f6c2c48ef900a90f6e4928a631492284c1848a650fde299c2bc804b14de017c535851f00aa29a4873844f0aae22f4462919d174620c443b8a2f258e025c06183db001924966a180548fdf015434ac6c5175d015602a8c2b0fde29244928a630d2a1b2c8c6469580aa29b434a8e5924891a5602a87ef0b3229945248b49142629bc5368a730d2a1e5c5358a6921ce149422785730aae230459987951d612496772805490ab16546ea47ef8fde08a453c902b1ac51fbe79c8a770f1e24aa02ac0551492249402f8a6b14de3bbc19287ef14f2299c5368a6510aa2ff45344eef924a486a02ac05500be24945378a6b142629e45338a6d1f2a298c7778a731e72485653b8f198f1e3c62777c2db0a3e29b431e822914ee172490a8eef0ad2375290acec7066229a4031885514c93bbe5178f3f0186205c68ec8af0a6d015602f892514f2299c5378055242924964928f390f1a29da492ca6d045229dc377879514e101565358a6d067a29e468e8a6510aa015453448558be618f434c89251dde1724388885514ed488e7ca8a78a43729e490acf9514c519d63b7867505d514ce0e985331cf1480e0db832307fd33663668cd8a3e7082c17f43ed93ea40f41038968852b0f0c1e3857f0c720fb47ba8f9d052947be1e191e786420fe28e2d1c50cc5476e5f183891b2647163d581e91291466e35784291965465612e89848a671db43b88532a31b2e0c534822914ee0b6c3cb8a6b0f0216542d18a671426337c5178f3f25ad3e561ec8d631f2a1f2c42ac22914e507ee42a81faa303035c3308439086246040355185829641ba88bc1af0c6d41be15587df0fb6203c83791169f1b3e3417f51839c3e178406b8dd11cea46060f180cea2d70c84971515d8b2e151c6e880cea2b70c9c971514793aa0382857c51b09e239f6305855e8e2b15c438a4bb98c7a2ee25c3c54f215d00ae2bd802a8273191409c410f854639f2084c30f170d034e2f08cea80fb034c03e40e1821201f2067c0cf00f90336066807c813b027403e40198032038200bc017021d44ee1e88356a10f421c540513992122baa62fc5e31d2a05bc62f51318f2a42b23f8c0d70bc61fc2893c5c70a6d39162fa80f11c8944765668ad10f862b4a86dd2371565435e5a48a24a1ab02dc7814df792162b4452f8ab321f228a4561887501da15bc2f98df6a1a3172464350bda4a62bf285dca810a3e29f2857d1392262155460c80ed142d41d62f180d0a0b341d45554c1b836e168431948358b0e20d2057c971015e29024b8c2a520b102be05783850f560e14171c2d103ce2522057caf3215a02bc52d82ab05c502be8568af315ea1f040578a41054a0b8e3cc91e4815f0b8c60d837114e60b8c1558a5b054a290420a83ff035e06dc4548fe313aa1e5457580af03d625c2057c2d51db202bc970810e882b306c1c182f711520fcc13f81cf1fe2275410b87bf255a1e548e78ed3082a02bc16a4c1b85ee0fe410b82d085c70f0c1de8a5b055629ca079c1e9183502a63b7856b089e147c45e88e722de2df42ab817f0cfa17d405482e304ee03ca84fc2a32439426e2929214a12f036486d4d1d867a3472592c14916493ae635c8eb892c347cc19b924f05ea2582736c1d11cd941ee0b485951986427a839cb790d1d40b6650859502d13f6660a8a11145a0c3c52548c3847208dc461829d03dd05a60b48e05213d05a684f902b00be40b483d805f0d721e5c3cf8791212e012c0b48329041639b45ea88c304c607ba0b4d21b02d228c45238a2f141e371451b8fd9145905a66dc816914f228ac57e86fd158a41cc530416982d2358c67487c506ce29f450a82451495425e017805e82d328a49398a7721da2b0c546816914bd41ee02f8791216a41fa77bc3291ded41e60ba8267059e0e3a831c33f09e541663c98a72a07f02140d7860f1f4940ce5668a9d144a290453985791d9940b62c48ca08b034b7c27a8580a05340a40c98fa4a0533e9478581b8a04f29f450a8a7b0af2406280ec46d09e202148e6501994fa285451890291501317e80e8634982b305462f8a30a007066c2b250019422283c8f78a129f7b12c47de4ffb854a20ea315c62b1dd53f862f283889f5f) (ReplayFast.packedGroup 6 0x11d46a29205121111d64608b33117a2d544dd89fb12e62b2c54d8aad14461724227869d099e1bfc58f432b8b2a168c73b8a09063e303c10d8ed8832f10743a680551d261e543d685890b2a36ec2cf8569032e0cac3c690e315de2a8447388ed1212113c42182a50556155c5228e9f14bd0cae0cb878d15cd065e20e874d00aa3a4c3ca87ad0b1216546dd859f0b4615a43c68aa1156628a419587bf0e7e239452f82ab01da065c3c183011a3649cc23a868d088a126c6788665117a23140e88ba310ee48dc6358f3888eb1e0c1808a2914be03b45598aa103e20bac437887516aa210c6788bf9148a447c06184751281346e3b980b510ee111468d48e586521e0c34182f68657168c3c68a29083a1d3402a8e930f2a1eb42c485951b76167c2b485ef0c26073c30887b71ebe239452f832b22a53d7e939819725124a6279cc3311519107602a87950b2a167c2d18797083a3ce45718f5f021304245578edd06022fe48194f398f2a3ce47c6c78d20fd3ce63ca8aeb1d26167c54e89ff12ee26fc2d18a250f2e2b342ca8aaf0f5a16246dd8f391a123d7e3c68af49e732a7422788bd19e2315452d4d098b92342220ec0550f2a168c2ca85690f2e08a420e8aef15962ab451185a50d7a1e0c1808ecd19be28fa20ecf5f00aa3a4c2cf85a30b2a1e5c20e8ac91e72337c51e4f3984520ad41528f39150a350c6974f5f8e6232243df86b10c462e8279ccae715564b5c510441d9d2616242ca859f0b46389c20e4f0b943a030c5534d0996aa242415886f7163d1076322866b045201543d68dbb0ad21e5c785881710761dcc68488af10c220a44218877110e0c043bf8b87004217bc3df87390e6e00440be8f2d1c2e08a402a902b17ae471c80c8f8f073631ac49b81f703ea43e450789cf143a400407791971b3a17245be825508393cb652f8a1114a6293c7668bd714593c2e66f8f3e9d271e542c485950b3e168c2b4879715262adc5528a1b1d26059c7858abf0d7a1e0c180879900aa3b342478a369e1716243ca8fbf1d2716246004e738b12167c54981671caf1e6402a85a30b12286c2ca8aa50f2e2adc2b48edd06023b3451b90b5066242e455f4c018f1a2b0a5e6c78516923c2c7d2833b03710cae19582131f1a37aa406c6b91019230e86983290416230a2d2c7a103ca42546008bcd1cae48942d289449c1f1b2428c859f1c1d395e08a8c01179a25143d081e5212a1b247af81090a32167c5c18e0f8ed61e2c116c22d23f5080629285f501d615520f2cf5f2445033622c845d009215a40f2813d027e03340d681dd0402383a701c04925ce14642d08d470952103c066919f0279127e22c849e9aaf182c81a4d198c1e39ca600cf5f22be1e840b3921a934b19f413b867888870c747494167928a1e847018ff7247a452c2218f391802059c28f8d1882cf1e844d291691ebe457c1b59225021223ac4a281671a3334642c18cc29803380c7fb858916a62512221ce031fee11cc0848d571802110c6c08e571619110e7af915f1aae380c7fb8473180204244a287a12482110c7e4860d1e594906033851709ba06527e4cfc9081e40726abce030b123fda600cd57180245a43d0923d2296380c7fb84731ebe457c08492251a9a0c3c68c80c30af2319402a87c50f322602701c7a11c06452c91ecf5f22be1e8491e4e038a4a1e8492089a51c06113c08488eb128a38149128cf1117a337c8d59168a483389c4a2523d8f2e3cb291acd251a5d428e067813c8c37186430d50999f3233aa701c1091c053f9e7cc8c62961f14942b88b0e9ebf1e8485190950f8226043cb914b021223ac4a282a11ebe0f1488391a90a2e14642f7860d0c4e2c845e68ff720ca1b3c84c85710a4a269447292249ebf25143d090a3212a1f044c082a1183e3f9c8b487972296042447581cf002206bc1e392bb07fe48941808321134a0a8c7af8519179a15f430b8cef0efa346448b88950a4a3fdc8b2c57f1116157a7afcfe722d21e844a282a1214642543e08981183e00440d783c707fe0c844d282a30602073c3cb914b021223ac7af86390ed615a4366877d179a245c67788951a3214942bf8ff69fcf1e8485190950f8226044a282a11fce0f141e38c1f00213f9e1508b45237a06bc28b91071d5b463c0084325865a0a841e18d9917d6322417b81af1fcd018e192806282cf0a8c5cd89e482131e8475690950212059c4c04109928a1e8475690950d621e5c8a5916516b642d45c187991a3245a479f8ff7021217241b38b971312489418088b69d5b3ab4911475d835e1d7428b8bf49d5b48d43d089451d5a48e63098efaa46b251478c86b5128948ce22580f120dd48be2e48c8ea2cb459479a89448d230bd434851658f422514398898122ca059e8518166a2cb1e844a2873122c9488e3e7915ea4371f3c84a4617a4d24a3a30ac6170c2a004290ac763186a1d2a031c0631a5d463627f8760a1cf177c63050a3a05625127afc69316fd3ce670289449e5b1f144c04f1996f23c947774efb878e3fca777cb79247a00423f0c2ad0fc113de2b1855f020213da5e7c46708d22f3a758cb790ec93ab63e089809d47168473f4e6d877e0f040084e59810e1cdc6444df187060fec1fc81b5053e01aa644c1cf0f7d312e2bf84690abd30ae0d78f2c94933dd488381ce945f0a746254a138b16))) (q (q (ReplayFast.packedGroup 6 0x1a5c4fdcc7f15d125ce0818d191b06333c305801092db3e7c4b2c7a10cc9253e2f885f5101d251622785731351246e2278a7a8bd7246c2a1c5eb0716150a48dc94f128a246c333494f8a96251621c8ffc8a8717ac0f682d70bd607b42a18666921b36cc2c781011bc6157a472c5750ef923563e78a44832f2d242c481971eaa158c3078bff0f6e3e6c87348a7812a27b488841978b122fec5a4802111aa229c79d8d191f12065c78a8d9691ab162471848a797f62d2445386b91f45229e2c48bfb10c62d2435c8d4c90c7162408447b78b123d542b1860f1f3647dc21e854887db218c1f646658042083a0cbc5e1041d063e306855f031e3e92010c0211df2065a2c0c06b1f3218c426c8544832f00843c086cb0cca00843c281970f6e1e547558b49239e0cec2c08bcc8fa31114788477f851a43da195c60d0e721cdc3ac88d4832f065c19545bf8a4a3a2a195c66506560f363c68eb4865700843c2833b079a3aac0108781114e1dfc33287990f2e1b2c5a485bf0bde1834195878d1f761494752432b8c7a015419587d1149a2844528857312d91f4631e88e50c7a00843c28301121a1f44600490d87363a2c37c878d1451239653d8a4b142a20ec4218ee314fd16fe3df85bf2051229e0108c288eff1e341e687950f3201541528f408ccb008465043cd879a008462045ad835e004228dc5a515b90f361e6802119850f368e5878d15b9065e0108109866a1e12010c02117f200840cb8109079e0f44008873f1019042608480210f3201540cb83990f5a16242ca8dbb0b46146c39886b113121a2418081f1079a284450f89651a150f36010851b13120c0435882290f3201542ca85a30ad21e5c79681970042146c35887310d120a24343844513120c0411481090f323cfc3ca805507321eb42c485951b76167c2d185690f2e30448138d1f07a616b41e6835b048a39ca1e6c399079a091456145ad946e37140768d1a8a3704240b3c7951f19042601087950f32065c1cc85890b2a167c2d187971dba1aac3c68c110b7e146c0b390df1cae1dfc084451b8d561cc47608d610432126c332416797a2146a010c79900aa16242ca85a30ad21e5c0108ab7154a286c0b38a510b5a28dc1828ecd18011fee31e84230dff2f7c7fd45ad8b1200843cc81670b2a2a943cb8ab70b3e2a4c3d68dbb1802229c55d85690b9248742478bb082cf162401085a3143616545528797156e167c549879900aa065c1cc87ad1b7615a41e1879514fe2af42d68a090f1a2b0c0b386bd1f8916b64d5896313d628dc7c280c306b638cc4308869173a22445ee8cab069614dc29c85ab0b5a08fc121902280431e34010441d854a0d6c18788b6812f0a941d1402180421e5462a8e2720fd00863cc8055032e0e643d685890b2a36ec2cf85a30ad21e5c20e86ff105621bc45e8b870f1a1fec155848f1a86305487c890d238e025c0108973139e28742f885c920ee191c20c8e368ff71e5c24786c51a863f6479646ff8b121e6402a87ad0b2a36ec2cf85a30dfe293c5268a1114ae1fec3ca8a588ff71e5c5298997129e275c684878d14bd1bfe20e879900aa065c1cc85950b461bfc5558a21091e350c51e8a8506b6091237fc41d0f3201540cb83990f5a16242ca8dbb0b3e168c3ca82ab112a191437f8a23118a21dc6a1809798d6025c23ac48f146110762c4879900aa1eb42ca8dbb0b3e168c20e8a9715aa295450f844f055633c44a288bc883b16243cc80550f5a16546dd859f0b4615a43cb841d045211d431e87fb16aa23944fd8a4f14a6297c2118c9893f715a42c485950b46167c3cc8055083a11d43fd87ad1b760aac4a2c79506d123968d08a4c8ff708a43a687ad1b7621bc44d88bd11ce1e5437f87fb142e2934635902b14f51fee70b8b870c7a113c34c8557134a13a45c48189101e132c3fd9041089e33c40224475845201543d68dbb0f2e2a645558a5720b2108c1558e370f2a23aa20ec5890f3201540cb83990f5a16546dd859f0b4615a43cb841d15322aac5108a5708460aac23a886f121a025c51e8b850f2a1bec83f447595562d541b4905b0f1e416220ec5890b46167c2ca87ad1b761e6402a832b0c7a11d415588950f3201543cb85690b1216542d1859f0f5a36ec1958f33083a11d41558b870c7a065c1cc886f1136239c2748b8911ca256c5488a95142e17d4076883b016a0bbc5ee84531d522c5c05d911a91cb35143ca86fe88eb1be4821878f14bd107631e85950b3e15a4460883f166610745278a4d0846113c76d90f0883b22f43cc80550f5a16242ca8dbb23410cae5718a5b065618f415591fc865744dc55f41978f323a4c3ca85890b2a167c2d18569083a065c19588e508ea31542d2447580aa1eb46dd87971e7e25144b984750d3a28f458f8ac888eb25cc4fd8475147a2c7e5558ecd144111d623a91df0dfd27ee56491df159525163a6830110da2512472c32b032e107474987950b2a167c2d188e509e61dfe3d0874d00aa15a43cb83010efe3cb46089135204e34147b9839b048a4522472c32911c925ce54a8a3315223b3450b49419ea63222472c78305ee3f54472432b86561e544a08bf915c125060cb86e9083923963418c888657065c20e80551d261e543d685890b2a36ec2cf85a30f2e0cac23a86e90dff2a6c5118ee314b111d645e88c11666) (ReplayFast.packedGroup 6 0x144439b829f07de1d8431b86391f321afc3338975219a103c28149058f4225948d491330f7e1cdc482875b8cce198c0d792ad0f2e1d6c3ac8c2b0c6e18e429f92e892cb364c30681cf0e72441c14c85190c42188c31383ff0ec60c0434986670f2e018c20b879515da2b2c55e8ae1153614942b88efc927f1cac47dc6c11a0d2156031897b1386070443f919709de09040a38b24902b2b0457287878a4a2422358c323078646a43df87371681177643f8d7f0db635541a840b384b63fe46824063902a018c059802115be1be46618af681671ac440a80b30f3640b2059c0630bba2e8c1b382a500be16542a280b30f0d205603188150f2e19545d18367054a165402f8ab520c6304491348158caa1ac6031802116aa2b4c2ca85890b462ad42e490ea8cab1e0419e86bd12c90cf619d8d5280c70cf47728062867b259403187c5067a19547d88a828cab018c5ad87c5067a2a145d18367054a18f444a8595056a1b2c7028e2717f63f6453f82c30a4a02dc40a8a80867b215403140fb8542324a031c0fb24aa018a07dc0630f8a29f402f8ba306ce0a9407d8a890dd21e6c54340fb93122e5c1808be71429018e3e2806321762a0453e8965130e1f144ab899f0ca9018e19d88fb01f60d9c76e80630df22624557893f12ee26fc32a40639552018c88540fb9746264419e8d691dba1ac407d499186ce0a9478582c3060213ca47dc7c5174623ec4c88aa7158e2a046798a1d179a31545294cf39ad21af43e18acc932323ec3e28ba3132229f45548dcb0d7a376c5278d6914320c145a781d11ad526463e287ad17462d542e487c3130e259486b8bcd1c36296c79d922c930f0d9c28f85c9130e2a0c031cba3056a26440318a54932327947028a1e930f0d9c5d18b550d7a1984331841703a214d4458856906021e2a47dc8fb12de2aac4db8ac91e56195637787010e06070443f8ba306ce0a945958e790c8219546aa82471b9e3dc247dc7c5054a1be431e8895121642ec49f88fb159924fe485851f155e23ee2c48dd48f0f1e1c2a388f78602349a329caaf1c66435a0e0c1c11406194c4ef87058f8a0792329c1c1140640ac0e08a0313fe10be3e181e58042282a0e0c1c103ca1f043ca8a0a838334240e087cd13fd07060e087cf13bd07060e0852513d6194c4f3857f17460d9c152842f016e3a542a48f99086e0a7c3e08a0b17e2183460f91a90abe3cbc77d866c885f15fc1618cf5060e273c4b989d683830a9444a8651130e01c4037806d00a224fc026804f10fe2e8c1b387cf0f821f344ef8a0b13fe23e45a781d10382364c6c28d7d12121c1447b8857085e1f6247cc3070626275c4e782a10786480a329c367054a346c47d8a030f821f348e0851f112a194c4f9899113e6147c44a89ff130e01c4037806d00a224fc026804f16aa1afc35489e31b0a15dc6be89090c92373438287df11f1194e5d186530ef626124c8c8fb1406346c1b38ba30cc619840e8841711621dec67948fb9ac227bc28f8d1b00e201bc0368051009a013c152802114161f143e189df13fe347c6c28909112a18f44f987050d7a376c47d8b831ad2275c4c88c8713d5347e0108a0b0f8627fc3e289df17461ac46b48d1f139d35865d18d609a372e8c2e489ef1a36280c6b0c52f00be358483189ce9ac314bc02f8d1f979a130c4eb4d1b8b9234263e091c09a0b19547204cf396aa14d43e0851f2381102621b85930a91101e203840899330a640db90ab07fd30a603480650bd917763cb85dd15ee30a456f85d9204117763cb85dd14c2171436585d500be42d43c085a30f2e291c1148afd0f3e29e41b381050d961e0451583050b1245522eece270bba0ca4279805e8bbb30a43cb8af715be17748104c299e8607a48794c158d5204a2607c6b502512ffe1b282468c87190c4cec2b1102d25e642581d89193099c0ba806a83ff29fc0ff88c881ef2b0c514856f01ee3832493c513086a12a2095c12b16850c0e28b8302901b1c0467943038bbe06520ffc5f3150101865788af7200a018434a8ab481d703ac0738b1480c3249c4bc8afd03fe14bc1e4900d0f26015429783031dea2e0c8618ac5151e2bc43c18ff5060228ac0308c5514c236e463580ed1d1621d4322884315d2155c222868717322fe427a8f0d148d018602a82ab00c20412181caf115ee350c80241ff95e22bdc3629004822f045c0ff802115e21ba408b802106061c2c608899d101a29824cecc0f0f060cd408b8021151e26745628c0f06062bf47fa8a2b01da1e0c180802f15462ebc55a8dc30546315c1ad879300a925e63cb879115f91c3e6fa915111790c0e0ff8117004230020ffcbff022f045c60a899d157e25e457a87910e1e17cc3d6852521ae07fc52d80ed0aaa231443b9101181e2f5c6088302933b303c5c14117981e045a0ffcc0f03fd037e02a835b054a037a4bccc150f5a303c61489791932370c24e87af17521eb43d08b491a0a44743cf927517062672682ca5b0f5a435c2e48c87170648b264ccc0f170a127260acc1518224402614cc0f175d1c3e566870f159512fe46f8b55097e1972607cc0f0d72440260ac7cb1b4d007600e8a9c981f0084607418d81d60632607caf715e2300435586e71b5130069038ae897ff008457b4bdf95ce2bd43868aee97a316548fc8786979b0d9c4f24bb18eea)) (q (ReplayFast.packedGroup 6 0x355442d86ef048d187e2888c370f82018c4e184e1010a1e8c30f8acf0d0a051c3c387010d822b6a342c0c9004a0704449887f06ce0a941a691130f660ec41d781bd0d0a16da3c3c0c904b6018c4e180250382356c42a8aed0e5e22aa30fcc150f361692064c3d300c62e8c1b382a511620b1c18080b70f0e417447b80c90c3e289c1828a5d05421b0443d480d8a2214043b0461f87a6018c82e81b701920a941b38ba311620b1c05b878711ee008c0e0887f05421b043678c350732465c277815901420c5c008828d0ec50c5e0db86cf13862d540cf819b235e3f4454f85690b2e162c5588ac10a3a225430f81c7062e1f7c20c8c2519022bb43cd8b8a862f095c40140c987a6018c1528367174622c416380b70f0e23dc57d89c320ba008c18081c110fe2d5446f834315b60c5c52e8cf7060a05640508a27054206dc1ff90b1019205f40cf819b235e3f442b485970b162ac49528ac10a3a320444a8e790b9219044e240c9944e06dc15083ff15b600441ab828d103a289c7708adb0046241429780c9103e2032482ca9f15b62ac47be8b4a903b18f457286b51ddd0c5e152806307a60d9c5d188b1058e02dc3c388f715b60f4c03182a506ce2e8c45882c7016e1e1c47b905d06020a8418b8a2701862ac440e887b986a21e61508e6d07fe06bc6968011009648c240ec8df0d26303c35a8acf15ca18f444a865d0a4a105c560857f0a910c5e03183d320ba1e1c15082db054a0d9c5d188b1058e02dc47b89c307b2008c43f88df022a205418b83991cda21e443d84ef186a20740ac80a10d261b340648ec516962a7a47bd05d056a0c4c3e085c114560a846c488151cda30d460786c10d6a2efc56f89c115d123361838a4b0fde449240ac2a124051eee47486808f0f0f4c03190108c4f0f4c03187a10e9a42b21e9c0630f42026c7cf806301360f4c57986e900c60f4c3ca8aec87a7026c1e987a10f2a478a1e9c09b0f420ad41a186e907a60c04183831314b628941e181b7240623341fd906505363f0c1cb81cf002232242eec179218d154e8728c8887a7026c1b386e912ee26fc3cb8acd17462d3c15282c3016e074436881c10f421bd483f83d3112a149428f8abf155e18342bf84090abe2a740c78445036e28943318c3d0afa1a4c962877d1b0e24740dd86af166619f48f043d38c9a1bdc2ee43698aa6270a04dc79700c60a9415a890507a61cc404d8ae5102a24243cb8acf0e6e1ce400881cf0e62147c5588bf10afe064408086390a32459204dc3d30e6e1ce40088731120a1e5c03182a50f9e026c3bf83c7150a2c944848bf117cd026e3e783d30e6e1ce40088731120a1b443cb82a506d2026c3138b25013215fc68c46278e72073c39b80110eb606bc5d686268eb7162c78946278e72073c39b87310f2e2e8c3d082b522ca34841898b4f03a202942d2436987a61cdc39c80110e6224143688ba306ce1e84152890906d233fc0d780a503a222c41808be8814b1ce40e787370eb6004204dc7cf07a61cc4482879700c62f9c47b87370e7200440d781cf02fa1e5c3d681c117460d9c152809b18a60c1c72f80a481371ce40e7870b0f2e1ac404d8d2d0c4d026e36885250135189e3dd8ab6814b36ec38586d1060e0b0c05286270b2e36bc3c385250f772a5450e869f1fd232f23c3c9ab12c636ec3b685971b5e286c549869f20d6247459986791a2e1c6c226409b8e6e1ce400881af0f5a1db40e7870b17461ac450d8313169e07443138daf15261a7c835891d166619ec0f8809a8c4f18e43ac86630b490f4e48287970f5a018c5d18367054a0f4c4c38787191203f43dd8815168224246dd862717cf26442928a7e96831e846cc8cfe902b205456747bb87b21f3c40a89908f0f1e5c03181c110fe2d54152839907860f3c1e887bb232e13bc0088241048608fc2708511132205240a5878723e247342b4857f0b0e2c943e789c312f62a7c42a8ab11aea187a592ca85217624223c3c7a11afe2c543e78cff0f0e29fa58ac9c312f62c524c8cacf0f9e2a024c3c3d3120a261c3b086891282144489d49878da226422a9c7cf133d0f4e482887f07a603f41cc9197047e090c277879700c607041528553138625ec5678d7f0dea35522a9c3d301fa18343e7809923520f1c86c82a1183d0f4e48286d10f2e018c0e0887f17460d9c15283d312122254325864d130e0da457285531575261e4828063054a0f4c44a863f130d264635485a4930f1ad476087631a0e085c6c98adb0f9e2a0a1e9c7ad1b762e8c1b382a50c4e0f4a47bcabb0a4a2b221e9c7ad1b76018c43f8ba306ce1e8415282b506860e444d88b4f0586074405b88f70f7e0e648cb84ef047a050c4c385470a960f4c3b382690a2e18bc8a143d3852e0a741e98193255a450a4c3d2851f3123de3d68dbb039e23dc2a386211eda3e6247bc2972015189e4b781cf220e188431186270a8e23dc779496f8f7e3a5c60f8511053e0fbc7cc86368aa7295c4b789b7060e2d3c16181d10cc61a4c35f915915321df448a80570aa617bc3df839909de2b242fa85f12309154e2a98ddd24661552482c063120a1e544bad2c915d9241648289658f2a169249fd2391e3124160318ba306ce24140e888b1127e2bb44b28313036e288a4b2caed060e0c4c52c8a2307861b3a482c905078e0f1400881cf183e) (ReplayFast.packedGroup 6 0x6dc36782a10fde05141c18385140e10ec47bc5171de60f1c75646e9860223dc4e78313062a274c4ef824713fe01c4037806d00a2013402783cb14161e541e1923b0dd210548f746e9870a1ba2123c3251232091a4c3c6c117c5246641c890583ce16ca47cc6a10d3627cc8cd89f691ef0c0443d89d30622277c0db861f13fe1fbc47c8e6d141614443e08ee7140d21ee31389df036e21ec36748e38f1a281a43dc62713be2e7c1928385048d21e606c89e103ce3f5a096c04917de06dc0a080d7025a10cc215806b22520a6c101912290ab1f244ef4839870a4292419c42b0a891ba63748a06903b15ec2f089e68fcf1f243e089df140e1f5e2f090148d9f27fc30fc7cd0f8e187c50341e58f9607922a1c5430f551a164ef86278f9e281c3e4861f8f1a282a279c6610e521e6c37284d71f22363a21dc7c114150fc601087cb00c10f4e3e989df070a1be450343cb8f8e27fa18bc08d012609c65b58484848f282c0e0c7c1140d06f657e90a124f5053e0d7862d1221051619791b681a30cb448c40b3853601aa055c06b1f32304a030ceab016621b40598c5514c21b147fa8a2b01561e042c48ac501da018457e8ab515460c0419a833b148e2a3c151836b18ad0186114878f00c102ce0558ab50dfa02cc35c80d106020cd419f878106760ca45238a2b0b122a3c53082a3158a345474340d189e602ce56f80b3158a162466180d0816702ac02f83c915a62b7c574863d15461a6437e8ab50ad6113c0a282291c0a1b2c66f8afd1456012c52385c9016638341e588af03a22d349378236828b2b7c068caf700c21be43c78afc81931984331843903be07a483a806a815702ac662859515461e143c083350d8a1ae45238adf032e2ba431e8ac5177e113c059c33f065228ac5e28a60815702ac56f85d51e86077c0f480d0815719443cd907a80c70f4c031905d07a6189c0558af7054205140318afb0192070443f82a5056a02cc18985c1145620547368399186a465c2778c0f037a0954569814b062d02ce1e9862701562bdc06481d101661f8c56f40b387a602ac1b380c903a2018c57d862715ee2e8c15282c31a5a2a8c0a780a1016e0a840a281c103aa074c3528317016628ac0db83390fde30d4119839906ae39b40f8819b14c204ec17385690fe902ce15281c100c60f4c06480ab0c4e2bdc0a281d317460d9c161814f0142075418b81d115f634b455186a50542272c08a857d00961df411d8235122a0c840f88b1b14c21ef407480b2829f2e8c1b382a5058605141e9862701562bdc0318afb0192070443f834d22260e6411e81bd04e209543f78a2b1cd6030c55a8247062e34b40da81af07321fbc51582a1004a0744551804b0afa08ec11a832107e229841d5814f158a15fc21d8adf04d239d221dc1f113961a943be891d122a2ccc58d87bd01c610ec574820504123fbc2b1443b889a21f218bc9cb004a303c36086b508762b4a123cba305861fbc51580c3156a39ac15089cb004a0ffc1908a61048e2b4c18b86c10d6a10ee56f8ae91afa371a18bc1d11a5a0a845158afb1546012c2be8d070e160c5c3318ade862f2bec3288bb913f61692123c2a115f6303c61a824685eb164c73f414f945603b42ba89cb004a0744551804b046a07c40a742478baa28ac15089cb004a07446968d071546012c2be823503e23b4c30486350afe2b14076814f8f7a21d443b88431242111c3be87d90d4a484a0a2c3d30c4e02ac57b806310fe2e8c1b382a520ba0a840a282c3187a05645158fe5069905161e9862701562bdc031905d05422bec43f82b5062617045158815073239b42778c35028e303c56940ab87a6018c82e80c9004a07443138063038221fc5aa87a1054a0ad41a182470f822bcc0db82a106721b3c8db839920e2465c27781bd04aa0c5c17a8adb03b21b04422884b186a08cc7748357033e051440384d3029e02ac0a58acf08762ac42e6853a88771754631414f836e1b3c15083390d8208cc61a835702fa20cc4e187d90c3e053a0a2c9c3028a051c3ec8acf0cd2100c21d85d511c50bd643f80630c4e2bcc0db86cf073213bc3d086510d0a0bd40a38acf0f364252342c87f073213bc03182a50156052c44a8acf0c7e483a17ac0c910fe018c3138af3036e1b3c1cc919704aa06f427783d31386070415283430d0a0bd40be80b28f0f165c2c5917685eb06dc367828906720a844e1835707ae30d461082f5181e089c3eb813f194e22542cb890a862f032443f80630c4e2bcc0db86cf0732465c12a81bd09de0f4c0e8802503820a941a180b702b2028418b8adb0d0a0a243c382f525c91e1e56d89c316aa2fbc7e885690b2e162c55892a51582320428e85cd1d762252342c063067203240e8862715e60a844e181c1054a08cc6078acf029202ce38080b2862f02840ac80b7036e1b3c19c82a10d820c5c61a83570465091e1e980630f42091c856461f9afa37ca123c0630f82289c123861f0f0e297418286848f0f0c8443c46858f82018c5138ba306ce0a947358d37048e187c06481c110fe297467b83ad232e06f412a82a1138607446838d2d009608d4769817d01661c043318ada816700943f38803016620e43ef88950a56053a123c7c10192009403181c110fe0d9c15289c3181e2b3c36086b515b62b940ea81d31afa18f444a87011b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279c13891c1141613a44f188e313e6187c4ff8577065610ec3cc89db093e0a843c68bb3140e274c76689cf062f06dc19c87ef1de630d4784427189d2278c04689e711c627cc30f89ff06561f243e089df140e0a845f1810d87124712046c32b0c3e27fc0468a0b0f921f9c4ef82a117c50236086861f13fe13a44f1808d0d3e27dc049c7312089023608684e913c610ec0468093062e15c43a88270862f187c4ff808f13d615fc18b83410bc2281a086c6cf09d2278c027805100da01bc038804d12d61a9404789d70876043450387c1141647043cc89db05561fc458789eb0afe0c5a3f8c63d1d8227da18bc7c114161e644ed87cf13be13a44f1808f13ae10ec3068bf10abe038c22283410bbe02044e9809b062e21bc2be8ec30fe2273a1a0c3410a8d043627489e3009e0144036806f00e201344b586a50656023c4eb843b0f2217843c989ef0f1e276c91d82ab0c7e2c3c4f5857f049a15141a08a0b0f92277c150887b021a3a0421e88f98a2e22fa43dc5111a9218c2195c4e913c6013c028806d00de01c402686cf0d8225ac47189e710f6361431e8775025227bc349808f13ae10ec47c8a070f9e1f044ef8a0b0f32276c1558b0f13d618342bf832b12dd23e627489e3009e0144036806f00e2013436786c112d6238c4f3887b1b0a18f43ba812913de1a4c04789d70f1a282c3e489df0bc21e3c3c9810d2476276c288871705560e8c4f5857f12a5238e2bb893a821b0a84036806f009e01c402680511b0a25ac31e89e313ae17843c787932476276c38b82ab074627ac2bf85450cda04340db91b9103a0e2243dc6b50d9d215693b8fe6905b1444008481d8bbe393a3f8c3990fde277c1d2839b14161e644ed4751888a113c00989f68dd3165c8c14627835a18ea274c6cf07a6282c696849f93be1f3c471440985421022214c049067206dc5f78e65033a066c7f3829b25750f4e3e487c707a6277a204c3391dc10f2e0718ec2848f282c3e08793140d07062e48c80825b0ce4723408f8d0a0f2c096824713a610ec046808f0852273c0e0849f0efa247c61c8125016e030c20489e6893f10a40e088f907a734b44ff41c1879607044f5812d064210ec4f1804b07a627dc1058b0b20c211144ff88f9062d10a61e581c113d604b421d80a713c60f4c4fb8b0b0d5e11142148317102a23e44ff43d388761a7c2278316814f06dc19085a10d8e2fbc0248d3f014e03fc493806b02ea05dc97680110a1a26d460d43cb838227ac09685690aea15b42b889cf13ce278c3f886c7014e39d20e0c06d00de013c038804d00a204b419087511b0a07041e589d5048e274c21d808d011e0be417b8fa901c60384085820712d2273c008812308c630e42af891f0b0e41ac4f143cb8642127c0e0c12d078639b450587c713fe1b0461b412d809e0144036806f00e201344b58321038215a41e583d313fe127c4f585750ada15c44e789e713c61be450385e10259127e7d482f905ee27544e7810b040e25a42bd815513cd0f4e2b48321102a273c2bd857d0aea279c4f189eb0d9a146424f914705f10f2e0e083c31cda282c3e389ff0a221f0450383cb0c1614044f58c510ae2278a1e5c5691eea18c440e89ce8383013c028806d00de01c4026896b087607043be920111f21a944fb89ff13c6082c6598fb51cd90706027805100da01bc038804d12d60f4c505824713a610ec046808f122e247448a891f107e015c61c81c1076e276c0318a07079627dc80d80e30246273c08189eb1e4e1e444f743cb8cd61a5c3e389ff1cda144415083c11a5a1d9c8b189e309d22cfc49d855f0afe279a0e0c91f1872070421d83cb064202340478815111a273c1c481230a2e038c7678b7e87a70c8412389d3087601c4037806d00a2013402783c30f3233e43c689db1b0a281c03189172401091e43d86e900e201bc0368051009a013c41689e7048e189c4b5893b13c6161c1e9810b10aa182c7c1493b8876023404984230d4a2ed43be4627848e20b44e786e9063610ec046807100de01b4028808f009a013c0f5875123a624ec76c89471b0a02dc1038969024a158461c8587123e316c4f142479382091c60e89f2848f273c374843b011a023c1e980e3024630e448f877d0c4e1a844ef824713fd0f4e4e786e9063610ec046807100de01b4028808f009a013c7f58d852402247c61c8125016e0b4c1e989ff048e1a12416c9cf0dd20c6c21d808d00e201bc0368051011e0134027882d1382164c60e896b13c23fac6c292010d2e18f448b891f11be30e409280b705aa074465b865c93c3013c028806d00de01c40268c1d12d61ba421d808d011e038c4f081231b0a30e448f920093c30c6c1058ff10d763bb24e0c9cf0dd210ec046807100de01b4028808f009a013c4f189c11fe23fac0cd80e31f16005c09191291872474c48f896b138b1a943be49c193c61ba421d808d00e201bc0368051011e01340278d850d3e13a4450883f106224740929201016e474c4f9482d8dd210ec046807100de01b4028808f009a024c027857f1a3221543058d570abe158462589e3088a038c6c2869f090a20b409146e98ad21ba44e7857b0afa15d44f389e313d634646ab885580223f8c1e78e6d10aa282a374c3ed13d615b443c89e687db0c6c1f6443b86021ba44eb8307061a0c2c4e989cf13be) (q (ReplayFast.packedGroup 6 0x15a46e0429583ca0a542478992852b23bc43b81e5052a1cec180886c852b31540f2c9c3021a26ac01b803903ca272c21d8295131e127c3ca89bb0c8a13a4242859d10e62ccc340867d0e161a4c683459d932e15be01b803505d60aac3cc899a89d304344d58795090a265c18389930f1a014c2d289c6890b040c24286b0893f270c0f2836913950a564e181e513960a541b4c36906d50a560f289cb0876127c3cb89af021a26ac01b80350f2a26ec322860d0f32266c274839907863a5c4cb878d0a220bb468589c710de147c03189a7052a264a274c10d13561e644cd860d23521e544dd8645006e00e426380fd0f1a004438589c7035e1a044738063168a264a263c6192165127e1868313062a265c4c98325133d10ee0f289cb087626fa242cccf0c3510ee3e6836a885f1e544dd42af8b1609f60db818e83cb07944cb8037007209f44778877055d09f660b827d137510161b888d0855f00d401b8f6113361f043c989c683cb0abc08689ab03ca0f4e305903c855f04344d581e50b1634641578010868f1f244cf42af8f8e1f244df899f1cda0a64901422d8bc2310a0f2c98f03ca264c01b80390f8e1f043e489bf138e267c69689a320d6101448e41e58f821f244e38919133d0436086822d0042272a086c9c3068e271c157869713661a7c4d1869b137e08b44e581e5135e04341e98b09134d0f4e2a7856d1e36172445e8b551902105c33481eb13261f3c70d8063133e263c4cd8d0705420ef4204873725763b4a1a3c22d0f1a272a116c1e5135e149401b8035007217cc2ad88c11666305c4dd822d138609f63e0842e845b00e401b81e5135e149401a85f30ab623045998c17137608b43408347085d08b601c803703ca26bc29280350be6156c4608b33182e26ec157810d0a9e19ac3858711137e09f44d986991346167c28c8e0518921e2c116876884fb3c3c6b5879d04f90d1e01c803703ca26bc29280350be6156c4628877021a1dbc31e89b30f861f144df899f1bb6265c1a382ea855f07944d78525021a00dc019803500720f4c4e182af0ab6230441f8b3310fa19fc4d9870b0cc2105c01089cb0e2226fc3b085050a3212044d1442f8f1e271a1e9c1e5135e149401b803500720f4c4e585f30f82156c4e388c1080b1e3c5998c1713750f4e1b587750f9a0da44df83d31a5a268a1e9c1e5135e14940868033006a00e42b887eb1c16230431e883f136635e4241436b8f1a271a0f2c1e50f22271a1a0c7c7137d07960f289c30f2e0cae3e089ca83cb043433581e484771f2c4cf41e5975e017a086c03700721a4c08689c3047626cc43e88ed108607944df86c9134604a44d3832b23f226ba195c10d138600e401b8693047626cc43e88ed108600d4292855b055f17cc123c02100c1079601c80370d2608ec4d9887d11da210c08689c3006a00844e586f9138e1e440f2423b821a1b144e141e5935e14942f9855a8253153c2b58f1a821b1a4c2a7866b006e00d401c8775025226bc292823b0ad215c42b685751346269c4c7810d136621f447688430ab617bc2f989cb03ca26fc3e9899f036e0ce42148fe705362faa086c10d047719ac3ba8129135e14943498037006600d401c8e171d22230431e883f166626cc33f86c10d8e26fc4d187530909079628c80d31eea0da44e3410d8ae21b1c4d1409b8efa323470b408fa19e2a4c2bb8aa480e31474297856f01da0c243038eaf103622f446281fd055a0abc7ca8b55112621dc4978535184e0bb43da80370f2601c2046cacd04522b3a038c7c907b21eb457c820f236a1e7c85a8ad115ce16d43908717098e1014451406f96722b0a036c239047608147d54051921601440368a1514fe29f45409087190d01b61518fd906d627644378ba3112a2614753405194a228445278a53018615bc2f9922e809f186c824404d811a280c0868a07045227fc0f289df067601345fe89ea809b01b4037804f00e20134028809b1b0a0234501810d140e08a44ff81e513be023c505878f2476191469289e30d3a1c443c889ef0a4a17cc12f89fd13ce16744e7410d811a280c382842f13be40ac4ff409b811a280c35c8bd70136281c382842f13be27fc6a192348137026c0468a03045230444ff87cb13bd026e505808f811a0084501408d809e0144036806f00e20134086896b011a1a944f186a113fe14643498d2d13be1d84027805100da01bc038804d021a25ac04686a113fe1a5c4fb87310f92282a046c6cf0d0a091c4ed832b2382282c04789d70556013c028806d00de01c4026810d12d602340f8843b0f2a1e3491d8a070c7e34b44f188e3161e279c4f58bf10afe038c1a082eb0bbe21bc040809b13a50cae12389db009e0144036806f00e20134086896b011a07c404789d7087628343e083d310ee281c4f1892111c61df44f3857d0bc2273c3f78c630512067c4aa42478f32091a086c10d0d9d09c6230890c821b1a1408689e70d82023404782a117c61f5c1388a0b1a0e3c5c398821503960292138c10d13ce1b041508be30fcd0436360868505422f8c13887c1021a281a138c68505421b040468a0b04e227dc1048731247220b43b442718d0a282c69689e30aee1e3450391c10a3e1b041508be3011e10ec038806f00da0144026804f0d3e1df448b8b551e0602dc3ca906d0f32472491d408d811a) (ReplayFast.packedGroup 6 0xd4a4b0c5710afa2b0c77f8a28909b07c459140db81b6213403549538ac6253e0718d66928f41e4333493b905e2de47a98010925710e426f42f180b20bc2075c241048603aa48cc57f158520f608b883c921b287c2ba8ab8907b20f457643a585f60be40f883a491c70d0440b48db8dee1bd427448c59f261582451c91500ae2474599887ba2ce155a338c6850c3d0e961cc887a86131f2c04642ed8d0213a2156c70109d101c618480ed074a17cc7938eaf117a23140fe87c50f961dbc15688df16aa21dc4978071184e0bb43da85c70b9619c445188a1153a08a455048a395b208a456e48a19696096c40548998c3213a243dcca300f501360268b14805f00bc026894e81d700bc02680ea87b7013401783da90e700bc026906e90db01340178fbc815300bc02680a886bb01341ae4837809a00bc582444d805e01342264715809a00bc38a4829805e0134750480f809a00bc41b480b809a44b2403c02f009a4532300c02f009a1802401c04d2589200602690768fff013494a47f1805e26622e8c04d0ba117fe026802f0bfd132e026802f09951fa6026802f23751f9e017804d1aa91f960178ec48fbf00bc0268c8a8fb700bc6c347d9805e013446d47d3805e013470a4779809a3a323a9c02f1b191d46017804d1bc91cee026802f1ab51c46026802f1ab91c1601787e4801300bc00446cf805e1f6a364c04d005e2f92351c02f009a35d2342c02f0fbd1a0601787d88cff00bc0268b108c3f00bc026880e8c330134017880a8b3b00bc02687e880eb00bc02680748b2301344034059809a01622c6c04d100515be026880089d301343ff449f809a2c5a24bc7c300c112163778add156649cc877865c89071ce407e443b85f6358c17b442f8a4a125a1a3c3470a890dae7cc85930ef10da67cc8e94868f490421e4341a25629d2195ce252251026e2c7809a835706ac080813a852b3e4c09d423ba3d62afa108cac3164e2aca086cab30f822ad2064c60d0c69026e28c8f75193200de305860f002100d61558e36806706dc751402f805e270c01989c70f9a26fc08689b70d6a00cc4e38037133e00bc4e1810d136e3c6491c832a806700cc2f087ab006a00cc08689b7006e267c3c689cb005e270c1c48e51068100d64d9878f137600d401b899f006617843d58389021a23e44db40378136272c1ec802f06d100d637389be806700bc4e1803513960d1c4d3802f138600dc4c7857b006a272c08689b70f8e1f044df89c70d6a0a8469689a300962f6c4cb830d007226cc3528b6b006500e615086b523b500de01a89cb005e270c08689b70f8e1f043e489bf138e267c15091b911f20e22019c02f138615dc0198039006d026e01787c9138500d608689b7006a1ad435789bf13661b9c2174035934e026c4d580c9132604344db860d1632268c01789c30422263c18980348423162c0278741187d00d601789c30aee1e5c4d7851f021a26dc0198035018624ac0908423105226cc58d873b007e0f444b040c9813626ac08689b70192183458c41298d7611842c784f68193269c0948797135e147c01789c3006600e44d18577019214d445a883f09061a4c3528bc9136504a63cb8211135d026e3cb89af134e00bc4e1854f0ada3c6c45e8b550136265c094830d06160c1c4c7899f132603544d180c9190208462e4836a819304344db841708462f044d9409b934e00bc4e1856d0f2e26bc28f80c901361a4c1b4810d136e00bc4e183c30f1a25044e387310f9a26fa064c9a7021a26dc064899f03cb0f0c65940c9860200bc4e1810d136e0c54188898f132603247f889a31faa3ecc10841298a9e00bc4e1856d1e36231443b856e8193153c01789c30ada3c6c460883f021a26dc0198039205e26cc01bc6a51b8100be01b89a3021a00bc4db4037852a00844e581e5135600dc2b980c8806f0a5401089cb006e03264c78129139a08ea01bc021139604a40f289ab006600d401c80370be626bc8f49175082e02dc0648483114220c4090830117a1032609482950d261a8c06489b2806f00dc4c98129021a26dc2ca8e20806f00e40f289ab025204344db80371a22265c2ca8ef6852b04a408689b716b626fa094c1e5135600cc01c89a70ad60a544c7843b1366108c09488c1107e120c3518e05137d10ee14a907d131d0a5608689b7052a0c0476e89b3134e108c14a830103ca26ac2b5851d021a26dc0198039131226fc35184830876226214ac1e51356269c2b5810d136e0a544d98485209e264a242c51d006600d40618121105210ee02b8e16852b07944d589a70ad6147408689b7006600d401c84231256030c4c990b5137e1a8c241889900ae04a20f2c29503ca263c08689b70b1a268c01b8033006a2fe435c84c313262fec4cb8fd9134e0a8c2bc9156852b043460889b683cb043475c89b6821b079408689ab052a10ec4d98699188e268a21dc10d1356079414a869317f6269c01b8033006a1e0c3c083010ad216444c78c55091e265c4c982a322ad0a5608689ab03ca00dc01c843b0c8a18f44dd89b3052a19fc3ca89cb0e22336c4df443b890a46c414a89b311de21dc476889f03ca04344d5849f195a10ec4d1449f86020ca439d443b821a26ac0f28033007210ea242d1b1052a26cc476889f021a26ac0f280330072264c6238335134610ee6018785134e))) (q (ReplayFast.packedGroup 6 0x9ce50a857914f509b60d680ff027d08de00885110c16461a114c0191f25083e5bc92510021071e35b80211a4a127403041978042125a08bc8911c990426812861a81ef11a4348856681231e844b640719466030c50b406f97862f0421a8382803b00741f880910042007403880551d5601bc1148a41153a1e3c07b8aaf10c608a486b85790f22023428f8aeb022e01841d08abf0be6206c3da8a5b125a0c7c5048693092a2b64211863f097d03de2ca8108812301c402a801d00de3aac0108061045203dc328879106120fc454e869521ae0c3c4bb835b054a0e8455786530122147c061857910c221a47388b6d173a2f74655834b0a7205240a585ab038e10643da86cf001209cc36f867f0e42193a07bc01d004201843e5801d00e201541ad82a5004201841d0806f1d561e3c010822915b2018408b879115d6023431f8091032e2afc29285f31e9d024655786530a3e2e6a038c79300dd0076037879300de3aac0388bf700de3aac038801d0f22023404885251a862ae2048c06f1d560154038801d012200843c8808d1692018407b8d431476287c54b8ab914aa0c1488480ed0ae623fa09ac5e102372e444c9854481ef01bc7558071003a350c0378ba90d262e542b48eab00421e44046878f00c22a5c55c8ad7135e304456a409197562e147638d430df62ae200ec7910f1e00746668bab170a3b1c198838512161a4c2b486510df62a4c6d2811915490076772865104521e3c02a90850f1e2d241148f5b0ca208a43c7801d0f22023428f865104521e3c2118579182223ac7b780c30dfd01c63c8809100e2123c54140718f1e01c45434091811a2d241148a8914f61e3c08b8a8701ee1b9c5438229022e015451882a50042023450a895700c22a0c5c890bb14fa030c2bc809106c60d9408d8b830f0629fc18085f3026a192c326816916da015c44887b51cde1f4c1d7886c82d322bc4308d70826b17cc15285591dae3d3c457844b224e1cea08dc6c5150503de5a48a1514f60d640388a8301221a5453e40919506015451882a512ae0084030851f0af202444308b6d00ae4a4c322864b0c9a2a146c58edd17060c0453f88050be63c0406fc6cf0ea21ed2048cc55026901c6114917880df01bc35b806f1a4a1992037c09100e2008403785a3242d02467028071841e2acc0108071011a147c03780df21de2a8456e8afd12fe28a4025857901ee29140618539115e22d445c8b4d16621fcc2618ae70bfa48a431e86990ff60a9c15481d103aa0ae415b8a7702d207c408d887d0cf62bd422487231a5e1b3c2268a8d10be06941d3809107c505a619482371f721b2c33240f780de130c0108071011a2bf4550820f156628a42bc8ae700de037c56e8699063e43bc28f863d097e22f402e826d158501c6107805f098601be03786ab01ee15a406f820f156643bc2c4807115a21e6c0b440719452297c56180ed041e008457e8f27117a2d545fc911e80df1aac07b856914be037c1078ab315422b740108afd15ce017c31e8699011a147c2c48ac3232201bc0388ca920564832355c5a301ef2d2406f820f156643bc52f8a29154215e465080f7148a31045a9866481ef083c55980c3054617f2038c20f15660084046851f151a2a84514857915fa037c877854f089e17cc07b80708bfb083c55980df15ba2b9c02f863d011a147c71c420f998a0084772820e867b13f417d819f06ad037e6a189c11a8619944df8d430042037c1cc85fd2179037e4df8edd06022e5c51490b5148a2acc3558d43151a0cf456189c30f3e037a4e1c9bf172e42d419e802115fa31546fb49bf9a86008457e833d1b46315485e89bf1e0a3ec42d1805f009646746fb49c19f6219924dfcd430cc926ee8fc8bae867b336c2c48021067a083a232c4651a0110462088660936f02f406282ec83f71c140fd490d816a239c16f887c91871c6c3bc4775922e24546be8b1b100104f67c9813c8363035c0d84515921a3a0c3738abd0aea288a284ca7b0f922a8a219c6cd0a2a12a20d8c339036110ae0248327086601ac64b842b0a12080c8cf90a28a1308dc1318238886710cc28484a88df32b3c54089910f922b442cfc78d15a503e63668e02811b03e43ba808d061226fc56340f986122b1c56880f90df22b2435c89bb004201845688aa7061242d47028a39143a26dc2c4859f156e012c4618d2f14a6235c54049b7804201844db8ad08df300840308ad106122b1c37c8acd13822adc2c489b79baa26da4e0cad106122b1c37c8acd1c0a19ac2a789c1152a349470749c193762a9c010806115a20c247a38ac6933f365c4cf8c609377008403085950f0a1e0419d86cb13762a02123c7c5048d26fe373878f159526ee3e58acc861300840308d4315021dd44dd830915a126ee01080611a8626de3e28a8093671a0446d487b8c3e21440fc44f38ee22d3402b887a834f42a4847415d8d5213ca091ccd308720202090c121024618640ae81a68abb36fc66b8b930d661ccc2ae49af889e04e24d5c6b30111269e731819493473e240c9819105f1267e7168b42933713f47ce401b810a020c236801b042926660cf8f4a8f6f137471787b680fb01f42a34997859e152a4c9c4390711263e12187e685df038c1774989887219a24c2c5611fbe392a4b5c1e9162504ce1e78132902315fc40849698fce) (q (ReplayFast.packedGroup 6 0x1adc51c83c915a21e343c98ad314d600e456482f320d628740db81ff154e15dc3be83011dd6405427ac2a1130d0bce32282b70e161adc51c808d159e247448a8b33163632f48548c75124a2adc222844905e60c1c1898a5314262872179c1f10d6e28e415282b712ce1ac450e86c914a61b7c5e5828d1cda0bcc01b84f50abe18ac3d583e90c6d1b7e2b382ff051a00da364cd671d32039424f46b18b16284c2b1894f14a50f2615b808d159e0cd456487310d890cd619a82b70d6e28e40468acf07921df43e0906b0ae22b4c50e8ab70c1a1ce439b875b00210f260468acf0d6e28e448b806314d61f041e4459f856e0234567878f0e560fc63628ad0856f167c56688fb056e2b442d286b714720adc56883f1158e1b2436f8a950d62245c031879d14d51b7e2cf8c5115991b262cf8acd011a2b3c3528c5115291ac619a808d159e1df43e0857115a603f455b42b787e2167c56682b70d620adc2cf86ff15990ade2cf8acd056e0e2235ec6bd0712179428b863707e61d9a35ec6ff0d63145c7b190150ebe44322cfc6bd15a2023456787c70b3d02ce1c489f107f206d405943878bce25242f283871ae50fc60468acf0f062b4c364878b07e21b7c3c1881b15a50fc63c18ad3011a2b3c1f883890a2e1ac21f8c81b159a2e4435b8a39011a2b3c12383f087730ee46bb47838f160f1c1e280110f1a2b4460f878290bf2b3440dc08d0f8e2b3a3c5c2a1159a0234567878b15a21f1c7d6478b85421e0e35e8acc8dff3d943d546c98f822b42362c7c115a51ade3628acd05421b24564808d159e1adc3e08ad30d8a2b3491c86ff185d1b263628acd011a2b3c35b87c115a61b2439c87371d2e00440d78b448d931b14566808d159e1adc3e08ad30d920f1c37f88aa8e4f228c3be46c98d8a2b340468acf0d6e1f04569832514a60cd43df8c8901fa17bc14c8ab70d921c9c50e85750efa245402b89450f0334b454a4727865e06dc77946ff8a22145c008838323520f1414c91448df70a8419683f88dbf1d9c56646cb8e0215ba364c6930d8a1d8c56646c58d6e1af604687cd159d01be196806e8d6f2b4435b890515a11ae635b85b383da16ca35bc38513b91ac63e38acc8d2b02042ef831f1c9e18c434a83e913aa0f7e1ef807c8d570b3c2a3469585420fe48b18e6c8d2306dc2cb84bd903a12f219ac3350602023456787cd0f8226445668ad3064a294c1868a1d036e1fbc1508b9f0c2b23dc1c14335866a28e2198c59b0d9a0cc2300c59712e50cd60468acf062628741838a5306222a040db808d159e1f343e09065159a0cd456943c98686339219ac1cf0d61062e703806115f62ad45238f8107920cd46dd818a866b298415186ad1bce118434681f1051618542b380e305d61e444378ce700c62bf20c5c5a91456291c5308ac50f222bf4332818b0c0221ba0c5ca6114562b14076806115f63e045239221066a062a332c8bd0c032d545d18e1b0f4e27920c5ca611456018457d80ed0af642dc3a7818b0c010f265238e07156a28ac061806115f615ec53082a31f021ab41e4866502d2015c3488ac501da0bac5ba85568d231ab47038ab500c22bec2bd82a3018619946f384610d1a07c414582eb01c641a459b4665963605a21f5c20503be19541f582348cab077c3578f568ca7019c2bf8c5e8c9f0a841fc8b9f1a0e064c5bc41c580ae319c5a6807512021c9c34f844f0cfa205c0e2887a8c371a7c65e45fd8c7e2c3a2d3c63d10fa269443d45a38f9a297a2bcc579003a165466187a10caa411a2bcca4f0987014400e449da302151a24bc8190d91125637987e689232ac428f8908891f366c2c644758a22145c8de8383173e064c0da835709210fc61508a1d06263c2c5538519152a15dc2888517071240542e2862d07fa39b4529847505460fc448b447586261df483586a5159200e456343f1952a2a9c5aa8ba31992301456381d10fc50f9e2c383e68193162c0db80c887cf1184359888f1d0203842b1433f878a0f1c00883e7231d0cee69687ef0b4d048623b8120866b0a8c13a433188564a0c0084329895a171c2da431f8632145c2888e6d1be10ae688082b91fc2091a15cd015220206dc15c8e4e8613393c80a42b9a2021c2c15c89490c52392215cd1010e16405415bc5171155091e15091b883ff06dc2f08597103a0b647e58546838f091c0e385950f42330c34a8c0c838f008403091ff00a301442d2802100c2071c2c48f050f0a0cec24e41c7804201843e28d43093a3c142d18a150f42071c53d8ce9056e42d451880c30d7a1e0c180856b0a3a14bc62a8a4b054603b40b48c5700ae44d43cf81fe856f15ac297805f150a0234843844f0be6323c061847484e728fc0618a2280a3014436280510a5e1e6c04685c9004201843e287810cc215a42d18589082e416c457805703ff00840308d4318aa07fa028c02100c21f143d0852f056e09cc26186b91fea30443c0849d146216246c78e61088a07c43cd805084e70adc01080610f8a071c297805f011a147c2e482b906520cfc19d8a4b146229ec5418273213e2a1215cc2b7004201843e281c70f420ae469786cb14f62a0c542878b1e8e162467442b9804201843e181c7153a2b648b08f4717fa48b215bc02100c21f0c0e387a1066a337c5fc8785153a2b648b085891e8e3eea04fc09f05d1) (ReplayFast.packedGroup 6 0x185e239861693fb2ec417649fb9c3a20ca4bdc79512f527de975879693e749c43cb49f1a5aa218a4f7d263103527ae7ac84ac93cf464c40d49e3a3ca12b24f0d1e10f09277e8f1885e93bb43ec3c045c18b820bb24edd14105d927665838796849f103c12740998132218a0edc19303b519be337886c93af10b473449cf9362273c4e689d3a1ba1e347ff49cf860226c45188313142a03fc7e649cd96f23cd24e5c1031f99170e2e1808c938f1b34941804904da14646a3918d0021270e81e8037040e26ea4e0ca310f9e26fa044c6cd250602224dfca4510360c4454649bb82060c9c17d401d803a375a19dc01d0675124600e84909363007493c48e3803a238a1a0c01d0681013600e804c8f0f00743c34975803a25d24cfc01d21e9264e00e8dee819b00740664991803a44c2057c01d015d261e00e8b5092f7007463f4973803a49924b6c01d1ca925ae00e8dde92cf00746e9494f803a49f2486c01d2549242e00e91d6920b00748b84903803a45ea480c01d1f3d23fe00e8b8091f300744d848f7803a42b2455c01d2115228e00e90e091230074610488f803a3e5a436c01d12f5218e00e8a8a90bf00745764847803a2972419c01d15e5206e00e8af8902b007454f47c3803a2b023dbc01d15611e5e00e8a428f1700745134785803a2b923c0c01d15b51c9e00e8afe8e4b08d419c804a8dbf007467f8ae48b331b3494045958d9a01242d08e5c886318f42928b0f0ae2113c21845898c321c0c2bcc14709d115ce42b86811c863ca2261c571089e1c9a218c89512190e5600e8fc714ba4b3c545432b803a2974560928d14e9088e00e90948433007471d40618e4a1674481405f803a1e5c04687ad15f20b6c3a68a29151a0c5402a879515ce2bbc02f86cd0a3208640308cd90e6e004210cc05515ce020c1e88c890e16184c3668d2d0a32022411182190ad234642184223803a020c0448a2915f234b454683150a321b343cc8a770c261e5c31c86370b0e164c2e28c2904462b0c55983950986291489f917f02ee077419544c3854a0d6c45b422387a21e5c17c82ff034208740b692190bd9086600e8af9032236ac17c8219043a088c3318bb915b910c68fd8639032236ac11182f88663297c3ca8aef14522a842be869f0efa245c48e891511be2d54599833107a203f4798870b03e242a2198caa10d3e28a42be8a5f02561e5457786450f3229dc3cb808d0e9a071c1e781330e6e144403088d90d8215fc56e8ab3090a108c28f81d10a72156452280b721d1071e07e84c7032f1ce4008412b8c1a0c8415083c317d646a426385ac8113012436683270f2e14642d081cf04da18e431884a902e6137419885ec80c3297c03080fd1e4a04ca030ca8d14520c543ca8aef0f2e02343d6808900bf2b0c29285750c8a2a848c8869f0efa247448a8b3300ae186c4d28201038901563988f3480a315ec29a8537018220a2010c2ab1d1224da00ec6df0042333400e80510f421b7c6a1902b19f500860108c110dbd008601089bb00bd00862b985890dbe130c01080551baa2aba02ac1970039008600e802100c2162436f859508e6071c02a8c03139a2fec729812b060235342bc8f3f0bbe1edc2188b43075a43f407182e90f8621bc0318a408ae7130c36f85731dca28d22b9c02100c20074261808d0b2a11cc36f81c700aa018c45e85990a4a17cc3c08aab139a394c5108573170d1e062ca802100c2071c02a801d00c622f404684c30b3201742b487808b331b7c7728aa48b2b165475584c3152116562cc85948f070eac24f45958b2a2a4c62286de8b2b1b7c0e380550b32008400e8e53139a33342ca80610af21e1450b8f3f14660eb418080631cf51e0662086de8ebf1e5c046458382920d3a095c5830a8e365c095899e8e57018c43741c7803a071c0288ee51a051be606b83688dbf071c00e45558a4a47f42aa44d789ae152a362c2a5029220648ec44ad80aa29d2176c06115f5028e25984ad05d9027e051809e8ceb19d42ab46b785521a12358c6eb09d1132e18c82f686df480434b830106de42a20e6c1cd1b25122e25f891687e314642c391cc87cb1bcc37884e8870f186479184ca866b211c0ec42f389163e64363896a856f1464581407d906601f2046c2b7011a1be215bc2f315a60adc0468acf159a1f343c68ad085e7217c15bc78105e60cd456886c5158e1ac4564863d011a2b3c35282b70e161adc51c83870f560d641bb8a6b07ca0a943f78a1d20d6245c48e8ba316660b0c0bf80b71e16093455b43e585e60cd45688ac70d622b241c387ab06ee405415082b7051a1b7c1f883c907ca23dc0cf83d6870f1adc51c808d159e17142f08387154e287421183b287e30adc179833515a21b1456386b7147206bc1f4872f0f560fc456546df85e60cd456886c5158e0adc35b8a391cda1cb42808acb07e21eac1f483c88d8b1adc51c808d159e0c1c1898a53143a20540db83871cda3b441e446b1856e1adc51c808d159e2de435883070626294c50e83c110291ac615b872915960bcc19a8ad1158e1adc51c83f10b3f23e480a43f1811a2b3c35289670b8a17844a48aa704a615dc211877d122e2d5429986f10fd10f2669c9014866b02345678ac70d4a1b1415b8731066a2b22179c2b7011a2b3c179869f15921cc401c83f085e7167c565808d159e)))) (q (q (ReplayFast.packedGroup 6 0x2ddc22382ed07561d7c49f8525100a1e143a7849e81bb211c2cb878b0afe1f0c07685410ad210e440a885f01ba364c86287850f2e191422782a3016a14943af893881bb165c3c5857f0f8614fc423865f054203b42b48c350ec61dac47086230c5e0ff4200890b07720a3418082ed095a0044884819910ea244c2e140a580ee10e421b80dd06a20bb442a8c1f18560294008865f0e721d8a42ac29f05323e6403581cf036a18d2052cc1f1856242c00880a507fa3c1c3df435186a21eb442a8939848e1b0415088fb00964854145823490ab1eb421c865f054223ec4669215051a34aa1a8c4390d520d4427ec5e311990d4678c81af0c6a0a8449c40dd90be01dc21c87d710361bd437b8437108e21b41ac8373095a0d0427e80dd0eda192c32686db0db21f9c1a8888510ba1e8c2dd44fd88721f5c40d83830f2e0dcc2568063125a217c3af85d505da151c4648d930f0a0e4c2f7863118c614446f488e10b85037642380dd05da13f40e7873911f513f621c87d7103624fc3c283830f2e0dcc2568063117a205427e878b10aa157c3e185251dc524fe354893e90ab19b43b2c73712dd13f65248fe70a22099c48580a50f7d037621c87d710360e0c3cb8373095a018c437834106b2211c43680dd0bde17cc3e184fd01c6158227ec797108e3d846b381f106020c1436082a110aa1e2a06ec3ad0dea1bdc44c87a301b901de21b88470446264c4f9878d0bc22e443c982ed0f2212b41a083ad00ee07fc80a83850f16145c3cb83050b7e1f0c2bf8c790a8a18c427e8037220a19b203bc793095a1e443c682ed1722178442388630e7e01dc2a2473f8ad215fc2cb87c3085e1e2a03bc7930bc2151c05b807701b21c96181805a80ef12b41ac88470f2e26c4676807713a610f44308525081e2c6c4a987c2886f164c21b822313e617845c885190a8e05d451780aa886f164c61684370432206c2f08544807b1abc43592a904162c2c330873f081e0a44099803d05fd1a36105874880ff0a84392807e820f1abc346846716f62f3c083804b03be08d2104c6af0e6a082414b868f0eca093c3304a438d8221aa507c7c30d2616124cbc6af1a1d263e3cc84ac8d631bb435849598872265c4ac4117822e22ba4b0c2410486013206ec71d0dae119406e88f986a20d2c0a3873a91331ed47a7892d0a5621fc1a6898f06951f7e1a08f5080ef1e5c42389b100ed1ee63ed858c8b071e5c79a88f888cb1c7438f86d50b7205240a38898879f1b5c2c187de86ff224c1bf84b30b690dfe44988951c9a0ac43f34109821203dc4b0410991aa3fc409983d10f720f3c1e1878d0f2a04241bf890125621aa423241099e6a41fa07bc1330e7e042407b49f390be20cc373878091ab0f1451887970f1a23524ecc6450e322eea128c6c1053a078c3b1825103d24a12128c28704a10f163ca83c50f1a3dca1e2c3c50b5b0f0c521855386420a846cc85ad07fd0f163cb83c514a20f1c5078d2d14661a9434f8a3b147a1cc42a943c78fde3e021e2c797078a0f1c7b48a531f02283c52e8a4113b227cc353873f06fe28ca52ec69325823da2529cf6914a2144419f82468e2b24543238057169a1c52507ca51145a0a845298a370f323cfc5078c1f1ed1283e306875f0f2a28fc6968a330f2e252c3f781c701fa3fcc507817d0e1628f42be86450efa245c48e8895166614b468b86790e361132529cd2d146628b43cb875f0a4a15c43be891500ae294c3f78a0f1aa203b42f787eb1fe628f2529c75f0f2a34b451982a10f2e0ef47b48f3f0e6e144458787690d823712528c78d13ed290e1e18e5894731cdc660413b867210040ba813a944f217c3c282b9143b19147a7433d82062c3419e8d8093eb15a473e49d3854a43fa4e3c587006e3e0c008491b93ea0a2442747ff946226c41898a150ffe270c53f47ff936228c41898a1513a60c043ff8a7b0b42271a3ffc9b1139e2a145188313142a274c4078b010d3e15c448d87ff0ebe1e543c68799150e2a345318645054a018c1d180b5104e239c38c89af831200123ffca31062628544e989b1139e2a1440785710d3e2a3c3ff8d351182223c5478b3318ea31ba48dc52510231d7c3ffc791111d001633e89a510f600143ff480f888a284c00f891b14fd1dbe01b903c890b1b44242441586321052166c5870599166e35a859a89e71dbc279461da3e220420d2c51f223506360d2818c8bdb182c62545a98b521872260c5a90bd9054e2d484c0811b054c046415182a20232304c60901191816302808c8c07180c04645db8bb602322ecc5d90119175e2eb808c8bab175404644bb897602323c8c79101191e7e3cf808c8f371e6c046464f854a203a218c699086112163288484819b0ccc066459b865a193a214c59b085102963c680a488df34042374695a24220ca215c32d0d2903ae2cd842a80030004075418d8bea06322c2c525135d0846108881a8607019c181400b8b0a002a09cc52502712846957881a936f45cc40d496182123f4a055c59301552336360929e8653147c194482992c2206a011c023136d202e18888cc81f30c7407c40cb8d76032a013c02710510096012880a82ab00dc0aa41b18b3606c2505c6bb22d5282618c91a6932b1ccc4ca4a07865a412a501c3e71a81272e19389ca93ff17a470045098a1220523adc60f0eb5) (q (ReplayFast.packedGroup 6 0x182437a86f70f6e21b436b824304821e943d18cf702b62c6440a81c91c6e14dc20c8159014226ca0e4c5691e26259a0c2c143095a211c17683ad10be01dc40d86f50dee088c0f680dd068200343db8785003a19144848f4f102e204c3b987a50f46239c49688af110e33dc1a581850dba090c120815b0a9e17fc2738c751a5a014c40a87970392106423c80230a6d072629d840d0045056e2f787b710da1f0c2fd88370ade056429b856b114646bc40a414380ee206c11180dd03da00343db88470a3a1f0c301814303920af413d86bf1b7a44640ad42bd8d82198213dc6030392211c86686c102b509be1c18517230d056e30184ad05da0eb43db866304de06dc46685d717c6170c1f983f50162056c169879684df4ab4035829f23da1d8c146921483931aa46688f19035e4ab44664143801a1edc28e87c30c061db403b881b044603740f68341095a217c4368157036a176c82988db0c6a14643a9858b02861aa46688f19219a05442e1414390be090c42382ed075a1e1400e81f50392170c0a18cbb06a6159c44084450f75072625590cd0dc6199c47981d103910976182878a82b712b40a18f3709de1584440858b10ca2f343c5407781ba07b41a084ad001a1edc423885f00ee1e044c9879104ba147c0ad425d875a09ba0adc773110e1bcc37887a10e9a0f64436825d06a60d2c0ad856f126a1f5212ec7a10e9a0f6412e826f8f1a0bb212ec6d704dd01de3d080dd03da1d341ec8341095a00343db884710be21b4328878d0f220bb428f83ad057a0b443c581b704ba07cc26284d509a64054775832f0f2e01dc36d826f9e9e17e42fb826e80ef0eb428f835106a6052c436827b0faa23cc03b893286a3220444188b311ea14ec05e827a84bb094c12e825712920d2c1e4887f0bde3d32168c4ad108e03743c682ed075a07b43d087910ca21d341a0800d0f6e217c43682d103e6094c12e825712920d2c62188810f2e21944f242d181ba07b42629015071209444a442bd8f1a0bb4385801d0d523d8a13dc86d1b2a1f54325864d0d0224ca137c2410c3224cc3ea41f38a3e0bc42e5814705ae220446583530dba16ea0f6c0dd068212b400687b7108e217c43689f3043220cc40d86ed0dd61e343c882ed107a0eb40f98c43070a17144a485e50bce0b5c0f69007218a24bc33382d10f6a0cbc2f785f3238638945db87c32252124a0f9c4ad108e27cc10c881b0f1a0bb41d6883d001a1edc3c8851f10be20cc37586ed068221b43cb826f10c207cc182878b06a209ec15e81d910323684228c64d00450d46256884701ba086440d878d05da0eb400687b70f22147c419834110be1e1451385ef0be61f0c2c587550fa2157a13dc9970d5e252433187ab03a2231a137cb9d0ab2192c32686db12d107ce1d686eb0dda3674358826f06b21eac2e282d7110223cc49787b50eae17e42fb861904820d4c13d85b103e61b8c32587e685af147c6d088190c9a1b6c36c87e7094109be28f82c3017a076403bcda100ee20620ecc881125e0d4206ec0dd03b226c43cb84ad10c600343db885f04de088c40d888f0ebe147c031886f0dee19441ad8847073621b44be81f101261e1432281f50ab2274c43080c50c462812137c791095a218c0ec879706b626c4423839b068200343db885f10da147c13787850c8a124447186c513a6206468588e710c2031444081f703ea28041a581d104b61b5c16b86f10cae008c274867908a2186216bc7e30f0109be00687b70a3e12b443181d90f2e0d6c4d8884707360d0442f886d0cd61e3417682d71656156440c8d0b125a21844408a010696096c13786f106a10b5e256886303b21e5c1ad884707360d0442f89930db6364c1a581d1256e22020ecc847095a218c1cd8341001a1edc42f886d03b2088c3c0899313e61e343c886f10de60bb428f8819102e220449788af06a20d643d585c512921edc14e81e7189a0b5c4868ca486a30d341a58149028e1b5c12084e90f6a17dc30c41d980a6037203bc64d0d010036006807700a60d42006c85f108e01dc00683510a7e206c37a86f710c619444368797120626c415187c505da1d7c3cc84ad07220e6c031886f0e7e28140e88d930f0a338c0fa86c104a207644c4806b1096055c2c8473f895a21b44308b9d069a0d2c0a386db0486200c3ed88e28cbf105c668462383b22124401453f90c61e342f08b910f260bb43c884ad0e7e151470f8439086f05d44664351801a037610c881b014b1e344cf400d80ee10dc40a885f001a086440d878d0bc240543c882ed087219842a286930ad215fc3e185850d5e1e12006c077001a029403380691ce902960068077014a24f4466400d80ee02946688437102a211c42f85690afe165c3e1878b01ba0d4427a800c86a31e142278cf1117a014c5ab879681b7191422780b4801b1dc4292875f0baa152c05b800d01b61e5a006c30506a221844348b1b18722cbc00683990346302a1a8c2c503a2364c49c40dd8b2e1e2c2bf87c301ba14943af879105da206c27a8373070612b43cb83ad00c631c206ec4f50b2e1e2c2bf87c30fae0dcc1c1881b095a1e5c031830510de22f48848cf105da113c49f8784814b01dc21b8815108e21b421c87d7103602942b4857f0b2e1f0c3c580ed01ba0d641b98383095a0d043cb8063060a21bc45e9109165e) (ReplayFast.packedGroup 6 0x9e28e835f06ba1634013867f103e14ec0c680c6850f206446585b50daa3d3c131c3a103931e4c25641bf84f600fc00681c904461e341768263003a25244c981bf1a323d9c3148269853a1d9a0dfd03d0f0a1edc2ec851f0f021714431801107e220544b38699243a32740e881bf04d2243465842698f0a1e0440a869912920a4c135878d05da17942ec82db0cf201ec49284450abe18a48558767050e09a47f1835906fa21ec3cb84ad074e1b12131c94904c600445bc82930d6a1d8a131cd190c520a7444e41c984f600340e48949057a265c008810b12921e343a58dbd04c61d9c3148d1884c7098c8648666857b00343c682ed007e252442f8083052609843c2801d0c8a0af431486c10ed50af63c6808304c21e1413582ed0bca25242ec85c5207a218c3c984ad0742094c3db851f0f4219443a6886d239a146440a8967057a1ed42fb85f90b3a23f438484c909a638dc29a82b3056222d4226840d00990af63db892f125a22cc59585370f2e02dc02d923e8393003401f82bd0022072444742bd801a00fc13d82bd094e206c431810b05ae130426e888f02660c16767866085af06a40b681a107a21f1417642bd80d20194260875f111d09ee2f085e30bbe233411142618d5224ea0e4c133090500fe24d803f0f6e07247cc829f001a098490185e1044630b440a85d5060a217c51c8511094230d41768e490f0a1a4c27f8ce10f8625b42c24261807e1edc0e485e1044600347cc829f057a39b20e4c03f0f6e0c14006835103920efc73683e907de14445c88767044613ec495827a83930d440d781b5007e1edc1828ceb102a217c0e4878d202a0b643d586bd05da1e4428b83f316f216043b587850ad215fc50742098b0a1f0a0e4c351035e00fc3db830519d6088c0e482090afe157c3188dd10a2211b2104c00d05ae1f0c130885f04460d440d781c90f0a191401f87b7060a0824256800d14720bb420c833a84c3217c1118351035e206c0e487850c8a06d401f87b7060a08242568ceb102a0fcc13086310ed61d9c2bf86930e161f0c0bf88e700c61e5c1c1838112b10d46182863704c3144424d403f860a0034297803f06a21eac40d82610c6e18d418f85170a2215a43cb8e6d07fa0fec14f829906020c8c03580110f1608244c384ad02163b340a881a084c300fc1a887ab04460c1400681af039209841e183bf07de1b0490a433b8df61e5a130c1b50a5e09843188553067509860da851704c10d4601f800d10be17141a885d912920a7c2d8862d0dfe479c0d78b790f0a19143c6870b036e1e2c1768399076e39b459f84ad0b761e5c0f388388b77147c15280c30ab23d3c45785f30a6e27d43e145b186a2252414f85d90a3e00342e2803f060a217c1fe8c6d08020edc7368797064612b428884a10f1618e43c280c30ad219142ac8d1c86a3088c01f800d06a21b045bf44a78bae176c03543518a2218b4736917c82f3129c27f8e5c807f0c140068351007e3f8411181790aa740f419086c11a5a13d4277c04b1a7a01aa01fc00d06a213bc2a985b112760f0401f45b18aa60d44182800d025640f419082a10b2334b402592312429154e36084ef86a20c14111878106ee0e141c483c9095a1e5c28b81af036e076c318878b0d7a15a42c380c316f220543c287fb09cf147c3c843518a5e0c1424d851109ce0d4447f8637044646bc0ed83f30712344c35e908909f6137a273c49b186e1b047f08222894314443998f650ec21aa4111449b85ae0032249ccd108f3126c5854451835e2de220cc01d0f0a003442f8223103630b4031881511ce113c0bf8c170d2607c419082a10fde012c11c43518c6e23fc1f98b68860b003416b82a122c50b5e736855285a315a46a5896c84f709ec73685110c6e0fbc15ec6c1186909ee13d81af22f909ee008851120a60986035829f23cd08263c9800d04461e648cd86c10542366490a41ed85320a2c3b341c98d523c620c2c3b70542479a03bc3b723cd003603b800d0f3d05ee28886050c6d050e325845081bb1f14431400d80ee00343c9881a814314645b4400d81ba1f0c10c85a50d82028400687a100ee050c104882f0022223c0adc6c1054206bc5f18bf4828708642d286c1014201dc0a182a11a5a2f8c90a837304c224e40da929c82871e8444740dd8432169405082ed001a1edc42f87a100ee211c2f980dd02861e14322815b0f2e2ef4447415b8be6172428f82a30f8a321c7a788630f1605661cc87ee82870bb42f987b70b92147c423904f0f2e0a8c643878b028616d436c8f4f07321fbc48241438f6e172437a86f70a3e232c4598da110321934011815a81bb0284176800d0f6e17242d2851f10be211c00e86d30daa413c2da87971de2232a050c79900ef00343db884710be12b41a080dd03da01dc111881b01421d7c49f851f0f0a191440b88610542014c60f879712162f343f7878a8143217c03b881b0dea1bdc1a084ad001a1edc423886d05da0eb405085c905ae1e940ec40a185da01dc40d822303da03741a084ad001a211c42f8143030a1aa478c80a10c96193436d86a91e3218240d786f50dee1edc0ac88810f4622cc0ad80b700461e5c8038661255a0e0c03585db02a205ea0adc7b70cbe14ea050c3ad0ee6221c0ac86d701423d3a0acc3ad0f4a0d2a050c819125e1dcc4438817115e))) (q (ReplayFast.packedGroup 6 0x31e3c6879307aa1444043831b05ee0be4097921522c6086c063412f863614441108217101a031e87486370c6204bc4d14097804e088c3d5800d0f1a04dc06380110e96025c02d85170ece1d84117822117b2066c17b40978f0204dc3c2803f0446009c063800d0f1a1d2c0d488150d320bb400e885f0c8a1e5c0b6879304d212b43c880970f8506a628c86cd0ec105b609b800d04461e34063801105da0074013885f0f021bcc37887ab0f0a00fc43188150d3205b40d4879319d906a6132835906fa01ac0ec827f035205d43c5821d043e3a6a0b6c03f026e088c01387ab0f021e1440a86990f2e00343c680c70e960044176801d10be0d6437986f10c8a218c90a87670a2e0df425681d904fe0a943c58225044e1dbc13687c30f0e4842063c137001a088c3c682ed003a009c3d587810f0a00fc42f808302da031c13dc20700b60c6c28b90ab05ed031e10380c7102a09ec3c682ed0f560d6437986f110c61e4c13fc7970f6e191425682a503b21e2c4dd92470f8507663cb84ad054a0e843db886d1c6621940ec8790818f020c3d5878d0a3242ac13f87670516031a13fc5192156020c3d5878d04fe031e06387910b52161c17f863b02063fb213dc699102a0a5c626416d801a088c3c68781026e1e14013803f0f2209a42d4816d01a61a6440a42698f5615fc126854502ea067433680ab0a321234921419d849a05d42bf856314261c94725416d84461e34176803f10c61e4c25683a10f2204dc00e80270f560d6442f87850c8a1f0c2d485250be6034c0c88815229e36c43c54137801a04dc79a873102d9064e3548c2d1ca240dc6c9826711920da41058d64826f0034013803f0f1a1eac02681370f6e1e4c3c881570326067402d851704ae098e18d826185aa268c31b8f5d0b51095e1658eb6833b04dc3db8791001a00fc01387ab009a1e4c0ab87c30a4a1e341768863095a0e841ac8191185a124a0c8c797054a217c436878113261bc43798190832704dc3db8791001a00fc01387ab009a1e4c0ab87c30a4a1e341768863095a0e8442f835910da254406c80d720f21e5c1c78d93054a094c3c089930de2064640c81d882af15fc2ae85451a3200445bc82611276084c6f5901f068e38bc48d8cec826f139c01387ab001a19ac09b826704ca224462686b5046608d4193804a826f009c01f87ab009a00343c682ed06b21e8443181370a32145c035837d00b6055c25683a103221e5c3a6819319f21dfc79a4193854a2054297886d032506463cb82a50f1a0bb443183a10a2e01ac0ab8519102a14bc3d0874d10da064417d819386020c9c3c58967018638cc738886110d213545ce8bdd069614e412b842305e106463358890826f009c00681370ece1dac5bc86831b5618dc0cf8c30826f009c026800d052e004409b819f033a47ca09bc6370322064c8f940c78c6e18c47f681371f5d013628887330d6a1d82013c0270a220af44a4804d0e6609a2026c2bd0bb217843db851f1292217c02682ed004e144427085c5007e218c0068785003a191406382630be617e43e1827b102a1e4c25683a105ae0d641c582650f2e1dac1528b2b0d26206447388810cf232ac1a584490296258216bc00d004e0af43c2885f0c8a031c02682ed0bb200fc43185c5129217843db801d04c617cc3e1827b0f2612b428f82d704a21e0216bc8150f6e108c34c83d312ce327471b81d1054a44fc3cb42638c8a094c43681c90a3e0e843da892d11260ca41bf40c790be1e14322804d05da007415e85d90bc21edc4a48253004e171401f88630bde182c06387810de20b5c49682630f690b5e28f886d06fe072215ec04d02d90a4e2f9916e850f386c3c5427b810a20d408183f0809b009c288878d0e6e417c1114027807e009c310804d0bc23e644478fdb039d07ce35487891b2506fe306888e809b009c31085ef0b8a00fc431885f10da1edc02686030c1a00dc307851f05da05b44a4825305261d9c3b5870b16f21e1432286c10f021bc40df416d807e223a026c027001a05b4026878d039e1cc411182131f0d013642f800d007e218c01385ef03e605b43db87c30a3a18842e2886d05da16a40be819f057a252406382530f02264c37882870f2612b41d082a505660ac41bf8797117a24b493687b511461c2c38f871d0ec201343598dfb102905b601386210b8a00fc431816d03e71d7c2ec81f305d905b642f87850c8a1edc3e1851d0bde00fc431886d02da0bb42d4801d1ece1d84349825f102a1afc11187810de21bcc0dfc793095a0e841bf8f4c82db217c32287b70a3a17bc436878d0f32073c111881b095a1ce437b86f51b7a0dfc40a88bd0ad63062013c02702da1b044c5416d84f606fc01380c705ae0bb40068799007e1d7c19d81330f7e1ce400884ad0f6e1f0c2e2886300d605b47e1878b083a0d76029879686a326743f8433b80d2019426042d784f606fc01380c7057b206c01f80dc83e71f1440d40c78ca21edc3e1851d0b8a00fc431874d10be21b43d0878d0bb225243c982ed04a612b42f983a100a61e5c1ad82a503e60a1c19486db119e221c1a5402784f61edc0df87c30a3a171401f886310be21b4111878113261e342ec86f10de60bb42f982870f2612b41d0837f054a0acc158892d0f6a1b5c38f871d08ca232c46788b3110e009c1a783cf0af1) (q (ReplayFast.packedGroup 6 0x2494437886d1156465c0a4823d057a1b9439181530c3e100c412849f01ea3d820d5c52d02962162067c58b0fde2344150872f0e5a1dfc30783bb035615948c390711192006c3ac82328033162c3f781b704120a8436088fb019e053461a872f0efe00dc0d585650276006423640cf8d82033a104c6b505421fbc6838c3516f21dfc307903a82ef06dc10d82090fdd03ce4d882cb01e608a208bc75f009206dc2d08d3f05ee045c73281770982184c2898f7485ef16840db8d3f05ee032217cc12908510bde0bb82278b1e012478f822685e3086c7f084ed0a260e22165c2cb05df1e3c14542d78b2e4622165c22f13220032163cd17057a191c34242bd9a2e19ec33c81f708990a562c58264851708bc006428783be0814119426d8b1600dc136427f8bde17cc3e1858b04db085c46240cfa06e21ac067829484d31ad461a4141836e16840a04087819602140434265806e4b6a079c0f318a1046e2f08597023508be09f830711aa291c11787c7254d09760e48112845f08a44d88301054246dc09f830711aa291c11489b1078e06dc104913c845304fc7c0825d0f2d05060248d3f1a9e1954894845b13ad044e2c78049044e08a40a08011022605d497642298202089e2c78d4e844b1d04872422180921b1c4f4421f88d20cdc92781f105de159a0e4c0490d8e14342d08d3f136a34c20dfc399075a0fdc1b984ac827f26c44238f81039204fc52d82a10d8206fc18b8a60832f0a846838c35032d06fe42381bf0f5a04fc52d89b10542211c5168f810602202c0db8209236d04fe423813f0b46211a10ec6f91ce9085e2c58e808393211c7c089b10392085c10dd1b90536243a10bd047108e3e0418081c911a226c20e4c847145a3e044d8817f14b6202c0db81c90b8206fc104c38906ee3f8428b90b1215632441e441c993623a5c288833e838f2de461141bf8f82297a0bfc8470f9a1f1c52f878d14c104fe3c687c70b81045e09f8dad0c69044e4e8822881e7102436682a10516044c39980ca810f1b3415080870a1e3ac408940978f860c4c50d403d8f3229da013cc0115ed0036006802713e6086440d80970f6e045c0798087007903ce0bf8d9101e505fe3c682ed0bc220cc2bf8545087240540e341179b2220543c8878d05da217c2f088330f0a1a7407085450872086a070c5690afe082204bc85f004e20cc37586ed13e6086440d800d10da025c3e180e10f0a1e3417687930f2212b44cf875502fe17cc38686450a3a0a948ee88191e9e1154465873b0b96051c72640f396161abc94440e1804e27cc07086af0cc103860138097001a27cc10c881b01c211e43c686ad1abe2e643318417086a11143c8878d05da1f0c29785f3133e39b480a85c512921c3c8f681b71145038601389f3001a021c01e80270432206c0e4885f0f0a009c08b82ed107a025c070850d09c21f0c10c881b01e6191441986eb0dda1e440df82170f2d076634086b0837f0bb42f9851d10da0a942ac8f4f115e267c39d84ed0b960a1a079c02701c2086440d89f301e6252208bc02704321e3440d40e1801a009c4f98219010e20cc40d8097007a0382085c5cb028e045c29a403d807a1abc34640e18f8620542b5885f0f0a1e341768d4511da210c02e8790812f14bc01389f30432206c006885f0216182c0df8b0b14261e2c04b87930abe159c3c6874303b2433433381df03d203844a484b9043740544cf41d990be009c41986eb0dda086440d82ed0e86140c28586290f5640541ac805b03b2218a10bcc43133d071e3e588628383171476a85d8837f20cc222846908ba1e143c688150d3a267c3c98791095a147c8ee817f8f2e04de2d98838812f161c04b410b8216009c0068219103620cc3c682ed0f96218c1908d9924560be2085c027001a086440d878d1cda267a04bc6c710d6158c68680e0804f003401f8027026e025c0bf81bf0382085c2c3821d0266071c085821b0acd0876288873720bd086e099866d0609085e68c8fa7038e144409941dba07a30b42bf8e951a3237442af8f8908da144431941c1826e003401f8027012e04bc44741bf825e06fa0bfc1370f86217c006803f004e025c097881b0f0a1914431817f03b612b41b080dd05da1d7c29282510d82014c33086630f2e105c0e882a50ab222bc43082c7058202dc187878b01123f5c40a87b70ad607020edc12f03b505fe097817f095a076e3cc888e82ff04bc1a18053072104be42f87850c8a218c3c687ab0f260bb4256801d0f220e84097817f0f6e147c0ed87c30be61ed47a7892f054a07f43cb82931f4220520edc79110be1e1432287ab0f261e34176801d025e05fc3db851f095a0d64431903d0f1606440ed86370a2e016c3cb82a51d1d076e3c6862f1fda076c7b3810b1d9e1d820c8d03d1a323fb431a417f8f1a0bb44318793095a0e843c28c2d02fe15fc0ce903d1ba240720bfc8150f8617cc3da892f03fa23a402e817f12da1a4c374412f8f1a0bb44318793095a0e843c887850c8a17bc3da892f125a07f4474812f185a20540b687c302fe01743498569093a25b20b6c60b04d104be3c88793095a1244152835c812f003401f8027026e088c04b80c70f2e14443c682ed003a1eac1ac885f0f021bcc37887850c8a218c43687930f2212b41d082a50322226428f85250bde1edc3e1857f0c61) (ReplayFast.packedGroup 6 0xa3c56f8d930d52334402981d1105e105c523894318660d6c12781f2851f0aac185863f112a0084685891701c607c41458aa30d66118459b860f20e50a2e2bb89c4849f15a44b38e1104ca093c5d04285803e2852131c63f235506765aa88df0032280c5268a55149e296451684230c7e1a9428f85770a72197415d8cee82eb1e3c4cf800102ea1e4c6dc819d04c6064c55a8dbb158a29845788a7915d215b432282ab1d16225451589170d821df434f85090a3236f402485a102f1098e0298018833b267c0ba87931b7200046c986a919a2074420b8791013206740ed87c9156a36ec5308af114f20aac0298a4706b630cc0f9ce8510c221a45ce881717ba0d2c326864b0a6a08fc2e3802283b715a4451808f0a3236f40f98b791292189a0cecbc9003105d6000817511d61e4c0c98a8f156a2b7c6dd8ac514c229e4574856d06160aac63b4175933e05d428c80010d661e4c6dc8193151e2ad456f8dbb158a29845788a790c7e15b418582ab1d1628ac2d08049003e12a4222845b225e2e9473341938f9202620c8caad0c7e2aa20bac7910f26026428487c905f60c2c530416d949a1a9452a41578b0e1ab42308e10825f218c18789c30f15049e301855e81af237c5aa8895237e2d2a069c0230ba236da02dc51f005501363048010803b147c2128e1280031e3c00e878d0002267c3c9851900b617842c980d31af637f431d80d7024e2e4464a8b8f16dd00763c6899f0a12178400e8b91009a14fc4238193025d01362f0899f0f222e443c98001009a28c43ff8a8714c602641528193150a1a7c3228b0f02ae29fa026c001133e1e4c5c88ced0f221f244ed8af1020a0134574869f0c8a2c3c56284370499055e0b681da809b267c3c987c914f200045238b911b261aa40c981d120f21ba4619824d17da0b2a00ec00d003a23ac000899f0f2617842848617009a28c43ff8a63054a2e443c88099161e29fc2bf816d03210136284801d0c2e23ac000899f0f2617843e48a4713b629e4082835b172233b43c88b0f158a09342bf80b702ea1514161843d081e218404a8b3b033a2c6c0718c6914c100760068001133e1e4c2f08509172201343c8801d139e28c45418a8714c60264352863f054a055c131401d933e1e445c8804d0bc200043c985090f92276c56f8af1020a1a9431f8b0f158a15fc0ab801d19060992131cb0f14fd01d630f807525420b1a12bc2a70d6d08ae0a4839e838b1e5400641b9854a1f6c3f3885b17fe16320d6ca7325162baa0d4c4450b4d034e3c885970bc2034c28c863b035a16a428081a8832b28fc5198a37147a14942f98eca80b717842c9805a831b1a942fe416f8ffe0c5471a40a586221ffa02dc519032a18ec0b78546803b1784000824d0afe0c0c00e87ab02ea23240ca88a71b261444445401d8afe17842a28347081e31e2000c78d014a0c1414582850f1e267c28487911722016c181800110be0bb43c0801d0f0a1a64070401d814a0c14142899f1722016c000801d0516145c17b87910bc20632000c99f014a0c145c8805b0a2e131417b828b12da0e341ac87910f26142414285e10f1e08ac0008a83151e29fc54386a50b0a2a1412b818d809a098a000c99f0e9a0b6c33787c915be28ac53c8af1158a1a943be863f0a4a245c48a8921161e190c43f88f100ae1fcc0c68001073a071416f400195e228ac0dc86370bde34cc4de8dfb0896000424a834e8373068c0dc83e31b560a3c3b3876b0d063d9a052c0a50b2617844ae8519134d0c163c682850f1e08ac4cf850912ba1e4c3c882f7013225b417d8304850b17841428542860b211c176878b095a10bc3e142fb8f922b7c53c8af114c22b14352863f05562c3a17bc95d0afe1c945c842ef8de613a216fc2b306922cf425984b10ce10b5622585f11a650b3e56c8a7315d6289452d8abf055618fc2df42cb951e28ac5308a7918d62b12142c05b06f610e44a3854a84c30f7c035422b850a0c043c78b9100b617a413082d50a9613643c6899f04f6095c063874b0ec208ac3b34261814a2e4416780d900b617a4408828506021e3428b8303134615fc2a0863704c213e426f401d8bc207741ef857f0f862054145878b0f1e264c3c0878d133e0bb43c88257003a17cc29287850d3236c2145c5e1212e110c2cb81dd07be016a101c20308750a164ae8394847b0074878878484671f043be8a45062628a2117c1b70b2e2072016ca2304e60c4c0164229810a266a0d5c8470fbe12b20a7c5d7094e0e0c14f814f080104fe11882330d9a012a00cc019045e03ce3cd800c803308bc00c82ef103500661178019095a0b2c11489b1060223441aa87ee803308bc00c87c3136208a409f8797059603cc2e085f30a4a018c45e88e7125a0eb43da870b18a2308c68388fb102a1e1434989dd089e18f433e82df0ab503ce1508c1f12161fba00cc9b1059608bc00c8795007d006607989b105960a8409f822f04520c042e0828b0f1e206c104878511a21fbc1ac801913ba033c3b385170a220dcc3cd8073902a1a6431e8797095a018c473892510de0e642a782a310da04540d5823d1102221440c885d0e02147c3db828500e61c8c15e42858a56153c08a82f705f605f42fc8011050a1b942558e090b7217146bd42fb893e187c7b0882501e90bde0a48588847b1e5c256806311ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba4013909b1545076e01780010bc2076c126821304570624115824f8afe15143298b8d0c6218ec30581b70cda229a109c5e10002084c115c9ff2029084e00085ed1cda15fc68c8011042640e4265824d0ca6392c17f41db84561e3c0ed88eb005e1e443c98af712ee2b645758a73157e2b8c29280de83b7076c115c7c7200a33720edc1890f221e3c3c98af715b22bac5398abf148218fc15285f30aaa038c000901b005d04f657b8aeb157e2a742c28ae2805f1784000802f0afe151480b802f0f1e062409e87c7201904f62f087931e7e006412680b7027a1c9c3be891703872e8c6ac8694827b17842bf8545000204f40db863b20ce42bc24484991c2104f652085e10f263cfc00c824d016e04f43078f9b172625cc3be87ab122e0d64596413d8bda15fc66b89848237310c000402f8f221e4c017813d1b2217ac08d80191e7e076c3e38a61158a291c5158ae9154605fe29280ed111104f601787910f1e1e4c39388eb0312006479f877d122e22542928ac50f8e2afa081ca5b195e040a017c7910f1e1e4c0e18d910bd6006479f811b03b604e409e802f0a4a1f1c562402f803205fc3e38983158a291c5518a2b0d4e03b43be8b0f122e2454325864d1636015c13a90b7005e1a1405c900e83b72bdc52d8a73157e28941d689068237046c00041c38f221e4c3c78189038604f409c80190f8e2b1456f8a470a4a18fc350855916cd070e79f801915ee2b645758a5b14e62afc520863f075a17cc292929b0ab2342c7a78445122a07c438592b90ef906261168000827b1f1c57841398f8e29e2081caf714b629cc1d682ce819b0e6c151851f174621fc4498d7f0fc22254500834b0d0a09543708241005e1f4a054d13915c501863c7800c8043191401040018f1a0002020caeb14b618fc8d0402589d60182010c917112a2474599891509e63b243f088c280031e3c006878f0042267c0008025156a0104054856d0aee15ec09c8ac51546040c51540a98002009455a899f00821e4428f879314f22bc454780210152276c0828a4706b6033457486451212205c4e9891710c202dc3be86c110d630cc913869f03a20c9c55186690a3236f421685a1009204f40bc40cd804a267c020879314f22a3c0548a4706b604144ed8001156a1e4428f80210d52334420b8e850186456c51540a9933e014c020c02515e2000455a8a8f00422b7c31f804115d202a42b4856d0af62b14515879314f2070c4ed8105148e0d6c06680c7974614c444a40a9804a2b7c0208ae90d2e2bc431f8001156a2a3c010899f0e9a1e4c0ed87910a3e031c900831514560fb407c8ac5154608ac227889b117a239c05480b5104e26945be8189070d031e0008025156a2bc456f804115d21e4c0ed863f122e08ac4cf851900421b346268a2f0ec20a0c4a480c70e9508ae0008ab50f22147c56f8ae90d2e008437e831b097d076e53c86970c7e260c4ed8105148e480448b8ba3112a14cc0bac6f10de636743a984e8808300940108041133d05c605b81c0827315b42bb8ac507ce2a8a012c021133e000401281390f9229f40b889f10aee15ec53d8a150207146435f8dbd02061dac7b38835134105c63e4899f004a1e4c3c8800114fa147c0108139150a2a1c3228053252624543ff877d0d3e29ec626829d052e14646de89490e961eac2808171192904e63c980011b26334402981d1139a105c3c8816f02721f2453e8a8714c628c428f82a502ea29fc3ad8a1523aa030c71541759462334420b81d10be605d445e8d35088a2c2a0bac51f16aa2e8c4498b2b0a7222c41948363028504e62b48d1903b50096010899f000205d447587910f261f2453e8a8715062a14531851f0d2e009451887ff25262cac48a88e70efa31d42bd880f142900960008a7d004a15a44f8857b03862852012c2b5150a2a1c38b800114fa147c541895711d6037c53f8025027214642c38d19038608ac46c4139950a2a0c90083010d2e2a1c0008a7d11d629ec2118119097e1ea447380c706de09ec91540258d2e1c5c28f8957122e247448a824f11be2d5444a8b330c8617bc37882b318ea40f42228a150abe161c3798a7b00a22d2c2e5802481bf1a5c38b85f302721154229824f24020c041d280e31e4e15540fe82b1056624bc06f424f922e2454478889516da190c3da83af07620b7a115d0ab1fc5070e427831d0679028e38b86970a3e1df448b891d16aa23c444a853316661bcc0f9822b05522634051885703862cf2115c1f3003a0bba0f9c51f0b9648220c9c08f155a2aa45558aa515221a5c2c241758042267c00087930f22064c1f381750f9229f45438a831462298c3ff8a7b0c7e0a944694193933e1e443c9800102ea1f2453e8a87150628c453187ff14fe27c428f863f25260a942f9891518e64a6c14580c3088a0a1453d4175933e3724010416f860205bc7e680ff139900863c7800d0f1e0082066c917019900860ba854f133e00043c98db903e61e440c98a8f156a29845788a7915d20c2c28f82ab0c8a242440b87731a16008448b8861110e07d4066865100a6291c1ad8c33045638cc4e9834b1bfe08fc19a8822819b000455a899f15be0a2c9008aa30ad215ec28c86cd1456007c0248459019a12a42208ba5168d07ce3c98db902ea267c000879103262a3c55a8a6115e229e428f830b0556) (q (ReplayFast.packedGroup 6 0xbe05b8a06804f074c65c4021800200842b4802715ee00bc3c78793006a1e445788ab50a3e15ec2b6857714562b1455181b701aa09c40828ae90d363c44222855f0c160ce4059402f8f1e4034013c0210ad200040178035004e029c0578323067a3782089caaf0aee2a72059c6c7022500d609a8000805f1e3c0138035005d02be3e389fa814f02bc010402f804215a4017811b014e40f44b340a78236000419080a70c6217940598f831cd9046e0008d99006d029e00083210a1a144c08d40358042009c0c485e10ad2000401a80a7026e093468c824f1aae36640084137804200d428a411b9cda02ca053c0010426282c4b640358bc200040db82d72029009e01080270f8e000455789fb0aee00d2013c0a70bc20934013822b0001029e01080a7015f1f1c11d40a78bc21f1c010856900023a0c55f81b70ae218ec54e85132029009e01087c7004d00be000808f05e2228a013c02704762abc4fd857702522a72013ca5b004e00642b480010bc21e4c53985451c3e02dc01780a710de28340f88b7b153a2e342be92bf0c75029e52d8a410546070a017c56900023a0c5c881b720ce0e22013c001070a08b410d896a8043000401780210f1e1e4c3c8811b015e2ad457b8af114f22ba4013851f0d3619140ab8137148e04142ac8895122a239c3be804106262b14515861b014e2a8a0abc6450d3629841558895122e085c00c877c815f008408d802f02ae04dc3c787910f26076c3e380011b320c848808aaf15d62b8c52080af0a3e191441d889517ba210c49681ad157e1dbc0b88a250186274c0e08d58835b17cc7938f210f69055e010878f02361e443c9802f035a147c0ab821700323cfc0ed87c72202296c5758ae301520eb4322886f122e0ba47a7877d01c617bc62c8712842f1ae400041db8f8e29ca0abc791005e1e3c3c9811b035a147c88087c714b62afc5758ae314e60aac1d685f31439046e0008021233600843c9811b03b60414523821f0f2200bc55a8a790f1e2bc457b8a6102ae006455186a719de1df4325864d122e2d540f98ab513061abc82881d90506027410b8a2a85070aac28f814b01ca02ec056421f800200848cd811b158a0004010879314f21e3c5788af7005e2ad44c1879114c2076c00c8a4703fa1df43538aa30316050619c814083fb0aac28f8917123e2d5461287e103e607640778e1883b7413c010411b800200848cd811b000200843c887930f1e00bc0ab81db0f8e0ad400c8c8512ee2abc52d8aeb14e6147c141869320a207f40b480b7018628942c582171f263f420fec3ad0cd62c6c2ac8a0d043e192c32681f103fa2e62141caaf153a2bac4bb866b0efa33bc48a864b0c9a2c6c50681f10d5e004c82881fd8e92119c04e826b03f5076e01087c703b5046e00080212336046a09bc1370001046e01780210f1e1e440d682630f261f1c4bb8a5b157e2bac53981db075a17cc183811b0efa1a4c0fe892f0f6a1c2c3438689088a07c469a8c9b24b107f643881fd141a2dd469a411b860e17cc1d682a3122e24545aa887f11261f846128b6d1636015c0f983290f6a391408d88070e3a0d8c43941dba09e29020d6c7c7155d00863c78020827b225c3d54041862605945154021a01a0a0c3e38041004200bc0008aaf15d618fc09e8a4102e2139c0d64171862628940b2c1b720ca1dba09ec0010f222d6418c851f016e02bc40b88af0382310a020c041201904e60b285d080831f1c09e88eb0e4e00bc0008aaf15b2296c5718aeb0082006452082a309ce04e2020ca5b005e2abc00083850f221e4c28f8a730082245c900832d061a046451280d5153904f63e38021005e00044bb8aaf15b2296c575813d0032290415181390a3e14843018b1912e62a743be8423122e2d545d185330de21bcc3a987e900460f940b2869482732b6431f8139051d04f631f802f155e00041c287910a3e1e4c53982ab102e22bc19682d302e2310a010c78f0041040e13d865c80430084806403585e22a72010c021006a00bc3c882630f261f1c475897715b22afc5718aeb01be29ca010c0350e4e00bc01080190205008601a8727005e00043c880210f8e296c09e830d01aa2892010c7270efa245c46f80030f8e245402b891d166644045578a5b213a2afc571910315d603545128ccb004100d601a878f201906b60008aaf14822bac31f828f02720c8405740358f1e0a0c0ed8035005e1f1c3c98aaf213a290457581ad062618fc46e88af144a0b1c4b98a9d08460afa163c2f10001076e141802f006a1f1c557909d1482076c000863f051e25c409c428f92e62a743be8423050b035c48b42838f8e2b6213dc65b189e1eaa131c51f1a75076e3c78aea827318fc63980b701861294512411b81de3c9a081c77d122e3de43e38ad915d6296c84e8262806b000401a8a0b006a00043c7802f01aa046c2ec8793020604e40ed8af114c236ec56f8d2305561a847b541db8f8e040a01ac0010f1e0e1401780350632076c3e3900883b725cc5578ad915d642746048a9c806b00043c78385005e046c2e285d90f26076c3e38ab515e229e45308dbb15be1bf431f803483b725cc5578ad915d642740818a9d0c7e0cbc08c402f800217840ed8d91005e15fc32982d91ce900be00081db0bd6364401787910f1e1e4c8cd9287027a1f1c66e8105158a) (ReplayFast.packedGroup 6 0x2b7409ec7c115bd040e06f897b02050476628888e8237000452281198f82291a081c001005a40c400c85a50002297c56e9273145243b4151800281bf404c06dc001111d029e39489ab1029025e0008222811737642534071809600e615086b517b500d60008980805b00048b640218c7e1df448b8ba30a6605d459540038af6030c6394001804200043c6803880030084001802d006a0004038878d158900060008d2d0d86012c04b4071806a00840008d2d005a1e443c7878d00320bb456f8a6115e22a8c52382a3031900d601080011a5a00b4001832102361e343c78ae911d60bb45628adf15461a5c2b887910a4a00d40c4808b156900d60018ac50a4a008408d8ae9089e0bb42b88af1014e0b6c0828a4712122c3c1d1803501b6239c189871900c317d400240358042029c292811b15d2000415081050aaa209c071844f199e040c551402d8f2600b401080011a5a1eb406f804b012e0064001896d0f1e018479f807112c62ae455e8a691b4a28dc5498a1b0d4a1df448b8ba3112a1bcc61e879104c600d45c8409780020e145cf86fb08ea06bc855895480e31e442f985250f1e00840008d2d00061eb401680df12da01841508f3f02321ad40388827012e11140f8868f20e61c2c0d78f4f117e0e6428b838907f901c679f801900e242fc5364071823a18fc52a8071143d047652c80711445025e79f80190a4a25b402d8895012e3af208cc8eb23fa2e1a06fc1770001025e4378917141a05b43be402d80c2000401082a100060c8404b80a70f1e046c4758d2d2522023c3c88263032600b456a8abb14de2a642f9808b032a04f415282b90239022e08c8000805b025c030878f0042046c00180011a5a1e440c98263011e4a4447583210f5a037c84982b90e2e022c08c802c81bf025c030878f0042046c00180011a5a1e440c98263011e4a4447580a70642037c4b18ab9157a29a45498171146e04661c2811882e315640ed87fb11ba36d206fc09700c21e3c010811b0006000469687910326098c047929111d6029c12f8a9b14ca2a5c4ad80de827b064c13188eb05420654152811d02b23d3a08dd0130001040e3669214814f00041908377076e223204bc0010642018401082a100061e3c3c98791202623ac69685e103fe4a4416c8189032a025c55d8a6f153228841528313161d025e101929111d61eb40ca81ef027e07c404b91f50e2e468c04580a7054a2c3a04bc96d034e23b45998843123a24c43be81ad012d01c61d68b5e80b717cc2aa400380421e3402d800300730004360878f11f600e40b8405b80020e1419682e30f5500d6000835907120b0426281d30f71000e0388001004234b401a80030bc215fc12682d90a8a016c08d8bc70b01016e63c82290cd900d600081b70672162c7758308800700840008d2d00e21e344b3800300c2291c56f8ab514562ba402d8313018648042ec8917174604f2001c7910382046c000832100e20084696878f001a4a44475804b12ce0a840018a351a062aa45568aab006a299c90082a5122e247446f8ba3166631d44c6844503e2157c118862b03a2040a001c00105420c840068d2d12ce047400083210f26147c696800d252223ac02582a10006029c4f582a505660ac451d894b146628f421186f10de6070c47388df16aa22842e585348387147c63a898d089207c4340823109d207442e58c9c8007147c00083211a5a003494888eb0efa245c48e891511be2ccc00181c315aa2b5c51d898d0ab207c47dc8a6c838700343be891d1666245c46f851f000234b4150802d0386076e3be89150a3e1564051879314dd00b651f802d1535047628f929111d6259c44a88171136239c48b88dd115e1df400180a7023a2b5450f8a3b20d62a5a08ec74d023a070e5198a3d169626340e881f1027d04764b3801d0de607cc189856f142e047427140a7814e28fa0e0c07100420004696878f001a4a4447589670f2200643be8917122a237c5b68b1b0006070400c87ad1a062ab45948a4f155628645338f3f1afe0b9c12486c88383147c44a87931e7d05c600082a1242a2dfc14685170712443480a405b948e2a8c55a86fd1456016c57440b9835e0f041ff40718042000403885e10b3d01c601081c100020a8435a8d2d017200643c7878d00c2259c0388ab512be28d46818aa9155a28645948a91149e0a8c533863f0d4a1df448b891511be2e8c5b68b1b0de630f474c8d67141a038c0f8807f03a2197438887b504f617bc45f86290ac101c601080011a5a07044b382a10d6a02e400c878d00e22b7c52a8a1f14761e4c536802102e2320c01b40b38d6a1dcc6858853016505c600080210d6a320c4178011035e05c2038c0610042070400082a10d6a34b405c878f00e21e420e0c209000101c64b38070833b0ee41fe417181860004696815703820f220abc6b5115e22e458d8853141a02ce71e81f1016504de28f877d180e245c2e585c7174638f44f2813584b2123a038c0190a3e04d409b8157146601c452682a318e5055e28f80190d4a0a2c211891711be2d540ce87e10de22dc429a8b350b96228209bca59147e2cd454d41359b8a18fc54d86a5005b108c01640b98642272c0258bd48167074403f40218f1e00343c68020815b2e8c29480b91cd60d1405640af862638fa053c313144500d650c83131469))) (q (ReplayFast.packedGroup 6 0xe641ac80c710de037405b82c310c2205c377851f0f36217a06ecfd11b12038c174884681af0a9415184ad1042211a065cd2d10c502f60018781005a1e1431e87b70f2e040c40a890d0d3203740e280bd00322e9c28e851f0f86180c81e878b061e218c062c79b007d02f600087850d3218f440d886d0e9a0bb405e80c501ae074c07a81d5019503d61b685cf1d7d035e4338b4a818b00043a6886d10360bb405e851f0a3a1f0c30185210a461a64061878b0f0e360442380c3018a1c0c380856f0046208c29981f510de1ef4173818701e902f634c863d01ae487402c88171c72226c47385cd11ba1c0c05e89251696074c00240dd823a0374176411d80021a6431e87b70ee2035c473892511360a8c42382a5095a206c3a6811d17a600340e887c510c60edc3f780a6823b000415482a70ee21a6431e87b7103621b406282bb193a173438180048207000c0e280a281bb0a944c740cb8ea60ab2051c0011a5a223a02cc36d0b9e031473840458a223a5a002c05909d222b434085070836112423e40038002000c559800512ca2ad2002c00102e1000e00080030f2a146c01680030f2a235402285a500024a44475875f0a3e2a848778ae715de15dc59a802b01ae297c51488bd11ce47c488789d9158646442fa80050fd5011600187950b4a000428c80030ebe147c46a802d15ce1a5c022860d0b0e46b431c85c502e6301c2608a2909ba012421940458002000c0228795005a23ac3af851f11aa279c3be806d922a156401e40458002028a001c00102da000408d802d00064a44036804501be18f444787c115461bf42bb80cb122e48040208018819715dc46f8b5501ae1c045a585210e061e8c0e980230a790116000929115fa2a848778577111e01143be82330602006404dc1b71d3a1dba022c00115ce18f42bb897f122e247446f8ba301ae20fc914851f0a4614840e981d50c061a043fb809b145201148c38505090d026e000851f12fe030c1d98cf509aa04e2036d291011e01b406f863d0f822b146dd8aa30dfa113c7a4802b01ae22f4473891723162e247e789ae80db000457e90ed154243bc5738ac30c7a035c45e88e718321ebc8784003800601b4000888f0672026a036c11b00060374016806d01961a5c06fc7c115d1037605291af003e10244cc87ee819700043e0898315d22b146dd856d2402245c5aa8533111e00cc2e2870307b501b6000806d014734b44df406d800200b4573863d0d2e2b0c87689e715fa000c08d9201122e24742998895166646cc03680a302fa1cbc08e40a3854606a400f406d800206f4010c445003d000e239811b005a000c00085870a32008457e8ae914560c4c2bd80c32402245c48f8b5518723c0c30181950c72038c0d1811e80431f04000858714522b9c189857b0d2e223c01080470b8a01b460340478b0e14648d6863b05ba00da010c00115ce480448e8b330c7a1a5c4bf81bd15de111401080a3024d000e00088a3008e2bf45748a2b1b761a5c31e83130186301c00192010b9e0aa448b87a71e8a2e8c3ec82c8808f1f0400088a312fe28a48768ae715860c4c06186970c7a48040018b27122e245448f82a705522d5402b8c39223e332c20f82570d9e21043fc87c9008e057c09240a785420c8405c813f0e5e081c416876680db147c3cd402d805a071401680df00da0674006406d805a01b400687b70f8615ac053406d800200b4176881b01be040c0658815121a2f8400c884701ba000435a879705461ca440d81b705420ce43f78247249630d40df8769077201b428284ad0086018c437889b05ce11fc0f884450d15043628e8ed7196a38da081c00d005b000406f802d0ebe23543ca87990e62064c15b810315222aa4559819114ce1a941528063161e21bc55291f10c1a162c07e8a4f0ac20e641e54103805a0adc46a81930f321e543af851f12ca000456e927314ee2a842ac8915051500b6000810d0002037c0168577020604a455087c11545040e000802d0ada279c3e08ac4805b00b406f8103033b1ca435a873d18fa09b2081c103027a0674081811b032600b43e089fd158a1bf43d19082833b0b8401641038002046c0c9802d15862b748768be114be0a8c0658aa121de1a941459083122e2d545d18e79112a14e432084d5232a008a065c0cb01bd00b600080df005a15dc08181291fb9040e000856d25863f044f3402d805a037c08185a50002162c56e92730d6a272c09484f714be2a845e78b35032b180c2b0419383120292081c5a5000200b406f927321da000408189bf0313404c00c410380022b7406590ef15421a94142828a8197000400f845f0196223a06fc0df0f2a003406f818d0f2a0624081418d9146250c4b341898ebe1e643ca88d50a3e16940008add24e628a453b831301860a9463940df8002037c40d82ed03121ca43e28c2310c5062600680df8002037c0864103800240c206fc97b0002146c08d81030032037c2d2800112fe297c577927314520a8c06180030a3e180c58c8aa10516245c5aa8ba30de21bcc664813913c905de3018b188207000406f83e712ce046c0868be100020f9c28d85a5000225fc5778a2915420c4c06186a50516008448b8a7716aa06943cf40df8002037c081881b0f2e1edc3c582ed0f86211c46b886318ba00320bac375033905c63e08ab282db) (q (ReplayFast.packedGroup 6 0x4003802708ad00a600082a50079009e00387950b4a00040138007000600d446a83cd0d2e2a34014860d0afe2fc43cc855f01c629dc22282a506b6011443788e7126e21f452f81f11a3226ec1f88330808b15fc5d182c3016e3a542a483690bbe103c14e8c4d087900a6000863d0ebe2b0c292806d240215a42b88575154228a428c86cd009233640bc8769039e0a7484c4027800e1e542d28001000e000c01a88d5079a18f434b8d2d1542009c900906b0ad2027c5148ac3036e1fbc30680450c71009e0008d2d15421e54577897f0ebe247448a806d16662c6c3b885250a5a14ac4ec8ac317e21e6409580e314ee297c761878305d5001e00088f70002223c014879b0206291c4c180df0c7a00a436882a1000e000c013886f122e48042b4805b158a34b4551906b1456180412381b7045e1fbc01c8a611e7e0d641cc8a791d860b9c07181f51fa204ec05b806b0586094c4308b9d102e1c0429581b8804f260c34b8ba300c629e401c8a2b023e2b142bf8d2d154641ac380857d123a245441f80a70e06009a053ca2b1a6e02fc15181d1014e2982013c63d0e9a16340138e79112a0aa412b8005083611242578808823f15d408f9200804f1dc4013411f922a015c48e8b330c7a1a5c15085250aea205c73c8b8904020a8c53085a70642113c05c8aa30e5e3142081c7c1000d03d62b8805c81bf001c01a80de804f009c3ed40eb8afe3664081405b8ae2016a01cc247045e0dca014c5a5000f000401a8003148a2b9c57e88f7111e00a401c857f1a5a2a8400388e711de2ccc5d18877123a41ac5148601048e1fbc52f835907320a8c76182c301c602dc7e840078002000c01a80390f362b9c31e8697000e1c8c4d2807b088a07dc08e8a5e800f000400180391a5a2a8401a8ae70d2e18f449286d10f8e291408f887f01ea24bc43887ed01d641ac03d8a29000e1804123822f0fde297c1ac837307323b0c53b818319ed047e000857f0c7a25fc437891720d628a43008247045e1fbc52f835906e60e641518ec314ee0b9c07181f51fa202dc1618861173a047c40b40f58002000c01c8d2d154200d457386970c7a249436887c7148a25fc5d1887f01ea03ac43b892120d628a43008247045e297c1ac837305460b0453b889503a6047e3518cf681eb1a5c03d81f101ea001a075c0011746000c01c8d2d154200d457386970c7a24942bf86d10f8e291438587b1023e21f40f8800700f2297c1518e991d8628a407182471a523f4203cc0031a5a0a841908601023a04fc03c8922800f187c0758851000e35f415181f8823f00042228677023a420452f411d8afe157c01b82dd20c903ae0008ba311be18f434b897f0b3a187c47e8257112a3edc3ed81d30e0d00e6000803515ce2b0c075809f2402245402b8d350f3500a6000888f11ee00d45738a45000600a44738b33123a24c4900809f1586047400085d50c0633ac631803915410476000887f15fa4284573863d1a5a2a848358a290c02091c11787ef14be0d641b98399054629dc3da834d0b5e225204fc0010ae20472014c00115de00d457e90a1111e23dc573863d0d2e29144bf8003037a01ec22280eb0252047c092809f125e24b43f680290de617e46968aa120d628a43008247045e1fbc3788a5f06b20dcc1cc82a3113229da092c57f04d6040a04fc69700f607c407a811f024a21bc48b809e823f000434b811e813f000434b807b0c7a25fc30f8d2d154241ac2248a290c02091c11787ef14be0d641b983991a2e127c53b87db013e274a094c57f024d0496000807b03e203d4014811f93b204766968aa081eb00042fc87b507320ed45e58a5e805300043798ba30c7a25fc30f867f1a5a2a842248257112a1f6c014894d0de205842b740eb800200d45738d2d2321035e2c98c51222a1cba05ac72f0ec21d8c28880d6807341ac5144035800200d456e87c10f9e1f3456f8a8300762b6201ac001006a1e5447b8c5d111d00d6000803511aa1d7c01c87cf0f9a03d404889df0c7e1e6453982a500c621bc48b80b512e62a743be857d161e15a4512827d157d02d646a879914e60a943af80030d76047c0758a0b157e28947418a5b0a4a03b405a8b7516ed03d602a803b013100e6000803524e641fc001879900aa3cfc08e403580721f0401a405b9a5a2a8a01cc001111e23dc0018a4515fa49cc8098a5f0546049435287771542157407a80391586175451480ed00b5049600088f7111e404c57e8a450006000452f82a305421ad46838d2d0ed609a43858b790e6a2a843ae8a77087e04943be85690ae215f45618265145104960008917122a22545b68b1b0f6a359c2f780e30aa22b0c48c856080db0004036411f8c1a335a08ec0010d6a1cc43af876313561d8414b8aa10a2232243528b0f0022066c5f88ac2820700dc2af40ff8002297c4db815905cd03ae001833903622fbc02482f925e203fc075801081f71ad407d85a481eb0bd42288c5081bb06d40ba40d785320042063c5dd0e8d02f6000899120fd021e1808f1d0031000e000800308ae000400188f68073282c043402d8072012c10589cd0782331a001c0030f2e1edc05e802d06020064081881512ce15ac3e1809b025d00b600181c5000202f40018781005a028c44780010f6e20542b587c30f0a259c2b4863d0f2e206c06b87ef048e) (ReplayFast.packedGroup 6 0x21bc1b381051306010c01186a90cd605dc301882f032a2a8c0258a2b0afa036c27a82a1005a25ec641815d14c22bc40088ab5035e030c4f28861173a041c2b38467082602341cc83eb03320d2c4dc809d0b86090412181fb0b8a1484738408d87fa06840b5808d013e08144a741078d5220bc641801101c6041c0f88b7681170754011808b01b506562c581948117010c0a681cd0f8205b40538045039604940d4808b017e085c094802d02be05d40ab8245035a05cc1b283630842174210bc7c1008607340a680450396049404581a9040e03c207fcc7b190210840a140f1817e01141528043029a0584053816d0d521944016824702be05d41ac810f042e21bc45e80ff1ace3c040f880f100fe07444588861173a1564325864d10e5085e1528ba310fe30943f088b106961c1412a897881171aa428c8995174200440d78609011618da0efc519235e00cc30484a716f239220e5c0a700861aa47288e070baa02fc2b881cb025200b4466815f036a44240bd8875108605442f7860913522de400884451e7905462ea8e51119a06d40bd88cd0d52320c00881510b86104425141cb8baa381c35481b718c64a8c8ae817b0c12364c23581cb20e5074e2ea86a918c6182478c41cd8086053435481770c061f04022901302be07344308b1b1ace283407181f10ace3e1c27a807f08ce104c5bc81e903be023425385c2839b010c80986a902ba20bc64182951ada085a0cace11179e06520aec6030baa318c2bf8e951d02065431a9129036a27b20a6c6a902ba05340e6403d8a321652011c79f007a010c0118ae9148e29e408280db156a0bb406f8063122e031455186bf06ce074c12c8dbb15e2191440b89d310c2030c5a78a2b0542074477440c58d3e15dc3be40238046031406d42118d8202d2069c6c1054202e405a4023807a095c051808f0f8205b40958103024a02fc0538207008a08ac34f877d122e247448a8b55174621fc595883f00ae13346ce86470c9245bc3d980d306c61744011821081a73674152816d1162034c12a834a84b31afc28c80b5014206bc304829f094e18da12bc0db03aa010c0e9879b007a1f040818125017e01140c881610c8a1a7c2bb82a50efa245c48e8ba3166619ec0f881d30c061b0415081f7036e162c19c863524ee129a0fbc04b0252327c11a41d58f8204aa0e9c603235a028414f84a6807b00f406d414b820602fc05381910c36058206bca4322b900f6021803d0f3e052c25681590f2e0bb43c287c300c621bc49685d501ae1e6c423885f072644242f78c630f15052e021803d185a052c06f8103017e029c115869f0ae21df448e8b3318ea1e6c0b0414b80861e7c01e8c2d0f822ba452380eb95462b1453c869f0ae2018c45d40d785421b0427a85d5185a0c8404b81b7036a13ba04bc17b1cda0ffa021c00700861e5404b40cf8afe183430e8ce11b0613c44454043800e1e040ac804301b6317412c40438086001c3c087850d32028c40a404381b6001c0c3825f000e010c006407381d60edc12b8463001d010e003878505da061c039879d04d2001c3e185250be61b443c0863d0f2e056443684ad054a018c1b38ffb102e2064473885d11ba218444091b3169e07540e980430b8a16dc2da8701028e052c3f3840b1a5a23e427489a50ae62052021c00702b21e5c2568063117a1f0c134800301ae010c40a851105a20172039c79d000e000c0c38d2d102a1e1417682690f2e1e040ac886d095a0d9c135884703ee1e2c11783390fde033c858807283ef018c4378a0d03ee18f44738925054a3a64364867f0a56205c4308d37004d09ae00381590f2e018c47380030afe1e043c2863d023a3464222872f0cfa01e60f8807884d3001c079426585461ad4150815900c60eb443782e705d22cbc0f880e30f1601fc2cb822f237223247e8425f81f60562021c007095a001c3c0863d02b21e5c03188e70f8646cc45e889b10de0a9443680030542035c40a844f21e219f438587b10f5e07c43b3850504be211c6b389451002038c3c5841b0b2e2d94021848084bf0a841908e6d240604fc17e83f90172005c7d542598dde217a12bc7dd1b3248aa000c001067508ce0008232819f000406741178002045a044c0010111094e00084c0849f00044e0424d8002432a02fc00100bd0926000833084630004414422d80022462115c001232106f600081bc84230004108422980021212111c00117bd087e0008df8843700044c842178002436a005c0010015084e00089f6834b00040d2420b800243ba103c00121d9080e0008cbe83ff000450841f9800249ca0f7c00121f1076e00089b68387000436f41c1800248a20dfc00113dd06e600090468363000492d41ad8002482a0d4c00113cd069e00089e2834700044f0419d8002277a0c9c0011201064600090a0830f000447b41838002443a0bcc001139105d6000843e82e7000488f417180022c720b6c00112fd05860008aee82bf000452f41598002206a09cc001151904ae0008a4482530004514412580022aca08fc00115e9040e0008ae681bf000457e40bf80022a82053c0011585027e0008396812b00041c8405b80022b72022c00114ed009e38186ca800f00040038add12ca009a01ec5d50afe04a430186350c62318c67581b50a2219b423680950a99009e000816d000f)))) (q (q (ReplayFast.packedGroup 6 0x27606f80e7148d023625687970f163b343db408581b6010c04e815b0086008401690130166381c0428797011a0bb2042cf3f008600840a6802d12da19ac01180a10f82260c5238ac5154629845788a2b14f2021429280ed0752018c1b3886f117a20145bb844703f619345cd894c816739442cb824716ba233203bc0770f8204ac151815e8143037c0ba8076813b071c010408d895a1f0c1328846810b037c52392210e5629e203bc7c1014e04a4483815e805b036c0218021004600ac032803300ee00b43db878b12ce05643cb8ecd02b612b2016c04300460084015806500ee00cc01680df148e2ad4551857714563b340ad8a78805b0754021806502b6010c03280330d5200ac3e080bf024a15dc28f8045054a05340b0816d0cd601dc09480c3010a21bc496802d18460a840ba815f0e163b0c17380b302ae1ed407281f10c96193429b85ab03ee07ec4308241173a0d4a042c0c316aa2e8c6b7853880ef020c354905104d90196354882f041d00ae354882f041e15fc35481af0c1e18d42b08f990cc6066c8f6402181b600ac0108043001a056c108402b8056036a01ec6bf0a32168401e801f00920c9c27f892724c201ac0d981c88073035c2ef84fc80570084011804300ca291c015815b158a037c574803915461a7c2b8877d122e2d540428ab50b92022c8754039958a149406f86bf185a02d455a8af10b92191404590eb115e205c15184f5054229841b98076805701945748043004600840158aa30d3e291c06f8039156a172428f8c07011628aa032c1d5004634b40328150810b13d43ce82a106e602342f181b516420212046c4f500d607a449c408585421b0427a8011119a14446a4905280cb0084021815b1a5a008401180430f82040c05f869f0072049428f80c5122e2474599808b00961b0415080b502c224244c682a303e2057c1908238807315fc36080390542028472d8dd10a8e037423688a6805701642c38c2d09ea0a846288253036a4b7c06e402181b600ac25681590f2e018c45e878505da00840118043035e019440a80850f8617cc292844f052601742ad87b70ad225b4071881d054204ec4664085835e183c042808d0b16461c08086350a2e0a8409d8252810b183c0d7857f016d019625681590f2e0d9c1528085008630b401987b70f86172445b803d0f1500ae06d80210046010c0158ae901be291c53c810500c60d9c48b809d15461a7c062906b0efa2ad451585690ae208bc562821d00ca233204ec0df010a14646168033156a2b142e488b70b2a28aa015c02b03a900ce0d78519006500ae01080230086194404e82a501d61f040b68103024a147c69680bf0d3e041c062857719de029c48b864916aa07cc015875b025100ae06289171746030c0158c050586108409a40eb835e30b43e08103017e041c053822d0c1e02de40e84fd0c6900ce30785870c71008601080db00861b04019408d8f6e05643c589671d9900ce05a800c8043008c0218021011a037c0958103008a02fc152869f01b6041c05380b7008600cc01080db0d8202867cc829f206e1dac61a862108da3382046c119004200cc02187c115d229e455180630d3e245c3e7877d20d6031454785690ae228ac55a8ac51f320a7c3608f990cc2078c81b876b186a3e4c310866d0ac900fe537869f14c9008601985c50046010c28c86bf185a008401f812b011a02d406d408d808a0a9406f80a70be606a40928103014205842d08645021900fe08c8021008630b435f80330b8a008c3e08a79020a2b1455a8367116e036c51591af1efe16a2010c043185a008c0108ae9148e29e455a851f01b6037c1b38c2d156a1afc05a8af10c8a274c0618a2b007e46ba010c0430066171401187c10256011406d8c2d024a147c15281030d7e146405a81610c8a24242ac88e7115e00843bb8e370a6e105c0618221025100860b08103180e31d401081288067008c019808d0236054457480eb01bd05463e081118206029c05f81078d3e15c42e9805c811b036c08d80330086023457480df14f22a8c031891720d6031451580d715690236019802300861f040818045017e0a9434f808d016f0494677864504220582046c103017e1a7c152857f1d2a15146e88e5b016e19b421c81530022023414c816101ae012c094906b122e24745d18b33058a2634360921e811b1cbc372824b222100ce06d808d008630b435f8023016a00cc08d80a19146028406f80e794f228ac7668ab48143228c131809d054a1f040b68103014e04a4092819102c217cc06186451dae274c40c8f4f08aa0d941b188cb06521cea04ec7c10089023602180db00b3161c28c8631007f00dc14c80a080471e7c02c80430046036c0a6803e80b31e7c02c408b89ea0dcc123405981b6022c0468ac501be291c53c8063117a21bc1b381050086008c354814d15e20274515857500b22a8c0168a6101da315c5bb8ab503e205442f78609135211148394059958a037c03188bd10560d9c4c185191c0e2ad46dd80c31d0e22dc02c82c30302274c26885c510c2192c3268111173a039c327409d8116010c011814d15e2023456280df148e29e4031886f06ce04144c186a90cd6074c0ef8ab51b7600b43f78a61073226e408781f100fe07445a78861173a15641a5864b0c9a09040fd408d8116037c5238a7900c6) (q (ReplayFast.packedGroup 6 0xfe000818704360f0c3cc8beb20ca0fec14d8c89039e00fa01cc0010426061c3cc81a700c6245c8f88019000e0324306858b1eea136c3e68339008200e408b92870ef9010617990ae807f031c04f4023867206dc011403d957e08ec2b88002807300040108339036e044c011c6c704ba089a010ca2513f615f4001c2f3153900060008003004600840008023003205bc00140238006062400040218b061ca400640038002000c3ca88d5004202940064021800600042d680188007000400c830100461e5c001878b061e218c150803d00461e5c000800300421f0c3c282ed02b21e0401c881512da1a6401f885f047a1614473879f00c627aa01fc7c30f2e056401f80630f3a12b201fc8bd00ba1e6a01cc79700021e2c18780ca8007000c06d40238236000418980a5000628ac0008313014a00e4001c2a1000200643f781b71cda30d428886c10006165c96f87668043000400c80210f2e04bc00080190602008c069800c80471e143c087971a5a205434c8159001a000418080190136000c03989eb00c6239c01140218042046a01ec6c101a61642010c0010602008400c809b0626010401cc7c10251008e15080b90e5e0474222807910f90086052824e801f116422e8e6d001d000600081c50041000601180210ebe010c000803d0e62024c95881f1088a0adc01f80bf014e149401c812900aa057c75981da8073008446a8023000200f401f81390f3201141ad879502c2029c0b68043012607c43af803900b204940af824d02e2043c066886e807f0084021803f00b31cc495886a912820adc2379257026500e60108799012a1e5401c8042807b0004010802311aa1e543af8043007a04e405381610052040c2928645121200b440b886f017e218428c8c2d024a33640e780590252017c71983dd03dd016661686bf0a3216840248b610c62249c0d98252807b0004011802111aa1d7c032803d11461e64042403d80421d7c000806504c6008c3ca803d00b21f3c0e1897514fe292c53d864500ef1a7c261405980421e642d08519007a000401080230b32184482a403d8002008c01088d50f2a1d7c0218799007a0162032c0010046008446a8795008630b43af879900b31f3c0e1897514fe298c53d8645054a00b201cc0d704a23e62000c02100462354021879900b204e4014804506b6000439886a9012620bc07e81f106ae03dc3ad819b02e204a45f8886f0cb20492000c02111aa008c02c81390f3201141ad80290f2a0584306875f0086040c3228039024a147c036855913a6031443080c3017e0b0409486bf235a2d840e88001036611c201cc0210f3218340118043185a15fc067855f20aa00e4445405980421e6401188d50ebe010c02c87310d52024c41780fd06ae066c3ad8bf1031a021202cc0210f32183401188d50ebe0164032905500ee0214166896680ef00843068043185a4592032c0210f32183446a875f00ca01dc042c7cf14fa298c7668a1480ef15a44b38d1907e101960108043185a033a02cc021004647c401fc7cf013100ae3af80a702c2040c292864500d9008e01081c50056008446a8023014e00fc01d8102807f1d7c014879502c219140168d2d017d00b634f8b0e80470084021893f00b200ac016802111aa1e543af80430d8234b4032808f1e7e02140468023163e00fa02cc043185a00ac01683d9004223543ca875f011625b402c80651e7e008c5378abb14ae2a6451080630a4a03b4415886f117a245c2ab82750e9e0804090877c80cb1b040ad819680473cfc0328525152629a40118a1a80cb25b4484886f117a245c3be869f152629343398a1680b32b8455e8a59153605fc511402b80421e54006802b004223543ca875f008601640328077024a058408180bf0a3e191403680c480cb0084021923900c900fe5378645007d01663af851900b233f45b181b504a502365568a230af6023203bc0210c1a46a403b802b005a1eb446a8b730f321e543af80430d820a84696886b0096259c10a823503a2023404e8b1f14dd0276322803f00c62d3c48b88610efa205c34f8dec807f2994533803f19dd02365388aad04e63192045c6c1010b0a8418b407f898e1efc008870b02fa0af2015c043004230b4306802b0afe46a42af80770eca222a03bc75b046d00b62d680208047018c48b906a8043036c0598023005a02141318021008601dc06f82ed148e2b1455a8a610ada172403f818b145643ac55180ed0cca301c45c8557106211dc05740778166021401680230086194403f807702b21e5c3c587b70f8643444234077914601dc3e087b30256029c092812902be0a8c07680c3190e181c6cf85c7117a210c5aa891f02e608cc203847b084d01fe03f808b008501fe0598085005a008c046807f01b50236451808d01420272046c08d02b102864518f3f0f82028203fc043004205340598f3f004600b404282630d52050412387ef06b20e6405a80df05da291c5628ab52186298453c8af115461724031886f137207c403f81d1058221844348b9d0ab22f748cb823f01fd02d602182a10d520ce414387ef0732091c1ac8141029a3cfc131866b016a05644368797102a12b43db87c3108e09fc42f80630b9215ac087886f117a24b424b8a0d1bf61ed4326827703f502d60218141011e1f0409280f1025502ce06d90130041) (ReplayFast.packedGroup 6 0x4029806680db0e6403f406792ca0022032c3f10b0e3462031c00100ba165c3068eff0abe4154336405d8002036484b844304ce3f5a02cc00105420cb40db87ef0c2a2342004c1870002014c004404399a60002019c0010632019c0da85db1be205ec736400f82460002004c0db0002003c02c8103008a037c02d80a70c7a1a5c004815f0f8e047c00e81290d2203541038077017d00762ba87f522110026000805900b6040c34b863d001e029c06f804502da0c640198125040e06a43be8917123a24545aa889311e222545998b6d00ae190c15991b3030e0c7c02e80090d0a1b3c4528751008617cc00e87b50e461c5c30f84b7029216f2021c0010206029c31e91b302da1b3c00488a50352081c031814f1a5a010c0c140638322058441b82410969017622987fd0f5e37d2019c00100b2016c0818697001e029c06f81870d2204a42ba877d123a2ccc0198023022100ce0008319135a17543cd814b0b2602ac019854700d2424202cc001001e061c3e087cd15d2260c5628a7915be18f434b805914c20094515869101aa36ec03b8aa2804b0aac2ba80ed0efa245c48e8915112a2ccc58d80570a52149c5978b7704ea0eac0fa849f0ef219e44d487190049016601f8186808717bc47f40338002164c03e40238b2610aa007c00f0046036c0c380330206011402d81250086011e0009201018a15ec05f80d50251010e001815f0556016c081863d024a037c0b68917122a237c44a8b1b141a07d43a988451a5a02fc0e0825b1eed00ce06d8023001e1f045748ab514f22b7c530863d0556010c48b8f7b0065010e0009201018a15ec55180d5145500ce00187c114f2008c53082ab15be2ba434b863d1306003c55a818701b6245c48a88df112a2c6c02189b903ea1d4c422803315462d2c3818f7680872474599883f15be2ba431e8ab5122e3b2434b89830e9a0eac1d4803315460af437784e500e9010600085a5065a0a8423a814f222e00d2019c0010c0616942c385190066011c31c803507ea053a011c001001e008c081804501be016c092869701b6061c3e38319013604a42bd877d00022474599883f122e2d5446f89150632026c094805b020618f406f816d0052147c00e8643112a0acc69680bf034a070449280c104b60012014c00300b6040c31e80df02da00a405f81c104b61e6c0c881bd00f611240dd87f1108a075a011c0db027a000400780410632061c3e0809b156a260c53c8a2b0af61df448b891516aa1c0c01140418e4e4a446cc8033138d008e011857b0a3e172478186430176014201fc2a10073000418f8319017200d648885a4805300042c38d19041a049a011c79b0b4900861a884e8803700042bf8e631a32006c73683bf0c16396c86085810bbe0784853401b80020c7c18c857f1cc6132c6f880690b0207b401b400f800215fc7318019001e036c0c3832d0d220a8400990b1027e0a241ab80370066006c80140198002079c0ee8f9904c1004e00082a10d220cb42bf91bd0df62d1428b85df0d5606bc72d87671da604fa007c0db000f00042bf8d191b32020401b80110bbe142c3184003856a00060008193000600040ac82190f2a001a001c003000e021c0078021003206a405380070ebe049428f8001023e05b41e280030f32069c1528795033a00d48cd86af02be07f43be86a7017e050409480c301da05a458d805703b6004c2ab40198042008a007c0010042047c00180351c0e02fc3538007001e029c2b8877d122a2c6c48b8ba30f2a06741e28799034e0a943af8b0f0c9a192c0b682252336073c0af8019025207bc0768c3d015a0762010c0070f2a1e6400081a7078a1f340108abf00522abc11d875f0b92018c48b877d0d2600fc632819d0dea00e201fc001115e320420b81b08073149415288170dee050a014c0070ebe1f340008021157e14940018799034e0f1403188bd10de00d47038a9d044a466c0e78a5b003228940768cf116ee004e22281f10025008600380030f3200040d383c50f9a00d43af860d1632003c55781131d9a008451240238006001c3ca8161078a00a4000860d1632003c09280bf0ebe047c3538cef0c9a15dc0b680350ca200848cd8129026e057a00cc9971fcd003e306857f0bda157c81f801105224692003c001030d000e00081870ebe000c00780a70a4a04ac014811f02061a6c0b680230032057c0038651005602fc02082f3025206a4092877d026e245c324889480571a6c2b8802d0e2a1df2011c003001e029c0008187023e040c34d812b04360c84015803f036e04a418988e4801f0004001811f02061a6c0078019030e1e540ce864500461df4003812b004204a483580bf0af60bcc09240238c1a1d7c0958001123a01b4599851f040604942228ce0804300040db858b0042063a007c003020600040c38795033a1914306875f025600a408f869b078647c43df8129239e0c4c1908d99001e275405f815519de0492007c587001e157a010c2f30045000e00081a30072000410987cd144a0c4c00381870ebe00840018799034d000e18980631d9a245c557906b000500f63ca80a8807300040c3875f0f9a00e455f8525036e25dc0d18213067200fc00c8a5b000e0a8c01e8041250e2a743be8917123a24540318b3300ae069c5be8c19077a1dd42f7919905c9010619c82f3022d))) (q (q (ReplayFast.packedGroup 6 0x2ac4758525211a3a42014c0030b5a019a001c003030d005e0dc830d043d004621c80428007036c00b8011000600241808029003a007c07d402980020a8435a80d50d221fbc46883830a2e1d8c90c8b79033e23fa010c5a50039005e00080030d6a0a8400b8943009611d43b5401d82be0c3409440178022002418080328023036c80980038006036a002c1390616057a001c00100120c040178103008a037c0018129061a057c029805b0d2e34b405f857d002200140008207014e049415080b9063e04a405f810300a6016c31e869702da24440b0819102963b2c90888e70de617bc15982b116aa23fc2e28050800b0004029810301be02fc0088125054202e418f805b0c7a04a4022816d0e9a366400e84e1002e147c488816103221bcc37880051252263422481f1027e07440e08c9d11ba172c01040058a3e18f447388ed16aa225444f81a505660ac40608004802f000408180df00220494029805b0252011401588af116a2d3459880288023000415080b9063e006c05380110b0a24440b04011800202042ef842b00360a8405c80970c4a005c66780110976170c098802c802f005c61d8f8b2252135c2e1402380460002001c001005e037c022810300120c0403280bf0d3e000c0af82ab00a6016c31e8691009e00cc05382070456209c3d7921080070004017810300120c040228065017e1a7c06f869102ca00d40278125014e081c11580f50be622f446088df16aa20fc59984cd099e000400180bf020605b4029805b041618f408588a0806b000418f81b71d3a00d431b85d7094e0e0c14f8144806b1814026402f801200bc01b8001006a00bc029803d01aa1f045748a7914c22b1456f8aa300830aac21840358002014c0248001054234b40258475006a0102024c00100a60a8401e80090602035434888d10706175c28b88ff006b182401a403d80120c040178033006f1f046914013800200cc150857f1cc60064009813f21620d5c0d784bc806700043f788d10066067c1eb83830a2e3262019c00104de2342017c00100a600fa015c0011b32007401b8165003600cc01585c50bae00bc664402b800200cc1508097005612ec2e180b11e6e00b671483e917e500ae000838323a201aa00ec00124562822004c0090056011400e802d014e00f40c9879500ae02fc2b8801f0091015e000879500ca04a42ba806f00931d7c29281f9037e1df448b8895055607940af403d80020074015802d014e002402282b7017e00f43548bc8807b000c3ca875f00b607e43528b0f055604240af402d80120074015879502c200b408f86e7003e016a016c01d00121e54015804504f202fc0248139003e00b40af82ab0ebe016c0fc86a5007a1df448b8915112a2c6c28f893713f2049201ec577007a0492024c0090076007601580450012061c06d80df0092015c00f80010006029c05f857102da016c352877d122e24545aa8b1b2026057c155801d1ace04a40778691024a081c1058895190214e43f281630e89015e0518186809300ac06d8187008a0024024815f003e250c05f804f01be016c352877d122a2c6c50681f100020cb483082090095013e00085770afa049434881288093250c0b28070807b000439885690afa08c4094904d009e03f42f685df010649fa018c967055e023a015c009003e00ac2d2402d8e6203dc07e402b80561e5406d402b84363174004401fa09e0002004c031005600b40538009003e01140c981290aea1d7c292811f02061a6c01e815f01da0aac3be8917122a015c44a403d8002047c081869b16461e540f8822320ae07fa016c031005604a400f8045001200b40c98001017e15f408f81030d361d7c3ca822302c200f4000860d0afe194c02e402d806200ac094801f008a00240c98001023e040c34d875f0f2a088c0b0802d024a15ec01ec77d009224741558b3302be21340ff402d800200b41b5402b803e00c408180450012064c08f816d0ebe019403382af017e057c01580a68063007c04887cd0012007c031805f007a01b45718a73155e27ec52d82ab0061015e58d80570ce900c6000875f0a3e1e545758645102e22bc86a803080db000418c83e1115100f63e68009003e019c03280630ebe2b8c5398aaf14b62a7428f80c5055600f448b4067800206dc19783c3082a2faa032c0d50001018e00f8063012100ae155802a80c7003c02fc009003e059a02ec581005b01a4040402590f2000200fc067005a040c0048045003e01cc0124049824a01b43be4025825204e43ca816102da1d7c02d8697004a019412480bf05560e6c2be877d122e247448a89091afe2ccc58d852d13b201e2012c05b0d2e04a43ca81610c8a05b43a687ad014e017c012815e803f0004029802d00ce040c004879502c21914022875f00b601740af82ab003e02fc21880a700c6049428f8edf0189007e00083330a321b342d0801f00923364254840f24d6073c84c8e2280bb000402d869706661e540b086450ebe01748f880f9024a098c04780bf0416122c062406d8a3e0a02016c067001201140008103064a057c155805902521e540b0864502da1d7c0298d2d24d202fc016857d014e1df43068917123a24548d489091afe2ccc58d852d13b201b403cc2ab13720ba4074849e80ef1a4c03acbc9000101963068065059901ce029800080cf) (ReplayFast.packedGroup 5 0x1e040078341006634b400087b7102a259c90e40058002000c002851f0f0218f41a088191196172425681ab1c9a1c8439181470292009a007c03f0005002e000800905da002c3e185f30a4a005c3c287810c7a003c1958d2d12d9003e00082a1000e009401080b900462054488869901c2217a005c01b000e004a004c00101e50016000886c80070564000c0010d2600140018075037d000e00187990012036a002c005003e00b2004c029000b001406d8009005a000402d869702050006001879900010026005800280030004001800b01b500163cc80028003000c3cc80db005a00ac0bc8029030e00240168103030e00ac0b080df03220004092805b000a00740238917123a237c599807b03e2001c150813f03a234b41144009800600240c2400180061e640c380030f32036c014800300021e6406d40018006002400783bd0001003e017802d0206037c0018009000a001c00880150002003c05583b7003202fc00e8107045900be3cf80028053000c0048028804f009c33f402d8b4a00ae3ce800280031bec00040298b360002012c31f000100862158000802f1a44000401581a20002008c3790001003e4d6800080172ef4000400986e20002003c32d00010016001879901b600040018371000a0ef40964005830e0004001832f0809000e0038003000a01cc04840058022000e0018007001204e418a81288007001c0c9800100a60024003800300220012001c007032600041f688790016023c001875f04c60b6c08a800906021e5402a88eb2522169402d8125017e029c081820b089e12fc45e88e703060b5403085568017000c00380890325001e0008009000e002c00e800f00a61f3466a400f8012002c003800312ca0072005c0010016001c00180d5001e005c03b8015008a047c0af82ab055e007c000875f024a147c06a810304563c443ca8160802b005c00f80010016000c3af800f01aa001c00b8077055e098c018811503461f345578a5b153a2afc2e4844f002a226c45e88e71c8a0b541c3871b0f2a067200ac00103d6005200bc00f02ce000a007c0590005002e007800700060024005803b004a005a005c007000600243ca80210002001c001875f00120c0406a800b0022011402d8103014e057c02080be8017002c000401192ca000a003c0010006002418088a90052001c1f0800100060c9405e4007800202040088001010201a40048301135a000c0148325164607c445480e303ca1d7c39380070056016c0948103014e18f42ba85251d2202ac115402b8002001c00181e5064a1c9c040806900120c044d68b2303e222a4071875f03461dec3e6821b157e)) (q (ReplayFast.packedGroup 1 0x36c00180fb0002071403980db000a00043ce800c800b0004001800900161edc3c282ed0542001c3e185f300720012003c0030002001c3db851f0b92) (ReplayFast.packedGroup 0 0x50006000410c8795030e00160398001038a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462271 : (runProg 6 (evenMask 217) (s2462271,get4 s2462271 0) p2462271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  intro h54 h58 h59 h64 h84 h112 h122 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462271 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z925 84),Z4008,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z1639 u128 128),(R Z2406 u48 48)⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4093,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1822,(R Z2620 u59 59)⟩,⟨⟨Z507,Z3824,Z507,Z507⟩,Z1375,(R u71 Z2004 71),(R u54 Z2770 54)⟩,⟨⟨(R u7 Z695 7),Z3936,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1518,Z2251,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3422,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z984 84),Z4026,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1704,(R u112 Z2463 112)⟩,⟨⟨(R u1 Z373 1),Z3660,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u84 Z1207 84),Z4111,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1847,Z2658⟩,⟨⟨Z551,Z3864,Z551,Z551⟩,(R u84 Z1406 84),(R u57 Z2072 57),Z2823⟩,⟨⟨Z735,Z3954,Z735,Z735⟩,Z1538,(R u112 Z2267 112),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3471,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4059,Z1019,Z1019⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨Z434,Z3721,Z434,Z434⟩,⟨(R Z1291 u58 58),Z4129,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),(R u84 Z2686 84)⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,Z1424,Z2158,Z2850⟩,⟨⟨(R u1 Z802 1),Z3972,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1566,(R u125 Z2318 125),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3563,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z4076,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,⟨Z1334,Z4153,Z1334,Z1334⟩,Z1958,Z2719⟩,⟨⟨(R u6 Z650 6),Z3918,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1485,(R (R Z2219 u105 105) u123 123),(R (R Z2906 u118 118) u128 128)⟩,⟨⟨Z876,Z3990,Z876,Z876⟩,(R u64 Z1603 64),(R u112 Z2367 112),Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z931 84),Z4012,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u1 Z1650 1),(R u112 Z2412 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3599,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1153 71),Z4098,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z516,Z3835,Z516,Z516⟩,Z1381,Z2038,(R u54 Z2779 54)⟩,⟨⟨(R u7 Z704 7),Z3940,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,(R u112 Z2255 112),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3432,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z988 84),Z4030,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1720,(R u112 Z2472 112)⟩,⟨⟨(R u1 Z382 1),Z3689,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1226 57),Z4116,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2674⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,(R u84 Z1410 84),(R u57 Z2080 57),Z2833⟩,⟨⟨(R u112 Z769 112),Z3958,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1545,Z2276,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3491,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1041,Z4063,Z1041,Z1041⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3735,Z443,Z443⟩,⟨(R Z1295 u58 58),Z4134,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u54 (R u6 Z1915 6) 54),Z2690⟩,⟨⟨Z596,Z3904,Z596,Z596⟩,Z1439,(R (R Z2167 u105 105) u122 122),Z2856⟩,⟨⟨Z814,Z3976,Z814,Z814⟩,Z1572,Z2335,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3569,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1105 u118 118),Z4080,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1789,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z480,Z3787,Z480,Z480⟩,⟨(R Z1345 u59 59),Z4157,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1977 7),(R u54 Z2755 54)⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1493,Z2223,(R Z2910 u128 128)⟩,⟨⟨(R u84 Z884 84),Z3994,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1616,Z2372,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4017,Z939,Z939⟩,(R u65 Z1673 65),(R u112 Z2416 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3620,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1186 u20 20),Z4102,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1831,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z525,Z3841,Z525,Z525⟩,Z1388,(R u112 Z2045 112),Z2811⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,Z2259,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z88,Z3439,Z88,Z88⟩,⟨(R u84 Z998 84),Z4050,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1727,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u65 Z399 65),Z3708,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1234 57),Z4120,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2678⟩,⟨⟨Z562,Z3884,Z562,Z562⟩,Z1414,Z2121,Z2837⟩,⟨⟨Z777,Z3962,Z777,Z777⟩,Z1550,Z2291,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3501,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z4067,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1758,Z2541⟩,⟨⟨Z454,Z3743,Z454,Z454⟩,⟨(R (R Z1317 u89 89) u122 122),Z4138,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨Z610,Z3910,Z610,Z610⟩,(R Z1453 u61 61),Z2183,(R u54 Z2862 54)⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,Z1579,(R Z2353 u48 48),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3575,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1798,Z2601⟩,⟨⟨Z493,Z3803,Z493,Z493⟩,⟨Z1353,Z4161,Z1353,Z1353⟩,(R u71 Z1991 71),(R u54 Z2759 54)⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1508,Z2231,(R u57 Z2928 57)⟩,⟨⟨Z898,Z3998,Z898,Z898⟩,Z1625,Z2393,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z979 84),Z4021,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1695,Z2425⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3652,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1198,Z4107,Z1198,Z1198⟩,Z1837,Z2650⟩,⟨⟨Z534,Z3860,Z534,Z534⟩,Z1402,(R u112 Z2054 112),Z2818⟩,⟨⟨(R u71 Z726 71),Z3950,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2263,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z4054,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1736,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z424,Z3715,Z424,Z424⟩,⟨Z1274,Z4125,Z1274,Z1274⟩,Z1879,(R u84 Z2682 84)⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,(R u84 Z1418 84),(R Z2141 u58 58),Z2841⟩,⟨⟨Z786,Z3968,Z786,Z786⟩,Z1562,(R Z2300 u61 61),(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3519,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),Z4072,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2557⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,⟨(R Z1321 u122 122),Z4149,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),(R u54 Z2706 54)⟩,⟨⟨(R u6 Z638 6),Z3914,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R Z2195 u59 59),Z2891⟩,⟨⟨(R Z868 u20 20),Z3986,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1587,(R u112 Z2358 112),Z3318⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3581,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1130 7),Z4089,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1813,(R Z2615 u59 59)⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,⟨(R (R Z1371 u89 89) u123 123),Z4165,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1999 71),(R u54 Z2764 54)⟩,⟨⟨(R u70 Z679 70),Z3932,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,Z2238,(R u64 Z3070 64)⟩,⟨⟨(R Z919 u20 20),Z4004,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1635 u128 128),Z2398,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z926 84),Z4009,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1640,(R u112 Z2409 112)⟩,⟨⟨(R u71 Z311 71),Z3594,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4095,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1823,Z2627⟩,⟨⟨Z510,Z3825,Z510,Z510⟩,Z1376,Z2005,(R u54 Z2771 54)⟩,⟨⟨(R u7 Z697 7),Z3937,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1519,Z2252,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3424,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z985 84),Z4027,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1707,(R u112 Z2466 112)⟩,⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1220 57),Z4112,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,Z2659⟩,⟨⟨Z552,Z3866,Z552,Z552⟩,Z1407,(R u57 Z2074 57),Z2824⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,Z1540,(R u112 Z2268 112),(R u64 (R u54 Z3172 54) 64)⟩⟩,⟨⟨⟨Z141,Z3481,Z141,Z141⟩,⟨Z1022,Z4060,Z1022,Z1022⟩,Z1745,(R u57 Z2497 57)⟩,⟨⟨Z437,Z3722,Z437,Z437⟩,⟨(R Z1292 u58 58),Z4130,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),Z2687⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,Z1428,Z2161,Z2853⟩,⟨⟨(R u1 Z804 1),Z3973,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1567,(R Z2324 u105 105),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3564,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z4077,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z474,Z3782,Z474,Z474⟩,⟨Z1336,Z4154,Z1336,Z1336⟩,(R u7 Z1965 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3919,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,(R (R Z2220 u105 105) u123 123),(R (R Z2907 u118 118) u128 128)⟩,⟨⟨Z878,Z3991,Z878,Z878⟩,Z1608,(R u112 Z2368 112),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z933 84),Z4013,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u1 Z1653 1),(R u112 Z2413 112)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨(R u71 Z1155 71),Z4099,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,(R Z2643 u113 113)⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,Z1382,(R u112 Z2039 112),Z2806⟩,⟨⟨(R u7 Z706 7),Z3941,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,(R u112 Z2256 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3433,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z990 84),Z4031,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1721,(R u112 Z2474 112)⟩,⟨⟨(R u1 Z386 1),Z3690,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1229 57),Z4117,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2675⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,Z1411,(R u57 Z2081 57),Z2834⟩,⟨⟨Z771,Z3959,Z771,Z771⟩,Z1546,Z2280,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩,⟨⟨⟨Z189,Z3495,Z189,Z189⟩,⟨Z1043,Z4064,Z1043,Z1043⟩,Z1751,(R u57 Z2505 57)⟩,⟨⟨Z448,Z3737,Z448,Z448⟩,⟨Z1306,Z4135,Z1306,Z1306⟩,(R u6 Z1918 6),(R u84 Z2691 84)⟩,⟨⟨Z599,Z3907,Z599,Z599⟩,(R Z1450 u61 61),(R (R Z2168 u105 105) u122 122),Z2858⟩,⟨⟨(R u65 Z821 65),Z3977,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2336,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3570,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1794,Z2594⟩,⟨⟨Z481,Z3789,Z481,Z481⟩,⟨(R Z1346 u59 59),Z4158,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1978 7),(R u54 Z2756 54)⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1494,Z2225,(R (R Z2911 u118 118) u128 128)⟩,⟨⟨(R u84 Z886 84),Z3995,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1618,Z2374,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4018,Z942,Z942⟩,(R u65 Z1679 65),(R u112 Z2418 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3621,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1193,Z4103,Z1193,Z1193⟩,Z1833,Z2647⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,Z1391,(R u112 Z2048 112),Z2812⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,(R u112 Z2260 112),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4051,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1730,(R u112 Z2483 112)⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1235 57),Z4121,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,Z2679⟩,⟨⟨Z565,Z3887,Z565,Z565⟩,(R u84 Z1415 84),Z2126,Z2838⟩,⟨⟨(R u112 Z778 112),Z3965,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1552,Z2294,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3503,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1057,Z4068,Z1057,Z1057⟩,Z1760,(R u54 Z2547 54)⟩,⟨⟨Z457,Z3749,Z457,Z457⟩,⟨(R (R Z1318 u89 89) u122 122),Z4139,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2701 54)⟩,⟨⟨Z619,Z3911,Z619,Z619⟩,(R Z1454 u61 61),(R Z2191 u59 59),(R u64 Z2867 64)⟩,⟨⟨Z854,Z3983,Z854,Z854⟩,Z1581,(R Z2355 u48 48),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3577,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1799,Z2604⟩,⟨⟨Z495,Z3805,Z495,Z495⟩,⟨Z1354,Z4162,Z1354,Z1354⟩,(R u71 Z1993 71),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z674 70),Z3929,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1509,Z2232,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z909,Z4001,Z909,Z909⟩,Z1627,Z2394,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z981 84),Z4022,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1696,Z2427⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3653,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u84 Z1200 84),Z4108,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1839,Z2652⟩,⟨⟨Z537,Z3861,Z537,Z537⟩,(R u84 Z1403 84),Z2060,Z2819⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,Z2264,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3467,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1003 84),Z4056,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1741,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z425,Z3716,Z425,Z425⟩,⟨Z1277,Z4126,Z1277,Z1277⟩,Z1880,(R u84 Z2683 84)⟩,⟨⟨Z576,Z3897,Z576,Z576⟩,(R u84 Z1419 84),(R Z2142 u58 58),Z2843⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,(R Z2301 u61 61),(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3521,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4073,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1775,(R u54 Z2560 54)⟩,⟨⟨Z466,Z3774,Z466,Z466⟩,⟨Z1322,Z4150,Z1322,Z1322⟩,(R u70 Z1946 70),(R u54 Z2707 54)⟩,⟨⟨(R u6 Z641 6),Z3915,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1482,(R Z2196 u59 59),Z2892⟩,⟨⟨(R u84 Z872 84),Z3987,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1590,(R u112 Z2359 112),Z3319⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3582,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1132,Z4090,Z1132,Z1132⟩,Z1815,(R Z2616 u59 59)⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,⟨(R (R Z1372 u89 89) u123 123),Z4166,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2000 71),(R u54 Z2765 54)⟩,⟨⟨Z682,Z3933,Z682,Z682⟩,Z1514,Z2239,(R u64 Z3071 64)⟩,⟨⟨(R Z921 u20 20),Z4005,(R Z921 u20 20),(R Z921 u20 20)⟩,(R Z1636 u128 128),Z2399,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z928 84),Z4010,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u1 Z1647 1),(R u112 Z2410 112)⟩,⟨⟨(R u71 Z312 71),Z3595,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1150 71),Z4096,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1824,Z2639⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,Z1378,Z2011,(R u54 Z2776 54)⟩,⟨⟨(R u7 Z701 7),Z3938,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1520,Z2253,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z986 84),Z4028,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1710,(R u112 Z2468 112)⟩,⟨⟨(R u1 Z377 1),Z3670,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1223 57),Z4113,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2661⟩,⟨⟨Z553,Z3868,Z553,Z553⟩,Z1408,(R u57 Z2076 57),Z2830⟩,⟨⟨Z745,Z3956,Z745,Z745⟩,Z1541,Z2269,(R u64 (R u54 Z3173 54) 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3488,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨Z440,Z3724,Z440,Z440⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1905,(R u84 Z2688 84)⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,Z1431,(R (R Z2164 u105 105) u122 122),Z2854⟩,⟨⟨(R u1 Z806 1),Z3974,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,Z2329,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4078,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z477,Z3784,Z477,Z477⟩,⟨Z1339,Z4155,Z1339,Z1339⟩,(R u7 Z1968 7),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u6 Z653 6),Z3920,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1487,(R Z2221 u123 123),(R Z2908 u118 118)⟩,⟨⟨Z880,Z3992,Z880,Z880⟩,Z1614,(R u112 Z2369 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4014,Z935,Z935⟩,Z1661,(R u112 Z2414 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3615,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1156 71),Z4100,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z521,Z3839,Z521,Z521⟩,Z1385,(R u112 Z2042 112),Z2807⟩,⟨⟨Z709,Z3942,Z709,Z709⟩,Z1526,Z2257,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3436,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z994 84),Z4048,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1722,(R u112 Z2476 112)⟩,⟨⟨Z391,Z3696,Z391,Z391⟩,⟨(R u57 Z1231 57),Z4118,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,Z2676⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,(R u84 Z1412 84),(R u57 Z2083 57),Z2835⟩,⟨⟨(R u112 Z772 112),Z3960,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1547,Z2285,Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1051 u69 69),Z4065,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,(R u57 Z2506 57)⟩,⟨⟨Z450,Z3739,Z450,Z450⟩,⟨Z1307,Z4136,Z1307,Z1307⟩,(R u6 Z1920 6),(R u84 Z2692 84)⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),(R Z2169 u122 122),Z2859⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2346,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3572,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1113 7),Z4083,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1795,Z2597⟩,⟨⟨Z484,Z3791,Z484,Z484⟩,⟨(R Z1347 u59 59),Z4159,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1979,(R u54 Z2757 54)⟩,⟨⟨(R u70 Z668 70),Z3926,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2226,(R u57 Z2926 57)⟩,⟨⟨Z889,Z3996,Z889,Z889⟩,Z1619,Z2380,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4019,Z950,Z950⟩,(R (R Z1687 u105 105) u113 113),Z2419⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3627,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u84 Z1194 84),Z4104,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1834,Z2648⟩,⟨⟨Z527,Z3858,Z527,Z527⟩,Z1394,Z2049,Z2813⟩,⟨⟨(R u71 Z721 71),Z3948,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,(R u112 Z2261 112),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),Z4052,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1731,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3712,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R Z1874 u5 5),(R u84 Z2680 84)⟩,⟨⟨Z570,Z3888,Z570,Z570⟩,(R u84 Z1416 84),(R Z2138 u58 58),Z2839⟩,⟨⟨(R u112 Z781 112),Z3966,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1553,(R Z2297 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3505,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1063 6),Z4070,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1763,(R u54 Z2548 54)⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R (R Z1319 u89 89) u122 122),Z4147,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2703 54)⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u125 Z1458 125),(R Z2193 u59 59),(R u64 (R u54 Z2870 54) 64)⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,Z1584,(R u112 Z2356 112),(R u64 (R Z3290 u48 48) 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3578,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1127 7),Z4087,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1803,Z2610⟩,⟨⟨Z496,Z3806,Z496,Z496⟩,⟨Z1365,Z4163,Z1365,Z1365⟩,(R u71 Z1994 71),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,Z2233,Z3052⟩,⟨⟨Z913,Z4002,Z913,Z913⟩,Z1630,Z2395,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z982 84),Z4023,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1698,Z2434⟩,⟨⟨Z368,Z3656,Z368,Z368⟩,⟨(R u84 Z1202 84),Z4109,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1841,Z2653⟩,⟨⟨Z549,Z3862,Z549,Z549⟩,Z1404,(R u57 Z2067 57),Z2820⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1536,Z2265,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3469,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1742,(R u57 Z2490 57)⟩,⟨⟨Z431,Z3718,Z431,Z431⟩,⟨Z1281,Z4127,Z1281,Z1281⟩,Z1883,Z2684⟩,⟨⟨Z577,Z3898,Z577,Z577⟩,Z1420,(R Z2143 u58 58),Z2845⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,(R Z2302 u61 61),Z3257⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3539,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4074,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1777,(R Z2565 u58 58)⟩,⟨⟨Z468,Z3775,Z468,Z468⟩,⟨Z1328,Z4151,Z1328,Z1328⟩,(R u70 Z1949 70),(R u54 Z2710 54)⟩,⟨⟨(R u6 Z644 6),Z3916,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,Z2214,Z2895⟩,⟨⟨(R u84 Z873 84),Z3988,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u64 Z1591 64),Z2361,Z3320⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z4091,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1820,(R Z2618 u59 59)⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,⟨(R Z1373 u123 123),Z4167,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2002 71),(R u54 Z2766 54)⟩,⟨⟨Z686,Z3934,Z686,Z686⟩,Z1516,Z2243,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R Z922 u20 20),Z4006,(R Z922 u20 20),(R Z922 u20 20)⟩,(R Z1637 u128 128),Z2401,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z929 84),Z4011,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u1 Z1649 1),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z313 71),Z3596,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1152 71),Z4097,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1825,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,Z1379,(R Z2035 u48 48),(R u54 Z2777 54)⟩,⟨⟨(R u7 Z703 7),Z3939,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1522,(R u112 Z2254 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z987 84),Z4029,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1716,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z379 1),Z3682,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,Z2664⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,(R u84 Z1409 84),(R u57 Z2078 57),Z2831⟩,⟨⟨(R Z763 u48 48),Z3957,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1544,Z2273,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3489,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,(R u57 Z2502 57)⟩,⟨⟨Z442,Z3733,Z442,Z442⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),(R u84 Z2689 84)⟩,⟨⟨Z590,Z3903,Z590,Z590⟩,Z1434,(R (R Z2166 u105 105) u122 122),Z2855⟩,⟨⟨(R u1 Z811 1),Z3975,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1570,Z2334,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1786,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z478,Z3786,Z478,Z478⟩,⟨(R Z1344 u59 59),Z4156,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1976 7),(R u54 Z2754 54)⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,(R (R Z2222 u105 105) u123 123),(R (R Z2909 u118 118) u128 128)⟩,⟨⟨(R u84 Z882 84),Z3993,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1615,(R u112 Z2371 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4016,Z937,Z937⟩,(R u65 Z1670 65),(R u112 Z2415 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3619,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1163,Z4101,Z1163,Z1163⟩,Z1829,(R Z2645 u123 123)⟩,⟨⟨Z522,Z3840,Z522,Z522⟩,Z1387,Z2043,Z2808⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1528,Z2258,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3437,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z995 84),Z4049,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1724,(R u112 Z2479 112)⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1232 57),Z4119,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1863,(R u84 Z2677 84)⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,Z1413,Z2117,Z2836⟩,⟨⟨(R u112 Z775 112),Z3961,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1549,Z2289,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3500,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z4066,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,Z2511⟩,⟨⟨Z451,Z3741,Z451,Z451⟩,⟨Z1312,Z4137,Z1312,Z1312⟩,(R u54 (R u6 Z1921 6) 54),(R u84 Z2693 84)⟩,⟨⟨(R Z602 u5 5),Z3909,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1452 u61 61),Z2170,(R u64 (R u54 Z2861 54) 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3979,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1578,Z2348,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3574,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1796,Z2598⟩,⟨⟨Z490,Z3792,Z490,Z490⟩,⟨(R Z1348 u59 59),Z4160,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1988 71),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1505,Z2227,(R u57 Z2927 57)⟩,⟨⟨Z896,Z3997,Z896,Z896⟩,Z1621,Z2382,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3403,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z978 84),Z4020,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1693,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u84 Z1196 84),Z4106,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1836,Z2649⟩,⟨⟨Z533,Z3859,Z533,Z533⟩,(R Z1400 u20 20),(R u112 Z2051 112),Z2817⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,(R u112 Z2262 112),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z4053,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1733,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z421,Z3713,Z421,Z421⟩,⟨Z1271,Z4123,Z1271,Z1271⟩,(R Z1875 u5 5),Z2681⟩,⟨⟨Z572,Z3895,Z572,Z572⟩,Z1417,(R Z2140 u58 58),Z2840⟩,⟨⟨(R u112 Z784 112),Z3967,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1561,(R Z2299 u61 61),(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3517,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4071,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1773,(R u54 Z2554 54)⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,⟨(R (R Z1320 u89 89) u122 122),Z4148,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u54 Z2704 54)⟩,⟨⟨Z633,Z3913,Z633,Z633⟩,(R Z1475 u89 89),(R Z2194 u59 59),(R u64 (R u54 Z2874 54) 64)⟩,⟨⟨(R Z866 u20 20),Z3985,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1586,(R u112 Z2357 112),Z3317⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3579,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1129 7),Z4088,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1809,Z2613⟩,⟨⟨Z500,Z3810,Z500,Z500⟩,⟨(R (R Z1370 u89 89) u123 123),Z4164,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1997 71),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z677 70),Z3931,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2237,(R u64 Z3069 64)⟩,⟨⟨Z916,Z4003,Z916,Z916⟩,Z1634,Z2396,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨(R u84 Z983 84),Z4025,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1701,(R u112 Z2462 112)⟩,⟨⟨(R u1 Z370 1),Z3658,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1204,Z4110,Z1204,Z1204⟩,Z1846,Z2655⟩,⟨⟨Z550,Z3863,Z550,Z550⟩,Z1405,(R u57 Z2070 57),Z2821⟩,⟨⟨(R u71 Z732 71),Z3953,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1537,(R u112 Z2266 112),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3470,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,Z1743,(R u57 Z2493 57)⟩,⟨⟨Z433,Z3719,Z433,Z433⟩,⟨Z1283,Z4128,Z1283,Z1283⟩,Z1886,Z2685⟩,⟨⟨Z578,Z3899,Z578,Z578⟩,(R u84 Z1421 84),Z2154,Z2849⟩,⟨⟨(R u1 Z800 1),Z3971,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1565,(R u125 Z2305 125),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z4075,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,Z2583⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,⟨Z1330,Z4152,Z1330,Z1330⟩,(R Z1952 u118 118),Z2713⟩,⟨⟨(R u6 Z648 6),Z3917,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1484,(R (R Z2217 u105 105) u123 123),Z2904⟩,⟨⟨(R u84 Z875 84),Z3989,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u64 Z1597 64),(R u112 Z2366 112),Z3321⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z4092,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1821,(R Z2619 u59 59)⟩,⟨⟨Z506,Z3823,Z506,Z506⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2003 71),(R u54 Z2768 54)⟩,⟨⟨(R u7 Z691 7),Z3935,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1517,(R u112 Z2250 112),Z3098⟩,⟨⟨Z924,Z4007,Z924,Z924⟩,(R Z1638 u128 128),(R Z2404 u48 48),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462271 ok2462271)
