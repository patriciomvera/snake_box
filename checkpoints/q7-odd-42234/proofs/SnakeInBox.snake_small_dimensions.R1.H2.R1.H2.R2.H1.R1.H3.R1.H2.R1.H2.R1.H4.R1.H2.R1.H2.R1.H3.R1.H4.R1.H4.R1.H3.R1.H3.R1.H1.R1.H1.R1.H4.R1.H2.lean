import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2453518 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1153052362061512880) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 122610245066907)) (node (node (lf 401425) (lf 8255266907) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 100067638165556) (lf 15906250925) (lf 15906250925)) (lf 141300197728433) (lf 122060556337312)) (node (node (lf 88520954929301) (lf 17249067261) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973740181) (lf 128658162139236) (lf 101716973740181) (lf 101716973740181)) (lf 57729259986953) (lf 1071984270166769830)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 114912858317001) (lf 15906726061))) (node (node (node (lf 1220741) (lf 2056403) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 69823216705591) (lf 14832853197)) (node (node (lf 14161240211) (lf 70926889492541) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (lf 13624729795) (lf 15504007363)) (node (node (lf 50031738707987) (lf 17249018049) (lf 50031738707987) (lf 50031738707987)) (lf 4353710855362368126998) (lf 1044949476249747592) (lf 128108608659657)) (node (node (lf 3422871587) (lf 11275378728) (lf 3422871587) (lf 3422871587)) (lf 1531963) (lf 1761491) (lf 61030076833871))) (node (node (node (lf 6198790635083801870468) (lf 8523800679) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 69825364451407)) (node (node (lf 6641530511650192507012) (lf 1139548160517701820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (lf 125907840344261) (lf 128108474425541)) (node (node (lf 2214830101) (lf 3162383) (lf 2214830101) (lf 2214830101)) (lf 855784546461073558) (lf 1053955576194228418) (lf 15638012073)) (node (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 9224227824150620029098) (lf 14094467220) (lf 140203773485287))) (node (node (node (lf 253969) (lf 4722911483302723125304) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 4722659250934043246624) (lf 122610245099679)) (node (node (lf 100615985488019) (lf 140204578693311) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 138551887888456) (lf 12550840499) (lf 12550840499)) (lf 118211393167559) (lf 61029808365607)) (node (node (lf 6375612447) (lf 3162411) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 8707854109071898132676) (lf 9224444023324234498218)) (node (node (lf 8412526037914533249156) (lf 12214255623) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 118211661586583) (lf 17248936113)))) (node (node (node (node (lf 1204359) (lf 958563) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401632412) (lf 9224371956933029675162)) (node (node (lf 1450129) (lf 16980599019) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602264933595545776) (lf 140752254009504)) (node (node (lf 88520954912905) (lf 141304358969537) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 128658296356966) (lf 103916265447573) (lf 103916265447573)) (lf 3837319128084159954952) (lf 57731273498697)) (node (node (lf 10805829789) (lf 3219847) (lf 10805829789) (lf 10805829789)) (lf 136901614280873) (lf 14027448521) (lf 139104127639757))) (node (node (node (lf 73735) (lf 1728691) (lf 73735) (lf 73735)) (node (lf 3837174991453258285064) (lf 13422362641) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823216672799) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 4722929499901061201980) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (lf 8338874188302428700867) (lf 8634112179769926238370)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957911) (lf 58829979639883) (lf 15638257833)) (node (node (lf 15235063971) (lf 12482723845) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 14698602707) (lf 69826438291535))) (node (node (node (lf 368657) (lf 7986798647) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 12913148743045081579550)) (node (node (lf 30238650343447) (lf 70927023726655) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (lf 1630279) (lf 130307766132901)) (node (node (lf 10537361557) (lf 3326223) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 5436448837) (lf 61030211084331)) (node (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (lf 9224227823600260169882) (lf 52232775721031) (lf 140203773485231))) (node (node (node (lf 1302673) (lf 140754200363192) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 100066832859176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 140202699579551)) (node (node (lf 6715326495144419672198) (lf 1153061709118423230) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 126458199326806) (lf 12282388643) (lf 12282388643)) (lf 127007486173379) (lf 4353927054535982366758)) (node (node (lf 10805829787) (lf 3244337) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 14027448519) (lf 9224444022773874507946)) (node (node (lf 30239321546787) (lf 12885426183) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472891) (lf 118211594469526) (lf 15906709681)))) (node (node (node (node (lf 1597587) (lf 974947) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 10200743953) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244535) (lf 1810525)) (node (node (lf 10134659219) (lf 17114816731) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 128654940913716) (lf 7449485359) (lf 7449485359)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 720660063086346376) (lf 17249050873) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163571348) (lf 136355146301546) (lf 846777897163571348) (lf 846777897163571348)) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 106113677893785) (lf 3309953) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 1712333) (lf 15906676909))) (node (node (node (lf 1122439) (lf 8121131061) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 14630920282) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 16980353229)) (node (node (lf 10268876947) (lf 139105067180253) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530505183301) (lf 59930430971941)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (lf 105015642841255) (lf 120410282221763) (lf 16712016101)) (node (node (lf 12013887651) (lf 13422862408) (lf 12013887651) (lf 12013887651)) (lf 103916399648923) (lf 14698569875) (lf 17114718443))) (node (node (node (lf 1417361) (lf 70926621139033) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 102264782405656) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588751483038) (lf 14967070879)) (node (node (lf 47832447049751) (lf 4686022498755334094910) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (lf 56630151028807) (lf 1062977070778040484)) (node (node (lf 12684894365) (lf 3178785) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 14832738507) (lf 131407546245323)) (node (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504365) (lf 52232641470487) (lf 16040960233))) (node (node (node (lf 1433735) (lf 2056315) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 117659019165736) (lf 3288703013) (lf 3288703013)) (lf 141300197744825) (lf 14967087265)) (node (node (lf 1253401) (lf 70927023841401) (lf 1253401) (lf 1253401)) (node (lf 6863008549520194945170) (lf 139652339056726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 10671579287) (lf 3342673) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 14966972619) (lf 68726792478797)) (node (node (lf 56628540153895) (lf 14362001415) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 48934106505241) (lf 17248886993)))) (node (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 12080021521) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956079) (lf 1810651)) (node (node (lf 10403111059) (lf 16846119099) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (lf 13356277955) (lf 15772459235)) (node (node (lf 828750302635262088) (lf 17249050817) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (lf 1044949476249747652) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 1106053) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433594008) (lf 5839151171) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 8523817079) (lf 1122313) (lf 1122313)) (node (lf 101716168335497) (lf 15436226662) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117039) (lf 1826911)) (node (node (lf 99516339658901) (lf 139104127525053) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 126456320278586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13758931139) (lf 3984965149814424109092)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530086) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 14832672917) (lf 16040911055))) (node (node (node (lf 1417373) (lf 4722911483303528562776) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 119856968712216) (lf 129204227498147) (lf 129204227498147)) (lf 70922862469153) (lf 17114587343)) (node (node (lf 118207768879251) (lf 141304358887615) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (lf 98530627489893313900199942) (lf 1892455)) (node (node (lf 14832607389) (lf 3162407) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 15906513101) (lf 131407411962027)) (node (node (lf 125906229469349) (lf 11274616839) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 4353854988144777674774) (lf 17248936169))) (node (node (node (lf 1695919) (lf 8389615675) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 106115557171377) (lf 17248788689)) (node (node (lf 2066179465188917542920) (lf 1729453183866994752) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 4279914871868140961812) (lf 136354072559706) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 1646665) (lf 131407143297191)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 16040845519) (lf 13429720636300764741676)) (node (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472885) (lf 1794139) (lf 1153052362330144976))))) (node (node (node (node (node (lf 1204357) (lf 1153051262549885104) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 15704580202) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 122610245001371)) (node (node (lf 663569) (lf 8255266875) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 141300197728417) (lf 140752388325536)) (node (node (lf 84122774184073) (lf 141304359002305) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995733) (lf 136354743648356) (lf 103915996995733) (lf 103915996995733)) (lf 3837283095438648967176) (lf 1071983720075411622)) (node (node (lf 35736342732825) (lf 3342703) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703129) (lf 14027448525) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 2056371) (lf 1351813) (lf 1351813)) (node (lf 2066251531580122365960) (lf 12483436602) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823216705583) (lf 16980353243)) (node (node (lf 7748434236364146507923) (lf 68726792364093) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (lf 14161600707) (lf 15504007331)) (node (node (lf 87421711769747) (lf 2105537) (lf 87421711769747) (lf 87421711769747)) (lf 4353683833214512447510) (lf 1044949476249731208) (lf 128108608659625)) (node (node (lf 11208532131) (lf 12080685108) (lf 11208532131) (lf 11208532131)) (lf 4501284810151336230954) (lf 1794259) (lf 61030076833839))) (node (node (node (lf 7379382255801213173892) (lf 8523800663) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 69825364451359)) (node (node (lf 1237015) (lf 1153060608667254972) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 109964048269376) (lf 12953460911) (lf 12953460911)) (lf 15369576645) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3211535) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 1053962173398221003) (lf 136904835670185)) (node (node (lf 55528894308389) (lf 15704563818) (lf 55528894308389) (lf 55528894308389)) (lf 9224227824150620029082) (lf 120960373522580) (lf 131407411994831))) (node (node (node (lf 385041) (lf 4722911482203211497528) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 4722659249834531618848) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 140203773386943) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 139651399532616) (lf 12148170915) (lf 12148170915)) (lf 127007486189767) (lf 4353927054535982596166)) (node (node (lf 6375596055) (lf 3195179) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 6375989319) (lf 8781713157805590528170)) (node (node (lf 8412526040113556504708) (lf 12214919222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187765) (lf 122609976533143) (lf 16040730801)))) (node (node (node (node (lf 1335431) (lf 958547) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 9298010295745849426076) (lf 9224371956933029609626)) (node (node (lf 1712273) (lf 16980599003) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 101715631349909) (lf 2105599) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 136354877866086) (lf 101716973625493) (lf 101716973625493)) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 106113677910169) (lf 3178881) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 1712335) (lf 139104127639725))) (node (node (node (lf 188423) (lf 137454121795762) (lf 188423) (lf 188423)) (node (lf 3837174995301750325256) (lf 13422960712) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405495) (lf 1810637)) (node (node (lf 10182728842672787832836) (lf 4722929499900524331068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 1613893) (lf 1876069)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 11476983971) (lf 12483338298) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 14430134467) (lf 69826438291503))) (node (node (node (lf 630801) (lf 7986667575) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 14967070935)) (node (node (lf 47830836387863) (lf 4722938507100450308190) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460905) (lf 126456722931776) (lf 12953460905) (lf 12953460905)) (lf 47833655337027) (lf 128108474179749)) (node (node (lf 12684861595) (lf 3227925) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 7315628109) (lf 4501501009324950700106)) (node (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 52232775720983) (lf 140203773452495))) (node (node (node (lf 1433745) (lf 17181909176) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 102265856147496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744829) (lf 9371950412022486253726)) (node (node (lf 7895918115861830975622) (lf 1153061708313116862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 128657222615126) (lf 12282388627) (lf 12282388627)) (lf 127008023044291) (lf 4353927053985891008550)) (node (node (lf 10805829783) (lf 3326257) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 14966989007) (lf 1941613)) (node (node (lf 56627600613411) (lf 12886007872) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 122060220711062) (lf 17248919761)))) (node (node (node (node (lf 1597603) (lf 974899) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 10201735192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244511) (lf 68725718605901)) (node (node (lf 10403094675) (lf 17114816699) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 1597507) (lf 7181492323)) (node (node (lf 828750302635278484) (lf 17249050873) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 828761849185206420) (lf 138554169589866) (lf 828761849185206420) (lf 828761849185206420)) (lf 114912455614601) (lf 66527500738633)) (node (node (lf 10805813401) (lf 3342721) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 1712329) (lf 16980484301))) (node (node (node (lf 1237127) (lf 8389566565) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 15301640209) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 16980353181)) (node (node (lf 99516339626131) (lf 139105067180221) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (lf 112713432342723) (lf 59930162274341)) (node (node (lf 120409073901723) (lf 3293449) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841239) (lf 129206375243971) (lf 15638241481)) (node (node (lf 15235113123) (lf 14362386518) (lf 15235113123) (lf 15235113123)) (lf 103916399583387) (lf 14832787653) (lf 16040943823))) (node (node (node (lf 1679505) (lf 70926621139001) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 105563317338136) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 14967038159)) (node (node (lf 84023517438318590189256710) (lf 141304358985951) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 139650862661696) (lf 3959857203) (lf 3959857203)) (lf 56630687899719) (lf 1044961022799544484)) (node (node (lf 14832378013) (lf 3178789) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 15906480331) (lf 131407546245291)) (node (node (lf 125906229436579) (lf 1187975) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 4353854988144777773126) (lf 17248936173))) (node (node (node (lf 1695879) (lf 8523849851) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (lf 106115691323553) (lf 17248805073)) (node (node (lf 48930482233367) (lf 70927023841345) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 12819095707) (lf 3178841) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 16040714443) (lf 68726792478765)) (node (node (lf 56628540137507) (lf 14362402902) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 66526426882073) (lf 17248886961)))) (node (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 12080783412) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 14832853197)) (node (node (lf 12013723795) (lf 9372081034554964132026) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (lf 13624713411) (lf 15369789635)) (node (node (lf 1269787) (lf 17249050817) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 139654889193596) (lf 34638441930791) (lf 34638441930791)) (lf 936859236700815496) (lf 13282196222757367775272)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 9150418326558640242840) (lf 5839151123) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 8121147495) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117023) (lf 52232909938767)) (node (node (lf 10537345173) (lf 1153060609606910172) (lf 10537345173) (lf 10537345173)) (node (lf 106114751783085) (lf 128655343566906) (lf 106114751783085) (lf 106114751783085)) (lf 125907840311491) (lf 4280113054993776934948)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552530070) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 138001528610971) (lf 14765670596) (lf 16040911023))) (node (node (node (lf 1679517) (lf 4722911483303528562744) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 125354526933016) (lf 129205167038635) (lf 129205167038635)) (lf 2398355985748246003744) (lf 17114587295)) (node (node (lf 100615985504407) (lf 141304358756543) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405347) (lf 126457259802696) (lf 3691405347) (lf 3691405347)) (lf 113812943986883) (lf 57731273482279)) (node (node (lf 8117414157133615939732) (lf 3211559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 14832738501) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 11275395112) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 4353854987594686316566) (lf 16040927441))) (node (node (node (lf 927837191354318982) (lf 8523833451) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 106115557171361) (lf 14832771233)) (node (node (lf 3246879172297385738248) (lf 1729453183866961984) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 4279896855820162596884) (lf 138553095848026) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 48933166964805) (lf 1071984270166999238)) (node (node (lf 14966841503) (lf 3178857) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 8781650092566125297862) (lf 15906726117)) (node (node (lf 88859811120685952352403462) (lf 15301927012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139101174472877) (lf 122610379350219) (lf 1153052362330144944))))) (node (node (node (node (node (lf 1335429) (lf 974965) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 16643981319) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401697964) (lf 9224371956933029675210)) (node (node (lf 1187977) (lf 8255135803) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 105565196386356) (lf 15906218149) (lf 15906218149)) (lf 106115288670369) (lf 1153043565163184288)) (node (node (lf 101715094462613) (lf 17249067257) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 138553766936676) (lf 99517816152213) (lf 99517816152213)) (lf 3837319124235667931144) (lf 1908841)) (node (node (lf 10625473221738958618640) (lf 3252619) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136902151184565) (lf 14027448525) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 3837174995301750325284) (lf 12885426193) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823216705567) (lf 14832853149)) (node (node (lf 1220629) (lf 4722929499901061333084) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 15235342531) (lf 15772442819)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (lf 4353710855362368028694) (lf 1663051) (lf 16712016103)) (node (node (lf 11476967587) (lf 12214255621) (lf 11476967587) (lf 11476967587)) (lf 4501284810151336230938) (lf 1728707) (lf 69826438324303))) (node (node (node (lf 7379454313395251101828) (lf 8523800631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 69825364418639)) (node (node (lf 30238247673875) (lf 2089087) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 15369609413) (lf 125909316706469)) (node (node (lf 6241361941) (lf 3244303) (lf 6241361941) (lf 6241361941)) (lf 35737953558581) (lf 1053962173263995074) (lf 9150634525732254580904)) (node (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 9224227824150619963546) (lf 14765555860) (lf 131407411994799))) (node (node (node (lf 647185) (lf 141303956185273) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 140202699612319)) (node (node (lf 118209782145171) (lf 1153061709118554334) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 127008023060679) (lf 4353927054535982596134)) (node (node (lf 6375858207) (lf 3309867) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 7449862223) (lf 9224444023324234301610)) (node (node (lf 8412526040113757855876) (lf 12482723847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187757) (lf 122060220809414) (lf 17248919785)))) (node (node (node (node (lf 1597575) (lf 958515) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808193998979228) (lf 9224362949183415074970)) (node (node (lf 1543675923) (lf 16980598971) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 101715094446217) (lf 17249067201) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (lf 128106595147973) (lf 66527500755017)) (node (node (lf 10805829785) (lf 3211649) (lf 10805829785) (lf 10805829785)) (lf 106115288604825) (lf 14027432137) (lf 16980484325))) (node (node (node (lf 319495) (lf 8389599349) (lf 319495) (lf 319495)) (node (lf 3837174995301750308872) (lf 14362001425) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405487) (lf 2072797)) (node (node (lf 86321931657363) (lf 4612235521360850026556) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 139650191573046) (lf 16040452263) (lf 16040452263)) (lf 55530236715075) (lf 59930430972003)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091735) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 12013854883) (lf 12885426181) (lf 12013854883) (lf 12013854883)) (lf 138001528627387) (lf 14430134419) (lf 13503516619794991923246))) (node (node (node (lf 368669) (lf 2039929) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 14967070927)) (node (node (lf 47832447000599) (lf 4722938507100450308158) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 128655746220096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56629748359235) (lf 130307497435301)) (node (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 14027432139) (lf 4501501009324950700074)) (node (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026805) (lf 48934106488855) (lf 140203773452463))) (node (node (node (lf 1695889) (lf 16712007864) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 105564391079976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389105) (lf 14967087313)) (node (node (lf 7896026205551489900678) (lf 1148555359906676926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 127008023109831) (lf 128108608643271)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 16040730831) (lf 68726792478821)) (node (node (lf 30239724216359) (lf 13422362631) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 999917328870719638) (lf 17248919729)))) (node (node (node (node (lf 873787397950718084) (lf 1007667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322021408760414342) (lf 11274616849) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823350956091) (lf 68725718605853)) (node (node (lf 12013707411) (lf 16846250203) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 4765294659) (lf 6913024035)) (node (node (lf 828746454143238280) (lf 141304224751809) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846776247694688404) (lf 139653681234026) (lf 846776247694688404) (lf 846776247694688404)) (lf 128107132035269) (lf 66527500738601)) (node (node (lf 12953329821) (lf 1105925) (lf 12953329821) (lf 12953329821)) (lf 7084382990303170461848) (lf 1728595) (lf 16980484269))) (node (node (node (lf 1368199) (lf 8389566517) (lf 1368199) (lf 1368199)) (node (lf 97318121824393) (lf 15302008932) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372703) (lf 16980353229)) (node (node (lf 10537312403) (lf 139105067049149) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 119859250413626) (lf 35737416605737) (lf 35737416605737)) (lf 13490495683) (lf 4280131071041755430980)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 129207314784459) (lf 15638241449)) (node (node (lf 8338730055520019054755) (lf 14630469637) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276715) (lf 14832787605) (lf 16040943791))) (node (node (node (lf 1286277) (lf 70926621024345) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 17114587351)) (node (node (lf 87421443301523) (lf 141304358985919) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 117661166649416) (lf 3557187619) (lf 3557187619)) (lf 56630687883331) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 14027432133) (lf 130307900137643)) (node (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 4353854988144777773078) (lf 16040960209))) (node (node (node (lf 1433759) (lf 8389615723) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 141300197744817) (lf 14966988961)) (node (node (lf 31337759301641) (lf 70927023808577) (lf 31337759301641) (lf 31337759301641)) (node (lf 2213861519564692815892) (lf 126458467762266) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 8486466157489772093574) (lf 131407143526599)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 14966972615) (lf 68726792429645)) (node (node (lf 56628540203047) (lf 14630469639) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 66526426767385) (lf 15638077617)))) (node (node (node (node (lf 303109) (lf 4501537042519412064306) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 12214255633) (lf 26940786663461) (lf 26940786663461)) (lf 34638576148527) (lf 16980353243)) (node (node (lf 14161207443) (lf 2072701) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (lf 14161584323) (lf 15369789603)) (node (node (lf 50031738724379) (lf 2105593) (lf 50031738724379) (lf 50031738724379)) (lf 31339772698647) (lf 8560226109437932765320) (lf 15638257893)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 9150449853405433495704) (lf 6107586627) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 8121147479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 15704662122) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309487) (lf 69825364451415)) (node (node (lf 12147957909) (lf 1153060609606910140) (lf 12147957909) (lf 12147957909)) (node (lf 11879702701) (lf 136351925076026) (lf 11879702701) (lf 11879702701)) (lf 15369543875) (lf 4280131069392286416932)) (node (node (lf 981886983952621714) (lf 3293453) (lf 981886983952621714) (lf 981886983952621714)) (lf 828762948696850582) (lf 129207314768067) (lf 16712016073)) (node (node (lf 55528894275619) (lf 15435874309) (lf 55528894275619) (lf 55528894275619)) (lf 102816351084699) (lf 120960373522580) (lf 17114718415))) (node (node (node (lf 1679533) (lf 4722911483303528431672) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 126454038577176) (lf 102816082649251) (lf 102816082649251)) (lf 4722659250934311747632) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 140204578824415) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405331) (lf 128656283091016) (lf 3691405331) (lf 3691405331)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 15906480325) (lf 129207851638955)) (node (node (lf 6641602578041397330052) (lf 12080021511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311901) (lf 122609976631495) (lf 16040927409))) (node (node (node (lf 139273) (lf 8523833435) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 141300197728441) (lf 17248788641)) (node (node (lf 3246879176145877778440) (lf 141304359002361) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 4279914870218672078868) (lf 139652607492186) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 40136939708425) (lf 1071984270166999206)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 1712209) (lf 16980484331)) (node (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472861) (lf 121510733373595) (lf 1071986469257216176))))) (node (node (node (node (node (lf 1597573) (lf 1007733) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 16644104312) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401697948) (lf 8191345281055680184474)) (node (node (lf 1319057) (lf 17114833147) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 109963242962996) (lf 15906349229) (lf 15906349229)) (lf 7121298999747529801888) (lf 140752388227232)) (node (node (lf 88520954929289) (lf 17249067257) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447589) (lf 139653278580836) (lf 103916265447589) (lf 103916265447589)) (lf 3837319128084159971336) (lf 66527500755045)) (node (node (lf 10625612834976808796176) (lf 3187075) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 101716973658265) (lf 14027448521) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 1859763) (lf 1105927) (lf 1105927)) (node (lf 3837138962656239321096) (lf 12886089792) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 69823216672815) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 4722929499901061333052) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 15235375299) (lf 15772442787)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 4353710854812276670486) (lf 58829174300739) (lf 15638257865)) (node (node (lf 12013838499) (lf 12214902838) (lf 12013838499) (lf 12013838499)) (lf 4501275802401721630746) (lf 1728659) (lf 69826438324271))) (node (node (node (lf 237585) (lf 7986798679) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 70927023726687) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 119859653066816) (lf 11879686313) (lf 11879686313)) (lf 8412634141899923931268) (lf 130307766132933)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 1053962173398212802) (lf 1925227)) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9224218816401005428890) (lf 1761367) (lf 140203773485263))) (node (node (node (lf 9961593105864873607174) (lf 17181909224) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 98967321215016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 140202699579599)) (node (node (lf 118209782210711) (lf 1153061709118554302) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 125358687682646) (lf 12550856883) (lf 12550856883)) (lf 118211393151171) (lf 4353900032388126785574)) (node (node (lf 3468267126628559306774) (lf 3178801) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023593) (lf 14027448523) (lf 9224435015574619766954)) (node (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 106115557187741) (lf 122060220809366) (lf 15906709713)))) (node (node (node (node (lf 1335443) (lf 1007735) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 17046757502) (lf 127005875364007) (lf 127005875364007)) (lf 1564735) (lf 9224371956382669815962)) (node (node (lf 3422724115) (lf 17114816747) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 17249067201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571364) (lf 139653412798566) (lf 846777897163571364) (lf 846777897163571364)) (lf 110514274869385) (lf 66527500754985)) (node (node (lf 12953329823) (lf 3244417) (lf 12953329823) (lf 12953329823)) (lf 136902151184553) (lf 14027432137) (lf 15906676941))) (node (node (node (lf 581639) (lf 8121131109) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 14362484822) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 1810589)) (node (node (lf 99516071190675) (lf 4722929496601989447740) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 55530505150531) (lf 57731139264549)) (node (node (lf 102815008776339) (lf 3293443) (lf 102815008776339) (lf 102815008776339)) (lf 101717107859607) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 15235080355) (lf 12885991488) (lf 15235080355) (lf 15235080355)) (lf 103916399648939) (lf 14698569923) (lf 16040943847))) (node (node (node (lf 9887797121271134814212) (lf 70926621139049) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 100065759117336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548574) (lf 17114587355)) (node (node (lf 47832446984211) (lf 4722938507100450177086) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (lf 47834058006599) (lf 1062977070778040516)) (node (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 13758980293) (lf 4501501008774590709802)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311931) (lf 52232641470535) (lf 9372022478413690945710))) (node (node (node (lf 1302663) (lf 140754200363192) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 106115691389089) (lf 17248805085)) (node (node (lf 7896026205551422750854) (lf 2105473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 7896134315035445444742) (lf 131407277777095)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 13893198023) (lf 59930565189677)) (node (node (lf 56628003282983) (lf 13422878792) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 66526426882121) (lf 15906513073)))) (node (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 11275477032) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956087) (lf 1567303803656044572)) (node (node (lf 14161191059) (lf 16846250171) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (lf 5570601027) (lf 15504023779)) (node (node (lf 828750302635278472) (lf 2105597) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846777897163456660) (lf 138555109113976) (lf 846777897163456660) (lf 846777897163456660)) (lf 128106595131529) (lf 57731139051561)) (node (node (lf 12953329817) (lf 1089543) (lf 12953329817) (lf 12953329817)) (lf 9150449853405433594024) (lf 6107619411) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 7852564533) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 15435874321) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117047) (lf 16980353181)) (node (node (lf 12147925139) (lf 141304224653501) (lf 12147925139) (lf 12147925139)) (node (lf 11215841098488869093392) (lf 125356808634426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125907571876035) (lf 4280131071041755430948)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (lf 105015911276699) (lf 14161584277) (lf 17114718439))) (node (node (node (lf 1417349) (lf 66527500640313) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 14967038111)) (node (node (lf 100615582834835) (lf 141304358887647) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187603) (lf 119860189937736) (lf 3557187603) (lf 3557187603)) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 14832771277) (lf 131407411962059)) (node (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977645) (lf 4353827965996922093590) (lf 16040960177))) (node (node (node (lf 1695903) (lf 8389615707) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 141300197744801) (lf 17248805025)) (node (node (lf 48930482233365) (lf 70926889590849) (lf 48930482233365) (lf 48930482233365)) (node (lf 4279914871868140961828) (lf 128657491050586) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 16040714439) (lf 68726792429613)) (node (node (lf 88858040197222780681601030) (lf 14630838362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 1549287205854838808) (lf 17248690353)))) (node (node (node (node (lf 1122437) (lf 2056419) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 12215001142) (lf 31338833174565) (lf 31338833174565)) (lf 34638576148511) (lf 14832853149)) (node (node (lf 12013756563) (lf 70926889558125) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 15235326147) (lf 15772475619)) (node (node (lf 50031738740763) (lf 17249018049) (lf 50031738740763) (lf 50031738740763)) (lf 4353710855362368127014) (lf 1044945627757707400) (lf 136904835916005)) (node (node (lf 2886000675) (lf 10201636888) (lf 2886000675) (lf 2886000675)) (lf 9150449853405299277976) (lf 6107586579) (lf 69826438324327))) (node (node (node (lf 110512261243017) (lf 8121147447) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 16643981329) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 52232909938719)) (node (node (lf 12147990677) (lf 1153060609606779068) (lf 12147990677) (lf 12147990677)) (node (lf 106114751783081) (lf 138550948364346) (lf 106114751783081) (lf 106114751783081)) (lf 13758963909) (lf 4280131071041755185188)) (node (node (lf 1286173) (lf 3326221) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 981897982156300482) (lf 16712016041)) (node (node (lf 29140078370853) (lf 15436128358) (lf 29140078370853) (lf 29140078370853)) (lf 7010609527555859234970) (lf 14765670548) (lf 17114718383))) (node (node (node (lf 918828892453732484) (lf 4464643554372395663416) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 128653061865496) (lf 129204361715875) (lf 129204361715875)) (lf 4722659250934311747616) (lf 140202699612375)) (node (node (lf 118209782161559) (lf 140204578824383) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 136352864600136) (lf 12282405043) (lf 12282405043)) (lf 127007083520195) (lf 57731273252903)) (node (node (lf 4228128799) (lf 3309863) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 15906611405) (lf 9224444023324234498250)) (node (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 122609976631447) (lf 17248936145))) (node (node (node (lf 270353) (lf 8523833403) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 139649252048936) (lf 12685025453) (lf 12685025453)) (lf 106115557105825) (lf 140752388325584)) (node (node (lf 3246879176145877762056) (lf 17249067261) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4279914871868140847124) (lf 126459138850916) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 48933166964745) (lf 1044962122311188646)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 1513254010252525584) (lf 15906726093)) (node (node (lf 100616656707747) (lf 15436144742) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 138003542139035) (lf 1153052362329948336))))))
set_option maxRecDepth 524288 in
private def p2453518 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x249c4924d2789a6174a692c437091d348e04480871a42289c45288ad11e20f2c1ea8a49091a10c45114d2187b223dc4544c0d912a16a4606498180ce1eb44a389771301101e3b686b4880b101c02c84049a3f068c19783129a3b168c3044c01923234745ea87931801347645f88bd1a3718dc6354c6d8b2231b268cc09b01d1345e1ba8d15840e09225eac3fd17a9344e2ac85550d9d34463dd820b0df9343e1ba83389a17342c686c6310f2e22ea685cc091a0d34260ca86330d05341e45d88bd0c662f52682c8e511d210ec5c04cc189da3302681c55f00be18cc3cd4d01802613ac37d86ff0f76084267fc7bb100133f63828023004a26c43888717137e26ec67dc6970da533e667c87950f2618a402f83fd117d33e645d88bd07f618a267bcb5715b61c5c53b4b578e121c2c53746298c522d5a67ac43919e71efc4754cf18f7a16244004cef871a065c08b4ced87f20c42675c4e30df533a641285c099cf1edc37d4ce58e32338e1b3886099c3194c33f4cdf86ce216a66ec7270df9336e0f3822898df17bc6374cd98bde307a66bc87d119d311e0a9855f188d3356165848899a712dc3694cd190060a8c3fc4ccf858a092a666c1ff0679332e414833a99931c3442c4cc790fe233a662c653198713842f54cc18f721bea65fc83110b532f637e8cbb8e0a216a65cc79d119532de41f885a996b1c644304cb383ce0c7a658c9c10eda26e2657c28300bd32b638a885a9957105c18f4ca98f622dfa651c8451945329e1c5886c994b0e2c4354ca3882e233a650c1d90e6a1b4264fc415119d327626986e29937164c5d94c9986c630aa64bc1d90e6a1a643bd86d0992b02fc2df4c93870230925f6c38117d9324617083e3061d30ce1c082cb090d25e61ab8c32929325e4498c06712622522647c3d507492e7641a8b9c991b209c3b04c8b881e233a624c5a91891322624c84f098fb210463e4c8787de2302642c78f00bd320e387885a99030fe445f4c7f9072233a63ec7a9119531ee47a883910b531e63bd87fc98ef19544744c7587b2117a639c4c30d9d31c63c98795029e017a637c83d10b131b63c7880298d71e4c6234c69886e2fd2633c68d0dc5319626986bf8d1a1b9a35cc6b910121afa610c42b1841318e10386fc98c3210c4674c5f8aee200262ec66718b71f2c4724c5989ca1bea62bc7ab119931561038bd298a70aac03d4c518e4a219a627c6410f4a2342626c38510d5312e31c88ca9893192c2f34c478f2a017a622c73d10cd310e26186d2988313942f54c3f8f3e1baa61ec62b187712fc2dd4c3985b20c7a61bc743179d30d641f88f7185930ce41f8c2c986305ec2294c2f919e15944664c2d905a2172615c83110b930a629584a8984f0fe41b6848a984b0b2c2474c2387de0f0a610c2e70675307e41e885c983b0c3436a4c1b8c7a233a60cc37310d5305e2c587fe982b16ec41088ba9827131402f4c1185be0dcc19d4c0f879e22a2606c65d0a76183a605c4b90b7530263cc805e980f06941334c058f6e239a601c4eb0bd9300631a88ba97ff24844334bfd920e195434385e70bd616ac2b488670a2213c25fdc38510d12fe6449843116992fde31c85e697eb0b7c1b6833a97e7164c3434bf18caa179a5f7c70f04512fb6165849097d71e7437e4be98caa2e425f3c88717b12f7e2d18bde97cb20c417d4be38a7a183a5f0c01d00360bd25efc6190c112f761c78bdb859609225ecc7b711c92f5e31c88d097ab0fec02f4bd385be0dbc19e4bd1922a21aa5e7c38910d92f3647a8860979716845e4c4c30c5a16ea5e3c38103b2090a5e2c82f10bd2f0e41786ba978313443714bbf8b161a124aec98512b90bfe1bc886885eb0bd440682fe977b201440982fa97771edc3804bb986f221aa5dbc4e517552ed63998bb38986148a5d8c783111222f25d7c4e50dfd2eb642385970c76135c2e94bab8b4217a25d4c90f0caa1a1a5d3c2df06e60cf25d2c725174724744334ba19062217a5cfc7a10dc52e7616983d505ed2e6e478885a97331a3435b4b97920e21aa5cac0b70b7d2e4e1fa805e96ef15445bb4b918b42179a5c7c6d30da215743c8805e970315dc5c04b8d8f9a15dc03d4b8b84c61da25c4c8f1170f20e44664b858d1e1db43a54b838eda2dea5c0c2af00f52dfe48288e496fb1a8c00a4b7b906a0f6447988a696f307c43724b778aa622ea5bac829076218225b9c6a310552dc634e882a96df1ef447f88e496db07cc0fa8b3f967e00025b5c35110b52da62d3882a96cf029417d4b65878605ec3044b63826a18225b0c0cd06412d7e0f8831e96bb03342ea4b5b876a20aa5acc69f10552d5e313805e96ab0fcc3c44b538ec21da4143855300bd250e15581b4926f250c495c04f125624da492c92500012d46352853d0ecd2d3e000804f124a261c49a47898f161e2402f4b4d85c20f8c1e14b4b90620bda5a4c82716612d1e422842111992d161ec88a6968713942f24b41908e1b8a59fc067125226244a14b3d9286019a59cc11b16712cee47b885a967302940514b3785b22072431c49f09361d7a430c863100a218259ac2010dfd2cce06f85e89663081c37f4b2f897a1702596c1cb06252cae05e85c09653130c0ec86d2964f0d7454d4b2595362c8e1b38a6896432a742f78a9e963f2c7454d835d15012c761a583511509) (ReplayFast.packedGroup 6 0x2e6a6d9c1d91b661b42706c46b061d382e0458087123a1a1a704c4170641381e3ce88cc9c0b103c19c4e0385c2380634c8897105537fe455808b010e1a1c4778a450c2237fc5248839108221145208a39143e248438f8a2710da0dcc6d68a1a9bff22ac04580871bfb242c3434dfb8bea21826fac8ab0116021c3438a2f1bea20f44218a41120e29226fac8ab0116021c3438df51bf3242c5244df59156022c04386871bee18b4455808b010e1a1c5188a4510ee28bc2cb863d1bf237cc51588ef11961e746fa4df9905a37de48e8a409beb17bc42c85d30e0a1c342648a390d2e1bea6f9c733176537c627585e49bdf022c04386869767022c0428bb29bdb221c4724deb85c220aa6f4c91310cd30d661a8a1a9bcf24043434de5922e1a1a6f1c78d011602244888731100537862618a2a9bbf16842f24ddd8d2e076439186d29bb710544664dd985a60be26ebc68f0d6d25164a280669bab134c2eb4dd3881e23426e8c71d0d9d35e604580890e0a35e26e7c79d0ffd37363cf88ca9b9310844674dc1905e1ada493c36b124e285a6dac5a1168535ce6b98a389b53146c5154d7d8f6223b26b9c697146934a643a88a89a4718444574cbb90ee2292632c8791a5130d61a883691afa287c50980d7017a35ca607c5a3105522ae33788aa94470d4461a48af90f2303a455cd230c5a29146d48cbb145e18444558a271446287c6328a4110ce1cc451a8833115e18b452283d91832286a632ca45011602244168dc10f6228f443a8db5105a31926e0c82d011602244008c658e0a20f442c885b0bde0d9c6e74a238c2232ec5178da90c5a348c522808b0112288c5208c651ba22002632ca450f6237445228a3d10ea20b46e04a2394461e743db8dc91472319450b8dcb8e7e219a632c84b03e2219c38286e49447212c045808918ca2002455ca45011602240438dcd1b96123c24888e308620f2c3ff8a230ed621e44554dd18e0a212c416885910b617bc1aa8dcf94561d0450b4dcb86860e141c18dca9b9b29140458089143620d46e688e308621ffc511876b10f20f544564dcd9436291441a8089010e12341e588af8116022445488af10ea1dac51e87b10ffd372e5208a131b8f20b46d7c5f3183d348e3168a451b5232ec517861111de36bc52088f7105a289c30c8a3110ee371c1a1882d107a022c0448dcb1436348c3b588030ffe1c143d8885f147a17bc3b68a2b0e6628d26e5c343107a0e0c1c08a13142e17cc42f87191b7a28aa6e4c7b70f6228e43498a3c9b8f21dc0458089010e123c24888e307961ffc6e2c76b115936be4778daf10d5370e43a88ac9b5f23bc4338cbb145e36bc4238725147136ee0e182289b5f23bc4338cbb145e18e430c8a310b2e319450f837f14261c9439e8a391456134c2f885d298cb1c1439f87250e7a1cc450b8a39145628d40f88c649b5332ec03680690c3219aa65dc655149218b45228daf143e32ec47788f111e6290451388670e7e1c9439e8c4d10d61c143988a17147228ac50d8343072228d40f881c3142634ae01d8228997719bc6958cbb10d6290265dc66f1b5e287c6d486550c5a291452486111b7632ea695c66f1b5e36a432a862d148a292431c8611068634ac5208cbb905a32ec4398dc1811602246da4d2b943e219c6958731146934ae41988730112021c4678ca3081e289c695848c9b7f0b841e14dbd8116021438287150a46130c51a4dbb810e02141a1834b06ae36e650d8a131b6f02f408c4daf8caa29243168a451b5218e46d78a4111e236dc1a18d7f144e19bc4398089010e322c2474db78caa18b45228daf148220b452488f110e636a4308808b01122e6c382866f1b6b200c6d9c76b114936be6d78db18cde21aa6d7c655149218b452288730c220de41b98a27143623cc6d6c3d91b5720d44544da98caa292441c8841148228e43378c509b4f1a4c3714da585a60f3417b4da385a20bda6d0c1f10449367e17383c09b3b103c2304d6b899235aa6cdc0b7062935fe043808506860d441b48d7f143d366606f8baa9b2f1c1c42d4d95872e02f41ce4d93906e070c5cc4d9183861aea6c7c75907913636045808912221c944004d8b8ed61ad26c4c2d11039361e0e182f69b0b070c35c4d838d1a20726c0c0df06ee045a6bfca1301be045a693c8471a4d2df64e9899d0d422df26bec087010a0d0c1b48d7b822e284a6bcc80110061edc3c68a390e0e28d26bbc1c305f535d60e182f496bb212c5ae4d73810e021403489d301d603bc1b881189ae321ac232806b00d20fbc60c844a9adf1db435b4d6d835220aa6b5c79d0dc5249e044808506860d5c4934d69903e359e10687029acb083437f4d639116187445f4d61910e23fc45e4d5f910e23fc45d4d5d89a6356e3cf86e29ab3224c4734d5785b20c826aac37305be0c3a6a9c36501f53546417883b0e0e21626a7c79f0dc935361b684909a970dac4304d498c22170a6a1c82f10ea350a258c4b10d69351e25684cb0a0935163b688ac9a8723dc6a0c76d114d34fe0f886e6966f220c59b4d3d819a03f24adc00112b624a64c48928926f24dc0334d3b819a0c8a69cc2d1064134de43d879f082e2e1a69ac0a905f134ce1e6845e9a6320ec42f4d2f83ce1b92696c35d05a60f345a54935926a013a695c3cb115134a61ea88a8924f09241038a1e924b)) (q (ReplayFast.packedGroup 6 0xd5c77f4ea3912e3a8a680c00d1a012db60168b6c9e63221c4154c47810e311a744c0371d11341601b8d0499f3246467c4b8390ea2e0a646c89719193b9641a8ee49df71a6477d4e8b90963a2a68fc2e91a3d348641a8d209a8320cc6a04d3791ea34da61fc693187d2e6e41c8b9a9e5f223445f4e87806e3a1a749c2e91d2539ee1bb8e7a98cb20d46324c2385c2308a6c9c70b1b2535e647f8d789a23223c70b4cf5921a33d2684c6a31a212e3648d8d0896df00dc5c640d38056034a15cc08105710ade04082b6830f01fc0c3418580fe0612055c01b0155071e00e81c683f300b40fc41f7805a07da0fdc02d03f5136601784d8807b221c5b74019803200f22bfc0830afd2dd64118b749e5b223c5ac4b7b90e62dea5c4c87317112e1643a8b849d9309dc7644ea7870a324273cc3811d4d32a64478ca8991300dc6444d198066346227bc03709ed13be01b84ee89e700dc27944f5806e13d2278c03709e1011601880448183008406042cd81120b320ccc087033101060188040808700c40214b81806e2e02074c03301d103ae01980ea81db00cc0764217806a085a108c035042103be01980ee83cb008c0f24215806a085210cc0350431084e01a821296a322545a844c7804a131a0f1c02303c5077e01181de83c3008c0f041dd80460772725c54f1c9539de73c8e769dff20fc77f4f2b8be62d72794c2e71d3d3c9e02e840c9e4b00fc08b4f238a761812790c4ed0e053c7e0cb86889e3b134c31e85971c813c6e3be88bc9e3322341f48c4709213c5e0c884909e2b15e42b588009e271fec2b688029e23103c7854f0f8a761a7c3e1875e9e1b00fc2904f0b90e62332784c6390d013c1e01f81189e0b075c1254f038c7a232a780c76b114d3bfe2f9885c9dfb051c2454efb8f0a1d7c2a786ce9df305d41e14ef78b221a12623c8bd188e22fa77ac77f0f02017a779c25b078125064a080669de314bc3af4eef84f6099a776c65911d53bae2698da69dd30f844544ee785360a6418f4ee581520f8417c4145828a0be2771c1a5078124f6027897712793b8631e8edf8b2e174a76ec1570d013b6e3b586d49db31fec2ac88009daf1ce44364ed5832a1232769c873114d24a64948000991b32341e04ed184c20f02767c0a505f13b362f9885e9d97065c2474ec9834a078a763c03f021d3b160d681ab07813b0e01f85229d8309dc1e04ebf83ce0c8a75ec84903e61a543724ebb8b1a1a0275cc8210bcd3ade62485e70b5a04e275ac26307813ace26e85e4999317bc6644eb18e7e21a2757c74310d93ab632985e49d5714e42544ea99246164c4004ea783b23242752c4c10d9d3a8e1e483c102962d4a642c79119093a8644a87609d3f081c19c4e9d968e233474dc41515353a6674c884510962bc274cca9f10862ab274bc83d107e2a7a74acb0f10862ba2749c20d06813a462d18623117e3474302828702962ddc02f4e8f90162014745444f82ee05ec5c8444d889e01d42264e8d8c8e233a6b2c6a31ac93a2e06685f10bad3a2627785690aee1ff2743c43f17013a16318863300bd3a0e23e846b06713a0602d805d080539fe0bd84509cfb20ec4178d969cf710d406d833a9cf3224444c8ac09cef2bf44498ab49ceb1a4c40e4e7395760f3c5664e718d261b92737c2d91cdb104418f4e6b839a1b42734c2d91ccf21245af4e6580761412731c8490dc53986398886698a700d46294e5f8f7e110c4734e5985821efc4004d71804200942e04bfd920a221c6b88e590f7a1efc3db8e5f00f619a4474816d02ee2ff272fc033006e2eaa72ec7310dad396e13f84029cb3221c4828e578caa23926f1c2d305a22a626c6c5a10b7d35c644389050112022c7098de31abe28d43b58e5711ce36344008a390e0a1cfc50b8d711b26286a6b8ce131ae222fa72bc9050fa2219a72ac1770bd9394e2cb881c9ca31a343478b08966f212c59b4e4f83861ada4a0c98712813936169881c9c97126c2a04e49804205546354e47814a03ea722c021004a170a721c2d305ed390642385d291fb23f46f64e3f85a22d8271ec90510cd38b643a8e2c9c7721cc4524e3989561ad26d4c08b010a13242698da89c6f0c2c3694e35913238ce173882a9c6321fc5a34e2f921221aa716c76d114938ae48f8c509c53247c6264e278eba183a712c8731b59388e346870b1b2131e663c8a349c4302dc1884e1f90f6233270ec75d0791386e04f81369c331a5c70a4e178f82239270ac2df1055384e30c8db29c230e342434e0b8c3a36ce3168db297cf23fc5f34df38b2e360a6d9c8ab0116021c3438db3186b248c48e8a2714820d746bf8c349b6722ac04580870d0e24745208df30e0a22ac04580870d0e23bc5188a4510ee36cc51a88330c221c1c51c88a51bff022c044876b0eda1ff43d78a3c9be722ac04580870d0e37cc6fb4df584021bf26f9c8ab0116021c3438db3146a29146f988391bf137ce04580870d0e23bc419885a9b6722ac04580870d0e37e43168a31148a21dc6fa88ab1c1618444558dff1b6628e452085a10116021c3438a4513a601b42f28923144e35fc7088df309e1384641684dd14561c345cd4db38b42022c0438687148a17942728a2b1c22286c38e8db29c23022c043868711de36b4707c923144d36ce34b8a45148220b44778923144e35fc6d98a170e32) (ReplayFast.packedGroup 6 0x1b3a055c94b015541be175882aa0db1c7434b878d0da141ae588868f160541a60618320a0cf0ba4832c6a71055418e0ba860ca0c3083c381505f84120ce282ec1490126030282dc1490b8505161698144a0b31c8462c4ccb81be332c7ee43d38f0623020a2c3d3028934d616983d31a69281e3bb8a069f970b647e550578e1e278a82aca1b001200340058994a0a71a5c6395051898633ea4bac5a10b8124be346870b0d75185e30b892f12e9413e005897ea09b002c4e9504b9422412606180fca08f1cc417f50458592200a821c79f1615410606f833b17560cfc17482eb0b76126401a503f8b7e40f63088c64a077130c36b503981be045281bc5a30b7d40d626185ba837306e45a75033897a16ea818c5690ff140be3228c7ca05b1a3c548502b8f3a38c2814c88b117e22f43cc8628a04f1c9c62c50258d321b42811c1ab04c9408619088cf17ef030c5fb501f83ce089280ecad308222ab280dc3cd05f140666bb8b06a02f0ba417589d0a02b037c80850138b52403c10685ed0cba400a808c4e50bd1403e10684ed2005403603e80810459402e0f38d4e87a30f440df8e42a0131a9c12c8ea0a00f0334525500582de1232801c00d001200d27fec6970ef63ff2800c6990f0e1b527ffc6971ffb1c743684ffb8386390a7fcc2f91fef02942df4ff58f1222f2748c5711c9539164458623117e22ec14385a31c8a3a447f9815500be2ddc30680931ec93fce2d186230b7d3fc63d786fa9fdf1c7c67d4fed81be044a7f5c63901862e427f4c59f12593f9e7d5885a9fcb28dc4fe89369fc71c6456c4fe186c2216a7efc5a11fbb037c2f34fdb8e32216a7ecc1b71a593f5e36986cf050a07727eac0df06753f4e0f88d4e9fa32ab46118ad29f9f0f2c4614fcd8e6e219a7e5c42106413f262bb84ee9f8f169425e84a88847109421189369f8b209c19d4fc38e4a21a27e0c86b06f20dfc5294fbf86fe21aa395c72b10cd3ede347881c9a0f22247db86370c6a1e246834fbd98462a82518ca31001a0024005896c9f771cac1bf88689f7321fc4428afc9f6f222445d88bf07fa1e227dac2e904253ece1c8886a9f632ddc254855d0ab622ea7d7c3cb1c853eb67d6836706ba299a7d6ca6d06c22a127d5cfab06aa0d845404fab94ce0d2c5344fa986c2217267cc3cd19f13d8643f887d15693a6e74d8f609f4f09543b24fa58cce19a40064fa38ad615d42904fa19eee12942f44f9f88220f3c22e4f9d84c63a8a7cdc0bf07ee0c427ccc0cd0bb13e5e7cb8a6906d6293a7cbc35706aa292a7cacaa70eda2a8a7c9c859107220fc5564f9182ea04e27c7cb070e2a29fa7c6cc8500be3e2e26286d49f130aa415681b49f0f082c3814f85960627bc5884f8384c63bd43b04f819dea1d7a7bfc0790ae23df63b48c3f04c93dee39386fa9ef321e443a8aba9eef00dc01985e89eeb05e40764f738be22d727b8c5710a8d3dbe2ba84f69edb21dc43a8af69a9f1a4c4208d4e9ed73d8474d8dc910822a927b4c41508422a6a74dc8cf1b923a6a7b1cf631ecf2c543b68b069ecb05d409b4f63962a3d7c58344079ca2101a7b0caaf19462a627afc68f0d6937264228dc89a7f2c1c53f8b0f155a1a344248d3e9ebb008c01083129eb71a9c171882a9eb31f643f2875e9eaf21e44398ac09eab1694352882a9ea705e40754f51897e146a7a7c4b50a353d360bc80ee9e971a8437d4f4985c620ac0d4830e9e8f0c4418b82e303bd3d1604280449e873d0c534834f14953d0e1b2834d149d3d0652c80cd15413cfe2e081570b752da61728b689e7b039419d4f3b90ee21e455a4f3984ea1d8279bc0bd0225342e00782e51a153cd61788033006a0cfa799c037006a1c0a507c1a5141d3c66526837f15013b260e18b9c9a832a8c1bf8a5a9a1702dc680c31306220a0c0ef45fb8b4614f429a85fb098e16ea67cc2d306b2361a664c73710d930fe3af827b0ed1308e4248a0a941f09dc0ee4a0b85b210441a68b5e940f07045cc4a0392323c624ffc83b199127ee48d8d0a93ef1a8468049f3911633e24f7c8751a81279e4208c3e93c720b45cd4015936600524efc9af13cd276e4d389e293af272c4ef49d3938e276a4e8c9cf13ad270e4e189d2936f26c44e84995934626524c4c99f1311261e4df8986930b26ec4c2497f934225fa4bbc9ab12ed25b64db896c93d72234611407b933a01ea4b5c99d12d5258e4cd89628063007c0184027932e009a4b0c01712c126660118ec8808b007c0224041803e0102021c01f0085006603e8029003101ee4cc807a801b003403d400b801601ea004c00900f500564f9801493cf27ac00a49e393c600524efca0b0029276e503801493af283c00a49d3940600524e8c9ef002926564ef80149313275c00a498793fe00524c2c9fb002925fe4ed801492ef279c00a496d93ee00524b5c9d30029258e4e8801480e301c400a406f80de005201bc037002900d601a8014806300c400a4027804e00524b0c995002901ce0398014806700cc00a404f92da013a4acc96d12d5019e4bb8066800325dc000493392ee24ca497c97f125d24b64c2892c92ab26144aa494f930a253a4a5c9851295251e4c48962927f261c4b0493b930e2562033c94700cd013e49f804e927324e4027492f9276013a000c92f000124b6496800097171a9c44b8b8a9dff))) (q (q (ReplayFast.packedGroup 6 0x272e41188271ef90f4625f9086808b002c006803280370e844e5889d0036101449183d50842103c45583d1207a3fec0228aa8a07b0f441d089cb113a006c202892311560f54210840f1546011681f8045207940fe1e883a11396227400d90f308090f461d089cb113a006c20289231156108420783d1207e2aa40228a60a07f0f441d089cb113a006c20289230842103c81f8f45218e2a748748a54a1eb065c08c50e986ee065c247811904fe055420550418e0a278a81fc3a1113a41042024bb58e662ed4261801f0b8a1b5c3178c8487a3272c81f83d09a6b190463e43d1938a319443f83d5114e1dac308835f05a634d45ce83d105f206dc0528fff21d216fa81fc0f10742272c44e801b080a21fc81f8fa90bea17cc56a85a107aa22741d08c65114e18443b585bf0b760554060840b01220a0c2f385e91ffe194c644503f924622ac078804107aa21fc63288a70c221dac81f5041924622ac2c983d510fe319445386110ed61a240cb8041207d40f65308a5b1ff70d847fd41038f5e1bf200dc9cb07aa1054207801b21363da45678ffb159243d45299041176a40f426190350b8a20a40868103067543d620a83d51ff62b2451380f100822ed4820d0c51585006e49189cb07aa1054210840f003643cc82090f51ff543ce49188ab139603c402090f306be3b2458190c515b143ce2c9835f1d922c0c4f18c2d0e0a1c3c2f9852115fe13945734fdb95fe3734580401b9246272c210840f00363f6c87990f5218a2aa48578a60a1eb0d0c1b0848b032e2982879ca9d215e2952878c021004a17127edc7330b26248c4558bb5003e01047ed819710061a24164862f0c56017a00dc9cb003643260108025219143be2c58ce0a1db17a4875c5751911438e2fa85f115d940fe49188ab0b261ccc290868910061fe48718577031e0b0c164800b03b9006e1af89cb07aa103c1698ee5173a006c1e882f9036e02947ed8fff207e43a61af83d510fe20942d086d10e0a319445389e30a96281451f8b0b15da40bc2114fdb924622ac642862f1fb543962fa8c2ca1c73ffc40187f90da20b0c2bb86990f9d272e20a8421139624748718aab17722b42871d0e3082a18b41e5891d215a43947b48fc110ce0d7c3988ffb1591439e25585baa1cb24744558bd50b221a2423d886aa1c7247445590ad214618b44618c6b10ce053c870c7e70d1143762628dd0a11312ac84450db8c7a2b9a022c19706ee123c13f840b02b2055434481190b26011286bc5910d11427e0cb8377023141065648aa3215e296a7edc923190a065486d4c59859212324e5c4150842103c4e589c714822c5c5548acf122e18b46008821104616fc62c8bd507fa1644344847b032e0cec638c0910181316648b88c321ba31aa4e5c9cb0c720d8420a82d318b23fec638885b0e321c3c57090d7161a18f46da8aee98e30d848714c5986c21054210840f195a0f2c31c836118b229145828fdb21c1316648b862d215a428c455868318e2230a4e5d09f06c23fec20a8421081e0b4c1d08c5921c6272c5558ad112464394531819706ee123c13f840b0c5e02ec3448683208242f4089858b01b619aa872c3611ff62c145228fdb81e201045da8fdb15c1438e48b862d215a22ac87188211ff1438e45d8c010f1a2b2262cc3611ff61054210840f18b2438431690e2a1c32aac5688a63124642ba62cc3611ff621fc7d4885b0be617d4382870f1972316286fc2c90ffd2ed62c98bb4a147245c851509f86c20f2c7d4885b0e0a1c64387871521be17e48708c590be6427c316862f1b66272c5868b0515c23214845509fa13e438e48b88bf215a22ac46188210f1a31ac2df80bb14b5438643f8cb898b331645868b0515de41645704c59922e18b445f88c3103e1e3457f8ad918b22b9a86fd0d121ae245c45f88c31116436286ec14f21b712343f78688a1b31e3457950d795f62c1484c8ae0a13f2c34582909f15c1435641090d3922e22fa868c62d0c322bea820c5a12081433650890cd1439433e4908fb2a19b24847df50cb92422ee27f6c19706ee3fb2864d03d0b89431e1b090c58e32278a861c1970d0543060a780c0a17f143424c84c6a17b168c30c85be929342b4683464992921922731c6930f3e398a85dc4a10ade13ba84bc5f1212d42e631584c693f722244fd87831c2622ea85bc24d074542d632b8653200542ce014802d1b7627e2604c797181142c680681c3146542be0cb8377091537be0a7868893f727ec34c87830046009436a48ab915637ba856c021004a18b42e248ab810e022c4558688a15718b46c650a9832e3602853c6931ab53fd64448ff4a14718b485150a5805e00ac2eb422d845a08a414682b893f722245d883fd13f5428e45f90a1904216fa84fc4c30d2e1c8467d8fd703461bf282cc69720b142760c7848ca1370d841ac8acea13318642d19034a12f134c37188170ba54256392886ca0bf0ba482f469583e230e20f5c69503d61b92849c5bb2123126c847c54f098d42367d6885aa1171c848294ce999d21b4a844c0a50b85421e2d085baa10b209436a50838b46188c81a43d391120f4a840c4ab0a0941fe2a7860ca0fb130c2e0507b9912170200dc01b003a0bf283cc415198d41de17582e913bd41d6345881ca0e70d7c69a83d1125541c67ef8a62a0c7418c302494b8ef6) (ReplayFast.packedGroup 6 0xc011831522c620b441789d7137643c46b888b92109458e89c8021004637144d18313000e0014001885d10b6458c4d08387238726248dfc5f32365458e38a918d137508864d3831f044246fc4e34221934e0c8418f8dc5134641d44d791390042008c18a83cb08be11748b1822110c147060038005000620b48b251bf9b8a268c4d391390042001c002800300460c4c1c4897f03e22e944df43d787ae0bdc138c27108b946f63088e24a3771ca437e51b984c20f228dbc881103946d62b186e29b8b000c00380051b8a46ce8c18014a3630b441a29068a35f0abc22951a5a0ea26bc4d3913900aa001c0028003081e104447488e712ee196432d864f234946b613084430791468e1ec88f308b906e60df81b884430acc0f3801f00461c141108245134134ce1a284111a6537160038005000642b44eb90f10c3225b443b8dc51ae11abe357885a9b8b468c4cf85c7235a43c43089075135e0f6441a89a705a20d140128007000a000c01188251a42271c17b839312fe070c4dd8dc50da946b6010801f0006045408c91ab82d603ba8d1d189234546a64678c2f0c91468e00380050006009401091a312da168c30c85bca347001c00280032346274c83a89af215a275c47b91a790ee36b28d2cf9100f60aa41e451a3a15a41d44d78003000a001c4eb82f301e200848788611217a25b443b8dad20ea23bc8cfc86b10ce1cfc1ca50a390d6219c39c8394a0eb428c4e389a720ea273c0128021000e001400191791242170485e89890b2a16844b68867136618f439e8f731361467648f873d10dd439641a88a6a1931cfc8a750a3a19244e401080232146268c1f18314a14743244d39075139e001c002800321ca25fc85189bb233a467c4eb51a18f4a25028cfc34b13c6463601280230e0a1c3c8c6519d800e0014001897f214626ec1f4888d2337246c3c688bca147001c00280032336275c1f480212145466e38a834b13c5465e42284290642058c46750e5a0ea273c8cb89a722ba26c4478834b108a001c0028003233243944c440c9908a10a40648320a3330e3487a515d8e82009400f915ca32f432400380050006275c44683e91232465631688bea327168c2e14cd59232335267ec025003e1c148ae8cfca323030c08850c98006001400390c922c9460e2d08d70a2ff108416c912ea2f30e4487a50c9935641d44d390c9134645fc8bc89c6a2ff269c83a90c91346273c8bf88f1105a211489c80250042001c00280030046216c38283131ae20e04412897f0da61c544dd50c9939e001c00280032306274c47890c8a31318448785183924221ac003800500060e3c4bf918317fe1cc476489baa1eb008400f90f4a307008400f8343069243d44cf5075934e44e40108007000a000c0119189232246544eb9183081e23842188439087601ec83a89a30626119418a50758006001c002866312da199c4d98597109615d44d5887905b220d48c99197138641d47bf519785b2207418f868b0d26079c38189bea30724348c491829e57165c7955183a306239a8cad1892322240c44388e7087210ec32c807aa32346248c8519386960d244e390fb133d46464868d71231f2084472518d99f626fa8c5c831069620fc42f5189a296460c8c3c43b121e461632d88e8a2f344e4010802322f1460e4108d70a2fb21240f8917d063d46061fc8314a2ff44e41a1834b22f545f689c8343068e45ee7ae89a2a2f30e141895177886223a28bac3e3078145ce442881c828711840a1845ca2e324046f643af875e09928b7c205057e0ac28b6c64f11d145ae1018433067d3b9e2138ee7170d45a61308760a2cf23dc8b2d0ad13ad458e0bf80c30042007c0798111133d376e43f8ddaa2c318b44eb515f8f5e409a8a7c01f0046453a8aec5930a45456e4188caca2b305ec0ba83c4a2af196401e51558cb601ea8a9d14b11c9454647a883906ba30aa8a7c2cb0495453630888a8a2971efc3de807aa293212461c514790920c7a810c845204145161e582f8a28707c442486e4a2830e4c4354d05904620a432a8d04a27f008400f9038a27b0f6417c513b87b2361a89cc8291ae144de0018005000e0d241ad89db2196277a89ac7090d1a2d062698b40a26715c43065131869e44be4258b60a25b20b41b58c1e9baf07146eb47858f0e1e1402f512b817a0c42894c05b00b21e6a5a2c8351689449e42385d6a23b211c88e51258e7a148a891c4d31d154486251856909ed135626a84d7167d447e1ff840100bd32be45e88bb0da20564657511d89a6446e38886e69d1f134c747511987e20fcc742805f0aba22ea722ce450c4622fc45d83f107e6157402f5117825a183288ac1930d11444e2c98520a223126427b510f8b261a22886c3d905ed442e0e18a7e85270f0c13c83c8833f0a4c0cf824e9ddf36fc1e382a71ddd44260ec86d0a20f20cc1ec83590386441635b881905ed440e44a85a3217a186482e86090bf61832880c16f033143fe4498441078138160f38e049fe31a7c7f850fd86e60ce2682cd050bc943ee4848fb2a1f3243c63b50f782e203a2879c321052e0c8a265c5990996175a874c20706fa091a81fc0a705ae0be281ec3d906b620cc17a82f70152029c40c82d50d6e1aec3ba8777095a2d3a7bec91f208d304e2df85c102b2304a5c9cf9b17251b2636486cb0ac1)) (q (ReplayFast.packedGroup 6 0x1e2c987270a45000e8568002800b0d0c42f400380f626ec0028003000e00844eb8055135e23dc4e3822100ae0dcc4ca837d12fe070c1bf89891336265c00b801f13621c5c81e401f8042000c002800713ae01544d788f7138e009400f912480af001400180070042275c02a89af11ee271c4798b97139d01560018005000e275c01088ef044201544e788f11772271a02ac221086e000c00280071342267c03d89bb22f626544d189d3107a01541a1837512fe1c545d04055844210dc4d085c7004223bc89c805700aa000c19d91530816122c857816b01d5268e4d085c7004223bc110913906f245e417f90c90672463419d49a1800e001400191b2933f00841108007000a000c4d0899f1346274c4d38015227e0ddc8b389ae934f001c00280031346274c01090ad13ae23dc4d589de934726844cf802111de3efc11049a1804223bc0038005000626844e391831366219c2f8873d136d26860018005000e46fa011c43721f100861108007000a000c0118021134626841b983712386274a4d0c0211eba268a010c023134e0d0c01089c7134241d44cf49a1804244dc4e3402186860884010801f000e0014001835d06c20d8c4ef89a1133e40e467449a780f626ec41b8007000a000c8788611215a275c30c896d10ee22940118003000e001403d89bb0442269c0e189a122ba26c487489d30bde17d400a899f06f64692874c73f1745269e0119183136626ac4d389ae9357088400380050006248c5dc89d30be6267c1bb90f4934f000c003800521e2269c4e190ad13ae26ac8de89ce935743a45ce89aaa1d31ec41108441121635624d3d0f100f626ec003800500061db48b0402380f626ec1108007000a000c4d390e90046267c1bf837b234d471e44b869f0f8a45a2011c22121d2269c03d89bb000e0014001802313460dcc1b791a6a2cb1f044734d7191fe239a011c003000e001407891c70046459267ec17101d5307e0b88138937f1f543424023a1d235c44df82f308ae472403d89bb106e269c00380050006008c4e98c1f2365008e03d89bb000e0014001802312fe33f488351c980f626ec1108007000a000c3b5876d13861ebc34f91c923971ca463151c98d3e1ebc1108057000e0e7c8c187251fe21bf410782cd0ffa164c74451c78006001c002807b1376088487489a713be0de41ba91a793a625fc38a88609ae347244d790e90442001c00280031ae2471c1b989950b4625b485690f113ae18448d351258b26449267cc83719f1471e03d89bb000e001400191c6a39301ec4dd90e90442001c002800306f2471e6a889d2a38b039c1a051c187c202a417a51a5a27e08828c4c59723114636002800301d601d439282128d2312b434886baa31318f42ea517d8b161fe28aac70510c1454e11091390882224c6ac833911d20ab48aa50e9a1d2453e48e886a983721f460d50e9800e000c00289d3000e000c0028f5d21d246ca8a5c88711fe23a2874c07b137600140018007132a20dc60f89a7800e0014001834321d2274c7ae8995134e0d744d749a78686001c002800321d2274c7ae899506c226841b189a6a1d30d0c003800500063d744ca907513120d7c1ad89a12192277a83ac2210042007c7df81190cfa43c27aed1391eb9008e110801f00461cb487441618c0a15e43af415f82be05844674f7d87aa229a4cec35d10b5205647687d911d10a3606f8c4880f700940118815000e0014001828d13a601ec85689d711ee277c83a897f229e46344ce882d1a62261a72ec1990d0d0a36146822100f623bc0128007000a000c0118f7d1cba1cc44d7878d0da621a44eb881f06fa23cc4e7917d088e11248aa915280f742b403d4fef8556084a146c02500463fba03dc07b139e000c002800713ae0a344e39189132a088401280231efa39744d790478ed62dea03dc221051a271c02b802500462414823873110d21b4c67d837d103e45f42238449059a01ec8a58f1516fd462611091390042008c1b98312851b0094011828d102a26fa146c007000a000c146897f229e463441d9188a33321e44535189a382216a8bec81f044244e400288e711d2452c3df81791b8b084c1a04bb5921a37124cec99d0042001c00280030046460c4d985ef176a26da8bdc22122720084011836d0625453e89c834306c245ea842c18f0d0141d611083750e6a453a6e2c43711cd33a64d985f3134f46644cf428d804a0084011873519d1068614b828c833b06840ce82f6851b0a3422e48158e3a33ea110c221134e000c0038005109646ca110cdc5134641d44d789a7000e0014001822105b225dc84289d7102a23cc47789cf1126397c8aa88e511d211148a551638c72328a40ac003000a001c6e289a3134e088416c8977210a275c8c48814a10b44e4010802307de0c5240ac221101a20546e289a32272008401188a907960c5245cc89311d908861108003000e0014842916313a645f447788b8a2fb001c00280030442269c83a89af082225dc20b89cf112646928b1c003000e00144d39075135e10444bb8417139e224c48391a4844342146e289a3134e44e40108007000a000c011822111de0c4c8b189c7071225fc628917ca2ab19648aa517da2fa261a8b1d085044241d44d78007000a000c8b350859b8a268c89c83431eb922e66e289a3227200940108007000a) (q (ReplayFast.packedGroup 6 0x21c034806d118a301c6d48a39124e17cc2f78a13145622ac5d98a351c26479434087051b7a19ac50b8779122e289c52288731bfe35ec6f08f4d012242f26f0c089010a081c1bd82489af7021c042806b00d201b408b8387168a4152493cda91472301c49380c31bc21c147848723142e218404380851af53c268f18de1924e030c8ed8a2b1b5228e4603883d1bc23c226d9c4bd12d6169c05b85bf1fe636ca784c85d185a21844178831148a1c6451a8a1b142e1a5c3c691089bc3021c0428de09b73046408b809101dd249e8f48db91b66188c522882d124d36e68f4883d1e1217544058927a3b628ac6d48a39180e20f42e38089010e02140348db910ba1c641a1892723ce285c1248a130022081c07781169b7336a451c8c07107a021c04291df10c220c41a189271b7147a68f4883d1c263c242ea51e9907a301c6d48a390e0a202c8ef51e38e0a36a451c8c07107a478c51a51db9b5228e4603883d23b628d441791e90e0a477a6bdc34306d635ea8f4cda923b628d44178a39180e20f42e3808b010a1484291849923ce2172784c08b010e3c228f3c089010e0214035806900da0d0c4938a13022e046404880ef017a25ac106905504920d8450b51db9b5228e45d9c721176537861a18117124e284a6d4c8c50b8e022c043806900da36a42f78a2b23b628d484c866b1b661a026d4d1e90b8e479c603883d1aa2216451a880b1c82134c6f08da8a3d3022c043806b00d201b431c863d1462186434051e78db2022c042806d0e0a1c348ee8a2aa3cb20e460391e3905e477a8f0c0bd0b7d477e2e38089010e0214035806900da216c42c83430be617bc5098a2b0232045c05e80b120aa03bc1ae8361144e285c3978d16a3bb14848888522a3b7301c3838839105e216c61a88aa980f23bc4554b4d88560db402c91d90292053c5a683bf090e225c14e8c07061d47661b68310a3af0b8416f8a9b079e2a628eac2cb0ff5474e39f837d10d145964479164a11f218c84751d195322b047e98abaa39f0cf47f7833aa39b210470f51c9912e098c3b351b386260c3c0aa91b2a3870b8418791bf87d60fb402f51bd85c61a74189830f0da21b4c0aa855d23670a1c02f49438d4e1d441428943196d469e17682ef13b546961c4838b00813e461e4814b1f2146362f88d26a3071a7436a4fe98abe056402f459d8b3a3fa28bdc2e1225545e63028607113205a40a38136a2cf1ee4329857aa2c34574446863319d22f541f888bca2bb223445f88bb07e62f528a9c8890f12100445f513f917e230c41088230b861b3418a51398b2619fa89bc7292267081437e44b190661dd42584a079066281a892c43b11d144863e6843911cd287e50f800b001200344ed511f92324466165880293670b8c17289b2a1eb43c456888f5163543c647888f715a539b65688abf1cda2aaa4bec2e50d3e0b8c68382df05c2272c25086fb0e061ca410847798b26248c344404f809e25f43bc50c98b4644cc68e50b5813a3d4a857ca13001600340048988a15b0b4442588371b0541d61688345063d40e64148339067a40a60bb80eaa027148c890851ea01f0554060500391d23d4c1a04ff59c8a212c18f832103e2033452e4e4595d239a45594003800639127d0c00322312e4e0018b929f3b000c88f4f8d800642d2022c003008930260018c088f0b000c3c24f8380063fd2657c003195d304e0018c129f03000c8144f778006403a7aec00320053cd600190129e67000c7c64ef580063e0a751c0031f3901c600180709d0b000c7c0406f800601ba019c003006501ce0018072806b000c01a4d1b80063dda01bc003006d341e0018f329a07000c7d04c478006311a642c003190933a60018e84996f000c7514c6b80063bd2600c0031a052f560018c6a971f000c6004b5580062f524f9c00313e518a6001862896a7000c5c7405f8006017a5a7c00316a51e2600187889407000c5aa49eb82b205341e249cf8aba131a23ec00308fa25ac635800308fa20a431685bb0aba273c26384ab0b7e26143b58823006e00c405f8155132a22fc4f585210e0a20dc35a8d850d1a25fc397898693d71fac23e49cf8f1a11f24e3c87d1e0511f6316847c9367000c4148f7688fb208c45d89131046230445d847d13be26cc4e949bb8a9e14fa1d7c279075d26ce41485bf07960b3c0528303132a20c41ae82f888fb000c1fc846b08fa0fa479a49b1829604da4d7c62d1357245c45d49a784ee09924cdc8871335268e1fc846f02a6053c45f899f90460c4209ec3f9123204f43ca89978c5a230a09ec003132e0db41c0813d12320fe4037807112d6267c46188bf18d61e344118887111a077c22a83151343053c246499f800625ac742499b911a115209ec003132e25ac4f9891907f201bc23682c9090a04f444689eb190207060a68138827b000c037896b027a266c63581c1017e056a4cdc00312d6267a4cbc00312d624641fc806f006a00cc038899705960b244cd899f9d0a230a4cdc00318d61e340ef8f47061e055c41188be932f000c48c83f9140612242488997188e31ac411814f0621265e6b088bd10460cf422a4221869632da0e0c00312d6346a0ddc69f0f821c0a03dc311062a0e240ef40578d3e1c0a012c003004901562eb85630ba9009648d8d06804307040dd8b4e803f10dc00bc375067d) (ReplayFast.packedGroup 6 0x1bf2933c42111a14996269879f18cd250e028853d0a6a04b409a805f128601c2931c873191549863cf896aa4bf38b4548525d90e6232a92dc4d318cd496654182d91501495e2a88540a4ab2adc0e18a6aa4a70d141ac8a68a4a305dc225524f813204da926c05111d248c4472524b80a2002402252498a1e144c2b0524784ba0f02922c0dd0bcd490e1018338a4830554206523f910a42b291ec447246d48ee33392398f8e239291bc7c911cd48d667c8a7ca4670144005800d0012275a918c177170148be01f824aa45b00fc124522b855a3d72914c0e70bcd3d760288f5c80370bcc00d4e3f90824732203c747080d375e1a48e3e8edf1dbc6eb50a79082429a79ec2eb1e79489e028814900bd006e10d801a804300740105225907a30b226ac02f09a9473643d8dcca20b20dc8825097908e425a7fdc82f1ff5456e1b0915a9fcb26f47f24e9d90fe3a72655c845195538fe4258e3e844320c411050dd8f1e43726ebc8371bad44b62f9912c9eff15e47bf4f9990963e62681c8251a05281e3858a069c5b20cc71651c98f3e473289bc7bb226d46b644b91ac9837210c60d516b9086462269ac87d1a6938964798e249f0f1a8c7c34dc990fe372272fc8931cbd43fe35391c89e1f2254787502386ea45aa7e3c2e721fd36a634d8fc68d870a9481140878ade021a1d7c6c31b5106c60d883ae934f06944d350f7813243da911c51f0ad2148a910c051001600240068986a43f0d64764521d80a2002c004800d13bd33ae675921a99fb026467e521b80a20024006800b1a0d486653d82071615314e0288c529ebb002c7ae521783ba1b5290ac37f19913cbe1f48f2ea4270b64191521186da483e21b8338a41b108461c520b83ce30e2904c83507b2368e1a28da2a40f105c0f89074a40b0bb4415520383e21a4c88e52018b4220aa8ffc83120a93ea64188fa8a3fb0b9c2208338a3f70b7c06f8371067947e600780c0a3ef22644154f7d90f23df28fac2d31ce947ce39c91daa3e302f41c383129efb20d47be51e987020c3a8edc39310d93c2641688a49c27224c4154e0f835a08425f5c1e717d537e60d281de9bef037c6344d7f84c61d826bdc0bd062935e60ff83389aaf10446ab4c81870e02f4783428f88be118c14782b69207221c4818c8099bb0334656c2d1064531e61b48dfa986b10dc6874c078f6e33725b0c5a5098d29262df8a459f6631340604a418022030251ec0a501fd28e634686e4946b0b7c87e4a2f8346077a515c367115525ae422868d0e162de2455c82f1959022e12582490346078a043c4a109e102162d6882a80db1df445d4069908a2d82028c8ab1bee021c709808b0d0222ac034806d23b629244b5866b00a235fc707405180a228ac709808701161a048ed806d00d229244b5866b0b4240d451a8c07010a139473e8a38810b0144515808b23b629246bc8a45010a41042904a178c72327a028c8ab00a237e2509c82d10b1249e41a808880a301447848a4080a335e4522887300a2301c709808b010e20e4625868081130f6416882f880a322ac6fb8d79148a30d451e88750f3a47c46038e1300a2022c0448087105a1a044938a2f23d235fc524879f107228e4616885b218a17d43828a1714261ff437d876b0bc635ea493c8ab124e37e261ac8ab186a1e74455891d148231e46bc8a451216278c5244c7981160224382871318f147c670788aaa3df003c09b51ed90e6233a8f5c35106493ed619d8fb5067d47a60458087145e384c32a8680a32302948c851e7886e23a28f2c5af1055356e1a782d11ab5478e1ba8e9ea3bf16c409a88990c11382e0e983149bff21e41e788a69b670f6c22e4d79922e22aa6adc41716c12cc629e860494371c8c598496b8116021c340864b124e28ba035c4a509e1014e48088be80a33c245208a1b146a20bc0288a451c16301c412806b00d201b46d9849f0b7e014c6ad869f0d4e28e44b58707016202dc509905506c6216a5bec34104760cea029c82500a2291450d8e0b0b7e014c6d98dbd1e12290441d883d147228bc5be8091176d356e51e8d79145e37fc50d80531b6636f404580850a42139451c84c9143628d47848a410e0e0144522868b011602246ad86e314921e7447f88009bff1c146d984ab1e12290450d8a35105e01445228e0b103e1a2c35a876b135535e66d984ab1e12290450d8a35105e01445228e0b0d16249c5248d791b16357a6d9c051148a382c8ef4a1b9e1229046ff883114361a740288a45104a384c6d985ba9bff3c245208697147220ec6038dff0e0a2164709873323c937fe7848a410d2e28e441d8c070d16022c04480851bfe216470991e50a46148436184c90dc61e743fe4dff8d2e1a640288a451e122904045808900d601b46bc878d1bfd014670980509ae704d41e340519e1229040288a2b23c61c343898d72a3cb28ac7848a41104a014c2fa8a130b7616fc058849f1b7a1a744b54051a3ca3c2452091db14922274412805100a622ac81a8a350f3630d44f18f091482022c04480850e0a1c1c3fe85210dea28e28f2cf0914821a7c34c8a39146a1c1c8f1c8ab23b629247848a41186a278a8efc8250b75476e48588aa9e9b17bc69344079066101a784c91d115537fe3e787fc9bc304d43064dbd893e131a6d4c49f139d2ece41d8a278e1a217a493c5c70116))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc8ae4f91861e365418a4ef9922e458260fd17b0b42169c2d280150b4620a441088251f221c147e38ae9183e2a7c74b8c430dfa1bfc996857709de4cc457388ab14e244dc3d7800b15d6151c99981b504ae49241e18ef9024a05a402f858f200549262d285a10aee13bc41083cb13de2bbc1f98bd519d222ec02f92490fbe12fc2915333836e06940e583c115120f2c1688b4aa6633e4438285a11f8e2ba44128c430dfe169437e857709de4cb42d3801510522084261908b0da606941e083c902963212621c5a11f8e2ba438285a70b4a005441281a3040229c438a871915ce310c56a532d881e168460f8e971f223f1c57487050b462b9441286fd0dfe1e745c0844515e221f44664c1f8b423e447e38ae90e0a169c2d28015104a08346b286fd1d0e3e4438285a10b4e169400a8fc715d23594412820d0dfa15dc27785a310522084749932d034a0f041e4814b183d4cb64148825036a3e2412b924b02f205ac2c99003a5be1a027e3c7050b42169c2d28015104a1c34387870715aa29c457381cd18853e468bd85a10b4e169400a85a31052208442d883910763a5c5788ae908823a4c1068f911f8e492c06d90029f8f208441287cb11da15d43814f918882097495a8f911f8d400e220890b200545ee2d0932d153e0d2c8bd8a88a65b0d0c2d085a70b4a0054414932d15120d841ae8a71158a07fc997c42b06714cb61a185a10b4e169400a8829265a0cf419c9039085602f4562930f06ce29c2996c343034607fc6488a7106ce2b128bdc34306a20d5c5628a5707c645ea995c5a1104223c447a8aef171e2b12994c63d23193d3631e8f4c9303105460d42db922e18b42e285bf0d1216942c984c684e720e45c38c2f130109c6139827083d30d3416d81e919554c9e12b83c0a64b20cc41a8a8ca6471ecc3da8008a6434c8435286a712fd4c8644a92fb0ece0aa43d9904ea63f20945a1531d816216fa98dd31b14ea1c3c57f531b8e0e1c5453b4fe9960a1c5453e405180a23fa28d2c051234946ce02891b2a38701448e1516180a245828aec05122b946f602891bc804b0144012400380a2000a7d0c0511f412e4e0288b929f3b01447ce4f8d80a23e32022c051008930260288c088f0b01443c24f8380a23e0a4a4c051129134160288d04995f01446574c1380a2304a7c0c0511f013dde0288f769e6b014479a4f3380a23cca77ac0511de93a8e0288ea29d0b0144742400b80a2002a004c05100110036028800c9f4b01447d24c8580a23212743c0511d0d33a60288ce8996f014465b4c6b80a231aa724c0511c9130060288c0097ab01445ea4b8f80a22e3a5aac05116a927ce02889f28c5301443144b6f80a22dba5a9c05116a501060288040808701440214b8180a22e0202fc05100bd2d3e0288b4e8f1301443c44a0380a2280a0e0c3c7078205cc0e04c839076320a98cc7270f724c5e2718700a62b01447ae8009001a002c01b8700a6271edc60386fb09c6314a988c68d0e0e1ad2312c0510c4a188402f530f905216942d38313039600ca986c0bd02a2054c89588290b7d4c2e1b485f310c137562f78dd4a613221c4458afc83f720ec41f81fa9adf1a3c6b753078506078a982c05104822ebc02152e78b420b9c4498be90caa039407388ed0bca15dc92592e705520f240a58138a6070dec7ea5301921631da97fc0511f3a22f497ec28506294136028800d209935a62ba85791ad14bee44a875ea5f3239c9158340a5ef209497ac55d0abe170a7bac05103b24424369855d236538262f18f74901b20344028e08a5e7247462251bf80a246fa978c28302b21022977c287050a0c5a7a3c0b907063d1a976c0510f121d824dfc7d3137d413e028800d209d48c6028833d0dfe48c437e52eb97224ba604880e8a5cf224c22183c1055223b277cc17b1df14b96385868d1b2320dc6c852e3904e1bfc7a592e1855a084296fc0510c5618bc02f52dd8c42183296dd2d90b6216bc4eb887313a14b6696b8b1b10ee2bf296bc87310fa2bea96ac7670ebe0aa413252d380a2002c004800d12ed4b36028887122a64b341ff8ce8a5a31d7c3b286a7259f0a9c13252cd80a221c48a986331f05454e028915311754b2e56688f516214b2687a8b16a58f014426190350d9e1b4c79f855f050a017a88dc1f122353ac61c7891f1d614b162b784a10a7d4b0e009853904cd4b06028853500be187c0938608975f1cbc5d752bf81ca0d0295ec1cd1f114aee03a8079257313bc95bc01101d54ad63e688eca49f05c492752b38d061fac340516789da162c8b352b1829e0662957c71d0df94ab639086fca55704b41e352a98e0e2a3a953c2a10ff94a9627085e4a54717cc2fa8a89150e4a86329929f89c2377a94ec79f152148b63a0922ca5372a4c54485ef032e2a1c01f8db8a5330d5c54052978b261a024a9c92323a924ee49d8952a52b20fc5b552938892111c82a5291832e1a1a947c659251b1ef4472528b8e82200a944c2bd0ffd4a1e21d843920a94a161648490a50718f446845d38c72174a940c0510ff61fe4164859119d22d54461527f81c601ba93ec18d0d0d08fe028823f008149ee3088e3a864f108416c8326a4f303540375277831e1a0a93ac873194549ce13a82cca4e3014433a819518d61ffa937c2031a1d49b63088e2ca4d708041235269841e) (ReplayFast.packedGroup 6 0xcf470c91cf022a08bc1894e1986e20b7c06b833d06763cd42248c53088e02bc00782070f9638644128d0126664e0e7a281149c330dc416f80d7067a0cec2248c53040e02bc08a8e1909c63d1270cc0af01ae0b7c1b8833d0676112462987cb040e003c08a8f451c32207c37d87211a01386616f8e191a014e061e783a49e6b4df41b882df107620e441e8af1161e3f548fd80df041e081c106937f006a16b4057901501463d140b9810f1e6a11440c8813aa6ff20e441d8b0f107a2bc406f84eb27014df61b882df107620e441e937d15e22c3c7ea91fb01be083c106843f1eee4dfc4e893818b5617a29bfd1fb06e20b7c7ea843f041e3ddc06f85ad0bd14df61b882df088247f419d8fd501b62ba41078f5d0f96196445cc44111714b0632892c0a6f71ed416087fca6f30e340cb8112a3431e9c8d053778e52447a9bace5f11ce1ef4925537381720c429b8c20706794dbe16f91fb01be3f5473d8cc518a54db602f936b8fe61f94144536987ee0fd402f53679b1a421c0aa855d00bd4d9605d805ea6c7168c49dcd1d0c0a04b429a805e87af0f640d0845d106a0bdc1eb821d03f224ec0e346e191e621cc20b88450dc223329b0c821104a1da461f86c2a6bf247c62240538c5a221c029535d910e240463b535b907620fc552535986de0b7c8d95357a6ae294c1a88a4ea6af0da41ab8a9aa6ab297c1b48acca2031a24880867ea6a7220c4408ab49f8f46547e3934ea6a31cf471e534f917a22ec31a8f9ca69b09e4134534b888e083c95a882306714d261c28b96a68f20942d285a7098600549a2c1cd0da5307e2d086af15da307c20a8421158a432c54f53319b9a2baa60fc5a10b462b9444288cf0c72307c2d086af15da2474628886715d21f9c8e4867f15d6360e3178c6a983f16842d18ae5104a165460f8aef0d5e2bb42d385a5002a4cc46c1883510662a2457381d326871cc43684d83910a2474628886715d21cc46c18ae6a66316843578aed05b20b4c54f8a892657247460c517b83960c3a60fc5a10d5e2bb460f8a89122618b44108fc9917e22ec7e3c7931f39307e2d086af15da244c2d08c1f158a1abc57688670e621cfc5738cf914e1307e2d086af15da307c49090cb16d6219c54f838f14e20e843928e4498871bf47e486fe983f16843578aed17270d0c5b5c92110d52cb60e986d48d5f16845b58af10d5e2bbc59689e322f62a7c2d385a5002a1c147e38ae91a12209462186fd0f72002c3d78aeb265620e44168c1f156620a45c98ae70eda22ac6ff8a71158a10d46874b938b423f1c574882518861c1437e87b90b4a1bfc2778b6b15e24cac3578aef183e2acc2d38b93002945ee2d08fc715d2209462187050dfa1e745b58af12656307c7188ab29727422c261876b0da63df40e98a88965b16845968a9f22f62b1499884330b4e169400a843500162dac578932b0d5e2bbc60f8ab317262a241b18c6514ae184449190398b163c7a5c9c5a1165a2a7c8bd8ac5266210cc2d385a5002a10d4005834316d62bc499586af15de20b42d18ae5183e2acc4428829268640e489583cb1d0611a45c988a90b0a184434453438b422cb454f83430b4e169400a8829034607fc1898a71017a0dac52b53318b422cb454f83430b4e169400a882906720cec0ff8a7106c20dac5448a57017a347a596c3430b42169c2d2801510520d2c1ab83551512295c53880bd16592dae5b585a10b4e169400a8f01921a208499887bf0f7a002c21d918496d7242c2d08ac50d5e2bbc47b8c1f15660f3c41685a315ca22147808b6aa2f716842d385a5002a0d741b38a8914e2072c8bd4b6b8b421abc5778ac511ee307c55983cf105a168c57288850b4e169400a914d158a20845b588e911ca0abc3de934300152dae47b882d0cb2196c00587bf11ce0a8422387fb153e3a5c3828b6aa68705b4341425f84be002a9a0c77d267b18b46af46af8b421abc9958af111de20848ca933b8c5a357c3c6879317aa39240a882daa66320848c788e702f6196421c800aa2f7168441493309f5f0db47cd46af8b42208499e879317aa18dc3578a891f3a434a7c5c839193d1abe2d08faf15ce4cf43be879510422e3c5628f8b0b462b9460f8ab3110a169c2d280152676310c38a86af22f629c299dcab306ba4cec7ec86af956620a42ca8825036a09a47c482a7267e2bc441c86aea67f20846b8533d8c5a4ce299dc85b10763a5c1068ae8a67320844d5533186860da418980bd14ad1abe169835d1a5a1abc40e517b836e072c6968a889f5f168460f8ab30b4e169400a917b03a62a240e68a7106c206dc7c5882103a233a43c68faf118145ee8bd878d1042209446085b30da945ee410917b02b24cc299bc7cd11cd4cc63c689aaa2f720844128c090daa16cc4d54f8b8b42169c2d28015105e20c45738a8903a616d62da83ff08023e2a2dac82910420c5499b85b51812230260fc5a10b4e169400a917b183e20b4417883115de2b9c54483ef03a64cdc6049330a2f716849958af111de169c2d2801510424ce48bd8aeea67323bc72f88f7158a10c46ac88e90f7a196c00547f18fe21a0a99bc829017e0c5299ac3e707ca017a999c72119d54cc641088250daa13142d988c1265b0fcc1f8805ea49322fc45d83f318113e2e412805f18123e2a8bdd003232a45861f88ce8a007)) (q (ReplayFast.packedGroup 6 0x1776042883910761444587883d15e2083435185dd18aa4e642f19305a79a1c0a2eec8391076144458786a3041a021441e8af105be29fc98293db09da178c2ee8341067a05ec00582a7036a06dc0e9830b160e204440286bb095617029edc6a3041a1c0c9e68e9302f24f1a9e6c57902f60abc00553058e0a1c646b284e515c5021641c883b0a222c3c41e8af1045e02149ed84ed09ca2b8c9ef930514fe1c64288883910762c3c41e8af127b61394571822f14ca021427693d315a60da42fa93cd10c14c16351820d06de31540e5817724960a8498253df907208bc2888a65010a20f4578883b161e4f6c27693d315a60da42728ae30bea13ac9e689d101ca315465a8a7ea7bb455437f53db9072144441e8af10bd620e441d8511161e021441e8af102ee4f129eccae30bea352a9ebc0e50b5a17b29e6c085107220ec2888b0f107a2bc416f93cd14fe0dbc1038c5501ca4e0c3949230a79b20e4288883d279a377c57853cd8a2220e441e8af110762c3c04293cd0c5a4f5a9e9c43527a54f5e41e8511107208bc532884f10a22bc441d8b0f0d5e1394571803b099242042dd53d58d5e179a9e9cc5305be0db4219924b06794f3616f90f506da10d421993cd27a313b49e7c00b27714f369e285ed067a16b42d593cb841a27429e2c0e5066e4f1c9e1d3830e05021641c883b0a222c3c41e8af105be4f0c04293c501ca4e0c90053c59d2617b42f0c5ad0b562742042c2df09d617841a08e930dee02144e845e185be03942f0938310554f0e41c851110762c3c41e8af127864f129e4c7c50f86492a9e1d3c310424f242f253c78f724f1a9e4c2df09da1be41a093c78f76492a9e2c8390a2208bc532883d15e220ec58793c3103e4e6453f82df278a0ce438186fd06da139457193c711de43d4855862d06124ac495988c2a78f17d43828d4aa78b20849e1820f1eee17929e1c0e71d714eae40087f905020b32288c51127564f060738be8a77f19a4073844900ea3a4c37c93850bda16b40374d439a862bfa9dec7191bf54eee3db8d70a71f1edc9c753ab8a224eec32d93aaa77720f441d87b715d14eae288844927594e6616f836f1d3d1446117883b107a144463493ab081e110422393bb14ae2ba45628ab327660da43e58659272a45c457783cf08ba1f2c1b482b31216162c40087050e4e4e629ddc51117d14ee627584ed001200da9dbc20d0d46002c3e58f20a76b05440cc53b3801a002400580148ddb4c5490d86ed104a17b29d8c8e5231e207c2f684ed24354ebe47b8b0c9ddb083c7ae87cb1dd94eae16f851106824eac1078f5d0f9619649d6c90b11d54eae41d883d17d22ba29d4c20f1eee17b245cc7bd2455144628880e5045e0b7c32a890b274e22e44758447086e0cb4022858b275237b49d58311050610240a881590d094eae9588686a7530c4c05f8e5ca74f1efc3de8044a74b010429053a3a496111c072922b041223b401988211d654e7e16f836f24854e7602f939b898a16ea9c1c6a30d4200ca70cc6fd041e33aa288c5112706111c70c5383845e20f49c18ac501d60274048883b15d24e249cd8aef273a4e7c9d0c90b11cd4e7e47b883d100a224c4578ab2a73b18442df539b910e35c29c1c511107a20ec57482df06da4e3470cc6592495144611780eb0122003c41e883b15d24e2470c8511158a4df621b938e9c334e24382937d15aa4e0c70c84e324954df638282df0e261c645738a710d2e0dbc7ba4511845e03ac0088511273615bc9be84eea73720f441d8ae927124e541178a5706d203ac048800f1c324e666fd8ad49c334e2416f8e19103e1a5c476832d066e340479ac72f0e0138669c48e1905be1c0c999832f040e3402288c83d10762ba49c48f3515aa14449be857b1c32492a9bec83d10762ba4271924b041e111c95a881f180d144641e8f3515aa20ec574938926fa138c288924b2707083c22392b5103e1bf29bec83d1e6a2b5441d8ae9271238642c3924a9e6b20f441d8ae927124e541178c7914ad38661078447256a207c3814de78ad213ba614c2cd1d1108be16f883d06e24df479a822f1c324e0c06d80df27124e340228c2900e6083435183390e0610dc2b48575158a379c9c886af22563cb4189882b0506072c44388d5059a102489487fea72f4b7c2df539591de23dc9c9cded15dd4e460e983129bcf20f4559880502021a1c6f3868111de348c5774c29a706036c11782df06e23cd470c938d008a13a405e8c28a71f243c475538d841e4e2e2238338985338643508f352706036c9c48703040e30a29c4c7cb0f9a492a614ce190d42004c9c180db045e3cd49be837105be3d2c3818337041e01149c4938b11da208418983111a024da43658c28a7173cd470c938301b61a84381820f045e19640225389907a1a840099388a70738641178f3506e20b7c19e833b26e20834224803518a61a8427487cb017a4e0a9c4c6af225620ac1898d010506221c365840902b2170a9c1cf7b27054e1e7a28116a70b3e942d585ec9c3308bc79a837105be20ec41e8ae91faa47ec06f840f088e10dc22492210cce38642d5803503fe068c53b830f07964e146618f44a70b20ec5658367107a2ba433385eb022e15dc0bf918f11de117a70cc83b107a2ba479a837105be3f5422484472442199c7ee422f86e20b7c00780d7015e) (q (ReplayFast.packedGroup 6 0x4c149c253e5810a029c41e8a89040e4f948dd53e7866a214c22388df27cd4f9619a86a30d42214c4ca844727724f929f3d3b90e054f969eb866923894f8e6328ab8a7c3073457f53df801a139c9c253dd889203841a053178f964c5a9c9c8ef27ba111c21b8449158a4ecc47b87cb0cb24e4a9eec8ef040e1edc8dd881f11cd4f6622493cf81b60cfa8ddc7b723754f2e29e92fa96732ce49bfc4eb006d2ce64148827040e1c0c59c930581ce4e228e2d3d70cce002259cc6550bd9214e19a8341257e4e249c18bbd00650cd622491c4814f20e441e8af10b4220e441d8b0f107a2bc459c80e7014e083c7bb8ead1eb9029e59c883910762c3c41e8af101ca4e0c06f8853010a21340538ae309ca2ebc2f28703073e406419a8338814f2ce441c883b161e20f457880e52706037c53280e7010a2a5c4298ad3014e21342fa930526fe13b4275924b202e0ce489b839ea6ff20e441e8af110762c3c0428a97014e214c5698b3901ca4e0c1ae93dca60b03949c1835d06660cb48aa9230967320f441c8af10bce20ec58785e909d6405c982834102f613b40428a9710a62b4c1ae937f167227429e1c37b1e8a04429bfc6a3001610f41538ac11fb206d259cc40f102620144078009087a2b041e682f916720e92982c83910762c3c41e8af10bce083c1068f8ca0334f349ef4b2fa4561bfa50dc6971435214e053883910762c3c41e8af1260a214c107820d165e40646608f5d01ce42067c685eca03320e441d8b0f10a6081c53f80a7260a20f457887050e4e2b8c80c85f50bd2037c5325019810a20e480c8a96965f20e441d8b0f10a608340539305107a4f8c5784853814e4c1441c883b161e20f45788853104e0ba438187b90f764f6c07385e890a74c1441c883b161e20f4578937f27962cbc9ed84330f76214c9e18340965f20e441d8b0f260a20f45788b2f06ee29941a187b92632420438053cb8d461c0c3dc87bb00154dfe073843506814c1641c8085152e20ec587883d15e213ac272901715c64f148f18a7f06c21c649bf8b2f06ee4c129e2c4ed086a10cc9e7537f907220ec587883d15e213945718719010a2a5c1b084eb202e083c7bb8e7b260b37ec5324335907a20e4578883b161e405c2758827010a2a5c05383350bca20e441d8b0f107a2bc427586ff0e0a29941b1937f14ca010498284b51e9e19b4843537f975e4f82982ca7f0e0a4f62840cae30e0a37ea80cc36110c12ef6275870290a70bac1078433257d213e21583c2814f029c0528853010a20e454b8813100a213c56990f51df2406c5604b2f867a0ce40738433278a13b49254851840e0dd4394822e909f20e441d8b0f107a2bc442780df202a2eac1bb90a909d63d1480b9370909f20f441c8af1014e23bc41d8b0f010a213c1038375165e2ef480b885123c60cf4007817708660304005814f02ae194c3414bbd89d61ca437f4851a02e2142597c8270d461a84428c33d01ca2742427c085107220ec58780a7014a214c54b8a7f109e1a5c840484f9072021441e8af110762c3c0538a7f014a214c428884f152e204c4028b2f0e3a4062597ca7f03f62b8c53280a5152e330459786ff09922ef484085bb1fae1b4c0e892dea103204c4029018977b00ec8404b2f841e08347ae8f8d2451256e5aa88c283f713945db8db501ce0394329924b2706083c39386fe814f20e441d8b0f107a2bc40538a7f040e07ec39482cb1a2e3fb40218baf0bbb2edc0729382845f48c48f141fba15643d2053c853109e021441c8a9710762c3c41e8af1043608bc06f80e701ca299402080a703ce083c1068f5d1eee27440fd8b2f160d07ee0e1822900762b8c6da856b1e9d029e41c883d15e208bc06f8a6501ca20ec587938301ce214c428884f141a021454b89cd278e1c0c37e9027099213b4275871d15c6492c4e88b0700760a2c0cd81c3177a029c114850503f612b44ad422f907220ec587883d15e208bc80b84eb0bd108be10d883910762c3c41e8af1010a213411785dd260a0e7c19e820f041a3e3460189d0a60b20e441d8b0f107a2bc49bf820d0d463a4c21a8433001613b498285eca6ff20e4117883b161e20f457889d109d617b49f4883d10722bc421a84330ca600322eec83910762c3c41e8af1202a3d142ee8377067a4dfc9e545dd91de43d42f385e90222194c32b84eb032619d44e88bd51d26002c9e6851185421ffa117c21b107220ec587883d15e2003c051822f202a3d1414685e70bd204440ba93b90326083c09d843d257d08be007821b107220ec587883d15e202141178511257e05cc21980092772194c9eb4511907220f4578883b161e4f54107800f1f1908be426839f06760cf40b9820f1f1a4ea2042c83b107220f4117851114ca2bc458780850bba17849f284ed0bc613ac2728d1b18aa2b8c53f93e727a64fac87a80b721554fae1b593bca7cf178c9f553e59072144441e8af10bba021441d8b0f05be4f949f689d127ce4afa9f6c08527da05e441c883b0a222c3c350883d15e2194c006820f278e1c0a9f6c83910761444587883d15e217749f2808527d70b7c9f4c34127cf083c7c653e59072144441e8af1010a05ec9f2865318a54f9641c8511010a17749ef883b161e20f45788703104a4f8e35089d101ca17a29f0cdfb15c54f7e0bd8579055e4f6e004800d13a1) (ReplayFast.packedGroup 6 0x5c404c80ee864f21141934765903e1c9467347638eca207c3b153f380b601742054ef5912e3bd29f8c1c306b208a29f7c92325214f8e01e870714714f863998c72966322542d78b3096c716c45b153df83b20e0418b4a27807a0d8c51353db904a1a5c9ebc5e90bce15d403553c183de1e8c37253bf8cae194c9dbc00b27b5435e49190d6a74315542ad8688a72b0afc9c2c433091d4dce165872904914d764178d30a6b7168c8648e4b0c194d2e4188ecf0b853e0631185a31f0222ec3c18c0902960554864860d1c96170a999c7b30f6a492a8c2c7ff0ff20a7413a8735059943068788acf11e62c6279ac05f26d24dca798c55b26d13a5e39a8f749ac3377c54f4d1182ee2fa259cc82b05c60b9401b48df904e0c4a469c6af23c1214e0ea8316907f17942f384ed01ba492a41cc0bd12e9204634b87230df902162728f34807b20fc01e8e9710722ab49ad8085153624343db8811271e33d48c7843b143e20f627685e4902320fc01e8e9710721954556480585560842042c839107e00f4556935b0f6e3a5c04286110caa242c4758be91b1a1a0c0bb80e382024ba2042c03d26b63a5c41c883f155a021455180e30caa242c5f38d11155638b455346ed910e23fc7e34085907e00f49ad8e9710722ab404280e391ee2aac053c65517cd021601e8e97107220fc5568655007a4d6c74b86970e3a330441c883f155a1edc37e808518a64eb2042c03d1d2e4d6c41c883f155a1edc34b871d0df613ac37e8457107a213404289db040206b40d180a7150246f43688d950d5e1e446098314814f00f474b8839107e2ab49ad87b70d2e1c7437e86fb09d602144ed81a317ce2aac40786d10ed62d12042c03d1d2e16b407185e6807b20f404280a7167200f43768a8914e2214c3db88df176a2b1440293a10f6e1104223844915664ecc2ba86fb0e3a33e45734805907a02143768a89167229c401e869715ce070c38a869f15d6237c05387b710a6234c1b08811100a1adc3b5876d15de23fc6b088e70796103c223844908ba4ecc159856b0ffd237e01e80a70f6e214c7d248d98d2e4cca23ec2eb05d211f246ac6970e424b1a469c8ef11a61f2c3e693b308924612469c8ef11ce239422384490cb24eca429c6ed007a029c41e881f1046221c57788d511c2234c46e885311ee2b1432c865b27663bb49c687030682301c1bb92ba90a720f404286ed1512029c4498ab3110e2bbc1ea888f15d600f442980a711aa237440f803d0dfa1bec10785750cb6486a46ac0a7007a1edc46a80a711d6242c05348d5907a02143768a89014e224c559888715de223c575881f167200f422384370892237c46a8ac527664e5446c86fb0ad24eaa46cc3d510a727bc38e8ae68ddb00f405386ed103e2084411885311b22f64223844911be4ec49db833727cd2f66475930506824efc9d448d9903e19a433388e111ba20ec90d4853814e021459c803d0dda208c42688d511a62364429820f26960d0406f890f073d23669e080a690a7029c01e86ed11a620849db93b90bc920ee33486671076083c429882705d24dfc3814853841e0d0442985e31f0d20ee1758009041e4afa376c65510761bb45ec483b801e4f5c41d844708924ee241dd3d705d623b437c92be8ddb1bb447692b5260a3a4c9bf85ed270a20a401a83408ddb111c22488d9276e4ee437680730d424f7c19b87028ddb0114376403d814e021441d883d15d23cc401e861112163f7c5f48d8d01ca43043414fa5921623926d6c2e900dd00f6798883b107a2ba40538dad11de00f458688f7159610dc67a88eb0f7a4f049104dad90763cc441e8ae9014e36b4586803da6ba111c01e4dad810a20ec547883d15d2029c4078fa51b594e8e06f8eb90bd631dc472844917013e96011889327c500f68a5803d08924882798c83b107a2ba432a80a69b5b36b45654d7181be0ddc19f4d43910e1efc6b84b39814e20ec41e8b3915d219547d2883d10762ce43578ae9010a2a3c0538fdf27c24fbc56d92a50bca179c07380e524424e8c4c382e9186a2b2c7988b0d07b21efc476888f27ca2c242618d429e63221c79888ed27ca06a4151850f0a1a09129f7cb3909f23e949f784f1167220ec41e8ddf15d14fbe9f0883b167220f457486af014e17942bb93aca7c32ce441d883d15d23f7c52e86af014e11242239221254a2b6c2fa8043086e2b2c0428a8f06c63e942f285e7170203941968337130e45c458688f710c21c1438993e1048d4fb602182409f4b2ce441d80a7107a2ba47d286551bbd4fa610183409f4b021441d8b39014e20f457484e727d23e9424c80110d5e4f929f4c447089200329f2c5c11e7e03027d2c0df1fbe0dec7d293dd84060cfa59cc0a7040e2ce441391baa7271cbc26f8b48a7130dec9ec51c58cde16ea59cc83d014e4f9459c9393040e4fa461a8ac506ba471440f869f0d421a5c575801515ce4f749c4844727664fb456a871310c217d452b837b01ae4dc29f6c72f262d45c632c9170a713029c9ee883d06824e2447393ed12022bba9f6c3d913dd47168e280a6a7d3029c35191c5840e46ea59cc20716721a8c8dd4b39840e2ce419a8853088e4ee48e293e90e0620949c185e8a7d3111c9dc930511c616842f64b3985d60ba459c53e5840e029c042883d15124f9441382eb05d2265427587030f9a)))) (q (q (ReplayFast.packedGroup 6 0x126427754a7957a3df4549541791e2505aa52cb130f3e2c32a51d233138626143b688331ebd48d655f8b0515a248d454a503791224d6c0b99449206d52860f08288a93f2bc458789ff15c552761db882aa93723c44e94b27964e2aa41a28ace964f2c74593549990b634e45544ced85be33b2a4bc6630c0a52562d785b100e5524e326800ca92311a4344548f92321ffaa46c9b11181522ea45887f10f62aeaa45cac111062c52a43c03d290e2c62a44c03d1616210458c544981265122a43c84315d9521624f882aa9073de455f8883162551fe2d785b100e151de435846f0d1151ce44588911ec551c6a2b9455807a4232a0dc2a1055e4da4235940f8aaa1ffa7a4d1790d0135b602d805d08112f0e6b6942100162f0c44c940f28ee3d22a07c69d0d9651c27a4cbc31ada5084005844311324d6c1d588c10b46392c302863905da10f415082af0026103c255941b16e63d24a0788ef28a9503ea3d945d0e0a51cc467940ea8fb2b241ec8a8ca8f7516c5568849161d3d260098f4928a951d60e78288a8ab1cf43ff8555098d3d264328f48a8372f0c44c935b075623042d18d6d1c96181431c9421001610f4221842d081e12ac38290c12836515c01e945523c250aca355473919e2c6aa2ac03d21825154582882f28d1515601e9472a83735b4a10800b055e51fc5e18d6d2842002c3519471088622649ad83ab1182168c7258605087a10b400984c700ba430431c85a3081e1c1439481e50c96500c2df80bd28aa2c5c5708aef0bde506aa2ad0c128ba5154a39c82d28d151564678b18978735b4a10800b054e0abc6298bc30d3a1b2c7509454a85750aca27c82d106a2a4aa15cb1710622a52a10c17b02e6347430388951c952f0e5e186a7112a51825e1d475054e0aac03a85a31ada003c25587051c9651f4a10944f28aa2f0c3a185bf28924d6c438888b285623bc435830b03ca016452280c106fe1132a15d4730c72103c325942aa8e72c1c58d88331ec52f0e03a82ab054e5084a2a800f1ada392ca27851528fa51d42d184ab28e60a84157870528f62f0aa40c19500bd2f0e2079457007a21c40db86391ca2233c5e18b06a8ab168c007947328a7207ca2a544f8b46513c3035421a8fa35b4725947505420abc03a8013001e12ac263805b0aaa04dc9ad881f28a65084a3dc8ef0ffd50862078705284251eaa1cc8370d7550860db888b0e0a5084a338e51287151ee0db888b28f551f6157947d28ff14347c3547d9ada392c15780750026003c263805b026e181c7c3864b09dd51ee5838b151ade2c6aa3cc03d108a2aa2a3ac89128ea51de3539460a8eb224403a85a3001e51cea27935aa8e30bb4155946f84ba06d2a36c443088a002aa35d45d119e3d8aa34d35710b5519601e9465160d519e57f91c916013d8e7b18b1aa8bb21d4a2e546594fe28ac56954639eae21fc55f5461855e0a9c3b0545f919e29fc58c8a9706c229fc5878c8316315176a128b1aa8b721044228aa4a8b3248c3ff5457a83e2c62a29d4530c1705ec0b986078c0e208430554538016314ca2982a728ab208c0da5453801e002c6298137054e183441481b4a8a31124223800aa89f51242df544d85d250f405f81cf00bd51260a481369adb35b4a24864d0b46003c03c807708a2162c491868522f211cc2b987fea89700f442c54499ada01dc0078891219204dc0a49036a88f0b4c64754458eda3612a21c67f08ee1a02a00c03d28022bb2a20c5a90bc950fe4458b55118150f69b4943b86da0c3aa1ac50d0bc9500601e884716154db6460846b117535b644c82ed0b462dc444c85a305da004c255936d0e7a131c02e854f0aaa50046b69434a87320cc35d5437962a2c6c2038b06a86b22642d186050cba1c942bc863921fe1cfc39e90c9075623041768705286a3a9ca16d2e5285a50cea179432a86b1c9474a873f00f2103c38282cd0ffe23bc432830f285a5094467542f9ca24c94a17543396022b9c57f8ad92863134c853542f8d76101c54881c314f150b658d940fa64a3d8a74ad40f1d2a2bc29b6c64d26d950ae74a88cea8532164a13c82d105e2c12a12c87310f62c4aa11c383225535be4198d6ea8373e5c430536d913243241d588c1283604b41dc85a300f201dc009840f09561c14302852d0a76159c263805f0e4e1d0433f868111de248c9b6819908a606dc0e7828d284600f4a078aeca8473944964941f1f5a278c5e18b04a5932c6453f8b0722b62a5a860d0c12591508658991c91619507e58891c91615410e8218b10a83b2c043cf8afea837226433194010ace5066485867ea803198ca0054179622101c5815415960e20cc7b152e5960a2c3453e92e515293a564208e949ca33944580869315fd504e58d8b132823353c586487590e621d458a51f785da47daa07c8471d2950365828a9514fa00f48ad540b8c9a1812a04c6a32409501ea03884b10922ba2a03ca9f108e2a92a02c5150cfd500e01e8aa910962bb2a00c5a30c094ff60198035067a01c4039806f20aa4ff4039807100de4154418803d10ba216c3828031006e50044bf8719136e130c28f540180de00dc039807114360dec91090af01821c342f98157136e4ffe3579034a7fb0d0c1a5833d143d4fee30c91390b26248c85e92b10d014fe65b6831ea7ef21cc9fac8f1119d4aae8df92aa99cf) (ReplayFast.packedGroup 6 0x5439e89d11086275c439945ea033366c68d4f7fa84218e42d18895081e42447bf860d0f3a15e480c83b9246621cc3b3869f2442210446852758c9e4db2791d36d0c72168c226809f112a2f0c25582af085a110c153843d28c2471c7918f7f104e04d429a9091078e145498e91bf0b7e02d402f83f122021cf4477947b0e0a50ac3a092e528d22c64567927515514db6a1085a3089a027c44a8bc309562cc45b193631a3a1814038898500e6096c1d59091118248cc9c0936d1d421a2ca1f9138a6db274403880732466103c3ce936ca7032f0c04f8895089a2d8c598807100e6508468e83ab118248cc01b936304b600d42d18605095606ec910868d27021d5c472943f90661c1435d81b726d54e063d88ea0a6db1cf45c4904c9eff225497d8763104a0ee43064f23855e218c038444d813e22545e1844d0d821b2ca3084bd28421314791936d089a12f45e19421013e225436094610d9613147918f7f00124b4c20789d710f24e04228845521964b3e004904d007a51da791c5a3112a51842078d1d0c0a3c8c08d81370a7625dc02c814b259e230475089d710f21ec42288455287a511c82a536d917650fc9b64f23912a16c47918008a5ab05cc03785b10c11113604f88952842113496a88c11176423c235936d91b6114296ac44d013e50842d18895211e4b5400494ad21914b5631c844d1786027ca10938108aa11442d1840f25aa12d4a5b89d700e627449d98f572196210c9b652d5912a4244306813700b601646de92d4a703027ca10889525a3193c847c5a3295a1822226cbc3013e50842d18895055e0a9c150946125a2218c84788270d3e14d4038850d0a2a4c742df9449016e024405a8d1d1756017c31c864f1d2a11343a181e1051252448808913270152464909490889b168c2df8091016e0aac382949d117650fc477844d067a0d0ca638abd163241e456754c790b652fe418882f1519527615082af293a516422654af95460d5c52d549d812202dc15082a7055610cc19e9381047a0e7a968c2af14933e9c968409f9492027c44c86c10b4652749ad547793a2517e31c936da8fe233a91ac8cf13a1378644c8b63295e18126cdc0090ae2182e44c85b11bc10f5e0ce83d6813f027c305888b26d9182e52487310c15303e49094768c17292426284c30b4612f46079483013e182c3658bc3081e1cd438e923508aa0abc1508071299218e46cd942b0c96248ca2c85bf0cea029405894bf073612441e5945f29962b8c57885ef298d517ea44945e9b374da41728d9aa993182c22a80791c9652c291acc0f14921c74a449483013e182c5e1840f086648d431c947f119e19349db543d85be50f291ad235013d35763498d5ca98f2c645718a97161e289c53254c196262aac5868fd314f952fe5888adf161629ec554920315d952e6a15949b1fce515a8e8cab923a229aaa4dc03d28f22c62a3fc64d276e0034004949b2465284e01e8a12981f168c4488a490d822f0c6074e45953e3914538506fa6d20c52607c64f181d027e3058a490d822f0c04f844d08a201e4a3f8e4b2972222c460860d029641bc09b43a5957a2a4c16983a4a973182c04f8451178651fc15082a714921b2c25e84c500e216fc9c0c0b7016a1014144805e9f0300f442d409f94921b045e1840f112212f42d1935b023652e446d8f811056520c167809f13be275c9c08976a9732244607460b80ee392c3055497a912216281bcacd23922b2a630c0790895303e41586090c0a027ca574a499786103c2d19421206e22649ad8135075604b446094af0c0a303c216842b0862192c74c8c6112422922630d45d0c7219349db94c12465303e2d1903711322f0c9ad8135295e18141d588c1076e50842558c61292e114c038849f181d52d653e94a383e24472a4bc8990e0a110ca4b800d2945318631c840f087a1104a2e864d0c964edc919921d276623cc63054af9c96126c0395037a84240dc445935b28d751247f9544385be0c4aa0dd3252971495692a8a82a46b5084a588e4b0ace510a81bd235206e508420784ab0e0a248ca5f845500f20abc15582a1295e1ffc3258515296a506c39f8fb31c5250dca1994c4a53b4a74547541ba84240dca5f845500f20abc15594af0542192c91a89230ffe1454a5a8e990cea18e420784ab0e0a1d1485e80a528d6531c24883cb283650aca6494cb299b2c0c5888adf15da499458554cb91e22afc5558a9505b20d2c17c54c9a8563d8aa63c381071a50ac7b19417298b2aac54a8aef1bae298aa35ce99081e12aca3554c3955a0d2c54b54b58b4652aca5a54bfa46a40dca419421081e10cc86594bf0c72193432593b7001248cca4394c1a7ea4132a5fd2351246508489c9091296352c4303525b960e2bc4571925b161d52f61b68d00a9771e7c46854b9960a20dc54a4c2d807a30b2a5bc65d001a002468d54b38bce377c92580e509ce00daa58d449217948d6a10903708a252bc31c844d0b46103c25587050c9652cc39f8725123a16fc60c944926b652c491a942f159223cc58354b19d2a520c91a9325296152cea10903708a20abca57840f0c9618e415585a3296652d6a56935aa967521c860807909561c14a55946ba8ae509ca3554ab903e1c9ca5554b1919e51caa10c077284152be2d1807900ea392c30394ada89216faa55c7032953)) (q (ReplayFast.packedGroup 6 0x2a4a83bcaaf082e2a6264fc5a30c32327c135889520ee418c8489481831e1de2999c36113c541de135889520ee535480c826b013e1c14a938727291252043da93230f6648ac999800b276e48cc4bf89d311e2216c1a18355067e287aa40c26b2a4e145464f84bf12461de486f9480a9ef17a40488d1aa11f1a9c12f8ea0993f18641358895193e41dea6f854f2a5216fa804c89520c614d46ca8f438ca234726cac127026253dc02f4c9f84d6549c28b8895193e3d0c80490630eae16fc6ca8651112a18240a48093249e05a408b94c9018140267a1826b2a4e12fc83b85be9e87327c13595270e4e3d0c3ce87b526461ecc005904f2442413450f898503e24f8a7a1c26b2a4e1c9c80c94d52182327c9b69489112a027c25f85bf211e54a431c853b201254bc353875d1e86549410a805f057a0ac264fc26b2a4e12fc2df8c9f20ee1f643289404a0ef1944a904c9f84d62254a9394d50e4e522483b809f0b7e54a429d84bf0a2a423c31c8c9f201254bc20286a70eba548c0f0805f26d60a243449101057a04040858fb4993f43043da93b725a6327c90e552f9d42402412f952d04aa5494919552d80be099405a8070a013430405f80b700be40244e889df12ee327ea318c9eaa5717a441580e50d4e00caa94c60527f61832a93d0910e8a1ebc34f92faaa4b002482792d3209a41544c293811ff5548644a8609211e489c04994f7a01201baa6ad4f72a413d0e2df80bb017e02d47a1898729aa25fa83bc2df05d20bac83b899513ae25fc4c28977079e3fec4e955238b7e02ec05f80b5073e546aa90c26b112a193ca84551f88222aaa92ccde324b109ae2d1826aaa370cec19c80330412492a135c26b0c464a6ca7ec88b26b63fcc9fdc17528914a6e44594f084d753f404f84ab0e0a4fec31c86190ca2192c13585170a2a1c9c3a0929b29cb3c8ca1a94872032539447790c10d12065ca8d54e5a86a521ca458b7d29ca0d0c6dc81971ed54a6e32594870c3240642559435253623bc8608689032e546ca0b8b16aa3723c453e8aef1d9b298c1b58ecca53712ac79184ab0c3219443259435290e18e4a4584bf2536248c3bc819500be32e486f529ba90e2df41a18fad1a160b7c8f080eb067509aea7e93fb0c96521c3288619013e12ac38284c700b601742aa826b2a361ca47289435163a23bc86082cb0ffe1e74a0b8c9c963b521c80c94ff16fa3e4c1a18b2106960d5ca8e91e125362c72a8eca570bde2952a8dc64b290e193432886390e0a1d14a1a951721825464005947eaa331eec1619458aa2f545c55e8dc91551545e5be8f9723c23eaa5bed01910b509ae32594870c9a392c3288639291612ac38295170e8a2df43068f65249e04dc00790230582080c13590c105621e74465925a96fb521c80c870510462df492582031a1e0ce4860834328e6216ca825517808a18349278e1b026e083c1a040459046545c00480451eba0d02a8bc7bb041e52aaa8accb90ffd544ea1a94e5a9124064a7294feaa232c745938a8096fb208c5be550d957e108455551ab8232342c8d58114a7f718649fd8923280a543264ecae1161a3274577550f957e2c5c5558aef14c60b642108f97225d51c63cf8e30a85f50bc5515435a0323d8aa17caa71f2a3d7a9fdd4fd013e1864a78861921824064255870528e650d4a8785150e4e1d04340936d27f651c4a1794eeaa1f1864a86d091098e1554a85c6070d0205a4a585435a86a521c38284ab21824064a39950b0a2a1c9c3a086812a0a4fec84654ef956e105456453fb8b7e02dc8f0917929de4feaa85c8232122131c303805b0aaa493c1a0833b04761d1474986f30de2083c01a857b02620022a84d091098e156c3025507957e10545685505a182540e55e8acf082a515aa80cabb082a2b32a7fcabd15521084a2b5435a86a131c02d90910ab6181c927882316fa208c84884c70e8a016c2ad8607249e17b43798340a9fb027c44894fb8c9e2052a7cc1c3152953de28a94f2a9eb0b0c3ff4137801204daa79c64f1216186433f536d962e29f4555835526d953c6302908f29df01dc72554ed88222b22739d31d115238b473954eb870a0c42a74c64d0af5535e17094d6a9cf1cc439e84c6a9cb3e5c42d54e395460d2c54654e184b61d9aa6fc7350e82131aa6ec82b05de0bb468d54db8d8220aaa6cd0f70bd5535e17681e0a9ab320c4e94f7f85c23dfaa69c3b90c1d53460bb924aa99f2af46328a92a9970d5464154c990563d6c172806ea98f0b8c1728d1aa97b11a434354b782ae056418a507f80ee41faa4ec36f2885524655980cd14a151de15788e488e311bc2388686a523243c948545f86e2510aa1fc2df297950860bb817300de0bac051538187aa0f3c5424f439f5a3d0c567536d961a2c5c6418a7ca63b2adc4578ac8813f186404f5275a6d20c42288c2af0a2141fe03c8454a033509c5818833162d3c8e5818bc39622101c58b4b5b8592523a226c68708de21aa04fc40f1786027c44a844d1e461b04a309019097a50845ad907f1b3601cc4eb89d110e61cc49674b5b8b46225483f88e316b63a8283fc5a3112a34741db8e00a0330f4c1f883f30752017c2a787669eff46fc18a4f23889a027c44a85a31e4623041f883f3075641fc02f4f23a4ea5084226936d1e46366c2d1809f1786103c7bf84b52032) (q (ReplayFast.packedGroup 6 0x1cfc48e81df1d4e4402abfc2e1001609741e083e3123a4402a7dc2e129b5506617083e32845352e564876d159926262628f7e8c03168c2df80b723c204c444c8c87013e1c14abf94190e4e1ca4848950920c611f4a7d860113a601c44c4897f21c651fc6a554198b4616fcabf9019016e478444c941921221d14021950920c611f4a7d864d2b02274c4db8071130e0054a3f89feab030b840e5800b04ba07f416083c106120902a0cc5a30b7e55fc80c80b7017e478417088990e0a145425f8741283246fc02f9489078236fc12d825304ae04cc4e98de1131225fca3f836b10b555fe2d182e11132536a300c64d05c22264351860099bf2c0c53a8cdf159155e65888acd145629e2aabcae914e22bac9308a9ea83f2b3ca0f8417155151968609465163151bea37800a8c03002c12e83c90c0220aaa19cadb0bde2ba2a0cc64f283104c609894331116188cabb52cfa59e03aaa19c1310e4a50caa85c20f067151ce44a8b07163620cca395433826242f4abc86190b46555c25587050e7a1cfca73891d2122016c2aa86892a52542c44a8e9510d639440859101070a1214a1b94590f3a50cc64e557d871e21aaabdd54b239d55e63988130aaef244c45d550b8c96542aabacaf114fe2b8c54b8aad14ca00ec1a380cd0be203eaab9c5a32a524d6c725957180ee5122ab7c10510d501a6210835300d13f465608b0f1fa229faaabc09f22da04c2a96caff14ee2b2c67c8a8eaa1f282c5555503906637faa7eca751592308c551544385be0dcca21882b035234028b6c891120e45b2a35ca0b15514c2e7ab88a89f273d5c454938115822a0c7128aae9cc72c345778ae11dd62c4a698d3812aae2a0a098c6190261205606d924a826f27cca814131826e04c444585a326b653f43028e4b00ee51aa23ec5a90c961812135c47d105504de1358131111622ec46086cb0d821f6475082791e6605547f94131902a09ac382813702621ccc38e87352616168ca588d311f262c4456f8b0b15522bb42698e629f2734c4a448f93101220b4a4bcb0d16261e7c64e4f939a623e4ca4b88f123c2543a7c9d4891f2647847f34f93a1c63e4a698cb19161e29fc5718aad15e2559c1aa85ef1a6154765888a7b16163f4c554530b826204dca58881504d604c409b809f098a168c38e87350e661b2c382951d2616525c58c8b1116162bb4a188adea92f5224a4b88f12a032c345778ae11aba2c4aa4bd42b291229fc5718af1152e0d842f7885ea6171c1436587330e3a1cd42d184c52a3a50aca44952d2a021c14399871d0b461b2c262951d29124c2c491949721c60ddc0cb86890fea123aa4bd42b292d4ff631c8682a6171ccc38284052616168c36586c10b7e512405d80b126b63ccc41193fd2ada08240d58f5d26d6162c326867eaadb0ce40828340aa5b522458c8a7f152e0d8465f551da91250f4860952d2a064784985d0e310b220b45688aef2616298a871d51d21c617cc56a556b95621054561552da1822c645718af10bde54b2a80cabd14f6515c00d8a92a9ff233ca7f9500aad33d74925833ea9ff1e7c99154b98aea13c2a58c64b2962392c2b78ddea3d30c4c23c8314a0af4da48f44f49813200ca098d56904d61cd438e8815026e01dc72587050d821b2c7a485a320c6208c82b90c100ea085ca44813100de06d49a68f91285652e480e908d29fd407680e8ac0aad31944aa1c92324ed3d2603a871d0e6a01dc72592cf013e168c83188230682084c00785a30ca245e43f886510b463d22a96d4891632559c42c53239572105456552cf82f205c430350578ca2181a09bc81504d61b2c360809f112a1c7439a85a3098a0584a969569259e415c750908f026e34744919542a0af1ed49918a1f001648849db9233209e274c1aa9056a59f55a413586c1102a1c74a4486cb259d55a613584c52ac954b613586c1098a205438e94890e6a1b2c04f95690b46058444a92cf124650f4a968ea1211e04dc68e9543aa86437c13c82c92aa719d4246552da8561ed4991800b25a648cc827905513a60b4c1b083d51ff14b3e2d18161112a55ac750908f2ada518c09b8d1d0b7e54b490e92d3082a4b3a09bd5531e66095409b556d8b4605849db952d0b7d55ae860879d0f6a48749698ddb276d55a613586c10b4622546d6882aaacf2c644168b1aaacb22543288d1d1b2a05a43ec87db0d09058644a8160aac7017cab0c0bb272d058629d8160aabf0aec144555d806600d400b555b952e0d74569555985be0dbc187540b912a14eca0552d196ba297a40ad2d10cca224404f8814a5a3224496855318c9e54c2aabc3d9155d3bf60a58efc985700f4615555595662a7c56284111c8926860aa89a0aaa70164095807104c9554655e8a7b16162b3c6118aa8aa9f0b645544d07a4363e1c683554d906e0be2aa5c091006555261ce8d00aa8f0e04189552d912a551429a908f1d420954a9655458ebe0aa43b35543aa5a16faaa0c34b06c6293aa9fcab71c622a8aa9ed51110b554ee0e48240aa7307240da5537826201ba6d6c2eb1b5954c647695310c0954d60ea830eaa67192c6ef550596fa54125b9c2e316e553c6a78935b27f616faa98c5731c9554be411881f039e06d413c8314aa4b3eac5be55238c9a002a64fcb07105e2c62135c26b112a327ca90c623122e01b2a6acb03106e) (ReplayFast.packedGroup 6 0x18e400984ab0e0a1934325800d020e12cc3a0805f03c2094c15e8289266a565c7914107a9124064001849b093e2264060945d0b5e183409680130022027c25587050e8a0b040b081b107824c1c7919437020e0f4c65c85552669041e160870504060ac43ed885b06860cfc12092cf020e1a221e9cf2329124064a9e41b3959a328c55341b184a60aa4a07805e82c31d14160948920325174255870507620b9c1de943502c20a2402f8555299a216c65c951082c34064382823d091254f4a0f4131825a22642d786cb0976017c326800d04a60af414483b129b503062d7906302c2551400640038362168c0988899036606c409888992aee000a00ac9051cbd000e00181310c02168c0d8801511323a44306812d0c16539c02e840d123e3ecc06085be802b000c0d885a302622264300809f118200546f0959105da4c9a00ac8991d22182c83183d30cc6197c00a82ed248e002a00ac0150e0a1cc439e8725120a26144db94fb130d0f4e44c8e9120c612ac38287310e7a1cfc39283d305da0f0412e800b0cba50b21e9c7250e7e1cc430587050d52270c4e8898712fe38d47e989da800706c42d181311132000c0d9c6050a9e539a001c09f02622f0c1e981b10b4604c444c87310e7a424430683b30ec61f6400181b28c070ef43b343d3813e04c444c8eb5118206ce0d8873102621cf4848860b130a1cfc4bf8725130e12ac300941b1c4626520d8c1b10366168c0988899013e0f4c301893b2b0a0f946be90c08c07027c09885a3036606c41e988ef11322f0c301860b0c1a418c03883b30ec622ec3d8947e8c0723bc44c854f1f424cd432790c087a723bc44c8eb511860f4c5b189d313ae23c46be89d087a7226475a83d30c16418c038864f28fd0f4e44c8eb511de180c1e183c505de09843ad806f1ab251fa0d8c09f026206cc5ba8bc30c021c140d894df0a9e182c4e98995007a549c65f41b18362027c09881b316ea2f0c6c885a30c021c141e94bc3913243fc3018ec087a70f4c41386650c16274c4ca803500660d0411089da8ccb209c44c86031c390f4e332854f265a50ac1e987b10cbe3e2475094011786096c1f3805e87a750ac3328603113252248d683c904b609843ad805f07ce2f0c8048d9a836306cc09888990c02027c3828eb50362537c2a7860b1182274c4ca942b007a0f4a75ac2ed1d6906c66c881b10e8a2dd40d985a302622264300809f0e0a2304a15925b0f62197c7c49401178624346ac525ba8562264a44925b0a9e180c1e183c505de096c5e1805f1fcf06543bc41b18e6a06c21e9d52710b506c636586c116ea06cc6c885a302622264300809f0e0a06c41e98fe705da098c76281b49fcf50ac32794891132496c3018fe70785496ea1588990c16418c99089d31fc226520d8c6c116ea06cc6c885a302622264300809f0e0a06c4a4486650a9e180c760932d1c0246b6a158fe785de0b9c7f34665913218341d987668363168c360816102621ec43328f891d42423c03881b11c013b061768ec09f1319941778135235a366a5bac5a302622264302854f29be496c30081b32b0a50ac09888990b4624ec12d86090266181429d8d91013e1c146be948916ea0f0464694d725912dd644c8b6316ea0f941418bc30d4e3a8c7c4800aa4b704c40d988990b4624ec12d86c11d421b2c92d92c98fba0a2292dc1b30262168c5ba8e00978742344e941b3826222640d988ef11762f0a731c2cd0ffd2f0e09888990b462f0c748860d025a418c0d988ef1b2254c4a44958d05da564c300809f0e0a4304326864b0016097416183c107ca017c2aa87ff0f3a4b243a0925b299a23c473152c989561c14972941728692f0e0d988ef2b26168c0988899280a54220d9c1311df206ca1f8ca770f3e29e20d9c5a3026222641f88e9120c65634176809f2a4606cca6f855500ba564ca988601026222642d183f11d22183409686391b2212ac382840d059650dca2e9489197106cea9895930c0204c444c85a307e23a448318d912b1a0bb404f87050e8a14545e183c11d8a283c0d9864d28dd2f0ea44941b09564b2466f959717854b2644c8e910c1a5224964945d025a0f9402f863921ae11fc65cccb928b10fc66c89531291204c4ac682ed2b26168c44c8601013e1c14a8495910e82095c1e083f107ca506c964908d2b29565ea0d908cab2b2a4c5888b17159e2e0c581552387820974a9154f58f7e2434a7a55318262168c04f9530ab27168c09888990d824814ac6559191321814304854f025a017aac7caa7082e2b32ac6c5a302622264300809f0e0a3784748860b20c6274c4ca80711062549c01e864f10b623bc45d947eaa4f00cc01a834306960cfc4ed4d919b221c7439387292a4d56162d181311132561449d558b807a3f828fbc4c500bd36462d1871d02621c9c84887050c021ca430591f71b2134ee1a38d3a9b2312ac4ca8985138625fc3478d90ab1315d42bc8702a3ef1a8c8fb558785da1a8ca37820b8416002aac2c3f11181560e12b81b4aa632264a984fe79fce274a118c231056153e6a7c8a7caaff2b2c20b8aa49d83098c1e446018262226404f82e10c02156c2dc8625237e3b047bf54fb908e3564269879d18cd519e5518ac9082e519a300c601217a02fc04f85a323c204c444c94fb0e7a4244263950920c601742aa864d2afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1e045258c0a14943a554d7a6421b1c985484f85ce213a331c663163152ae0a886849a3b189468e549795c2134c57754938f7a1ffaa46c7bd11d552162c287fea90710fc21e800a9ae70bbc6b9547f8c222292a39c6250b8551963048605025a14c402f5327826a4c9c5b14fe194fa3f8454a54458cfe120c3404f3587063cd2826c009209950de59889d6a86b002c0068009276617bc4db51a785ce469aa16c7b504c23a82768d4611da14bee29d87b325f5507e82e83c8a82f168c2dd540f885a261a985c5a32615501642c8861105a29f41b58a62a6d7076c7bf53278526189215cc94112ce0ae2990c5a300064c2e30c85baa59f14dc00652c99b7e0f1c1538266a513065c0835265a1be017a92dcb0d14fa2c5c568924786ce320a8d6c283081945e62c58470a2db2c2c8538b10a0c716bc00681330c1d402656783d915253da67b4901c9f1339ecab44c5998b2017a7c2c3cb26153d9601e8b0b10922aa27b1c67b09193c8e73886e909a62b7271ac58b29d106c67bf82e104ee06c270ed51f157d383e34986e69bc31db45644d9b806e00cc2f54d9185924cd41444d7d84f21d9a5bad3350789282e4238eea8a2b2ac45378adb153a282c56140458f7e4a22001c6190006011428a4b1d8c9a19440064a4587820a7424449b184a6017a4c3c2c30919027e44a80c0808b011448e809f0fe3222c45d409f8006126c24f86510c9a00343f8809f008a192c4c38b1d22da1c943988e95123a1cf42d7801109561c142df8a450d121fd44d894372a0223cc5648acd158a2b2c9328ac2963b247432885af00222c74522c5af002216fc435814f148a042c0cc4b1d8c9618e48b6945d0e4a3a5448e873109561c142df94f10d121fd44d894730e4a04c24d8c9a11489261e00186510c9a0034022849b013e127c3f885af113245b4392864b0e7e1cf4398849f09561c1441582e128591fc644a95448a2f0b2c1ba8486808b011400185158022126c2d79179020d08ee7c28b16820f1fc434040458006126c2d78011020e0114445860d20c65232022c1070c72000c008809f09561c144c389b11046224444a90c10c9a192c328800d058612f402285170a2a1c9c3a0877928b2065c9158f5306825392022c891112a192c25e90c10ca2193400682c3290e23bc04f84ab0e0a2c743949519008a1eec2aa8675286a52ac11d848f03ce4da41a18b7511e22c445818a7b288a2a4a5bad2592a1a0c7c5554b1da032521c3828f631ca2533447894969363261c0838003093616bc008809f0c1a418c7b289b10c9e051c11d90c0930f000c083898710e2208c4488895097a18e4008809f09561c14326864b0ca2521c0068b1d0a2a1c9c3a08b75026251ca5bac6510c96193449182c30ef21ffc0cb922b01d60d04a894b1d930e224400181071046225425e849f0932027c25587051afa51cc3268651001a192c2d78705163a1ca45ba4b1da90e1c143a29505163a0d0c9214d7d8006261c08384bd013e1934328800d0c962254448849f093216bc25587051afa1ca45ba94349afb1c143a28cb9163a50d265cc82324dd261e327898696fb53b455b4987813e000c08385af0936418c24f80c10c1a00444d88f65028e12f411d84990e0a261c394946516eb18e42d7864d0c960034a4387bb20c2545a4c3d4830c7212ac3829489026250da3f9c03d16f908ee491864d091a0b0c006423184760ac2098d4ff1195041e0838003093e226424d85af0c1a261c46041078006126c44c85af0c1a04b48318013013e041c477864f218251fc16181312a32155433a9335091904c611880130c9e51fc86082c311de027c25a84b90e8a017c99a8131047a1222118c64f00261b2c25d805f02634304a3f93350261041e3278106836346fc1e0413184a6557a083c0030936127c44c80c10b5e418c30681070262126c2d788990c1a0ec4a42413182621ca438e87d9025a226424f84990026027c382823105c20f040d8805d04ce0a9438146639552105c56743d39592328c55142319132127c2d78e3304622a4c58b8b11160629ec1d9c1c31add08c6a4d9524826304b409883b1076608c41e984b9237d0f4e38284ab0fe61f6404f83d309724cd21e9cf232912565c1e9864d001a12ce10182b0846322642d794da8263027c098889905c20f0425c81b18cc6017a098c7f30fb2027c098864d001a06c425c805e8363094c1188288826306c4009874503c212cc098466384a6524a0d8c6cb097604c6326805f001a094c9b541078006126c24f8899018216bc306812d20c6126404f81070e5204c417081b1237e0fac1f1855516ea198a592cb2517870d441aa8a6c8d5317bc5624663801a0b340b041b1893e0f04331829d0361198e009866304cd04c608380030b5e126c44c90630c1a04b424f81310e52027c3548987876220aa354c01303c2127c24c86a900be1554719898716eb1eec3ff829f0e05261e009800d04225622354c49f0cc60af40d882888cc700340b0827507820b9c7079588820f000c24d85af11321834831849f018204c4096809f020e0b8433184b300be46fc1e0825304ea0584006466385c25224a2e88990c72027c25587050e8a193400682c103620f048df94370aaa5452300c2c700bd05862b585790ffd041ea448003093616bc44c860d20c6127c0608131025a) (ReplayFast.packedGroup 6 0xb9c215876fa66a4732305c21f033e189444a94892b323f8402f83b912e2182c0014629959e2aa42e8c37505961d040cf8923091e12240ca818f032e017cabc80430506162c12082031eb90a5e0cf823c82cb0b1c0b2423d85960e0449193690911067e2c88ed282cb0e041fa89230911019ea6b81370e825224382823d16062c5c2e88b110eda18a454980671efa2af2033c87316221dbc585879f0d1a28fc50283a122da353c4668563052e059403389650eda067c3a6462996161e7c58b8873291218a455e8ddb159e0e046a788cd1c62079c2078aa910b30b7c19c46298b462c2c3cf8b1710e62b7c31c948911323bac4668aed081e4c9c31486251a3a5194ac88605232604cc4e98839244e010c29695808c530b8402e83eb03aa415caac86628ba308f458b94d716062c2c3468639203204dca4488950b4650b454985d1157a18a43128d1d1662181429a805f024e04ac4e9908f0ed63df2314c639288117465498b1710e618e438286290f020b1c00193cb20c6216455483cb07ca0b443318b27293220742e882f915da02944ba542d8b46225431c81370e82535ca16862516621814a849472a85b04dc31c942d28831e04955542d843e18a2944c7ab14720a5c466421f8f02087a4cec619133a464ca2480bf18d6559242cc25b112a35cc12c89d2847b18e4a6b9019026e1d04a448705047a2b6442c885b0bde17d45738a5b0c324a2496d8fdf2a2108f611e94d72032535c7289071a0e24c2a2dec3eb03aa0b84187423d847a31ac3c088950c72535c09b87410b46189468e8605029242448c9423d847a000c31c88950b46189468e86050a6a489c2de508f8d4e4bec00587b5211d4d8e4918bec847b18e411e92ab8b46017444a861917be2cc4ab294ac84b3072412c82889b230e340cb8490992b1a9429e8c3e932b248c0c78bec847b18e411e87e50fce1e04635812d112a1894a5594e4847b535c80c8137291208f2314c89526c508f62d1863920c62254382861917be502c5b1893b0266087c64a89950c5218642d1940b192a087c4ca82c704b6000c4ce870512460f946c8823d092212240cb842b2a82216a831c8950d4a14f497d942d20c53f8617092ab00bd3256353942d001526762c88fe0843f0fac163821e8c5326744ef421f84b607541444137992a4c843ca86290efa1f9410f915d026d325610f8b172912510410f93210ed629eca6b8b0316161e046358c9529a5182e44c82e1237e182aa20d44128af2c2c588879f24b95106a6b8b03162e2c443b68a7b16161c14a208acf28ae534e6c98a92a8af2c2c5888fd315520db416f8e059a9e38148e4544196222c2c3cf94891bb62af4a6b86390e0a0e84a2b944115d9515e5858b0316221e7c58b8a0710e61a3451f8a0529121914323945708322cf44a394d303d6093aa69c76d0e995106a2084c922d94f2e17385a3112a534c99393cb0f661ed48268133052634729e5cea313a61a949e554d3912a10fc21e904d0a761ecca6987629d471a9c1768ea2a64f0bbc99344d78f52135c371559b887e10f482653638c4a4d8aa3ac25928e9087e10f93210f021f943f38c6b0c4a566a64ac6250b463252acdc689029e42f2accc2e1237e4732acbc07f01021182827c009209d56562c78560ab273e7446051cd912a4732abccc6b24c954863da82c3085a49c424651cd87860f0409691cc9da71dfc0018fe087b71ddc1ed8ed2aa0b07bc3d58a38a39b096c02f4fe18efe14d430d85609b6700bc01686e699bf2254a9042b5856a36ca10fd4d729123f8466f821f160229e4382957910b60d0c1aa836b154e297c16f95052b2644aa838c7050956362c0014df984ee37e266fcfe129ae5224a13882f13e6222c3118fc7283a2b243f28c871bb62ada10fcfe129ae522410f8a7715fe1c14515885b15960d541b58aa52b2a297210fc87b1fc2535ca4487050f3e337c10f88cb20e227cc536885b06d2292c2d1862323c141c631c9429214e13242e4944114e1087e42d836706d6087c4f992db14a5087e8e694290c720dac6a790a7043e17246b78aef20e2530266fd4d729121c14acb89f319bd565ea6b8a751fc21c1458289e306ce0d541b58ac91546296cacac2df28465414ac9d3690aba000aac6c9232b0b065c5f9557787d2230aaafc917118542360b4814703313f86a6b94bf1fc227cc846515b881e2e1a7f0d4d729121c1480c8fe129ae1c148ad955eaa7b186489c515ba91254f4a2e94890f3e55dcac290a72852232c2e48a7122b62a22ac2c79f214e232c2648639288155de53a93331519557e53c9333152154f653b8a8f22b62bfa5bcca7516f22a8aa98c92306da16443fa858b26d24f4c2445527a7a60ceaa92d3591ada5562a91c36706d2292aa8fcab90f3e2aea846d4890e0a4232a8bc5a30c4616ea4d5c78d0c3a26aaa8ac0d70065544e05c8316aa0b168c59555018c9616a4a2085e7010e1814307861f249d53fe543834b153953ee1a98322a8e714d44b8805e8d2b10841aa869492e3168c05f94728a0b24c44b88504a9e317d42f78a6315de53b63258619251115fe1ea82d3074515261b0836b1499141628285070a9215faa74ceeb15dd4b6e2d1861923c148d699a884e8c170f1c3aa860b0c1a20a42d783c70786098c20792db2469539649d860710521d541e354db87ca)) (q (ReplayFast.packedGroup 6 0x535e00880e8a9a72bc43cf8aeaa99b4a7454b54c795ba1e7c57154b1a83a2c1aa56cabf14fa543c56854ab84fa0a0c24654998b224da2a39c3471525519606694faa8c710e421d904ca8af1e640e886d4a883076c36a543783b25272a16cacd06a22a9a630c07718c1505e0a5805ea8171c147c053cb83aa55629bac1930d014cc6382944aa64f075c80052fb8a7630fa965cb4f04f2102293ac38124e94aae21c843b24654a6e16284869c1f07c4707527196163d94a3551cd8f621dec8e64005a9ae00122bfc8790afd473634c94610ec2269c36a51998f7e239a8c9cc6b25f545b6173844126ea4be288bc00b001a2612847d1931a020c4c0e786249c4f01dc03c87bd089623aa002c0050c9e389c44885a30c3254f43029091282d41c622388e6a0c706543425057871a123a802d3812331389e485800481831a9429e80c09ae7209409a8e271ae53f8675088270791197e448865f11c93f6e06c80329f4b1ec4448864f1f493cc631185a3111622fc45d83ef1f3a15742a9952923253bae82e935a9da72a0c1b18a509d9b0a940d582189af321fc4654d63850609fc1204d1d817642f266fcacb06ba2a3a64ec839193a12d4a634c9d90724784798942294930d2c69c499d84c606d23f8c35d149917ee0a78151062111f675994c684b3392445d419f85da560a002d4d7000a2c1c587868d193e41c2033c2ed078d0016a448067000a2c2c0cf825913e618e444588ef159e187423e8abd10fe105403694bb2595096612c819f00ce23bc30e85fb0fce52ac5ea45fb8c3a1fc223ec61d22b909660cf825900cd0a5e0bd900484b323bc6b14231854e0f0a0cfd4d7000a2c0c03388ef29121c148608b17052e0964325847d0e8a533430c85a30ca2193482682c30c962bb444a819f0f6a2d8c99a9369152617ec530932118d6052c3068755133a08c4247499d881e10cc64e447d96161d0453d847d16221db4a699369097e4c2a292c611115911f63a08a7b0b261944326904d0586067c3da936928b22a4c3b58d9284b3001458b806729ae23bca4487052a7a096423e8b0b16221e7c581876d10e62264292425980ce430412c829780ce4304a6b800516062c2c47787051492192c326865115da4134161899d0e8a2b7c6c88043052e50c458842978ca2193482682c31b2229843258aed052e2d8c5498491091a0dd42078c9d9bae2aa24cec6510c9a41341618619162e2c2c38287410b2629ec3448b6316221db44ce4b6385861ed49384a4980ce001458b88732182535c5818b0b11de5224382953d0e8a2924588876d0f3e149444c847d88fa5332292c6190b462c0c585868d0a492926a9e82cb1b22010c30c85a3112a502c59882970c12542482e9192933b5474219848906da534a49dc28523650a5e165819f052e4d8c4ca8c53032a04c402f400580ce23bc002885b9116188c8ca806d11762f54724814b26b6464a002c06711e223bca6b94890e0a40648608b0d19be1d14570800510b6192c577893b16265294775493b8ca219349198ae129e2067c99a9369152a289c53185fb85961ed493888950c320e3434485fb091e1f9c524485b800a019c86088f1291223bca6b901919be2b84586870504b22c4ca52885b29d211f630c847d1d72041c0b58b6290b72b8449d8b0c84b322540cf8bdf266a4da40a5840b18d64aaa002c067218223c4a4488ef29ae40645828cdf15c253c43a282cb161a1a3438282590c9619343289233000a124424482af193a49c4a52425980ce23c486088ef29ae522480c8b0519be1d141658d9114c62b84a788b0d04b252944ce885b294a2c343468705132a32745b1c6190b4652c42dd499d96262b8458687051277226423e94e884b323c447782cb1b22298c66f8ae129e22c3430c85a3112a2cc45ef950904b2267442d4259912a0b2c5b182591275337e30c87050e8254f42c98a7d0c961a2457781971d9925c63ca83fb118524ee44c8b63033e2cc449d805f266a275c414812d04c60f1a42dca271529096602c8c6b04b250da314d335085a1232098c38103aa0902033c62900ce522442d8639111625c4a458b8f026125c62d1862322ba1f9400185ba90b718a442d80670c3a168c94d941690b7019c30e891722b918a666f80668ba30dd43058f3d2ab904de1e6835d08b9019ea4480670ba204dca2b8b16826f1744a2e806729ae52247ed80670ba25174a4486290e0a535c09b874100ce174468e885b203252244b88adb16122ae43b68dff159650a42fa94ed14b925c638294d7291250a43829489026e1d0403385d128ba25c4a6b8d1d10b617d46bc4dcd89f6429a6bcc8cb119e1e7ca8f842114be0a345534d1da032522468e943328513476a2e897113fe4cc24b8cdcd15b9216e09b874129ae226423e4629a94a232a305c2e91af1174609b85d12912019c58b887310b62af446588cf20f237243ce840f0c51174642d946300ce522430594d7026e1c142e8942888fb186423e909126151746467840f11961e7444a87410bde540455990791b922b142e88b2090b7535c09b87410b46186442d941692cb020c03e8a2d09a6141a42dc8950006424488b8c6a8c17019c09b874129122b8430588730e822ac446588cf1b921e74207956b0ba22a72305c13700ce535c80c94890c161d04382819f10b62a1c1ae94ff1586) (q (ReplayFast.packedGroup 6 0x592e1c58b96ac934cd424554c7a98e2b6ab23cc6b0ec559160b68686ac27584c58d56438b0e1a02ad0ccf72b422b62b20cae715b22bfc55194a314e958fe76a8c84ab43568457f563d99fa0f22b1dc8f3115158e656488f328cd37867ca958f082e3782b0bd04f001a4884b0b8a1eac6f2b2c5628ac3226a2b22b1ac27f100558ce166827504fe0f02b18c28503c5589e5788aad2c4e2a5ab17c0131fad58b64798e3eac57356c82a42bb857618a2b14c391032e36e23c2c69904b61e143b356279bae2992b12c0430495588eb0f86cf0aa6017ab10c15f08bd587e36982850d9d56b657795ad161958761568768926f27045008a3b126d586e4dc89f9146624dab0cc037006617b2b0bcfd3138555a62289568ac2b0b041018248aa3b547455f4e098e7e476a6b9c5a911320b844159065006e04d46b986611c12002405183090461481634e9204846308c41e35613961a2a545688a7d240e2aaa655c1f11955584640187f905460b32b07cad915b6531c537896b153958363cf86930e22450ab05c76d15215826073924aac0f0b04124506585da4192b02c91123a5580eb01957f119d57d62d485e50bce021cafa56039c7e06cab00cc850d9d57fe39c95b2a4af183c92b8608abfb2b2c6a78acca4870b9c21e9242abf70d141a68a66abf30d1469c55f7959629b47e98accabeb43dc30755f3887a10fc7ae833cabe30a1c2064ccd81be3332af7c033006a0cf2af6c4171e15525629d94950c1943f638590fcabd718e471f4d73826a209444c8d730c1e14d48df4ea58f1e3a92af4c69905c2074c4ce55e780b2076c5a955e58daa000c36855e38526099aaf0c2e70671577e1a681f1103232aa370c2d1068a1b846c45579888a23a2893c02f0056449aa36c44328da111400695788e871d0c8ed4d8990e636228f2c6a523c957761bf95db8e7a21b2aeccac51c4a2bba43fc87910fe2c6aa32c1f128c956c60ec95b092971a644a552d1a5a22a9aaebca5b16ba2a8aa8ecad12a3a29f2ae7c4472b9d52b6a568aeeabab248c161877b0f6a1feaae9c37b27b91b863708caa99a3247439e859319a148de21c9236a33b0e448ce55d18872573e4829198ab9b103c61c49b78012003400589b6ab971a643bd9460aa0b09fc3ff42f18022004c17853e7858a075c9174f7985061b5a786c5931e1935167bc8d44a6cf207c9f34df18b5637c241dc44710753d1e1fb8f4687b723cc1ed534790825412513c831144d4afe39d9346813f14f404f523d80a24d9a90dc88f2479454e444915298bb0bac95f4a2b87da28aa32fc7c10cbe1a7c447916518ba2394334921aab93245c7e34d0d9236466c6868b54a7f31f04447890711ca193c34f865911ce05ec90dcc530e06486c153876928c2154c96240cf908e0c8406880cf27f135169928d44a95b211ca5655c78e2a441a739cf791ce5006e462801aa9e30db4a7842b981020ae2791c8471e45501601e9404948b10b452252c985c24b22a34c03d28d132fe01e8cbea9671684a5955c591e622ba41dc7cd1075250e3aa8942ab8723cc6ff52ff80ba4bfa7a3c0591e8d356e4258d5a9ddf0b847774b638cee2d8a8b6c89322d9135e42184d687b720cc1ed55058e165412768c8971da106c602e81b0aae716e4ab952d582f64b52a14c03d285151be176946ea7831a4c9e04a278bea289a9a3c5a1268d4dbe1b8936ea7874f0c08952c1912a4b0288dc84922354b8e00992e2a503248c94052e788824b9a989c7272625375601e8dd488fb20a423e4c9d8b42327297dc89525f5292601e8a4882630b14098409f8d4a027aa70c89729c12d6e3ca8b5aa88f21e4a235367850e4d9a9d1c88900d9359e3518d66a55b1a5c956539586ea4e529aec70726b9234e2e388d2a62319549d152bd8d3a4af291dc88f24754b762d192dca5db22249764fcb905e4c425a6c8451f9528ae16f8b4c915700f445549a3807a28aa23bc47713453e864468fa09a0b243c6824f77841e3dda7d4c03d1f513bd63538ef4993300f464c4ba1807a2e82a2bc03d10bd217601e885c9ed30e847b44971923225c29dfc69d28ad32e62198cb89357222c4d54eb5912e3ad2760c8971d812c9e1798b2699db0db467650e3909a438a9c8c655277d4b0e1719390a1bb01e49614c87911a321a85ac69721b927ee48d89fa8bbf177c85a49bb893626ea028c28700a148be1c6922eab8301fc0408462a04b1e0c81255bf8f4607d473855bd90920c82addc92117f556e60ec9558a37b074c8de55b78ab61b3aadac1f1195956b657095ad155556ce0ec83892b6346f41258247058208626aec7111ab956be13e8802ab5b448c53155ab836e368aaa2d545134e1d9aad4c1f1045544c620882d9226135165578ac9159a4e046a255a78506017aad2c70b1add568e2af8557100556863888a74ab3f37fc565559d9bae292aaccc4f30af55646308931cab072a24ac0cd9314e155e60048984aad733e45685565868e3b22aaec2ab043154fea7e8ab6aa3f54fc583551d98462aaaa8dd54b1a01544613e827f0629543e6ff8ad2a22f002488b5509aa5a2ae2a80d03d14a13e4e3088f92a35702f41c591aaa9ff0d7c72154fb834600d2a78c2df27a6546aa21c3731eb60b7ca21882b239e1a94aa550fd85be353c8e481e7081e43f2a76c8f31bb553a627894e582ee) (ReplayFast.packedGroup 6 0x598c67f56f3ae121ee4b79577f87da0efabbec6570bcd5dee42288cc979f1cfc5e75779950e3df455857778caa19fabbad0ed191201dc9745773840630d2920c29324820f0ab54c88d0c5a5aa2bb1c5a10bd217940bc9762aee35d94974576f82f24ba274ece9d20ee2332bb3c0912ece43b2bb6c4172bf15dae43d887d15ed59561769654aed354d402f50ed8b4243b45c857678b425d8cbb2c07702f232246ef5763a5d203a42df80110c6a131a048c5a10b824f9404880112ec32e44a5c85e8aebf4b6445256878b4e5a1abaec4eb098d1e2e45f878b19d15d6e5568b0f28f656d2bacc1db00bd5d5e40f80132eab068c6215753840e2eba26cc78d27c1134626684d1167d125624a84d8ae931abc2dd5161911a22f48b088baae7f12fc2e2550faa1e2b02b2cd64f0a815876361961ca9f7092412382c503c53b1e34b8c63143610d45c040ad807e0e34ba482cb26e648bc7ae818b015a0a0c2c7c923092102b601f974b05960e349b9922f0402163c0c5805f03c602b4a7d84df096e14747639057092205dc0aa810e9d8f1facb9f40ad871a02b4763458f80b601742c781e309823214b2c851cae070e3401f970304915d460c88f06ae9f04c402f574d89b6146aba5c38d017a065c7835749840a0afc124448780f201d415f824918a6121aba3d36910a6017aba2c01101dd5d0e26486be9d8f03540c58ec6ae83208c40f8e9f040e48c2b9fc6970e421b3a35dc1b72a8a1a2c35d573d91761564344573b8ada15e43435739ab9243d24e8c5a50b4e2742986c0bf07164c3408c5737902e528ab44c2cd053a0a841e0534f92264d3a683c5e701ba341a95fd2bf2d115cd654c8f7d15015cce2a8805eae63014c6af815518115cbe48b9138ae5b1a5c415572ba52a2b4ab94c82f1f015c9e1a78a609e731e0479c87faae4b0a04143848cae47076c3684ec38b0e3b0a5e9d24b1eba2f4ab90c72322111b7e06683230dbe175ab8fc70f22855c763b8877312715c6e22088e893870034004800b13855c66536836b14a55c5e0e986d0a8ef51dc63b57158f9a239259cc69716715c4e3879456a0af062c82b519988724662b88c7bf20e15c3e25084eeae1b44bc562570b8f221ff2b84c6970e3a1beab83c2012375341e0048d06ae0b06ac1085703a45e068c10c5701953e0d2c54456ff8f6e243447256fd8d46340213bc27704cd33ce16f8cf2a713286c10396fb27122dbab7dc207102133ce06d8cf2a417104490556f99576104455356f78d460804b2652af8d2e4abab11ce4b2c455bd65a981d700bd2c8e1a88b229f6f220c7db56f38e3e1a5cb284bd3a0aa2f4c82753dd86864f747d656f18912123c99a9369050e054420556efad5e2b6cb76c71315fd5bae5ae8a60add31a3c59b56e785b2212c40e56998e5e5a62b72d4a91fad5b8e3f6829d0ec134be3838d2f0489042e246810b09115b860ff8340adbf35445465317840e4c5a92bd2570c1d5b7610296db807e0912b6cd31b1f015b5e3db87270e015b5615e874103fa072412156d386f600fcb0a56d1943242c450a56cfa6365152259c2c109655b3601f91dcad97314cb0c90bf0e055b26582892f14f95a0eb418acaa5fb014497e56c7960a319c5864cdd95de298c54a8aab06c63372b62c39904855b0e5938b1f15254d1639d9344a533550494c8a4cad83075c121561f8e421a5cb0f52578ade128492b4f25871a3c928c1c1d32305384e34b8e12ad7f1a8c37e56bda97e2172b5dcb130d1e2c12b2ec4df09512df65518b7d2cb93e9639782428c9f3e9432754f388721f244754d95966218143048535024e31ac6ca53af83b64002035c06b19121b3a967c76b0ec533ce1b8833a97bf1c344304891a75e2b2a327c64f1122168c30c90bd2ae616ea327c64f11222f7c09985a30c32181448594f30b22162c2a092cf088633cab5cc70d1f013c161628f04ad6f289c53156b5858e075412556b395860d7454356b18d3a074436856af8e0e1c3456c48c19812017c46082830da15ab6163824b050a1ff2b55c3871ee95aa67d088bead4f4d5c42e56a59f5a2172b51cfad197d5a8634b84bd240a5a8441556718d4259c2b50c2ef006938460c58e10ad3f2c44581876d162d5a76389871514dd5a6e1028810ad330814380569785c23dfc1f58277078d5a563db8b7ea66f111c99b569395925a467648a6c91db111c476568f86b2292a5b8c2e916e15a36346911aad171a34a5156898d324b1a802c8ef20095a1e05885c0ad0b42443b19091075e1da2b41ca5d15d22ae48988aa4ad03528c558567f95962b145618a6d29462a6aa56d4ad161959f61d78002a62b528c26988171d1544ce39293148f8b1f14899567b89de5942b3cd2311d3d59deb2784a12ca159d63e28768a62b1edc98a567388864cda95ac443256959c63e584e90df50bfe48f82feacdf01d403782ef2bc559b6684800aacd719d4314566984ea099ab33cad1082e2aaab32c5750af21beaaf1d5e30791598e151829f0df959863398866acbf0a9415486fcacbb2b9c5518dd714b5596e12d87810ec1596637c87fc9e4f016c79356578ae615bc6b3565584ae0f1ab29c5af0b6200d2b0cd65118a62e0437e4035806a00dc37f4d07801a002cb0c4b2f965e341a971c4df25c5594637f922b0df5593e2b9856f0df5593637e85770dfd)))) (q (q (ReplayFast.packedGroup 6 0x2f6a4b6c00b001a0024501896392ee258c4b64977804e4134005800d001200dc0188f5d0b2e2f7447889d70e520b2c7f88ef9027a1bfc68b89c312ee41543458a1f10622cda5eec63d10fa0034005800917ba275c01289c3004e413401e800b001a002401b87292f7d2f76013904d13a62f6a501c9b713a6488484a8963804e41344e9896313e625fe5ed923292c7009c826800d0016002447889f313ad1e2e4438d0c8827280c3c54167823e0604209863f0196059a4b0c437067d009e0138963136d009e006800b0012450488b962b215e009c8f9897e804f0024005800d1a364ecc01b9141222e5bcc91084d3004e287c4b0921d17ba4edcaef911aac57002c0068009006e450488b96f32442346c9d98027143e58ac98a904ea283009c50f80090016003468d93b3228242bcb15904f2d162e94910562b8e7e2f749db8961243a009c50f891d10de0e24b155141923a0024005800d1a364ecc0138a1f18a2488426991412d1a413a5eecbdd222e1cc471e4bdd8c9e28c489992210012002c0068d1b2766134c2cb8027120a287c3468bdd12fe4504b14ce8b215d2f7689992210012002c0068d1b2766134c013911b143d25867ae800d001600240188bdd12c1425678e8a3097bb1cfc5ee496380160034004803700625f1a4b0d04f004e287c48f800d0016002468d93b326be26dc4338c510e624884b458984804f432c9258f5d174e4154005800d001200dc4b1803112c2009c90e9095215e2474be391d3136e219c82787050e6226140e196291df240f49195629a43a0034005800919f225daaf7c731174542561bf8b972f91274e925800d00163d740048e232f9a42bc4e98fbf06fe57bc19f8905123e0b9c22849d3af9a42bc004800b001a388c68d93b313a6287c4259629212a4edc8999351120a38f48a09221136e1cc482781f109a61afc4c25629af9a42bc004800b001a388c68d80312c51425650f8e23212a5f34857838b20aa0b441c9904f0686487420b80090016003468d93b3109624746288b5f2441585e31693a2a12b487450f97cd215e388c4e9800d0016002484a97cb13ae245c3168e092746585abe6c009001600347118d1b276600dc01885f12f8e26dabe5c00d00160024018924b022a02f4052808920a95f26006800b001257bc1739568811320d41a280889b43070c6d057c78e7a444abe1c0bb03260442ad9c0530c5a0a1c6af4f518b1a3d42a1ac62d0b7d3b5e05e81149c474134005800d001200dc9258e2317565f1a711ced7209a0014005800d001200dc0188e230a3650d468dc5a11a35146e2c9851a9c47002c00680091c4642bc2f993b30d5e346a711d22113a6003400580090062492ca788e230b4216dca1a8111022a1ccc0cb81930686261490e882f2b6619acbe188f713ae2f546af55b3801a002c0048733130a20bc89c88ef1f0153c64e9800b001a0024018924b0c5a16e49198111022a20b40cb8343243a428e47b8f809c4712ac006800b0012478482a8831214650d43998741130a388c82750a380160034004803724962eaa76bd04d00160034004803724963b5c5d594349daf002c0068009006e428a4e9c00b001a002401b80310e0a274c9108ed729e2413276bced7136e002c0068009006e1c14851c03122253b5e4e992210e0a0034005800900621c44384897f222e3b5cad98ed71d6247cc48e90a293a71c14005800d00125f245d189d2af9300247ae800b2496003401b87052f8e340e68186feaf873e04382800b001a002401b803129e31c3488989b697b720b46168bdb2f8648725edd44b0e0a0d0c006800b001200c47ae94f124421c3c5ed897ea9e30d0c006800b001200c47ae94f126e625faa78c00d001600247d4835520aa53c44ed57c7801600340048037006250d4be2c5930e4e1482be1c00d001600246168a2306ce5f061ae8bd313b55efe7ae8e3f119648843ce8700af7b01bc039807111ea23dc9db89d72f771e346af451f898600dc01887330a3d5ee648c8f1aabeb15d427095f4972b17042ad8d8c8bbf458c6da43c582f203ac2ef8b94877f0f1441183be9d7718ac75d40d58162035408857b797aa02fc85557b585be3dd2736ce6d157e0b6455557b381ba0364b368032936713ac9bf89b3098e074c7c857b18bc605e4b2857afacca59440bc85e8a5c34b8437f57ad8082148a808d011204e03749e352bd943613ac10387230d2e5934b7d8c5d006a0ba474992bd2c11466e1fc919aaf5719fc343957382a60662a8bc5770a41403e35785be9fe718b4855900f11853b5e1be8ed6973f2bf49848ff32ae6545a26ad5bf01a2033c26a8b9e8e9714a43d0874a9afb01440ac86a50ab6126c6be805eaf53169425e85c300a21b52bd3c71528ad5e961c085bcaf4721dc556864f154145de4499176af43165c8c6579f8f3a4972bcec69f1bd7225c6f5579b915e2ad2bcccff10f5e225c962875eaf2f4c649255795af1247b2bc9c41723d93f264888fc910462084461879517aa1e4c05f85c300f6004c26357878f3a53b283bc3c7078205cc8d7501d89de379c03c97869ed340747b49076af232abc4798abe9f2b3e545554f679ece2c6abc7caf315f61db457b4f419e822b92bc6c8d10c7a5e14466578b8b225842bc4caa1082e2b1abc3c7b927555e1657788f315895e0e7b48c38af03) (ReplayFast.packedGroup 6 0x44bc061977d158948860d18210a3172a6c5698a6d11122b3477c8aaf0e323f4c5658a53234e00f428f916183ce5e0a28fc7190bea4abc28f8ac8846726cc5298ac30bea23bc8d3888715a220b41198a6d215f1c64a2b42339586208c40f90af0e0a1c4c3868ac9159607646ee8b531eea1edc8dd94b704661bec40084991bce02fc6c650af910e2b4441691a728ad26ce4779161110e48845688ac3136642bc411881f2315488647791a7244148e6536881f0e0a1c3c56587b72f024eaa910c593110e2b444168823104202f48f093970b824bf4a8888030ffe1c1446e87bd0f7e515c5f9818d29e126ce536888715a220b444991a7104620844268ac30e32515c2f780bd23c2170456293970ab619545f492fd0bca389c06c849909e226cc263921d85063ffa8ffc0c317d1462e382918aa2c3458487a51a795362f0c58f9357104620848d2c0bd23e207549cb518b8e265aac56451619042450605e9434a22f18948f050af911e2b3441191f1036e07646b78ac8a12b2b44565870d13c62b4a82ac70d15a641545668889212941563868ad320aa42564f18ad0a0ab1c345698a9b103e1e347e98a6d1942289c542504f8bea4d72826cac9105e400e3899456990f33a46434fc9888e112498b80089b5b5bec95e820714362e040bb833d09d636b27d4c59510392f36334866717993d762f486571a313c6e015802d195a278214dc8cb0536233a612c38d18493bbe0048659247139060e1883716ce50d2434c91310d2572441088670e7a18b4a1a886b1c6f0c247e4486992261cc43c695c9103e579c368886919d20c1c46143f3911a4584604863307e622fa6cdc63d1c81346e39b8cc909863f348d285230cf240d42e288251c6d340e34c8783111222ec3678ce38ab632ba5eec44900112f6e4448f1a97632b1c5398cf915e52cbe4899616894f1d8c5a787ff094e162c29f49d798c2239c2bc88e893a715742dd41c1922607024dbc07908a526161b9831092db103c60d4623939e17121f7c5bb0b7e157491341c187de223445f896d0c4607024b6c3ef111a22f445f855f12da0b8400789851f06017c777809325fd261602c815700f507061f7888d117a22fc17081c104f633a24bbc2e1027208c42298dbe92db0b841f7888d117a22fc5d88c090f320534a5b81d3259104f662184a30dfd00de353825f0ec1002e32a9476801304f49db800b001a002401b8bcd24423d744b08977209e009c82689d32dae1edc4db97090e32261428fc82f28ad04f64bb904f004e41344e9800b001a002428f88f111ea275c90e896d027a41541b08b2f2f4e2612597cbcd24421a5c005800d001200dc38e8b2e92ff1c541d9451f804e41344e9897f12ee413c013904d13a6003400580090a3e487409e8fa920a9147e4bb904f004e41341b38977209e009c82689d3001a002c00488ab196a445c28f89b697a700ec2824bcd804e41344bb904f166e48741b3870f13a6276c5e693b6966f25dc8278027209a1c3c4e9800d001600244b68b3713ae04f482a836128ad2cde4b689db276e25dc8278027209a1c3c4e988f128951a5601e8694943f31f43d485630dd1258e215896292c325dc8278027209a492c006800b1eba00241b389612439276e4ed8027209a274c4bf89db12ee413c013904d0e1e274c0188ce32439276e4bb904f004e413438789d3249600340058f5d0012287c90e896d28ae25861a1835512c2276a50fc977209e009c82689d3001a002c004845706ce23dc4eb8887166e2e8482a4977804e4134005800d0012007c90e8977222e287c47b89d70c5a5ef250fcf5d00160034004803712ee445c0879221143e009c82689d30a3e2f7c4db410f8e46043a50fc01f243a086c013904d001a002c00483512f8125de00f921d004e41344e98a1f0c5a25dc9db888711fe3f1c00f91952006357c7408bd51c92054435582da97771c4c5d04b37a43a009c826800d0016002447b95c913ad287e50f92328827104c8b04a1f91ee2f6a4bbc027209a007c90e88f5118a274c006800b00122f6c4eb897706a221744308a1f105e20c4382911720aa0764812906d0f9d287e005800d0012009c82689d3006e3d7442e8861105e1c1488b87010a3e488438689b6940709d41224977804e413400f921d11ea2314925800d00163d7400489db12ee55a48d3833c92ef009c82689d306860dbc8ff885c92c7469c1a04031910e2e3a00fc00d0016002400f93b312ee280c9108963136e009c826870d12da086c006800b001200c49258cef215e289c82a8bd3027a287c91983571735280e00f93b300160034004803724963d743948d0292ef4e446cd496d804e4134006800b001220b441889d7027a41524b1c00b001a002401b80310a3b164c3a08520821f1a5c37f401f92c64edc3278a310b2e492c7ae801f143e243c006800b001200c4165851d0e821ca44db922109a625b482a8381048258a41c081971b220c34087496d8a3a009c826870512c64edc9258f5d003e287c4e9918a8a3b0b2c4b193b70c9e28c42cb924b1eba007c50f890f004e4134005800d001200dc0188249048a0e041c690af019a14744db8dd51776488228ec5930a3a200c366963092c72314006800b001225b44bb89d7004a258c3e789c385961d04754496380160034004896292ef009c82689d311e2)) (q (ReplayFast.packedGroup 6 0x20849224b2986e23f524d9d77717d2195431780e71cb926b641085bb0b7e12fc28fc0bf00bd046e4168f8081ab046c8d38a9b103e21c401e80d5158e193c44a888b11322b4c5668ad1155e3da441691c915965e0c0f38e9d0f3a32f206ac0d5158a046c01e851f15a2222444688871ed22b4c4d68ac3206e207c4388e07204d26b628f8ad1111a221c5698f691112046c81b8a9b0a3e2b444468aaf110e2b4c08d902b0a3e2b44443888d155e046c8d38a9b1042207c01e89ad14da1ca48b086fc935b1c647c08dfb1062294c8a08a848a3f046c8d38a9b007a2274416851f159a223c44b8aaf135a2b0c84a87af2f06079c9578b28935b147c56680d5158a207c4d6915f159526b6416811b234e00f44d68d97159126b628f8acd0ef626b228fc51f0e8e17e406a8ac51042207c30885bb095626cc5619035097e12d456485450eda2fdc7e58aca97ef2edc6da872722ce5ec24d9c89d01aa2b143088d8d01c620b408d91a7212a26cc594cac913bf1c4c7c049b381aa2b146c6811b1042207c38e8cc113665ec432b85e9001259b489b937f14da02dc38c96a3150926ce38e80d5158a20848198d8d0236179c458954b14a64ba49f5816b14da4acc0e68ffe81c7242c5f486550d0605ac071451f905a046c8d3881f10e238b469488a515921dac28f8ad311262abc9c08ca114da26b456187191f01147e3b5851f158626b640f93e08a3f231444e80d5158a469c40f90950e3a330428f85f514a622c432b8009218a44dc53648b1903e33044108ddf0bce036406e966d26fd147e8d3882d02362172119c90b0caa23aa06ac11b01aa20b4568888d1116221c7b48ac718362b4a06ac11b234e208440f8871007a3e0442e87050be617bc5298ac3258e2b24455870714da2b2c89b8f0d007e137c2718009031a03544ef970704022b4c37e879d1d3a271c44c8ac682372a6c4388233150a20c408d90f51df222244458aaf159a2b1c4588ac90d1e147c56285972dcd147e28f811b21ea222456688b11df23da45578ad3046623bc8d38a9b1042207c438803d109a2d3406185e70bd218e432b865311a200243cf8acb202213ac89b83971e8a045c0c9867117aa16ec4618e81098d22c608d90f511122b3477c8f69155e2b4c54d91a7104200f44d68ac511622fdc5a649ad91162b1c4448acd15a618f4458cad3153621c4bc188d103ce1e743cf92af1595046e28f8233150a20c454d82d111de469c4438893111e2b445578acd270226cc08d865b0cb223744588acb173a0be40db80a5135a2b2459491111a8a1c343878ac314da147601f851c9a8b2b14a2b85ef09862b0a594c821103e1b543c89396935b2a144188acd0d262084355876d0e0e1ad46a284ab1a9122c60048a85103e44dc53688b112fe2b22458c81f001244dc38e97092cda5e047eb84d58b2652a208dca9b234e23bc1198a850a3e224c4478acd13662b1401e8e27165223ac207811b1596224c557888715a2207c61c81e723764abcb49411b91de21c454d8233150a0b44418851f110e223c56689ad144a469c3278ac715a2224c557938113662b147138b2911d6103c45888231042207c01e8693063e079c0ce8a49173a0be4a2383a3011a03440db80a5023609340da80a313be124c5b684d510aa2eb2594c79d0f6e1efc56580090d2606345f98ac30e1a2d02458c8ef1126389c3278ac7153608cc542851f13662b142cb80c311621edc3df8acb001206345f98dd5158522c60618a9b11de08cc4588a849367208432a85e70186036406e93a7116323ac2078a488a3f08cc47791a71042294c458889313662b0c594865517d2389c2f2904f0f6e3afc39486f30a3e29b2827c82109e2322400893e49d7f224c40f87b70dfa23ac15592509653294c4d98ac31162224c557864f158e223c1198a8510622a6c16891a7103e00f4562924b019a165c6ea8ac915961c743db8ebf0df926ce4588893155e223c1198a85106223bc54d8821103e26cc9258ac90e664b1a4d9c593231522c65298233150a23bc54d90f51df23da46eb8ac5116217d4561862d2156164c6f7910091632a6c1198a8514a62b4c87a8ef91ed2375c5628889159a2abc8d3882110e200f45a680c31162179c2f4863909ca52ec56548b194a6469c56188b1159641548278ac89163294c54d91a721ea3be45578ad304662a147b48dd7158a2d34061803d2f06079c41894571042207c38286fd2c9a1eecbbe8008846723bc8d38a9b109a26cc5298233165229b41ce923915a643d477c8aaf1ed20b64b868593104222c497f86571bca05ac2f352ff8012194c97f48b191122b3403a93170d1233a445882bd0ffe200c3dd87051fa62b2a98bc8230bf6066297fcde52ae619fa91cc9b3165208cc52988ef0b2648e48c5c65523165ddc34380752ae548e62c99239110e2b4441691a7158a41362f99456965308cc4778a9b103e41344438893111e2b44557882d0e82164c72c918b24962ca4564524b8c9e2b1c56285972dd22b328c5c5931126208432a8e270bce1a1c0b58008a09b08cc4d98a5311de469c54d90f51df2164c5578f6905b25c3431690ab017e4402119c9b314a6469c40f8ac30bea08cc87a918b209a1e34650518b9df23da45698a5314da462c77c8aaf1536222456687191fa62b2c3dc87bb00120b648d38821169a) (q (ReplayFast.packedGroup 6 0x37e413183150b5a20ac352806f2a96024c1e19443001205ec2f3544380ee114c33385e69d4f225c1e083c728ee05cc87b80090cce1f1c2f385eb104a15bc3b44c0d8126052409c85a10cba510c9754385912e0b8475383e3070a37e418883c11ef60f1c215842d0012024c0a490f7027216842f48c0d2be955ce04884ab125d16b62d685ab00dd55a647288e71cbe559e0bd8008aa8f41741e1553986ea3082a94c825237e0c242df855b0b8146e644b843d237153c605d81590b7d457699689110c6a457276bc38b1dad52de03b807908a12d265a493709d5f3abc0215477878e0f040b98452a88f105c60d53e5888a110c00453b78cd200229d9c3c329b6053402f51dfa49616fc81980b5816a01ba598cb3123be01ba9d3c5ef2851473e16f8373239e01d40bb821314694e7634b8cfb0da215748d94be38b5e2f8a033c89704c6019a831c92320c54e4675092c50ec52cde21d8439166d4a3e4858821251d4e0623493b4a68b169c2d2806f104a130c9a24a038392280ca9c531789be4bfe25a8518a5eb2c5c58c8acf2b8a2af2842c65721094b0635084eb24eb5ebc2f2525d8bd25ec42f25251a1c62bb453085f115bd448634b90b50e3a579c02f91670e3a169c2d285a1224201bc5768a6103a617c467d84c315bd492e96f939ca473195c75c91f782d61a028d3c5710a85464e36886cf03b647da8b3c0bf22c318bc2df51218b4e16942d0806f21c6074c82850f5850a077a84ad6652ca101c63918070a0ab08040da4f7b885e0f02787c42f0011395602f82c51b2137765328357155916c62d885af00dd36567b088ca999f05ec72a40718d2e3dd201ac03500e615742af8ccf070201c410081cb1a931ca41658242999f02dc2d385c2932b2254a9447eda7a64e62038c7ed00df01bc03847ed806a01cc2ae855f0b4a16ea33bc0cd22d5061e4a8818680e70e047cd93692ed100d61c0882705c60b9439480350cee01cc4ca84bd0aba44a4ba380bd060a1fb24cac72905ca0b8c413803510520e0416589950aa6157cb2e85c3017a0c14b12499580e61ca433b8ddd059644a417282e3104e00d4414838126d25d1c02f80bd2d6a010c26f965d0df659dc3e9899480e7208c5c7407180e601c400449d1905216ea4cac49102da5bc24bec63d1b911fae871944a8cef19dc18282e3105202fc05e80b70d3e0e0401a87ed0fd6017c162824b0086137cb2e87510df51fb62ae84b500be010c66747eb8d3e1f14414855312fa12a4b2e86f90086091a33bc69f0e521fac3e292f50ced1fae41485a70b4a551c0e580348cef49d43d7897c846b1ca43d790951632265411a86770efe16443fe4677963242544ca89172ace08d48158aad12462b4c1a88b1b0e521a7c01e9137020608043f6876b0f0227448c9803d20562ab44918ad306a21ca408182350d3e44dc10087ed0f0231ac3f587af0df619dc67593b915c6336457846778312080442e86811f1a19dc57847f7912a049c30647ed92461ebc34f87fd0cf219cc2c580090fee594c3f647f78206079c34f8aad2f325e0c56047ed912a365233bc5f32ac229922f0cdc714c908d68158aad12462b4c1a8891716361ca434f87f70fda0b1c1608d490cee08d402f8189032600245328cc11b8e2bc211ad02b155a2b4c1a882c1056640ac39487af0d3e040c37d8201046a44843af854f0a66593c291800909de05ac2f085e69a930b0416387290f5e3c3c02f8f7b001214bc6a490550ec53dee3d7869f0e521bf403b82c70f5e1a7c787805f05820acc8158aad15a60d443948201046a44843af85510a9e14cc37d86810a463e342774f0f858e40ac5568ad306a22c6c39487af0d3e016c7878f7b112e1d843af826321e93dee1598ad320563dec5564f0f856640ac5568ad306a22c6c7bd82c100123c3c02d87290d3e5e624cad02b155a1ca43d790950d3e2c644ca82cb058e0b0456983512316017c8b380091982162c57887f90efa2c6c6e39161032629928b3c7af0e521a7c8b386fca3271844312975ea3171dfc2c887f8a2cf40ac4ca82cb058e1ca484a820116320acc5568ad306a244843d7869f22ce1d7c3fc854d21e9459e63587ef0312458696f8688a2432b4c5568889112e2c6c7bdcf9f1581265681587290f5e425458c87fb1db220043b5877b0efa31ac2c58b0720322c6c8b08009031244847bd81e70402459c43888971582229ca8183cb132a2b4a8b3c7810f5e1a7c3b490f5a1ea3fc2890c7290f5e20042c587fb18d6164c3bd8b0722c2002457187811db240ac556869f0dfa0624389820122425caa8b0c69f226d425634f87af0e52425437e512180ea44441325095a12a43043d78b1911de1ca48ea8c6b032a0b2c400858b1db240ac0f382050012444456089950f5e1ca48ea8c6b02aa0144100878105963b640ca88010b160814004911113861a7c37d90f526c23634a5485c2932b2ab4165803d132a1234a6195cca1eb1a7c962965321e9444699a842f091943d696092c4a12b23bc34f88890f5e1ca479c8ce92745415636181029e4b065c792502b840e3dee39481029d7f1eec3dc80089cbb18f457d4e2d92362d542454c0d981a14ec44a865d0b5218140a6869f2325381e2718f7a82071a7c0814d97a26229726a4c69f112e3a126a2cb1724ba2c62694c90f224132f6b6d96c497ef) (ReplayFast.packedGroup 6 0x165c57e4b2f965e14546f4873f22ba1c1448889490e4a39848e88b8f1f662084728873d0c5a16fc5e880a5068655d45a6972b084203347224b2f8a2a221cae88d430876455c00445159bd21c9439f8e610a2a2ff4a3d8b2f151a29d45518ac915fe481c5834b5f84f209fc2534b2f9cc237a439f8725165e3be4a844b2f9bd21cfc392851517fa51ecb558b2f14da2a6c0f883472f0645745574b2fad5637a439f8b2f1df25e9a597cde90e7e494c392851517fa51ec597915d1fa12cbe16891951bd21cfc20b8b5f14e621f477c8a6b165e5a4c53c56ab9bd21cfc5338a81247f2a146118ef9150532ae1688347195514566f4873d0e4a1cfca03915d0a2a45746f487250e7e3984bcc915d1bd21cfcb55915d1bd21c9439f8e612a1245746f4873f247e5e9e54d8a8114d233e454c523f9bd21cfc8ca915d09a61a3488d8a7314d6299c2cb923eaf332adcbb4d4fd15fd5d7eb558ae6adcf5b9c56c51959222216a12cd1950c5a0964a1a5739a62a2bd28aec911111a45748ca4fb78b2e3edab95ca5714be295452e879f16815c3603b80750f9d5bce54b8b0715822b4c67c8a7eadd3455c6a1971117b95b9e5438ab114de33e456156d794d60b4c53356ab95125aac53856c5958e105455a56ab956633e456240a3814601ba8a5c8371039350e6a18b9f229540b68168a8c9bdb239c0bd8decad4710ec24640e195820b4c54b403381c200ca9a9d3531576221457b5693884252eab3bcae90c7a2bd286dd0db15e5338e67188ba9cc32444730565d855a0a7c3fd56538b4218b4bb185ba8b1f065c2c74ea58e663a92b17c55f050a31ac642879a878b0b7c21b8339078a2e7c475938f0f7a48ac109818f0346123ca1e87e30c561a121e2cc6919ea4e1432a867107895816b889004aabf0b0c21c848e89031ff424087f8aa2729e43b68a74a767157c02893b2a073299c7d683431f560d8c4918a4b032e4e1481c92df059212442478051086a00242c581610d0d4a169428ce8a70f1e747855039832e4e1481c800901b6065c3bc9386a50b0fec94253c79186119c0b0538585864e12802d1e7230e40129a7c19712320e0c1fc8bed09223d1c1648bd519d2406a814ca3520522e9a984c62d2abd4b8616f943aa5774b8437d5153870e544a85bc1ad2ab9406e1fc90179236230a7d4c88912263ea2802c65900113ea68a98bdb00a24d3a59cc4eb16713a1e13e82cc9ba31a5c6e84e7785c60b940374e1199d2357a059c0b300dd1e663cc9722973f19645cf4d2d818645aa62fc40f1ab11cb639691da973f196c00442ef85de01ba441c4ef1bce317a135c57502f2002204cc729160e40ac1038b150d1e384480b9005152e20dc06b834306fa0dec1ba8b1914ca00f4696834104d64e0c0728af10be60264560948b05a63a1c40e8597173d026610387291c22405c69683412056401454b80d706860df41ba837b14ca09ac9c180e1278e1c0458c80e515e217cc04c86a3103e578c14983c305824aec0f182450a2633fc3fe88ef116e489458d426ba02e0d040618b19007a1bfc37e84c91d7e039c0b8817915e217cc13585d70b2a165c57e8e7724ad09ae5788b19007a2c1c41b8b150d1e0b4c4418e87103a165c984859504d53a1e58c8b1b218230b2696ce11202e401406b837515a60df458c8343160e2a5c41b902b162a1a3c1038729081e406c37f86fd2c9a58647438ac129160b4c1e68fa91a5a0be40db80a5284242dc0da4fa985a600f47d4501b9c22405c80280d706fa2c641ba8ad306f629941a18b07152e20dc1038729104a1a8cb02931920363afc004808505822bc42f9859319fe23bc615501ba84210fc0528ac105a6406ab02ce11202e401406b837b14ca0df458c8343160e2a5c41b8ae30bea400a06bc2070e523a7c9b8817724624f1c9c186a30e02039406b96051bce010cb5681e3048d581610387290e024c6400482c12c2a3e9428996310ff940167089017040e1ca41b78c5527322e94ba0817724622c649e393830e02039406b8af114ca40149b987ed09c6010a802c5f315a60da4ae49739185a2c6a708c2070e521a84708836f05be48c49cc4e118e52081c35086ff09d62bc426f8ae30dfa3afc0098b07152e38445699005163217bcb1750058e52081c35086fd1d7e2c1c37f84df00263844b29843f15822a5c41b902b2c0a474c58d8f672009594e5698a970e52081c35086ff09d62bc426f8ae30dfa3afc9e78a650be258a4b17cb190e2658ba9e7c37b279d3846103872905960dd4a7d84351a92010c9838e10ac5f20dc1ae9456ac57004c3518c42ac5324748e95625ad423f5aafad64d0dfe310ca54962e8fb31f6c3ec868902de19faaefc7b30f6a0022ae6c5ad2e59510e0b6816b068126de03b89b6895f24a4257892aa1eb0b841e34fa78f6a1ecc00487d302da05ec3ea86869e4301444df4ea78e0e3e026b9c821104a31263b085730ecd30363e18f20870b225c1708385181a25de34f9200870b0e1444b82e100f2098411883c1087a0abc87b8977062a0c4462488250b5616a42a9c7610ed2154c29f4c4980f2225c1709065105617a40ef90f50d4a35cc02e853f1f4d25de1708897046209841e0843d21ee110c03a8093029231244bb4c0d912e0b84753830f062237e41e083c702e630340044ea7870a225c17083731d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7458f42a385465b8a759c5ab1d6533361748cccacdf04bcb3754f78b5a53dab95c2e32e554b062d592c0a22f168c88b572f8c5a5cba4e3c843138d56fe170977ea72718b4b9852e7909256fa8dcc64f25cd40ce17391b896530b7c59445a78b4a40ca175d393016d04e62d282ea816f0ba409c406f816e01ba094c12900dd048e091806e825f04bc03740e581ca01ba058c0b100dd02be057806e826b04d40374095812a01ba050c0a100dd026e04d806e812f025c03742eb8b4e01ba049c09300dd04e6175806e813b02740374011802204e2007c00f027103a600780e881d7003c07540ef801e03babb3c44918a5599e0e6824104861cec02151eb807a47aaabcd34520694016447890f24364012a9fc0bb0c5e130c2e2523782a2051c0334bcdacce2c6a484d53f15011f1e5e69579004d19a64478909246e1f1c91d8669004d1f1e4478909246e239447487c70876009abafc90917715ce66118ac69ddf223c90d84491ddd477e31791deae57074c0da5715920e1f2644788e911ce1f245cf56f395962b145298a9b22462b0ab74c3cf11592da65b48f5500dd3d5e31785c29e7b3cf4305806e825704ac037487f90fe3d5c55f56ab8686371ab47ca8114ce532c547568d9d824f345c556879c020bbe17682eeacef065c34055a78abe122c24481530502017a5e2c03d0e2a2f12986c3f9006a22f276bc0b919d919f631e85da85cb02f41c58f45261a36dc76b816b2cee19f407791ab05ca131489595a7062519f62d0867d194959de76b838b1b6e05acb43883901dd42b605e945e943f225c71942b98b2e42b2112c70b03e208948cb9347143e0ae26ddc1f1068e1c2c6dd513b869a0b4489d51fd912647f4220890711d2356432d865924554e0e05d85c49b47070c41b8da281b303649c1467d8716478433e8db6a4bb13ac92e537f9e7a4dfa9d4d6192c9a599419b93a8a6ff4dfc2f18e92abff05ecb0c55d19c7e429c31c952d8992377a710c8271c4254b2abacebf0e0154fe5428417152d3bae98586191dd554b635086a300dd53762758f4aa51b0554141830d08054926924864f232a5172924c5151c6d316e4748c5b2e2a481e22280089c6f3db471b8b12a2bb0aac10b502983864412757ceaf14a65a3c5264eaf9d5e0d7c1ad8a6c9d5f2a141b28a669cc313c42b480772f553916333928c9c6f220457d4de98f8e1f240044d3ba8a213b46b34d2baed6232a62ecc5d00dd342e39c91db2bfe0e247574bb1911a49224a4c1770bd524461008bae8b9f225ca6e45158a2a24445dc85ce91fb29348c68a8890d3211c40e45cf8a2a244460c89110a2a173c7df8de90e7a1c9471b45cf9df214542e791951bd21c9439f8e61122223f44a48ab515722acc7df8a5110d24ca45bf96f2929346546f4873f1cc221a44a48bb115152f465478847151125264348de90e4a1cfc730952d122214544a48b7f910e5ba2597c8371c9925267308de90e7e173c47e88692ebe244428a8fbf2de618f48c68a5b14963f0467c8a4c91fb14546f4873d0e4a1cfc3828e6112222b6c7df96e706e63f1c6858887111240a4571900b15b914566f4873d0e7e3d147308b2f1a56457469d91ab2dce34ac6f4873f1cc245745bf953f1a5637a439f8e610e7a3d145978d3b2356145431c872522ba2dfc8ca8bd1226a1e7447e96f30c7a2522695cb2f12223eca5bfcb2f12223ecc6f4872522ba1cf456d8e61165e1cfc7a28d3b235634ac5bf8b0e9a772cbc2d08e449a5737a43928b2f232a1cf439f8f451cc246acb3b8514965f21a48ae91951bd21cf43928e611a562b6c5529767165e59dc587803116fd34ae903868d24b2173c8ca8de90e7a1c947309767280e34ac5508a991a762a02695cde90e4a1cf47309767280e481c34692590b9e465439f8d2b14e6299c5358d3b906e45ca695cde90e4a1cf47309767280e49640f88d2b15aa2a1c69d8a549a5737a439e87251cc25d9c903868d1a56523ea518a889a5737a4392873d1cc25d9c903868d232a1cfc38281c3165e0d1c6958a5914ae294431e8cf914ca00c4b3f4d2b83e234aa903cde90e7a1c9439f8e6114ea2b6457f8aa314b65d9c98a8ae6a3a3394440e4f5386760ce47a9800f042543863188b549fe7311c2484fb58586523a5fec00901b610d47da4b7f910e2ff46f487250e7e1c1473085150c722dfc654879d1ca25d7c5a09508929329cc5508af515fa2b1c6558a8a8b9f252486585ce929324442e78fbf1bd21cf43928949183238de04890ed01ca039c31690ab1fe64ac487049499222173c60c915d232a37a439f8e612ebe165c5798a7315162ad467c8ac68b9f45742ca91951bd21cf439f8f450e4a39844a48e371c8a2f448d585970a2a2bcc56b8a7315422bd42e7968c9c8b37a47308911194a21ac28a86391722377c08285bf0b8218d485f4e37922237a439e87251cc21cfc8ae8949232a205c5e8976710d637a439e8e610c5a38dc8554bd1958a2a7c5388ae918462aca4a4d1951bd21cf4392873f1222252440b8bd1189a2a225e8c9111f6637a439e87251cc238a4bb34817902e165c56b8a731542528c57a494992223ecc0188949232a37a439e87251cc20bccbb38bd11c8a3f4654f8597154139168ca8de90e7a1c9439f87051c8a29c45748fd315d539162cb8ad714e65ce452c4bd195e2) (ReplayFast.packedGroup 6 0x2b84b4f901905be29f457785ef09a642b489580bd036e0fd4517892f0956423cbc785971b36483c58d5813923e3292c07d80d302629f4568836706b25a7cc078a94b0276034a89981530262b22c0bcb4115cd6056a89980d0eda2b34c09c36706b25a7cc08d60b301f2474652580db01e544cc0583651a9660347ca980f3016544c1b590cb2d3d582eb058a8cb01f60347ca8a7d14c60dacb4f836521962b42c06d80d14fa0d4c531580daa260d4cc05ca5f0eda296ac04c92326d2122c24481950592017ac03cb9f11d55bfeb7f8659271d5bfe486876b086e4aac7ca9807121a1edc3fc856b0ad25bfc40f86fab00f1dac3db980115c22c14394872514fa5a7cc0185ef15de1abcc02c6531079600e1aa8bc4b0031c9c2c487f8afff24343db84311ab15ff63db871d1ffe2434957965d24415feebfd8171001d5fee7a48171002134964878d2489ab19b426a85baad47063cb5157f9a7de53d45cf57f7858e4a2abfac79127c15fce20c8b86a36b31f43d491b4ac2f245cb0b57f1a4620ce2bf7c5ef1565465e1a582d1232d5fb63d48bc0afd71ca44a94ee7807a3b9abc8c6430836233aba1c19712463092b40c8f7185954f696f85c4a3bf076c0e991deaa6705dc07555019eee0d02a48cf5b00dd01b65d2806c9c8f391c2d284c700b615548804e478076391c2df53f183460772969ce77105539ce0ca924e9b971394a994da3a7822eb2656c0c30bb501b6af7806c93533bbcb8a47398e722e8a334d7b5286e46f422cc69b00dd01b603689a9120a372a036c9a9156e2ae4535870b1b46145455f806d155e432c7148a9915062124656866907662aea036cab71352368c28a8abf106629445cb890700da116455c8a6b08ae4b4c4478abb0eda2d149a88a8315620dcc54c9315156619546ef8e271912421c3088e72a5a7368c52889a9120e29ac55c93f115664d44a488ab1173e4c5447488e525a62a62a48d3512b9e2ac498a8a98a7e3241c92ac65517d249346ef4da39352241c55b8a6b21f6592c7df8aaf15062a646d18515157d368e6988da29ed743b42e0445991de29ac22c8a9918323efc52889a92ebe2abc55c8ab70e16193c55a8a2113ca4d44558803b1ed607bc5d68ab30b42195404889b30bca162c6444bad8be2134c2cb88470bae2eb406585049ed72944558803b156e2a0c55c870b27e1116618c89a911de21ac1a18a6b156e2ae428a9351157e11641728a8324b2364c733876d081e5c5455d445993524d4455c8a6b03e2212418c88ef10d60d0c55b870b14a211647148a8324b232b4626d1ff06451166558803b157207c418c88ef155e4c5455985a10caa2fa42f28e27018632242e080a50456116407c49a995722b044208515189a26a454c8f6b11de5e447588a6b1f6632b454195bb0e7a4952656c34703e252446564f6b93522a646268ab3158224747b5873f1d6238244378aaf14a20e246ad8a829ed729ac7b5925595722adc4d48a99189a2acc34696809ed724744d48c4d156614545ed8ac1157249547b48f6b183654f292ac91d0e7a21bc1a18a9903e221048ce95bb292232b454149a9a196247428a8aaf157e2adc4d48a2113ca30647df91d310ce2a0c92a8a510e0a1cf481e8ab0989b145455f8ab7135228844f28c4d21962abc48e92f318323efc8e98ab12b422a0c92a9500989b2adc28a8ab915821a34ba188ef2f2231147588fb3189a5684bf58090ae872adc55c90e914d61c2c54c8ab91582210455b81f12fda18e4ba18ddeafdb2ae454c81f10b422b044208ab72fda030cba185e8afdb2ae4560851517b62a640f888412fda247c626886b24b20d0c19157ed9ed62b02bf5c4ab15064954a1c57e9923a3efaad8c73b2b610b6e01882daafcf065c1bb848eafcb393c535548b8e82396216dc62d00a656cc6af86ed1d02100c0aa81510f1a0b6a036cbdb00da4d4ea45935297b72afc43f864f1e7501b6316887117b62b04480806c97b7245c3be88711ec2187445d4b5f8c9e1df43d893a30c6633a43188b5f17b55f8e10382eb068115962b2829112815f8673b8314afbf16b48fd8fdd04063e32beec16b25d1007e16585930e82270c401877d0f1a1e545ea8c0120c606542bc8297091a0abc00f57db98da1e345aa8fff1186075c674515396a60fdc8a957d9a28216d62da81d30271310632b80dd188154f655a86392a793a3620d8e8ca5a711243de92d2afaf1c8c76391e2a917193ca454be7973e23a24afc88717ce1ca43db8c0513ae37b432a8b9f2bfe314c72c86a10e02164c6f341f992be07e2bead4bf28a95f4e35086a32a955efe40f80bb18121b3c26284bd2f7e017abe8c823103e073482a57cf921e3c7abe6c18f0d095f2e01a9108af93208440f84e524e95f06a1a862d0176169c604924b2f7f5ac4058525d9042207c03b925d24fd5ef640f8821258d5ebe01997a78246028aba0c3752e815e662df85a701615e0e30580e4a34f13ac2d38da91bbe18ac8d3577f8c564b7c337867105755cc609c882aa21b20d488648fd91fa2a3a89ec83522791b8642486e09a5f1a346974d89906a3622727c8371c9d583e462960ea4b750ac92d4cdd807a3372b01d45b2c0554ae05b952aad2721ecb4950818b5a4202b71c8f7197d546e73b951aa3bf04e48ef53dd8e1e3f4a3a5c6930e95258e18c8962963f)) (q (ReplayFast.packedGroup 6 0x2dc9538341041e0024097966f104202c405152a7865610fcaba46f7816e366cb55889d199e2584a8987270ed660742c98fbb2d3e1bdc1b883772c163e4c7498341041e1be400487f90ffa242c15982cd1ece09d413f90f1025e0efa878cd4b07b243c43b68ffb157543c66a594ef23453e4e44e8fbb2d3e40642c987270ed643c421f8f92a1e33afc95380089f27352c47b818d02f611247c986808def227405b8fbb2d3e40642c996ab199e2584a89872706760cf4a0886f718a65d9c87895ff031a10fc3408611263a1c5408d4fbb923a3eeac0ecd9b0b26333cc0581fb2a4e22744b087270ed62e94b4f981d0ff223bc6e3581d83f6549c44e8ccf12c21edc7b3981b91e2371ab55c1fb2a4e227466789610e4e5aac27184df3036352cc0e980b303e60865d2969eb03f23dc6e3581d81b659b4a8a581b8e4e1dac8be85931246063c0bc8686ad57333cb5580db2ea70104be256ab8e4e35946678ebf1e9654540209112999f1dac10382eb30365aaca9380e72ea613941a08825199d5aae44e876b1d3e0dd46a5837d2d3e23dc1bd96ab3015606e10393190e4e002475f82c10b261ff274fc20726320bac3938e9f26e205dc0048ebf05425854b4c85130ff9604e478889d09f230b44b082073026036c9e78c55086a582c1ae8d4ab02722744b083433016010c1b493731a955bb6b5796eca9272434a4956958ff63c4c3e7533795fe1db458451338e4a241499b87b72d2a30143fc84490ad644caa7ece2b113a53f47b38eb12a26432c7ca8aff123e2c04433980f8e0a3f4aa7eceb12a2622748658f95172e602c57f934926a238f46cd931515ce19546ef80912eea42fc3158d8ca2331c1488c931a98bf24744374b97909a5fa47049513113a5a7c5cb8aff1f2a603c0f883910716317cb0594fd26a23d9aa7ecac9113a3e546f09074972f2bfc078889d109221046a08b9698bf2bfc078889d2d3e53f46a0884918bd53f644e969f1c122bfc44e969f160256846a78b9698bf2bfc72880f107220e4c1bf8d4107162b24ad08b7929fa582c3ce94b100da41d44828c5eb01f2274b4f980f172f2e5c7b3580f95fe22747ca969f1ca2544ca0e9639233a56848a156ff8ed645f40c789232dfe200c344980d85924b7ab7fc82d2a2622744b0859312f2366c3db871917363d9a4bcc9792a4e22743b58bff2d3e164c6cd85ef2032248c8ea945f92c242bca89517d92463afc8be945e92f3248c44e897910ce5a7a4bcc76b12465bfc276945f290a13946cd85a10bce22749ea8f9501ba602cbd98f6711e217d44bc57b388764e3ab7fc76b1bbe521649186530cae517e75f800905861fea9eac4eb09da039cb3680e4a4672cd42f44b9386f62e4a8edd80b113a48cc8ed969ea467602c06c84eb09da1dac2e392330cae3afc004966d058202c43fd866f201d48ce2e393d4a11f195c00440d9966a17a42f280dd01b2425259ac825166a16b26e9c4eb09da5eca661cebf0ff92e4e06f8b4926e213ac05b4b6b96d62c043bb893696d71dcc3b6961a92c30d0cc06980f16d6544c5c992332d3e0d547ca82df12c239ec75f8cc316522fd4a8583392a4e002410695150d4213a47a58e070e0a366c6e988ef274d374e5b5951324665a7c1aa8f95301a2e4c6618b292a4e603c16f89611cf60d0ca8580091d7e2fd419c820d2a2a1a847038d9b09d23d2c6e998071ecd374e38288f1274d330e4b0980d16d6544c919969f06aa3e54c078b9305be39ec75f83430ed64f4c6618dd3225538369d395269ba74da423394849987248cc07496197262daca8992332d3e0d547ca82df301e60341a1876b12c22ca48fd8fef034638348fd8b291fde068c6e980df05be330c233830e99873c4c0b08cc30e892586c068b6b2a2648ccb4f83551f2a603c5c982df068639ecc09890d086e31a419c908f07ea28bca2f93852dfe2582a2fcc690202517a847c48b09120404164908eb0272daca93981b24665a7c98d98131ecd606e1a1980d301e2dac5c992332d3e544c1aa8f9505be17bc6cd912b017a60661fa9369097e54f2c09c8f12851549e575876d15cd48ce5c9980f302660325c9cb6b301e544cb05836117265a7a6cdcadd0eda2b625b5d80f068629f46cd8a9506c22dacb4f4d9b94fa603cc068d9b1f2a0d54b4f919d05c9366ec07892306866034c078d9b241e036c9199413832e4e12a08c433086a0022907c2df2a4d374e9e98b289b37483c6cd980d301e604cb4f8fe90ed650446e991fb1986079c2bc98012825374ec0c8dd2a823366c907980d301e604cb4f8fe901be50426e9caef0b123d9ca2e834330265a7c01e8b130ed660043fc8b0d294a0014bc7863d1a9e079c6e9833ea8232bbc2c48f6728ba0d0cc09969f007a0b7c3b5981930021fe4a0894a5000a079cbc783390c7a374ac0cc5792b095046589876b30025042907c343301a603c16f876b086e39ec19c920f302b01e4b7fc7bd300d483e915923311d6557c71ac67529e9366e16f980f301a0d0c6cd8e7b1c6a2c6c9c696ff001138d6c06980f0686604c7a28d9b21522bbc16f8e7b1d7e1dac907950b17ea0ce400480c3041a54542748ae12d3e17bcc078343301214ac71a916b2f1d483e16f8e7b1d7e0d0c9e9858b28b2119c895508f945e0c5a6cdcf45301a603c8548b0d06866034c078b053026) (q (ReplayFast.packedGroup 6 0xbfc1618b9f059223bc87cc59325be19fa17fc89d248a5a7c0868d2511e23d9c477876b26924f545cf8009031e1a1c477889d248a5a7c3b5810d11e23d9c69293d52692002421d8b9f2636258417f889f0b26366c228952721f2377c5fb904ea7ab53d43df85930e8a1fea692c89d248a5a7c4788f670c9e5e3c477876b1a4a10e4a7a8cf50b2618e432a86751b36549c9ca8c250bde165c7ca8b5d301534963b5889d248a5a7c4788f6705964d2444f88ef021a00240c7843b20ae123cc0583431a4a164c6cd85f52dda515a692c89d05964914b4f876b11e23d9c9a48009031e23bc5cf868685ff2274922969f11e23d9c477876b05fe544c1658d25087210ec9e2c0092693162ca494d258596324c11e818f0b2253d4a49800891730e0416584372c0a32e416f8d25300e0ce40c788b885ff2274922969f11e23d9c477876b04360bfc7ca843706da60241e285912ff10bfe44e92452d3e043410d931b11e23d9c44f88ef1ca21dac9a493c505b20bfc449843118ee2bfc18c821b2c82450c2c9879d29ea601a9e2c10d15fe07c410d931b113a258401e8e51278a549c19186e70b9a515a9e2c1f1228e103c8a1879d04654d2644e92452d3e23c47b3889f269204343b68b0903e2086c98d889d12c200f472883231cce450c35f9457081e1e742e682332a4d4d2644e92452d3e23c47b382d905fe224c21890f92a4e086c086876d16122584a0c980b263f17cc9ae52459142227c44e90cb29fa3e54758951312c225e46c3ce292c1525e61688d868ecb450c4648e6682c73ac4a89889d21963e5408694fd0eda2c24c0593512692366cb059315038655cca93410d913a60843b2889d02c63d9c3db810d1f2a352c47b8351105a502c4bc51db921634e64498e5f15772e7c472497992161dac3fd87f90566162c7cf82ff112655a20b1c7651a9623dc44e810d1f2a0d44416876b1bc2058c94a89790e0a366c2c98b890f3a1ff4159814292f31d946a5882d11ee22740868f95252a1c1451183510bde17d486295273016544c06c8dd323b5058e3b2810d1a9622747ca8a230eca04346f08b890f3a352c44e8f9510e623dc6518639007a30bc1a88fbb12f22dac746864302c6549cbc78d391576582c6cd85f53016186446949798eca04346f08b890f3a352c44e8f9510e623dc6518639007a0a2c14c90752c1625e46cd8abb2a4e17cc60d980b25b65e3a55dd31f204d25e642692450bde388ca9386af10791d9644e89790f6e3d9c4788abb0eca04347ca876b1246063c9e282cb1006164c2c88d9b248a30b41a1834b09224da4b0552458bde17d4a93980b0cae1abc92253c58eca5bfa899c18f12461f8c2c8911092f31d943b5892312f21fe2840c65b2f652aee3b2876b22f91d9644e87050e521c9ca8989611b361d94416889d218a515c7b385ef0bea2e7c3579527107e602a3b2c89d0e522584382876508722aea3b2c89d0e52258438287651577278c7b347658f761c9c6cd889d0e522584382882d0466549c228c5ef28ad0bfe55d876d156d04363b5889d021a13e484093c508a23d9c3b290312a262584af987650e4a0bfa818c72923960b2cb5586a11d111d9644e84511ece04343b296f72a253eee3ba87711601333e4218ee08ecb11449e295272102043427c872923965aac35084ef174a333a228d3c52a4e4204086876b113a4f5421b8449088e352c00487652d3e17bc47b8fbb0e5211446164fbb9a9623dc2f7889d1f751d963929133120a40c43b253d5a1021dac9ea945f0e4a2414b3087f8a8bf517c4858c04a8bf04349e29527113a5a7c2f790192102207c8e5945ea7ab42049d653c5a10222749e293d504663d9a9ead3c527aa039c74985ad2ef94f569e2975309d602dc086889d1eee0d0419c93d506861c94394969f218a544a9e2d75309da22749e2800908923d9cac8975309da4f14004817b300208342d69228b0035d4c27693c5001205ec073908130021bf29e2d7532102227410784471ece4f14c099591913a1ca4ac887252d3d604e37e93d5300320942f353c5aea64f146a5889d088e3d9c4798875081e18e45d28c7f2d3d5d4e8408d670b5a5d4c2f497c79ace039419b86a10e055d9e1508008aea74204b559513021a22741198f672def25845d295f29f27359ca6e80e51f255aae39482070e015646086889d2b2159be2fa9456abe74314b4f5591aa26258486250819d7e4204a9392a781ce43c62d0977ca1032e9444e87b71ece3afc086969f0bde604a7ddd51312c232d27c9c701041e4202667cd4b113a5a7c2288f6711e6043437bc5ef185911463dc889d12c20da41ae96f72396602cb0586a12a2a3152086c76b113a366c3938ccf03f6549cb55810d00ee01e43dc98011c0e138c2c48d671e9623bc3fe86f72d3e45f4485889d1ece0acc413881f12c2544c7c9845121e23f14b058dc706e2602a7c9c2cd04fe09d4b1983c7081e04d460d978e8def04346cd84e3199e3e4a086cd9b0dee04327c9d7c71f76010237bc7270b264c5a086cd9b0dee333cba987271aca02dc667810d015e0dc4680410dad564a9c3938d65016e227466789612a264c947c9833b06820ddc1bf820f1a965a7c00488f70b260634290810d115604e405181752b221a027c9d4111f254c7675f8c530e014a9e05b92a72be60cea953c7271aca) (ReplayFast.packedGroup 6 0x317a1c8caa307262a74384839087272a8c1c9838915022a6c07c935116f62ab21c9ca690e160e465d28aa4847f492407c97e9047e467454d9351155a23ccaed80f107162d1478c423fafd22a8c07880f9153a08fc1c8839307162a6c5348f190e2e441a11fd7e9249203e48678a9b10d623bc70482e5168a2a020c0cb4501f3227407c8d9b03025a7c11f980b0baa57747ca45d5913a0604b4f810d047e602c5cb883301f2366c0b18d4b0baa582c89d87432a25175644e81812d3e08fcc0580f91b360af639e8ca6851f22740c0828f2d3d08fe07880f91b3622740c0969f0e7a04343b582bd123a164c668886f10061fe411f95170f9d0af644e81812d3e2414147c0f9188a366a0c0c1631a96043444e882d11ee060488c40cb8b2e18fc06585d4830303e46cd8741113a06047b3876b0b26242c72c97f703072e7c87c418182c6352c47b80f91b36043415e87052636060c616834306d20d740c04183857a043498d870502c6352c47b80f91b361dac42b81830b421abc2d28dc70b26602c01f8f0d202647747b784bf0b6615dc34087fd032618020c1c857113e1c1c580870f021a4c6c38281631a96213407c8d9b0ed622744b0980b0be6549c0c1828f1a6e3e52147c5931bc24a8471182c1273e0abc3fe418381f2366c2c98961301617cca938527160221340b18d4b113e1dacb05947d1b0e37849508e2305160b0410187fd055e0aa4706841b082a53bc173834103060a3c0db80e528a60f041e4905d029642f4007452789ba4bfa147c82d05ed060ec058b010ee60434a0e8a3313f221cc0b18d4b11ee39446588fbb05aa0b5c0c181c723822dac49a893f124a093c293874e8307255c4aa893d12d2060c1474e0d91ee47226f0c6572451258607c8d9b0b262c040b18d4b11ee00fc29184b5097e361c1bd8961017602c402f81ff058e48b26c3c163021a50746a588f7007a3784785496181f2366c786803f0b2623140b1889f021a3c1c0c991c900be3784b5696d30aee1f3a17fc0bd070e5ad49cb42bd82c6352c07c8d9b113a278c1a1896106d20d743a08181b016582c01f80bd2d6a045496f930f23c103e60b18d4b021a227427c80f920325a7c47b96ed057a3d9c17f85a113c64a540c08f94857b13e4086889d01f25a7cb7681631a9623dc706889d09f2043407c969f2dda058c6a588f718f2242c27c810d113a03e4b4f96ed02c6352c47b901930164c4415e47c78ab636f214cc6e705321b8a359c41b2c410d3e3d597f285ff13e4086889d01f25a7cb7681631a9623dc70642bda52a3e520f7c3712255060644e80f92d3e13e40b18d4b021a0da41ae980b2c163f740c0883881f313e40b18d4b113a49240f7952701f20af417f93252c160f646c3919f069e24147b342ff979e0bfa1a7c1632c76352a17fc4f903de549c44e80f9057a361c7ca889f2a2607c40b18d4b30160d3c424924905fe1acc1ee8b0110661f1c194963b1ecd361e2d0810d0c223634843977521da5dbc2f242ff913a03e47ca889f2a2607c40b18d4b057a602c1a7884905fe5e3c0f7952724923eec3598b010eee1f1c1948f6711e625ac3d587a9126e190c65147c780da5be461c46b3821a544c44e80f91f2a07bca9381631a96227c3b696391ece0ca4611806c8653241400a88931c8a1f1a15ed811021a2e5c44e80f91f2a058c6a582bd0d66482215ec89f021a2e5c3848e512872070c704951281f307bca9384f9021a361c2d080f91fba06068758b3281f3058c6a5932b2c1607bca9384f90b42361c17f9249113e04347dd889d30160d6c48e93b71b7a43b4745886b23a6030c19480e7065a18e432a8653065e544c4158f67001200ec44d884111e631f414582bd027e18bc5b58d8d0302029407c42bd80be0af4129979f05614ede02d85910ab64402745cddf093239826c3d7e9265607bca9384f9021a024243ac37f06e602420f7c89d03de5e3c17fc76b123a4c2c001886683df22740f78f95113e134c0868e5105fe446ca8942ff8b2e22740f78f95113e134c7048e8b301507be0f7932b2c1507beb14889f09f2043444e95132b420bfc01681ef2fd2602c01d8875160228cca188f670c9e2eb4bc7487582c6352c658876d038628ec81e42ff821a13e4ad0889f09a6211c72886e682c722740b18f6710ea5a7c92482ff08ae227ca7e90cb0eda1ddc7ca8eb11402544c4b08d87044b210416881c304494cde714809082c74cdc44e88752d3e53f44198162a66f227443a90fb2d3d4a2e0588114a48b199c9db4ee992460b2c7744875905a0bfc086889d10ea44664b096d890eb248c44f876b05963ba46cd96af10e93ba62c9928a90eb227443a980b05fe17d4a1448e38c2a3ba244fc10d266d21d649182ff021a22740cb88752b0a34949f78d9b00ba0b242c596ed113e30946c8941126d23e54471811a913f04346cd96ed05fe22744b0811a90eb065c491884d021a1dac43a8b9f058610e461293d490eb1dac0868923032e227c41682ff113a21d44b08f809917437c96f487590ea22747b38923032e18e401e82ff19163092471c34b2c15227e382931b223230948ea856d055e238c3e742ff913a23bc922969f11e23d9c17f82c905862e7c44f980b1a4b4b7c861489fa8be366c44e92452d3e0434692931b12c2227cb37545f913a4914b4f88f11ece)))) (q (q (ReplayFast.packedGroup 6 0x18dc6748c0903b6203418a88271cee241e25e86d4901b33a40ed8637181216e436a93bf08b11e5e02e8797242d1d3e4068a9514ce1d3c540923f151d23763c6933c901b299c4d48a930e9e2a3c3878a85289e23dca34474f93522a4c5428a670e9e2a54a1588f7120d1d3e40689a9152629345428a8111ba2a248988a830e9e2a5c48488f518351d3e44689010e9d2dae5cf874291bb26a45498041149a2a0454295fb14ce029c54b88dd16d617d454384e52f892dae3ce8a85152e23d465a89a3150e4164546480d93522a0454295fb14ce2a2c5b58a81149a0334549864f152e2a1447a880d120d2dae5458a8913522a4c5338a81150a57ec5268b6b1b962a1a5b5ca851516193c54b88f5277926a61ca914e91bb23144848a8511ea23745c34907949a2a144d18a8d15024a54b5387190be62a1c35788d491bb2a1447a880710e621f454a8a8b150a2a044d19295151a1c648418a86913f29048fc94f690df16842f285e90cae4ba4a6b84c70b81174e66697de802b57bc00a4329a62a297a00acba50029058e02f92df0cfe15542dd401590de241c43583891c7a306471493510ba6058c3ce83290a2a1efc3de87b10fb62e7c00492490cfe1a1c308816d002a01b4a5680f910665ba4b1b486f82c6241c43788231126221c46e8e3d113e1efc3de873f0fa21f6c3ee80090cfe1a1c0c6818f233e1014a2182130356068c14492de913f1edc0b1486f82c6241c71e886f11d20abc3de87db2c8a0022437c16310d31efc5cf472b855e53422e9c90702c638f4220c6550f7e1ef43ed80090d0e05b40b58eb918ed058e4838d3902c638a4b258c1926a2110432a88eb11ca463c2f28e271d722e94a74444182c6241c60c84410a2a2aac1c88441120e058c60c864f153e592c5279351153a17c47e893f9111e501c55288e509a6174a220c9071a72058c60c93511c52592c194886b07120d0c2208ba500da2ba46cb8aca888301b416c86d90d1a59fc208872b08221b64220472b949644bc538444185b23fd20b1cba5120e34e403683291c7a058c547844115961cfc5bc4441974a058c5478e3d0e0a241c4358329071e29dc28a889f161a5c541478e511c9d058e9a8890710d61cac5d28d3900da0ca4327868d08820e3c28a889f2e2a08cc9248869280e21bc5388aef02c6364a437c68d102e2cba434ca81150e523c5334441920e38f43958d3900da11045408a850e7e308c53344419c7a1cfc1949351120e21ac1a1872b08822e9469c864f072a145443788690caa16841198bf11952103c061951d01f2364cade8a6890df193c4838d3900da21bc43583430b2a165caaa865517e21794713810520f521be550973914e521a63468515295a3ceca03914a8e5711045d289071a720ca432789a90e5638f44358bb91f7e21bc22388eb0caa1cf40368bb906fa2f44382831916d621a45cb4bd195d22bac577876d2b0521a62cb8868972f2b1c67c8a7290d32ee4a0d8e51249201b44348acb16f333e453b4b6b951e2a444ee8a1915162f4478c8a67151218fc543486f973e601c224881396d60022220c9071a7249643958813174a0ca4483864f063226a4220806d05a62a3c54889dd14322a2c54a8e3d10d62ee47df876d0e0a0df478c8a67188a5b9c4378447046618fcac1486f973e601c2248b6b2525212e4729071173d1cae44391711bda41c40044329920e193c5798329151a21bc5bc8b9711d618e432a8ae710d643ecbaf859706860e3c52d8aa314ea03344258ca70e563dcc56c4ca7ab6a2bfa5cbc86f120e21ac1c78a752ebe2a8c71e87050f3a2de4b8a8ba5172d316e0c78008972f2bfc728914296f321bc44fc439087600245cf858b08e238ba437c907113e21bc2238449173e00247df8b6b8b165eaa4aac44708921ef4004486f920e605444f890713522c0418c864f15e627e45198955300e23ac32a8ae71c7a21ac382837d1a8229d45b5820f15fe211c622886e96d7241c4aa88eb0caa227c4738fbf1c7a208c410980700ea0d0495b80eb2a9616fc2e0862b29cd25564aa879d113e241c4d488211c7a1c143df87b7188a002457f8e5115b23784c0b4955920e227c47495cf173d11064838893088247f4b8d8d5918ee0dfc32d8b9f0cb20aa44aa489f913e00548ed87bd28d9227e0368e3d174a1cfcbb44329913e103c483886b071229d41a18c191546592c52d8ba5188a2bfc56c81f1262a2b9c194914900d9227e483886b07123064714889f11d2224c0368ba52ed1227e4838c191546592c52d8e2915921954573889f112644c4036489f920e3064551865515ce212cb8a886b071238f438288e7113e1e7457f8e5116f12586a548cfa92ab224c173963d25f124fe24c8fd6924b49a4c03489f920e3012437c63f15b1215e0f88e6e802b241c449801517cd1d3e62d9673173d180660d8a8a87271a84072439195462a9c1c88eb114d22e94552870b1c520ecc540439195462a9c11f80f9072243a45348a9b149e278450e8ba5154a0e4c4798aad0c9e4d445508a9d0c022a7ca03863e8e87481c474463f8076368a300ce3d26a22e9448e832917d219547138ddf09e2535c227816b046617563ed868687272e945528a9b149e2e8c39e8a9d0726574455683292a0601b21c9c03b154a278450e8a9f280e50c4556864f1b462a821c8c3910e0a) (ReplayFast.packedGroup 6 0xd845088a1d14323b5c1fc8f82853b197c10d8515147e20bc38a829d11de246451283671f010a7634f87af11121df43b0875f0ff61fe479c829d0a9a0b345aa97b88f1328641b090b08cbf086c32f95310f1228fc01289131f5228947578fbf24a628623c4d5310cbe0d0c38e869f04360d9c1b5835506c228945088a1d14320fe46768f4705be0c3c3c48e7b1bf25d4c9e486ef25d954c6521865f06860124025806100c60194023871d2c36086c3928a3f06ce0dac1aa8361144a284450e8a1905be39ec0cb88330d3e5e9c3b58727124654c49c28f4527de002484f97532b115e9e3e08a4711e221cc16f88a7079607ba32fc65f0e4a28fabcfc08100fe104422d465f8092012c030806300ca011c38e961b105e1c14a2b88ab11de1c9c51485ef145a197cb0b8a4711e2290abbec7c1148d5dbe25a85c0aed317ccbafc0bd14214f2634f870327920cf2ba9c69f0de2083410780af001214e43af8763112e1b0c4d3805d28795ce603e80830a0d5cde2f786aeae472c6ca5296c68d77170c25586baae2b1a64b91558b905a562ab7fcf971f01476616f91d8adf339dc039515f8d3e457ab7bc18f0cf6577ca2c56e98706163a5b2c62516c9452e12d83c6813f1a9429e914b013d5b9e1c08c90acff0da47c05673858a017a61dc05f25be30eab30cb45163513f687484fcac9732143c8956099a317d466856459dd201443bc531586ea4c52b20c139272d188e0098622ac7b065c790858eac77010cb0a4f218b163c4c4008f151e415506179836120720d2c54d97432a8158e6165963792465f9ab14d5df0ec153ce32a890f29e658a23e0c88f121e1f04a935629911e243c91d918700115886b4d9806ab9f242cae787d52eed56d6ada8a04ac1733d43de8c5b137d57ce2c596189e033c0409c55dd921601d4840865b300e239422480d4ab9f242c32a88e504662fa42d09139103e5ddc2f285bb02ee162c3f396191911175648587bf173e53a43de80090baa1b4259fca05138a2cfaadecaf911ee2b1aadac8f713d15646411890b0caa08cc22384491a764ec419b9366ab07242c4758b372692162cab4c2c908e64b7c342552791ce239421c8b9eaa2f2c4447b8accaa2742048be54fd911e1a643d88760a9d3207c47445d59216063c2ea51e78e6a47527c4c377086e33d48f388eb10461ef47c454e7acca57fa360c8250d81534600a8a46a95b1ca48ea548f945228b42f786d128db1c145d0545f86c20d2c1b18a15143a284416584372fcd513e1618923032e163c24780510a213fbe16f91fb1fde3f52a18c4b514821702a0ecf5500dd4fe657193d58e1a046a9dec0431e094d4627e8a7f06c22c6299bcaad06aa29fa992cdb5176e05e4074513f918644fc05f8c08983b16d426183ff0b86116405f8c09183a230a98ac20704854c3e1ae8f808fef16c40ac81550fee14f405152ff81be0d04749820f25f2002240ad50b102a0cea7a1c8990c3204cc7a152f98b5a3782971c0b10b814b5600986a721d54a6e141815500bd4a4e2c684c10a4548fe93f97a6a42f225c177882aa40f0b7c9718e76870b16841c295291bd547f6166805d272147060e8805ea29753843125119817a304a2e7c69f0b9d3a568438d8d020a43b2715ce2b266d13f653f92f315c624745d28b0f0e2213f460c82e514ca452c71485a12bde459c5d6886f099234fa5d6c591223113f69798ae314fe2e945878711123a2a5c5d1873109fa2bc42698bad14ca3efc69f4bad974a2c3c57884d31d2a2e8c3988b070d1a070c28a8b1b106a1c445238a0d007624bc255930b15fa0a645d644fd94fe2a5c5d18731160e070c28a8b1b106a2e9458792f32ae62e945878ba30e622c1c3468a7f03864bcc5718711123a3efc55694391b7613f469f5171816216fa841c897143e0b9c7aa813904c643ac6b99082a2972ab4578973715e2448c5565149831e444288cc62b220144260b9800ea20f0b845b48263169e019a87dc1c3241143ae3b087670ae614fa841cf2720e141de1e0907728ee0aac37e5071878210fc21e80089f7701e403a866a9f2b231418c8a8515122a2c48488f318353dce2558f5e9e6f3f249cc4f1991aa130c09c81a319f53a3605780a29d171a5c8844e3d80de0c42717c8270d461a8403796fc841720942d686fb0dfa13b41054e0d819a46226e5c6a10d4601ba6d1c8431d191b0636085c08ccb225417391e50cc9366e4198acb22762a92332c5a3112a287c8338b31026a40cc30690c900124b543324d979112244c2094d878b5617942f4865729ad3566355884d1f1e1c1c11a8b0e96cb2d9411886090c1a15c40044b6582662d920fec07903fa51ba6a5d41100124a6c1018d629a83037c69bcde11fbe408c329800899a31c641b5945699630e0c79b4ca98be23c72653d05d248131de0db82fa982720340ed8c130b820c445f8c4bd1ced2036189880d062d18de416882f10622b44564863715092f463978c629773134c2f88f98972f134c5614b79acbe49cc3fe498585be26124d4c4511589203641397a91ced18de40683ff99d20ffc31b480d8b6a2034432cc09017e10042e186cd097a5f82406c5b5101a16ea22cc69d08b1203640680bd14a602fc26284c3097a564c7ce805f158639dc40f88c303b61e6418788ef0e0a0d0c4328dfb159d20362da85be8c6f)) (q (ReplayFast.packedGroup 6 0x142e9af806100c601240328047009602cc7f290cb143a07c450c8347010201f45148711045507960f08e29144907860f08365069a2844bf48a1c83c32fec50c865f0166086cae0959707960f3c2078a2103c2287420b94d083c30b846aa8985146a30440d18213239e552c03c82a520e20efc44c8149002102ce48a8a190a1628940598a3f0a2a2fec52140b3922a28642858a250f1202cc85881e08167245450c850b144a1e2405981e194860f6447b95c08167245410d80b3034e078438e88271fae1b34411891719c5078648a8a1901660124032804b00c6011c03081e5126e086c0f0450b922a2864059804900ca012c031804700c2079449b821b174a28fc28581e1ac3625fc52190b1034e0782285c915174a28fc059882704361c746578719145241440d38fd703ba1b3425b827d016e4aec2858923100532be48a8a19174a28fc41887890166208c657878d148633b47c04caf8e3a245450c8ba5147e20c43c480b31046209c10d8fff034e07747c0805d11de33b46578a4299db23bc4788cec922b3ea448a8a431f8e24645124fc781660b8451082df143a3ea44778789010201fc2088460922b2e947d488ef12293f0e25a85ba9f532e9405988231f523f1c5214fa9947e02cc411891511ee23c45128ced948e321e3db9526922b28fc41689150f123e0248ac0b304361c1438c920714511e26059878914320b7c50e834d144a03fc7148a3e8f1302cc07f8a3f06b228943c489151f52290a3c4c0b301fe28fc1a18fc281ff0d841aa8a1905be2872059c049009601840318065008e02ccb0d8ba5147e1c543c48c8714860124025806100c6019402380b32c362e9451f871501fe06dc676900d1dae28941b5934f142133b6024804b00c2018c03280472c361c544178f8106aa0d9c1b58a1d144a28446768eaf2895321e024804b00c2018c03280470166586c5d28a3f0e2a03fc0db81e51ade24da059c0b3190d256e1ec95c089b306dc806448191de23d44788a25148618b43c6895a816702cc514871901fe06dc806871d01fe1a5c1a1836106aa0d9c1b58a19143a289450881db03a639ec79a8ebf1a261e3c37d84810d9e0c4424c80ae816702cc26c50cd984e3c66a5581dc8a1300f446544d98e421a5c78c86fe8167321c8458c850d2e130c2728a2d09be1c8407f821b09b2291c60381a31fae02cc09c85c089b3422c642869709b2290c46a813903a628641b0981b2a7e284207fc04900ca012c031804700c2079449b80ff14322e9451f90cd148625fc5198ba5147e1c747ff8cfb0a121c642618a28a31f5e04675450989561a5c5d28a3f01fe28641b08831219a290c040807d0456079c2848a29180e278c523450980fa020c668850922572844b9b964aa19b03fc50c8ba5147e42c61b0804900ca012c031804700c241b4b0d81c30e2a4032812c51514853ea65fd8a25068e0d7c8664bfb87b20d64ae0865f91e6534207fcc8717f6197c052975f00fa01fc1b580fe9f070d0c1b3830f07f2289232fcf8314220dac7d4865f1f523e0c508836b17f630b27d4ced7144a3ea48c08a429f533b5c51288ef1f0628441b58bfb009201940258063008e01844788a4721023afc83791e91db21c745e2961a9f073e0c51283671dae0c541e595c09daf23dc76b8a429f070e0c1894bfb97f60d0c1aa836706d628745128a1106263abebb48f47145a4dbc5144bfb97f63abc7c18a25017a2134032806300c2012c02380492242268cb0d4f8397f65da45168f471452139410d80bd008236d45db8f510cae50f49744f478bea5d7a757d769145a23bc7578a4311e223dc5238a2521021edc32a918f1dfb33d49e885e49d5f5da45168ed7144a0fe4187838306da28442fa862d1452421c2729325096a53da5fdcbfb1d5e290c18a83f9144a3b5e47a86ed148d3abe47b8a2506260c5483783f508f64b7c86b4bfb909a02045fd87050e2a1c645198a290d2e44849ce86d11d4a0e0c1b8878d1efe289450e8a431d433e7c5104bfb8236197e521831507960fe4ae08a24853b03e445241e5853a290c10d865f03ca2fec7508eaf2b7628fc416944b147e3b5c5148f450bea28441c181971b6d3b5e51f92071dae28b4bb485f314220e0cc0c912a9daf1a7c96084e50b4236d4be494c921293abe75081e50cbe3abcadd8a3e9d5f3a8432f829d03ca2fec521869f04361c5438c8a3314521dec9038ea522be5c5479a8a2d225a2842750c65f053a07945fd8a430d3e28947508a3f105a0d9c7578a330ef63e0438c93e114513abe7508a3f144a197c14e81e517f6268a750c65f1d420d0c4364ea183ca00545238a250cbe0a745fd8a430d3e5704acb83cb079e103c20b8a211d6a475c44b8b6897f7290c5fd8a2511ee321e5d28a3e97f723bc5fd8a3f11e25df2111cefd2ff507960f28a1900ca018c030804b008e01247fe961b0cbe088c113c1e70205088e0e1808100fa088c113835906c20d7c38b8a25147e28448ce8a288f331c5499941e58cbe1a7c10d8a0f0f3207840f281a300ba0a143d793910e01244e3bd878312951e6610d8a0f0cbe252c32f86cd0f071a7c3d78ea10ec6153c9628ff0853b0a74519869f0cbe1e0c4898799190e40943cc87830d9e2224aa2854f19d2564a489c21b0cbe0a74519869f0f0640944448a0f0f5e1d823bec36b06aa) (q (ReplayFast.packedGroup 6 0x28543868a290f1a3ba226cc1e1143203fc032806300c2012c02380492c3613646658ba101662854389870714520bac51b4ccb83c220a405b8e230166285466583331e4a28a42f78d411459332e0f08829016e388c17480b3142a373c6658a2c9c4728442fa8a29096a3cfca184ccb86ea037c6658d7120463e326e7c0b3142a17ccb1c8a1089b313646e78e229e8f02cc50a833b0672182c0738eaf84063e34a594e23816628541ba9639142217d42f98a29145a1d042c985272f060cea6e7c4d90092012c030806300ca011cb0d80ff0166285421b9411148e373c7f287070b16278c5218e230ca615e451689c30bde28a2711c9230c5a19fa6e7c1e10166285451ec37501ae1a8442844d98092012c030806300ca011cb0d81e1143203fc0598a1517424d743898a371452081c8f193192821078626c8a1103c202cc50a80ff00fa01fc6e78a33147a50da6e7ca1103c203fc03e807f209207840598a1501fe019403180610096011c0248c5526ba3f926aac36f0e7619a20f0c0b3142a03fc0f08a110bea17cc5148a2d0d5e37849508009273e111c2079411148e289447a959683c30b7c0598a151aaa07826aec5ab234935560598a1506de174a6a6c0b3142a1c14389870d146628dc6428e8a81ff0d0c01e80b3142a03fc50e834b06ae0d4450c8a11144a065c16589232e865ba4207936907f21644521877d148e23c465786851a9718e48f64caf8abe373c785477d8b22248caaf843b173e0024342855f292503fe07f877d14220d8c1b48a19144a02cc50a806500c60184025804700920b2c49188b9187a291c521882d11e232bca25870519da3f943838a3303b231b4a1e4ced8f721fb2671c73518d932be49180b3142a22e45238c3d148623c441682cb138628a4021944b01662854382870d1a2e28da61ec923059626141fc81d51a9a3046674819517aa406a5fdc90f086e5dccc034ba985d65f5a3bec77d068603fc26c8a1906ba289441880b3142a0b2c491974328224cc4b1e477d8686136450c835d144a065c0598a1511de0b2cba1858f28be5044523858b11e2290c5aa8793250a4f1c34244d98166285416f84d90b5747c40e5813889b302cc50a82df234903fe1a180b3142a03fc512836906a20d745088a1d14320b7c2e981e1945a5da48f881cb03aa590207fc3430166285407f8a2d03c228a4b9b85f51422350450e834b14323d1c8f091670c565d1a0f0c0b3142a078450e834b06ae2864ba58a1083c303fc51680b3142a078426c8a11007e42a226cc0ff016628541b18a192df21abc61e41e181fe28b442680b3142a16ac26e8de116661794508865306c6388ca08939f143103fe1a180b3142a171c2f985ef142228a4ba5803f032e3c9450c8119069602ec50e80db01fe07842d284d925be352c2c3974c89b302cc50a803f1e4a065c08c80bb01fe16ea0f0c0ff2a9607fc0f0805f1d7616347a885230e5e3dba0f0c2c52a7503fe25f84b500be552c16281ff2a7502ce0f08a3f09b203fc1b0835506ce0dac50c8a1d144a28445d48a2d016617bcbb48a2903cb60640f740b3975228b40f08a3f09b20dac5088367144a0d0c0f2803d00c2018c0248065008e012c0598fe5032e1df449b8d5d14522fec47788f114864a143bc4bfb80c2018c0248065008e012c0598fe503c228fc26c836b14220d8450c870f289635444168a332fb2290a3bec1e1147e13641b38a2500c2018c0248065008e012c0598fe50e1e1df40128a1314851df60f08a3f09b20d9c51281e511de23c43be8a429753078451f84d906d628441aa8a1d06c2286407f834303ca0184031804900ca011c02580b31fca1c3c10d91fb1fde068c7c18a43105a23c4a2581e1147e13641b58a1106ce28941aa8a1d06c228647578fec89b30794030806300920194023804b01663f940f08a3f0e1e13644f18a428f130b9c99744d983ca078451f803d00c2018c0248065008e012c0598fe50f122864ae48ef91112288449b879f09b2289447a8dda89b3079402480650096018c02380610f122864ae48889126e078451f80b31fca4f7450e870f09b2261616f83f9287524562fa85f314522f2c516478983c228fc41882f303ca0184031804900ca011c02580b31fca1c3c10d8f8111ea2894012893727ba287480696d1036e34343c6881f0da21ccc5148f45291e33448548a1083cb078451f89151432291c3c48a4311fe0184031804900ca011c02580b31fca1c3c5bf81e4922b291c3c486ed14851e26523806100c601240328047009602cc7f281e1147e1c3c416891511ee28944c28a1906c2515c3c48a1103c228fc4c28a19122a23dc512806100c601240328047009602cc7f2870f17520ddc0f24ba983c228fc48a88f7144a065c4778a470436557c5cf958527de28a47a2858b0bde045c71180dd145926160f08a3f122a23dc51288ef148e0184031804900ca011c02580b31fca1c3c10d808100fa0f1450e83552b511e2651f85f50be628a4516859317d2195494f8ba919ea05ac71143c586da1e241e2491583c228fc4168a4700c2018c0248065008e012c0598fe50e1e3e041a1835506ce0dac50e8a25142224343c4cf8928262e7a285c2df242107860f0902483cb1e2450e41e183c228940f2850a8f130184031804900ca011c02580b31fca020403e83472b51) (ReplayFast.packedGroup 6 0x560c11991292b9e1f9cb17847125224fb249bc01f14520124025806100c6019402380b3142a1cd4b0d89fb1fca1a34382895b11de008c5198a4711ea2894316802517be24dc2c5879f168233845164bdf81662854165806100c60124032804700963f94b0d868d14522e3c3168025104224dc3cf8b41145a16ec6449763032e36445e38b5494670184031804900ca011c02589fb1fca008c50e80ff1a861bb48ab8b6b166e28645108d3d144927ee05987291429256e0598a1513f61ca44ad49658d464b8a4adc01f145203fc032806300c2012c023804912b6586c41789de92b727ec4b28a2d146628440598a1501b213b44ad838d0d2e5d0c16589232bfe2aeeb608d249467007c514895b13f617d407f80b3142a32646fd8a190e0a1c4c01a8e8b1465256e4b2801f145203fc512895b142217d43578c991bf628648b38d4c92b727ec4b28a2d00462874357895b082e10445238a210caa224c95a883e93f7007c514806500c60184025804700923f9438689fb0bea284455d8a2517be20b4418882f14862864bec8a3295772aec00f8a2913f617d4508973712ca28b46e78fa98caa2fa49488cf501ba3bfe2c580089b9f02cc50a838d032e008c50e80ff148e0b2c2c78bc716aa4cd49b4887f24b240825e3c62b21ad2aee00f8a2913f617d45088023143a28ee20780b3142a5d0c51284170822291c5b58a2093f70184031804900ca011c0258fe5003e27ec5144965803e28a4032806300c2012c02380490b8e17bc51d8fe50e1a259251dca3b003e28a42f785c701fe455409ec825027928ee00f8a290bde03fc032806300c2012c02380491476586c417885c9477007c51485ef01fe28ec42e410f8166285426484d3021e28da51dc023143a02cc50a880b105a20c45218a192fb2076450882ff019a116405f8dd518125c8451b42ff87fe170c26284bd1f3a5f82042d34511a9007e55d8dcf0166285400f8a370e5e008c50e93190b2628ecb368ebf00124ab437e80850582209451687fd1dfe284401f96db05fe58c255dc82d178e290a51dc0b3142a007c51b8abb148e373c51d89231f1b3e0c5124a3b8166285400f8a371576291c2c98dcf01fe3e0c5128a3b031e3d1e508885d0be61a1c32b8a2c9577164c397890b1575373e0598a15003e28dc39788ef1e8e291c2c98abb980e1edc72c881f1575007e00f8f47148e23bc0118a1d01fe02cc50a8b6b1442373c243c7410b2639645cf89c31dd20b2c3de8009031e5a8c0288684803f007c2434f838046287407f8f82890f28940118a1d01fe121c5238f83882e565a243ca251f06290c07f84871a852dae449890b23b6397c3de8b6a9f07008c50e80ff010201fc2308f9f081e105c5108a471126242c72f8be6978f02cc50a8831105e2864519873b03b2130c9a283ff0da6222622c85c2803f222451080b3142a2f1c52183e91232007a5e3c0b3142a28ec5088f8301fe371c7c0870714663ba4357879125be40d251dc2cb147522260598a151f06222452182cb0e8203fc7c0870714663ba45e3876b1efa2862444cb8f00462874032806300c2012c02380491112221c49b9471148d334e39d81d9061e209c6698e769f0702cc50a882d106220bc5218a1914660fe439d93df03b2130c22c86d29e8f23bc0598a1511ea23c45128a431daf3ba400f8ec78f262d526e7ca251dae286469ec3cd2f3d326e3ce89c297bf008c94a8a1c94770e3491649fb81fe2f7a0f0c1e11459256e07f9596922b23d494a44d991e23be4521445b8252017a0f0c023143a03fc03e807f1a79008e07f81e1143220c448a885d122a008c51280ff0166285422d8a2d0be628441bd84d90272121c30549158046289447788f511ee291c5bf8a4289b302cc50a845b145a17cc50885ef145200fc1bd81e1143220c407f8f810e0a136451b820711aa3454123827d03c61a8c175967889b31c140598a1508b628b42f98a110bde28a401f8707193628ca22dc023144a078407f84d9142217d451485a125423784004845b14420b9c21e91b9148e23d450c95c112b60f2c5219435111a551a22dc023144a078450c80ff010201fc1e695c108b623d447b840f148e350c52144d98046289407f80b3142a0dec06f8ccd0b5a4be47ee86550ca6291c00488f52ba6121e2079596804724540f08a1901fe2e84030806300920194023804b0166285426c848700462ea47f2873b06ea373c52182cb124631b477489fb2de1008e48a8023145a02cc50a83751452010c51d8a37040e4dca243c915004628b426c80b3142a121c5148a3b146e332e3918ec72c7128ee38684d32e71121e0cb83750e763c9401f8f0727ce036c949805f02aa055c24380090b0e3e8cb3b4915804628b426c80b3142a17cc2f78a11145254fc9a2873b27ce492a011c06100c601240328047009613640598a1506ea36b47f281e1143220c407f8915148627ec51d8ccb1046008c5238e2391e22172665c0b3142a03fc03e807f06764c0c8254a3b80c2018c0248065008e012c26c80b3142a0dd46d68fe5122a290c4fd8ccb1e8d27ee26c80b3142a103c21b9411148e23c48e487350596248c789877b14752456030806300920194023804b09b202cc50a83751b5a3f940f08a1901fe1e2c68689fb148e208449b8dcf214e2e842648915166628426e7c4d90166))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x355495089f927a639f41b489e8907f23c447a8a09187a27a233ec36f05be02044f8833b273e182c07380090b5a03942738eac8ba70dac1aa89d51fba27821bec92306f913060ec838105961cd48de824b048613049ef955919a655740218109186513061c0873503b20b2c12591bd26d20fdc3c78b530dae1a6c46f84c1015e010a1bec37d122e282226cc03d005a00bc26c437d86fa2814416867d13ba23bc04089f10ba639f441f89f892b70b7c014802b03b23554a1b91f113da02944ea85f501f5174e4f48a0506860da41b3835113aa27642e989e0907f19f44ee837d140a020435788ef1f021c1438689ed258e130c22c85c08cfb19f44858a0c8cfb19f449189e88cfb00b4017867d107e22164f38a00907f0df4502835d10620df450288ef1cfa27e43bd8699010227c47c087050e1a1c3c4a586d113da27640e68593096e16b49bd80e51bc23314004467d86fa28141ae803d1e35197e25e80b686fb197c00a95ef13f2247c4f48a0d108200b401786bf108200ac382870b13b221b41be976d13c1197e00a8a0d108257bc4fc802d005e277435f87090e1627b461b89d887132d3c13192ca868b210400a8a0c810300ac0178847071227d42cb865f0cfa2834040838913ea165c423802b005e2814386870713da27e448583450f22176c31c90f8868b020438389f90e1e276438689ed068a40ec261934503ae3cfc925467d871227d42cb8847005600bc33e4081871227d42cb8847005600bc0408a050cbf176c31e801509f9110633e8a0c81ff065cac285930ef22e7cbfc92df08725c92040c0ff0bde27b41a28847005a00bc35f86e713f21a2c2618081258d03fe07f83898882281432f8a09107e211c016802f13560e2241fc707135627e232fc441140a193c506882d11e227fc4f68441140a211c016802f213227e426cc7070d7d12061ae89dc88832e8c1a2c847005a00bc3828389068a1cc450243458e0a211c016802f07120d142f7873313d90e2635f89f8822b02f46408d5d007e0e1c0c68e7705be5d1408a43458db2213400280ff93ea165c89340e3904a1a7434d92e281670d841144081904a171c36c89f920261b4c09c81b7108e27e40e981cd13ba27640208081140a332490a83431e350206016802906c22fba03fc7272f0233fc40f82a1180901f616f820727320dbc62a92312fa60c42032cf3b110a2bea031c26304b604bc092853300bd018603a807720e251da025c59116a9012628a8af8808f39745774023a48a20fa00fc01f147e011c0598a151d62247462f8a2523a60e240114047803e28fc059873f1429008e50e8a19008e290c1ec8023003e28fc812801f147e02cc50a865f1d622892023c01f0a2a28fa011c3452b81007e024804b00c2018c032804700fa586c0718707146e1c4c5148705105e007c07f80b3142a164c03f8a430046289449184871386291c75f86f911e2063c7868f46804701fc5218023143a03fc04088f70882291c5b58ea0888301fc52188f71f0501fe77c8049009601840318065008e01f4b0d80e3122e02cc50a871314523b5c512801f03ce008c50e80ff007a01fa071c0e30046287407f8441144a23d447b8a471486014c77c83cb2f3e2882220c0e3088228842408a470046287416c88ef0092012c030806300ca011c03e961b105e007c0f380ff007a02cc50a8487145211446268a2c8903038c2208a21003e079c0118a1d01fe00f4906444188822dac52388f1171e290a220c89309b2291a071c049009601840318065008e01f4b0d882f01c50786491848d1002063c77f40e381fe3e0203fce6f144101f60118a1d01fe02cc50a808103c22894071807d0f1a1e3c6428a432b823e7c1ec8a211432076405f8f7e80fb07840718a250166285439a801f004603fc040807f0882291c6ce807c888307840718f8c80fb242cb2e9807173e1edca74807d043107860598a150e6a007c01182cb1246110452381e126924754b2e922b0f6e10ec10c81a30ba907860598a1512461104523848714523c043c8964b12b64b7c50895cf03c111060598a150e6a248c1658c6d021e290c41680ff090221cc2208791190a4b7c0ca8779145221744adc5f52255141e01e879d189626fa220c92301662854165801f004628748ea8f1310061e749159133168e2882087c78d16aa4c22071c8ef0166285439a801f0046289447a88f7148e290c3c68ef92cba38444af96b10431020e26193451e7d01f60d186d0803f11044ad88ef01662854519801f148e23d42408a25059631b200fca33003e28a40598a1500fa1c3451b87b7102101f6519801f145201f404180e30bde043c28340e3804628b43578a3b01c618b45214a33803e28a4024804b00c2018c03280472c361c4c41780ff1466290c2288a2d1477256c4788a4711ee2894780801f1452008c50e80b3142a19545f48d050bca030c26480e30c5601cc50c97390bea292451d8a1081c7038c2df4a3392b6007c5148049009601840318065008e586c389882f088223bc01180ff016628543168451145a1abc85585bb01c6291c47a8a25059624dc5ef92c1139e131c4fdc59126ed24de2c58f150cfd110600f8a290092012c030806300ca011c0598a150e6a586c4fd8fe5105e1c144ad88ef01fe24dc52188f711e2289452382cb08a228b432a94f30882) (ReplayFast.packedGroup 6 0x20bc71c4345853e281401e802d00560d2c191422b84522764316808513d202044fe8035203508a604289e9123618b479789e513f20a7c502802d005200ac38a86eb13aa0dac1a289dd07f2240c5068229036e4b841154345853e28141b583448dd70a7c50286eb13ba0d841a246eb810a4d3c4f4434593f20a7c50287152165021614f8a05010a27841a8803d005a00ac8f58d57082e27945b58a0c810b02044fe83450272083414f8a050d5e20940428a0d0dd617bc60389ec8dd70d1414f8a050b2a1abc01e90a4868b0a7c50286eb13aa0d141b3835d13b2277440ac2df1ab90d1637589d5068a27c40428a0d08ae02044fe829f140a1bfc50495b5244a17bc4f688d512b62764103837b0e5e3f2417583388dff2404ad9862d00a645042dd94f11f42100a375c085141a193c4fa834513e2165c14f8a05007a17cc8524345810a283404089fd0caa2fa441e930501ce0024ac888ec810b0a7c50288f5010a27641b3834513e21abc37589d50dfe4fac4f646ff810227f414f8a0511aa2052375cde113b202044fe8d9912b6037c2758f770d2e02dc1a0871d27510d1614f8a05010a27641b386ff0dd60a7c50288f5005628444f690990689284614f8ce514091bfe04286ff13b1256e14f881514091bfe14f8a0506ce23d437f8815915627e237fc29f140a17cc4ea85ef13da02044fe908b2a7e3212042c08113fa0a7c50286ff0e4620544ea8b9313e2256c2f7808513d9256e04089fd0dfe1c8c40a89d506f619a44ee829f22a2281240ac6ff053e281447a8369102a17cc14f8a051932256c4ee4815853e281404089fd0d2e081c391964d13e21abc6d692bd065a57fc2f346ff853e28144fc86ff13da1c4c41788f5010227f440a8c55261e277240ac29f140a1bfc4f68713105e23d440a8c7913a9205614f8a0501be31bc4f846ff853e2814417808113fa081c39782eb07261bfc27184df142228544ea837b102a545450cc6a3246128564f8829f140a23d41b48dae94230e4c4f8808113fa0bac14f8a0511ea31549b889dd06f627542f98c988dff02044fe872f040e0a7c50288f50dfe3594380869f0d421e74500887b1422456cbf14a11810227f40198ebe872702044fe872f040e2edc2728baf1aca0e4a4d5c2cb0e525f6a442c08113fa1a5c394829f140a332c4f0834b13ba07648a94819859233a2404cebf1c311bae5e289f88dd319542f380231fb61f3410296be89b313943978b3516850df639784e501b10d168b589f4853f02045d289fc84570c9c4f0408181020d14040837d04561c14433422b810236cc34695ef13f102061be8a05007a0204404882d106220bc50489dd13f230744f6870d1b650206502803d06fa02044f8822b141a1bac4ea881909b2280434986e9110a26ac4ec838d13c20df404089f1005a00ac78d832313ba0b6414f89e4935700f43878db2910b0ddc7c48437248a3f5441197108dd302044f886e913b20d541b089e11bee2772374c08113e20df426c8a010d2600f436c86e913c20d2c4ee974b09825abc6d946e981be1ba47c4481993d21bac4ea8a05010227c41158a0d06fa00b4015931116d627844f2841123d51bae04089f1140a08ac5068819007a00b401793010466223c3ce8a010d261baa40cca05110a0df41158a0d01e202044f8840f103227842248813888e49144094819940a0df41158a0d103200f4016802b064922161be822b141a206401e802d005622142078437064a2782442c08113e20df426c8a010d2600b401782330f3a1baa41fc6672919136644787b109b120661ab836306d20dac4f089dd13d222e44ec46e9a046491226cd23b166e239a14fc89307c60b848bb8a45248908ae14f89e1045627541ab84d913b21c3c37444d986ae13644fc802d005e1ba438689ed110a020439a92be8dd300f4016802b005e1b9c40c832284570a7c4f0803d0db200b4015883f04561c34387870713da27644fc803f0dd20c9420784172e8627a2374c9e106860d2cad889dc845700f41be802d005200bc4f386bf0dd228044fc879d0ef61ffc3fc82b30e6a27641aa822a907f02044f8829f13c200f40168029005e15f42c989ed0e1a20fc28189e70d7e1b9c2558a0113f21a2c3bd883925be1b544ee9327036e0d2c11489d8907f1c340408029005e140c25597488cfb194c7ee448186f6333214fc67d053e02044f880df06fa33142408009031a144e32b8bf2890319f404089f1053e120406f8cc506fa144c7c088f513d2504416197e68a271c1438796d313b10a7e04089f10db227b438686af1fbe36646f0865319120a7c2dd862d13c62822240c343010227c406f837d198a0a7c0c68657022e1a1c28985ea853f02044f880df06fa00242408b29163e35c414f97e68903504462989e923f6120233ec08113e2275433e89d906d620fc4ee97130bea27b435789ab13f239f447888f5141227a431697b7203526ae8b390991796130c81a924b25ae28242e0861103b623c422c8edb114920fe4ea836b0e1e515c4ea836b0e1e02044f885f513da1abc7c088f114122f2c77c89f913ca0b4c720467d93aa0204016802f0cfa27741b1883f1cfa32644fc85f513da1cec95f8884907f0df447888f5141227a476b8a2713d919f636c867d107e26ac6a8885d13f20da426089e8935702044f885f513da)) (q (ReplayFast.packedGroup 6 0x72c171801313da1edc38184ef1bce01dc03c8659251e0b343428f2d23c21ffc894819893db205c0e99019218223bc0e581b72b4227ec4fe8a0111ee2b8455589ed15dd2806a008b0b16d627a24fec1cb102e06dc0e988ef218227ec50289f913fa2c445008b0a93fb23bc40b90c113f2072c0db81d313f6281444888f715c22c4c57785ef13f9281653d88f714f927f60e981cb2b4240640e792df034606dc4fe945714032c0cad28b1693fb0b8c1a1836506ce2784530928f23c127eead09019159e2b445628ac313da2a6c4ee89f98f62486c777980693db17bc5e19456902f23bc0e781a303a6072c009801509fa2e9428a92f31e8a27cc4fc978513da46ac40b95ad11e65bca4fcc8ef10d60c2c4fad2df1b1927ce96d930b13e34edc26349ed974e28d47df953293d32af4567946b14f52796aa78abc93c3514419c49dd95962b2453695a5159914663a0851893b31da42b8855293ab1a84351927e805f065c017877880cb01945ed49d1921a557a4adce77061d062e0c580dd022523b64868e4504552216bfd85e88dd73f6c0894441a02213944fb85e90d463f6a1c9cfdb0bcd0d56966976a86070794a11429f90e65e8a04ec1e5032e0274a118ebb26d102760f28197193a02f4a118cb107ea05e4ba2939701de0272042c1971cee208c1c1829f2a4e044cb9d830301090a7e4118d05230e5d120f2ce77105202f4bb740859046243c8c384912ece122a040c90f0caa1a0a017c59327de513c016c653211d00ae0cb877880530a7c502808513d200a40168393005627841aa835713b25d2c4ea402b872600b41a18029053e281404289e9010227f401589d506d6276401a8e9e80570e4c16f81e500520a7c502808513d200f4015802f193a42b40f789f10506445c4fa85970bad0e4e0168343005202144f4829f140a02044fe89dd06c20d2c1b189d913c22754397803f05d62ea410391e3143253ea0f2c02d068600a404289e9053e281404089fd072627c42f989d5032e07944ee8361069627644f0872f1e4a3c1c17582072fa648c4ab641e5853e28141c989f10be627540168029010a27a405e974b13b20d544f082df03c90e4e0168029010a27a414f8a050882277464e89d506d60d5c4ec839313c100b601689d9005202144f4808113fa0b2c49185d38b26270c75f818f2c8a08a614b8686805b00b43828029053e281404089fd0e2a27e434b8c732fea3214014808513d24b7c7f3402d80520a7c5028229141220b404289e9010227f44f18f81141a23bc01687270b261edc840881f231d00a614f8a0504522824416808513d202044fe89ed0052174c4ee803513b21c64375829f140a02044fe8029010a27a42e989dd006a2764114834306d60d544ea89e1017a0b7c85681ef1f3658bc9b4855d0b89174e476808513d222144ec82cb010227f4394829f140a00f42e980431a2e3c6a2e9c08113fa0a7c50289ed11da174c38989f9010a27a444289d9007a332c78d48ed810a27a444289d9059602044fe872905e600a414f8a0506960d8c4f089d519964c5451e81a72c61174e4f6829f140a08a4504882d28ae278c2e9488593da0a7c5028229141220b438c83610dd7515c86285d38bde283437589f088830a7c502836113b2168404289e9053e28141a5836313c235044ea402d8452282404289e9053e281404089fd11de23c46438a0c805300b44fc89ed053e28141148a09105a02144f4803d010227f4491802911e2110450687290c9e2dac3e086eb13b227d479d89e5140227c42cb868f0bde600c40e89e105a60f144ee402993da00b414f8a0513f21c4c1148029274e27c2014c08513d200b4491808113fa1684014818f0cae1a0c5e385e71bbe4b7c31780dd02ee13ac164848d098e49fc9b491f90b8100a62e980290011174e2d08081300a27f2014c08113fa27b4016808513d245f439489d90b420a7c50289f90e2600a401795190afa174c33685bb0956140a2e9c5a1053e28144fc85d311551bae2d0808513d202044fe90810caa3bf2115ccf5001100b604089fd0e3a08ac34b86cf097a3ffc85a89ed010a27a48be86eb00be00b409c80b5272d00b60db81cd03a6276401689dc816702d4091815a805b0a7c502802d00521c6405946eb810a27a40c78077124602044fe871d0d2e0a7c16482832bce075ca558491052e5044861839a888308a4504808513d20a7c502808113fa23c4a898a0c845702044fe8fff088223bc115828325bd110604089fd0d2e1c7436785b30b72110425e8fff036e42d44f68229141202144f4829f140a1bac4f28b9d13ba579cb908e771e6a27649f589d48dd702044fe90b5010a27a499a89230455110604289e9053e28141a18c1313ba0d841b189d9110a2752115c08113fa3ffc0db871d216a1a5c1148a09010a27a48be92df031e0b24af38491222227741a18b9d13c908a6114808513d2246c316822b068b1e34461422b845202144f48d0d10420fec1fe924a845302144f4862d12360d1411588c316aa08a44ec808113f627f21a2c22913b202144f4891b13f20a7c50287131dae27b2115c08513d2246c3168f2f13ca08ac4ee82d3045227644f989f5068a2784375808113fa081c04289e9053e281401e802b005e16ec4e885950d5e30d422046eb810a27a44fc802514021dac347829f140a) (q (ReplayFast.packedGroup 6 0x305c1598fa11b432e7454590e914e6088c55083471fc657bc6d08af2982f51642c58591229200221acc89700ba0b2412d92d52941088e48e90e914e62e745458fab112e3f2457d8d9709fa088c56388f306b20f645a2876b182e103c21f843d2bbe00242c587ff0566117260bc2e7123a225c75a83c10786096c13096891fca084c1a081712bbe305c0044fe58e4a1ebc3fd422386f230842158223109d2e768a78373071657bc8748fab070a2b9455090e914e657bc5798ba525e62e7457a4fab9fca2a2c7d58e29158d3eae7f28a8b15ee3f2457d84fd11e63eac7d04fe59f9257bc57b8afb21d229cc57983b31fc743a453995ef15e61c2c7d04fc9909a01226cbc4fd24924b646cb8f609f8f2b1caf78af3106643a4539913b15413eae8748a732bde2bcc3cf90fd12d62a827d0cba515e93a868438ea11b193e3642290749f0738fc57b4f779c2e539c8b2495d85c245d20fbc94512ba07da791ce711e462baa7a3c18d24f2044279ac6972eaa1b42489c71d12253cc61a98e669e5b18ac9b447979042207c0c3c05b098a1e5c8fc85c281fb03ec07e89410282061a792cb55202d3c6e8138db5176e1c9c3dc97b09e2b5edc9844efda16a043a63cc3f918f13bbe39997bc8a3f1e543c9851e8e6f208440f8737258d3b6e41192b102da05ac19d4ead9aba0b921cacbff07293a86bb890ec9d1701dc03a84f100260862731c009087a417473180b502aa09741df4e639046227c638950109e127f63ce8a2085d30ba44fe4e5daeca43b22adc55b217e21ba720c38b1b59384609c85c29bef072ca4e4dcf8b8612f496941ef85be07ba429c38710a536ce09c806f0b7d367634f8d9c9b5b02f488c92c3027136763e18768986701e403a967a90cb0c342e143ff87fe21946194d9b8b8a170467493bf027135c631a8793097e56522d5c8290b5535361fc8035261a230c411863500e504f609c85a1041a04f2406c0bd070e07644064d4199ca04e24e0c4c5138134f656a871115d13396100962a99c3328c5554cd380b25c2c13e8b52999b1cd4334c36f0cd13326bac943c97bb111c5ee4cc583fe358a658c0bf20dd32a62f785f515de20e45314c9d817e1164a20805e965b209459681389903030c5a64c7987fe44fa62fc70f14dd31366608ebf24d20022625c733207530f62628560986f02ec0ad4c358d4e1d9a619d593098a16d41ff85ba983b37ec52c486587fe16d4432485b90b643625f7c69b0d3a02ba553c2e7154e00224e0c78f0dad26f64e689bd0f3e27025efc1cb2dcd2f6e52e85f315d12f4e52d85f315cd2f2e8df8230978703e44534aa7887e578a3fbcb1115220d2c5534105820a1702379c13300ea226414983c32bc61fdc20646ef8b46226425e968726b5159e2b386808bff22642d881350c190eee4118821247d0e4e3b9877112690bfe7d58a7b28e62aa2091c4ed09d61bbc27684eb1046208440f83930de6586438f8723024603947ed8c130b820e7426286cb20dd048e27583930de6208c41080a30776048c2e1814d0bfe04ea091c39309da13ac262812305fd1bce411882124fe05cc051439389da207c1c946ef903e01bc1c9c39302ee05ec75c43938012314c153972a85ff017c0ed84eb1046208440f880d062a3dfc17f906f04f20a1cb9091932bca1c7c37986ef2a5e4e4444d936711c20e4c1ce41239046208440f80a30296048c18a86cb2c312ebe41a86e097530c34184824a974f2a242cb8a8a973b5a2c56b4b93928224d2300c6011511286650c8afe96db29c4ace8a66968f2a245458a4d19522a1a59fc8a11b252cf699a8488803f007c59f404f803e013a014c029003e46a231fc029003e18fa112c0290449159600f80290ac912be00f8029095d06e600f802903711346014801f09a12cd6014801f17a5291e00f971c819f007c0674649803e00a43244505803e00a42824273803e00a41394a438052007c8d0459d80521672010c029003e008251fc029003e40f251ec01f20e5108e00f80290845185e00f8616800300a40004929805224a2496c029125928ee014801f16792516014801f1289250600f8029128124c6014801f126124f600f893c9273007c49c492b803e24aa49ac01f126928de00f8b6c946b577c7424a33a99a5dea516c4bf0ac128a631e918d149d28963988c85232528863888b40943b57645444a19951e29dc6cd8b0c942b0f8c7bd4a11ad3a3f8c53a4a058ec615449c8410d821a22924f6cb230235205e44b90ff0aa24b52005c1cf25be002a19ac0790f7a162c731400b93da205c50290c10caa23bc0e781a303960b8cbbb85910b16017c19a8683032605440c4814f073a00244cf800a866b0cd4a288009141b1efc1194a098ffe14441664a0591de073c67489ed2f6e3be4461928d2155280639397c893f71adc58349e993d22c2a4f6c8ef13da3cc40e792df102e068c0e981cb05c61bb4ae48821228226b4928851f0f26230c18389fb13fb0cf4a99833893f727ec4fe8af915da2aa45308677163127f647a8aad160e600c53f49fb81aa2b3a28fd2df0a3e16fa4f8c9f10b7526b696f89ac93db073c96f881711de06a40d181d3034a004c860864f13da301c87c89ad0b261a247b78b9f0cb21efc2a988e70a221e6c89484bf1ea2440408485c493db205c86081cf25be23bc0d481a303a6) (ReplayFast.packedGroup 6 0x2d2a280c2c9222103f628080fc9ee30b448794d718b26245c31686892e5e585c4b88fe3032a290402f8f711ae1420e3c0897f161141ce2c994f5173e43e434382c9031e4f126cdc7330986164c7e0852303ae0102604cc090176366a7e0c7330986164c96f95792f593c5e2c096d300113a5605c8bef16a538961c68f169c1312042d64d1d86da16442c5941130112d6e5ad8ce8967f0b2c6c84a1f832e18b45e3897126ca3f8a50ec9230e6a0b2cb1f91d493bb075c81d44a79c121d8a112c225002a13f43328acb2bde24748e992f315923f045368ac3038628744ee891d10d60d0c97995ef05e6129c764806c943b16542d085a3158a4ca41c44225802a13f43328acb10e62a6c8748a6d068e57bc5648fa107be2cfc1124a19912e098c75a8f2725a91996179889d2bde287433290e9143119969798a1d2bde0bcc332891d23a65422332d5ef211e199400a84fd11e621cc179889d168a1dac25388252105287684795ef002a13f4179889d108243a448e92f310ce21ac1a18a1d0cca3474712806d112e0b9c7aa84a7104a04e4841826318d61f443f389d90c5e48dc34044a7912e0b9c7aa8665123a3efc50f89f10c5618bc96f8dbd18d6096c2e0905d07920f1c21f827f2bbe129a712c38911e6105416990791836436c53881c32219347648e8a1d1f7e219c979801509fa210484795ef11e60bcc2d08091276e36f485f8a1f1bbe01b431c9078943b4bcc48e886b002a13f41798217143a38943088e94943b423c17982171a3a0e2487495ef002a13f4479889d20e6105c84c861118362872839c8f310e62a8c53489a5140e2d149a387751c4a18548395099802a1b8427e4d1d923a219c9908d1d18d5199630c930b217a168c33290911329423eaf7801509fa422e07c8b7a8ddf186498588990b461bbc2d3920502691e1644b87848dc320d404486e1014a16542df5075882e3e32839c9351a6b2104bc88d351281415eb27970ea0a31a8c35080af2df902360468320a09720949eb504980ba5e2a81ec0090ca65eaa812c18d01b6045a72fc0090b16194c9f74217923a467a10ac215042e45741568ea29c8b399c5364905920a1d0e4498e5f1c8a49143a1483b9076491269dcd3b09da16b4be385eca02f008435b4e2b8d3e287a497cc7d00911cfe28a80468e7b306c544429b825e0f0a024d791053628ea023d2f317461cfcaf78ae100921cf40238ba51d4218ac43784c9161a2c14555868d223629f22adc91f1c56156c4334049808e2aacaf78b05174a2c343468aef21d252d2023d5ef160a2e9458680150e7a298c58d891d265631148e9941b29f22b8453e901715de24bc255930b0092011cbd05017923a474c53e95ef160a2e94622932b29f2506c39e95731619382629d80089a5b34b4749473d9c125fa48678ba51746405c39e82e4a02f2aac00a8b1b108a584a809c2a52e0940360d182129c171a6c24d86ce85c70b8c7054fc78f1e56da4cfc05f26d2055c4cf471fa8121a5c38f9624928f251c51d4fb982965fea0fcc8932e35000600081f89ec310ec82b4eab9f723d845604b6f89ce3aaa481d4bf29a922de05d8fc6845f0dd41758207045d042645988b70c5a0554143805f2e7a156433f816f0aba16ec2d2813902124ed448191f8821319fc0b7815500be5f3c05e810908063d4469c8b6f1edd37be4269309201a245c31685931bde2f52808c62d11de2f54461500da4a23fb605d8bd4979318b47f688ef201a230c45f8c09104202ec5e490e2a01b23bc9c9862d02aa302460a84c3098a2d547f785ef15e223d45624fef958623d45714fed909a3fb40aa8fef181220942db940b0d9d3fb64268fed1fdf2f24928940b2f813fb631690d49fcb130c07193e097cb070c5f24fe3a1422e3a7e4c8250b7d3f1e1c697509f7b0deca8a833c9f5704e42df45cd8b9a1afa6d0c4e30b1214822c0c03f06f6160402f9223096a091c0ff95152515091e123827d0491160625f85810a45365e1bd8f06973b23bc57c8ac72b7a23d457d8b7f15f928fe39387b700fe4eaa4dacd3925b10e2600a804884471a9c1c44049844601b48748a732bde2bcc426804915f626d45638a3f243e2a2a51fd0e9136a2b1c111806d14e62e9457a932b1f7926d6426804915f6088c03690e914e657bc5798e2921962a2cab28aa08fbb108473342239b2e13f48748fc915f63eac5ce8a8b04461f745638fc711e624745a2876b136a10fc21e95df0012162ca828a08936b1f745638d971f922bec27e88f3173a2a2c8748b450ed624747e382e704463c9c7d588971b423f944da805f04b60a4c25392d52ff61ed46e249b59f922bec27e87dd158e23cc7d590e914e657bc5798d97173a2a2c48e8fe3168a1dac1118fc71b423f949798ad7038626d40a58ec12066084caf0837f147e29626d0c2e7112e09fcb19840d029640ca3eec22307ce4cd449083cb173a2a2c7d58fc915f643a453995ef15e6368423c87dd23163bd43928fa10586084c3c48aa09f43070c41982d1068e0bda3eec7dd17fd36863bf859128b2577c0c78bc684472e7454590e914e657bc57982230ed6364c7d042239f922bec5ce8a8b04463f1c7d58da11fda10b41308c8c9b433f2457d8b9d1516088c7e3891d1f56577c3d7842f031e2bd424682b31b413fb65ce8fc915f62a2c1118fc7123a)))) (q (q (ReplayFast.packedGroup 6 0x2bf449182cb21062bd43db9081190e1ca476c881f100257cc11e508392463c5457e848715ae304474a838927aa2be2817c38915f220b474a8f809e2b304474a838915f23c5455089e31a3a0db4491838915f21c148178a730e321c3c38a8ad715ea2bcc34b8ea52f02235421a9808a05f0e2457c82cb1eda33b457a84c11d413fee579870715e925461c48af90e321c3c38a89509e2b248c60889b507122be47fd879d170e38c42078ab507c6414c5398f150e1e40bc57a87d7213a3afa829c2cb07021222817c70507122be453987190e1e1c5456b8af520a62bca7fdcc111d2a0e2457c8ffb13c540163ba892a9ff70c646088e9507122be47b682cb14e61c64387871515ae2bd4579809d1fa344846164f6d8e0a248c1c48af910023b64754936915ae5ba438c804317de29ca78ac38915f230446f7ce9513c5321e4878c869a53243c411908f1a52461c3e5800898232bec608898515423db4579838915f20fe4ae4882323020c3c1c08a731fa23c546f74fd18712600c57c4c1195f606dc0128af71eda2bcc34783f907122be46088a730e2a20bc35b876b261130461fc936303aa30427b6c91b18f13aee05e8d5d10524e5c1fa88529d2b091c46c8ac706860e2457c830314b20d5c1b58aa114e6332e16f80730c56347449190d70cfe332c234860b181704e46058db29b6f072c1868faa99970b7c03982cb09120c3ca0881cb02c204e44e94303832e2f1c6db936926c60c0c7a248d987122be41b3835106d229cc46c8aa0848f091c54548b78e823c5a123c38915f20d8c52c834b15420d84539835d158e0d0c69b8e951eda065c1238fd11f76243c9ca42479a6e2b9474a838915f220b41238af513fe563456b42479a6e2b941c48af9040e091c56b8c6f0e26332c5794247832e00fc39788b71d76091c02f4fd187122be401e8639173e2bf44678f77881e5d0a69bc48101be16b469b4e95832e0e2457c88ef11e24e547bb8afc9a670b2c2c7418587122be4539912d14b206141a183611b5a2a2a0c2c38915f220b40c24cf187122be44168ae519e229cc1b38185985a3e042f7870f030933c61c48af9105a2b946788e95185a371c7e885ef14b21e446994e9587122be41ae835106d22a2c5508a5903b23a54a1b4fd187122be45728c2d0bde2b5c96f95789a673f9456b4cf187122be4382873318de2b5a14cc38915f223dc77c8afa809b0e2457c829915fa0e8422b96c5079a0d74418845f10ba3e040268ffb0e1e1c644a8caf3030b2bd43908ad6809b0e2457c803d05322bf41d084572d8a3aac83c8ddb079a0d740af845d0aca0a444a8896700520adc2f9804d03090a661c48af906ba20c414c890b0caa2e7c572885d1f0217bc3828ad719e2164c160807f14e61ba63878af4853334cc0bf838915f20d74418885d1f021c1448586870b262b5c38687190e2617bc2fa8af514e62bcc5728a590532469c35786e89a670f341c48af906ba20c47c0870508c60acc6788ae507122be435782f308ae242c32a8be90bca4934699881f1542037c6f089b3189a162c2c9904e99e30e2457c835d106221742f785f312162b5c52c859319e220043df8b9f24fa002279dc967056d26d64da8f3a9eef2e7c7c44f6d913a3db480292d89d431c1c579499d87122be47c0929506ba0da45508a8b14b20b9c6ae48d9902a2962176c2ed1339235675f88d88e431c8446a4d619d7e4aba63ed65f04cd31ce219848c8e431c84261961f2a791c869a284c32c3e1c8467d8c7d27e24ab434b8c73098632143ea80bb2f590cde19b923098fb130c09c81d319f51b4e1c086d297270734391926a966b1ebc3fe4a4f82f247da514c1390b7616fc25f80b500bd282e01f82452dba080400480b11e8d27ce34b97cb101a4d5a4d2c2cb09122fb48ea816d1d7d03d607a85048e4b20b4a2b43918e1a282a1c2ce7716d10a66394890b070907de34686bf053207da1c2c69f111e3dda180d0a10e7e57bc3928391123a21ac6228a29042e0e1485e889513e60c048f24385974a2a94af7891d188a1c9451483850c223a8454f829f21d229a48418aa315364d1c50389a51542184c30a902f1b462e4a514cba5154a57bc48e8c45153a0e443928e2922062a842ad8a9f1fa228a22adc55b1d410e16af78391154620cc3928a9b042e0e142d286a51bd6571454c4385974a57bc3928217123a31144f98aa1070a18e431e8e611ac10e1614f90e914d22e9455290832bde2a8c54d93470e4a085c48e8c45153a21ac1c888330e16293c63e95c500da0e1454f84d30be2368c59a50a1802a2ab2392c91d194a2a047d98a9b10ce1c94332508395361cfc00a88f3155923062d385bf0b7602c405d97bf098a1a744604b5985be2d627bacc8521bd37f69c6967100112fc6a919718936b227496c8f6d12161ec44da4bef8b161644491823d26d22fb40b6819518a65d3a040c19701011b4e0ec8f7517e21b4a46fcbef11bd1996332873e9173242c16187d7300d0f1645c83c488df242c21c843b173e00242c5867f1bfa065421c843b0012162c239949317aa2c3400a8c8520322bfc48587bd10021c146358437154a2c2c0cb8a5d06ae423c23784692c5e30041878a8f210629dca2b89c30bea2b6a6fec439087600242c58b9f1bf9426621c843b0012119c0289492a11f208ca934fe38796) (ReplayFast.packedGroup 6 0x223ccc18507f61f5c491838915f21e644788afd0f7e1ef45cf80092c160144b514799936a0fec3b5838915f2043454588311149119e1fd818507122be40ca818f190a3afc7fd43fb87f62b5c7748a7312a2119c57d838915f2043454583fb15ae3ba453983611246278c8398afc88cf04341fd8ad70b26248c3168f1f1ae10fee3cc846715f618b40868a8b0f322bcc4cb8a7303860e242338afb07f62be4491883111860f2c1f48e431569265e6948af507122be40868a8b132e5d0c5138a58932f1e642338afb124618b446183e91e4a0b2c0c282af1bc6265c31884650efa05ec22a49978f32119c57d892308d2265a6f1c79908ce2bec4918185282215e431688c308d218c21fdc923021a2a2c1c48af906960d841b18aa114e62964b1c819707f650449e386309a53061475f818f0f32119c57d8ce38c5a22e686b8f248c63248c77b8f2488cf0e2457c8af30e263a5431881850f6e119c57a4799924606143ce838915f2043454588310f321c643868a7315ea1edc4d58ebf15fa2bec0c788f11d2a21745c485f5081e309452c479987122be40868a8b0f322bec77e8af5144e287c52c47c18596338a062cb4d0192031451b4799830a0e2457c810d151620c474a846715ea1edc5cd8afc88cf3a544918185021a2a2c1c48af91742278c51385ef15fa296457286550f7e1ef40048b3717ee23a2123c8f12d71061612387c10f322874539846715f6248c0868a8b07122be40c288b915ea1c3c6948ad71933164c39987f89173091c3e08799143a29cc2338afb12460434545845707122be438e917d0ff257742c98afd218e2b5a0c2c2470f821e6450e8a7308ce2bec491838915f232140ca848d11722bf44788c990e321c3c56b8af50d2e409c0c28ae499330e2457c846715f6091c49187c10f3232140ca848d117237bc57e479988ce2bec123810d15162bcc64c87991a522b5a3ccc9c30f3229ca641cf4906811e663e0846715f63a544918247021a2a2c1c48af9178a1e6457e8233300e2b9416185f31906123264cc38915f21c4c38a8ad7138629ca3e0c46715f6091c0868a8b07122be43e0859315ae34a43898c9915e534a674a838915f22e844f185ef15fa08cc5724c99821a2a2c2338afb0f82164c56b8923048e0e2457c870d0e322bd4539974314b217d464c88f12c422bf23e0c3cb12461f043b580511a522bcc6088c849a53119c57d8e951246091c1c48af9021a2a2c6948a732e860b2c4e18a5910022b5c2fa946c9a53119c57d8e9507122be40868a8b0e2a40a2641c19714b11f062338afb1d2a248c123838915f21fe43ff87050586601c318c9e315f9119e123852f124618c43e084670cea1fbc24647c18c62248c5ad8c83118518c64918b550c6216443c987ff08fe1a22297c9230a5e2d5431885910f261a1423f87fe8a5f248c22d846717aa1fbc76a44678b22248c9408f250fea3d8a22dc92316b6230c8318bd480c7098412d8063001214bc86e845a868b246c5aa8e2d09120654b39424787122be40868a8b068a091c1a5836106c62bec5508a7314b2119ca0843fb923618cc674863107f63952233c91b0596162ca2c8ec7167d0d16207810d15160e2457c803d08ce2bf43e08afb25b223c41a2858b0b2650442368ad71542378c8cb8ee7185a17bc014434592460e2457c846715fa1f0457d8345208220023e0c34512361f04a2c8b5b19072f54608c1950d111f06025810d1516246c1c48af90f82164c56b810f143e2bcc52c871311c317d45d047c18c621564461446d885a3c3a233c40f086e10ec21c8b9f00122a841c48af9021a2a2c52480c30b164fbc5f48f40868b0a841a2846708763bfa233cafd068a0434545838915f20b2c2c987f50fde29cc56b92810e324ccc57d434588e6119c1508475081e0e2457c803d059629cc2368639173e2bf43e0842b1d562384579834527ea2bea1a2cb5b068923861c48af9021a238454547c188da0a845cf817b005a19ac31c840f0f8241fa470c79915f62d6c34447c195fa0e2457c803d1df22bec96c93f488db11cc23a8686821b0e2457c8c11124604344788afd08da2bd48408c87213a1f04470956908da2bd41c48af9182204344788afd0f821edc78a47c192460e2457c8c11021a23c457e846d15ea420484e87b71d2a20b4c038233058601fc3e08f6d24a2515a236c92307122be4608810d11e22bf41e28aa108da1e743df87b10f7a2bdc59b80090d26063c649971f14e511b6491838915f2304408688f115fa0f145508e95190634a42364f1587122be4608810d11e22bf421c8b9f08764274491908f113a516433f84710c5e0144b17830e9a530e2457c8c11021a23c457e8c8312460f1455081f114e60b2c7b6892307122be4608810d11e22bf41e28aa103e229cc2438ad708622ad416c840f1d2a20b401e8321018611445f48ae49907248c1c48af9182204344788afd1d2a20b4c03823305862b947b687c1209a29623e0c383032e2742086cc111d2a0e2457c882d210629cc0868c8315e911b61c48af9007a103c2188c391569043684189231e2a2bf41e28c11136a0e2457c882d0f821edc8408d29213a42841618b9f300e11b42338473061e1a149108611255e0432850cf1515fa1edc6088f6d205d4276491858b0b2200249b48cf508720b0caa950839e2a)) (q (ReplayFast.packedGroup 6 0x5cb214cc38915f220b40868ac706a223d40418ad7156a01345458f8107122be438989510e1a2bcc5398af5101a3f42147c28f0c2201641c48af9105a0434563835111ea020c56b829915e632144f1885d19e21c142fa8d8d2d62169c0588a58853320b44ef428f936a0e2457c810d158e0c6447a808315ae0a3c14c83cb07b22a2c1fd8af30e26104a1fdc2e100b2017464281db1f223dfc22c8ca085330e2457c882d11ea22a2147c38915f220b40868ac711ea5e6a041c10d158e0e2457c829915ea0ffc5508351051e2bf40c2972f15f60434563838915f2278c283870712a216845798a73206a020c64285b525bd0a3e0c2972f15f626d41c4810d2b7a164c1fd890b227243e434386110ce61efc3de87b113b605b4a7497f5051e2292339c18512161a1c30889b507120434ade8ac711d605b445497ab079e0f6455a8a8b05c202f4a8892fd0ffd12de96f85ca87f70e2457c882d15f60fec25b45cb82723f0c51445b58e7627721ffc10d0712164c5ce83ff15e61ccc26185230b6a25445399579007e4b7c6cd8791207516d60c2972f205e2bea1ffc1852e5e2bec74a838915f220b40868b9d05323a9c57a4299830a043456383890e422bcc14c972f0e4e2e7457d89b507fe40ac57b978f13de2d141e5807d1515104e74a838915f25ca457943ff830a5cbc57d8e95021a0e2414c8b9d0e422bcc1ff8af885331c9c0c285932e5e2bec209829915fa242c3db87f921f20a044004413871204340c2972f15f656f457c8ac715420d443908af307ff22ac53943558b26242c51f4299821a2a84bc4829907120434ade8af9158e0d443908af3105e06146da8ae5007a21746e385cb14b20454afc8a8a8533043456389b5071256f46514185821a2b1c1c48af9007a18e41ff835515ca061457e8fbb11ea0a6474a84130b6a2bd4393867315e6371c4d18a5914e63c3413597e32f291ba6058806f073d19ce1c48af911ea33c22dac299021a2b1c0c28afd06aa141a284c1391f8636ca283ce9507122be447a89e319e23a82209c2991d2a0e2457c810d158e061457e88f506aa2b9437b8ad685332bec0868ac707122be40c28afd11ea18e401e8ef9082506161aa8ae5021a2b1c1c48af91216142455083510b6a2a2c418818515ae17bca2b885d14461c643868afb14e62bd414c895e830b0e2457c8b9f1216164c03f8af5291629cc38785b5151620c40868ac70a122a841a8835507fe06147c088f715f64cfc28345b587122be40868ac70a122a841a8890b173e0d5457286ed15f620b4ade8cf1185a3e0457985ef0e0e2b5c57a859300fd1426485865b173e19641ff810d158e0e245bf916d173a2bec55a804d15164e7c5398e9507122be441689511f01141e029933d021250d225bc38915f220bc868903515e5119e46c8a8a87f70e2457c882f10622bcc2da8a8a86ab0d541c48af90caa2bf496b810d158e23d431c83fb19462a82223c7fb0ce61ff21fdc38915f20434563865515fa23d431c803d0826111c382810d158e0e2457c865515fa23d401683ff030a18e417384670bc60fec7c988971f062bd2233c38915f24fa41a08a73041e1ba21fdc4470e0a194c01683ff030a0e2457c85e307f6119c7c9825d15e62bd4072870d0e1e2b5c5398593096e1462223c35515f63a541c48af9105a195457e810d18f62b1a1fdc2e720e23ee41e44355821a2b1c1c48af90caa2bf447a802d07fe245c22383551542141c545939f16520feca918f808a0f0434563838915f2195457e88f50a0d0d560868ac707122be432a8afd11ea0d545458507809a3be455a435587122be40868ac7122e195457e88f50c720d546514447922e2274086838915f220bc41885a110b643442dd8a8b261247849db8f9c87ff0ffc1508185021a2b1c1c48af90a0e195446d844715ca2a842848af3105e21a456b8593291601fc3ff8a7315ea1daca658d9311ee2a2c46bc6ed15f521a61c48af9030a0ffc28388db0caa2b942848af3105e111c550810d158e0d443ccc71308a114261c48af9021a2b1c2238aa106a2110c55a82ab05424abc57a850915ae17bc6118a730e6a1fec3c68afb2b7a30b2284c5930e662002283c639021a2b1c1c48af9007a2bf447a841307122be40868ac715fa23d431c8ef9007a103c96b88ce882741e455a43ff82f606140868ac707122be45cf802d146239fc57e84530aea23d42098af308ce0ffc4d18a7287ff0ffc0868ac707122be457e88f51339119e1c48af90e2a1c1c53996ab15e9104e0868ac707122be447a8ef919e22bea1ffc38915f220b4417883115f62bcc545888d07fd06160c2886887f729cc086838915f21c1438c87150e1e2b5c5798af50b261e3483695af2c2106160868ac707122be447a879d0c7200f40c28d9487af0f647c682d107ad06160868ac707122be447a879d0c7200f40c283fb111a104c0868ac707122be447a879d0c7200f469543fb91ae0fec48b92d887f7235c57e88ef0f3a18e41c4850915f1061696b88ca821b06141c48af9021a2a2c418892307f61f543198afb1d2a1e6430885072c161a1457e84671735141e0c2850710d321a457e4507830a0fec3198afb0f3218444da8e9507122be40868a8b106223c428384671f0118ce3ea87d712461e4c5ea8b550c66065424686851a530abc4cbc17b0af2) (q (ReplayFast.packedGroup 6 0x1d541bf837905c2225c11f88271d0a02ec10b437f812e0de417782e1004e3a8c12d8139112e4b7c5ff8921219e16ec2df8a4110c61fa44d04379804e3a8c04b825b0272225c7aa97311c020de41e183ab1b6616ec2e58dbd0a2a3c9c1bf892127410eae04b825b25bd0dfe23d848310d50de604b825b25be225c0138ea32e623d540e0c0931f91025e0138ea3112e025c0e083599eaa024c1e441c18382009c7518139112e209c1778769093616ea0e0c097004e225c4f5835918d63a8c44b8c8d0ec246fc9969335104e1a940499240812f070404b83598abe15443b14097804e225c0e089eb012e4cd46358c8c8383009c7518faa812f225c02f965b004e225c02f81b11d4608fc352869901d9009e11f8359012e0d6411f8897004e0ee41db8f55038204e409a8093025205cc31097311c020eac1bc876325ee017c142831501d90de629f89bb0aa2170a1acc897004e0edc0e08f55026a04e4700812901260ee41d5846d29d61ecc9af8eb118d65a141ac87632e66170a0e0c897004e0edc7aa83b920ca1a9c2d1910900b643ac7d3889720ca07042d1802722120edc236814d246e1a9c7aa83b9171627642b341c1804e0ee444b90650b460edc7aa86a702e608fc3108553012f00544db4027912e0de401390650d4e098c033807b012e4b5487f808f28c235cc2a693cd001205b4340409786f2009c033807b04c61a9c44b809707ce11ac99a8469169e15649e68684812f009c1bc82630d4e004c44b823f002a26dc7d3855280f7098c0288816804f01ec44b823f0272025c0e08f550d4a0ed4013844f0c421da424d84a1210e3cfc2e08ddf0bd2227c337956e804f145444b81c11eaa0ed435280270ed23e9c3b34027808e070404b807b06f2103c29c802709fa0dfc47788f318a20894542437f809a24bc39e4027888a110c01341c1812e08fc09c968700f603b609c821725e6268c85c92e2812f03b404b846b08ca21aa076c46d112e3d543528539076a1da4694856d1242113204bc23f085e11b409c889705de485c1e3869f04b61d743ac80970146433c4fa80ec812f02d4aa5805f012e15ac96f8c0e812f2e449af85852b3101ee44b82e11eaa01ec1f194eb00ce025ca48407b86f201340e0804710ee225c207823f00f6209409c85a100ce0fb4883879d0c42111427e8e992f1901ee44b82e11eaa08fc8328deb1c065244051817706fe18844ed825b075201ea4edc89721ea1d8c97b91be8c4337a48d7437f912e1d7487a91bf0aa2153c2e14379912e08fc32785a31e8641941bf845306f20a9c87a91bf0a6a4b721bfc5a3112e11b4a4a853b0c421894307933504b634a41e3882725f50de644b85a320ca08fc30c860d0a7a268c10b423f847e4654173889913b60de41bf837313ba329c85e49dd93b60dcc11f837f11323d0c21e800913ba417485e49dd8c3243224edd5db047e0b9c44c85a310564c2cb3e886c936b57c450c423f802a08fa4d1c13922e108fe11f873e85db1a9c1764149829205346c649898b420b9c44b8f5520ca03924a8c70b2ba108fe5d2823e8ccb283c8d683be847f57bc8658225047e4cac546423fa1d21aac3328897009a2e94865822509fa0c6499592f3047e2a145478a9119ee2a1c52688f32ba22a245d393288ccb2e944a8898909fa432c332932b151e24749798fbf168d267647989c693131aac2d08e3321964cac5d2891d25e63efc04893b71b79254648e90cb18322a14497cba5044924b603b8075154d241e778805e91db210449748db80da2af246cc4fd1631235e76887670ec251dc2b9907090d30b1c144485b9d460b8465b877b07fe1d7c0318dbe811f1a9c6bf408d811e023242cc20d1a0216b460180ae905f116436289888def1a8cb8346ed8d36241a339c2d7125916d67598fda88cf224c14c438987c60b8418a83110702077a14cc90d053246649224299921a4494476428f86da21620c2ceb51d8205d40a5800e821b38247ee40838b265eaa026c10d158e0e2414c828f15fa020c545818515f656f40268b6b1569061614c828f15fa4cec029408385320a3c57e810d158e0e2457c808311ee235a041c299051e2bf40418ad7030a0434563838915f21bb457d882d08ce2bcc42e8f8119e217d4382870d17d216842f28a591ba62bd2233c38915f22bec41682990106277c56b43ffa37e131436a81d3061a384214cc10d158e0e2457c835d08cd0a3e14c8af3021a2b1c1c48af911ea0a3c55083ff14e63334545804d156a3be457d81850b6a29647ef8cf08b6b0434563829915e60a3c55083ff14e63334545838915f223d40268ab51df22bec0418ad70bea30b21ffc29915e60a3c550810d158e0e2457c88f501062b5c38c83ff15163074283c3711b590ffe1c48af901062b5c38c810d158e23d465f429981062b5c1c48af90e2620bc0868ac711ea0a649878a8a87f7227c6c6429981062b5c1c48af90e2620bc0868ac711ea23647c0428f87122be40868ac706a223d40418ad7051e2bec77c8917156a013454595c9103e20848a08a590bea2174430882f0e0a0ffc579885b0da10a3e0868ac707122be41a888f501062b5c0c2828f25be0fec14c441385c659021ffc38915f21c4c4a88af303b229ca1fdc38915f220b44f1885d0e0a1c4c38685ef0bea2bcc57a85a715ca1abc52c82ef1162) (ReplayFast.packedGroup 6 0xb4c0238fb3219621ac1808343071e10847fa8b6c843b4bcc00a84fd008e009c03690cb1c522484867830124b221ac52a8421071e29bc7988ba515b5085e49080468383193c02641b3860a50720a1cf5d0bc9025e4139050808f009c03680150e7e011c4778143174a43a41128acb14da21ac542834306e60c047b48e68808f009c00a84fd174a2474874886b0686025c995838b06023da4023802700da0c0416c8ff5169a401caaa40978e7e2e9411295ef113a009c036941b150a37fc013806d002a13f439f8ba5044a2a1420a8a8f10822474435834310ce1dac99080970c010696104802c812f009c036873f10f2005427e8ba517464bccaf7891d044a21ac023830110ea3efc60c93b7217e2a1450b8dde808f1684013806d0e7e21e400a84fd05b210848104027808e2e9439f8225124255f40d2804705e6009c04b88991dd642f204bcba50e7e011c1128bff0e0a009c04b8a770366394407c8e4f15fd025e0268ba50e7e011c1128bff0e0a005427e8097004e08fc18081c10b2e2bac7e98a7083832e9439f8047106a08fc18082d1012e501c013924923a206ce5d2873f008e08943988bfe834b011c39f8ba5219e0892023c047047e069454282e1038206cc15e8eac8383011c0d28bcf150906ce02381a514a62a145d28acb012e2b1400a84fd047e009c1808a6d03e206cc0268597224657f4561870b1a362b220d9c047034a2a1417088990b46186498586ef1056127c48e92f313e1069600a84fd174a009c11f83011c522a445478bff1d621c147e98a6682bf069413b4047808e050e00a873f11e613f2023c515008e057c0a186ab08ae025c5d28027047e0c0400a8225123a43a497984fd16ae583caab84d3214e2a4453c8ca5065105a64a3824e82bf025c5d28ae902861aac22b8027047e0c0428a8047002a089448e90e909fa21ac5478c4514ee105c1a18ca52c1e29742f880cd1836013430c8e472615050e4268143002a23620a1c23f0602105c4628ba5047e025ca03802724922334af794b0820b34f45384097974a009c11f8105120a13f40e0816928ce025c3828ba2812f43a4013890509fa2e9410b83f1047e0c040b481b315960d3458487a50f4e55fc28a8105137a011c41985a1038203e4a3d8e51249240840f482b52c060b7431c8b9101860c9435b86b5043a11840a1815f012d06ce8748027120a13f45d2821707e205a40e0823f28f64924180879f03e22b34ac7834d064a3fac0d9421782d20704013890509fa43a410b82e5159a254453642e58a2a011c0e08ba5047e2414a3d84fd2bda0c0210bc515008e05a40e08ba5047e2414a3d84fd2afe3c2a0b4c91f02d1070647788670e0a1454023890509fa23cc477802721d22e9411f83012bee05a66228105174a08fc7d9855a82933f6c9ed4105820a004c34d84bd029239048f987311fad052608285a1097a170479f869b144a2902082c5a1174a08fc0a492050e6e041468582e502d203a403b8179036313c46ef41698b425d82082c5a10292481439b8ba5047e041404890ed1cba03a2082c1490d3a05a40e8819f04ae04145d2823f23e645741df8287268505a60b481858b42492a0b4c5a1029248145d2823f0e6e016479f90ed1cba03a40abc0bb13e905262d081492a9616fc31785a10292552c5ca805f26d605247ed823f0e721cc41ca886c829316845d28b910bd215d42788fcd09864712082c5a1174a04140498f4920fa3daa082c1490b42481444c97fb001e05d45c840ed816a0eea04bc4af147501ee8098805077d009e013809702723b042d18eb50296003c0b4807b030a14543408683124203b48df85590a9a43fa076cec11d6a052c4da4097812e009c44b823f20ca055c08282ef2d0e485c04987590782070496f83e5036203b20e0c89720ca055c08281c1242d04160ab8027112e3d5435283bd042e1d9c24d810513d6416a082c157112e3d541de86a5042e1d9c24d82e1020a170210bc8971eaa31ac0ab83bd004e225c1bf4157812e009c1ac81570ea60efc14380510b7612e402f81550b7d055e44b8027012e0d647aa8157042e170425c83b100bd085e44b8027012e0d640ab8f5505c204160528a41112e3d54082809f05c208fc1808217076a43a4afd43b5842e005427e90cf0e7e0b8411f8301124e3e5210bd0cf0e7e0b84167823f06022a1441a82250e5a1c7c5368ac9068e35da0abc897004e025c1ac8f5505c208fc8b0815502ae02ec0a783bf04c20ed400487d917fe085a1dac5790ada1a02082c097004e225c11f85a120ca04141da812906b10ed62d08f3f00b2016c25a84bd093255844374359912e0ee2082c3b5112e16848328097004e041402f8b9506b20edc1dcc2ef1b1e485a1dbc10500be12e496f908686b3225c0498f550d4a14cc3014105876a225c2d09065004e096c08285bb1b1a0d641d8c82705de126ca704105804e16841da83b7112e08fc1d88293104e0bbca708d7d094217a42f28d87020a36c21d8c0270b420ed41db83e507d6225c832823f07623d5470080ec876f096c44b83c1077e209c17794e116a2128444243b5912e168404b80270ea648f41df8c6b06ff01644f583ee86f3157c4e94097812e0de41778827004e3a8c12d8139112e0dfc1d5c75f10c614cc79f805e86ff0dfc04b80271d46096cb20437f812e))))) (q (q (q (ReplayFast.packedGroup 6 0xcaa84223a0ae1bea0ddc03d1be506be3d8888f12164d044738b6b035e0ae448582230f6231840dd8acb000606bc3d8888f1216395c15c822318c206ec5528b0b161a08ec5cf800902da288c0018b0b17e650ca11dc003035e1ec448582b9044631840dd8b0b154a0d4455c864f009a223c72b8ae90b2e0b6411d901928060af43459172857b000c0d787b1111e242c72b82b916162244586823b20320034a30876b185a22945ed94330c220dca0ddc88f0c9e1a7c70b817b173e314c15381bb2cea12842a941af80060ae43d8888f1216395c111940304761b6415e93e516be0c142c981af15522bb45678abd13d244c41ac8a60835f1ec411d822312160ae415e93e5111e2d7c1828593035e1c143838801160a2adc5518ac9056623dc1a88f9e835f000c11d822312160ae415e93e5111e2d7c80c81af157e2a6455788f7252906be3d8822312160ae44478b5f1cae06bc1948a9e835f1ec411d822312160ae420782bd27ca223c5af83051cae06ba1b9c59312161a2433f8193173e31ac28841af8006164c36c940306e60b641c58ac9035e0d645928e4487170b642c986d906a20dfc42b912f14fa0d64531437f91ee046a1b9c59315562a6c47b811b13da0c041acc7412d990c164478e5706090ca65778ac511ee0d4408d43058006193c0269019001a500c194830500064064b57835913522b0a1acc0032d5e40641ac845121462b821acc00328062cec577432980060ca45558aa915362a7454f96af11ee4e9a194c00320320034a01864f009a0ca41a88aaf15922b1416c8df28653000c327804d20320034a01830593ca2bb46f98b028603000c9ab8aa92e4e2b3a172c00315525bac57642bd8f62223c485865911c90ae648587b1111e549a150cf9728ad0a7e0018aed15260ae4581423b8f62223c48595271216223c34c87b10ef61d7c11d864f230a162c4dd829f2b96002422291cc853f242c3e4429b801a22a211dc77b29f9088e48589f88443000c11d415980061fca0a6c00320325b62006c00d1c6e193ca2e406585de0a6a031c76100c61d7a006c00d00ca2dac96c40c19262260a04fc90b0d090036438864f10fe0034099809f05de04d413186a701821da465b808f128614ec236948308a50306327887f02b2003204fc8710c9e21fc006812d029a31ac060400d801a193c43f887105de027c1e3806704b616c45b2409f8542193c43f88710652088c001864f10fe0a8404f88730652430446c8871152e0af404783050ef60a7c5838d5904410af6327887f0542027c1948f27057a0bbc4388619166252541729033001205ec0bc86f285cb21c4a4a8b310b62193c4398a9715a60bbc407829f05ca017c0aa80a3018605e400482610792103cafc42e590e2193c4398a9715a6236412d82870ec21a645838d592dc50af6327809f10e62364150887f10e20b94a61955b060a0f9431282bc85cb193c150887f10e20f8c111409f80060a84327887f05de2c5c1ac8ad105ca0da41ae835114c62a545558305013e16c474642e58006193c1ac90c1054221fc438830104470fac8df83ed0a6a088c17243598542193c43f832987ca4cd429a8b8b05c90c06150864f10fe0bbc438830120660c142d8809f0146055492095f1075210fc253409f8c9e21fc1508305206621c40198009013e5252182cb8b1d8214eca41430195a22a541e582a10c9e21fc1778807179a2aac1808305171614ecad5864f10fe3b041768f4318a50c16327887f05de203c2d891b101450c060018f27152a2c5c43881552536490465f805f2be2088c1d4870504fe1d8434f86992aba496c5868cbd2d5d0a86327887f05de21c4150853b0eae1d6c3a883c928c23d0c00442a18c9e21fc43882a10c1e181c2d88263186a014403342a190e2193c43f82ef05425a34172c6250bfd0ad61b48a648543096c14983c7055e0a1c3b38825132e183a006c64f10fe21c429e85af17c618343128c950af21a9412d94e1050e0efc8ac82af00190536327887f10e204b42fe814d026a1a94742864f10fe056609995de829b17f4327887f0266577c5c5409f8006193c43f809f05de21c40a68ef518d604d415a800904c2471c7f0800505421fec33c87fc829b21fc4388159029a08c403382b50011027e327887f10e21a9429e809f025a04cc51a409f90e22f8c327887f013e3254312409f8c4a2c7404f825b050e0abc1df42bd8b625254306846d0a6a14f4177876e856b2c6ca1292d910e216c429d864d0c1d0a96130843d096509de5558a63043a2b842fa8bb2849f08cc41f823f8f7e00220a9c03f06f6164c5cf90250d0e19fc0a988b6844b20045cf82c721f10876001942b199a509a10bc7b70e52318c40f884a835f000c5678a5326ae4c7a048c0030c6e2b3a036c20705d61a5cbf840478b4238cc1738047014604bc004843d06760d049f482a520e2179c00180091b1a5dfca94839e808f0b9c0d794830681009e6158a96802b424c3b14003808e38a45d295ef008e247c43380150c320054023891f1f66168c8ca821d09f2009c2df85bb000642444e789952252290200ac217008e005427e90cb28b6005427e80471242087427c802700da21ac7d990cb06860244180925921da10848344217809a08740238217002a13f41128a89174e433c31e88fc844b005427e802700da) (ReplayFast.packedGroup 6 0x120442d84430e1a18742218ad311de429c9d18acc934b222c2d1825892f316542cb81c10886222c12c485b8e1a216a240c4c9090214745cb8ac490b702446374847805a04322d2c8470b490eae35283aa906f1a6442d4347868e20da4b2c72913490426084933c92bf23dc4f6489b902e257a334d31113651106391866886fb11043794333a02a0df2042c90f0109018e0478062865b0cb4199483d8d4225923c2c653107919ae02c87848bf317e4335460d8bf2226a007c5f9001d00462fc80108a8b17e42a245438bf2150a29fc5f90a7d151e2fc8546827717e409d404d8c1a0132302c60500991826304804c913b54dc0264135826a0132095c12b009914de29b804c824f049c026412d825a0132099c133009914c6298804c8c4f189c02646618cc20132328c65100991936326804c8c97192c026461f8c3e013230ec61d0099186e30d804c8c331864026453b8a76013232ec65d009914b6296804c8a7b14f402645358a6a01322d8c5b1009916a62d4804c8b47168c026488b9116013244cc8990099225644a804c8537227414d463f913a003469045578aae32ba2d2c7110c7d0eae2d283aa90b7225c42d4837906e25e253dc6972be9235e01e8d2e90fb225c46b404990fa01224d2c38113490426084805294e7004c79a4a61894e5c8a420c8412369257e485895e94b3407427949f38de65b3a476c87d11d919a633489f2947f21f469a47978702332a220c79708a50df61be8440866b242c19a408585be02122b5c9232c7913562b584d4946b016c5d64a3186ee2ff206bc0b701ad096648b8258945313f474e4a25895e5b22511ccdd076d2866a0683b6908b21146c44a17a48a4ec250ac83b17b127e63ab8d3e93d713f474d4063912e018a19bc7352de90cce199833693d332a41db49e5816e3ef24eec0b72f5d2596412896493b70d74aa040619ef601824ecc8412fd9212643e9790869f23d41a741b990925a4a00ec01d0371271648d9284815b1cbc05649bd8e5e5b724ddc05d2d2d26d601694b2934710cc93746678cce4a924cbc5c727fd0c0e1c18302932b1a945b749838b4235024a8c7271b41251e3978f36845f1cbc1174943921a3e22497c6a11779249e422920c92430b8450a4487921a121a48fc5a1258d0f1648583c4923b0b9c83841fd80ea07f2488c90f2d4520f62d0883c920b0db490749038d2e38ba47ec0512b4d239e48d8ed691531ee470348918d3e3032447c36f2f6922164438dec90ff2434b02474b91021d2a15dc05d05751f1634f87c490f3225cb2d4875a5460e52250c37b0941023e44b808e90e7168483e48718f6e4aba437cbd306e518d631a83d090db3fbc1da486b97b60e2a3c3c7872e29219e32b8bf690af13e4b76484d8d3a5caa419c6a31221205e47f8b7e90232f54b174235835e08d2407c6972e41201eb8083b08fef22441c547f399be0e2a3f4ced311b51f66a1683ba8f93538c1b947b1a98623623b7d43307151d76aad88d88eb74d541dd47599fd20eda3abcf8f11b11d5659083b881ab03541de416d82da4e023a9d03907dd120624085ad1665193e7d6871f0686183c1a1871f1f5a2a141b18a5305d62b0c2508ac50bde081c01e80db279e4f640bd817326e2556c414882320561ca45a484c924ae3b8402642eb807e4094175460f9d7e1292175c207007e0baa250c0df090216b425046078c0e01322f6c76b1c710bae175872f26e25854bcb44a1840e4dc419f8827016e13ac5de8d290bd90a36307804c82a7037c24085ad1fba2ccc01682032ba61d1415382af104e208c05b84a10ed10016542875111ee0da45268fad007a1c7c1a1800502a612042d68fdd0c721954016955b299a490c6ca4153800a2a2466f8a850ea223dc2298369149a3eb438f828d299a054c312c9ff150d0a365448a850ea2337c7d6871f009a0da452688f7138e2a5c5488391150e054e3a096d31216054a002ca91150a0da45268cdf1f5a1c7c1a1864f299a0a34544800507222a1a002c005007e3c342c991dd204a19342b785772d5a18943038681028e3c5a252c729040e5aac4088c63094a209c06b4751952a0edc1ae8ad08e8b037c1bd833c8e7f0e2c71f83ba8e63209c351820f0d421cc239cc69b0d3a039239bcfdb0bd11cc607283408007000c82146e980061ba2396c0030fed1c7e00196c285ff000c17f46f38006240a377c0032a91198e00189e4803f000c00f46378006545a310c00320d5180e00192f4846b000c11a4601800635122ffc00324a117f600191208b5f000ca53458580065a7a2b3c0032b35157e0019270800b000c002455b8006518a2acc0031ec9154e001925a8a9b000c33145158006402227ec00328f1130e001949a8967000c59344af80064062253c0032911127e0019486874b000c1d2448380064db2235c003193d119600194ce88c3000c7c84453800650aa227c003280511360019400888b000c90c4443800643021f8c0032135006e001801a873b000c1ce439f80060e7a1f7c00314f50f1e00189c4877b000c56743bb80062c421ccc00307310e5e00183968737000c1cd43b980062aa21dbc003162d0ed60018ade8763000c576439580062a4a1c7c00314c10e2e0018b0a86e7000c581432980061d12182cab91cfa2ada15ec245071a010a15cc13900de36cc85c85c08477)) (q (ReplayFast.packedGroup 6 0x2f4442ca351f391bc61e5888506e505be3b58a9f0b0a5cbc48b89af0c5a4c2477c8593103e20844118c150d1216fc0aa88db097e12d40b78c3b1e4a4a6c0cc97f704f209fc1de80b107de06d440187ff0de2157a57ec0b70dd255ea57dce5307612be66cc94b91fbd241695d965101ce24122a8c28d0c121544b2c42bd85960af46a44af78986153470f4af58e6a0a52579c7351132200cb4a87fb055e0aa41df83c1025a209c68983368ad347241dd44758e4242d438e8aed0ad24cd47ff8af3085e10b475f92212aea379c74484750ff12bce38e8aed05de1a5c3678fff0e422bcca548af52eae3b8a57ac69725752bce03c87b924421bf22b4d3351ffe1c7434b842b186629cc0af83bf025e04a475f967b00be5c242b48cd2852b1a747354169852a05a2576c69b097a1b3a575cc1b07612b960ec8ca1105e1b5a56fc13501452b5e6ed88da8b6b16b42da85e6959f2dac46d4ac78dda01ba432c821103e13144328f32948b10ac1e08789148a12247629668957b49841dc48bd85ce44dc21e820f073e0ce242cc9192aed0cce39383328f4b4e6462a8729040e52dc073872b2cda24bc07246618cc21974004462785be0dc4594885b23f6037c73f8858874f222c45e88bb0c4e2d521d1c35f071d047643d87a50e920e9c1d1811d08452ad643d88d09553165c1d84a0b82ea04ea49fd1c9071523fe30293fb009923567488e4b2ae21822442c39507721c7c168954c89670e541a184b307e212941f7483b81fe08ca3a7c90b300d112e2f78bc481ff2f743e5883b1a75025e35186a105be0dc4a8a9371012d029e47f80a70d4203fc5428395007a2dac4858a830896085c8dd871f24162a02225c8ff0f6e0bc405386a1002603fc1ca8a6706aa2a1c38c8aa90e3a24fcb8442f191fe029c350801301fe2a141ca88f7152a1edc5b588871a86205c44d82f1100a20ac2518702814f23fc07f8a85072a1edc5b5890b089623dc54a80a722ae350c40b888511362a2438f833d06aa1bcc50888d4889723fc5b58a8312161edc07f8a8508960d5439385931136085c4008a950e3e2a041598f9e8897242c47f8b6b0f6e03fc1ca8a871416299c38c8aa90e3a21c4b848a590466395c2768bdd0556112c433874e955303fcbea8394941723fc5b58a83121606bc07f8a85072a226c10b8a950e3e2a0492c841114162a34553c0f92a05282e01e8cb310e127be2b8853e91ff06bc1ca8a8f14162a3438386f301fe2a145538ab501fe2a144f78a87151e221c47f8ef9102e164c5418a811846299c3a08e59173e379433f8c4719d20144bfb4aa7872a03fc38f8817000927be5058a8d01fe2aa44f78aa701fe282c5468aa913de221c1ca8a8f26ba17bc357825895530e545478a0b151a1c1c37980ff150a2aa477c8ab5a1462a52554c0ff072a3be40024aa7902e1c7a4f7ca91072a2a1454a88f71a6227ba505ca8f01fe2a141ca81af1416237454a800511ee2a7cb5c8a8690d31a4c3d08bc084db1cd416396b10ff609b40eb886884db0aa41364a9f953e2a86a9f8c851fc92a7e6cd8fc10f22312a505c8dd08a5243e386845091ab114454340ff81fe21fc4108a9f0cb648a448780ff086e2a7c43f8a0b0876299c1ca88231cf6152452688d5152641345444a9f91aa243c07f843710fe282c21d8a6715260e54127800915120b0cbf38a4d0a92413246ac90f01fe10dc43f8a0b0876299c40f83950e321c3c5438a8f180e4204776443b86ea0b2c65c8c5b091d03fe4878395087621d407f88d514ce121c54387130e1a2a3454787b72c4123561ca843b10ea03fc48787190e1e2a1c547859300fe2e7c9c74875a5325d0c17f443b872a21d494c80ff0e0a10e45cf92870876243c1ca81af0f7a162c40087f908e60b2c164868514ce300438c870f150e2354547487588722e7c943890f072a065c43a8a870b161a1484c8b3f05fe299c38c80fe90eb161c94840ff90ea299c549839501fe515a43aca93072a2a7c544865515424a1c2c593ef149a21d4a2b4aa1890e2a1c54983952e8659bc5264a9f890e2a1c5498451072903fe1ca8a81121e2a7c54485f30bde293407f8a86953f06bc5488395007a0a6432a88210bca13247078a8f271e13b49434a8b85fe243c21c82bf15152a4e229878b0de52a2e1a18ecb2531282e21b890d302927b63de937c869b2c8c1dc834d07dd26f622783b91872236a4d9c38d09220554089433d98a6358204bc697012d01b639382df08020cf419c9319065a05dc34b86a12fa60024a8d8311087a3a7c03687931ad91006351820d2fe101b61b7902b00da3a7c977805f0f36100403e44e3958a0ef42f987210b26294c28e803f022a148c25f81c925be017c0c997c30176365c340817904d603bc16081e31379072628e84e3007e164c98b82c714160a140e487fd01623d1c75f4979840a55d242dd1fb05562ca2240c03d150a193c38f8fad06c62b2c5298481158a054c08680df108e2b3431c86550c962c7c4408ad3081e52ea240c71f1f5a193c542836314a60d0c2e3848115861d0401f851d0b2647742bb84db1ede5ab42c092df26e918762c0861926e9120638f864f15962a14048803d10b625e424081af102e2dac566800d23ea2aba240ca8506c6294c38f864f15963eb424085ef15a6333c38f8a8506c6193c5658fad14a6) (q (ReplayFast.packedGroup 6 0x164410980090c9a19fa050c89916d610ac1738923266a164405083c9026606ac67e864b0b5212ec30282ad0a5a00220d5c59112460cec1a0847908f60ab40d586848f831a4c510412592461f02049c76b10b200742c28125012529161d88789876a15b62ff8f1c824b2dac1738923024a5f5c39a82cb13465a52092d3350b22248c09284bb055a00b433f42ad85860ab43ff44bba66a1e24242c47b21ad049699a859116d62364491838f0762165c31e812505865464636838b0e662c72092d3350b222dac49184850d0a063c23f8124890b4cd421582e7124606ac23c8c211ea605e4133c71d22f906ae2c88c6d0ffe058438e87ce81434cd42c883e508560b9c491821304ce02840d582e9068211ec07581790d09084e16182a90ffd02861f28267005a06ac342847b0f11024e00e876b10b2161421582e712460eec049884f0782028416482c304ce3b145228341090a05c467e8009005a2efa050c42b124612340ca818f001e00440508212812700743b588590b0a10ac49183bb1042024c2468195031e084c00783bf04ae097458542138856248c244837507de12340c78195024a084ca2c859100be094c15881e7065e19d43fd871d0e660e2c1da8693223a179c1d8421380f20b9c91582a906820efc0088f48824b248c60b80090ada15e433f4093903e00743b588590b0a024c1db842b05ce0eec1e382cb05920b0c25d813f148e04940ee82670da23ffc1df87f50426418c1a0802d19f9049625d82c3103e10ac1c783c70336167458f8009024a0efc0af8b110da12c7e491858b20c618e46b4802d0af20e2c1d88c99163b46341da44bb81260b2c16182c90856248c02f859109762c2c1df800f02ea5f32585c81f02be3cca25dc81f05ce07741338fff0daa0efc10984bb1905024e21582e712460db41f18a2b1922122c244831103b6074c0c782c304ce25741df88990022024a572c9231e26200c2368f629487162c326868492eb22640998651078620a430443938736122a1a4c39512460ee417f83490e6a0b2c1c78f1308da5d0a0aec92301f20eec1e3876b0f3a000c38e917d0ff61fe40ae82c90b22290c02f813f0725255e39a89230596063c6369110927f4da42c893ee927b3cc41f748f386920e3a444c4c3089e206e44382988d830edc1de83b911b2110c8e483d6838f157c1de416f819a355a00ec76b1616071c00e86970e3a3ffc57695e703a601bcb20401d838e0074585876b02de0b3c33186c103b6074c96f85a71b651b062cd8461237e0fac1f6862b098a3ccc596888882df15640e3876b07722c2c00e83bd02de1b0446d84110d8a1cd4650880d03b211641c78043060239bc0f38245058e27d436bd12f07611b162af83ee8d830e2c1de83b90b360fbc1a681f116d60e2c1dc854d228d166e39a8ae4838f0eec3b583b9161600742ca83b70ee21dcc1de86ab078e0e5438f859b11b2242c5b588db080a48240db8fff071615642af8e6f07de07cc39a826d038e270402f8957027e24f22cdc3b905a21dac20b88f3221a06dc7ff893e8b2b245c99e89af0c5a4c2477c88d9103e208460a9435098a4a340aa833720da2d4c1f7980f071504763168d0d1e4a20849cd401d96161dac491811d003a016c02e85910c56492c33f85610b4e168c2b88546803b0eec3b58b0b023a37441c5869302de0ed41dc810f076e1dc400e85950dda1b5436b869d0e6a1b04aa583ef27b6528c1d8459585064a6ca9e401d821e37441dd838b12460ed41dc801d071e038c1818b3f0daa0e5422983ef05fe13f490183b089fb0b440db8b6712e9007608780f1003a0ec42d085c11e7e029464e8c71072a114c9ed82d1069231dc36a401d9ba20ed414b9309076e202c2ca881b0b2e16642cd81c10c32170c052801d193a0e5200ec3491dca0bec0db801d1ffe2aec1f74297a2460e2a08ecb0b098a248c0b7876b023a0a5c46c855b2692244427e80090d961efc3fd455b92460b2416192df00be2e7c0ca868289fb248c9a489110ab600242ea848d1c6a23aa14bc29707160ed41dc83bb118a1b1455d84fc9623248c16487f525be30447994abb92462cfc39a82cb23ce010cb4a82ad04891b1646284c512461b2c3628abb0596479c19b9695055e3b5255dc38b07720eec27ed60d07dd0a5e26284bd12461a5c38e8fff22fa063c14b862f25be16e419b919305925ac47a284911e8e0e6a14bd17d031e01d449186830d120a5ca4287e30596379c9108700823b0eec585816f07721dac08e84c526d24cd446d8923077607042d1861911b216fc94d8fff071606e431c94452186162c82e8e4b0c0d047649183b507721dac08e88d9162e0e2c27e8655173e0ec43df9203162113f658b838b1e020ed427e838f157617941d88b198b2e448a58bc71d2a252aee1c58c890f7a560a27ec9232ff234942c582830ab61754475411d898a043c1db9369266a236c33183cb07720f1c27e811d0c7218f41d885a11576030c2f34b11a3ce0fba55dc39512460ee41938b4d03ce0d0c17f83490e6a0b2c55d838e823b10843b88773023a2ad2585c16f07721dac2c28917267a18b49848ef911b2236c33184211606287c79283f9071e16441ca8349225e0ec4b298c15288a15d40168c890f763ed2581c9af10421bc49844677876219dc1c746f18c5a245c2df80a50de2) (ReplayFast.packedGroup 6 0xc30c92df0946377c4da84c92d621c1485344a3938e0ec20bec0450b1601e400b801d0ed607044858817173e1ef42c298070ffe1fe464c871d0e6a282402e827d0cd21bb427985450af5011600b876b02fa19bc336862d25be161425d84a3008a2e7a251c6390886128a25dc71d2b5e3ffa251c73f11b111e600986a109d616b425444738bd6128c27844698cf21fea133c69704cd05f600b801d0ed61864316862f0c564b7c2c28a9f02fa3f7c2d085e71bbe378439c81f904cf1c7462641f989e2322437685c103b629020f5cbdd141905f654f83b5076e0ef41dd83b102ba05f4283899d11b2242c0fc8bdd080a4eb413687b707de1f041c5417d87620ed4440838f02fa236424f84431e0505f64858bdd275a53a43db833706fa0e2a0aec79d0126000c46c80a197ba4eb2049cdd129525c2200bc01d0ed6005c049862d25be161416480a12c6e05740be8a9f0c5e18ac66485a10bce377c6f08c7104ce41ea0bec15d01264b7c164801d014258dc3168585153e18bc30c801707761dac1d885ff0b2e12ec46c863d02fa11e4141852f0d162d4a0aec09325be0b2400e80a12c6e18b42c28a9f076a186400b89230ed627b42c5877111b2437c1c585771bbe15b41d840a1812618b42c28a9f076a0074317862b1992114c1ca83bb076e4b7c16486191102248c1e3876b081e10dc215941111b2236c3b88f1302ba0b4c1c584a70e0a1cd43498ab507de1b8c0f593c1103a190c2cf84d08127005c491801d0ed6430c1c780930cf6063c28b8433282211a4239858b261251642c28b810ae636a405b8c3d0141145e33d81951246005c3b58517135e25c441081628a2f19ec0c78923002e44e43b5858504ce145c6ef867f0b4e162c278451787761dac2c2867b031e099c1c58693002e00741d88a210976145a510c3b107761dac2c2867b031e099c1c58693002e00744f685178a2e23624bacb41076119ee00b89230d0511e649188031e2619ec23c49438c3622e630f805e916b14842bb91dc90cb010c782805e90333ba402196152d291fd651083b48ee3162c491876b0f722d6c3fc871d0b0914be1d88017124600741dd876b097623643b8852f07f23474181936907ee0fd42c28fc10bfe18ac85a84c510ca0ed4342838b165a063c2e18f1d28921822297c76b0776007400b83b109762364a08852f0c5a4b7c2c2921d0a2d14be3b8876b0776007400b83b109762364a088923227214bc79285850a2e1c746e88fff0ceb29cca54828314360772297d411124616449f986850a5e19d43b9c18f1d7d1dc600b8923266a0f943158d25012519d6a0889230a5e2d5431689af0f9e16443188823055a11ec19c451780060e2c00e83bb0b0a2a7c1da84d3168228844f3870507de079c1ba82cb2e86010c12444bba822248c0e0894310fe4e3c839838f08760e2c1da837d8b4a0fba00bc01d0ed6005c2c2837d171d11e6a08848c86fb248c411837d005a10cc1618cb908f23c944618591100654641568329067211ec3bc437d902e12ec44688db1116208c1b9892306fa504421d85f907de063c0bc8c2706760e54379834305a6070c17b83cb26110df61c7888d11b6248c2c581610af20b2c5ad83ef1e4a406c461837d072a0f2c0e194fe8977065c1bb80a9938a22e200bc01d0ed6005c1d38485143e02a2242cd0d1046248c0168433058611e479288c30b220ab4242833888f319c445a848c874f343440f89230b261ccc752880310323c92054c923074e0ec42cb8d0d103e205c31c85ff02fa4a0423c86cf0da2504421d85f92952063cb868d652199005e491801d0776005c38e87350e660e2c1f78f45076a02a403a8433058658dc1c784bb0382093c2d283b08977005c382871d071623641dd900b003a0edc00b87050e661c741c5873507de3d1405484bb094e23641da8433058658dc31c89230ed60a3c28b86710c9610cc2d092df2efe52ac30686ed16e2317228bc15d07761dc43b983c70126236c55a90a710d2168426484231b1a17a409f8c70897723640ae83b507761a4c51083b081530ed4491801d0ed62e7c01688d9076202a4004858b0c9a15e486f8f1d25be06ae78f85fe8153194478e85ff06ee409200bc923003a0eec3b58017071611e4a0880a90f3a1e7c22388d905861d3a054c01d0ed6248c23c941107760edc00b838b0ee21dcc0068639078e06ac00482c32c6e200c3fd838f0b26347433686750f7e0ed41ca845301264e549c2848d11b2129c46d83ef06860f2c388886911a2108c0548dd888f3162c2bc87f883570e2c491807700ea196c32886572e1a23641d891e719320ed478e8a310bfd005e491869722fa539c0c7817917ea3a4c00b8f190da1005e103801682fb1c74399838b1a4e0ed2050c923014206aca0840a192460eec050817d0c0e0cbc0048541031e123434287f51c150cbe491858b0ae6418c932417d924605f400481ab8b1619fa0bec923031e123428b848b0d0a05f41f785930fc6039c19783b5255e0ec42d2838a81430284aa180090276162c83140a1924602840c7812718b1028649180090b16418c02f924f23de0b2486f84890f720dd46e24093924600743b582e7085621642c28093113202844ba884f078204b40d5805f0592094c12b8c17001216c42bc85730c0906ae21582e7113202841e089751246)))) (q (q (ReplayFast.packedGroup 6 0x18c215fd2990e3e065c5458b9f166e162c84c809e8353103c63f404b83522a941dc92990e3e0bfc15f804b07410afe17f871f05960ee45409299007a0d0c0068aab13b6065c4918f21081e2cdc3d888f10a8a4ff446741a987724a6438f819707720bfc38f83430b120afc1028243260e06a443a807500f258622c4c71f12460ee494c82ff0e3e0d0c43a82cb1e42103c004908102f61ec48618545877200f44e2805115561fec47893868937221c643440d8e820b2c03c858919865c0a1d0c9190596447c3c98bd516aa38921b0c12d00990bce17983610ea50bde4358c2c834b01bc8b3884d04a2492a0aec69714361c8ca5486ce808b542c02240938bd20d042f581a50b590116b04833a803b00743b58017008a024c2a2852f02ba0bdc19acfdd153e36346f085a70bca4ac4278858b0d010bde1f9838b077618e432a88d9088638fa104c64b0ca600b432b8655153e36342dd85a719122be42f494f70e722dc4104860d28de074c731415d8ed6007400b80450126151429783bb07161a4c1d8844d02ba18e454f83b509a60bdc46c81c1121619645cf859717ba1efcb888823066a0fbc38886e703ce32b41a043358e6a0b043fd42f7871618e41f983b7077658b41de415d812611341dd876b003a005c02285450a5e0fcc1c5815d11de242c46c800305ee0fbc1d88693153e1fd217ec69d2e2d0bde46c83b7077a1dac56b873507620ef44ce88990c0a0a5470586f882bb024c3b5801d002e01142a2852f07e60edc1de83a1081a236c1e7897511b2227440f815d04da1cd465086d1072a114c0db82d305fa02949cb415d803a1dac00b8045012614bc2a283f3076e0eec1d0840d11b625d446c889d103e0ec41de83cf07161a4c1f7815d072a114c16983f105ee06dc36887050e660ed45a0879d0e924eb4207857e82bb0fbc44e881f07620e2c1dd86e9076a07bc3e0815d00ee162c19a849b0d0925d622683bd12ab000ca76449b80b20662206c44d07e60eec1c58b6b11b2110c001913907620ed426989551b4d0e8622683b107e60e2c1d088db16d62364001840d09a644e41da440d91b60ec41db83bd0776369c382899d11321814304814b09361be434e897500be1034650904892eb017413f8f130a81126e298849b1ef2017a4aac70507622a7c57683b50e220fbc14a89c70df123ae8b885fe8df3226409a860887430ec41f983bb07161a4c1d08405153e33348f083b507de134c38886f911d227f447548e997ba05b42c5809e913b23a44aa884a8df3429c46c46e99942164c39995e72c210fce48b88bb1116230c1f99353102e236400186e90df11dc67ee8de1276a1a0a37cc81711b20ef448b83f311b610542538a9f0df219947ee85a71cc11be694183b08dd3205c46c83bd122e0fcc46d8415094e2f5a2c2c6530ce914be3b58585135e007400b804501261614297858b102e23640018917094e0eec1de888d11b6105455a86390cfd14be1b9809307161dac00b8585122e0114461852f003a205c3e7867b076a1c2446c800307761514349867512e919ee2c987ff0ff209fc3a082cc8a5f01d400e85850a8a024c02280170ed614bc33ac917118642ac60a81550cca322461d85930a1a58d2332d0ab02aa245c2f48b33110a31c2297c01d0b0a205c46c8ef911b61dac4d7888b01260114253854507160ec42fc85970c7a5cbc29783b523c246341c745458ed6005c0228821003a02cc0b8809311b2000c2d084a30b4505c647788bb088502ce410890b251e5c445ee8be6812715142c2867b0126074409c80170a8a161433d809303ae1a5c38e827d0ed6007439f807502be19d402280b300ee1c7434b8dd109323784277859306aa05c43fe40b38ed6007400b80450a8a161438e867b0d2e1cfc04980592bce075c0e897090f6e01dc6e88e4b00ee1a5c57680b7006620ac05986650146181c374860d0ace0cea332c89d025e1832059c65102ea539c332860c812719ec3b5801d002e15142c286970e3a1cfc03a815f0cea011404987b71ba22a7c85a813d00be05c40c48d65016505c603b8e4b0df2126405b882b02e610fc0b883be82e718343288607024e493c0b9834081672bb405940938d2e1c7439f807500ee472c16687fd0b264a9c049473f9d7e472c93480090b163a1c3fe467b8a8a16143b58ffe82e305c41a046758ed6007400b85450ae61612337c71d0d2e3afc8e5970924d233aca5484e9185115ce38e8697153e42d4576813d1ffe02dc141929b1056017c4fa9757188630cc4ee8207059a002475f858b0ff9151602280170ed6245c4618545110a15ca2cfc0091d7e41822b9c76b135e222c00e8017008a245c46184bb1df2207c41085170762165c40b849f11b2236c297871d20da2a7c33a8dd08a5f0e5416983bb10f614ba2a2c76b135e222c00e8017008a245c46184bb1df2207c41085170762165c40b849f11b2236c1dd887b286a02f4946839520da0b4c297c6210de6207228bcf1b0b7637840048ebf04ce31341079061125e27c485f885b1d0113ce44588ba897701e42c587b90ffe1fe413f872905990116316804482fb3be446d404582fa2364022858b002e00743b58585088613cc00184bb0c9a194c25144f380f21ee434b871d2df61ff466982cc897705f400b84430b0a2364022807900ee00741dd876b0716) (ReplayFast.packedGroup 6 0x5722442c917110a147eae488210a3e4c2224ec49d139d253e4c088da928b0c5418881cb0739233e7aa9491062922fe89883b090ef12ac35c48598b42478209dca5506d22b0a02dc84300b60b7c6fb85c30972039479e80a3284204ea421c5a1027216ac174c1ff05d120d6298806e8f9b302c02f47c983ce11143848d4e869b0d3459283bc8bb3210c32285d88f87000c89a838a8f63065c5e3477d8856065cbf3909f178e0b2491392348edb236439586ae8e6f00acc0697e68e571db434788d910621adc4bf9457036e29fc2f785f305962b8c5328741245d1c7e7b396608dd70834174468b87722314261926711b5148627287bb0e4e164ca6e96991f0e082c29087370081121638287291c9e0fba1d3c67d0ace4bfa0bec38b074e18b448b8485059e1a2c5ea817d072a3cbc7d7866282fb0b4c0be468ba03621641ca82d311b512161da8a1f071e245c3cf86930d163be43c688db1e4a406c4618591024a0e541f7871106be2d043ee83b107721214a22468b8afe1bcc5c7901b1042147a2bfc3b506e61c243cf8747003a1a4c5a086b5076212ac84343a787161d1c00e862d074e3f9c5ea43a791ce0fbc80d83a7072a364c1b944d1814a37621d6c88b117622fc14386050c122ddca0b43a98a7618121d2c0131dea2e2c02d853e874325741f183bf001e2262120c24104861d04021434b9cee45ec0374349904e1a9c3528e3c862f2254aa288ff062d0c9e414917b02710c7644a85350ecd0bfe411804d0c0a05d470d42c591320f8c39191c708da00240998dbe823f04b44798ef5026902062108cc68097012c30c834b0e3e0d0c17f87cd1a66065c02581c12e860e8408f933520fe233c77483b512461ec404083b1058a52b48f3838b0f9244d4001889511e6131c34186510b8a00dc05842c58e3e0d0c17f87cd1a66065c02581c12e860e84006840f12461ec4040844f0f3a234431c90c2823f248c30d93f3148611b2025c2ff0e3e0b2c1a587cd0686012c1db81971a665d0c5aa877d0741012e1a5811f11b6012c345834b119e1f3417f871f068634ccba1834907520eb42368c490c41012e1a5804b072a0b44040844f106a21dc57d411f869602041d8871f05fe1f34467804b072a0b44227883510ee047c3d8863d0b2e10846e488d111de1e744e194ad12a6479c1da838b0e0a1f24269868d0dce0c742ed411f859606bc4868f61047e1cd43108afa81031c7c1a583950f9a047c54981af08ce0a6400b88db26a6221c1db83d5115a1844040411f8f860bfc38f82cb00960d2c46787cd06861ec426182c5004a00341db831b071634ccba183cb0dd61f240c594590b22162c99a80f111e6192c2d484f10bc903c61da87090d1a0e5446d840f0b8e0b440788121072a236c4ec83c7074a15fc08f824d09a21d8c3d5853f128a124c4a78a3701a60c9a090c121191d062eba18d330596577c3d9872b0cae10bc0c585eb27de4fcc94d8e8b0fb6090a375c1970dd523ce44a853d0d4a1d7a396c42718ad1bae39a86ea858b233c3e682ff0e3e0d0c18d82c48a4b1a8c6fa431b8e520b2cba189530ad63afc39590f0858b1ec4396887b06961c7c00b804b072a1f341c580030636236c16288351c620f544778197037218e42928682858b0d2c46787cd05fe1c7c1db8197058a21d61d0974286370bfc38f82cb119e1f3418d88ef032e5d0c236842d100f5cec60b431b8f620d2c001838b0e3e1cb426187c3076a233c025831b06920dca18dc87b0e1239c418d88cc8f871c7c3e68343005d1b9629d846c89a33af437286e303ea1342342c08f238e16b44e2466b912e14ec33590ff0d091bae576829501621baa391c69f0f861c8a206c7291e2502b6056807708190b1648d8d9111860b14674434b85fe1c7c46788f30f3a254c479804b06960bfc0538a970f9a1c7c394929d004a003454a88f1032e21d44918807081e31fc60d86390c321a0a403c7cd100e1abc47982ff00960d2c0538a970e524a743a0871f059625d43ce88cf0686065ca2c858f178e53c402f82790ec6424404390870cda377a4e2c02d1a0d25d617f8735119e0bfc479879d12a61c7a479c8f300960d2c0538a97152a23c401e871f1e2221d2479c8cf0f9a1c7c0cb8ce2919f1c7c17f87cd0686248cba187f5822603be0cb8923178e349402f817b01dd036606c8dd30bcd176626785d88d9f1ca441e8cc12c31092e1658bd512321b3a045c03f0e82022c142824a8f9b012c94c88f307291efe6e980d88e93049c304473b8f9a5a6a089c2c5050e3642077c059017627d49cb811301de04e22c3c03f0e76161c7838fa31db91b3e1fe8e2480971c7c17f834307724a6402582cb0e6a1b3c556890d1ec208fc3c6878f2de210e42b58008847f243416591d51e2608fa391c53b0ebd1ba634b8cc08d9f0ee43678aab11e20bfc025871f05962a0494c834313b6248c2c78125081e4cd45c4879d23ce1dacb9a46cf918a0bfc38f82cb07722a0494c834313b6065c1d0858e8d0b250c2d886318a761626326860482af055c925454587ca0f9c925404b80960ee494c82ff0e3e0d0c69942bf8a6a1812025c3b9150220c494c82ff0e3e0f2c0258729154a276c0cb82bf0f620e840068aab11e245340cb81a90c72041a0d4c3b911e206a21d0c92316aa0ff41f48bd521c2164483f85112ace)) (q (ReplayFast.packedGroup 6 0xf3644280271df21e3498483cb11ea2a5c3ae80e110620f34587870d08a22bc476790aa8977161419a43cd804e3be447a8ac1110a2a5c7ec906c84b318b444286f3097609641dd88d90afe0e2a12cc4bb110a1bcc013862d10da23bc42b83cd090209649849339135e03542288ac50b0a1dc212cc3cd159a2b4c25d8acb0f3e22140138ac9090221b442b86f30c5a23bc5ea8673104203542288ac5215609640a78a53008627c434480130fce1fbc668963111ae29b21e6c02710da12ec42b88850de63be447a8a970eba2c1c56080e1079a114457890ab0a2f0294aa644bb910a009c77c93530c5a23bc31d83bd072a0dcc46c88db19f210541f7872913061f5498489af160612ec40f888b0a2e472c24f83b10f3a4a0a3eac7291306193e5ea862d286a16ec0a789cf0d1212643ea8f4a8c77221437980271df218b443688ef0c764c2499c89af0976207c405864f1592035438985171351202e013863b135e207c4779309097618b499c88850de63be443688f5152e1d745838b150e261a3c2288af10a2e16ec40584ab138a50e489b910a8c77221437980270c5a21b4477863b0c9e2b243898673103e208406a8451158a378412c87850b7627c424c859e8ce72c8485589a88c77009c5ea88851df221b447a8a970eba2c1c5608cf914fe026431d90ab0176202a0e3c1c707dd0b5616a86728f932c3cabf8cd68f2b15bc29f467d8342000233dd0bb171519d667c83ee8ccb14d4026811f823e04ccaef46238e52080438043ad941216ea013c3ad102e0eb43168917004e16848558de10cca096431192b10f1a099c2c286828ccb42ac2d0862d03f613cc9508fed0ce9188e31680270b4216ec1d68de121563be448b9617110a09644f892b10086188c009849914821a241de83b511b20e541b988db0776199402c8cf92612078c1f787c90fce1fbc12242598b42096440f862d0b7642ac77c8917166619f405d849909e22f5428b93088c47221431680270b4216ec12c881f075a3784855891713e24ac402180130932290434489b50cca01642c5930903c6167c3f387ef13e6080c12240279df2585c1d6862d110a009c4d285790c461e349849339135e3a04a788573286a230440f833707e61c147d68a93110a2c7c5a38831179115e64d289170c5a5cbc2c98689032606345ea85f9261201e42bc867a8c473be44d2894f0c5a1e54410813926722c843114795910a1e5454b875d164d1e564d28ef92c2e4d4c442879506ba2cc45738b2315a92cc601389a5110a3be4b0b93530f2a50d405d8bd526120f2c05286f3166217bc6ec8ab08f2b2a145448a830c7a3e2a013d617075a18b444284f30bfe1e543c69309267226bc2b9888b07e61fc40138b4798562c7e5438a89151e2c2e2cb8f4c89e7245c31684f28f2b3be43ca85a3163e253e1de88d9129e0ec23cac8851df218b458f83bd11b20e541d8837311b60b4c1e684151616306c2e190910f292cee5718799160d2cc644296bc8f2b3be431688851116013486989af02961e542014b1f910a2c7a593cae3160e2c8e3898cbe964318b48698e49135d2c7e3f886f30de12c4654385f514991fc624083690fe12c2e1ca80a5071e0d6caa646c78d8e3022519c6971c65276e7c08c6f2d6524062e1909100990d761ae8480875b18b41d680531abe24045ea8151221e18b41d68d5f00a6221c48092551c925eecb0b844f110a012c37f8a33093a0ee237fc62d1abe276c37f4a33875a221c4809255110a18b4bdd86f300961bc62ff885c893b0ec4480838f093a2ec416d449d83820eec4408597014e0b4444386f31cea44bc1c5840f27750eb63168885075a127448b8ef92e5e164c3448193031a2f549848c15267226bc2018e5b04f20a0c25a943502c21ffc058922b28a512761d684c30c5a585c77c89a51ed212741dc88d90776236c60d83b1183e363405d8bd526121654378449d910a0eb4025849d0b4228cc54b8ae3197e1c1438997c1160d28ce1d6862d093a363405d8bd526123be4442928d0b423da4b0b935300962c2c460906d0e0a32fc5198a80961722143168d8d00961bcc5858a8d13be2a1a24ecef91ed222141d6804b093a2a5c5718af11062336224ec8851df2245cb0b804b0c5a12743c685a726124ce460a8e8111821c14a6f871d197e1cf65338a8f15224f74540449d910a269431686f30e7a2c2c2df85c5093a4ce2585cef9110a496402580a501762f548a293088ecf42446de876695af192c2d18ab5a1261812484c9090e790eb631683ad122e13ce2c991010d12053c0a890d50b7d0eb63169617122e3be49a9880b0bfe13cc1de83b911b228c48b183ac9017245c31688850b4242ac51a825910161e3446181552536440444f906d13db162c827480b8b4218b42dd891713da27c2279c8850bfe2ad440588310de62a5c5408a4d15121e345ae863d09e52ad6442804b10b90eb62d183ac952732fc54b4a8b8b4605540a58a479412170a518c3b90cee236231dc8f5160e11ac3cc8af0899f133c31d8ede9443372c4154a0dacae36724a2c829128a04e2505c707160d28260268e910c1127f66e58f1a91ab23fc46a85ba88f311e427585430ae2377a4f6c4992ca5162629b858893b712742e24975817a5cfa023c2df1eaa5244a9580e509c2011c0518a0b0bcd221644291411042) (q (ReplayFast.packedGroup 6 0x2a41fc898506da00c48cd878d0d2e1c740ed88c31f8e267a018c025004e2224054811d021e127c0be84351d7e00c208ec025094e206c226410f804a009c4448887086e4eea054c025004e222440b816d093d0096012802712361f2c0138025021e009408e862d004e3434410881f0152061a012c51f004900c601383f902fa3474219802d08b5009601386f3004a00c41ca83730c42009c48d862d1e5e236c05483ef0386009400e8b8f143e20841c7835f05a60bec84486bc8063009c01286f301522e3c0188a1f103e0ba453a8b01160e296c1fe816d15464f7457f8f1b19a22b621fec3fd05d202a40138a1f10621bcc437945687fb009c5c7881f0c5a246c0548a112902126a174c0a9004e287c4188b8f1042009448d862d1e5e1bcc17483fd1b1a05b405285bb24b212ac5f28a7914d61b1c382931b2f9228421fec2e90152009c4d28025123618b479786f307fa29c453c96d71f6e29aa1fec0a9004e287c41883fc82db009c5c7862d123605b45ea88b3032a2e34344802d0fde31ca1fec027143e246c3168f2f07fa29443198ab287fb009c50f862d05a60ff45ea81950ef217fc5e243fd8386009c316891b1fc6230a174c0a9004e287c4188b8f103e00c4012891b0c5a3cbc3798a9714ce40b45418a4d07fa2a0492c82e9084244bc5448f1b19a22a1a1fec027143e29340548a6710620ff43198a8887fb02a45338715004e2e3c410862d0b7612ac6c5816d8c5a009c5c788210b7636344b88a1f1236230c79283fd0c6a2f1c0b1889f08f605b4329937f191118ce2f98bc48a235bdc246449b8e0a4c6c5088ebf0b26463a23bcb4d23220bea235c881189d0ba639e8a9684974c6c42f417d804e0db44c283f9123202a41478489059228ba054c027015205f424f849b089905f6013817d0f16092a0bec0a9004e05f4174847708d600c45784477804e239c9a7804308ed11ae174802711ce05f401883e980961bcc59d88d885d305f432788172c2e394423589a50a3e02a457883e926a6165c070881c82fb3be4174802711ce2314319804308ee012c05485ff02fa1a2c5738a8917762b5223bc02712320fe4ae48bed20a611dc5f7818f17aa14444cd468b934a18f42cb961726a6009c47380a9118a0ba431985ff0de6496440e92d10d1e575a319c027123218ca327c02706ea0b2c3949741004e24643278b550f26568c45d464f804e24647f943e9804e0dd41f4842b19a90ba6013837502fa0b2c0548b8f004a207c411888b10a2239c3168a1f2dde25c428f86f3163e0ba45748adb14ba0d8c228451f804e0fe428f42e985d25bbc46281e30482079c79194d30f3e531c44d84508c67065c43a8b3e82fb009c01283bb10f602a41d88919171e207c446888b11b618f40be83b9084218cc1c587291a9a012c3458beb137918ce05483b1111618f444688db004e00940dc83ba82fb009c5c78823103e0094428817c868b0e3c2ff8b5c8153206c054824b804e246439a8d030f1a479c4d586328153193c013891911ce02a431690ab0b4225c42dd824b068a2e340b1424baeea594a054c027032e092c1c680a89037206c013489b91362a42319c027059624643199695223e0abc2c88b551ec63c920bec02702fa0eea48bc18f086a123a327c729004e2464473862d0b42193c9bb85911e4923d6236848c91bb079c493419186ea12840218d1481730e0c0c880b90231235e25e812a9183216c80691fa91370d8c52f488585de536a1d4c5a90cc20ea2441c5a114410ea61d4860902660022436c5a90c0a182404394d8828720ac2758142868b009c1ba891b005a10cc4d18cb920463cf41a288271052178c7d848318a921d4a363c68f1bb21b1c35a480ba6a20d8c5328197272a211a3f3c63d15a91f56be98fc88d8f1dac7e7411d804e3434410811d0d8e5f023e5cc79004d034e494894d1476034c7b847ada1ee552c4dd92c88ee319645cf8bdd273d1cbe16f836f00e11bfe3d792ae874f079c957427385ce0e9a09bc8f526462ae45478273170e0a4409b46f995ce52c44e346738c9a1f3a31dc6a1110516561a187f11f5a4dc406d860e8b0b1944b14457f944e29922bccee704e515ce9548a8c8a8304cc32886088a1b2a94574897d157113ce1a88aac89770d347c0449d8a82181a0a9c3bd06b60fc41c7815307dd100e3f881531f590fce2d4864b0bc90f3635289e4879316a45a142f189ca5a6401684d885b7139426c88330e5e195c01692c124665a641778f4901ca0aa48d783c884b300f41a88e6e82e340cc00441098ca20022060c26300c9024606087ac80a716c437c4027ac2e02440b88887004e23bc442862d00a656cc92a81090b8a5aa4201859302a21a220b8c02711de221477c859309e618b42bc90871b1a1a2405d810120222f5472d8bab0a1a200a048c17111ba02420b8c091110e009c477888504b218b492a8171089a205c590804b07721bfc24e4171804e221c47793bb02e20b6a12cc885004e0244178835d110e23bc92a8259102e3be459086ff0bfe2df49ae968284b30244443802711de495444282f106ba4eec0b88b2111361bfc50885ff174105c69f287cb1a710246013886d0c5a09643c69309267202441dd8595077215cc1f94091804e18b43c6817126724c2444283cd0122120406a857315961c3422884bb1589) (ReplayFast.packedGroup 6 0x177c01e8d31016e1b3c8158f6924b2352c44a86190b461814848934a8d9f009400684af178502de39481c90b2602dc7b48d4b02e718642d18681211a1824303881f112a593c72585ba816f1ca42c993170c32168c103902b016e05cc3678ebf239623547e446cf8ca2510c3404173804a081c98c87290b264c5c05b902b103e2f442dd8ebf1c9605ca26fc025095e02ac38a84df004a07243678a631b5e2bba1d6d02b0e52164c98b85a30c32150475f88990a4a04d41d645419132150238ac025001a06fc05585df0e2a2c14564876916890f5e20b83d68ed3009458280f9112a1dac53a82a31422562a38ac1bf01561c52391c6190b46226455a41018202041a38ac0250bbe12bc40e871f1f021c54444471f8ed603e444a82a30d5b284408d42a38d3e1ebc3b087270b2610d43fe82a324e5127644c87af0e4623cc8e3808f0212014a0dfc0ab037e1ab406b87290b461864491849d004a18644438ad9095e336457346ad837e02ac35646cf8e523c6c6da84e5176e27544bc86608d6314f43b446ad804a1ab430c85a3095e1ca406b892310661ac424ec64b0f0a1f1496082e901b219fc87b859109391ac642f885c8d5b009430c84af110e137a271c0251556288c7bb831e837f02ac0df43e98cfe430c34184eb0b2206542638c710b8906fe0128619095e1acc0c0ca111f0102ae2ef81bf01562c1c0c083e90b421f1405443e9804a2b2401e84af15ce18f442e886f07d2118e2f78ad887d30094582820b2f262a8a0c0c1bf01562c1c0128729095e060457386af25820bc456c885d0bea296c3d8974301b20bd6263817b0d9d060601284af0302336456c4181804a2c14045981b14b502ae012800d037e177c055823503021c7c5694181804a12bc0c08af105e20b5e4ef8ae2830300940068b1b046a03e404c84af07d251fc44340ab804a003443a84af1f021c4c3ea81bf0bbe02ac2d082f10f8a060456140ab804a21d42578f810e2621743ea81bf0bbe00f40558ad5158617fc2cb863d05ae570c8f68ab1081e105c3aa837b1e510b5e07c86ad205621143aa40ab804a003443a84af10ba3e0438287d5037e177c2c984e3168a009400687d50bbe12bc7c0870510ea06fc42e84e307b21dac07c87770eea1ac459a82b311c6118c5f08b4b05ea24e416b80f7015521d63ea81bf004a12bc42e8f810e261c140068025095e0b2c491883310be168417887850f8a229cbbc83cb08da12340c78ebf22fa002476c916f04a61e6a42fc00d1246229445386110796221c59f85fe8f8b1ca496087af1fe21f1429293b9005a49fc2f348338e52217a3eac025037e12bc3ea8ad11f0221743898ae1004a00341788aef0c7a17cc531820b19c11f5601281bf095e3e0442e871315c21e0e0458a630be62bbc178c7290b264c5c419888b05e118fe78d87d5176d137e4ef8ae0837f00942ef84df160a2c1c0df863f16f62b2231fc78d1422009458284af10e9152e4918197281e27120dfc025160a26e4257876b01f21d1c3c6870514221f2c2c98ac9037e1e0c2a5863e837f009459a8ac914ea12bc13781bf059a36948e38ab68f070034471804e89bf137c4558a7e89bf00942ef84af09be1e0c3c68715142221d4444cb7b14d921d693d86b2902f248ca90802c8f07009450c44df804a177c257876b102e207407c869f1f021c1438a8a110d5a1ebc8af8a710b2e211453486fd1fe2083426f8dc714961e4c0588783140a171240ec025095e1d647c04817804a12bc7c0876b14221f2e49187270d66164c82292de8bbf207454685df0f1a1c4c5438025152a05b454487cb0393164c2d18729007e072429184bf2ac51d2632887488bbf009440b8a8d095e21d47c08713150e00345428a81152e177c4844875804a207454b8a8d152a12bc43a8f810e262a1c4448e3a91172edc93f8ebe91131844443c7790ee6270a440c58b10f7065408e4875804a20743948a9510bf1dac07c87af12a5207654688ab14cd206e05885c4902f2a343c687150e26299c5438025152a07ec1058a890f97371c52647938b261c9c5bc40d781ae009a3c6c02502b11e2e4918377032e4e14521902500111ace393802b2902010475f89511d52183e1618008886b164c39387f8847f003435940ad87660eea013c375004d022e06b808b0159035e1ba80d6804f009c02182070c1e10d49e7422f9ec208fa06bc22f0d42035a39ec923032e42a49c288471e891bce3a0868e8d8f0f045ba8d191d6d080e16589c312460dd448b8241040607fc915802d0b5a4a9235ec08b1dd11a3e491842b1dd2270c16583751a1e23f448b893724551a2e1698ace8c9f003440e408b85960e3404543df87be07148824635801a4a22319c58b166d18b601284af28ad147e38389e288b723dc5a243fd814e0b4c5b58ab6823f04b4635811e87f316a4325859322721a04304892321190f262c991390d122d8c0164333804a0ee41db90fb07790bae48587b7035e1c9c2c9807f10021fe45cf8281180219fa174c64b0b52179a105c37b05d5061e620872706663afc105417d80620fba0b6c64b079104761f388f4821f225449187af0d3e1c9c2c98ea923163ce4161805f128606548318a43021102a6012800d15920604582403192460b2c1ba89170c1d009e16587291a2d00360068025804a009c48c8889023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c0128495046a2b840558b0d11de2a540128a2714c634dc59f974315560f2c20782d109c72924061851726f113560128235059612bc1ba8d370936090404381b713324b3c5cc449b9bbe00b45b19394892b00940558b0d15de4d74212c0250be617bc53186bd15c10a2e0128b1301562c6ca52840d088623bc5868707152a03642578a610992126c1f98425051606fa212c03d0e0e28e40f38425099212540128707007a21a457085931dd214643b5849d89563f2a24ac0250b8e00f43838a390d1a2724498896f092a2b8451384cd14c634dc59f87b12e862aac1e59335081e28dc55f808d1bb1109600680250c862344207842508522afc55582e71a1d125627c8ee9092a362a24dc025099202ac586868d0e0e12bca4b85931dd217b428c440d804a02ac58683c98e0e056211ac9230792360c774422b93865204aef40d9804a02ac98d822b081a08d406c88ef088623c45878a7f0d1a4d7424d8af10d5e12742258f4515c6289c53290a9155a27e427f8dba893b1e74aef91431bc22ab224dc5ef0be62b8c53285932b1a00ac96f878121be1e74aef914302f61cdc556443d86520f0649195df0ff21fec2c5860e846b08d4115414b804a225c1738de12542577c0049033087a09841e089891eaa3c9c0a582e90a7e591a225c923089511de31c9138881b08ac0558235029a23c458a897f14fd0536012814c846b02ac98d89e3152d08ae01280ab26362a545868a7d16361a3406c88ef088608ac23b8abf046a4d7416b8ae1081a2aac97284fb22350b5e1e492df0c561e0416482d72dee4444aef4235804a23bc586868d14fa2bbc9ae823515560b443b24477804a29f434a935d155608d457786af1bc2577c206844b8792360c16b440d804a3d1457090a92d6d0b5e2c98c8b079108d601285ef0be62b845318161ab1a00ac39b92df28221e0416481608457009406c844311de53e4055802516262c6c5868a7d263612bc9ee8aab045629842648d990082298c6688ae10a3612ac512422b804a00345898b1b161a4f7455594a5007a2bbc530935d292e17cc2e48a6311a2103c39b40d9804a0534055c025095e02ac47780d9160a2a3447888f7160e2b2464390811e020bd4114881f093629d456c8ba119a217bc52d8ae70046195467a40d9804a036405584af035e110c3d7822b0e52270c11a898311e21f14570879915dd08ae01280d9015606bc22188ef045208ac4788a9714fe2b8c7648ac108962bc43578785178a17d42068a64845702ac06c81af004a29f447784af08862c6c1148ae11e8a08ac2d0878505ae2afc6688a63081b1ec423b42d7804a2f142fa8a63032e1ec46c08aab0f0a16844e280750f5e249c5a681e7018624bc17481112f8614fc0588c6b04be1d8a115c02515c2112c57740d981b202ac47782d711ee08ac1d7c7b716d61bdc394821702720bd406a8c0511ca275c72b8b9f0cb6396426a931c85eb1ca43db8c8721020b2c40f8801226e3bfa115c0ab05ae23dc06c80a711de2dac1159691155d08ae5b59081045228445d082f5075e19543c2822a875f29c47648ab285eb17bc5378ec915610b5e06c82f5004a02ac477803d095e2dac37b8729042e12742e382d72c6210345688e6d1c3a079ca6291bb05d60ebc41e440d96d64964394848709c6079c15e42f5804a036405380ab095e1d640128a7d11de2dac55f956b004a1edc1148ae108a22bbc3c292ab0465036601280ab11de110c20688f1152e152c16580d90e26174c57140d98a961ca458a876d0c522b8c5d085ef0bea2bc453292c1032e309406c87b105e918a617885e18e562bc22a5cb1514fe1d5c1d94477a66a152a206c0250156110c01e8b1b2d7611dc06b8aab081a1c4c42a8ae105e2221c0458aef0c323834531440d804a02ac22180d7152a23bc2068ba10bc22b842fa8a63032e0e343fa8c248bc300943c1440d804a0b2c39489531dd210343dd8ae113062e842f785f515de27145314477804a2c6c54a80ab088623bc25794f90eb211dc35b42298e4e164c35987cb25be0a1c14088011d7e063c1144477804a29f43b587cb15c23d145d08cd10bde298c57786af032e1ec43c290a9138a2aac161862905a211dc55f40ab8bc202ac0538025095e30ac7c0870505d6284456c89830bde17d45738a5b0caa0362354c6551b69178601284af015617847c087130d5206bc5b580f9001a5de445384871a611aa6055878d14221edc485859306aa01fc64390810e9e207c98945e189be02aa2efc7b7121a52b226fc025095e3e0438982eb15c11276012890b0f6e2bbc1d6d25504661e145f4881f24ba586216bc02512161ca43db87fb086a1fe41608ae10b16601c3898451001205dc5f48aee839300944558a7c837f00b46ef40b78c7a3caa055c025016e2c1c25782d7004a02ac05b8b1b02da2bc40df81c90bc106fe01280ab0c3202dc5838b1b0bbe29fc3598ad30e3e571a05bc0ab037e1c5424e8025160a00f425780b715b2217439485ef0bea2b9c52d87bf05d102de1d680b6893b1c540df80ab09be1ca42d185df0c321b3c44c85411d7e0eb4354869f093a1f14635836184460d82354c025095e03e442e86a90c961c8a354c00d168a143e3548ac2875b168c30c85411d7e1ca40e4859302e61934004820505825a6467f83ad0732092428791c48d9f) (ReplayFast.packedGroup 6 0x12be01284ae8e3f0094a604483804a120a38ac0252a191be601294288dcb0094a8346cf804a35b2229c02508a51b1e01287588887009422146b3804a39b2332c00d21c919760068b448cb700948944637801a30ba319c00d204118a600689ea8c3b003446545f7801a23322f6c0251625178600688d08b93009455543b7804a0eda2bcc02515a114ee0128a9489f7009453144e3804a2c3224ac0251635116e0128ae0884b0094577440b804a102a202c025080910260128408881b00943cd43fd804a2c121e9c00d11490d3e006874c844b00344534159801a22b206cc02514f902ae0128abe8153168444a8225023e11b432e80d880531ddc8024019804a003400c8a8d160a00a40d780f90152116c56440a9804a003400c8029035e02ac72883fd038200f425780a91ca62b9a054c0ab005206bc728801915fe2a3401e85a1053219545f48cf50bca030c26480a90f3a1ef437189c5209e121c98d40a9a75a4df42078a49154500a60128019151a2c1458388f102b202a4012800d003200a45738159160a2c1c47880ab15fe00f425789e313e62174b57886f0b26147401f8359099201dc2ba856f02fe18f42cb83d30bb622dc06197c282ff168c30c88950c0903de0588fc88053009400c8b0502b22c1c4788a8d0152009400685a10b8e0064582815928fa2b2458388f101562bfc546803d095e278c42e834f047e5abc42b8029147e25cc2fb80f702962a8c20b90750dba2e1a07bc02515922c1455b94ef05a644f407b8c74805300342d085c70c32192c44a80290c12047ca774159804a00645828b0711e202ac0bf81590df2009400c8b0701562bfc58289e326365abc1eccee91b0608aa0acc025124600645828b0711e202ac57f815929622c044f1870526365abc4e18ee90d7a164cb8691290a4e472471f840f0c72174489c90f92a3e18ac028827b07931b1c1df90f71d710566055801915fe056498d82352d5d0a3627f85a11bc2577c047828c854b248c2e4428d92460b5c27f85a11bc226d41e082a5065105fe0128019160a2c1c47880ab15fe09dc573817f26365abc35e8dc714b50a2e44c85a3023e0894372804c84ef186449183f30c961a0c33f90c3227206542c58c8909e229042e24225912e044c08f933516ea0f0c12d82ef00be14f430f804c82b3009400c815882ff00940accb05160e23c40ac4137804a0f22089c8990c361dfc33240d98a760a3200cc0250156036405381370e0e00f425781af1216006408980f902fe089432a92551bbe13246338f810f3a23dc9d680d5045b2f742c58668844b1a34383935d1f0223dc562850f0be6164c3a086b514a60d642558ec282ff06bc0a688f70c6e25fc5364113804a006406c890b0156029c09b8707007a2b44089817f0caa16845f492550e86377c0618823157e13246ab86bf1556079c6f08745010609da0bfc02512162bbc9ae85ef0be62b8453185930e8200fca4588b50449044e0128a7d15a2029c67c8b6b157d006601280d9121606bc05580a7026e1c1c01e8f01003205fc165822d0caa377c26486bf18ce079c3ce93ad2b062cdc89495cf06f21e6c2c58811022611c4120422d82fe121c09b935d0bfe065c1c6974313a22cdc5cf858b252105fe01281af01f23c0448581370e0e00f4257817f0caa377c2648c670f3a4eb4ac18b3706f2162c94f855b065220020bfd58116d600f40e085970d1a1c1cbf2800d0d1a393200cc02501b2242c05580a7026e00642438ae126ba289c2128a6315de065cba186550c661a1a00cc02501b206bc58984570156029c09b8707118a00f42578a7d29f24d74b6c88f91322264c499895900322bbc32a8ddf0992383cb638aab0f3a4df200cc02508ae17bc2f98ae10032298c116802b04de4b7a09bc025001a2c340d780f9026e2b2c3fb8b44826f11bc09b84872e862b6cb7788e114b904de01281af16122c344bf8a7681b30094257840d08863a9c06c410dabbe0a9206cc025081a110c14580d9015612bc5478b0f15963e0442e87052dde164c09b861907b2192c340817f18ea4c8cabf8899021a0fe21ecc6190b262b2c43583590c9a1874340957f02fe31d209bc025001a02ac2068443095e0a2c5878f812dde1c1401e8acb151e0f6411f885d01b212542d0908b0e8e04dc0a58aa52afe0b442bc4495804a164c587844315d221ac31e803f06b21f242c08fa30c5e4dd2206c5e1152e103424a80d912464d7427d8af1046a2b8c5138a651a6e2cfcba184f9155a49641e5840f09c51786206870713c60a2a2e9c3752822358c24445c9a8b2305c2c88261266a3232206c49501b20a2c0558b0f11e2009405584af1f02103411a96ee89ff31ac317819507ce205c9594495804a13fc055828b092a23c45878707152e394406c8923007a12bc2e48ae3144e299469b8b3f2e8613e455683cb081e2b0452480c309a24de22e4c5170a9712aca0a44f9924613e20dfc2e7134606fa28bc593138635ac28c44ff81560a2c24a88f1161e1c1c58a85e1152d13ee2f985ef14ca1af457144f9967e1ec499a44f7804a164c4e18ee90d7a14642e285772252290427b4495804a12bc7538025001a02ac5848b0f01b20b2c491828b007a12bc7c087052dde3aa43ce88cb0c7249b489c440d804a02ac2578f8110ba5bbc35e886a8517009406c840d0886)) (q (ReplayFast.packedGroup 6 0xdd414f81a882fb00e400c83b10b2e0dcc34683950f36236a064c01b059623bc06484ff01e211b415295df226611fc84240f180f21ecc60b40c98032006c11a83b505960e2c46c803911de0e541b983b7078e12bc46d83d502fa0ee4062838f0f620e346c8974305aa062c83f805101e1031649381f50d1a276416980c9018a28ec25686b51dca00a216ac01911b60edc1ca83b9169a030c1ea823505960e2c1b981970f620e3486197431366062c3298c6b01e105f600c85a106e60e2c346849b1bc21324aef86e70153079c26a403991de00641ca8373076e00e41dd80a90766019600c8065076218642d1839505961ca406b8887077204fc46d85411d7e45f476c8801081a162c13d846d22de002209fc2d10e520b2c210831f064244bc0f380c3071e0af43d88d9125364de2054c019007200741ca837307160b5401c80190006019430c80a881df1f0c1da40eb9132019430c877922723ba427b81950c9a12d425f805f08da2212054c01907160ec4310801d06e612bc35a8b41095613dc1da406587d209da01cc6190b4623bc00c839506e60edc44a80a9051a043c1d888db00720e2c45387af0d3e006439480d71e720ee48bf80ea807300641ca88db076223bc1b9868d00ca364c1f7822b00720ed43c084d3226a1b9c46381e700ae0ee45dc80eb871e0e34077974280cb00641b983b7072a236c3b588a7007300641b9868d072a0ec426b82d311de0f1c165822b076a134c89a86e70f3a232446381e728b215f402b83b9169a2ee406780c3071e12b467780390a05015e165837528225f9c120833f0912245c07593068037006446c80650762015c00c839506e60edc1dd84af027e18f44e3879d0006006c0be88da827f248c00c839506e60edc1dd801d0b46186409f888d11b6150475f817d82fa0eca0f0c42b1b3d05f64918019072a13e4165872901ae52b41c78ed9077210346eb933504f6103c8b781e0827f0eec1c587c31c7e11dc1da40578032019402b88d8821f2254318405780320ec41ca8373095e248c09f869f0f5e043c31e80570036236c44b887925be05141f782291e8a070c88283cb02fa0ee416881c31b0a0bec25580a50b8905f61da892308560b9c3be884f071e33f401d8cdb068105163d7892305961ca4a568801110231aa00dc395076e02048f683b9003605f202bc7af0d3e248c1b983b70ed620cc3e583ef03863b2446d8897238e1d7c60b90bb05661ebc80f8056821f00641ca8373076e043c14688db07aa051488281b703860fbc39480d70e5a0af20a2c373076e20cc453413f80320e541db84af028a222c46d828d027e184c1e9413f80320dcc1ca838b028a04fc16acd9307dd04fe00c83b106e60e54491838b028a222c46d828d0c7a0edc1ef83c709f20b2c232838f18d604fc0ca83e7114612441ba83b8851b1864145414580320dcc1c5868d07620e541db84af0ed61ddc3ba81450c7a165c14684650c9e0fbc0e183b7078e0b441dc842b08fe108c16a8857127111fe49192df05920f94288446580320ec42cb84f91dd22c741c7442389260f8434883b487c3248c89c85930ef252040158f6f032a577c0208f5124c90a3631e83b7078e236c2328d790c2a306c3d48422828b00641b983b7072a186414588db07aa1dd43bb84af0eb20e5446d83c7028a185a032c01911b2019400c839506e60edc1dd801d0c420a341d9801907d20e541e38373076e0f7c25782f1076a01ec1f0866487d3248c30c864b02da0fcc1f482e8851b0eecae8838a80cb006446c847f0b4200641ca89230152222c46d84ff051a1e143e2869f0f5e0192146c4af06e6222c46d83b707be0e2c14683b907a6236c1db83c70c22184c30a863511460e3a31ac9230f62430c99a881688ff168400c839506e60edc3b58923015218d43c287c50d3e1ebc1f78ec911b601968e383a500c621e40168c1700ca4b7c23f86828c6b00641db837301521dd43bb876b072a18d4232828d0772248c16b838b06e60edc1e384af10ae0a6c1e5881711460e3c27c90c31a4a0ca41648ae4914724d400682d10d1a22b2232c465076d18d61b9838b0d1a0edc3ba8777078e228c30a8029126a18d446d828d07720b440068fa107de13e41c788ad81921f544a046358d1a1f5431a84231476190c66340a99246168430c864b0152225434186091ce6179a455c8db114f3b241f745af8b2e193a233c3b708ce16ba452d02b1123007432e43b387660fba446c39511173df41db48899c621b7449348758ba20ee2258c2e72a72268cb04407b89621adc35a8939037a12b42ce82d50c9d019644b869f109e01ec3818891125e4ee423680648e5b23741dc400d801a1cb242fc00d1ce908260068afa804b00941044121801a0482078c00d01e106a600681a88d830094360418b804a062a42bc00d11c51836012860c8ea300943a84005804a001242ac0251c3906ee00681ba853f003414f4221804a088210ec025043921060068e4c907b0094653481d804a27a214ec00d05391fde0068f088feb0094a4b47d5801a21023e4c02525e11efe0068da28f3700345974799804a2f32301c0250c05180601286008f070094920476d801a28a23b4c0252de11d960128a228eb300346d5474f804a1fda3a6c0252a39154e01285528e8b0094a92472b804a5012391c0252949) (q (ReplayFast.packedGroup 6 0x3acb86865b0c3a47244e38639081e0ec414f90f90c560a920a5cee90ed60edc115812f8c220f4a056c01900360dcc1c58709076a1c2c1f7870511b20e541db84af015a236c067851504420edc28a83bd072a23641f780ad11b6070c0f181c5025e1972067c2e70d1d02b62c983b707aa00e41de892313863ba41ba879d0c3a17dc31c840f11fa19fa00dc01b088600641db8515077a23641ca8373078e12bc05686d9019e0ee42a6833305a241d404483ef221a1ca40de808d021a007431086b5108a125c33e410d844e41d2067c0ad00320edc1b9839511b2006c1de8515088600e446d80cf07de19743b5801d0d3e1ebc44b875f10f20a8c84892df0b8a02946ba40cf8032006c1db8395077a110c45280ac808b0b9c2d0878504e637842b3804500121cc489b839e815b006400d83bd11b20e541b983b7078e0e2c34680ad076204341dc854d05a22ebc2cc84d7019d043600c88d90036110c1e383b706e60e541de8515007205c405683b10716236c257814b0c7a197414d86150219078e1db8611053504be2c9814b05ce225c3b581e300ee10fc527883d0b8a12d425f853f21fe04e409780a283c71d042c9876b2bbe023c3fe82c70b95043601488ec81ef0dec173889701ee10fc06d818d1f8a4f0c3c1817500c61f7c34040f7912e577c086808f001203dc3af81e321224e0a07bc6a501ed078e44b8879120d07162c98741007e0d642c08fa326e9051e1d8814b11b218f42218147112e4b7c3158601058e1e0412d879d0ffe1d8c3b0858b02a31a9429f41478762052c2cb863d05ce0e2c1db81c5071e2c7444b859322021a240a3815124c60f0a0e2c897038a08dc086800903c6162c88a8c6a846f0b9c21f80db031a4f0c34181750f05078e44b95df0012023c2c586890ffe19fc3fc8193046e15c41e68e84838b164c28e91390aea0d620a5c5a30c32052a0b8c019076e0ef41ca81c506e5052e2a0811f021e05c2056c01907160edc1b9839511b2006c1de8515088600e446d85a1015a197400e8897029638cc4c4904a838b2e0c1dd41c38b423784aef810d005a52cc0048ddf0ade2e2a0b4c5a10c32226432583f31fba18141fc8086815b110c1de88d9076e0f1c1dc854d06660b440069075175e44340f981c5015a16744b482b7234502b630c86e080f73bfc81e403985a6105466391a30bee443411f85650522070c0e28f3a8037006446c839506e6006c477803900f603241d881e311b602b41dc816904523d1415881970f620aa499a805905920aec246911108da3afc2c58c1710021dac635862109090ac61d885970c7a0d12154d2df032e1ec499a805f2f86339c61b416985a2236c1b983b7095e20cc0a284f9077618841c7912f0d6e232421481c5037a0d3c0b48529170902b600c88d9003623bc03d81e311b60e54018842b07de02b43d78ea3027238aa056c373015a0eda121c42b032e1ec41bb964883c7006406483b1072a0dcc1db81e30772229c045c019072a45fc1c7808b027d078e00c83b7072a0dcc01888a6819300641ca8373076e032446d80d307de02b42d0878503c611b43d784ff0d0a11fc8e3802d053d078e2368de11d7e002439882c320c2083c15884eb12c6097407240d38f0a11b42d0872901ae0bc427c92c101a60a7c2f3862b0c5e131c63885c081a71ca4165802d05aa33fa064c019072a0dcc1db88a7018b00642d0872901ae0bc41dc8b4d124e030c0f385e7057a00b4a428d092c6101ee00c839506e60edc06483bb0766006446c80c900060eec00e83730716006c01c8395095e01ec1d8863d0b2e031446d80d309f20ee41c782e7231a1bcc1da40c580320ec42cb837307161a343cd839480f7006446c80c900060eec00e837307161a3400d803911de0e541db83c7095e031446d84f9071e06fc1dc82d103c64b7c315862f04de090c1da8ee500f5090e165859313863ba43a0970d10220a94207846d228e194c0f3847104850a9613d83e52e4a19c41e441e3a1de11b487784f903ea00640df85a105960eec1b983b7053e00b432b82d50d120a940ca81e30552413c1fd42a98552274c20642a984f6536c15483be85ab1644b3542a589f206fc14f802d0d12084c15682a502410aa600882ee854b0b2c23d8241036e35ba14fd0ef0d0619fc0ca818f0b22002499a805f04a60f220dfc1bf085612c427385d083eb13e42d082cb13863ba43a09139126e00b423682a90242078e1bc933482430efc82e8d8c81a71a3435b85e1069e07140de84290e9605a2062c01906e61a3425780c51ee6145a062c019076e0e5485384c91a9e079c16985c706e60f1c25783b510d213340d483b90842031475e81b90242190c06941a9859634dc1ba80431bbe090401686530866417c2e981e282fb44e42c989c30e8218e4016852703720abc43a40c980320dcc1c588d9003600e41db88ef072a03241f7817d1d92236c44b81a9077210ac17381f503164ecc23f41f5876e0fbc76488db1e8a1df452241a98d1a3e844508e4e8317164c3bc9481005644e40ca80410bf215d46358f4f07c105f6477817d11b613fc16b83290782063c32b842f08fe1a0a0bec5a107de0dcc1c583b707aa0d1c6c983b90ed63784aef83c108960ca2064c0190716236400d803911de0edc16580c9076218f40be846518d606541f38491091a) (ReplayFast.packedGroup 6 0x186449190b50d2e0cdc0ca8a430e421a5c19b871d226e002409386072cb2088c4df8e0a84e718642d1872112461c740cb90c32c96169cbcc8a430ca23ffc27781a32ae9094e47882370032114c39086f1047f18642d189230e3a430cb25865122f908de00c871d1246089a115d2751ba60ba2113c64b0c32430c6c692c105d21a0caa5819523f1088638e89130ef657544d38ffe84270b9c44c86990ef6047c33581f30ace00241498ec1128616c42a041fb85a251920fac3d7154907ce3da9168837b164c1ac417d89f6289c22d416992461cd4165891701d505162298e228037006c341411d8a762a3c080ca87010f1c344f140378032114c01b8443010e0edc28a811d02020074112411d876e0ef41ca86190b46236c1698ff72279021e01b844300322a7c2298145037a021c082410d8e1e1c3453741018c32168c2a086990ef6577c4799216810f226430c8a9f0b4605a46c6864b02fa0434302811d02ae021cb5881010bd506f630c85a308862a7c0a786f102fb226430c81690c9621b20a2c0370886006454f8453028a041430c8019153e168c22986f1029f592c57a9798828b00dc221861900322a7c2d184531b1a192c0528335021a047457a968f08a6120c6988133a4b20be208ecc85029e4aca086c6190b4e192c6c685a32f32552c75c886c806f186400c8a9f0b4609dc491811d028a236c46c838b076a0ec4269810d07de1c4485383bb0ef62254087813321865e643288036826722543bd869907de2a7c1da86190b460e3c2ff8e650956170c36a905d141e1614304410d92461864086813307720eec0dc917f0c72430c1c74145803209dc54f8453028a138c22d890f0849051600c8277153e114c0a288f102e32c3c571890f15e1047630c828b023a05c20a2c27700322a7c2298145020905c654f8f45124618642d188990a82052400482c308da05c49029799073615142444171924622640a486190b46150400482c310f61e2c21582e7124632140b88591098a084ca0f85c282e34cd402f82531239052630c85a30b1619348318605190a14b419741059f022174082876f0bde317a01bd5df006d051613b86190032168c229814510b90476165812512464cd45798c85032a290c08e41458e6a2a7c2ff81450b4e492cb2596b111d5051649185ff29e22cfa099c735024a18642d18699112a03ac3a48336821b0b2c39a81250c322a7c1ba810d032e0654432410d9246290ca08848e81d71dec1e040e5913204cc49680130aa1038e4898a0f1ff9035e229885c81930b9c2d088991c66481434d873915fa2b7a062caaf1572491c53540ad8e6a321419b82950291022e2d080e31e7e5802022c8891539006e3088758803300641ca8373003601145b588db00ca022c1de867500ca1edc48587290dee085c1d6844e8117242c1db82f5114d0196485844d0ab216849888de1049e10dc4094045803600641b98395076e127c26188d9094e01941de804511b610548d182b30cea16846f08ebf0f0a0024107892f03f61ca425085250086039412285e72c62111a032c01b0986129c24f81fb003223641b98923004e03ac064401b80320dcc1ca801b00ca0ef40458b6b11b619d45b588db0f6e0ef44858729042e0ee47378d5703ce030c8dd870117d2207c35089d705d613ba045c019076e019428a801b035e14bc1ca890b06e6114c1c58d9307de022c38480c50769022e00c801b035e18841ca868b1216070422980ad00320edc0328515003606bc2978621072a0dcc22986b51bb212ac052808b0b89034e48592550caa19a46ef8fdf13d903163a085931cb22e7c33f808b8c220562032c0190036242c1b98395076e01941c597ff05ea22aa032c4570032006c0d7852f0c420eec1ca868b121607044628373078e114c6c983ef090e00e403283b5077223ec384898b131e022c056c8db0e860822045c86925ce250420f8841063e07cc2ce40658032006c0d783950a5e188434581c108a6193c2338aa88073242c43f8437104610ec3de8bfa8037006c00c88d9072a0dcc1db80ad0db200e4477844301d6086c06b808b0772236c168814501a613e41dd806507620e3c066912f2312232421484270be22e1438d8529128225ea01cc0ad00361c1400c88d9072a0dcc1db80c5077a145401c88db021a05c41f78717076a224434f87af020621e410684b6821b0edc46c83bd07720434448417180320edc1ca80c5114a0ef2062c01906e60edc257892301d620cc06b83b90116236c0a284f901a601941c783b107a603343089189110e17fa045c01901ae0ee4491808b018a0ec2075c92307de08a438b83b4815b006c382801911b20e541b984af07161a34384870b076a0fbc05688ef0886270c77486bd071e05c41dc82d102fa236c1ec80eb2e1a196c0de820925be18ac15292a108d906f6165859303ea19fc49b85f882fb0e541688ee90ed6270c3ce83b707aa10842f0912f0c720ec489c82350c22370c1dd41719dd21dac4e182cb00320e541db84af06ea033c48b88db2bbe0f541dd81710c22370a0b8c019019e236c4e183750596245caef83bb02fa24dc0a5d22b00ad02b600c838b003623641ca80ad0772052c1de854d20ea1b742fb414b8032236400d838b015a0ee444488db06e61c241da870b07de12bc49189c31dd21af43ce814b0776)))) (q (q (ReplayFast.packedGroup 6 0x11b417784f10586042c244887b18e2024c1cd40458b8e248c39a84f90596044487785a7201e21ec278889e8037005c00c809100360edc1ca88d90716236c16983d5008a110c1de8ddb082a44343d5845d183609c454f8a3f0762259c15b81ab0abd011600d88db072a0b4c1c588d9012201d400b80191246063c01b83b5008a0ec431e859709a63c742ed85ff01862f1c07282cb136605b2022c2d30cae063c491838b11b201d42d08de1178e1a0c1dc862f25be1f74164816d07dd006e00c84530036110c0228087961e3e043868a9f15c5011600d844308a6011427180370291011608080870036110c048801700321aac2298e2313c600dc02281ab0ede143c386841518362b520d5c0770cae37840738472808b110c02281f51595011602289e28037024403b801908a6006c5878a97153e2b8c3868a2728ae29942f78af10d5e195c06e8de12c9617ac55684f1191213f4376401b803605020b8c18f1246144a0a0c53b02032a3c00c8a9f0201006e04880170032114c043818f124601d454f801b09c6116c58584250d5e195c5e38de10d06172431792df059205040b6cc850e6a0cdc34c969482831a5406c401b953e01dc4788e2313c6006c082876f0bfe5d0c386888928222a7200dc3d5031e248c32b801a81c3195c34340878156006454f80868123005c04883b7078e0e5446c88db05a60f540708443077a105483c88491bb644f48868c7508ba09c40a08565126a184c63240e18032005c1ca8a9f076a0b4c1c588d901c20ec431e859709a63c742ed81ab0bfe030c3178197190a039439a8af526f22bb405840e587de3d1408b83770fba0ee2070c45300320e541db83d501c21844072801d02b103963178c8525be248c34c95df21be162c336800904aa28146ef40e181ca0eda048c017006e038424a84e308b62c2c21284530032024401b80e10a7605b422188ef08b6138c08887351e8a1cd406c80ab092a049c854812d8d2a1722088d2df059218bc6428aed10063c4c33681b081c300dc22980e1025a2a5a070c037012200642298171161e0384571870d06fe046ca2b8a2715a623bc2f78a65032e2bc435792df2c960b2411b87351e8a29fc6c0975b155a030c73393db0222103c2dc94ab0da908de96f808b2d622bb44018f131fb619b464485ea82e300dc0b88090844f18bc5a9422395721c34558417191e218446328086808b1c3402240879572021c5584091802e114c01b809102e1068658f8a9682e305c40d0821389c61094585845a834323c40d08e230ede278c0d5850f20f21c343f341ab8bfe248c0d5858b0bf2430a0d0cab915662c2c5584091806e024408e8a9682675ae457140918122110c01b8453026605b62718149ad72116a099c091006e34c400b801908a63634052813301a316842dd84c50b4e363419a8653004a322429f80d0812300dc2298091152e14ec096ca8f048e2a1a048c4530122125456080e587aa13446c64091806e005c00c809109c6116c49185a11b1a16ec2d390ef1912131429f80d10bda0394093ca2709f503962d385a109c62be40a785c927ba0362048c03711e2248c00c85a11b1a16ec8778c8900120b0c04880e51efa32fc3b587050ff61e74157861d134218e463885ea81cb2ae45288a27156103463bd95df0ec6097ca7b40918b42592c0ab979920825ac201bca9f0031009e0558a5130362aca00bc019006e1a5c38e8027072a236400b8127029209dc09683b1077a0e3c3288d5b0772084c2d180e4802f009c1ca8019006e114c04886110c060edc46d83d50442005c0ac4091806e009c1db839511b6236404880d100321c8403b82d30e3a1a5c0b68443077a376c886879d036e258437d416d8ca2550a068c8db0b5237841748c8107710246013839511b6006401b871d08a6024406886110c3e32148be860281a300dc75f802711b2006438e869702da0e3c06883b924d2002400c871d0d2e162c660864d076245fc1dc86fd2df6088c37d820d0c0e13a40958cd303ba2d4a0b6c03704ee0062068c3a7124d024675f83b711b60f5446c871d0d2e1b643559059076238641dc842122fe2d34493838f01a20a2c22183bd0eda1b0431b81a10121009e00c803708a6009c093814908860a42096c2770b46186439080431d7e052409388990e3a1a5c113800924d20e6411580e302da22643048605025a588a115c2052c0d089e44c871d0d2e162c3268609216a04b4669805e82db0d8438e8697190a598c22341499246049c44c90b50b461864139814914664cd42a0846d1d7e002450e82c307361222093c71d0b52226430c96a10b75009e01b8019046e12540b68af1004e110c6e3827714c9009e11b816d15e22b0400c80370e3a114c110822714ca17cc3908ae319a229fc0138aad019a484c0f381270c7219447cc84c92ae9089e00c823f006d05b611b8019006e1c7434b845302da08ac5718a650bea21744778227088508de1298037046e110c00c8453052309dc3788721003109de85a85a30c32592c2df8fff2f3202ec8e04253806e006434b871d045616a4325825325820ba485a861921ee182430388952cb1094e2d48de104cd08ae2d4822a846f094c11b827701550a2e2c989232b1a00ac328861f12863afc7ba4277884a0064229872108b609cc27d8cd101b2009c8bf85c8824f) (ReplayFast.packedGroup 6 0x10fc03b839f08020cec7eb84bd006501de03b8721216a1c7434b833718c6081c0ae862f03120d040bc89be8137000400c801b0d2e01140408017117a1c74390813d1c560b9c2ff8443216a3afc00486fd2df65c242c5820d09d2334c7eb8c7d00be19bc09480b50ed6028c19683bf0796026a06dc495185a236204dc453013608941db409b88a65a9200bc01900361c840228001010217fc38e813d088642d434b801701360cdc6318a1b205618bc3dc860d295220ac2e18cfb059e02940db845305f621741ca409b8e3a038c306811081031c74390813d0d2e592c5768fff14e6545439f80b1031a4f0a000c01b003242d40228017124602040c780eb013600044ab842f266a0e4a000c019002e006c022808101361c8407585ff1462006400b801b008a0204075809b00021c842ff8453027e2172000c019002e006c0228081013603ac491872100020e5406d88d88003086c92c801b008a17fc36c845301ae02b447889cd152e2bc45718aad14ca2b04b1380cd083a0f5481f921309960674000409b831e01dc4918721216a1c7434b8031013629ec071860d041a444423a8fd70fae52a437d40eb831e248c39090b50e3a1a5c04382210c1a026c0478983167e53c419b408f80ea1c8438e8f45011e488453d408f8e3a1a5c5a9808f02f25f0a072d7ef1561026e38e8031022102064918019003642d4022871d0d2e005c075809b0216020499a8475190a18bc0ca940f01ca00243f7966520c50206085801900361c840228017013617fc38e80eb0c1a04440408a31027f496422980ad11e204865718a7f023b334453240ad892a1c540564081808a005c229885d11b2236c1d883b90c7a0202088c7210d2e04f45b8882b0cbe3f5a085c0190036011400b8ebf124642d438e869705960cdca5688010c5e06542c585f92565036e46d83b1027e0ee2056c8f1084a13ec89785c881373afc38e86970df6026c2ba85f88137065c49193ef1a4a023c2c5833d2955011600c801b002e011403140958b26139426c93a480c71c743748697216a1c842d092c100c601d432b8de1138a179c021839902ee05ac93f8b9301c6023c0af81a703a220ac96f89f500be18340aa8120811f1c7434b8fff044e4aca031c71d25821ba434b8ebf00125864b36913701c6018cae6860d011e02546428791016a27d204ac6970e3a597cb3191370dfa59747ff87fd03ba0a0c33c8120811f1c74374966d00c6573434b80092cc63afc2d0964b088e22c2031c71d0dd259b475f92c10b421a5c04a809b13ea36342f3866d19a5011600c801b006f248c38e86e90d2e42d42d080371d7e002413396190dfa0b0c89b965d2c960e6c3b440378b42248c38e8697031e195c34185e725be089c0bb94aa8037005c00c801b006e0e5446c838b008a110c1de809302160ef41db839511b20ec42cb8baf077218f43bd8a9f076a023c2b6843f05ce225c34c8443031a036c9e1878300c61e74300408f87622a7c1da88970d321dec0f980ad2bbe002496f808f0ebe04e429c88eb1e39042e44b869907160edc2d08e33077232ac37083ef0c5618bc19b409391220eda048c24d069d011600b8037008a0ec446c838b0036006454f83b50ada021e54f84f902da3d140fa40458032006c54f8923006e0e2c46c85a1024e15140a483bb00061a4c022862f25be04440d882c90e0a024c07286712a5a1b8a022c5a10a8a049c4918d8d21de16ec004846d098a0b0c085887b1362048201bc0170032114c0228087006e030c04881a08187084c24a40918886527c22180910ede2172048c44310ba17fc08280910886278c3868ad50c7a04740a0814f06f6030a08ec62b0c5e267419b8699298d030e09c92630c1502465658ac516162b0a044c7330b2606f428e803f06f615dc94996ad00be064c2c34087808a110c00c8453010e00dc08e80910b42378400c80370b8e01140a284e3159655fc55282d10112443419080a513c606dc061900f0e0a4f6c1134145806e01142218145021a278c2a94145812216846f08037008a110c00c808b028a05f2099c2e71bc2039c21f96e10b590246022844308a6024458780370265024601b811d006e024411b84e315b608fe8628a76846f024401b80450886114c0869454829316843bd88972bbe02b404789f524960eac05a40ad8d32577c43c4091806e01142218453015a2b6c0488a5d0bea2172056c037008a110c00b84530292024400c80ad028b04049ea8141953a105c83a89e30dba3c2a080ca53144e2b0a056c0d10c5618bc19b87392095024600c808b8e6a16840a7808b0c5618bc25e80ac808b00642298101008a2bc45878a9f121e2b8a022c01b024e040400c801b153e2c3c5718a970b420114048854525be0b24049857e8203050400d80170032114c01b8101042623c40a28957020907d60c7892304861ec428082a8828b005c01b81010426006c00c816d0bfe05120d8c125190a017c0eb8aba82db248c12184f9032e1ec47a293350552503c3c882c9100e0022080c01b0202049e32b818f12462f1c341980d2221040601b801b00320404271845b0b8e1abc022854501224b7c1648093024d040601b801b12460064022809120820442072c491091a10ac1cd40939246065c2c7940f091a002401691788123171c3578545124643bc2d3900f0012)) (q (ReplayFast.packedGroup 6 0xac01b861124bd00de4918160805f0014253800106c60bcc1ae801914ba2994000836305e60d7400c84fb14ae248c165804b068623c40178169024a226c3cf83912392295420787691dd100ce2158b3c805f00041b182f306ba006427d88f114ae248c2298a5b0e0e00bc3f586390c7a186489c402f8fd6326c30e401992460b2c000804b2e862cfc0cb94110b165cec344805128b100162538001009600141ca88d90032110c1de8153012500661ca800100960d0c491802f071e0d7c1f782cb122e00cc1ca80010686012c017838f06be0fbc491838b06e600641da8709006e0eec8538d4f0992079c0d440378002012c1a1802f072a0e3c1af83ef00320ed41c583730e120152002c00100960d0c0028923005e20c41658917006e2a3c0198a970a7623c40008343009600bc4188a8d00322c446a840198b2608d47748019040614642ae8285081900de0008343000a248c025802f10620b2c48b8037006700cc39a8a9f2c7626d201bc001000a012c491880b068600bc1b184fb11e2297441884a714b61a343838d51006e295403b889b1b9a101a03bc0010686012c002802f10620d8c52e8a5b0e0e015649182cb122e577c24d84c901521afa01bc2cb1246129c11a89c31dd24a8428b87cf055e15743b440058096100c1ae8004805f00bc39e403383fe599a00cc4dd09c250442e840018032000401980370f6e1a5c38e88712e12015422796fb1216249421b844906560cc41aa8dfd14b1015600c8077006f00cc03280008067000400c803700660ef402a87b70d2e1c74438970903ce02445b5872111b639bc1dc808b01a5024600c805500ef1c7434b80010f6e33041198d112c3101560198001035e0eec053868b0382114c1c586930412000401b8055121619545b5809b006e01da02ac001006600dc1de80a712162dac98888db077210448ff95f8806700dc000801900aa02443db86970e3a21c4b8481e70e4200cc06b80d30ec9035e000803700aa02440198b6b003221c40f3808b0d6500ce000890b0f6e006434b871d016a1c84b8480330bfe034cb4080d481a7242c3db80b51046085c492839f14b211246fe40b5980a539c472408b8f6e5c2438e869712164e24492835501032964b388bdc806700045b58405121606bc00c808101160e5c019408b953e1c744c1808a8123015400c845301221094271890f153e116a048c0370002029c00c8a9f012202d447b81010e9d02d602a8019153e02442ff80d6812300045b580b500322a7c02a8001121600dc0d78453080a024461688f70e9e02b6562890f1585024654f850f0eaa03943b780ad11ee022c41288290d5e04e412c8f8113fe2bd40e681e70db61b7456e876b012206d205ac019153e0154000890b006e06bc2298b6b0166101404580ad10ba23dc3a78ac51586043422840ad8a1e23dc082408bac96053c13692de80ab0004485803700321d0c02a808b0f6e21c411981e701fe1aca045c05509c600044858743035e17b432a803700322a7c92a80d31bbe116c2e48e2709921c34707904f0116036202ac001003201543db86970e3a21c466082331a22314a02ac00112161d0c32a803700aa01dc04dce27000219544858019153e49548278dde80ef000400c8a9f01a5015601b80010caa242c3a193111c4e00642d08a9f2c9649546ef808b00d60354382895e806f0004053801900ee00dc02a83b107721a2c04d8871162e079c0568323019a0e3a04dc1c10b2e0e2c043838f052e07ec1da848707dd021e1c581af0776026c1da920307de1cd4043405580ee0004486801900aa0bd458b9081190a0654056839b13a22e7c004858b0c5e418a056cc871042592a04dc197121a164c015958d2ff2014432c8b9f166e261a043c2cb2e860e342b58b3708dd015601b801908a62a7c02a809b00aa006454f803700ee00040538453010e4964056876f15b642bc53b40ad9e02592cbfc87b10ab64d240cb890d166e12341e594f100be52ac2ea93ad0cda3fe202ac019153e00dc03b84570002029c0e08453015a17fc5b59259016a2ba45528adb14ba165c06685d721e6015406580fd28ad02d62299259016a165c56a8a2714ad02d62ff94570e1a2b5454e86df14a902b616587351e022434b25822e806f006400082991dde243432a803719ea377c056904f0f7a20fc877846f0c5e3214ac140ad90ce397a03bc001035e2dac22b80a7038223142298077076e0f1c00e88db07aa08940ac861311f600e4047898d07de28f41c740778032000403b80ad0032000421b87b70d2e1c74438938f0e425becb849665041a5b92056c4530032000403b8039153e023c04dc5ff28ae043452e8adb19a229da047c437121a1ec42ad97e680ef10dc48682990b42208c50a8eef00c706ac12740018032000424f84c3094e099c073807700c60ba2027c747009d01de000849f094e00dc00c404591e202b200dc6e5002f306c2124001808a006400d87210002005c0478397006617fc221807680671c847a28032811f005c00084430032006c39090b5008a1c7434b8983066e18bc0a785ff00ef036c03b8395077a0e3c1d88d5b077101de22185ff08a65a9a019c033031a023a019d0b50e3a1a5c75f8db9032632145a9805f2d6209f4669813908d25e6200bc0010032011400d871d0d2e020400b82e70136) (q (ReplayFast.packedGroup 6 0x1bc29586d528220c342458489031e183a017c0011246186401780cf190a02ec8c181d30d3a1314799936905920a2412880d30b160024328927681a7248c86f86730cfd02ee00085a30c32033c05d8c85009e170c22c80d2809f000426284bd0d96013a069c0010c32168c36a85c3193a01bc2c885310d91033e00086190b4606541fb80bf02b6170c17188d681770004642919315da1a746d9402f800218642d18699112a3d6c087838509ea00ba058c0011a3a0db416f85a31f3618646428cc9098a460c2b088350b8502a600089e30e0a012c260809b014f000448f845910e5026e0868adb0e3229da049c5310c0d023e00085a122ce492c02e8cc907ea076c4918c8505921bb41448e771d9a41bc0d28459193a00b45a985b921de316c083405b9c2a0002027ce7700de41ba025c4af00b6110c027804a8117000444a85a30c3205fc29e94910b7d013e02d8443095e013c5878ea7160d013e000805b0886013c257808b13c64c6cb77885d10de07946ae408b80b6110c027851f13c64c6cb77800101162ba202dc00100b60ff42718707009e10942578303209a13ea02dc00100b623c45838b0f0e0e013c57884af06064134532405b8002013c02d8ae71b8e0c0c52d405b895e016c047804f012604dc28640938002013c2d1861923c204dc17b40918a120002047c0010f1a1e5c98d408b822a371c52e4089800222542d1861b0a6a23fc35d831280b73a9c587404f895e013c98d805b09c602ac24a80d9025a3e042218077924601da02dc001009e4c6c257805b11de110c478830314fe299403b8cd115c600045568b0f160e1a34181804114fe27e48a184c90f3a146c225854a80ef00042d091671bc201dca0884330ca643bca5981630c56073ca1e4077800234741b685a122ce0a3cc04805d06f2058c156802c80b70534027c0010b42459c02b804f09c6016c477844307020c0c16580550f2e01da02dc13707f9013e00085a122ce015c02d804f11de110c1c083030596015403bd07f04820aac629802d02e23a2c4a44057800207540e592df0f99015600082cb06060e042d0823d20a6324c2c8862b06f236dc0c790ef28b248ac120404f8002016c2d0805700aa459c3c687052dde30ec2c9826f00ba149c73b96f91aba3da40278a0b161d013e2578077011226e425788af1bfe1854309804f01f102261e78707154a297442e8b4d01e6117a03bcacb0a3e2b2202dc0010b4201548b38de106de016c221878d0e0a5bbc61d8593254207542938009293a5b54037405b80020dbc2d08de105be268c039802d001218ac02d8ddf0b06139ca22834a80ab00042d091670c32192c8f080550f1a5bbc2c9805108fa0fe434080732472066202ac5a10c3216ec32588ef00a9015e56088f10609015687783f322723222028c61b07a1012e2718ea707f9001644a861b0cc2001201cc001118242b201bc00105be22548338f5500de50fa019c3e51de500c612b83be805f14f46d4402b85ce168470040198a82043c00440058b520afa000c0010096001436c80190ea200ac1ca83bd09660fc41ad879d0f6e3afc3dd83ef088a0e3c46c8847279e127c21f94ed11b500ae00080190ea2012c0028343007a0d7424085951f5a029c17384a50eba5e1c5414019800a000402580310ea600642a483a307290066000804b000a00c44918343032e4e1411487b11e8a046481280bb1d7e002402f858b0592437c34480510b1d0016000804b08a600140e081af014e242c00c835d0fe60ef434583bb06b61a4c1c79311089a082200cc005014e00040258039011e1d4c17983a2800b0004025834300560e5400c838f06be0d6c1f783bd0596248c0028169024a1cd440c8923190a1da40ca94111e421242002c02b072a000400c838f06b60ef41af83ef000a0ec41c588d9094e0dcc346802f076a17fc3e183730762134c38489230002012c78e86bf0b4618640f3810f00ad00be1ca8001071e0d6c1de892306be0fbc16583b10096114c1ec89c30e82033c1dd87e905a600bc49b86190b2e46da017c0010686248c02582cb122e052a00cc02b072a000400c83f108860ef41f7802f01261cd43bd869915da2bd436881390162075c9cb402f80560e54000801907e20fbc00283b111b2012c1b98055076a1f0c015838b000a0ec4000804b072a00641f883ef00aa0ed426983730e120edc28a83bd08862364253831908a600bc46d814703c6411c07b402f882a41e460d86390c8e191430c817f03ee424429e819b10350066000804b0686006401780331e8a248c0cb93850f62409408c80090176162cb9d8c8524c900ce54f802f832e0064002802b07622364253800100960d0c1b9802f076a3d1419487c3204a04641e080bb18d500be49187372b1a00dc207863900061782015c00100960d0c0178a970a762a3c478802b10621fc4165892300ee05a40928735113600cc8e4840f091e12243b4819508163ba49de4077805600140178a89149a17cc54b853b11e25b7c547402b805e2a5c29d88f1000a2a2454780010096114c0158fad00ee02243124077800200ac7d6802f152e14ec47880051512012c229857313b601560de87410b0218bc0e2402b805e2a5c0028a89151e00ac29d88f108a62a7c312402b805e2a345478001152e14ec47880051512012c22989ff150e) (ReplayFast.packedGroup 6 0x330a0a0c0010b261c9c98b8e77028205141518b35135a09fc13e8460828b00043d7869f0b261c9c98b877f18d6459c08188a90a7e4d820a0c0010b4622548b38c6b054504de00080270b261c9c98b8e770e42043c08c812d026e1e7409f92df03aa0b1c3fe827b25fa372c82a806e827f1c9c2928090826f03e4221882d0eda543a098c0010b261c9c98b8e771aba168c30c81730b7e459c04886511b96015c61d82011d7e06d4163827b088d04b600085930e4e4c5c73b87af0a4a024403792df2a224bf459a4119821e009c070c00100da0b7c2c9872701c2044402080072226254408c860d024a4b7c2d985b92a224bf441586f50ff9049600082df0b261c9c04886a3041a59b4a218a4f0d02539c749411d8b2644e48808689031217e208cc5930e4e18640b980910ca259b2036c001040e0dbc03641118002164c393931705be1a7c0818809041a024409c806f13ba4b7c635951116690386000872105be1c9c10580e0821f009c086c9230201042e00089c30ee64d8a04ac72702e20254290802c8203000411480351dd103fe00082df0f6e2ed41b68c6926fa207c9c6817904d64252070c0bd06e21004680407d80fa0002058c0010d2e1ba448240858c220a72035c001017a07bc8f085c50d9e2d82025c001017a0e0c0cb8085023235747a2403f8a1631a400080bd1a3e50fa013c0270096138c05580e1007e036403580b1153e1d3427d845b007617d4271870f0af206bc2f681c100c610943fa87c10f461e840b385048163012c03584fb007e03640708027095e02c4079ccd108b502c625784fb007a020c21285f3049501ae02584e3007e038401380c50e9900fe02580e10af2138c01380ab007e13ec05887350216172442a82d901e6116c386806b084a3a3c228406b921601aa079c4fb010644bc21240b189f612bc1fe870701e6020c05840f387fa1c1c25784fb209a109201fc001101a038402584e3004e02ac0e084af07fa03142e482d9007e06ec06d8424807f00041c3890b0b261d0401f948b2d6a060a070c0010096138c01381af0bda1a4c1e285c901c203640798a9f08b6528c047842481e7036438780ad09f612bc82680e70849038600084e3015a13ec2608487095e5abc058d66f08b5012e013804b01c203cc07f80b10446026c08581012d0600f43868a5515862a740b78ad48203009c02580f30162026c085890b0e0a0384035c6551c4e01aa07fc00101e6012c058880d013503ce41680ff020202c4079410b8e6a0004485888f0ee2207c44e4101800203fc070804b004e242c32a80830b42377c03191671c4e32140fc924a80c7242c116806280d700042d08ddf22ce321403540838caa242c04140ff81c2012c05880ff02020414416945712be143a082c80d0001040605880e101b6009a07fc0010a0e012a07ece9700010386000804b0982038407bca9f0135038641680ad01620384079c5ff28ad0386047804a81632a7c02540ad86060002025c82d004e06bc07c804b015a02c4383874f2b3e2ae2058c1af01f220b455b8ac911ee37fa056c04b105a02b43a78f80815b009c025890b105a02b407096d928ae23dc5298a6d19a217cc05840e1815a009c025890b105a00f406296d928ae23dc5578ac914da2a6c06a81f124aa2b142e6921281b70004062890b0caa20e46ef8e271911031600080bd016642b40f78283272d02b601381af0096242c07c882d015a3e04a2b88f714a617cc2fa80b1958a2b0c32a808397d2020c2c9816b01c101ee48585a10caa2fa46ef80db1cc205dc27394d703d601ea056c001105a35742d591e11046079430892550fee23dc056404b804e02c4025931a8163000401380c515fe02c453b830301ce21ac5e240c58002009c0d780f9105a031498d94570606010407385ff10de1274075c0011e02459c61d83f5121a41cc14285930a3603ac21c8b37173e136c238895a81d70004780916718760fd44869073050212342c985bb0a4619c43e893ac81cf00047809167078a0c0c486865517d234140b183f50592244484e824f25d603a42388d0081c70f1400040db8caa08cc6b585e4818b009c02580b1804e1c940008381121a3c04181848722ce17fc021805700aa19546828bef297a0c3a054c00107020fd40989535216e0592053d0e7285d012e24396ee804f009c05484e300962a7c22d80b10e9a000402580a9004e138c2218495153e116c05380b18002333406c80010e1e110c6fd850709f5029e64b87230ed9009e05484430096009c5878a9f27f1009e05484430096009c0008a9f15b630b42fa8a5d101a08fa013c001015220b4221804b01b6009c4f187051bfe22bc3b5861115da0bf46d940278002036c062882d00962a6405889150e6a203411180a7004d036e00080a9018a3da4416844300962a6ca658a6d192e40da062c0a9009603140008acb199a2a7c04d837e818b00040258ccd13c62a7c08640b1905a02a422180c481530004054804b0162138c0478a9f0606033c212845b09f62c642e440b1809602a405880aa81af16a434c889500b502c600084e30982036424a80b1025902a600080a90096130453f882d153e0c0c08e8ae281a7000429e8316815302a441688f10002012c2608a9f0209033e000892305be0db468e8f9b190a3324262862b165a460c2e1856108b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c61f961d054e1dfc3b487e50491008e000838100e1005e022807f00461094013801711de00f43db809508b617bc055812b0d2e21c438e970903ce1acc3db80b51046085c4928a5908920cac6fe40ab88b6053c06c87190c5a21c407f820d0319025639082ea8047000400b88ef008a009c03f87b70d52116c72b82331042008c0919708804712bc1fe87130046515a022c001002e01fc0558443092a025407685c905b20c0c02240ed81da005c03f8443012a033c212845b025717bc09540ed802e110c4778101004d025600b807f0886009c04a8153017618340c44095812a116c076812b895e400c1fe40ed800217d418184fa812b061c04a401780fe03b40a58017004e04ac01e887103ce0584359818d800221c40b780ff2ffa074c0d68c850f1e32c20b0c001084a116c2f7872f031903b6013807f002e04ac0a5845b02c203b40c6ccb501b103b600087b70e3a537473b9709101e1bdc39d8c852b9a03b49dc416180021edcb84871d0bfa374c5f4414b804e1c84095c07f004e005c26f83fc804700043db85f5103a13ec46980231216495411987850c5601d440f96ca8103000421285f303de13ea00dc5a30295005e03f8495004e005c0408153025618340b0807f004e006c0c4c001216a1c742d086e92e5a2ce42a18da91ced058622d816f01b23d1438c871d028242d402f80b910c104ae00b80810002009c03f815308b61c740a08697216a168c02f80bf0c3e170c09584bd01460b8c5458d0904d232d4be880d881cb00040a9871d02821a5c85a85a300be02fc30f85c3097a028c10682e31a124d344264081804e1c8400bc07f095e0ff4072816100fe125404086e5004e038400b816b80021c9c2c993171cee27f41788187264a1bba0b0c081004e03840a2c1310289020603f83fd095e0204072c9df08b5035639482cb03220582040c00100fe0ff40138081006a0722040c0271dd21f2a03fc001004e01fc072869702d60624477844311ee1c743db9709016a03543978173010224920c4c00101ca20b4013871d028242d402f80bf0312000411283cb08250626000802701ca42d438e814100be1dac8ef8ffe8307459c000412b800247842fe40a3800239dc09580a32cb2181cb3297b102f259ea0c0c3cb02b105fe0008b2d275e4b7c2dd417d80020e0c6d641758002168c9d78c9d1172170a0b8ca7f0e322b8a0b5c001004e03940a9871d02821a5c85a80bb26d2017c05f82e3027203fc30692df1b9d03fe000816f0e3a1a5c486887101fe05aa0b7c0010e3a1a5c369416b842201d484e97808173000405c85fc8177000485a93690e3a050402f80bf05c602ea0a9c71d0282244c36186fe81cb03940a9807f02de284448580270f6e20b40b588f702e2515a0b9c7b7107505c6561850f0bea168432a8e5714a63f7406a416f8002009c07286f70e521edc0a9807f130605bc0ae88f7185a0ae4a6e96711e9617fca548b2a82df009c072882d1216428c1d7416d8002321c40f9081078a24343db865504663ea467a8a17001203a427688050e0505ae03f86ac82a7039403f882d004e053c508815302ca515a0b4c40f0c724e3a0a9c02701ca039c0a7c001006a177a090c0010b4617fc30c91e081cb048422180e501f201fc4168153029e37fc0aecac30e262b220a9c1210886046a090c00100fe20b40a9812102b9059e00085a116e616ec15c862b08f1054e00080270e520b2c01a816700fe054c0b28c2c82a7000416580270e520e0403f81690086054cb5a8ba913e905a6000803507020c6a0b3c8ef100652644b2416580020c0c2ff4161800233b4818415d81ca03e403f882d044a0f2c0c081538002009c01a892312c9053e5588713156d03960a9814f035e110c03f882d030200040d7844300fe20b401387291306217428785ff01ca348c8f04153829e06bc221882d00fe06040a98026802b00042d087af0d3e1e148b38de118d6167c27582b904be281400a414f8002009c0d7807f105a053c0ae812191e20c0c090415d80fe009c0a786ac82b700041b682df1f361ebc49183031a3a1baca8c90df287e099402f806f0a661d8a081c00102063cb400087af1246040c96f82c921be51d43368df10571040e00081530b421ebc34f87851b1a16ec84887632026040c381892f217e01bc2aa908504bd054e2d087c481a7000473b853d01a60fdc17f40af80022ca48fd820d18a602bca10414f80021ebc01a97ea8297000444a8b58821f000416f85dd240100de2d1803680ff009c3938593021e1edc485807f086a20045cf828121f1050600086972bcd04de03c80750bf104662c987270d3e1ebc59a8ff10f26598c8fe410f800204640878593004e1c9c39093171cee04dc0a0814b0cb6053c020839d000e12fc49d840c829f00040a68285050e35ea0a6c00125be25d402f414b8002009c0878119026e05040a2860d0e4203e42c98727262e39dc221882d028e01041ce8007120620ac2db81491289051e00085930e4e4c5c73b8443105a051c3fe8ebf0296053430887f6829b00042218091039e05246bd414b8002063422192df12ea1a0402f8175186e05261e58224828f000405e85930e4e4c5c73b951125be0b346848090828b00042c98727262e39dc2d1861922ce02448f085bb1876073c1ce8173097e11848d9865104fe) (ReplayFast.packedGroup 6 0x46fc209403d800220b400b82e100ce029c01e8443015212ea07ec00105c2225c34c82152bd22da2065c001017a20e42d08157098a4daa054c0010a0e019a053c001070e076446f80fc80fb2a84033401992860062038c4431f01019e01e844300ce01c41fe8187039101c603384af007a110c0388a1100fa12ea04ec0010c32168c8f0407d80e2019c01e844300020dc4508801705c202f485681ef1a0206dc6fc8283237e4b7c9cb85c5201e208425590910aba30d407c8a130d72118a038c067007a01c459284af08865b6400080bd00ce00f4038801705c21c9c03e92df25fa046407c814680fb000405e82e112ea47847e491bf1efe20846fc907680e3005c01fc001215a07bc14183ed02990066000889905c2047c01f801880d7110cb6c40678002005c1708d5c809b1644340404580022264170821f023e00fc4a180198b62013400c8535179500fe000811f04c6019c35391bf0efe0c7201ec0012832005e0008017068600fc0228bf10602059401e404b958e000201ec03d008a00fc00b857906d213ea01ec071035e005c01f8045033a1d6c1808bf103820d0c01e804b00d604ec3898a1311de23dc10b8a53159606245628597226a133c26980ca80d700040258017008a00fc038830117e2251c0c88707142623bc3b8859321f24f2c14397f68097005c01f804506022fc41a1804b031217fa025c001002e00fc022830117e20d0c42180710306242c2c98a3500ae30ec9ac97f6808b000400b803f00962c9428380448097000440680458002011400b803f164a0b7c0388343017a42b40f78d01039e28bc3e48409271627842fd806b173e590a022c001017a16ac6ae8045272e16fc2e088231cee35f44294045800201f400b803f034603e425780bd0b564e5c2df88530c22060201fc00100e2011400b803f078a3e5a01fc17d00020114038803f013a012a01fc03f000101160008017008a1104260404580e2053c257819700e2005c0d78149025602bc02294af0e0e06842438f01008602a496f80a700e2070400b835705b206ec52b41a18002005c038890d06860a642d088231f3601cc02e865502c5065e00083c500e105960ec94371aaa56e43a286ed017e010c0378cc508110586000862b0e42265c2c68f510122169c7b781d3288a4b82022c045002d052675d800080fb20540004071802e052403e807108863da40d0803d164a0c040d187290002357405e85ab1cee170424c93871e950526000807d002e0584000807d00e2005c39482cb124602b46ee80af11e205240218bef006a200a0a4c16f106612bc0a4810a81bf12bc14e40af8b920d5c27d407d802e01f41a18071015e025c09b8bf0812f000416f872900da081c9cc8c55296e48c40bb931d012e4ae2057c00100fa0b7c03880170686056c5f88fd510b647eca5b8e7f041a16b406f8c03015d056e3d2800080fb0004038801700ee01f408680cf06060594508809501da23c4395411598d6056a03ec00105be1ca4103885105961fb467696ab00fa4c64741863a81ab000410387ed26320352076c0d906d613ea06ac001006a0352038c01700e2065c7b481a101da00040d181a106022c94221803d1aba16ac40680bd022a208c73b91e1272e5bbc2e08853095635f478587d9080e52c2076c017164a0c040d180011aba16ac41c8e770932179431c80ec834715e41a885c8834313cc569419780e2005c1a1819717e2064e0d0813780020b7c05e81ef215a141c68086cf05061f240d1939700be01ac2d181930b260ce434081371cfd0686000885b01be00b45c8419780020b7c0388017032e15e41b48d5d09f5065e00082df00e2005c6ae8ccd0322065c383819d94b60da4564419780e20874221944b0002005c1a1818910860b7c10e84430306063c02b86111f0a0c3a0cac2b515a5064652e836915950636000884305be35740c6418f8002210c16f8d5d0bfe06360c185091876015c0ff82c704810626000884305be35746f0916700ae0c3c20482c7048207fc75741878af20d9c06c4071802e01c405684fb06d60d5c06c80dd0b9102aeaef8c6b0ffd01c60008017015601c40b0c3031f2d01c60558071105a005c056809511e2058400b80ab015a0104038834302f7000468e817b25be18ac1fa9809287a4764a0881cf0b725d34037417b8002248c89c809100263dbc7a89369289a47620b0c09b0fd5052e00086190b4602442dd85bf097e5132084c64d021102ae0008071002e130406e80ab015a377409594af01ea1c1c478882d0fd503d616589230b26270c3a083d9022e568c49b867f026e1f3a055c0f5015504ae52e83571549045e0009369047a4d8c83f82af18b503d630c85a301e902ae00084c1015a005c06e8ddd11e201c441680aa81eb0004774809106f2004cb7c40ed807a4fda065c7a3019603d46ea40dd8f2e0002055d6ef0fd501c60008923002e0d0c01e807100ee3e5c99b809d032e23c47a2811701ba397c1618491091e4da4207855721ad025653f836b14c901c600b834300ee015600080710596248c2d0916700ae0154120907f2aba314c009818f178e5be2038c001032e5d0c699807102f611549b48591289e435a03fc5a90c96248c30c83f3227243bc64485ba80e3000449f8d32808b29441ab8a98804f000473b853d104e225416589cb0d62)) (q (ReplayFast.packedGroup 6 0x225c0d78495008a04040a48977016e1722080c011035e00f427d84af0202043e221967f0af104060088045035e125400b8897007a13ec0d9815f0b9203c405bc0b7084901ae1558d8c802306fc00884af00d623bc4788443007a2994080803115c6334453f40519132060411881090c1100ce2d1889900fa088c719821d0c360722000c5a3002e226401e803304be0abc0878bb700a21a840e480008293005c0c0889712ee1a7c01e828704c608343758a0d05da052448e406b80d612bc01e81f303c1088e2d1889900b6097c13286a1026a291a0f9c06b002212bc01e8017030207cc02187eb04331ca44c192c103060a2402b82010d4614946848a03048a00b496f87e10fc619fa109c11d0a8e065c0cf87d3017e30ec02f85b70ac107ce01e806d28d107865f88f80831f060444b89770d3e0a1c33d8d66812b1a7c3d7887925be02444a883a4808b005c022811280d70044257803d021a1fac0088031095e00f403b96fe806716840c08899055e0aac12f86a1026a0ac2018c017029a00d4491826e802306fc018803d002201ac008803d0e5500c600884af007a07840c78033007a00440208017012a23c453285f30bea1abc5788ae30a96060c61d8127029a146c2e084dd09c201bc236800f0061025600884af007a02542ff8f81007a01041a1817b1f2d025600884af007a07cc04a8f8083e7004401e80771f2e278a035c8f100d5063e00884af007a063c0f98bf128ad07ce0c7801711320044257803d02be0a820c7c011095e00f40c781e197e201c20c8c3f915ad063e2d18017113200f403f86191246060c2ff9139187602440848257085a094a035ca7f160e02545e24033807a0044257803317e201aa089c8970302168c089811f0392084c6fc8294808f419c0238f55051100ce00b8897002212bc01e815f1f2e03c4019945681e313fc0c740c1829a225c11b842f018100ce00b8897007a06042ff828d1246062c96f82c90f0200cc078846c831f049c21e892305ad057e0a681e11bf208f209dc89704ee024402f825b0ecd01d644b842d04c2094a008c1bf002201d422184af007a51a203ac0110886064400b807d03ca4b7c0c786f88023005c0c0814d0136099c11f81b504e20a440d9813b0382224c11184310022094c03a815e827706cc7288017047e06dc09d84af03e623c44fd41f3802e053404d82a5030206d41058191095e00f461d87ea8387005c0cac181032906460c881bf96d6005a0c8c017030206442218195813608fc0da8056832312bc01e81bf038651a403e803d002e06047c081950eb638140c841c3837e12bc01e8017038651a20dfc13b007a005c11f81b703e639440df878d1b8252ba0f9c017030201cc3bf81f2827703e409d81af0432110a138c20b04e104ee07c876b095e00f400b81eb0f1a0d0c13e821906020644149836914ae27fc124813a852700f45298ac50be61be213ec03d002e07cc0e1830084934b7c0c6421981f206ce00b81eb112e099c11f81b304e107ce2d0801703d6225c01e8181029a026c165826700e609c414982911c6607cc25c8533095208644ca84dd08da010c1398f5904910116022801684db02f4136805d02560752136c26d25be09f2142c1810481021605e8d8d0b420a1404242b38c36187c0ea812b00bd0ac644c81fb1286168c4804207887e081a157c1811132168c415403d802e2dac01e40018f5a0002156c77100010aae441800085531cbc00042a787420002152c32700010a8e2cd8000853f0b140004297993a0002023c04700010a56467800085270d24000429186960002147c62700010a2e42c800085130ae4000428796d20002142d79d000106ce0d98000850720dc0004281992e000213fc82f000109f61ff800084ef302c0004273a0a60002138c389000109be4b2800084db104c000426b9a3a0002133cbdf000109966e580008247048c000425f96e6000212cccc900010956429800084a7257400042518dde0002126d1d90001092e1718000848f3334000424389820002005c00b000109066ae8000847f5b9c000423da5c2000211bc921000108d63c38000845f16ac000422d88b200020f7c1ef000108a6c048000844f304c000422592060002111cbf9000101be0378000844342b4000421f9cee000210ece210001086e8c98000842743d40004035806a0002108c5fd000101ce039800084175e940004209ab7e0002103ccf30001080ea88800083ff4bf400041fb937600020fbd6b5000107d6af4800083d7087c00041e58b7a00020f1d41900010776a1f800083b7556400041d9a93a00020ebd1e1000107567bf800083a7118400041d1aa5e00020e7d3690001073641c800083974e6400041c9a37e00020e2ca2b000106f68e18000837746f400041b59f3600020d8cf5b000106b66808000835339e400041a79b7e00020d2cbf50001068e1b68000817f02fc00040bd817a00020d0c2df000106761848000832f0c540004187862200020c0c2e1000105961f5800082af0fb4000414d87c600020a4c3070001051e18580008257076c0004119839e0002054c1d90001029e0e5800081370e04000407d86de0002033c371000100f600b80670152027401e849500fa084c00b80cb00cd00f6000807d002e0b8403380a7007a026c054c0010d2e1c74af380bd216a) (q (ReplayFast.packedGroup 6 0xf2027c001001a236c007804f00ce064a027c001038d0036000800f077a236c46c8415088601145758001000e001402284af001e0ef446d88d9079e110c1c58373094e013c1dc800d00aa37fc3218641147600a430a829a80ab000446c84430c51013e03e8188808b000400783bd11b6005c22188d9094e41e431c808a807b18640c84027817a08bc12081d7272e208c10f85c11afa095200bc001000a23642538954801f00041c58373001e00f40ca83ef0e162364056838f004e0ec42cb863d008a0ee489183b5002e164c0c08923112e062c7aa92df0c5e030416480aa804f00041c5837307de1c2c0788077004e0eea01ec00111b6003c46c80ad071e00dc1d885970c7a00f41f780450772198c034404580020e2c056804107620e3c0d1817b163900f6000800f11b200dc1d8863d0b2e02b406e82e501ea17fa01bc001015a0e3c46d838b11b201dc1dc8663084224f403b809b00a9003e000892306e623641c5800f113200640d983bb07de057c55e40279fa60ee2007c00100fe186449188d90716236c01b83b9001e0eec0dc800107620dcc46c8639227203ba007c00100fe236401b83b9076202b430c85a307160dcc3468895036202441da80430e12528c1f7809b001e209c01380d30efe045a01bc00100fe0ec41b9814b076a1f0c06e80368067037c00240179fa60eea007c00101360dcc25780730efe0222003c001078d00161db8001802e2dac0038001001e001400b87210152116c38c80d8800f000424a80070886003c00280170d8e0ff405b871308b600cc60d842514020b6a019c001000e003c00286c707fa1c4c098845a800f00040078005002e001c0d480d90e321c8422d40078002005c007814d000a1b1c1fe87130216116a000c03d002e06040078007000a000439090b503921c14008824b030e0d0c108882d0272384c7118170800f005c5b5800680631a8409a400780020014508803d0082003c3828017030200cc018839d0b26001c98b84bf039206f40c380bf0b6e01bc08c8c3a8063000401e803101f200143ab88f114220104416800f12a249ec092403380020014508810d001d00c600080051422003c01e8041002e02540224001802e02a400b8b6b105a070c221803300020a7400780170302225c4bb804e800300040e1800f000a1c1400b818100da00c40b58593262e018403a862f25be015c0cb826500de08040cf407580c20014382800f0b264c5c0e1803d002e0604048813f0d46029c10087b9042501860e1800f007a005c0e4816502ae12fc51a862b00ae17142e5813f033a08043f08fa4806700040e18443105a003c01e8017030200cc02182190bfe5a9c0e18443000200cc00b8181001e00f40218005043217fc0ae80990396103c60d8c2d06d2295a027c03d0bfe070c00781492d4d00ce30881c3001e0014382803d002e18fc0188593012204fc98b86a3014e08043dc8547033e04743e98a2d0186017a018c12d001d00060e1803d002e003c02280330002110c416803102425a9a018c1c30262003a011c899030208c40d38c310c11003e0078005002e02a407b4011817e08b4642821a801f005c5b58011095e00f4221800f00465a9c002803d10de1c1c4354023800a5bbc011931a801f0014b77931b0e0a005c2d080230b26060c2938c3b00ae01740f281d500de095c007881f28a607f495082390012148c2dc9238801f005c12b8165007a0604b2a806121ee003c1744023802e01f40f2824880230014b77931b002e06041058267013604e40da8c3a800b005c5b580b1007a00440028211006202bc02780310022001400b81a9029a060438e90b5023e050402f8023017e11d412581970d9a04e47ab403181620044002803d04220aa40768031009f110c4304031800a004400b81a3085642d41144005807a02c427d80050af20da42218011153e37ec22d40058162004400b81a9092a001438f801703521dec018821502fe03f40fa804f0469001600880b1092a00f400b81a9000a01040a684e3038a040412c84250102058478e845a800b02c4008801703521254079871f002e22643bd807500620ea400282b30b7205d2079c5a3002e068c0e280f3249502c600880b111e2110c00b81a914fe00f4532882d153e334457140b18236004401e801701523e5c0678bf08047053438e8141216a017c05f824b038a060401186972b9a02c44fb8c7d024604a4104411f8302008c44b869712261c743bd87af2026252c14f875f0e023bec4318794821f226430d85310c09040600b81a3038a03cc0c240fd8b42060c0c240f380ba04ac0de40a981521cd415189c1190a030e05f81d4809716840c18227009604ac0c240718b460abc13f822d0566170a018c017035203f400b8075112e053401e823d034610ac427900d19fa0cfa00cc01902ca225c0c0811f22960062008c01716d600f400884fb006201c205bc40f03961e62018c0b7002200f427d84af0062036408680f2816f005c05b8b6b007a004427d80718af20da42578070816f005c5b58101002202dc24a81c30e3e00f40e1804100ee068c0bd80c28203004401e84fb095e0704080810e836705342d1861900a222641338273026a16242364101802202dc0e084950e46005c44c84e307fa070c06c815f27c607c42e440b7807a004427d80170302) (ReplayFast.packedGroup 6 0xc0868923000e1684014802b0c1a097c14486a1028500ae2d081830006043463581028053192c30c82e91b1a5f743414017801a001c00181a1034601dc0da82250dd604e40ee805b00de005c08a860c802f09ac0018619002e10cca0881090f7213a429b857a802f068c03b81a5045233f495b81790125003600088db000e0e3c00b83bd001a0ee445f802580061ca400382f12582010c10f8218802f000c39482cb01aa00d449189531006164408b400d800601f40ad8096800f001c5b58001000e06bc31081c1095e000c17580c50cc600341d8844f0b5d003632a85a1051607342f2862b2eb9001e00080ad077a0dcc46c8443000e0fbc04e800d002e0ee40128027a88e0ec2012c005001a02b422184af010a000a00bc001017a000c01f81ef0442081c1da81c9036e3afc38b862b031e171400e8876801b000404e8007015a110c46c83bd11b6105400683b90cc60d34575800f882a1684319400d800e02b40018067051e04da003c001000a02b422184af045e009c0eb801d025d000e00080170772003c54f83b50006070400683b10b2e0e2c0039123071d001e00080170772003c0018007077a0e2c5b5810511b6308c1f7401780020e2c00683b1001e2a7c1da8003038206bc1dd80c5048e0df41c7400f800200341d8844d000e0ef4007838f002e0ee418080cd1aae236c5b58002802f001400084af0006001c1de81af003a2dac46d83cf02b2000400181af0166003c1c781c1001a0ec41dd838b0c22005c1f780250b4a0ed2012c0031216001c2c981832201005e0008003035e2dac007890b000e0eec1c5807d055a063444e83b50086005c0db81db03b205544748edb08124eb404f87db03ed005e000800506e61c246b7400f800200142578003000e0ef40d7801d018a2dac11d88db045e0f3c0ac861103ad0036007800312161d0c32a8007153e168407e800d00c601643c88ddf1c4e07e2007c00106e600040018007071606bc1dd869300ca003404183b50e1201ea006c003121619542d0818302c649543a18007017a219c06d86670b6a0744629824e800f000400180e3000e2dac331400780020e2c003824307de000c07183b9001e0ec42ac80870019003e0478006801b51941c740078002000c07183b90382001c1d8859706e612bc1c581af07761a4c00e80ad071e00341f780410e16448c1da8e3901d5003600080070762000c07181c10b2e1134257890d035e0eec1c5885f0cc605342188272800f000c14c882310422434073865500e6060c02e81628007000400688d9002e110c01480030946001c0148017001e02a40c085a101fa01740b28791025607540e982970b72009419a40298002005c221800f000e02a41f7800d11b20e2c34c877b27c20ed43888029076218f4015879d212e09b41c7402b80020ec434c887925be25b41414029801e001c054877b002e032c0158215073a07d402540178002003c003800d11b20e2c0f18a9f011e2912007c00111b62364253800f002e0ef42218dda802f0004006800711b20e2c01b83b1153e05f43c4400f8002236c00688d90006003c1de8443082a2bac00088d90006003c00382810ef61a643ce800d01fa017409586ed043e00a40e982790ec64e4400b4029800e1dec07e812b0dda087c800805d0d324f8400681ab01a216e40cb8279140a1d8c00bc9ef1bbd003e0008007001a0e2c01b83b10b2e000434c877b27c20ed40be80cf071e448c1dc400d800e01c400088d911b6003c1de8443094e376c00088d9001a0ec4003838b0f3a000c34c877b050222543af93e107de14d41da81750e22134c255809d071e17fc732400f800e003454f802e801b000446c800700fe003400c80030776110c05480c915ed0036000807f077a236c00b800100fe0ef446d80070502035c3624007800200b4006800f0716129c00083b111b2110c4e38001095e0dcc46c8443077a00141ed87a90f56001c1e9829b07ba00a2003c005000e1854309892b00020ec431e8048805300040028007076200a43df8a3a801b00040068899005a0ec4007844307160dcc46c809d0066044c1dd95eb000218642d18609211a1f0c94b83b48067000401683b1001a003c221838b06e6236400c86190776000c57b800100fa063489a83b4805b0014000837311b2003c221838b005a0fbc9a38a07008a00e400681810b42060c01983b912d61e740018ef5009e094403786a510f100ce000838b11b2011c1dd8033009a190c71f404d800a001c30a8613125628ec3208e3e808f16840c08897008d00b60008039001a003c221838b11b200b42a6856903d6013a016c5a10306015c03e813303ca490c0de819925be00b4026404f8b424b7c0c185bb18d6017c2a790ff0275011600085c7001a06040078443077a0e2c1b9868d11b2006402283bb081e153420d84191c7e19242b187d513ce1c2c0f383ef00fa0ce201cc00d001e013c00083ef03020dcc46c838b013a02f42d0828b00724e5c31583b902ca07fc0ea896b1bf21e740018c8d10fa1d8c4db8150809f0a14006404580020e2c00c8568801b00040078443077a236446d8415001a0ec460d8044801b0004027838b001e0ef400683ef11b6015400b4061aa06001202ac001077a0dcc46c8443095e01543018007000a4d1c50386150c2628fc49a4055912a)))) (q (q (ReplayFast.packedGroup 5 0x741dd838f06e612bc001800f11de085c1f78355076a17fc38b80150926005c052801b018e007c0ac80050c2a184c010401f9ade001200bc0150012003c00188ef042e06843db801725be080c0ff87ff0cda162c050401b8076354a00bc84b103e04e40d081ad0b86126438190610656601a00ac00901c6003c00188ef042e0d54144400f8002001400480e3077a06bc5b5802b11b5003600481730005002600088d9002e0ef4221800f00120ee40138001002a066c009801700121534003830109860ee40078443077a003446c8373095e000c2d0816b004a173c1da83ef0776007438b846b0c662bdc42482dd0f4e007c2568f5e802b000400b80090772003c22183bd11b2009c09c8009002e001c001816b051213ac01486571bbd0026000800f002e110c46c80070006008c00483b10bfe00544b68d2c802b000400283730006005c221800d027238ac1dd926d00020dcc46c800d002e110c00780090762008c1da8003000e17fc00a83ef0e2e04e471583bb003a006c249838f22d6031c0008005003a12bc65d861300020014310801d06e612bc65d8615202d006e037800102720dcc2578f730b8500564b681ca801300040118003001e005c0068181000e00543c285a11bc2006c2b381831d7e002440f8199041e4184934892f0682178c14481072b0e046496f40238002001400b8443000e0dcc001806d022201044a883bb24da0492007c001002e110c1de800d11b2001c1c7837300062264007803d0772130c180854d076203340a283b5008617fc01183ef00761c5c07d832503d2351c2ec87bf011a07b400f40238006003c0a285a30c32150475f8899005e008c05386232b0e42ec2ba8604804700042a684c30b46110c46c802d026a008a017c0030e5218642d1858900120b04102822b048a55d40a384990b8500b600285a3039247b431c810f00a5005e000800d11b2001c1c780031246043400b802d076217fc31e8597005e2d741dc402f829a001c00180d5034610ac11e86eb09120b240ef402d80060434006800700ee1e142d0812708da00240c1802905120974153402989d6535c2f4401b8b42059c03587c71055005e001800d029a168c30c80511132168c157825f0061003e2d1889900360abc12f822304ca1a8430d861f026a07ec02f400d80022364003838f11b600341f78017077a110c1b280290772198c45f80010772003c1de40298002236446d8017077a110c0018029076200b44c0801a805b0004002802b954e0dca014c00106e6000c00b80e108860ef446d8015003a018200bc001001a0fbc46d88d9000e0e3c00b83b90cc610841a986d7002e) (ReplayFast.packedGroup 3 0x1c740a0805f00221c840b780bb039e3d14125824d017203fc1dc88d902fa03f433b40058002000c003838f00121edc00283b9001a1bdc1f7835300160ef45b588db0cc6104489783b117d208cc0bb80e8801b000400283b90012000c3db8007071e002c1de830116d6236c3318411225e0ec43548be904665394144400b800200141dc80090382001c1c780032ffe053c33183ef06a605b408683b10bfe165c897816905c9001600481af00061edc5b580e3001a001400986a3041a359c6038de709de01e4485884b001e002ca29826904f609d43ff40058002001400481c1001a0ec40d78b6b11b6001c07183bd079e)) (q (ReplayFast.packedGroup 2 0x4b7c07e8007216a017c00887210d2e04f402d85c3097a310c10689dd0cde1dec36681d50c19002600280030e3a050496f80fd000e42d402f80110e421a5c2d1809d0012002c2e184bd014606ec672839c8017000c002801902a5002600180050d2e1c74390813d034220ac44c80e4800f00040018005216a) (q (ReplayFast.packedGroup 1 0x1c7485a814100be00043db890b016a20840c1400180020014001871d028203f41d88009000e0ef446c84430016511c1dc400b80120014001871d0282) (ReplayFast.packedGroup 0 0x180050d2e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453518 : (runProg 6 (evenMask 217) (s2453518,get4 s2453518 0) p2453518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h106 h108 h112 h120 h122 h123 h173
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2453518 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2910 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3969,Z928,Z928⟩,Z1526,Z2315⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3122 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4048,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1628,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z554,(R u112 Z3293 112),Z554,Z554⟩,⟨Z1298,Z4148,Z1298,Z1298⟩,Z1809,(R Z2645 u123 123)⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,Z1412,Z2038,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2940 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z3987,Z958,Z958⟩,Z1547,(R u106 Z2360 106)⟩,⟨⟨(R u65 Z412 65),Z3173,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4068,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1679 65),(R u121 Z2528 121)⟩,⟨⟨Z599,(R u112 Z3309 112),Z599,Z599⟩,(R Z1345 u155 155),(R Z1850 u108 108),Z2676⟩,⟨⟨(R u1 Z806 1),Z3906,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1428,(R u121 (R u106 Z2093 106) 121),Z2818⟩⟩,⟨⟨⟨Z188,(R u57 Z3010 57),Z188,Z188⟩,⟨Z998,Z4010,Z998,Z998⟩,Z1573,Z2396⟩,⟨⟨Z468,(R Z3209 u122 122),Z468,Z468⟩,⟨(R u120 Z1196 120),Z4089,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1731,Z2570⟩,⟨⟨(R u6 Z644 6),Z3382,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1374 u123 123),(R Z1901 u69 69),(R u120 Z2692 120)⟩,⟨⟨Z858,Z3929,Z858,Z858⟩,Z1476,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3077 u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,(R Z1612 u160 160),Z2421⟩,⟨⟨Z512,Z3253,Z512,Z512⟩,⟨(R u121 Z1249 121),Z4111,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1777,Z2607⟩,⟨⟨(R u7 Z695 7),Z3517,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,Z1952,Z2748⟩,⟨⟨Z895,Z3949,Z895,Z895⟩,Z1500,Z2211,(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2916 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3975,Z935,Z935⟩,Z1531,Z2325⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,Z1635,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z564,Z3297,Z564,Z564⟩,⟨Z1307,Z4153,Z1307,Z1307⟩,(R Z1825 u164 164),Z2650⟩,⟨⟨(R u112 Z769 112),Z3868,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1416,(R u120 Z2043 120),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u148 148),Z3991,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1553,Z2365⟩,⟨⟨Z433,(R Z3181 u190 190),Z433,Z433⟩,⟨(R u71 Z1152 71),Z4074,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1687,Z2537⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,Z1351,Z1866,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z828 65),Z3911,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,(R u121 Z2102 121),Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3014 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,Z1579,(R Z2404 u48 48)⟩,⟨⟨Z480,Z3220,Z480,Z480⟩,⟨(R u120 Z1204 120),Z4095,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1746,Z2580⟩,⟨⟨(R u70 Z664 70),Z3390,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u6 Z1918 6),Z2704⟩,⟨⟨Z872,Z3935,Z872,Z872⟩,Z1480,Z2175,Z2847⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3100 u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4033,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,Z2427⟩,⟨⟨Z521,(R Z3260 u123 123),Z521,Z521⟩,⟨(R u121 Z1257 121),Z4126,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1784,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z714 71),Z3547,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u71 Z1991 71),Z2752⟩,⟨⟨Z900,Z3953,Z900,Z900⟩,Z1511,(R (R Z2220 u108 108) u123 123),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2920 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3979,Z945,Z945⟩,Z1535,Z2329⟩,⟨⟨(R u65 Z396 65),(R u121 Z3143 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4058,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨(R Z575 u108 108),(R u120 Z3301 120),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1318 u122 122),Z4159,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1831,Z2657⟩,⟨⟨Z777,Z3891,Z777,Z777⟩,Z1420,(R u120 (R u112 Z2051 112) 120),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2950 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z3998,Z981,Z981⟩,Z1564,(R u112 Z2369 112)⟩,⟨⟨(R u106 Z451 106),Z3192,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,Z1705,Z2554⟩,⟨⟨Z619,Z3328,Z619,Z619⟩,Z1359,Z1883,(R u120 Z2684 120)⟩,⟨⟨(R u65 Z835 65),Z3916,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1460,(R u121 Z2109 121),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3058,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z4018,Z1031,Z1031⟩,Z1584,(R u112 Z2412 112)⟩,⟨⟨Z493,(R Z3237 u191 191),Z493,Z493⟩,⟨(R u57 Z1220 57),Z4100,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1752,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3469,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,(R u70 Z1940 70),Z2729⟩,⟨⟨Z878,Z3941,Z878,Z878⟩,Z1486,Z2183,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3105,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4038,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1620,(R u112 Z2465 112)⟩,⟨⟨Z527,Z3265,Z527,Z527⟩,⟨Z1263,Z4131,Z1263,Z1263⟩,Z1795,Z2627⟩,⟨⟨(R u71 Z723 71),Z3696,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u71 Z1999 71),Z2761⟩,⟨⟨Z907,Z3959,Z907,Z907⟩,Z1516,Z2232,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3983,Z950,Z950⟩,Z1543,(R u112 (R u106 Z2356 106) 112)⟩,⟨⟨(R u65 Z405 65),(R u121 Z3150 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4063,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1670 65),(R u121 Z2519 121)⟩,⟨⟨(R Z579 u108 108),(R u120 Z3305 120),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1322,Z4166,Z1322,Z1322⟩,(R Z1846 u108 108),Z2667⟩,⟨⟨Z786,Z3898,Z786,Z786⟩,Z1424,(R u57 Z2078 57),Z2797⟩⟩,⟨⟨⟨Z141,(R u57 Z3000 57),Z141,Z141⟩,⟨Z985,Z4004,Z985,Z985⟩,Z1569,Z2382⟩,⟨⟨Z459,Z3204,Z459,Z459⟩,⟨(R Z1187 u56 56),Z4084,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u106 Z1724 106),(R Z2564 u178 178)⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1370 u123 123),Z1890,Z2688⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,Z1468,(R u106 Z2161 106),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3073 u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4023,Z1037,Z1037⟩,Z1607,(R u112 Z2416 112)⟩,⟨⟨Z504,Z3246,Z504,Z504⟩,⟨(R u57 Z1229 57),Z4106,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1768,Z2594⟩,⟨⟨(R u70 Z679 70),Z3498,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,(R u70 Z1947 70),Z2739⟩,⟨⟨Z886,Z3945,Z886,Z886⟩,Z1494,(R Z2195 u171 171),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3112 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1624,(R u112 Z2475 112)⟩,⟨⟨(R Z548 u140 140),(R (R Z3288 u48 48) u56 56),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R Z1292 u154 154),Z4137,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1799,Z2639⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,(R u71 Z2004 71),(R Z2776 u56 56)⟩,⟨⟨Z921,Z3965,Z921,Z921⟩,Z1520,Z2276,(R u120 Z2906 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2911 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3970,Z929,Z929⟩,Z1528,Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3123 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1629,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z555,Z3294,Z555,Z555⟩,⟨Z1301,Z4150,Z1301,Z1301⟩,(R Z1822 u164 164),(R Z2646 u123 123)⟩,⟨⟨Z751,Z3825,Z751,Z751⟩,Z1413,(R u112 Z2039 112),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2941 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z972 u148 148),Z3988,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1549,(R u106 Z2361 106)⟩,⟨⟨Z417,Z3178,Z417,Z417⟩,⟨(R u71 Z1146 71),Z4070,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u65 Z1681 65),(R u121 Z2529 121)⟩,⟨⟨Z607,(R u120 (R u112 Z3310 112) 120),Z607,Z607⟩,(R Z1346 u155 155),(R Z1851 u108 108),Z2677⟩,⟨⟨(R u65 Z821 65),Z3908,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1450 u157 157),(R u121 (R u106 Z2096 106) 121),Z2819⟩⟩,⟨⟨⟨Z189,(R u57 Z3011 57),Z189,Z189⟩,⟨Z999,Z4011,Z999,Z999⟩,Z1575,Z2398⟩,⟨⟨Z474,(R Z3210 u122 122),Z474,Z474⟩,⟨(R u120 Z1198 120),Z4090,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u106 Z1733 106),Z2573⟩,⟨⟨(R u6 Z647 6),Z3384,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R Z1902 u69 69),Z2693⟩,⟨⟨Z860,Z3930,Z860,Z860⟩,Z1477,(R (R u106 Z2168 106) u122 122),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3078 u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,(R Z1613 u160 160),Z2422⟩,⟨⟨Z513,Z3257,Z513,Z513⟩,⟨(R u121 Z1251 121),Z4112,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1778,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z704 7),Z3519,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u7 Z1976 7),Z2749⟩,⟨⟨Z896,Z3950,Z896,Z896⟩,Z1508,Z2214,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2917 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3976,Z937,Z937⟩,Z1532,Z2326⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3137 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1636,Z2488⟩,⟨⟨Z565,(R u120 (R u112 Z3298 112) 120),Z565,Z565⟩,⟨Z1309,Z4155,Z1309,Z1309⟩,Z1826,Z2651⟩,⟨⟨Z771,Z3887,Z771,Z771⟩,Z1417,(R u120 (R u112 Z2045 112) 120),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u148 148),Z3992,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1561,(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨(R Z443 u42 42),(R Z3182 u190 190),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1693,Z2541⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,Z1353,Z1879,Z2681⟩,⟨⟨(R u65 Z830 65),Z3912,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R u121 Z2104 121),Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3015 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,Z1581,(R u112 Z2409 112)⟩,⟨⟨Z481,(R Z3232 u191 191),Z481,Z481⟩,⟨(R u120 Z1207 120),Z4096,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1748,Z2583⟩,⟨⟨(R u70 Z667 70),Z3415,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u6 Z1925 6),(R Z2721 u181 181)⟩,⟨⟨Z873,Z3936,Z873,Z873⟩,Z1481,Z2177,Z2849⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4034,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1617,Z2434⟩,⟨⟨Z522,(R Z3262 u123 123),Z522,Z522⟩,⟨(R u121 Z1258 121),Z4127,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1786,(R Z2620 u179 179)⟩,⟨⟨(R u71 Z717 71),Z3551,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R u71 Z1993 71),Z2753⟩,⟨⟨Z902,Z3954,Z902,Z902⟩,Z1512,(R (R Z2221 u108 108) u123 123),(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2922 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3980,Z947,Z947⟩,Z1537,Z2337⟩,⟨⟨(R u65 Z399 65),(R u121 Z3144 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1640,(R u57 Z2499 57)⟩,⟨⟨(R Z576 u108 108),(R u112 Z3302 112),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1319 u122 122),Z4160,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1832,Z2661⟩,⟨⟨(R u112 Z778 112),Z3892,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1421,(R u120 (R u112 Z2054 112) 120),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2951 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4001,Z982,Z982⟩,Z1565,(R u112 Z2371 112)⟩,⟨⟨Z453,Z3193,Z453,Z453⟩,⟨Z1163,Z4080,Z1163,Z1163⟩,Z1720,Z2560⟩,⟨⟨Z622,Z3357,Z622,Z622⟩,Z1360,Z1884,(R u120 Z2685 120)⟩,⟨⟨(R u65 Z837 65),Z3920,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1462,(R u106 Z2148 106),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3059,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4019,Z1032,Z1032⟩,Z1585,(R u112 Z2413 112)⟩,⟨⟨Z496,Z3240,Z496,Z496⟩,⟨(R u57 Z1223 57),Z4101,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1754,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3488,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R u70 Z1941 70),Z2730⟩,⟨⟨Z880,Z3942,Z880,Z880⟩,Z1487,(R Z2191 u171 171),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3106 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4039,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1621,(R u112 Z2469 112)⟩,⟨⟨Z534,Z3268,Z534,Z534⟩,⟨Z1269,Z4133,Z1269,Z1269⟩,Z1796,Z2630⟩,⟨⟨(R u71 Z726 71),Z3725,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u71 Z2000 71),Z2762⟩,⟨⟨Z913,Z3960,Z913,Z913⟩,Z1517,Z2233,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3984,Z951,Z951⟩,Z1544,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z408 65),Z3155,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4064,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1673 65),(R u121 Z2522 121)⟩,⟨⟨Z580,(R u112 Z3306 112),Z580,Z580⟩,⟨Z1327,Z4167,Z1327,Z1327⟩,(R Z1847 u108 108),(R Z2672 u56 56)⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,Z1425,(R u57 Z2080 57),Z2804⟩⟩,⟨⟨⟨Z161,(R u57 Z3001 57),Z161,Z161⟩,⟨Z986,Z4005,Z986,Z986⟩,Z1570,Z2393⟩,⟨⟨(R u106 Z460 106),(R Z3205 u122 122),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1191,Z4085,Z1191,Z1191⟩,Z1725,(R Z2565 u178 178)⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1371 u123 123),Z1892,Z2689⟩,⟨⟨Z849,Z3926,Z849,Z849⟩,Z1470,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3074 u188 188),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4025,Z1039,Z1039⟩,(R Z1608 u160 160),(R u112 Z2418 112)⟩,⟨⟨Z506,Z3247,Z506,Z506⟩,⟨(R u57 Z1231 57),Z4107,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1773,Z2598⟩,⟨⟨Z682,Z3500,Z682,Z682⟩,Z1387,(R u70 Z1949 70),Z2742⟩,⟨⟨Z889,Z3946,Z889,Z889⟩,Z1496,(R Z2196 u171 171),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3116 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1625,(R u112 Z2476 112)⟩,⟨⟨(R Z551 u140 140),(R (R Z3289 u48 48) u56 56),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R Z1293 u154 154),Z4138,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1801,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3793,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,Z2005,(R u120 Z2780 120)⟩,⟨⟨Z924,Z3966,Z924,Z924⟩,Z1522,Z2304,(R u120 Z2907 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2914 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3973,Z931,Z931⟩,Z1529,Z2323⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4050,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1630,(R u112 Z2485 112)⟩,⟨⟨Z556,(R u120 Z3295 120),Z556,Z556⟩,⟨Z1303,Z4151,Z1303,Z1303⟩,(R Z1823 u164 164),Z2647⟩,⟨⟨(R Z761 u48 48),Z3854,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1414,(R u120 Z2040 120),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z973 u148 148),Z3989,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1550,(R u106 Z2362 106)⟩,⟨⟨Z421,(R Z3179 u190 190),Z421,Z421⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1682 65),(R u121 Z2531 121)⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,(R Z1347 u155 155),Z1852,(R u120 Z2678 120)⟩,⟨⟨(R u65 Z824 65),Z3909,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1451 u157 157),(R u121 (R u106 Z2098 106) 121),Z2820⟩⟩,⟨⟨⟨Z190,(R u57 Z3012 57),Z190,Z190⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,Z1576,Z2399⟩,⟨⟨Z477,Z3211,Z477,Z477⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,(R u106 Z1736 106),Z2577⟩,⟨⟨(R u6 Z651 6),Z3385,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1376,(R Z1903 u69 69),Z2697⟩,⟨⟨Z863,Z3933,Z863,Z863⟩,Z1478,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3096,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2424⟩,⟨⟨Z516,(R Z3258 u123 123),Z516,Z516⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1780,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z706 7),Z3524,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u7 Z1978 7),Z2750⟩,⟨⟨Z897,Z3951,Z897,Z897⟩,Z1509,(R (R Z2217 u108 108) u123 123),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2918 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3977,Z939,Z939⟩,Z1533,Z2327⟩,⟨⟨(R u1 Z370 1),(R u121 Z3138 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨Z567,(R u120 Z3299 120),Z567,Z567⟩,⟨Z1312,Z4156,Z1312,Z1312⟩,Z1828,Z2655⟩,⟨⟨(R u112 Z772 112),Z3888,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1418,(R u112 Z2048 112),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2947 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u148 148),Z3995,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1562,(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨Z448,(R Z3183 u190 190),Z448,Z448⟩,⟨(R u71 Z1155 71),Z4076,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1696,Z2542⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,Z1354,Z1880,Z2682⟩,⟨⟨(R u65 Z832 65),Z3913,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1458,(R u121 Z2106 121),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3052,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,Z1582,(R u112 Z2410 112)⟩,⟨⟨Z484,(R Z3233 u191 191),Z484,Z484⟩,⟨Z1210,Z4097,Z1210,Z1210⟩,Z1749,Z2586⟩,⟨⟨(R u70 Z668 70),Z3424,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u70 Z1935 70),(R Z2722 u181 181)⟩,⟨⟨Z875,Z3937,Z875,Z875⟩,Z1482,Z2179,Z2850⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4035,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1618,(R u112 Z2463 112)⟩,⟨⟨Z525,(R Z3263 u123 123),Z525,Z525⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1789,Z2623⟩,⟨⟨(R u71 Z720 71),Z3613,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u71 Z1994 71),Z2758⟩,⟨⟨Z903,Z3955,Z903,Z903⟩,Z1513,(R Z2222 u123 123),(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2925 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z948,Z3981,Z948,Z948⟩,Z1538,Z2339⟩,⟨⟨(R u65 Z402 65),(R u121 Z3148 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1644 1),(R u57 Z2503 57)⟩,⟨⟨(R Z577 u108 108),Z3303,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1320 u122 122),Z4161,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1837,Z2662⟩,⟨⟨(R u112 Z781 112),Z3896,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1422,Z2064,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2953 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z4002,Z983,Z983⟩,Z1566,(R u106 Z2372 106)⟩,⟨⟨(R u106 Z454 106),Z3194,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1174,Z4081,Z1174,Z1174⟩,(R u106 Z1721 106),(R Z2562 u178 178)⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,Z1362,Z1886,(R u120 Z2686 120)⟩,⟨⟨Z840,Z3921,Z840,Z840⟩,Z1465,(R u106 Z2150 106),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3069,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1586,(R u112 Z2414 112)⟩,⟨⟨Z501,Z3241,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4103,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1760,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,(R u70 Z1944 70),Z2736⟩,⟨⟨Z882,Z3943,Z882,Z882⟩,Z1488,(R Z2193 u171 171),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3110 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1622,(R u112 Z2470 112)⟩,⟨⟨Z535,Z3271,Z535,Z535⟩,⟨(R Z1290 u154 154),Z4134,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1797,Z2632⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,(R u71 Z2002 71),Z2770⟩,⟨⟨Z916,Z3961,Z916,Z916⟩,Z1518,Z2243,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u57 Z2929 57) u185 185),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3985,Z952,Z952⟩,Z1545,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z409 65),Z3158,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),Z4065,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1675 65),(R u121 Z2523 121)⟩,⟨⟨Z590,(R u120 (R u112 Z3307 112) 120),Z590,Z590⟩,Z1330,Z1848,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1426,(R u57 Z2081 57),Z2806⟩⟩,⟨⟨⟨Z163,(R u57 Z3002 57),Z163,Z163⟩,⟨Z992,Z4006,Z992,Z992⟩,Z1571,Z2394⟩,⟨⟨(R u106 Z463 106),(R Z3206 u122 122),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u120 Z1193 120),Z4087,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u106 Z1727 106),(R Z2566 u178 178)⟩,⟨⟨(R Z632 u69 69),Z3378,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1372 u123 123),Z1895,(R u120 Z2690 120)⟩,⟨⟨Z854,Z3927,Z854,Z854⟩,Z1471,(R (R u106 Z2165 106) u108 108),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3075 u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4026,Z1041,Z1041⟩,(R Z1609 u160 160),Z2419⟩,⟨⟨Z507,Z3251,Z507,Z507⟩,⟨(R u57 Z1232 57),Z4108,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1774,Z2601⟩,⟨⟨Z686,Z3501,Z686,Z686⟩,Z1388,(R u70 Z1950 70),Z2745⟩,⟨⟨Z892,Z3947,Z892,Z892⟩,Z1497,Z2207,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1626,(R u112 Z2477 112)⟩,⟨⟨(R Z552 u140 140),Z3291,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R Z1294 u154 154),Z4139,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1803,(R Z2642 u123 123)⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,Z1410,Z2011,(R u120 Z2781 120)⟩,⟨⟨Z925,Z3967,Z925,Z925⟩,Z1523,Z2311,(R u120 Z2908 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2915 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3974,Z933,Z933⟩,Z1530,Z2324⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3132 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4051,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1634,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z558,(R u112 Z3296 112),Z558,Z558⟩,⟨Z1306,Z4152,Z1306,Z1306⟩,(R Z1824 u164 164),Z2649⟩,⟨⟨(R Z763 u48 48),Z3866,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1415,(R u112 Z2042 112),Z2786⟩⟩,⟨⟨⟨Z88,(R u121 Z2943 121),Z88,Z88⟩,⟨(R Z974 u148 148),Z3990,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1552,Z2363⟩,⟨⟨Z424,(R Z3180 u190 190),Z424,Z424⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1685 65),(R u121 Z2532 121)⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,(R Z1348 u155 155),Z1864,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z826 65),Z3910,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1453 u157 157),(R u121 (R u106 Z2100 106) 121),Z2821⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3013 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,Z1578,Z2401⟩,⟨⟨Z478,Z3219,Z478,Z478⟩,⟨(R u120 Z1202 120),Z4093,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1742,Z2579⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R Z1904 u69 69),Z2700⟩,⟨⟨Z868,Z3934,Z868,Z868⟩,Z1479,Z2170,Z2846⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4032,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,Z2425⟩,⟨⟨Z519,(R Z3259 u123 123),Z519,Z519⟩,⟨(R u121 Z1255 121),Z4125,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1783,(R Z2618 u179 179)⟩,⟨⟨(R Z709 u143 143),Z3545,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1393,(R u71 Z1988 71),Z2751⟩,⟨⟨Z898,Z3952,Z898,Z898⟩,Z1510,(R (R Z2219 u108 108) u123 123),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2919 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3978,Z942,Z942⟩,Z1534,Z2328⟩,⟨⟨(R u1 Z376 1),(R u121 Z3142 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4057,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨Z574,(R u112 Z3300 112),Z574,Z574⟩,⟨(R Z1317 u122 122),Z4157,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1829,Z2656⟩,⟨⟨(R u112 Z775 112),Z3889,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1419,(R u120 Z2049 120),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2948 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z3996,Z980,Z980⟩,Z1563,(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨Z450,(R Z3184 u190 190),Z450,Z450⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1699,Z2545⟩,⟨⟨Z618,Z3325,Z618,Z618⟩,Z1356,Z1881,Z2683⟩,⟨⟨(R u65 Z834 65),Z3914,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1459,(R u121 Z2107 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3057,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4017,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1583,(R u112 Z2411 112)⟩,⟨⟨Z490,(R Z3234 u191 191),Z490,Z490⟩,⟨Z1216,Z4099,Z1216,Z1216⟩,Z1751,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3425,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R u70 Z1938 70),(R Z2726 u181 181)⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,Z1485,Z2181,Z2858⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3104 u108 108) u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1619,(R u112 Z2464 112)⟩,⟨⟨Z526,Z3264,Z526,Z526⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1794,Z2626⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u71 Z1997 71),Z2760⟩,⟨⟨Z905,Z3956,Z905,Z905⟩,Z1514,Z2231,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨Z949,Z3982,Z949,Z949⟩,Z1541,(R (R Z2351 u42 42) u48 48)⟩,⟨⟨(R u65 Z403 65),(R u121 Z3149 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1127 7),Z4062,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1649 1),(R u121 Z2516 121)⟩,⟨⟨(R Z578 u108 108),(R u120 (R u112 Z3304 112) 120),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1321 u122 122),Z4165,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1841,Z2663⟩,⟨⟨(R u112 Z784 112),Z3897,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1423,(R u57 Z2076 57),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2955 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z4003,Z984,Z984⟩,Z1567,(R u106 Z2374 106)⟩,⟨⟨(R u106 Z457 106),Z3199,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R Z1186 u56 56),Z4083,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1722,(R Z2563 u178 178)⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z1889,Z2687⟩,⟨⟨Z845,Z3922,Z845,Z845⟩,Z1466,(R u106 Z2152 106),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3072,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1587,(R u112 Z2415 112)⟩,⟨⟨Z503,Z3245,Z503,Z503⟩,⟨(R u57 Z1226 57),Z4104,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1763,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,(R u70 Z1946 70),Z2738⟩,⟨⟨Z884,Z3944,Z884,Z884⟩,Z1492,(R Z2194 u171 171),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3111 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1623,(R u112 Z2471 112)⟩,⟨⟨Z540,Z3277,Z540,Z540⟩,⟨(R Z1291 u154 154),Z4135,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1798,Z2636⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,(R u71 Z2003 71),Z2771⟩,⟨⟨Z919,Z3962,Z919,Z919⟩,Z1519,(R (R Z2245 u42 42) u48 48),(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2939 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z3986,Z953,Z953⟩,Z1546,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z411 65),Z3169,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4067,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1676 65),(R u121 Z2525 121)⟩,⟨⟨Z596,(R u120 Z3308 120),Z596,Z596⟩,(R Z1344 u155 155),(R Z1849 u108 108),Z2675⟩,⟨⟨(R u1 Z804 1),Z3904,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1427,(R u57 Z2083 57),Z2817⟩⟩,⟨⟨⟨Z187,(R u57 Z3003 57),Z187,Z187⟩,⟨Z994,Z4009,Z994,Z994⟩,Z1572,Z2395⟩,⟨⟨(R u106 Z466 106),(R Z3207 u122 122),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1194,Z4088,Z1194,Z1194⟩,(R u106 Z1730 106),(R Z2567 u178 178)⟩,⟨⟨Z633,Z3380,Z633,Z633⟩,(R Z1373 u123 123),(R Z1900 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z856,Z3928,Z856,Z856⟩,Z1475,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3076 u188 188),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4027,Z1043,Z1043⟩,(R Z1610 u160 160),Z2420⟩,⟨⟨Z510,Z3252,Z510,Z510⟩,⟨(R u121 Z1246 121),Z4110,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1775,Z2604⟩,⟨⟨(R u7 Z694 7),Z3505,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R u70 Z1951 70),Z2747⟩,⟨⟨Z894,Z3948,Z894,Z894⟩,Z1499,Z2209,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3118 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4047,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1627,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R Z553 u140 140),(R u120 Z3292 120),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R Z1295 u154 154),Z4147,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1808,(R Z2644 u123 123)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,Z1411,(R (R Z2035 u48 48) u56 56),(R u120 Z2782 120)⟩,⟨⟨Z926,Z3968,Z926,Z926⟩,Z1525,Z2312,(R u120 Z2909 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453518 ok2453518)
