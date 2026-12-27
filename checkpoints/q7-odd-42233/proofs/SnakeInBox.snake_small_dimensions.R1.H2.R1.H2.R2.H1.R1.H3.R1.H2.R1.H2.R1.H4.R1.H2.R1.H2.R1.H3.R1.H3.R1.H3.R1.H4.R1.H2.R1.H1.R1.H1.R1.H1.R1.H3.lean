import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1977156 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 55530236715075) (lf 136905372803301) (lf 524295)) (node (lf 7822122132367603810436) (lf 1695823) (lf 9372026984762366017742) (lf 125356405981236)) (node (lf 56628540153895) (lf 123709622493337) (lf 139104060407996) (lf 138552693194836)) (node (lf 3691421737) (lf 123710025179345) (lf 3424599) (lf 3691421737))) (node (node (lf 1351813) (lf 8412670172896167501956) (lf 1071985919098699946) (lf 327697)) (node (lf 120409073885339) (lf 132506252353737) (lf 1085498367650955440) (lf 15704342582)) (node (lf 1053944579064422562) (lf 999920078253801626) (lf 8523817025) (lf 139652607492186)) (node (lf 94905178124558541550665754) (lf 15504023779) (lf 3506535) (lf 94905178124558541550665754))) (node (node (lf 1302663) (lf 99135754527527676485877768) (lf 139104396091621) (lf 119856968712216)) (node (lf 1302559) (lf 118761551593620) (lf 7852564533) (lf 138550948364346)) (node (lf 16040468655) (lf 121510733455517) (lf 3219847) (lf 138553901154406)) (node (lf 103916399665325) (lf 130307766132933) (lf 3219847) (lf 103916399665325))) (node (node (lf 10403094675) (lf 129207314800843) (lf 132507192090855) (lf 15033172008)) (node (lf 15235063971) (lf 48934106603545) (lf 8389615723) (lf 119860189937736)) (node (lf 3691405331) (lf 123710025195735) (lf 3522875) (lf 3691405331)) (node (lf 140200551866527) (lf 1908841) (lf 14228168788) (lf 140200551866527)))) (node (node (node (lf 1204359) (lf 97926681079912863791333380) (lf 9150666052579048063176) (lf 14362402902)) (node (lf 47832447049751) (lf 13893198023) (lf 9372026984762097385646) (lf 136351522422836)) (node (lf 95668720124038) (lf 136904298930377) (lf 140203773386943) (lf 125358687682646)) (node (lf 8120705079) (lf 1013431976714764448) (lf 3391835) (lf 8120705079))) (node (node (lf 1237127) (lf 56630687948871) (lf 68726792478821) (lf 1187894)) (node (lf 837756402579759250) (lf 6107603027) (lf 974931) (lf 17046683702)) (node (lf 12684992683) (lf 53332555817045) (lf 8389599345) (lf 131956428636256)) (node (lf 103916399648923) (lf 15772475619) (lf 3457387) (lf 103916399648923))) (node (node (lf 1695903) (lf 128107668906183) (lf 139104127590573) (lf 131951596797976)) (node (lf 14966595743) (lf 103367511432038939215151174) (lf 8523800663) (lf 14362001472)) (node (lf 12819226791) (lf 139103322218653) (lf 3416479) (lf 138554169589866)) (node (lf 139100906021021) (lf 1044961022799544484) (lf 3383707) (lf 139100906021021))) (node (node (lf 12013756563) (lf 1679437) (lf 140203907735783) (lf 16107044904)) (node (lf 8338730055520019054755) (lf 53332287332425) (lf 8523833435) (lf 128656283091016)) (node (lf 12550824099) (lf 140202833862871) (lf 3342661) (lf 12550824099)) (node (lf 1144019321196232862) (lf 62129454243881) (lf 15436128358) (lf 1144019321196232862)))) (node (node (node (lf 1597587) (lf 125908377182403) (lf 1117024664621465800) (lf 15436144742)) (node (lf 7969714099905612644488) (lf 16040714439) (lf 132507192074449) (lf 524342)) (node (lf 102815948431523) (lf 8265118743802991411352) (lf 140203706269886) (lf 136353804124246)) (node (lf 4362510377) (lf 1859683) (lf 3375461) (lf 4362510377))) (node (node (lf 684626317392527492) (lf 127007486173379) (lf 139104396091627) (lf 16912449553)) (node (lf 10805813403) (lf 1744981) (lf 111830139851395718072385586) (lf 117660227125306)) (node (lf 12684992677) (lf 68725718605909) (lf 8389533761) (lf 126459138850916)) (node (lf 855787295844221098) (lf 15772442787) (lf 3391859) (lf 855787295844221098))) (node (node (lf 1187977) (lf 128107668971721) (lf 9298240007368015970476) (lf 12080021544)) (node (lf 12819095703) (lf 122610110881991) (lf 7986667575) (lf 15435874368)) (node (lf 132503030849709) (lf 9298167940976408625308) (lf 3178765) (lf 139654083887216)) (node (lf 1135011022429913260) (lf 108203214782563847118798918) (lf 10201636888) (lf 1135011022429913260))) (node (node (lf 46732801155093) (lf 15906480331) (lf 140203907735727) (lf 12080037940)) (node (lf 55528357437477) (lf 119311441764553) (lf 8255135803) (lf 139651399532616)) (node (lf 103915996995749) (lf 140202699612367) (lf 3342673) (lf 103915996995749)) (node (lf 13356277955) (lf 57731139051561) (lf 16912523388) (lf 13356277955)))) (node (node (node (lf 303109) (lf 7822338331541218279556) (lf 1071986469458690250) (lf 16912449543)) (node (lf 1269787) (lf 101553901350691461298487312) (lf 1085498367919587536) (lf 14630469686)) (node (lf 129205167055019) (lf 122610379350171) (lf 8523849825) (lf 125358956118106)) (node (lf 4362412057) (lf 6913024067) (lf 3359079) (lf 4362412057))) (node (node (lf 1679517) (lf 8486430125394151096454) (lf 130307900350669) (lf 10201071640)) (node (lf 14832378013) (lf 119311307415701) (lf 8389566565) (lf 126456320278586)) (node (lf 1433647) (lf 139103322218715) (lf 8120967233) (lf 139653278580836)) (node (lf 855786745484361882) (lf 107598382910851810972958756) (lf 3539315) (lf 855786745484361882))) (node (node (lf 1204243) (lf 120410416455883) (lf 69826572574827) (lf 13422362664)) (node (lf 1008894837821505680) (lf 122060220711062) (lf 2040024) (lf 16912449600)) (node (lf 1466419) (lf 69825498701911) (lf 3244303) (lf 1466419)) (node (lf 35738356244535) (lf 1071984270166999206) (lf 1089590) (lf 35738356244535))) (node (node (lf 117110136283283) (lf 14832738501) (lf 140203773485263) (lf 116560312827956)) (node (lf 125906229502117) (lf 136903762043081) (lf 139104127525053) (lf 125358553464916)) (node (lf 846776247694688404) (lf 8265145767599913156766) (lf 3473749) (lf 846776247694688404)) (node (lf 15235342531) (lf 128108608659657) (lf 1105960) (lf 15235342531))))) (node (node (node (node (lf 1204357) (lf 55531042021443) (lf 132506789388489) (lf 1105984)) (node (lf 7822230220957683957892) (lf 6376005711) (lf 9372026984762366017710) (lf 126455917625396)) (node (lf 56628540137507) (lf 136903762026697) (lf 2089087) (lf 139652204838996)) (node (lf 8120623157) (lf 123710025113761) (lf 3473751) (lf 8120623157))) (node (node (lf 1613957) (lf 1630279) (lf 1941613) (lf 1187880)) (node (lf 120407194820755) (lf 8265082710607389065360) (lf 1085497268139327664) (lf 16107044918)) (node (lf 1417261) (lf 120960977551514) (lf 8523751521) (lf 125359358771296)) (node (lf 105016045559987) (lf 15772459235) (lf 3539303) (lf 105016045559987))) (node (node (lf 1433735) (lf 99135754527527676485861384) (lf 139104396091597) (lf 123155503644696)) (node (lf 10805829787) (lf 120960574849172) (lf 7852433461) (lf 139650460008506)) (node (lf 11745452199) (lf 139103053766861) (lf 3227907) (lf 139653412798566)) (node (lf 103916399665309) (lf 128108474179749) (lf 3375485) (lf 103916399665309))) (node (node (lf 12013707411) (lf 129207314768067) (lf 140203907735787) (lf 15301640232)) (node (lf 11476983971) (lf 53332287348809) (lf 8389615707) (lf 123158724870216)) (node (lf 12550840499) (lf 123710025195727) (lf 3277117) (lf 12550840499)) (node (lf 105015844126878) (lf 57731273498697) (lf 14362386518) (lf 105015844126878)))) (node (node (node (lf 1335431) (lf 117111478853827) (lf 1117024664621465828) (lf 14630838362)) (node (lf 711652314142883974) (lf 14966972619) (lf 9372022478413690945710) (lf 138550545711156)) (node (lf 126455045701766) (lf 136904298930329) (lf 17114710238) (lf 126458199326806)) (node (lf 3691323417) (lf 1013431976714698912) (lf 3440987) (lf 3691323417))) (node (node (lf 1368199) (lf 118210990497987) (lf 68727060930661) (lf 524305)) (node (lf 981871590655615122) (lf 6107619411) (lf 974899) (lf 12482773050)) (node (lf 15906218155) (lf 68725987057755) (lf 8389599329) (lf 136354475212896)) (node (lf 105015911276715) (lf 15504007363) (lf 3285391) (lf 105015911276715))) (node (node (lf 1695919) (lf 128107132035269) (lf 9298240007368016167116) (lf 136349643374616)) (node (lf 10671579287) (lf 103367511432038939215151126) (lf 8523800631) (lf 14630469696)) (node (lf 16040452263) (lf 139103053717709) (lf 3482023) (lf 139653681234026)) (node (lf 139100905971885) (lf 1062975421309026468) (lf 3408255) (lf 139100905971885))) (node (node (lf 801725406134829203) (lf 5436448837) (lf 132507192058063) (lf 16643981352)) (node (lf 1351717) (lf 53332287332377) (lf 8523833403) (lf 131954818023496)) (node (lf 12550824083) (lf 140202833862863) (lf 3375433) (lf 12550824083)) (node (lf 139650795946142) (lf 57731273269289) (lf 15704563818) (lf 139650795946142)))) (node (node (node (lf 1597603) (lf 117111747322053) (lf 1925227) (lf 15704580202)) (node (lf 972861642219094152) (lf 16040845519) (lf 132507192074417) (lf 13422362678)) (node (lf 129204227498147) (lf 104576584825608357357961290) (lf 140203706269886) (lf 138552827412566)) (node (lf 4362510361) (lf 6913040483) (lf 3391845) (lf 4362510361))) (node (node (lf 900799099506311300) (lf 127008023044291) (lf 132507057873101) (lf 10200875032)) (node (lf 10537361557) (lf 102762974726248130400632900) (lf 1859763) (lf 119859250413626)) (node (lf 15906218149) (lf 68725987057749) (lf 8389402689) (lf 128658162139236)) (node (lf 855787295844221082) (lf 8634112179769926238370) (lf 3424627) (lf 855787295844221082))) (node (node (lf 1319057) (lf 7969930299079227113608) (lf 9298226494919463764140) (lf 442408)) (node (lf 14966579351) (lf 122060287959238) (lf 2039929) (lf 15704342592)) (node (lf 97318457409680) (lf 1826911) (lf 3195149) (lf 138555109113976)) (node (lf 1135011022429913244) (lf 108203214782563847118798886) (lf 327685) (lf 1135011022429913244))) (node (node (lf 117108257235091) (lf 14027432133) (lf 140203773485287) (lf 102266661453876)) (node (lf 55528894308389) (lf 136903762043093) (lf 2072701) (lf 117661971955796)) (node (lf 103366241173668) (lf 140202699612319) (lf 3375445) (lf 103366241173668)) (node (lf 13624713411) (lf 62129453998121) (lf 17046741118) (lf 13624713411)))) (node (node (node (lf 565253) (lf 8412634141899923931268) (lf 1071986469458690218) (lf 16912539772)) (node (lf 32437539397651) (lf 132506252353743) (lf 1085498367919587504) (lf 15033172022)) (node (lf 129205167022243) (lf 122610245001371) (lf 8523849793) (lf 126458467762266)) (node (lf 8120705065) (lf 6913024035) (lf 3408231) (lf 8120705065))) (node (node (lf 1679533) (lf 8486466157489772093574) (lf 130307900350637) (lf 109961363914776)) (node (lf 12684861589) (lf 121510330671253) (lf 8389566549) (lf 128655343566906)) (node (lf 11879702699) (lf 123709890977949) (lf 7584096321) (lf 128658296356966)) (node (lf 1548349) (lf 107598678058756990325784612) (lf 3252619) (lf 1548349))) (node (node (lf 1543675923) (lf 120410282221763) (lf 62129856929839) (lf 14227767336)) (node (lf 1335331) (lf 1777753) (lf 16712007896) (lf 17046683712)) (node (lf 3691421747) (lf 53332690001951) (lf 3326223) (lf 3691421747)) (node (lf 69823350956091) (lf 1044962122311188646) (lf 524293) (lf 69823350956091))) (node (node (lf 117110136316053) (lf 15906480325) (lf 140203773485231) (lf 117659824472116)) (node (lf 810742502000967812) (lf 136903762043033) (lf 16980476124) (lf 126458065109076)) (node (lf 103366241058964) (lf 9371954918370892693662) (lf 3490133) (lf 103366241058964)) (node (lf 15235375299) (lf 136905372803303) (lf 12080701492) (lf 15235375299))))) (node (node (node (node (lf 1335429) (lf 55531042054213) (lf 136904835899593) (lf 13422878792)) (node (lf 47832447000599) (lf 14966989007) (lf 8855513644349823500462) (lf 128654940913716)) (node (lf 56628540203047) (lf 119311307448473) (lf 8523735135) (lf 119861129461846)) (node (lf 4362526761) (lf 1013431976714764496) (lf 3490135) (lf 4362526761))) (node (node (lf 188423) (lf 56630687899719) (lf 62129722712165) (lf 12080783412)) (node (lf 120409073901723) (lf 8855378520966094717072) (lf 974965) (lf 16643981366)) (node (lf 11879686315) (lf 122060489179290) (lf 8523751489) (lf 126458870415456)) (node (lf 105016045559979) (lf 15369789635) (lf 3391851) (lf 105016045559979))) (node (node (lf 1695879) (lf 128106595147973) (lf 139104396091565) (lf 125354526933016)) (node (lf 10805829783) (lf 1761367) (lf 8121147447) (lf 13422362688)) (node (lf 12819226795) (lf 139103053766813) (lf 3326211) (lf 131957099724906)) (node (lf 139100906021045) (lf 1062977070778040516) (lf 3416479) (lf 139100906021045))) (node (node (lf 10403111059) (lf 981897982156300482) (lf 132507192090831) (lf 15435874344)) (node (lf 12013854883) (lf 53332287348761) (lf 8389615675) (lf 125357748158536)) (node (lf 12148170915) (lf 140202833862875) (lf 3350935) (lf 12148170915)) (node (lf 139650796044462) (lf 57731273498665) (lf 15033475168) (lf 139650796044462)))) (node (node (node (lf 1597575) (lf 125907571876035) (lf 1080992019110461640) (lf 15033491552)) (node (lf 963857191810515078) (lf 16040714443) (lf 1974385) (lf 139650057355316)) (node (lf 102816082665643) (lf 136903761928345) (lf 17114710206) (lf 128657222615126)) (node (lf 8120623145) (lf 1013431976446263456) (lf 3490139) (lf 8120623145))) (node (node (lf 1630343) (lf 127007083520195) (lf 68726792429645) (lf 1187904)) (node (lf 1946378261) (lf 5839151171) (lf 811091) (lf 109963645616186)) (node (lf 11879686309) (lf 53332555816989) (lf 8389599297) (lf 138553498501216)) (node (lf 105015911276699) (lf 15504007331) (lf 3482023) (lf 105015911276699))) (node (node (lf 927837191354318982) (lf 128107668906181) (lf 9298240007368016167084) (lf 138548666662936)) (node (lf 12819095707) (lf 103367511405016791359471638) (lf 7986798679) (lf 15033172032)) (node (lf 16040583343) (lf 139103053717661) (lf 3514795) (lf 136355548954736)) (node (lf 139100905971869) (lf 1062977070777794724) (lf 3441023) (lf 139100905971869))) (node (node (lf 1220629) (lf 13758980293) (lf 132507192058031) (lf 16912449576)) (node (lf 55528088969251) (lf 48933972287513) (lf 8255266907) (lf 136352864600136)) (node (lf 837768498751226002) (lf 122610245099727) (lf 3408201) (lf 837768498751226002)) (node (lf 1144019321196232862) (lf 62129454227529) (lf 16107217008) (lf 1144019321196232862)))) (node (node (node (lf 873787397950718084) (lf 125908377215173) (lf 109412288176133265261609034) (lf 16107233392)) (node (lf 972865490711134344) (lf 8781650092566125297862) (lf 132507057856721) (lf 14227767350)) (node (lf 129205167038635) (lf 104576584825608357357961242) (lf 8523849849) (lf 139652339056726)) (node (lf 8120705077) (lf 7181475939) (lf 3424613) (lf 8120705077))) (node (node (lf 9887797121271134814212) (lf 127008023109831) (lf 132507057873069) (lf 98966247473176)) (node (lf 12684861595) (lf 102762974726248130400632852) (lf 1851570) (lf 123157785346106)) (node (lf 15906349229) (lf 123709890978005) (lf 8121098337) (lf 131956697071716)) (node (lf 855787295844155546) (lf 107598678076773038304280644) (lf 3473779) (lf 855787295844155546))) (node (node (lf 1450129) (lf 1663051) (lf 1957999) (lf 12482723880)) (node (lf 14966841503) (lf 122060287959190) (lf 16712007896) (lf 16107044928)) (node (lf 131953275027600) (lf 53332690034775) (lf 3260685) (lf 139654620758136)) (node (lf 1135011022429847708) (lf 108203214755541699262988326) (lf 1089576) (lf 1135011022429847708))) (node (node (lf 99516339626131) (lf 14832771277) (lf 131407411994831) (lf 12080119860)) (node (lf 99517413499043) (lf 119311441764505) (lf 8389501021) (lf 119860995244116)) (node (lf 103366241173652) (lf 140202699579599) (lf 3391829) (lf 103366241173652)) (node (lf 15235326147) (lf 132506789404901) (lf 10201653272) (lf 15235326147)))) (node (node (node (lf 1122437) (lf 8412670170696942895236) (lf 1071986469458493610) (lf 17046757502)) (node (lf 50031738724379) (lf 123709085556937) (lf 8892402629997261095088) (lf 15301640246)) (node (lf 837765199746654370) (lf 122060556427466) (lf 8523817073) (lf 128657491050586)) (node (lf 8120705049) (lf 7181459523) (lf 3424615) (lf 8120705049))) (node (node (lf 918828892453732484) (lf 1646665) (lf 139104127639757) (lf 116558433779736)) (node (lf 14832345237) (lf 120960776315076) (lf 8389566517) (lf 131953878499386)) (node (lf 11879702695) (lf 121510733455565) (lf 3162371) (lf 131956831289446)) (node (lf 68723839311931) (lf 107598678076773038304034852) (lf 3449251) (lf 68723839311931))) (node (node (lf 82814444134824463330082835) (lf 129207314784459) (lf 69826572574823) (lf 14362001448)) (node (lf 11208532131) (lf 53332287348821) (lf 16712007896) (lf 116561655005256)) (node (lf 3959857203) (lf 69825364451415) (lf 3522835) (lf 3959857203)) (node (lf 69823216705591) (lf 1071984270166769830) (lf 1089600) (lf 69823216705591))) (node (node (lf 117110136348821) (lf 15906611405) (lf 140203773452495) (lf 119858847760436)) (node (lf 1026915284114751620) (lf 123709622493385) (lf 16980476092) (lf 128657088397396)) (node (lf 93696104730988573316399126) (lf 1843297) (lf 3359063) (lf 93696104730988573316399126)) (node (lf 1017924579749298371) (lf 132506789404873) (lf 442375) (lf 1017924579749298371))))) (node (node (node (node (lf 1597573) (lf 55531042086981) (lf 136905372803273) (lf 14228185172)) (node (lf 47832446984211) (lf 16040730831) (lf 9372026984762365821102) (lf 131953475846196)) (node (lf 127005338427555) (lf 136903762026649) (lf 115457101795695841518534718) (lf 123159664394326)) (node (lf 4362526745) (lf 8302034753247350751392) (lf 3359067) (lf 4362526745))) (node (node (lf 1122439) (lf 56630687883331) (lf 68727060930667) (lf 442385)) (node (lf 120409073868947) (lf 5839167571) (lf 958563) (lf 16912449590)) (node (lf 11611234469) (lf 1810525) (lf 8523620417) (lf 128657893703776)) (node (lf 105016045559963) (lf 15369789603) (lf 3441003) (lf 105016045559963))) (node (node (lf 1433759) (lf 119311039013063) (lf 139104127590605) (lf 126454038577176)) (node (lf 12819112095) (lf 52232641470487) (lf 8523800679) (lf 14227767360)) (node (lf 16040452267) (lf 139103322218701) (lf 3350935) (lf 136355146301546)) (node (lf 139100906021037) (lf 1062977070778040484) (lf 3441021) (lf 139100906021037))) (node (node (lf 12013723795) (lf 1053955576194228418) (lf 132507192090799) (lf 15704342568)) (node (lf 15235113123) (lf 48934106505241) (lf 8523833451) (lf 126457259802696)) (node (lf 12148170899) (lf 123710025195679) (lf 3547567) (lf 12148170899)) (node (lf 139650796044446) (lf 62129454243913) (lf 15301910628) (lf 139650796044446)))) (node (node (node (lf 1335443) (lf 117111747289283) (lf 1117020816129425608) (lf 15301927012)) (node (lf 720660063086346376) (lf 14966972615) (lf 132507192107241) (lf 12482723894)) (node (lf 129204361732267) (lf 9150593986187843240136) (lf 17114579134) (lf 131955757547606)) (node (lf 8120623129) (lf 1013430876934635680) (lf 3514795) (lf 8120623129))) (node (node (lf 40134926082057) (lf 118211393167559) (lf 68726792429613) (lf 15033573472)) (node (lf 4093878299) (lf 5839151123) (lf 679987) (lf 116560715481146)) (node (lf 12685025453) (lf 51133398294605) (lf 8389533793) (lf 139653010145376)) (node (lf 105015911211163) (lf 15772442819) (lf 3359091) (lf 105015911211163))) (node (node (lf 663569) (lf 128106595131529) (lf 8855504637150434525356) (lf 139648178307096)) (node (lf 14966579355) (lf 103367511432038939215052822) (lf 7986798647) (lf 15301640256)) (node (lf 8781505959783715651750) (lf 8265136760400524181660) (lf 3383707) (lf 138554572243056)) (node (lf 851282596235411612) (lf 1892455) (lf 3473791) (lf 851282596235411612))) (node (node (lf 46731190509587) (lf 14832738507) (lf 140203907735759) (lf 17046683688)) (node (lf 55528894275619) (lf 53332287234073) (lf 8255266875) (lf 138551887888456)) (node (lf 1482805) (lf 140202699612375) (lf 3490121) (lf 1482805)) (node (lf 5033730115) (lf 62129454227497) (lf 16644087928) (lf 5033730115)))) (node (node (node (lf 172037) (lf 125908377247941) (lf 131407411962059) (lf 16644104312)) (node (lf 972865490711117960) (lf 62128917192777) (lf 132506789224625) (lf 14362001462)) (node (lf 102816082649251) (lf 122610379350219) (lf 8523849841) (lf 123159932829786)) (node (lf 3557105689) (lf 7181492323) (lf 3457381) (lf 3557105689))) (node (node (lf 1417373) (lf 7896134315035445444742) (lf 139104127639781) (lf 10200989720)) (node (lf 14832345243) (lf 121510599237829) (lf 8121131093) (lf 125356808634426)) (node (lf 8707709976289488486564) (lf 123709890977997) (lf 8121098305) (lf 138553766936676)) (node (lf 846779546229620890) (lf 107598678076773038304280612) (lf 3506547) (lf 846779546229620890))) (node (node (lf 1712273) (lf 58829979623499) (lf 62129856929895) (lf 524328)) (node (lf 725166411895472272) (lf 118761685827734) (lf 2040040) (lf 16643981376)) (node (lf 131953275011216) (lf 69825498701915) (lf 3211535) (lf 139654889193596)) (node (lf 1135011022027194524) (lf 1071984270166999238) (lf 12080685108) (lf 1135011022027194524))) (node (node (lf 117108525670547) (lf 15906513101) (lf 131407411994799) (lf 109963242962996)) (node (lf 125906229436579) (lf 136904298930391) (lf 114852565098911132447113276) (lf 123159530176596)) (node (lf 99517749035156) (lf 140202699579551) (lf 3424597) (lf 99517749035156)) (node (lf 13624729795) (lf 136904835916005) (lf 327687) (lf 13624729795)))) (node (node (node (lf 1220741) (lf 8412670172895966150788) (lf 1062978719843958954) (lf 10201735192)) (node (lf 120407194837147) (lf 132506252353741) (lf 1085498367919390896) (lf 15435874358)) (node (lf 1053937981860438178) (lf 122060556427418) (lf 8523817057) (lf 138553095848026)) (node (lf 1531963) (lf 7181459491) (lf 3457383) (lf 1531963))) (node (node (lf 9961593105864873607174) (lf 99135754527523827993837576) (lf 139104127639725) (lf 117657945423896)) (node (lf 14832607389) (lf 120960776315028) (lf 7852564565) (lf 136351925076026)) (node (lf 12819243183) (lf 139103053766869) (lf 3195139) (lf 136354877866086)) (node (lf 95507501207548606221221916) (lf 128108474425541) (lf 3187075) (lf 95507501207548606221221916))) (node (node (lf 10134659219) (lf 120410416439491) (lf 69826438324327) (lf 14630469672)) (node (lf 11476967587) (lf 48934106603593) (lf 8523849851) (lf 117661166649416)) (node (lf 3959873587) (lf 69825364418591) (lf 3522871) (lf 3959873587)) (node (lf 140200551866543) (lf 1071983720075411622) (lf 13422862408) (lf 140200551866543))) (node (node (lf 6641530511650192507012) (lf 8707854109071898132676) (lf 140203773452463) (lf 123157382692916)) (node (lf 1026919682161262724) (lf 136904298930389) (lf 16980345020) (lf 131955623329876)) (node (lf 4362526773) (lf 123710025212113) (lf 3408215) (lf 4362526773)) (node (lf 1613893) (lf 136904835915977) (lf 1105974) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p1977156 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a740c2866282e3188c1ba8171009907e625f8815084613e4221834f017a05e40758597076e08142c886e70dd21ab434985c9099e16bc2e0417186ee142c22a80d10f021eec31183750eea182c40e88190ffe0b5416c82db05f6088c3d4823903f212d40ac881709fa05c41e684d707c215b427d83270a9115b636786450332198a2a4c8150f3615b4329865f0cce196c26784bf07a215243c1456d8ade15d43d084bf0ad91e860cc86c68aeb0664362456d840a00bc2b6823e8adf18dc0c286388adb15b42b785c50b1e15d42d082b309520f423cdc6fb0e361b9c3238665055212fc102802f05661e6c11f47198f82196c25f88288c170dd431182c506de143c28587bb0f8a11c402680cd01a20c7c19282d9068620ca038c81d06ea206431182c502de01c41b7850f0a161f143ba8471009a03443ff4071903a1fb430580710c1e057620084d680e30dd4311857b103a1fb430583750c461dd441b87a105b60bcc17d84ff09fa0c9c22087310e321ccc35b882f0df21914154839702ba01c415a85730b9216bc3d784cf0d3920761ba862308d220143d883fb0a1a0ddc16883dd0f6700ac3d947ed86ea188c218846309fa14343f681a50eea107400687be8c170dd4311860b05e6207441b460b86ea188c305842309fa1e8440ec81f106a2072305c3751032188c416860b103f11c40ef850c8c17130440f860b10390dd61ba87728c17205430886050c16184c30385ff07c6209a416c83705e620643d084fd088210c421187d70f8220b241bc8190f4213f422084310846188c3d884d507c2123c285836f105a1f3400f802305811fa617482a90fd1206617c87a68f431fb4238846f08c6188c16288190f420dbc1a1850f0f8a013406680d1064a0b64419c1f704cd1e8640c80bf0c461fb42378471106600ec41a804d06ee143c06887a10f020d3a41ac603032217e2419c819017e05bc0e743cd88020f3240cc8190fd9207e0ae815b103d1fb63f684d6904b126c250844305451fb6311850d0a160dd41bb836906de0f841fd8401080e20840f1813f093e108c27c84310fda2094416c82f105a20c60ae815b0d1d20be26184c10df120b6416869d02fe1b3a416c829105706440c086909053194c40a86650cb2197c333865b104f133c411482585e60afa411c2050f060ed42a585b490431254151827509f5207e34785ff103b01343ba83770a1d206e30b804c903313ec40bc48f09ad1ffe3ff82d8902b0e4c1ca873a902702d4191481183e6099a407c3d10f720ed23f6c01f01760ef2164c4b10fda0b22406c01f00460b0a405c0bb039a0afc17986888b2f0acc2cb83ba9007133440145778b7a15da404c4730a1516562de85948abf159c2af480780d202a2402c4690a15200e16483d11003167c2c147ff8472004400981f90ffb05b425a455982ce12d201fc559007d1fee00880a70fc11fe624484188fef058c0d947f580f6025a3f7c7ef09691fce17d84d88fe3040425883d30a9315242d8459d8b7a16723f7c00f00220eca3f6c57f0b8a16c22a7c4cd054e089410282c90a9e0aca3f5c4d1010a0b2a3f4c20505651f9e15382b28fcb0a9c15a47e3867213fa3f0c26706491f7e13383228c5b117c1e846238c5a188c0c286288fbb08941ea47db88be0f4a3ecc10107a91f5e1fd84d68b8313bc0af84b08a7f170429f47d5840a0ed23e9c22505911f4610287cf876a165c15941d383e609b410f41d183a600dc0e847cd89fe13f41a683bc8f9711b408383d88f7f1de41324235846a1efa3e4c27904311f0e13c821e87df1f0c3e4865907de1b923e4c3f307da198a3e3c46d09411f16014802d05b218223e1c7350dd60fc433447c18f821b9c1f886648f830f8c1f286588ed70d143b547bf88d60f5a3dec13100791eee231850a8b0316f42c047b98f1a16422ccc22507a1156e1d184b48a8f00fc2a3855a8ad716642e4856a8f5307c411c4795814e06e2253c01b00321e521dec4430f510ee61dc84a707791ede1ba87b588fa142a2bdc50d0af6143a3d9c14900991ec61fd84d48f5f130c3c147ad86c20b523d5c56d0b2717142c947a9888a00f23d3c40709a91e96224803c8f470bcc26c47a185ee0da416a45498a92166a3cfc26306491e7619a831e8af70ddc238804c8a9b15342bd45978b2e16b42bc479b8ada1e662e285748f2f0dbc16c479587260eea3c9c3f709a91e462a6856e8f1f10dc27e42f185e20b5a3c6c5c90b311e2e13c803c8f1312fc10283ba8f0f0e4c1db4785861613623c1c4ed055212c23bcc26f0ef11e0617982d48efb0a443be477f872a10a420a477d829a01323bdc271025600f23bcc27109f51dde08681b48eeb07840ef804c8ee711bc28545578112021c2ab459f8b5a167a2abc103020a155c0004771814e0c7a3b7c69b0afa1b322a5c54b0b2d15f60c286608a9f153c2be476d875212d22a7c54f0ae51dae1a1803c8b7f072421f45538836108409a82710079150601a85410aa5154622b83d28a7b000401a853d0b7e15423aec75d0e5510fe21f843d00791da6130876786e20c723b2c2050dc51d8e26683d08aaf00fc29f85c10aad1d862ab803e8ebf07d40f984188ebb062434d475b8d22063432b47598312066a0cac1950d22066e0cd8652832b06340c486568307060c34881950ce1060e0c181890ce9) (q (ReplayFast.packedGroup 6 0x11243b54833861a1742416c2a70e2920ae2a78591076d205e415881690531cd422c8732904f1b4c22c86d4904b0e543864823861a1772410c6330326195a40ec3b10226106a40bc65702fe194a409c00d001200aa407c3a308760f2a121c02f0485079e27f81e709f5203621f84fc869b0cfc27f84fb026a20341a6880f086e111c01e80b501760c8c161881185161e82407c33f09fe13ec09a880d069a203c05d803d0ef20c8c0308608901f04d419f880d057e0b0c181827b043600f40f98812901711841eb47bf83061b5a1a5c4370f7e0d2c27d47ff8202184a3dfc449074613f409881290796106c20f8211051a1efa1a7c0bf069d1fbe3f786f705be1b8a3f7c2dd05c61b723e4c66f0f921a323f6c6510cea061433847db844a200a3ecc3f709ad1f461d083f707ad1f3e10881fc8f971a2c3e5866c8f9b0c1c26c47cb83221b623e4c1910db51f1635481d90db515a632f82098d96061434c4001841200042b447c382be19c23d7c1830cd61a240c886d689d313ac27486b286af1ebc1ab871706ba1c1a1abc35706b21c123d7c72f0e2a0d54390410f821e1072226c11b08991ea62d985bb031216e23bfc085059d1df635084290d39187608383de8b93012c14584210b92047230dc4e509c21aea30bc02d00520b5a30ac4e309c21c72309c397098e1f6a308c1db03ba1a42303c6070c1f1d2c21487388c1b115c20a4609819e02a2303c74b0bf61ce2302c8150c0710a41da45ff8b5601342fdc3950769109e213874508521cd22fcc7390cde1d0c3548393099e1f622fac2930912011c1bd45f3876217c60b284b48bdf139426f86c28bdb0eac1eb45eb82ca12d4070817280a305d40bd816500410076028801c8bd3179c32981870c65179e0cc81850c6d109e213842b0e65178600781670bc1179601c80a88bc700b401583de81f7037c07d45e180f2177e0bb8175026200822eec3ff09b5175e13181fc8ba3101426d45c9883204ac21040fb824e03ea078c0f10f0d05c625f817085470b7c15140158bda00522e2c5e30be916f62f085c88b7717742e245b98bb216f22dbc5f10b7516d62f285b88b6717bc2db45af8be616d22d5c5eb0b65163e2ef85ae8b1b175c2d545898ba2163a2b2c5e90b1901362f38588804f17542b2401d803a009a018c01d00610036006804c8017002c02640098012013200ac615002917d630480148b93181c00a45c58c0600522dec5ff002916ee30d80148b73183400a45b78c2e00522dac61d002916ce30980148b5f181400a45ab8bf600522c7c5f50029163630880148b13183c00a45658bf20052021c043002901060208014805b00b400a402b80560052022c045002900a601480148003159400040358b5600d22a1c5bb0a8515562de85548aeb17142ba45878b8a16222a7c5c90a9d159e2e4858680bb159c02e45618ace15822c2c58f0b1915762c78584896316e425845578b6e12c22aac5b30961153e2d784b08a8b16d4258405d8aba017201ac555006900062a280008a87150c00042cd8726203a0b8c3e302e100960128556854b01a43f742a3897e153a14cc4d1059908ee1d687ca8413006c104404f809e0a620fcc4e10efd015e02b81f88047008c3e4423980461f0a11bc02d046d0876016823a82af00b411c403380460872013c0270065054e02b82a280ff015c152401f803e01fa040c01f0101020e00f808280ab01540a9415580aa055206bc05502ad014e02980d68063009c0184221805a1df2045c029011504260158108811b00a404642198046086206cc05301b1042e015810a843f008c10f421b8046086a07ec0230441008601080fc81ff008407f40fb804203ea3d0c26d1021074e01181d28f3702fc1a887838076075a3c0c261063916b6130841e88eb09841d48475083116a62d685a88b4b17142d24775821a053a38cc0cf036510d6219843500791bd6095811e895b12b41da432b86561bd2322c49b04ee128229fc53f0001182e07280e303610e6e09381b08207133c081839b07a5170611582d28b630dbc289455385561bd2226c1b9036202d42a9444b889600ec22645978b2e132c26887148b2f1a5c26486a88af71d0c264870a8adb00e401b844e869b0cfc27f81e7863e0c7409a80b50ef200f20f2c1e7008e0792166c08505ce0b321a5c34d069600f22a4c347069200f21bac0390076073a1b4c17702e602ec04041f984ee0a8a0b8c3930fa101c603885ff0bf20614301407186ea188c2bd8171027e11c4311850b06d20dd440c88251042127c218842307c2182c038881d09f220540fc85e90d061c6c39286e7077a073427f87cd064e1bec25f8205094b0aa42a441f98c4620641ba881d00e205c4238813f0a160da441284f91042127c218881508460f840fc84a50952133c33885d90d261a6c1de81cd09fe1f341938695040a152617487ce83f3188c40c8375103a01c4305877502e211c409f850b06d2209427c8821093e10c440a842307c2152433885d90d261a8434c869b077a073427f87cd064e1a5425f82a905d2208c0ac81f88a93188c1ba87750ada152432a456d8c4620641ba881d00e2182c0b88471027e142c1b4882509f2208424f84d302be15242b645758b6212c22b6c4310846175438c83bd0f9a02fc4054549830a062c26c82fb0c7113e620083cd8d9e) (ReplayFast.packedGroup 6 0x20f2182c0730609188e31188869117188c44543498c460d22441c6231105000e311800290bf188c42f47bd8c461ef23d2c6230f4910e63118438901b188c40643c78c460f1a0f3c62303cd20d63118834869b188c1a6434b8c460d2a226c6230899002e311800a8013188c004400d8c4600322a4c6230a9110d63118434877b188c1de476b8c461daa3bdc6230ef508863118220807b188c01e443f8c4610fa2dfc6230b7d21ee0db81b1019a21ea409c62310260024006800b005a0f7247ac431083923ce3118341067a00f217ac2f5058123c603d80b9057d23be31187bd09fa04cc0bc42af8c460034157481b8c460dc41b9881a91db1a6c08087249113188c44448eb826a04cc0bd483d8c46003441e48e9851a239e1928797063a239605b806491c7238c294852b0e51238e395852f0e992006294852d0da9022e02f808a8e33035438c414b89660f6c2f68109829604222a0c2e30ec514fe19e83228a27107c20c814702390f5620c841d07620ee60a2811c85fb188c1a183450f7a2032173c62305fa13ea167c3b90ea5099608083eb07a9026e11282e7099a10ec40082ce80df0a240fb826480bb150429f806f01360172065c47f0a250196065806491c3035446fc0cd063d237605081b691b7012402581ea91b3117c34248d781a201aa46ac2f705a5234e0eb81b091a3089422f82cc89eb081416f82a707261d8c27a857e8c070e5430148cf84c608da466c20505be13241538393044a0f8c27a857f0b361d8c28283d089eb164c3cc83b509ea0aca465c205044a0f8c16648c9854e0b7c0b847c38d0e14c433a46738f8619ca463c26f04cd231606881e28063188c01848c3806e0d42032c065015122d6311850f116a142a31ac6750ce2061c31a48578c46002442b48c182fe1a82440c6d503261922198c68711021a0a195c32b0dee0cc438b48bf83a60c9418e80b704f20d4245ec0bb03ad22ee36c81850cd922e60a68484916f188c005800d001216da45ac0d1044122ce0a588138c46204a458c42908561c34231870e8c0b133434f454387d2150a209c4130c0918b6263862c8907188c059803c8903120402584828a87133c2a144ad897e12b2302c4b90c09223e1ca888e813b13c404e45c9852617223bfc4d10efd18b61cb862c885f0f94217443b87ce10ea3eac3950fa918761d6861c911b0ec444640f188e603c23e7c3a50f9d228614488a090b3019442c48af8c46002c004800d0ac922b6311800b001200342dd48ab8c460024006800b0bc51ece31187b29027002c40948a982120f6a453c169096903960728108914b037c01048a3838a1402182c305057d12b63cc8593095a0aca450c1f702ad227e21884fa913b098c18e489b814e06da3edc2a70fb522660fa821e8fab12fc1f687d4912f029c191489582be20ea449c095012e017c046489180f60afa447c4250829212e3af884a911b046c20f488b82c605cc444c1c1038600f23eac4250fa9221e13e80bf00790d2644183490a920ef4442c1c709f9220e27f84fb03920ef217ec43f039a13fa150c2a105fa0e12217c4b9085d18a6314800b001200342dc43b980361b6429087568037145429686da8033006c00c83b890cb219418f461f8c3e002c00680090b11007e05d801e9103115c342478b849a008a001c0030f15217e001885e8f7b000c3de48578006215a3d2c0030f4910e60018438901b000c40643c780060f1a0f3c00303cd20d600188349027000c409434b80060d2a226c0030899010e00180428083000c0204029800600a2022c003008900ae001802a8c2f000c30b402d800600b22f1c0030bc515260018548886b000c21a436980060da21dec00307791dae001876a8ef7000c3bd403d800600f221fc003087d16fe00185be90ff06642c4487d816a02a243dc0b701551e1e05e817481e30ea41ef40ed8f0e03c4076853c90f30c242ee4877875211dc003487588e61432439c15705b121c628b801490df0bfc26c486d854e15d2435c31d0526106242ec2e10fd51fc608c81df0371158e062808c837f040442e408981120b2a01ac0350ac606fa2a1c457072e1fc2077c0ef0a8517561b2850e800f046420d400581aa033c0da4003800e001400185d50b75176617b84d88bab17540c285d88533155c2ae8298887708941cb843a90d3012c0f14867872e200a432c28b06451f4e06681e28ec713343e9443b88ae1d8a21cc43b087200f2431c07b02e9218601c803708a515ae2b582408f7b072c0e6803c8f1713f427d81cb039a1e2a1e3c4fd09f60f1c05f87bc90bf0d3419f84ff09f6071c0e4827b007921762cd83d290b706cc09481b88deb1fdc0db81450de921561c88855076903260648052909f213c1da462f8c5e002c00485b490170ea440548598196022a2a8c3970aa1215e005800d005121560ff82bc8a9b15342ab4853826a073a428c335057d213e2a585448f4b111c3d2484d83e6212e136821a8c4f18ac0c2862690930f1c1e584050431211e0c886d4908b1824191432d908a0c7207dc3cb01f6107a04ec32d013a0c52422c0cf0645210e0c986d6908310dc280442f885e03c241fc1850ce918963128009001a002c2c6432b86660caa41ec00b004d0abe00585b280b7016c15782ca9077167c2a24839902e1fb241bc68708ba1a0a41ac4ff09fa))) (q (q (ReplayFast.packedGroup 6 0x29c47b81a70a0206b4470895912a207aa4acc31d03be1d9c1b2800d116e22b429985b491ef1e840f98044810b13ec04247ab91ee2562121c7ab0485236646c868291a310a4468460f8e721d5c38a86f10c1e1d0c4adc2250599256639b84c10d15021604281e4908f091442349578d9e146c39c4191832219ba423c1f1046d15463a4845f0e8102162a880e910ca0334059895506a60dc4284836506de1ecc0a98085001a002405480390436102612682be810b0334059813f093e211c0f8820b03ea0f7c20482bf060e021448ec91d0daa14cc3944847808601a42ef87c38f961f0c48e884682a7092c139815292ab2194066831d10d321a43d0455189f61542493c2a71005154649381d3126e03a42a881ea92a70ba438345158a2a16ca2a8c63f03a624dc25481ff07c21d9c31488ad001a002442b88b7006616ac0268797085224142ff84d10b221e3429682af080e0ffc00a883d115e04042a84927924e074c0748323014e06b44a8c04303ea12d24a7c3df0819249e49381d3126e07b40e987670bcb0c8c00680090bca087a264c225099125361b182ce924f13ec493494b929613ac27386ba92971b0c277874a924f249c4a5409b81361d5428b874c81670184059494b83a60c8c18e81e5008e211412683651293136447149438e9e1b6429d872c926324cc498893f8a621b1a498c933054e14c4364461b8c361b04277874892570a9c2a14927827e053440a849e924b1ce438186f10e8613d438a4881924e1d5c3a785230e59211601980fd0022179240ac24b04e603f20eac03900760752254c24503e200ca074c81511c2002c074888109522112440c3a7078624fa422c0e9102a238400581df10ca069c280813f029a004c4228881121b137c495875689bf249426f44ab89561aa426787429103101c24f8273043521160748865034e140440a88e10016077c00d43f983121a9a074c81507f223840058145029a1ecc0098845074e0f0c10a8217083603a44a187a102ca219418e8931016a0d4c28082d10c3a2434200830705e60bfc04287ed123a2202042c6ef0e921d04389874f0c9a0214353490d801625240f2409b8a2a2432042c08501350b461688236929304fc0a68365128f054c4a2c49f11c5211625483f9008e21141268943801e219405982be908b011c009800f043600e40548864884f109c4a1873689530ec44a043f9902a004c42284a9074e0f0c303893f0016029406a83210f42097408d821908360fe42018488927f05a40a4811701d1181e0ef81e1001512a64228815002607fc1f081d300662234122831d01aa241c00581df0c3a24fc203893b0c7e12a4303892512571d3c29286d8924b145c49244a98996165c25483611255250e3a484250e9d24fe06a800b03be006c49dc501034e0c8a303c66f0eae1d0c3a587510d52181c08085910f1a154249cc6950d8e13860c2865a8997138426548458026003c49c83bf043e074c01c8845063924e640a893912761014201893f0f42250400580d51282237c00545ef8bde13ac3604941829a051420d493f92620c7419180b50a02079449ec36511c524ee009821f03a600e449844df8db614c43a844cb89be1d5a254c4a90957131c265869e895312ac254866f0e861d2c2a186a88c7f18fc39b84bf0e0106663488653033218da49cc013043200e41368931926224de06a80cd064124c600780a9064502ce05980a8859f0b3c49847dd8af61c543a187dd0de10eee47b8607077614643914847908e19a221dc6830cf61a1421d8676926b012c02481e292470e5c1e9419b8336248c38849338dfe0a9c387418d8ea619b40c686a691db23b4330492f848a0b4a491c19b099a1cfa327c66f0d52062c32743bb8e6623dc1dd84130d0a03cc333457b924615ec38a44df89be139c3a442cf859e24bc3a942cf8a2a147c396401b80360b3a498c7550eae14ac397492f8a321caa495c75112561d3a496c3ad0969247e368866511b7066432348678e1e1d4439e874511b6117c43348db8e7a08943754815923e236a2bdc4c70af51cce40a8733072e1cc2493c9270ea224ae28c8728924f145c4934929809207aa493c52f0e5d24963a8851b0da9138626f84e10e95248e266857a9243055409b451d8e9e1d5c28e8752923f0dc418e828d0a152476298852f0d9918fe25c84bb0df10b9631f891d0c7a0b9437b491d85ba0b84321463f8e0e1bcc175863e8c0b181426884cf0e151816302869692370e9c45348e391c61d3c3a985350e5924660b1841b086610d446ec88911b9245e2128395109d24560b581b89213002c48444458396111427e486590ca1e8419140bb867e20d427d84370f4a02d405d886506461e84161401b80361b5c28d87548fcf1f9c15982a90e091316259817685eb01ec17a419b898a1a44262819a922711c42864911846600b2487c8b307b524362948750921704fc24f4909801200342d74907852603540a6800a920b0034004800b0b89240e29c88ac89930a9c26482c892030c7c18e80a104ba00f20cec4d709b20c34206418f833a063c34840c9871e03241c246b389de13b435948ff86061e9a221c15f0d2d094e27f84fb08861ef2018c03104a523f623f850c91f707240e3803c91f304440d848f7897212f43404887910e0ebc1d88026910f106420f814708ca) (ReplayFast.packedGroup 6 0x796295852d0d99068e1b782d28117058c045408580ee08e40118403010a068c29141ab9282045420d841f04c212220d1c33901350636068885683071dac05cc1c71069021603b82390046100c12783c3077e01a4033808504f202e419c888b031a060c28a41138356068c09b40b983be05540f0827900fe02e43b581c7043204da05cc3510c9602e4449408586de1d3203fc163096901a615b878a80cf0794034807f077e0f0c03b827902260214033884908eb0adc26c4113862e142420c406780d201fc1df8077010a019c19a81128823156c0f1406780ee01a4042806700fe0efc4a08781042a0cfc479847500d201fc1df807704f21044231841908360984092894688eb0efc23a876d08e6211c07283de8f0301a403f83bf00ee044e011878b049e044c4a081e3118a031c04ac0950c95044e25a85f302ce1ea2033c06900fe0efc4a08077096a02143a682b711e60b540688067022600a2042c01104c602123a6c0230f1624ba291c74d0a461ca429286cc8a47148c29386d48e9b1cbc3a8853b0db50dfe1b1837f060a0032034c06903c907b619d803c82db03541b687b3001a05341ef406980fe07b41088013002201a403b83c3077e09e41b284b502da000c1a880bd017e05ea0f6c1e500ee07b4034807700fe0f0c1df827900462124201874d03c9185e0b281670c2d1d361b2874d1279105e40b867680d301a40f9841700ed10ee05e80bf02f1074621d868680d301dc03f83bf00d20f0c479833f068209140f1804b028a04fc3d08137064a07442ac80a880d301fc1e183bf00ee008c20180688ed3000c3d7406984f2212403483390e9b000c0c185ad8e561d3429d86d68a871bfc37b853b0d8d01a613c884900d2091405988690649102620488010a2b1d3429886d680d309e4471833b00d200f2204c6d90ea614dc3a7410f82be150a034c24503c609140258145027e1e8409b832503a202a4034817681d30a4c006407f81d201dc03f8317021e03540f1407f80fe0792089c11300160ec42d6407f80ee01fc28a824d081213642f2c33f066a238a2adc5590be6010228ac1d30472105e008808488131eec074407f84f203f4426821b06820c94008807e860b053448542f184961cb429386d88497146c28c86cc81d3079403b80e903db0cfc15b833503da0dc40a984d904950a8645d86a684970dc428480d5049622dc425881a849704fc4a241ed848a07b40f14085810a0c92122c049019a1e8419241ed829a142a074c07704f208e444c80e90026004427e81e98f7a1ff20d2c15f109d062609f814d093e026a074c07704f2074c40a823901fa09340f28011010a0c9406a850906e20d94006813f093e2522042c0b700ff0334054407781d2021403f8077077e25040d281890422238412281ed10b2011428a840107ee12240f4424583da142420d8219835612d20f6c31f035a156a0d2c841038e07240d2803d04da107a0c4c08500ee0efc4a0818903da03540f541ed8312021403b83bf0786227418e825d12ba2124201809a831301dc1df807f010a062428481e9883606ac2ad418980fe07840428077077e25041e180e9113a1dc418e80450b7616e412e88490311022e444817880ef022c470807703d5022e10c88e100fe0a8403b8859010a03a428483710c5222b43af81ed109a093401381810c4a224443f407785420864470807f010a03a4025814d03be07a40f6884d049a09141258305057e022c03b82f101920dea1eac6cf02fe1a02150c21911c201fc04280e9113a1dc418f831d008601140d3884d0a0222dc1ea85af0a2e005420382af0542212a1eac08500fe0c7c0d6831d096a105c285421980fe021407481d3126e225c18e81e903da1424149800d127600cc0228515080e0ffc24441ed883a06bc19141e9829a1d7c021407f89f607b410c821101d208544708085077e250410b807f0b9200242db81e90432238404281ed077e25040748211042a085c03f85c9001214241b2841b02a618bc08e8125093e0ee6297801480ff250418f83d5015200dc05a80b10772140420d85b703d20f5418e826108c601fc00a838b0a5e18ba10cc08503da0efc4a080e9081203542e4800d001208642028403002a179427d88b68bcb03540048529055d102604281ed077e2504074889d0432101446f87a907ab1e04004421992ba210c10c41ed89f6256447081ed12b202144708769116e03a404285e511c225643b4800d00121024284836507aa093442584d90b65212e006852b0c5d0f5642583d50435102618e831f109a02cc204495981d202142f2814d021e1d7c425825d0086093415f8079027e051427d80ff12b117960e98937021e179418e85c9052622641eac03b07a917960e985e4908700ec289410f829a043c1ea4085810a210c1df886512bf06b425a485980120a2c44b418983120aba17dc2d905a60bec42c4515859e0d8c484800d0012145445b4955890e22aa28ec9550e05026e04d851c92bb09b40f982189087210c0f2495980f201dc0e881370079255637882df0e291a3e3a586f10ea21c543a18225054e0e5c22b88028cab1aac34781850ca9210e4aa8085077e210c1b887a101d212d419180690166182405a816d078605ea421c0490f4224da325c1830c96210c3444951896a0c7c18e806911ed021604280e910ca)) (q (ReplayFast.packedGroup 6 0xb5e10a840a854b02941b38320842b008c0b1874c823b058c0bb40e986ca0e1206bc41906fe1222028c16304da074c44483c303621fdc04580a70906045408888f6804720e4011806901d214040e687bd04da068c25a81ab0f161312011c51501ae01a40118839080e054c13c803b109a075404f82b900a10386178864e813f06ac15f40858086011402082d68047008c440851501ae01a404282ff10a2027c1ff80e0813f145406b82ff10a201a4042809f080e038642681aa813f01a420688390a2a035c17f885100f201a404282130046178404f85610be6010c16b40d790721454034803307fe101c126821f007212a40e982390046035c18e8323023a0a9430440d78a2a01a401983ff080e093410f803b0072074c40a82390046019c0ea80d70a7e0376070802081af08e40e9821f007600e40ea80d70a7e008406f80dd001e107c1c3821509020d8c0a782d682f71a3c38140698a2a05ec03484d88c6b205c31a417b82f620e22f0c1ab10ca1e8402480b282f714541fb8401077e008c32585e102f51f7636987118d420614333417b8786219419681ab0e9a158c0bd45e186fe17843fc464b877e1c443d0828b0c961d323e2c66f0db60614354474d877e12d2388c5590be61d1a29fc1a302e5008e0118515069a13ec27e827904721dac09883bf1091008e28a806700461d34388840702a6143c42680390a7e14341b9837108e203623e1c6650da2061434f478b81c2177a3b6c6690daa0614351474d877e12d43a688388ea7197436481850d2d1d362ac81650e8f009c2dc81850b75008e0338515004600cc20387118baa1afa011c515080a0efc011895d0786212401c86ed834612d235fc91d128519ce3f786df12a61bca22ec45d0e2516c63a783330e51068e191832d100d055e0d185b10522055a2fdc6c30e961d0c33786a90bca057c08083970bf61512180c3011121192e0b289508c071f1436145fb8b3e1f722fac6c10d6a0ccc35745e5905a1c0a2f0c26110d5158e05a8806813f15841b3809f063d158613083630639156e39285990dc507661b980670a1d068635f87470dda19ac39f87110dae1a940af8397044a076413281a10ac2168a2a0c6fb0de61bdc2a086dc8a2b06543c0445d8e0e0ccc37940918122192a22cc8ab0c3a178a02fc05f00510e1e1b3821486ff10640a3841e85af002445b800b10e2242208ec239043e074c01c803b06460cb40328609001e0b5c2fa837b083a012c08e42458856215204fc0470912027a10ac321070e030c054420b854e213a051c7bd1071027e04f80a3041600f20d5c31d03560c8a105c81d0081063e2c4818f0b65077641886728357033c0594189831207740d541af812e17842b18092835706ac35b418983121a720d5c6030d750626350877d0bf5060e426821b04f20c7207fc6c103b61b62074c33f0471036600480a8810b0cd411c40778766244c005406780ee09e40338085030607cc0fa80e901b203fc1e18401031206ac12281ea8227044c22e84590e75044e39e845f0e8903fe033818301d203640fa81f103e606bc10580ff031207ac0a68149129d03fe033818303ea01dc0d788f301d203640f881f3042a07ac09f84b501fe044a10ac1df0ab61e2c2858287001906be033818301d203640fa81f3010a01dc13c80fd080e06240d5890d038e07ac10880ff096906ae3b5803d067622020c4c78b0ed9060e042806700ee09e40a981af03060efc1e183f7109223cc0c481aa835f01dc13c808502a6019c0c183bf0786212447980d9031207ac042807704f2060c1df83c310921454479418983be055410a418380ee09e4042815300ce087c19a82bb067e05d43e140ff82c603fa0a9c401080e086a042c06700ee06240c1808503120f0c03380e901b207cc03b827902a6238c19d803d035e026a108c145027e04da0d7c1df0f160c940d781a71241054e0c483c300ce021407480d903e207cc03b827902a60cec01e837f064a06bc0d38137092e1d4a0a9c18900ee09e4033808503e607c407480d90422054c0ef855b001a0a1414d847d864a02dc1a8418980ce021407480770e9a17940c440e983ea07cc20f89410ebe06bc19280d501d1062603b806703120a56442876a8313019c04280d9102a1d340f881f30312026c0ef800d052a11f4205418983121e2e0ef837100191d3604281f503e6019c03b874d11e6200403b874d00ce02140f981f1066a082c06c878b02a7054c0f5478b83be156c00682850f6a103a3a6c08503ea07cc03380770e9a1dac3c58801822a107a3c5c067102a02140f881f301b2156c18281ea8f0319ac35281850dad1d36033808503e607d43a6876d92be0c923a9c137060a124c14a800c8e9b019c04281f303e220542ad818981aa25340c4800c8ab7077c0f0800d06e211bc14a451587860efc0338245827e085608984b481b30354122408580ee09e40338085057623cc06c82150f5d08664128708842b058c444808b024e03d40db80a5014e010c0f541538096054c18240ff82d203fa0bac163111205d20f2c1e50e5a1d4c29c86d881b3019c03b8069010a078410c8215003a0cd41a080d9057609e41e18514843301dc042833500ce0d040f080d911e60aec03482790436093c28a82190262058c0ba45158116086604b864a83cb079436b85330e55) (ReplayFast.packedGroup 6 0x8c13c8475057101960f480670a1e0192048c00d014a0c92032c76900ca008c19a82ce80d31a940bf868880cb01940118279003603f41fe809a80cb006c1fa809a803707a4033850f00360194122802304f209b41bf4065848a01a40e9802304f2087c0f4801b064a1dac1a28011110a019405480c301fa093c12680030129006e122806903d2019c00d85d5117d006e122802304f2045c1228069004609e410f801101fa093440a81d303d222fc192833b0122019c0118279048a01a410f81e90036074c19280a508160afc00684710a21024605480c3071901a60f480670a1e008c0f88245017201a40f48091068a07cc192827904da0044054804702aa004c024876b07860efc06b8121014604da0f8c0b900d207cc12281e9004609e403381f10baa11f20f8c02304f20914048811784da243204cc6110d5d024608b80b900d2008c0f4824501320d1419c81f3064a019400880a9018607c4473820d061e004400e80030121045e01180990672045a0cdc6110c05026620480b900d207cc0f481f10036239c1928011004602dc054804704f200f404c820d00260f0c03382d70242144424981370376066a0d0c65d0e161c3434b81011245066e30d819b03421d6c29683f8817307a4033850f01720adc011437f8672148a1b6c6f70cc21c9c495869a817307a403384010a1e09140f4802304f2100c4ae8325016e00f405c801a8603196c080869485e30e4c2cc42d788c61d7a15fc46f0a210ae61fb83ff01f907a601182790a2a09140f480fd049a13620f4c2b906e20dcc03380230a2a175413c824504da0c641df83c310920044009800d0d7e1dac27e809f03d10aee393853b0da50ae601182790a2a091413682b78a4609ce19c890c84db100420380fc848b008c15b823989b2145210dc82f0cf212fc34042158cb21a4c0c286c48427051c0a183de83eb0dc41b988fd0019071e29a86d4813f071c3bb4023804600440f981f503fe027c18e41ff8a020c8c19684b5035221f2074c0810bbd027e04f86bf013e019c074409f89f6027c011806702f60dc41b9850d08e200320bdc2f10eae1cbc29986da813f13ec011851502f607cc1b384070802027c4228322813f0bfc04f417b804607cc0fa836706c600341bf836100ce14542ea83fb080e10041a983e1064602840bd838303fe18fc0a9c153124a1d5a0a9c63f0e66083c3a486ef0e021d040a98712841f146c36786c70d921b4427a86c483ff15ec0ff820f007a0544029849f060211543d587cb0c1e146c0c7c6910cae060433a417b83e60c8c050836706c600341b085d507f6101c20081f502f6205431f838f061612d432781630f96146c36786c70d921b4446686c482f70fec00982ff041e0e3c01e810b092e12443ba415388be038208bc1170eaa1b5c293872a822f045c290851f0d99045e39785390db5038611282df124d0246041809080ef0a9c3b14027850a0a4c24f402380ce01dc27d8023063a143c13681531219008e011807709f6009c03381ff01c2204444b832d022e17541b8836f02f6002c40f86be82f716ac2c685b70b6a171425e852f031e005208bc4fb022e24320abc51d02f5045e011807703fe009c27d80e11022225c0ab8169125a0c8c050832d00ce0f84200840702a600ec469811700160db41b187cb077616443c682130e861bc438a82250bf1084e28c872711da184c392415787c216ac2c685b70b5e145c25e8519002a16d4200840707f60d84026858f0af6159446885c481c3019c011815704261754070850d0b6a16dc23183b88427019c011815700ee24342008407109a225c2db85af0a3616ea0c7c3e10802101c1fd804d0b1e15942868429044a133422a82cc8307039c25a4157911a0c6c019c169006503861b9816b014e1fc442c40dd814a06e2042c28f05260f7a03bc0270f5d0146021804500822552019c11b0371009e011806702c600cc0138279057623cc444839b0115009e019802302c60144013824d0572086c0bb84b500760372013c085004600cc0c780511146058c0ff83e1057e224403c807707fe0fec25a892d002a009c1d4858f009a16dc2da858908560a5c17784b9048617fa03bc0230066228c02880851122019c15f8213030621340708353065a0afc03c88911146058c1f0815706e212d41c8860500ee163c02685b70b6a15942c485c5076616e417784b9044a1dfc2bf85830b26167c1228265110e005203bc8a3111a01dc35f421380fa01440b18213111200f40d884b5022204541d941d9802a0b5c2d740858066063c17f885100f201f403385d50602008c02888a3010a086c13980c8810b058c1098407111200f447c8084831f008c019818f049a0ae410a884d112e103c0ec87a8842b0f0c10b808a831f00cc15f80791122008c033821503b2063a10ac051081e0afc03c807d1122058c1098889007a06c4088818e80a30f0c10b888a8067008c0b1803304f208e444483c302e500ce011816300a209343a6803280a3008c03388a3042a00cc02884070d7e228c074c5d51219014610a80330046019c0288897114603a41fe81d90b66005429485b685af14942dd41d982c624b2074c023114603a4167821500ce008c02888a3112e03a416b8387111a1d9c0ec807700fd0e1e2d985b70a5616d2074c2150046228c40a80e90035)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc0ea81d301320f840e3807901b20e9405483cb043a108c3e782550eda1f74302839707f2115c2d3859d020a06820bec0990316009400d851502fa22020eac3a70be1071e07c84c511d60f2a0dfc3bf0a1d03660208045008603620d2c1a50a1d062e0c58024835f044c22b874a8317026428a840d060613620bec33505fe0af2012c2a103160264012817d0baa06962858935117100960c58515004a101400d83a3034a0c042ea850b08f611e410e824d0821069604c891c8317026448641798ad60f4209bc69100bf195c0c58638804b009428a8099081a0be40f882d3059e106c117822b096a017c1d881d50bd5017e02f85de825b08143784031825a04bc0bc4025854205f404c80250896008c0d785150baa142c20488b904420a1c206819d061200c2012c0250799030610281a4804b05f431f809907c210340d785d50a16181422a847b03c603040638137024600940ccc6bd0a621aaa012c39309ca0664215893f0a62176c31586010d92009434841af8132137a0ccc6690d460e3c0df404d801201320bec6bf013314540be866501321a7c3c2818b0c8d02660be874101321c943dd85190e8505f604c87bb0f8a0a8428a840702fa02cc2008407003a20e40c480ff81fe17a432b418980f60c1c0d740b385e602ca0bec51509f2195428a84010132092c2038301042a1d4c1c9863f0f7617bc263822504061e1407f86530c66057c14c41718aba155a07fc56f03160662059c2c705a9026604c80b302f5026628a8099066a0bfc1c282bd092a008a04cc0b301321d0c3a0851b0da1026628a84010c7e02cc20383e1013223541118939054203fc378851b0d8903fe4ab87dd040a12ac2148413059a164422f878d0bf1026604c84ab0dbe1c4c38686f30e1208a410281a10f72104a04cc63f0af61ccc30d817d0bf605c410f80ff0b32166c2cf8593031202641538205038e1512180c2f70f5a0b1e16988a1083505f6162857b0e66186c31f85fb02e2087c2cc817d0b361b0438083f50d4d087e32c86e90dba1ab434982a7112a1ffa0bec5990b36168c2cf855f0b9e141c0be82a7119a15d40e3c69d02be1ada0bec6af0d2a0c040af817d058e15120b8c2c50af605c40e3821f08be0a9c1128667085a1a82114c71508be1c32103c8d90d19071e374845f0de105c637e845f0e0502ce28a8401080e0f84287818d03da142c22a8471091e008c0598171077e0cf41a080d9019a181419282550452081c38981c7034108a63928741041714cc3684207840e0a82082c59d0209081e39981c70ab616640fcc5330d89071e2cd85a50fba07e41e6417181661454285818d0802101c1f0867308aa05c422e820682e3082c30286730c7e1ccc30d81c7095e08a435d86af0d821ab435b85f5085205c2059c50b091e008c05985150a16063428784010c7e124423884550e66186c20383e10c0a0f0c0f18327018e0e3416d82070416071c32a82298c7e24e40af86a70d3a1a4c3be820512b5082e302863f0e66186c35c873b04161d02103c60508aa1b7c38986f30e1206844588205095a166a0e3c605038e080e1538938838f15142cf81058b320852081c7bb0b5a1eec02ec441038d00960af8393054e1514258884f0b3e081c10183d107a6040c1148105004a01743b044418a6e14e439441c7838e1b3221fc447068613ea201c5390da102ce20184910165100e201851084171cc437d870b0dce1a7c214820502be082a216c15f1076099220dc31d11ca0c92207c28d04cd097e19c81e681530124008825f01520c92205c68107261a0a0eac1d504cd0a46148828d03fa0112204c049008e1212201c335077d0ff614888e887f30e5c30643f582be21b21c7c933071e1a8a1cdc6c10e020e6c38940c384fa0c72059c3350f3a0b0c1c580c301650f0e24884710716031c0f143c184de0c921dfc31f058603340594317828a23d418b889e871f057c2ba404d80160034026418d86de06341c743bb87761b920c6c38703e207b4287847103190eee39886f900ee1c2206cc0d9001a1f821dac50b091e13ea1c7c36f070e07b4287847101720dbc06880cd071e0c921cdc2a70a9e057c353438f83e2035a1c4c41b096606e20e9c03703a50e1e1b7850a87070784303800d001216f21bfc33f09fe13ec0e287bd04f609c40d582c2861f10fc1a285bf09fd045608a81e885fb029c02242d785fa0b9a167c5c10c2d0a7619b829d070905562198154857f05140d942b7801a18ba157c16b0969091614f824484bb045c480415584ba2232051c16b02aa235c0044007875e098c0518007012109fe0b188dd007909ae1d88169089909860b581548493058c444824884a3002441e424f8f7a1402124c1b30362028412442458866008c122424d875e175a124c11500790916219825d066e09fa093c12711490906103842d076908fe06180b18162014a10fc6b908be1aea106c441067213ea0f8c2d904920b520e9c07d03a5013e2a38571047e0904135804e80370f0400d41ed86e21dca0f4c16b1135074e47982c282ab029c3b8885b03660c944798117017e09bc1a84137822e0e2c128838882430024157400788ce001a08bc33703d9035e45082d88173003442b88728147098423284188137117c40140958076230a033c7f7036e051408f406581f2222a011c01b00ca) (ReplayFast.packedGroup 6 0x18b40bc88030b420a0c1af8791009d044e05c811302af205c0cb4113817209cc13b835305f6055c10f82231272044c39982d9039e0b7c15388670fb61494368433d8616103426a42fb85fe243216cc6eb0a4a1b120abc7430de21d441f38156843f243410f84fe831b06341e28271007909de05c81dd80a624320e4c6d3033705fc342418d879204cc1e2415582aa029413080330081055602380490335014e19c87e303ba072447d82770ef20e2c1c282a50616014a05cc155061a0dbc16c818d0172135216cc155061a0dbc01286bf06de142c17f850f052a22e4110828d05f500a6016802905b10c361868522857f0afc0db433583ba220c1a283bc85f70bec19242ef8e6e1bbc3a483e30f121ee430942e985d21b74175863a85d30ba4177863c862f1c8c39486e30faa1c9a111c2230e7a19941f986e6861f0c94463831e8407080c34341ff83fe140412d88fa85ff0c3c0ee420d824e06c20fcc81f03da0a54482415590720bfc06c84d303f20c5c40f820d03da0a540aa431790720cf417fc4d303f220e435f8163038a13fc0d0817282ab22dc29982b68237058c1d8811b05e22464232800b014a06dc0aa888885e3119c08c891885c300e401b845084bf089412f420d903e07b40e8820d11590b5e42d811e852b0dcc0f0850e843f10fc47d421b903e07b405e82f1041b0dcc28741dd852a13ea0e8c1df03c222b20cdc263012102f60ef838280d705ac38c885b117a01aa051c047014a0c7c192826f0f3602541a881b7017a028c0cd82670026047a0cdc263023601020cbc65503a2066c0cb81db004a0d9448641db8802087a0cdc1d1004a0d940cd86d10e86076c3a080d90a4a1cf20edc02506ca146c3a1419b83a200941b2857b06a624e40ed80d906720b9c399894b0f8a044c0cd81cf8d921494387419b854e066c28385cd0b9616040e7807703ba12fc3728207861213620eec19b0a0e17342aa815f0a4a1a420edc753004a0d940ee81db07260cd20eec4e509d61d5a0edc02506ca243449c802506ca15ec1a9863f0f8a0a84153851b0d9e1a4414c86c5080e071c31c82e102e1074601283650d0619d434681d1072e102c34282ff0435074633a802506ca1a340ed84eb0cf615ec1a981dd05ae0ce410682ff040e141c2e6859d03a20c242e842d78cea086e28d868a83bb19d401283650d1a076c2758679054e0d4c10d82d70d160ce410381dd0a0d081e3468207113e20da16bc51b0ce907e63c087c303f2205c18b808f0d7e0b5c0cb8732867b03640bd433592ae1cda18bc15d07260f320fcc7c30caa205c49c81f9004a0d4c18b808f05ae065c19a87070d9214ec3874335867a1a6c19a8728867b0a9c30282dd033a1db429d82bb0d221b3c31c84ef097e05c219ac15f0e4e1c8c27784bf06d90c5e0fc86be861b08a40bd41f1880e07c20b8c15f02e21faa0fcc1f901b21fb20fcc02506a607e4169430389760a82169c4f909ad07e615682a105a60a640fc4301862e244a17fc339086e13ea17cc51b0d9d07760ee85cc85ef242428d88ac80af128402b849a85e3002400682f085e70024006800b0b1d0bc600585bc85ab0c4426c42ad880e135a0fcc1f90dc5089e156822705910b4e38385330d910b4636385330ded0b3644785a90a8900661f2801885330f8c166423387c60a620b6c23302d906be24681ae817702ec1a5406f88e60e1c1d488750f6e142c1bb806e859f11142a4825281db11cc285836507520dac28680d500df1ecc1ef88ab028a10844a0827100dd006600c80ec8147029c051425d806e0972166c4b909e9019e0b18066858f00ec47742bd8976233214ec1630de902a625f80a8853313341784241897209020b6c3ab02d90996266859884bf133c132414b8026052a03bc2df00ed06be1e781ae8337067c0cd41d586c20752125c33f057908be14782d0835306a42b1422b826a188a0eec1dd0aa9073e39a84bf071d06fe138844e81870ce406187e309f604d40df81ce8453036441c408f811e1a1a05cc50b0a1e07b423880b88447088c1f583e70cd1088e37583e90cb1087e0e380fe840705fc35140b1871602c419041f1861a136a0c9c61f0c4a064c45641e78d9a061c32141d585ee0b5445a88d4838f0c2c26e40d7927e1bfa05cc2f90172033406880d706490696098803c804b009426b4105872608140be408387d6198a012c515004a0d3401281e70a2a020c2008105004a20d400d876b0262203c0d24083804a097c04140b38d9e14ec391407980f21cf2041c1c70a2a020c20682390fda0c3405941d38e4a14ec368408f8cea14ec33f4083838e009428a81050a16143c0a6840700e21eec00e83b506860d140f188c5018e03340e9808309b2023c18841d38022103c19241c7804a041406c82d7034906861a1876b0f7a04cc27e4105804a04140d083390fc613ec3d281bf816a0c7a0d0c515020a10042914197906a10fc3de418b8cc2179c366417d8a9a0aca082c1051071030e19c87e309f61ef413880c2820b145401280d9081a148c18487e3053a1ef2031c13311d6018c0b940d9888a1dac129406380c60202012c0250f8502ce4108181032e18da012c025107102a626688ca8133081442740798e1e1bfc39a88c90dd50096012818b003605f40df802511e6062c00d851501f2203c30d833d080a)) (q (ReplayFast.packedGroup 6 0x16032800700960fec19a809f000a004c0b4823b00160d9c05280d50e3200cc03f879b017a1f7a002c00700ca012c1fd809f066a0014230880b00560d9c0bd402b80f200b44094005800e012c1fd807f066a0194024804706ce0294035802b010a07dc19680950f36047c0024085800e01940258049008e0fec454404987f6027c03c80a300560024042804881470fec04f8011001a032423680b10146128204fc28f05260f5a025c007014224340258065013e0d9c29140d38ea21ce41f686f0813f0bfc0038065055e12d4069805112aa037c1bd891102da084c071809f036a1dac06e88fa81c7001c1578319063607fc0fe827b0571037e19c87e311f606a406ec25b0645034e01580c9004a0ce40fb87e303520c8a064c37b12220092035c0d301aa01aa05cc2d7037100b623b811908420124131802c8163050409e83d881470e0426a40858286051c1ec404b80ca001c025808501ca12d2032c0070fae0774032409190521ce2041c531002901960038523066a01941d683a90122029c3b88083064a025402582590161020e05380a30ee10196003852307f6019405c823b1252001c29183fb017205a419a8065010601e205ec0390f0502e6003852307f602e4235801b07ae0c9411882fc8173148c19a8065000e0fec03c80a501060c940b5804103ee052a058c351023e02fc0f440a9822206da051c3c10ff5020e03f80a280f300943d9822107b10196003852307f60cd4130808300f208d403280a182d224b2041c523066a098400383fb0122020c23583d70462229c022409187560eb42d785b50a3216da041c33504c2001c1fd8065002605a411d800b014a216c0d981b901be038c1ed8237010602fc18f408383ae07c41b44065866a098400383fb00ca00ac054808303ee0244192846d01420f641a8813d04fa09d424e402b805600b41ed40a9863a0c7c052802503ee00b2032c26100ca118421a85e301421e7a041c335012a001c1fd83db07ae11b4459811f014a01fc3cd81b480530034005802880f30eac1d6802880cb09840aa8877001a002c016890f08b101361ec810701c60374409402587b622cc1eb401b851a0a241eb40078172081c05c800706ca0094029850b08aa17540f081df03aa006c032821b03da1eec0fc82f30c0e00340268009115e22dc2d584290151019605c800706ca0094029801b0a1611542ea81e103aa0cf40328479051a0a1c21380b1043e076c193853100f101960f081df05e6181c05e800d009a002445788b7120a005421580a88037006c00380b906ca00942ea81e103be142c3c2804f051a0a1c03280b0803702e40038365004a1754285801b061603241468325014e06b404184b4819307840ef819280370d942ea850b09aa006c064828d12360c940538083052103260f081df0c4a07440bf8628800f02e42ec80b902ae02e400383090f4e02e4064890d0672071427f40c98f92063c2928202818f0a9c42e4083874a0e9c022404982d61e52003c0b9000e055a017c7c101061b92011c7090dca1cc434e825f0cc5001e08980b9069204e431f80071072058c0118467028e05340a087330362222414f833702f20d4c01783e1019100be31f84a30f8a108c08580c6804702e408981391072001c1a4863f004604fc0a2802f07c20124074829f092a222413f821101d603d43e2873305f2085413987890b221e34107851b0a0a1b4413286c881eb1ccc38087410eae1a9c336810105dd03a608980b90692001c41c81390046051409f802f00920f8431f83050846031c07a835301d103d60b180f5057e05cc0998117070a0e2c185823e81eb22240d3822b04e20c82063c7570aa2076a024c2f1023609141d7888903d2010a017c645093603d413f40238096087431f80b9005e222414f80c706a6008c1f0804902a5032606480e9841e1d0c38187150de20a6439c40c98e261c043a087570dde15440704023817200bc444829f038e008a017c16301d206c2011c7c500960874023863f017212342bd837d0046128424c83530276054407e8861022e032416d802f0217085410787c10107020c39840498232091407e826d0712029c02440fd886610d407e80a1122a0122063c179022e04340a8849f029e08ac305810a809309ac1268042804712840a8811702f1001e09c811301720d2412884d7039e058c0038491004607ac0bc8337111208344454023891e008c2488049032e087424580c702360914126838b1112010408a8116800f02e40898139039e0d2412884d7000e0a7c14d82231112058c05281b701d3049c0b9400782c6001c07481eb025e05e424f8337022e03d6099888a81d3058c02481c3018e0e2c1c683370676045c18587fb111603d407441c3814a058c09787f710b606e424f81c3022e1dec15240078236091412e88890492127c00381eb00aa045402041cf8172044c1a481390f92073c3e5417982f20c2c1c2425d84ba10d2139c51b0d8d09461b1836704470bdc45b421f8d8e1b4436486c501521b3a0edc7130e021d0439b80a90ddd073e28d86d10d921b1436782bd0d8d04be02a8125025e06c20cbc04902aa122a0bcc38b047e0c7a09cc0b903b6044a032c33700ca045a027c8ad0c520614128402f8e261c043a086310c321bbc3a48551116e19b432682a7044a0e5c09c83eb005e) (ReplayFast.packedGroup 6 0xc1c03d809281971bdc35a87250d3612fc0af810480ef1bac29d86c4809716042bb80570ce601dc0258540819304cc0104051896605940b38050818713ac278871500121c12060c4430d6102f636d80090d95026e1ae809a815324d428682930a1d01860e284ff00c202a400480b7867e0012030c1c509fa13fc13e8163001e1e1c406803d053a018416340a9838a13f427f827d02c621ec09587870079019e0b181c509fa13fc3c787a5089202dc21d80f700cd029e37284250dd1028e21b83a301f5028610283f105d60a5c12187d4813f0e843e8810907b5026611580bf075e0f2c13c81f3007a04a420f404586b20d5435480090d3101061d680410086011440940978d3219040c386ca80d70c9c004825300d500ae0b18883038a13f41de843b016e00aa042c7090cba1a5c36f8219097e0fc4060407d8bca002402bc07d00ae1bca03fc77d0d4d01f602b855280f305a40544073860e01ca035c32b0e3e1cb4194870080d30ba437182ed0c85006e00d826680bb0de4004837a8097015c02582b480af0aa4153870480970cac194871e806701f418388f1012d00a61548720802b13f427d83470f7900361d18439079603e407b851304de00f2005c703025a1ce2004c0a70a2a001c0048365010a201401680ed018617543e9800b07ee0032005c0a700120d9428a8007100a002c06b81d512621754016808503c603b406180150a16115430d863f084e00a406587450daa1a8c39a81bd02be0e5406e855504aa171c49b832709ed00a600480a70a2a00b41b2800701da030c31f88050016035c0ea8931002a186c29886d30d921a4436784d102be0e542a7859110f203c2005c0090a2a17541b280a7000e021401687d301da030c40280150c36075438087130d4e0a9c268815f001600340538515005a00241b2800701da030c40286a703aa1c4c26887010db21d3c3a4861b0c7e02f439b839b0b221f540c386ef1046193200ac1990d81004e07e86fe801b0284192400b8e020f841fb83ff0c7e109c05e873701321bba004c0a70012002c003887508e60ea42858079013d002e005800902060dc41b9810080170794004810301ca0172004c0a700120dbc285850f029a032401483fd03da00b402e4009814e004c00a80070096015c0048373100a1afa004c009001a002c15b8033077222da02bc8fd08fe052409f86bf07f6015a00ac1e50027029c03480070096041c00983fb0f622014234807f06e601ac28687b3027e1f1c12383dc8027029c0348007020e150c00a850f0a16115423f81e30fa603ac05183270ed6034406c80130342072c27e817308460564192825501ba0aec29d86c90d561b3c15384ef097e0e5416640dd92661af43a2873509de12fc1ca85550b4e1052009c0a7000e11fc025801281b3032c29d810a8197038c3874015814e01a400380df020e0d4c1b9801503c6037406580d902171b24268869081bf0b6c2ee867281b3150c06586c90da61aac34886cf0daa12fc367839502be13bc153854f02e2164431c882301d1032e2a180cb0a7624cc35e87450d461cd40c384ef072a192441180d881971c1c35a869b0e4e1c8c15384ef02be134425f83950316153c4118591019503661f780de81a31ad40688823031500561b9804b11fa07d445680090016005415b406980ba03643df875d0a7201a2083c0a7005a0cd402e41018242240c15b40fd927e1c02075c3f7074220d421f831f04560f1a068c69b02be19cc383869b0e4e1c8c07582a709a213bc1ca84bf02f9028e27d84ff014624da064c0d1019a03243cb4029801200a207ac3ad0bbd03c607486d281d71bdc3b2872281d31b143ea86ce81130d6c0444079814e001c1d4847b06e60dc41b78149028a01e4078842107fe233a072c47b0601015e3d883dd00ae091c3e340e389a21a8a06fc4bf0e521c3c16e86eb040a1a8c0af84d102fa213c19385b1084613ea06ec0a7000e0dcc1b883f7074201e447e40a589fe029427d40778e4a1bdc37180770e0d032e18b86f681930c9414481f7061d02f63a483950e6d010e1d583ad008502c61cc8226814f019428a40a58ada214a051c135037d017602e85ac81430e8400d87a1078a0b840c6404187560eb4020409f86e20dcc455407f8096142c286837303c6052403f8078812b07dc2f6408588fe142a041c3ab096901fe1ee83ab045d01ce03982c08027078c28480cd064a0c3c008801303f61ff2035c50b0a1a0dcc0f140658f9a03fa029c20b0e49013642f824a803f0cfc1bf84ff10be007c161404b86e21ed2019c3fb0065009600d81f7004900b60028295000a001c01683fb103e07b4019c469102500b6002800700660dbc1b8804b07fe00b4009800b046e11fc30e404b800a00cc1b88007009a00b6016804b001101361d681690016181c23f804c805b00140198371005a001c032804b83be23f2019c007014200b40258007000a00cc0298065801a0adc45680158a760052029c0050f6a001a025c007000a00cc3da80088067077c065402d800a001c1b285d50f6a014c0ef860703a222dc0068009010500160038065000a0eac1d683a90066029406a802c806700cc3eb80068067148c0328363000e00142598033014e002415f890d067223ec024c779112d00ce1d683ab03b100b6023804102d602e2015c127036d))) (q (q (ReplayFast.packedGroup 6 0x15624f830500a901c603b86e280d314340dc80cf0131018e34d86910a7614cc351802b0d4d009634c869d0d36194c012869280bb1c94201873e809b17dc30081850bf9010e0f0846f009d00a63138620803f007c0bd400f819a003a005c8230039001626b80050eda14944134005800a002c014873c80170014026800b0066115403380a30a16010c02e80050a1a24d403083310eda115c4604043800a013403180430ed9018e002804d0cca1fcc46d404d8daa1b4c22b86d08087115c388403f8d9e1b5432b86d30d9a18e405086c6800b001401cc7f301fd00161ff83f700ce115400580a30a1600cc00283e1005a0174034803f00721db201fc6eb0dc21ba432c86e50dbe029c3498677055601ca01cc00b0066115403380a30a16017403483e100ce002c1fb803300c60014016807b009a00b41f08067000a00cc1fb806300f600e429d869080730fdc1ea83e100ce002c22a80a30a160fdc019805d0502018c016800500f601c40e484d105560b8c22a850b06a6116c21283950072174c31085f70ca213040ad85570a9e213c2ae85910402010c16583b7007e021c0774039872a109426882ab004a00e43e6867880f71c5c33087270e461a6c33f82ab084a01ce1ca84d1007101c6033800b08aa028c285803300ba18d4034c0610151018e01987070a761b22014c03303a6115c15d400b8a461d4403183ff07ee0244337806707c221bc2ec800500521aa43a583950ea21094016800b0b2e018401c868c80cf00cc35f4063835e1d0a02cc35506b202f201ec1651259005627980150cda00f436c4015802a016401e86ce80b3005421486d3007b061403f4017802e00f2028c0c30109013600480688073130401c404b801a012a024c4d102e1009625f8024808f13340584045897e1fa2021c4d10111010602c874680230044055400f801e02aa019c78501fd007603d8307003a00cc3fa8093018a01043f9808d0312059c10b8863034a05da020c093060e1fd4062807305ea023201ec315062602b40f7853c8073056c079882a804b0ca410283f10949006e34d80450d2d00160158005067200242914005800a1e1400d401f8056148a005c5970e961b0c03e86a902be1d4400680d30e72002c48b401b80120c32002c01f000e1f64015801f000e002400d8011000a029402884fb09fe04d40df81ab01ea156200dc01f000e00e400d8009000a1bb400d8025064602d441a4025804a20e201cc3ab075a1d1a012c02b004a00e42b6824e804b006c00f8007001200140d1802501061d1a012c01f000e006c0048005034624b200dc02b0012007c003803d0036096c3a380250a0200141ba8051125900f641c80250056007c00383f70a02002412781cd04b6020402880f509690096015801f000e0024138801b07ee113c2b6813500c620e200dc025012a010400d4025851a121c20780470086009200fc01f069900b601e80090996252c0248061005a230401684e70321012636984e70db500b634284e70d19007e00480b7005a013427f830711f6012400f403d80ce00f2034c53b0d9500f630a803d0e91019e03484ed00ce1b4a034c71d00d21a62033c4ed0d42019c030819a80d706dc15f811e80d3019c03084ed01ad00f6276871e800702ec001803c80cb21d440480d501520172015c06512720ac400680970452135c1fd815d013601c406c802b019618140548839059e01ac03480bf009e0f34051820508aa118c15980670ae605f43c680c10466247a065c02b013601c415884d7080e0d2416a402b82ba00ac0658838817f08a426b83fb02ba0e44399889f0862118c20c826f017d032e06c809b00e20ac400680970452135c20383fb07c205743c2806b0ce61814054804f01461154231873300ce0f3410282b302fa03042b980cb0f1a08cc38d40cb8562003410280cb02fa0d543ed869f02be1ae206cc4d7080e0852015c02b1071026e26b840701360364167841681b3135c203809b0de21b1429386e2813708a441c809b0e421b2c16785270e2d026e04d81370bd2026e158883905a6018400680970452135c20383fb07c21fcc2bd80df059e0d5c04d87150d521d0c361815f01b1026e15886730a4e026a06fc2b1001a1a4436886db0d921aac0af839309d20d7416f84c881371c943838393044a0a8c04d832705ce1c9a04bc229012e037c07282a90411039604b893881c71b8415486dc81bf197c154865a812f1f3411480970f461d4a04bc2ab012d037632c865d0ec6199206cc2df0726089415182c9064e227c03340d78cbe060433e40a38a1a0354285404f809e0174238850a80cf1acc35d84f10e3900a60148702802b199c2148662801b003406f80151272130c3288939098600540338670807b028c01e40679272130c41f801581ba00543f980150bb2019c3b7853b026d005606b8067002a140c246852281af1f6400a806100ce123400187c501ae02a445c850b01aa017200ac01501b207343d240678eda019c06fc939097e0f3206ec303127102fe27d834f09f9019e0ae800d927212dc3c0400380ce10dc173878f000602fc00640d989fa13fc224854880eb01d43a340d78a1e143420480998526017201ec3a3086e1e3c27d80bf007a04c404c8848814710f427d877904f2028a068c50b0a1a207c06a804e80d301a440c82e48127) (ReplayFast.packedGroup 5 0x6019800b00020a8400787d70a850006162800b004600cc00e802b0062007c0138001062201c43c9804d007d00060158033003e0074013800900160b1401e85690046150c194803100f60b9432a84f100ae0034040823d07fe006403b802f0092031c2ed86d30d9e0e742bf839f013e1e642c3822d0fce00540208000806300ac3b68823001215a40058023006600743ec801f00e2150c29d80b30652009c02286d30af2152c0744009801200cc00f402f830e1b4c15584f1072a01f4024402780de0192011c0330edd007640b80230032009c01582a1001e19d436388ff003a017a013c0230cea018403340238066008c013806700c2023a013c0230066006401582a1001e14cc168867f11fe00740f34025801e0b42005c00b01fd008e0bf80188043061400c401b8542003c36384e1003300cc0314017872e038200ac257065e0c4a007c033001e2472008c6930dce196408786e8801f0ab40ae82b1007219cc04286050036020c00485690ede00bc02980270e6600540128011001e1952008c01509c60aa419984bb00a2057c16480470a9e155c11285910ae615742c286e50cb209043f2805b013a0062007c0270072020c41c81630086207c00780690a1a026406781830171003e01c8083008620e40b18009004e00540428733004a014c15886730c0a006c2b484e305521dbc19984bb09e6142406882850022036c25a80e7004201cc229886104d2003c0db81bb09ee171c2e185950aee160402585550ace0acc1dd80dd02c210bc00b4021806e07040078078802300e404180430a120344142883902c6067c0138053003605bc04280090ad21dbc008812300760084036808b0062032424f4021802a1ccc01782b10ce6138c1548333097613cc15a804b0ae615e42c585c70f1a152c18a84f70046129c1208533015e00d2008c0390106010c28480d1050a035441c8163004e005400d8085001215a4271876f066612ec15884f300aa2184010806d009612d42e383b309ee00440dd806a8043008408e8838804f00e404188390f76118c28680d5009e0a2c0138435086601d421081270be6222c2e4407587620ebc03a81751269009e3dd82850516118c286841d004e049402a405380a602163eb891c81071dbc28c87c481030d641aa87c5001215a200dc0810f8a006c1ac87528103006c004856906aa1d4a021c50f0086142a00dc0590afa006a02ec05d03a600ac39e407f8056067203ec0ff047200340ca83070f0101ee321804d0c7101de015804d8a761db2014c01d01fd005e0268029002d00060268000806b00a401a40198052013400c40598d9a01643644073920e)) (q (ReplayFast.packedGroup 2 0xcc07f8001005607c415080290049000607f8001000620cc0ce400389ae00a400182a1001e004a001c0010052001c00680030eda00b400e8655000a038c008400587c200a4001800501fe1db400080230066150c29d805d05761fcc3648059002d000e07f87cd0036000c03f80018072000436480210cb9) (ReplayFast.packedGroup 0 0x40ca800480031d640018185000219aa002c0010dad000e35280019072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1977156 : (runProg 6 (evenMask 217) (s1977156,get4 s1977156 0) p1977156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  intro h28 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1977156 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1696,Z2684,(R Z3953 u96 96)⟩,⟨Z469,Z1958,Z2853,Z4056⟩,⟨Z907,Z2262,(R (R Z3209 u122 122) u125 125),Z4121⟩,⟨(R u28 Z1377 28),Z2466,Z3719,(R u28 Z1377 28)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1745,(R Z2752 u125 125),(R Z3981 u84 84)⟩,⟨Z616,Z2054,(R Z2910 u128 128),(R Z4072 u91 91)⟩,⟨(R Z1056 u69 69),(R Z2326 u125 125),(R u64 Z3271 64),Z4139⟩,⟨Z1451,(R u121 Z2516 121),Z3791,Z1451⟩⟩,⟨⟨(R u71 Z308 71),Z1824,Z2790,Z4023⟩,⟨Z686,(R (R Z2167 u105 105) u122 122),(R u57 Z2955 57),Z4088⟩,⟨(R u71 Z1146 71),Z2362,Z3320,Z4156⟩,⟨Z1512,Z2579,Z3868,Z1512⟩⟩,⟨⟨(R u65 Z399 65),Z1892,Z2833,(R Z4040 u84 84)⟩,⟨(R u65 Z828 65),Z2227,(R u57 Z3110 57),Z4104⟩,⟨(R u57 Z1232 57),Z2409,Z3596,(R u57 Z1232 57)⟩,⟨Z1576,Z2647,Z3918,Z1576⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1716,Z2694,Z3960⟩,⟨Z493,(R u71 Z1997 71),Z2857,Z4060⟩,⟨(R (R Z945 u84 84) u91 91),Z2266,Z3257,Z4125⟩,⟨(R u28 Z1382 28),(R Z2484 u128 128),Z3735,(R u28 Z1382 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1763,Z2758,(R Z3986 u91 91)⟩,⟨(R Z627 u69 69),(R u57 Z2070 57),(R u57 Z2921 57),(R Z4076 u91 91)⟩,⟨(R u70 Z1091 70),Z2330,(R u64 Z3275 64),Z4143⟩,⟨Z1460,(R u121 Z2525 121),Z3806,Z1460⟩⟩,⟨⟨(R u71 Z312 71),Z1833,Z2797,Z4028⟩,⟨(R u71 Z721 71),Z2191,(R u57 Z3011 57),(R Z4092 u96 96)⟩,⟨(R u71 Z1153 71),Z2371,Z3331,Z4160⟩,⟨Z1517,(R Z2591 u122 122),Z3881,Z1517⟩⟩,⟨⟨(R u65 Z411 65),Z1905,Z2837,(R Z4044 u84 84)⟩,⟨Z840,Z2234,(R u57 Z3117 57),Z4108⟩,⟨(R u121 Z1260 121),Z2414,Z3641,(R u121 Z1260 121)⟩,⟨(R Z1584 u96 96),Z2654,Z3928,(R Z1584 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1727,(R Z2698 u84 84),Z3968⟩,⟨Z575,(R u71 Z2003 71),Z2891,(R (R Z4064 u91 91) u96 96)⟩,⟨Z1035,Z2271,(R (R Z3261 u125 125) u128 128),Z4129⟩,⟨(R u28 Z1386 28),Z2488,Z3775,(R u28 Z1386 28)⟩⟩,⟨⟨(R Z188 u84 84),Z1784,Z2781,Z4011⟩,⟨(R u70 Z661 70),Z2117,(R u57 Z2929 57),Z4080⟩,⟨(R u70 Z1100 70),Z2335,(R u64 Z3279 64),Z4147⟩,⟨(R Z1476 u125 125),(R u121 Z2532 121),Z3835,(R Z1476 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1842,Z2803,(R Z4032 u84 84)⟩,⟨(R u71 Z729 71),Z2201,(R u57 Z3015 57),(R Z4096 u96 96)⟩,⟨Z1193,Z2381,Z3372,Z4164⟩,⟨(R Z1529 u96 96),Z2615,Z3904,(R Z1529 u96 96)⟩⟩,⟨⟨Z437,(R u70 Z1941 70),Z2841,(R Z4048 u91 91)⟩,⟨Z858,Z2251,(R u57 Z3124 57),Z4112⟩,⟨Z1300,Z2422,Z3696,Z1300⟩,⟨(R u65 Z1670 65),Z2663,Z3936,(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1741,(R Z2747 u125 125),Z3975⟩,⟨Z580,Z2035,(R Z2906 u128 128),(R Z4068 u91 91)⟩,⟨Z1045,Z2306,(R u64 Z3267 64),Z4133⟩,⟨(R u28 Z1392 28),(R u57 Z2502 57),Z3784,(R u28 Z1392 28)⟩⟩,⟨⟨(R u70 Z278 70),Z1795,Z2785,(R Z4019 u96 96)⟩,⟨(R u70 Z674 70),Z2158,(R u57 Z2951 57),Z4084⟩,⟨Z1110,Z2358,(R u64 Z3283 64),Z4152⟩,⟨(R Z1480 u125 125),Z2564,Z3841,(R Z1480 u125 125)⟩⟩,⟨⟨Z368,Z1880,Z2808,(R Z4036 u84 84)⟩,⟨(R Z789 u96 96),(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4100 u96 96)⟩,⟨Z1216,Z2388,Z3385,Z1216⟩,⟨Z1535,(R Z2642 u123 123),(R Z3910 u91 91),Z1535⟩⟩,⟨⟨Z457,(R u70 Z1949 70),Z2846,Z4052⟩,⟨Z889,Z2257,Z3204,Z4116⟩,⟨(R Z1320 u122 122),Z2430,Z3712,(R Z1320 u122 122)⟩,⟨(R u65 Z1682 65),Z2676,(R Z3946 u84 84),(R u65 Z1682 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1701,Z2685,(R Z3954 u96 96)⟩,⟨Z472,(R u7 Z1967 7),Z2854,Z4057⟩,⟨Z913,Z2263,Z3211,Z4122⟩,⟨(R u28 Z1379 28),Z2470,Z3721,(R u28 Z1379 28)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1746,Z2753,(R Z3982 u84 84)⟩,⟨Z619,Z2059,(R Z2911 u128 128),(R Z4073 u91 91)⟩,⟨Z1057,(R (R Z2327 u105 105) u125 125),(R u64 Z3272 64),Z4140⟩,⟨Z1455,(R u121 Z2519 121),Z3792,Z1455⟩⟩,⟨⟨(R u71 Z309 71),Z1825,Z2793,Z4024⟩,⟨(R u71 Z714 71),(R (R Z2168 u105 105) u122 122),(R u57 Z2956 57),Z4089⟩,⟨(R u71 Z1148 71),Z2363,Z3321,Z4157⟩,⟨Z1513,Z2583,Z3873,Z1513⟩⟩,⟨⟨(R u65 Z402 65),Z1895,Z2834,(R Z4041 u84 84)⟩,⟨(R u65 Z830 65),Z2228,(R u57 Z3111 57),Z4105⟩,⟨(R u121 Z1249 121),Z2410,Z3602,(R u121 Z1249 121)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2650,Z3920,(R (R Z1581 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1721,(R Z2695 u84 84),Z3962⟩,⟨(R Z521 u91 91),(R u71 Z1999 71),Z2858,Z4061⟩,⟨(R (R Z948 u84 84) u91 91),Z2268,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4126⟩,⟨(R u28 Z1383 28),(R Z2485 u128 128),Z3737,(R u28 Z1383 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1774,Z2764,(R Z3989 u96 96)⟩,⟨(R Z628 u69 69),(R u57 Z2076 57),(R u57 Z2922 57),(R Z4077 u96 96)⟩,⟨(R u70 Z1093 70),Z2332,(R u64 Z3276 64),Z4144⟩,⟨Z1465,(R u121 Z2528 121),Z3823,Z1465⟩⟩,⟨⟨(R u71 Z313 71),Z1837,Z2800,Z4029⟩,⟨(R u71 Z723 71),Z2193,(R u57 Z3012 57),(R Z4093 u96 96)⟩,⟨(R u71 Z1155 71),Z2372,Z3335,Z4161⟩,⟨Z1525,(R Z2592 u122 122),Z3882,Z1525⟩⟩,⟨⟨(R Z417 u105 105),(R u6 Z1918 6),Z2838,(R Z4045 u84 84)⟩,⟨Z845,Z2236,(R u57 Z3118 57),Z4109⟩,⟨(R u121 Z1261 121),Z2416,Z3652,(R u121 Z1261 121)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2657,Z3930,(R (R Z1585 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1730,Z2700,Z3970⟩,⟨(R Z577 u92 92),(R u71 Z2004 71),Z2892,(R Z4065 u91 91)⟩,⟨Z1037,Z2297,(R (R Z3263 u123 123) u125 125),Z4130⟩,⟨(R u28 Z1387 28),(R u57 Z2490 57),Z3776,(R u28 Z1387 28)⟩⟩,⟨⟨(R Z190 u84 84),Z1786,Z2782,(R Z4015 u84 84)⟩,⟨(R u70 Z664 70),Z2138,(R u121 Z2943 121),Z4081⟩,⟨(R u70 Z1102 70),Z2341,(R u64 Z3280 64),Z4148⟩,⟨(R Z1477 u125 125),Z2537,Z3837,(R Z1477 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1847,Z2804,(R (R Z4033 u84 84) u91 91)⟩,⟨(R u71 Z730 71),(R (R Z2217 u105 105) u123 123),Z3052,(R Z4097 u96 96)⟩,⟨(R (R Z1210 u84 84) u96 96),Z2382,Z3373,Z4165⟩,⟨(R Z1530 u96 96),Z2616,(R Z3905 u84 84),(R Z1530 u96 96)⟩⟩,⟨⟨Z451,(R u70 Z1944 70),Z2843,Z4049⟩,⟨Z860,Z2252,Z3158,Z4113⟩,⟨(R (R Z1317 u92 92) u122 122),Z2424,Z3707,(R (R Z1317 u92 92) u122 122)⟩,⟨(R u65 Z1673 65),Z2666,Z3938,(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1742,(R Z2748 u125 125),Z3976⟩,⟨Z586,Z2045,(R Z2907 u128 128),(R Z4069 u91 91)⟩,⟨Z1048,Z2317,(R u64 Z3268 64),Z4134⟩,⟨(R u28 Z1393 28),(R u57 Z2503 57),Z3786,(R u28 Z1393 28)⟩⟩,⟨⟨(R u70 Z279 70),Z1797,Z2786,Z4020⟩,⟨(R u70 Z676 70),Z2161,(R u57 Z2952 57),Z4085⟩,⟨(R u71 Z1139 71),Z2359,(R u64 Z3284 64),Z4153⟩,⟨Z1481,Z2565,Z3854,Z1481⟩⟩,⟨⟨(R u1 Z370 1),Z1883,Z2810,(R Z4037 u84 84)⟩,⟨Z792,Z2223,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4101 u96 96)⟩,⟨(R u57 Z1220 57),Z2389,Z3390,(R u57 Z1220 57)⟩,⟨Z1538,(R Z2644 u123 123),(R Z3913 u96 96),Z1538⟩⟩,⟨⟨Z463,(R u70 Z1950 70),Z2847,Z4053⟩,⟨(R Z892 u84 84),Z2259,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4117⟩,⟨(R (R Z1321 u92 92) u122 122),Z2433,Z3713,(R (R Z1321 u92 92) u122 122)⟩,⟨(R u65 Z1685 65),Z2678,Z3948,(R u65 Z1685 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1707,Z2687,Z3956⟩,⟨Z484,(R u71 Z1993 71),Z2855,Z4058⟩,⟨Z916,Z2264,(R u64 Z3219 64),Z4123⟩,⟨(R u28 Z1380 28),(R Z2482 u128 128),Z3722,(R u28 Z1380 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1754,Z2754,Z3984⟩,⟨Z622,Z2060,(R u57 Z2914 57),(R Z4074 u91 91)⟩,⟨(R u70 Z1086 70),(R (R Z2328 u105 105) u125 125),(R u64 Z3273 64),Z4141⟩,⟨Z1456,(R u121 Z2522 121),Z3803,Z1456⟩⟩,⟨⟨(R u71 Z310 71),Z1828,Z2794,Z4025⟩,⟨(R u71 Z717 71),Z2170,(R u57 Z3003 57),(R Z4090 u96 96)⟩,⟨(R u71 Z1150 71),Z2365,Z3327,Z4158⟩,⟨Z1514,(R Z2588 u122 122),Z3875,Z1514⟩⟩,⟨⟨(R u65 Z405 65),(R Z1900 u69 69),Z2835,(R Z4042 u84 84)⟩,⟨(R u65 Z832 65),Z2230,(R u57 Z3112 57),Z4106⟩,⟨(R u121 Z1251 121),Z2411,Z3613,(R u121 Z1251 121)⟩,⟨(R (R Z1582 u91 91) u96 96),Z2651,Z3924,(R (R Z1582 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1722,(R Z2696 u84 84),Z3964⟩,⟨(R Z526 u91 91),(R u71 Z2000 71),Z2859,Z4062⟩,⟨Z1032,Z2269,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4127⟩,⟨(R u28 Z1384 28),(R Z2486 u128 128),Z3739,(R u28 Z1384 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1775,Z2770,(R Z3990 u96 96)⟩,⟨(R u6 Z638 6),(R u57 Z2078 57),(R u57 Z2926 57),Z4078⟩,⟨(R u70 Z1095 70),Z2333,(R u64 Z3277 64),Z4145⟩,⟨Z1466,(R u121 Z2529 121),Z3830,Z1466⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1839,Z2801,Z4030⟩,⟨(R u71 Z726 71),Z2194,(R u57 Z3013 57),(R Z4094 u96 96)⟩,⟨(R u71 Z1156 71),Z2374,Z3337,Z4162⟩,⟨Z1526,(R Z2593 u122 122),Z3883,Z1526⟩⟩,⟨⟨Z421,(R u70 Z1938 70),Z2839,(R Z4046 u84 84)⟩,⟨Z849,Z2238,(R u57 Z3122 57),Z4110⟩,⟨(R Z1263 u91 91),Z2419,Z3653,(R Z1263 u91 91)⟩,⟨(R Z1586 u91 91),Z2659,Z3932,(R Z1586 u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1733,Z2721,Z3972⟩,⟨(R Z578 u92 92),Z2005,Z2897,(R Z4066 u91 91)⟩,⟨Z1039,Z2299,(R u64 Z3265 64),Z4131⟩,⟨(R u28 Z1388 28),(R u57 Z2493 57),Z3778,(R u28 Z1388 28)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1789,Z2783,Z4016⟩,⟨(R u70 Z667 70),Z2140,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4082⟩,⟨(R u70 Z1103 70),Z2356,(R u64 Z3281 64),Z4149⟩,⟨(R Z1478 u125 125),Z2562,Z3839,(R Z1478 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1852,Z2806,(R Z4034 u84 84)⟩,⟨(R u71 Z732 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4098 u96 96)⟩,⟨(R (R Z1214 u84 84) u96 96),Z2383,Z3376,Z4166⟩,⟨(R Z1531 u96 96),Z2618,(R Z3906 u84 84),(R Z1531 u96 96)⟩⟩,⟨⟨Z453,(R u70 Z1946 70),Z2844,(R Z4050 u96 96)⟩,⟨Z876,Z2253,(R u64 Z3172 64),Z4114⟩,⟨(R (R Z1318 u92 92) u122 122),Z2425,Z3708,(R (R Z1318 u92 92) u122 122)⟩,⟨(R u65 Z1676 65),Z2674,Z3944,(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1743,(R Z2750 u125 125),Z3978⟩,⟨Z590,Z2048,Z2908,(R Z4070 u91 91)⟩,⟨(R Z1051 u69 69),(R (R Z2323 u105 105) u125 125),(R u64 Z3269 64),Z4135⟩,⟨(R u28 Z1394 28),(R u57 Z2505 57),Z3787,(R u28 Z1394 28)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1799,Z2787,Z4021⟩,⟨(R u70 Z677 70),(R (R Z2164 u105 105) u122 122),(R u57 Z2953 57),Z4086⟩,⟨(R u71 Z1142 71),Z2360,Z3317,Z4154⟩,⟨Z1485,Z2567,Z3861,Z1485⟩⟩,⟨⟨Z391,Z1886,Z2811,(R Z4038 u84 84)⟩,⟨(R u65 Z821 65),Z2224,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4102⟩,⟨(R u57 Z1223 57),Z2394,Z3410,(R u57 Z1223 57)⟩,⟨Z1547,(R Z2645 u123 123),(R Z3914 u96 96),Z1547⟩⟩,⟨⟨Z466,(R u70 Z1951 70),Z2849,Z4054⟩,⟨(R Z894 u84 84),Z2260,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4118⟩,⟨Z1348,Z2435,Z3716,Z1348⟩,⟨(R Z1687 u105 105),Z2679,(R Z3949 u91 91),(R Z1687 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1710,Z2690,Z3958⟩,⟨Z490,(R u71 Z1994 71),Z2856,Z4059⟩,⟨Z937,Z2265,Z3237,Z4124⟩,⟨(R u28 Z1381 28),Z2483,Z3733,(R u28 Z1381 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1760,Z2755,(R Z3985 u91 91)⟩,⟨Z625,(R u57 Z2067 57),(R u57 Z2916 57),(R Z4075 u91 91)⟩,⟨(R u70 Z1089 70),Z2329,(R u64 Z3274 64),Z4142⟩,⟨Z1457,(R u121 Z2523 121),Z3805,Z1457⟩⟩,⟨⟨(R u71 Z311 71),Z1830,Z2796,Z4026⟩,⟨(R u71 Z720 71),Z2183,(R u57 Z3010 57),(R Z4091 u96 96)⟩,⟨(R u71 Z1152 71),Z2369,Z3328,Z4159⟩,⟨Z1516,(R Z2589 u122 122),Z3876,Z1516⟩⟩,⟨⟨(R u65 Z408 65),(R Z1901 u69 69),Z2836,(R Z4043 u84 84)⟩,⟨(R u65 Z837 65),Z2232,(R u57 Z3116 57),Z4107⟩,⟨(R u121 Z1252 121),Z2412,Z3620,(R u121 Z1252 121)⟩,⟨(R (R Z1583 u91 91) u96 96),Z2653,Z3926,(R (R Z1583 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1724,(R Z2697 u84 84),Z3966⟩,⟨(R Z574 u92 92),(R u71 Z2002 71),Z2886,(R Z4063 u91 91)⟩,⟨Z1034,Z2270,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4128⟩,⟨(R u28 Z1385 28),(R Z2487 u128 128),Z3763,(R u28 Z1385 28)⟩⟩,⟨⟨Z161,Z1777,Z2771,Z4000⟩,⟨(R u6 Z641 6),(R u57 Z2080 57),(R u57 Z2928 57),Z4079⟩,⟨(R u70 Z1097 70),Z2334,(R u64 Z3278 64),Z4146⟩,⟨Z1468,(R u121 Z2531 121),Z3833,Z1468⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1841,Z2802,Z4031⟩,⟨(R u71 Z727 71),Z2195,(R u57 Z3014 57),(R Z4095 u96 96)⟩,⟨Z1158,Z2377,Z3341,Z4163⟩,⟨(R Z1528 u96 96),Z2594,Z3884,(R Z1528 u96 96)⟩⟩,⟨⟨Z428,(R u70 Z1940 70),Z2840,(R Z4047 u84 84)⟩,⟨Z854,Z2241,(R u57 Z3123 57),Z4111⟩,⟨Z1269,Z2420,Z3658,Z1269⟩,⟨(R u1 Z1647 1),Z2660,Z3934,(R u1 Z1647 1)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1736,Z2738,Z3974⟩,⟨(R Z579 u92 92),Z2028,Z2904,(R Z4067 u91 91)⟩,⟨Z1041,Z2304,(R u64 Z3266 64),Z4132⟩,⟨(R u28 Z1389 28),(R u57 Z2499 57),Z3780,(R u28 Z1389 28)⟩⟩,⟨⟨(R u70 Z277 70),Z1794,Z2784,(R Z4017 u91 91)⟩,⟨(R u70 Z668 70),Z2154,(R u57 Z2949 57),Z4083⟩,⟨Z1105,Z2357,(R u64 Z3282 64),Z4151⟩,⟨(R Z1479 u125 125),Z2563,Z3840,(R Z1479 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1860,Z2807,(R (R Z4035 u84 84) u96 96)⟩,⟨(R Z786 u96 96),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4099 u96 96)⟩,⟨(R (R Z1215 u84 84) u96 96),Z2385,Z3384,Z4167⟩,⟨(R Z1533 u96 96),(R Z2641 u123 123),Z3908,(R Z1533 u96 96)⟩⟩,⟨⟨Z454,(R u70 Z1947 70),Z2845,Z4051⟩,⟨Z880,Z2255,Z3183,Z4115⟩,⟨(R (R Z1319 u92 92) u122 122),Z2427,Z3710,(R (R Z1319 u92 92) u122 122)⟩,⟨(R u65 Z1679 65),Z2675,(R Z3945 u84 84),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1744,(R Z2751 u125 125),Z3980⟩,⟨Z610,Z2051,(R Z2909 u128 128),(R Z4071 u91 91)⟩,⟨(R Z1053 u69 69),(R (R Z2325 u105 105) u125 125),(R u64 Z3270 64),Z4138⟩,⟨Z1428,(R u57 Z2506 57),Z3789,Z1428⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1823,Z2788,Z4022⟩,⟨(R u70 Z679 70),(R (R Z2166 u105 105) u122 122),(R u57 Z2954 57),Z4087⟩,⟨(R u71 Z1144 71),Z2361,Z3319,Z4155⟩,⟨Z1502,Z2570,Z3866,Z1502⟩⟩,⟨⟨(R u65 Z396 65),Z1889,Z2817,(R Z4039 u84 84)⟩,⟨(R u65 Z824 65),Z2225,(R u57 Z3106 57),Z4103⟩,⟨(R u57 Z1229 57),Z2401,Z3579,(R u57 Z1229 57)⟩,⟨Z1575,(R Z2646 u123 123),Z3916,Z1575⟩⟩,⟨⟨Z468,Z1952,Z2850,Z4055⟩,⟨(R Z895 u84 84),Z2261,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4119⟩,⟨(R u28 Z1376 28),Z2463,Z3718,(R u28 Z1376 28)⟩,⟨Z1693,Z2681,(R Z3950 u91 91),Z1693⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1977156 ok1977156)
