import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (node (lf 3020251173) (lf 123159932829786) (lf 3020251173) (lf 3020251173)) (lf 1695823) (lf 132507057823949)) (node (node (lf 10109040946669330530323) (lf 1089543) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 93091568025196665124454420) (lf 6510157849) (lf 132507192107185)) (node (node (lf 14832378013) (lf 16644104312) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 140202833862875) (lf 14093889002892771967038)) (node (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 62129454243941) (lf 3178773))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 16040714443) (lf 62129856929839)) (node (node (lf 810733704834072708) (lf 14228168788) (lf 810733704834072708) (lf 810733704834072708)) (lf 104465954168982) (lf 14698504347) (lf 8389599349)) (node (node (lf 14966595743) (lf 704529) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913260) (lf 106390194929471084095471648) (lf 8658083961)) (node (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 136904835916005) (lf 3227943))) (node (node (node (lf 756683911430455428) (lf 3457393) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 1080978823360118928) (lf 140203907735783)) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 105180088500219139439820828) (lf 7986798647)) (node (node (lf 88521290514576) (lf 589848) (lf 88521290514576) (lf 88521290514576)) (lf 69823216705567) (lf 106993846205060452603936802) (lf 141304224751857)) (node (node (lf 57727649128487) (lf 138550948364346) (lf 57727649128487) (lf 57727649128487)) (lf 58829979623499) (lf 131407546245323) (lf 3473717))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 6510272597) (lf 9372026984762097385646)) (node (node (lf 981886983952621714) (lf 14227767303) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559963) (lf 9298167940976811344028) (lf 14020102025498287898684)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (lf 11806492702015303909424) (lf 129757741613220) (lf 3547567)) (node (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 5436448837) (lf 62129722662989) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 7449747535) (lf 139104127590605)) (node (node (lf 1237139) (lf 1089560) (lf 1237139) (lf 1237139)) (lf 103366442524836) (lf 52233044189211) (lf 132506789224625)) (node (node (lf 8117414157133615939732) (lf 17046757502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107757) (lf 140202699612367) (lf 141304358756543)) (node (node (lf 8412490009117514285188) (lf 128654940913716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530505183301) (lf 62129454243913) (lf 3162395))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 47830433718291) (lf 15033171973) (lf 47830433718291) (lf 47830433718291)) (lf 3825655861) (lf 68725987057755) (lf 8389566565)) (node (node (lf 12819095703) (lf 15301640209) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 9445746397716005126304) (lf 8658067577)) (node (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 56630687899719) (lf 136904835899561) (lf 3457321))) (node (node (node (lf 9887797121271134814212) (lf 3391859) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 1745043) (lf 140203907735727)) (node (node (lf 50031738740763) (lf 196615) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 139103053766869) (lf 141303956185273)) (node (node (lf 2617548835) (lf 15033171992) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 107598678076773038304280612) (lf 1157564759124410608)) (node (node (lf 89464347826477860678582280) (lf 14630469704) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12175256455500821782594) (lf 130857723322538) (lf 3408183))) (node (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (lf 3557187619) (lf 6510272585) (lf 70926084202605)) (node (node (lf 6241361947) (lf 14630469639) (lf 6241361947) (lf 6241361947)) (lf 104466222637210) (lf 69825498701915) (lf 141304224653501)) (node (node (lf 29140078370853) (lf 125355600674856) (lf 29140078370853) (lf 29140078370853)) (lf 11806492700915523780640) (lf 108203214782563847118798886) (lf 3244301)) (node (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 100344827939109294114947140) (lf 68726792429613) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 125359358771296) (lf 11611234469) (lf 11611234469)) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 46732801122323) (lf 12080685108) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 1558297154291458074) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 12080021521) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 1144037465621479582) (lf 140754602934462)) (node (node (lf 56627600613411) (lf 139650057355316) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 62129454227529) (lf 3178785))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 138553901154406) (lf 4228243499) (lf 4228243499)) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 47832447049751) (lf 15435874309) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 51133398294557) (lf 7852564533)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 4228309023) (lf 7181475939) (lf 8658034801)) (node (node (lf 127005875298467) (lf 12482953274) (lf 127005875298467) (lf 127005875298467)) (lf 113263053914246) (lf 61030211084331) (lf 3195179))) (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (lf 3288719401) (lf 6241820741) (lf 140203773485263)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 139103322218709) (lf 16712007864)) (node (node (lf 3422871587) (lf 16107044888) (lf 3422871587) (lf 3422871587)) (lf 140200551833759) (lf 107598678076773038304034852) (lf 3195139)) (node (node (lf 128105521160357) (lf 15704342600) (lf 128105521160357) (lf 128105521160357)) (lf 129207314784459) (lf 1941613) (lf 3359035))) (node (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (lf 3691405331) (lf 5839069209) (lf 111225898279995991999184976)) (node (node (lf 6241361941) (lf 15301927012) (lf 6241361941) (lf 6241361941)) (lf 4094124085) (lf 69825498701855) (lf 140754468700348)) (node (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644359235) (lf 131407277777063) (lf 3162383)) (node (node (lf 102816082649251) (lf 15033172054) (lf 102816082649251) (lf 102816082649251)) (lf 15906480331) (lf 132507057873101) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12685025453) (lf 136354475212896) (lf 12685025453) (lf 12685025453)) (lf 14966989007) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 12483338298) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 93696104730989123407757334) (lf 14832853195) (lf 974947)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 53332690051153) (lf 70927023841401)) (node (node (lf 56628003266595) (lf 12214517814) (lf 56628003266595) (lf 56628003266595)) (lf 1026932878448541828) (lf 66528037642281) (lf 3309861))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 123709085573325) (lf 132507192090855)) (node (node (lf 18143619768341) (lf 16107044869) (lf 18143619768341) (lf 18143619768341)) (lf 8120639541) (lf 68725987057741) (lf 8523800679)) (node (node (lf 6509830173) (lf 11274616856) (lf 6509830173) (lf 6509830173)) (lf 34638576148527) (lf 6913024067) (lf 141304359002353)) (node (node (lf 8486322024707362447494) (lf 126456320278586) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5436416069) (lf 61030076604459) (lf 3522861))) (node (node (node (lf 9961593105864873607174) (lf 3424633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 14295802005) (lf 9372026984762366017742)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 139103053717709) (lf 68726792364093)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 1144019321196232862) (lf 130307497435301) (lf 3416479)) (node (node (lf 8560118009301034107016) (lf 17046683720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1053955576194228418) (lf 62129722712109) (lf 3522875))) (node (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 6510256153) (lf 111225898279994892218925104)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 69825364418639) (lf 69826438225983)) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 1614019) (lf 127558852591782) (lf 3293455)) (node (node (lf 837765199746654370) (lf 16107044950) (lf 837765199746654370) (lf 837765199746654370)) (lf 14832738501) (lf 130307900350637) (lf 3342667))))) (node (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 7315234859) (lf 125358956118106) (lf 7315234859) (lf 7315234859)) (lf 5436465227) (lf 132507057823917)) (node (node (lf 10134659219) (lf 1187845) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 8120770585) (lf 141303419363561)) (node (node (lf 12684861589) (lf 16912449543) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 123710025195679) (lf 115457138711701987074490430)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 55530236715075) (lf 66527500755045) (lf 3195157))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (node (lf 8707709976289488486564) (lf 131956697071716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14966972615) (lf 69826572574823)) (node (node (lf 954848892909928580) (lf 704517) (lf 954848892909928580) (lf 954848892909928580)) (lf 101167352037526) (lf 999920078253801626) (lf 8121131109)) (node (node (lf 10671579287) (lf 1187926) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913244) (lf 1153045214564942032) (lf 70927023743073)) (node (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (lf 43435608825923) (lf 136905372803303) (lf 3375401))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 1080987069898653840) (lf 132507192058063)) (node (node (lf 32437539397651) (lf 17046683653) (lf 32437539397651) (lf 32437539397651)) (lf 8120639529) (lf 123709890977997) (lf 7986667575)) (node (node (lf 123156108132496) (lf 14227767320) (lf 123156108132496) (lf 123156108132496)) (lf 69823216672799) (lf 1876069) (lf 141304224751841)) (node (node (lf 57727649128485) (lf 139650460008506) (lf 57727649128485) (lf 57727649128485)) (lf 50033081278531) (lf 131407546245291) (lf 3506485))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 5839167561) (lf 9372022478413690945710)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 9298167940976408625308) (lf 14020088509751603462204)) (node (node (lf 29139809902627) (lf 11274993704) (lf 29139809902627) (lf 29139809902627)) (lf 11806492702015303909408) (lf 1892455) (lf 3383707)) (node (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6241787981) (lf 68727060930637) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 5302214727) (lf 139104127590573)) (node (node (lf 1220629) (lf 11274616837) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 51133398212635) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 196625) (lf 1302559) (lf 1302559)) (lf 8389107741) (lf 140202699612319) (lf 140203773386943)) (node (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042054213) (lf 62129454243881) (lf 3195163))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 1712209) (lf 69826572574767)) (node (node (lf 30238650343447) (lf 15033475168) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813353) (lf 53332555816989) (lf 8389566549)) (node (node (lf 14966579351) (lf 15435874321) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 1153045214564843680) (lf 70926889525345)) (node (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (lf 56630687883331) (lf 136905372803241) (lf 3506473))) (node (node (node (lf 1417349) (lf 3424627) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 1794243) (lf 140203773485287)) (node (node (lf 50031738707987) (lf 1105944) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 139103053766861) (lf 17181909224)) (node (node (lf 2885984291) (lf 15301640216) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 107598382910851810972958756) (lf 1157564759124345056)) (node (node (lf 89464347826477860678565896) (lf 15033172040) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12175328513094859710530) (lf 1071986469458493610) (lf 3424567))) (node (node (node (lf 270353) (lf 3441021) (lf 270353) (lf 270353)) (lf 3557187603) (lf 8120967255) (lf 62129856946257)) (node (node (lf 2214830101) (lf 15033171975) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 53332690034719) (lf 139104127525053)) (node (node (lf 55528357437477) (lf 126455112319016) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 108203214755541699262988326) (lf 3260685)) (node (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 14027432139) (lf 110016382146554406048989228) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12684992683) (lf 126458870415456) (lf 12684992683) (lf 12684992683)) (lf 100949364644900102929465414) (lf 9298240007368015970476)) (node (node (lf 29139004497941) (lf 12214255621) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407855654) (lf 1558296054712582170) (lf 974965)) (node (node (lf 2080595991) (lf 12080783412) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 1144037465621381278) (lf 1153061708313116862)) (node (node (lf 30239724216359) (lf 102266795671606) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182403) (lf 62129454227497) (lf 3277089))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 139653412798566) (lf 7449468971) (lf 7449468971)) (lf 62128917192781) (lf 69826438324271)) (node (node (lf 86871553228934) (lf 15436128358) (lf 86871553228934) (lf 86871553228934)) (lf 31339772715033) (lf 68725718605901) (lf 7852433461)) (node (node (lf 2214846489) (lf 16643981329) (lf 2214846489) (lf 2214846489)) (lf 8523341879) (lf 6778806339) (lf 8658034785)) (node (node (lf 6715398561535624495238) (lf 119859250413626) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 126457193447558) (lf 59930565173291) (lf 3244331))) (node (node (node (lf 918828892453732484) (lf 3252619) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 6241820693) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399019) (lf 123709890928797) (lf 140754200363192)) (node (node (lf 6644097059) (lf 16643981336) (lf 6644097059) (lf 6644097059)) (lf 860289795624386718) (lf 130307766132933) (lf 3219847)) (node (node (lf 8560118009301034123428) (lf 16107044936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 129207314800843) (lf 62129722712165) (lf 3391803))) (node (node (node (lf 1319057) (lf 3359103) (lf 1319057) (lf 1319057)) (lf 3959840787) (lf 8120885273) (lf 111225898279995991999184944)) (node (node (lf 6241624093) (lf 15435874311) (lf 6241624093) (lf 6241624093)) (lf 4094124077) (lf 69825364451415) (lf 1153060608667254972)) (node (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644392003) (lf 128108608413863) (lf 3211535)) (node (node (lf 129204361715875) (lf 15301640278) (lf 129204361715875) (lf 129204361715875)) (lf 14027432133) (lf 132507057873069) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 16040730831) (lf 62129856929895)) (node (node (lf 99516339626131) (lf 589829) (lf 99516339626131) (lf 99516339626131)) (lf 93696104730988573316399126) (lf 14832853147) (lf 974899)) (node (node (lf 10805829787) (lf 589841) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 6510338081) (lf 70927023841393)) (node (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 1026937276495052932) (lf 62129453998121) (lf 3326245))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 132506252353743) (lf 140203907735787)) (node (node (lf 18143619768329) (lf 16107217008) (lf 18143619768329) (lf 18143619768329)) (lf 31339638497305) (lf 68725987057693) (lf 8523800663)) (node (node (lf 6509830169) (lf 12080021528) (lf 6509830169) (lf 6509830169)) (lf 34638576148511) (lf 6913024035) (lf 141304359002337)) (node (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135754491495030974873608) (lf 13355938164705535475786) (lf 3375413))) (node (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 7583703085) (lf 120960574849172) (lf 9372026984762366017710)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 139103053717661) (lf 14020102025498824900700)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 1144019320927797406) (lf 129757943210180) (lf 3449251)) (node (node (lf 1400875) (lf 14227783764) (lf 1400875) (lf 1400875)) (lf 5167996997) (lf 68726792478821) (lf 3350935))) (node (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 93091568025198314593337380) (lf 8120868937) (lf 132507192107241)) (node (node (lf 14832345243) (lf 16107044871) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 69825364418591) (lf 14093889002893308969054)) (node (node (lf 125905692565667) (lf 12080185396) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 1071984270166769830) (lf 3326223)) (node (node (lf 1053937981860438178) (lf 16643981398) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15906480325) (lf 139104127639757) (lf 3375437))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288703013) (lf 126458467762266) (lf 3288703013) (lf 3288703013)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 1794139) (lf 132507192074449)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 140202833862863) (lf 14093884494345342271550)) (node (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 55531042021443) (lf 57731273498697) (lf 3227925))) (node (node (node (lf 1122437) (lf 3539301) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 16040714439) (lf 62129856897103)) (node (node (lf 1237015) (lf 1089622) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 1810525) (lf 8121131093)) (node (node (lf 12819095707) (lf 14630469649) (lf 12819095707) (lf 12819095707)) (lf 1135011022429847708) (lf 1013431976714698912) (lf 8658083953)) (node (node (lf 100616656707747) (lf 131953610063926) (lf 100616656707747) (lf 100616656707747)) (lf 56629748359235) (lf 136904835915945) (lf 3408169))) (node (node (node (lf 630789) (lf 3539313) (lf 630789) (lf 630789)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 1794261) (lf 132507192058031)) (node (node (lf 50029725442067) (lf 17046741118) (lf 50029725442067) (lf 50029725442067)) (lf 101717107974313) (lf 139103322218715) (lf 2039929)) (node (node (lf 123156108116112) (lf 704536) (lf 123156108116112) (lf 123156108116112)) (lf 105015911309487) (lf 59930162520101) (lf 141304224686305)) (node (node (lf 89464347826477860678582308) (lf 14227767368) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 58829979639883) (lf 130307900137643) (lf 3522869))) (node (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 8120885333) (lf 1974385)) (node (node (lf 2214830107) (lf 704519) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 1826911) (lf 114852675792886373586534460)) (node (node (lf 55528088969251) (lf 119858042454056) (lf 55528088969251) (lf 55528088969251)) (lf 11806492702015303843872) (lf 61029808365607) (lf 3178765)) (node (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6241755205) (lf 68727060930605) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 138553095848026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6375989323) (lf 9298240007368016167116)) (node (node (lf 29138736029715) (lf 11275378728) (lf 29138736029715) (lf 29138736029715)) (lf 101167217803412) (lf 52232909840411) (lf 9445818464107210014896)) (node (node (lf 2214846491) (lf 1187864) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 1144037465621479630) (lf 140754603065566)) (node (node (lf 8412526040113757855876) (lf 136351522422836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042086981) (lf 57731273269289) (lf 3244315))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (lf 62127843434569) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 15301640197) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 51133398294605) (lf 8389566517)) (node (node (lf 14966841503) (lf 15704342545) (lf 14966841503) (lf 14966841503)) (lf 8523341883) (lf 1153045214430625952) (lf 8658067569)) (node (node (lf 100617059360931) (lf 12482838586) (lf 100617059360931) (lf 100617059360931)) (lf 56630687948871) (lf 1080992019110461608) (lf 3522857))) (node (node (node (lf 1417373) (lf 3473779) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 1794195) (lf 131407411994831)) (node (node (lf 10404224882845128286226) (lf 11274616839) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717040857256) (lf 139103053766813) (lf 140754200363192)) (node (node (lf 6644080675) (lf 15435874328) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 107598678058756990325784612) (lf 3162371)) (node (node (lf 101716168335525) (lf 15301640264) (lf 101716168335525) (lf 101716168335525)) (lf 120410416455883) (lf 129758144315562) (lf 3473719))) (node (node (node (lf 401425) (lf 3473789) (lf 401425) (lf 401425)) (lf 3959873587) (lf 6510272537) (lf 62129856946225)) (node (node (lf 4093911069) (lf 15033491552) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 69825498701911) (lf 140754468831452)) (node (node (lf 55528894308389) (lf 128654135607336) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 108203214782563847118569510) (lf 3293453)) (node (node (lf 129204227498147) (lf 139652204838996) (lf 129204227498147) (lf 129204227498147)) (lf 13758980293) (lf 132507057873125) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 15906218155) (lf 128657893703776) (lf 15906218155) (lf 15906218155)) (lf 14027448523) (lf 9298226494919463764140)) (node (node (lf 46732801155093) (lf 12214902838) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730989123407855638) (lf 1558297154224209946) (lf 958563)) (node (node (lf 4228112411) (lf 12214255633) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 1144036915530023070) (lf 140203706269886)) (node (node (lf 56628003282983) (lf 12214403126) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 66527500738601) (lf 3178789))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 62128917192777) (lf 69826438291535)) (node (node (lf 100065692762246) (lf 15704342533) (lf 100065692762246) (lf 100065692762246)) (lf 3825639465) (lf 68725718605853) (lf 8523817079)) (node (node (lf 6509830175) (lf 16912449553) (lf 6509830175) (lf 6509830175)) (lf 8523341871) (lf 6778806307) (lf 8657969249)) (node (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453701) (lf 59930564976683) (lf 3260715))) (node (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (lf 7583703087) (lf 14832804037) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 12214255623) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 139103322218701) (lf 2072701)) (node (node (lf 3422904355) (lf 16912449560) (lf 3422904355) (lf 3422904355)) (lf 1144019321196298414) (lf 130307766132901) (lf 3227907)) (node (node (lf 8560118005452542083208) (lf 16643981384) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 129207314768067) (lf 68727060930667) (lf 3440955))) (node (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 6510256201) (lf 111225898279995991998988336)) (node (node (lf 10805813403) (lf 15436144742) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 69825364451407) (lf 139104060407996)) (node (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 130857454854342) (lf 3244303)) (node (node (lf 129205167055019) (lf 15435874390) (lf 129205167055019) (lf 129205167055019)) (lf 14832771277) (lf 139104127639781) (lf 3162443)))) (node (node (node (node (lf 73733) (lf 3375461) (lf 73733) (lf 73733)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 13893198023) (lf 69826572574827)) (node (node (lf 117110136283283) (lf 1089608) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091751) (lf 14967070923) (lf 811059)) (node (node (lf 10805829783) (lf 1187912) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 6510321745) (lf 70927023841377)) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172895966150788) (lf 66527500509225) (lf 3162407))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 3825410069) (lf 16643981317) (lf 3825410069) (lf 3825410069)) (lf 66524279119913) (lf 68725718556749) (lf 8523800631)) (node (node (lf 87046200935750735069642768) (lf 12214255640) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705591) (lf 7181459523) (lf 141304358969585)) (node (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (lf 1663051) (lf 13355938164705535475754) (lf 3391797))) (node (node (node (lf 1433735) (lf 3473785) (lf 1433735) (lf 1433735)) (lf 7583703081) (lf 6376054855) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 589831) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 9298167940976811344076) (lf 14020102025498824900668)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 129757943210148) (lf 3482023)) (node (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 6241755211) (lf 59930565189677) (lf 3375425))) (node (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 93091568025198314593337364) (lf 5704851481) (lf 141303419363565)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 14093889002893308969022)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 1630403) (lf 130857387475110) (lf 3490067)) (node (node (lf 1417261) (lf 16912449622) (lf 1417261) (lf 1417261)) (lf 15906611405) (lf 139104127639725) (lf 3457359))))) (node (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 10403111059) (lf 196613) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 52233044189259) (lf 132507057856721)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 8389107765) (lf 140202833862815) (lf 141304358887615)) (node (node (lf 6641602578041397330052) (lf 126455917625396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734412161093) (lf 57731273498665) (lf 3277077))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 16040845519) (lf 62129856897071)) (node (node (lf 30238247673875) (lf 14630469637) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 53332555817045) (lf 8121131061)) (node (node (lf 14966579355) (lf 15033171985) (lf 14966579355) (lf 14966579355)) (lf 1135011022027194524) (lf 1153045214564941984) (lf 8658083937)) (node (node (lf 127004935774371) (lf 136351656640566) (lf 127004935774371) (lf 127004935774371)) (lf 56630151028807) (lf 136905372803301) (lf 3424553))) (node (node (node (lf 368669) (lf 3359091) (lf 368669) (lf 368669)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 1745091) (lf 140203907735759)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 123709890977949) (lf 113643749955258445950943288)) (node (node (lf 1335331) (lf 14630469656) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 107598678076773038304280644) (lf 141303956250849)) (node (node (lf 89464347826474012186542088) (lf 704584) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 58829979607107) (lf 130857723322570) (lf 3359031))) (node (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959857203) (lf 5839167513) (lf 62129856946281)) (node (node (lf 1946378261) (lf 1106006) (lf 1946378261) (lf 1946378261)) (lf 104466222637226) (lf 53332690034775) (lf 141304224653533)) (node (node (lf 55528894275619) (lf 123156577386536) (lf 55528894275619) (lf 55528894275619)) (lf 11806492702015035408416) (lf 108203214782563847118798918) (lf 3195149)) (node (node (lf 10994736881380318601250) (lf 131955623329876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7315628109) (lf 68726792429645) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 6375989319) (lf 9298240007368016167084)) (node (node (lf 46731190509587) (lf 12080021509) (lf 46731190509587) (lf 46731190509587)) (lf 103366241058964) (lf 1558297154291458122) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 11274616849) (lf 4228128799) (lf 4228128799)) (lf 68723570810909) (lf 1008928926708908190) (lf 140754603065534)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 66528037642341) (lf 3277083))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (lf 62128917192783) (lf 61030076833871)) (node (node (lf 47832446984211) (lf 15301910628) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 68725718605909) (lf 7852564565)) (node (node (lf 8191210140627843104918) (lf 16107044881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309039) (lf 6913040483) (lf 8658067553)) (node (node (lf 127005338427555) (lf 116560715481146) (lf 127005338427555) (lf 127005338427555)) (lf 98530627489893313900199942) (lf 1925227) (lf 3162411))) (node (node (node (lf 1679517) (lf 3506547) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 1744981) (lf 131407411994799)) (node (node (lf 10404368998033204142098) (lf 11275395112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858475176) (lf 123709890928845) (lf 17181909176)) (node (node (lf 2886000675) (lf 15704342552) (lf 2886000675) (lf 2886000675)) (lf 140200551833775) (lf 107598678076771388835266596) (lf 3187075)) (node (node (lf 101716705222823) (lf 15435874376) (lf 101716705222823) (lf 101716705222823)) (lf 120410282221763) (lf 130857655943338) (lf 3522871))) (node (node (node (lf 663569) (lf 3506557) (lf 663569) (lf 663569)) (lf 3691405347) (lf 8120885321) (lf 62129722695729)) (node (node (lf 6241394717) (lf 15301640199) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 69825498701903) (lf 140754468831420)) (node (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (lf 5033746499) (lf 108203214782563297027211302) (lf 3326221)) (node (node (lf 129205167038635) (lf 14630469718) (lf 129205167038635) (lf 129205167038635)) (lf 14832738507) (lf 139104396091627) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 11879686309) (lf 131956428636256) (lf 11879686309) (lf 11879686309)) (lf 14027448519) (lf 9298240007367613317292)) (node (node (lf 46732801187861) (lf 12482723845) (lf 46732801187861) (lf 46732801187861)) (lf 93696104703966975552176150) (lf 14967087323) (lf 958515)) (node (node (lf 6375596059) (lf 12215001142) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 1843297) (lf 2105473)) (node (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (lf 954875284410613892) (lf 57731139051561) (lf 3227941))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 101553310987325458780586000) (lf 69826438291503)) (node (node (lf 100066162565254) (lf 15704563818) (lf 100066162565254) (lf 100066162565254)) (lf 3825639449) (lf 68725987057749) (lf 8121147479)) (node (node (lf 2214830105) (lf 17046683665) (lf 2214830105) (lf 2214830105)) (lf 8523341855) (lf 7181492323) (lf 141304359002361)) (node (node (lf 8486322021408760414342) (lf 125356808634426) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5436416071) (lf 61030076801067) (lf 3309867))) (node (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (lf 3288703017) (lf 14832803989) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 12214919222) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051498) (lf 139103322218653) (lf 70926889492573)) (node (node (lf 6644129827) (lf 17046683672) (lf 6644129827) (lf 6644129827)) (lf 1144019321196298398) (lf 128108474179749) (lf 3350935)) (node (node (lf 8560118009301034123400) (lf 16912449608) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 981897982156300482) (lf 62129722712141) (lf 3506491))) (node (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (lf 33538661834789) (lf 8120967253) (lf 111225898279995991730552880)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 8389107771) (lf 69825364451359) (lf 2089087)) (node (node (lf 125905424130211) (lf 100067638165556) (lf 125905424130211) (lf 125905424130211)) (lf 13624713411) (lf 130857454854310) (lf 3260687)) (node (node (lf 129205167022243) (lf 15704342614) (lf 129205167022243) (lf 129205167022243)) (lf 15906513101) (lf 130307900350669) (lf 3195211)))) (node (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 14966972619) (lf 62129856929871)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 104465954168998) (lf 14967070875) (lf 1666396741098553394)) (node (node (lf 12819112095) (lf 14227767313) (lf 12819112095) (lf 12819112095)) (lf 851282596235411612) (lf 6510321697) (lf 8658083965)) (node (node (lf 88859811084653856798556166) (lf 125356540198966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1026937276964839556) (lf 132506789404901) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 1008921229322190992) (lf 132507192090799)) (node (node (lf 2214797321) (lf 16644087928) (lf 2214797321) (lf 2214797321)) (lf 66524279119897) (lf 68725718556701) (lf 7986798679)) (node (node (lf 123705863954589) (lf 12482723864) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 7181459491) (lf 141304358969569)) (node (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (lf 50032947060803) (lf 13355938164155175485482) (lf 3424565))) (node (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (lf 132503030849709) (lf 12618104422856248573974) (lf 9372026984762365821102)) (node (node (lf 981871590655615122) (lf 1105992) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 8265136760400524181660) (lf 14020102025498824769596)) (node (node (lf 93469629776035) (lf 11274879016) (lf 93469629776035) (lf 93469629776035)) (lf 11806195463340117327904) (lf 127558718357668) (lf 3514795)) (node (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 7315497035) (lf 68727060930661) (lf 3408193))) (node (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (lf 93091568007182266614972436) (lf 8120967241) (lf 132507192107217)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 123710025195727) (lf 14093889002893308837950)) (node (node (lf 99517413531813) (lf 12080300084) (lf 99517413531813) (lf 99517413531813)) (lf 1663171) (lf 1908841) (lf 3522835)) (node (node (lf 3288703019) (lf 17046683734) (lf 3288703019) (lf 3288703019)) (lf 8707854109071898132676) (lf 139104396091621) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c0294bd5809e014418f4bd3825a0d625e8c73d0d952f3e21a861b0b1217543384bcd851a0a2408180a297970bdc4dd4aa3954600ac2af4bc98e5e2e1a5e3c2af178b09b41958292978716ac5a4484990921a7a5d3c6c1032e2e9c2b34ae980762ba25e0c64906961c3a5dfc3510e212ef6133826513252eee35986b113c12ee61c58bb78d3e151c411884c976305b45d88b64976b128c1bf83d8976714bc2988a2a8ee321843b84bb1958a09ea5d7c37707b12eb62b38b090a8d2eae133827a97530d241524ba795060a4a5d2c26514f92e8e2ed86da8cf3097433c4ba18b02151a5cfc64b0e19208642d882097332e6443d4b9d84ca2e1c1548b9a95eb177c57a8b750db52e6e43587cb05291f3e3f387ce973320b42b34b978a5e177c3a74b9582da09fa561cac30dfd2e4e42087e29723160435c8af516ae1bfa5c7cb570df52e3630c86fc97170ca414f4b898b4215da5c3c3070d5a1b7a561cac30d8d2e1643d86771083210c4204b83865a1bf25c0c5d316ff14c42a44b7d8d3a0a4a3bac77500b12dee2ea86da90cf1f7c1b147a58f4a219a5bcc5d10ab92dde17e86de924716ac365491d92462434238891c96eb2abc4324b7390e22b2413d487390e62dc643a883a96df2c5c36f4b6d962e1bea5b5c61b16d314dc2b34b6784ca09ea5b2c6b102da2aaa5b1c1bf0ce52d862d0866096bf065c2b44759832e1a7c2b4875910912d763928333161e2d6e1498b5990f21f2e42d87ca96af21e45aac85b10552d4e357816d04f62b145564b5184ba0722402c80510a92d3e12e8672969b187437d4b4b889a0372588c72716212d2616586cc968f06c42be4b45898a1bc2565c32d15951f9643e83630ec31d843f24b438c5a159a5a0c4350e5619e259fc26d052929365268820967b0b1c1444b3b886a19c259cc735086a19e259bc3a90ad52cd6316856896670e242a34b3186560a52597c5db0db91d4643187508ecf1d9c02c4a5f875210d4338883b10ea1afc52f4b2d84ca0a52595c09304f92ca61788362964f0ae413382f114b51d963b280488e9f0e2c2a3474d8e9e1d320f0c09504f907760ee81e10922123c06380cb078e0f045344b25958a15223fac725065a1c021cec8610fe90c8e1bb83ed07390c86191804d06412c8e37886ef09b621623b1c6df10ca1d8c4398a5883af06ac0eb46458c8a06bc2bb4a8b95160f5a590c3f9072d2c7e58f8b2112be164c4e64b218b3616444b44b1f9446274c2cb896e963b2c0c4e7859712d52c0e2c2858712bd29d62668a748f8b1f1458186c696370ccc37e4aed95da221a58cc6db162f2b044324b158c462b7a589c63b152d1e9643487a4962313b4587c6bd06661bfa403c85b100d201643a8804961b008400e858b161709740e54b09955e2072583c43907fd2c161d485668813101c2044b038ec2217a3bdc8150eaf01643ab877a96030bf416c4aff8d7218d437d4afd858e1b42576caed11452bee30080528f5b1d843d647a790b61e9a57ccac110392aee011802115752166302885895ef29343df4af58c462bce29785668aa314bc2b5454b8a961a542a84af1835615da577c4ed0d761bfa576c47111352bae32a870c902f1bec560881695d3091c0334ae78b4e1b2a572c5a30d952b8e16386ce95c31ef43ef440988121bea3dec8690f792b7e56086fc903f21a440f48598c0e014a3d1ca650f4515be316856e8f8f1f1c43a87dc8eb71d6c42c478990c21e2256ec12d06b52b6e37f84110df91dce02c80cf0ee61e2e431878a95b30b1c15047a985ee1b7a3aec75d0f512b5e34f87bb10ea211a56ac60b00a52b4e42b8ad190d2219a567cac10f752b3653287ba8eb31d644144acb89d21bfa441c8830f512b263b087c4958f0b2c3684ac590461f02561c855158321d44394abf89521b7a55ec3a70acd2aee297854c9107210c42e47a190a61e823f9c2d70fa31d8c3e847ab910621fc1a3834500cd1d7e3d5875f0fe52ae62fa86ee956f0b1c1514ab58e8e1b2a559c78f0f6b20e43da4ab184ce0bf413d47198e321b1a557c875104d2ab6357838b0a992aae297854895170fbc5454aa984ca21cc43c87630eb61eec3ee87cb04fa0d8c05c8294954f089c0f14aa58abe15741fd860300a52a8e2af855d07f60e5a54cc42515312a860fb85ce953f14c42e985bc953b069c2d28578953714c42ed85ba9533092c0334a978e7a1c3254ac6ad060e1c7c36e4a9387e208540294a918c36284a547c1c5151b209c43a87a295170fc43764a898c8e1ce43864a87816202bc5404a85929202544c14a838f9a20b6421882c9503066c0ce8a5194a2001253fc1610ac1208e3ae882294fb02b414a4a7b832e0a4a53cc3fd0b8d29de2b0855b0b52061a533c00502de299a53ac4cb00a529ce18c8a5c94e317242e7822107e2014a537c5670752272a3b3c7730ea701243a9876694db186c2b4474d8e9a0012535c3d50b9929a60028a6780921d34430876494cb21d43e34a638e6e1c32530c7370e1d297e413856694bb17f42fd805294b71a9c13d4a598d7a0cf437e4a578bbe295618386dc94a71afc2b34a5180b21d444318772949f1dcc02c4a4d8eb621aa525c3770b8d163e351858f0d8d11fe52589f108fe271a525c46b08de272a524ca491496276c23589de949711dc23289f0949327a44fd84611431) (ReplayFast.packedGroup 6 0x9744424c3b93d6286c61cc46113f930de5d680cc986b1aec4bf4c3393da1aec4ed4c3194521aec4f94c27930611844bf4bdf97be305e61389de97df11844b14bdf97be27c423c894497bf119c230894897bb238c5e7c7fd10ed2ec629787fc959f0cb444c8acf0dfd2eb63c58a4e91330bc444c4b7796ee2eb450084f313e12eb627484ed13dd2dde50e89ff09ce283a59ac26d052523b647e88ec96430cac17b83608c1f07dc3074af5886610bc3b34a919346176c4cf4a57872a1582525c2450492057a484c1af0af9241629b86b91669240650a84a9140d23f619686fe91eb23d451d85db145123e630d85ba91eb28ec4738a2891e32ecc2ed854691db2c3c4c948e78a62151a469c8d3146a176c51148e38d7a0cf437f451180c2144a286c51100c61432462c12b016511fe23f88c491bf2a4450a407180e2009246dc8d712b60ac449c48d785820abc49e48d38baa177c51048cf92e226fc4c688c11449232e50884a91405231e4a380ad133521d643a86db0dba0bf44c184a9130122ae00988aa918b28644fd846d12a5230617e85df11662bdc36e48bf807a00ec2be48b78b8e224430b488982b62222459c16d086d22be2c0896a91570274450c28d051608740c4487590ea1b6a44cc267056a05b413d489586560abc1b048918b8e08542e748858d822212446c13b05820da2444c211030d2216136832b055e065c14988818f8e0d8243fca4b072a0f5c2e34875936a12a44d9486982d62aaa431c2651759218638d8af490b7161c5bb48538d562c82428c72d14ad15be35c856e8d6b1a8435a401991760062427c8a510b5213645088529097225442848499182213a423c8ab1099210e45f884a90732314424481b916e211a40cc89d1085204e4488838901f222440d480b91662062404c8af10251f6e446880e80cf22644054037910a2022016c8810059006e00d87da804b009401b4043804a010a008c01100cd003e0078066801b0034033401991fa006242dc8e70031214e471801890a3235c00c484f920a0062426c8ed0031212e48080189093242400c484791f20062421c8df003120e646980189037232c00c481991ea0062409c8f10031203e46780189017236c00c4809918e006202ec05d0031016e02d8018807b00f400c403b80760062016c02d00311f6e43f801880bf017c00c403980720062024c7db00911e6e3ed879a80b3204c02c476b90721daa3aac8390ea9001642980048f2f214c3cb478590a61e122a0c8630a811fde43187f68f63218c3d8478390c61e0a3d7c8610f5d1e76430879c8efb216c3be47fd90d221223fdc86910151f4e43487d28ef321d43bc47e790ea2022106c7e7041902063f380808fb31f9c3ec476f90321dba3dcc819101d104e42184128d3f214434f477f909e1a7a3bec84b0d3d1de6423869e8eef213434f454190361502209c7fd08250fa63fd83e8841b1ee410640818efe02023b7c77d010101663bc80588ed71ddc02c40498ede01223b4c76900911d563b58048800b1d540024bad8d2e30c25cbc6c117b92bd62c08af495530ab45544b538b2e2d4a5aec6bd16b92dde3588bb096cb14bc5d64a8780622a1a540c03315012cbe34d8bde964316245cb4a578d52295a558c6ad182d0c3e356830e954f1cac5e747198d522cba2b7c5370add1ad635a8718888716045f744418d5a2dda21fc58716c910de3568ab0827b01ac09e4099803e02620b8c02102e105ce0108172833f00cc0cf41a1806606821d7c035075d0e3e011838e876701bc21b43b180562c821cdc03d0761098e01e83b2828700ac1cd407780ee110a0a0c077087d028603b8440804f009c05040a3804e028a03ac07504c501ce0398140808301cc0a14037806e01020a2c0730289010e01b8042953307fc5534397807a2a62059c039016502de01c80b6816b00e405a41b9807606e20d9c03b036506360158396805300a40c641b7807606da0ddc03b037506d601d81b4873300ac1cc439f80560e7a0c5c029031506260148188830f00a40c34baf87da2eba191c02b064530c634e826f02e21522617c13b056e0d8a271c10709c630b60288326985713cc4ed4c2990e61bf21dac3b50ce1309e4e28c2588d2276a611c4ed13b530862d486d0906b210c41a4c1f84f61efe42d87be906321a44184c1d8bee171c1f6855a983717c42f980528ee31dc402c4c19842a07ea5b4c3a916d112ee1f68560861f12ec18786de846f08e411b8292982f024c187827c982b03c413e476d8092204c3b64c138baa1b72608c4a913b9303e34683f70d213036238894297e32fc433847518ea20012605c22b04520a4a3f5c8630fd530262e989e4980f05741734c0590e619ca601c4a90db53006360819b0a7615a25ffc62d0df52ff60fb82e697f717544f24bf98b521b325b8c671104f2dc44134bf793b6250c23889c497eb276c23789c497e719cc5f8c6dd15f72b4441e460f85da0b9c07c8a708c07180c57d460d8c1a01443074bef8a5e1ae45f6c6230ad12fae2c98b4e97d309b419e82d897cf2f9c35e86c313fd2f9e4cc86bb13552f9651986bb13e92f8e0d882a486af013c026861086ab0d5c030835497c313ec37f4bdf8d3a2e665cc86fc97bb15b4415c82b10b621e437e4bdb92ce285c50e89b504ba0cb41b04bd989b613640294bd789aa)) (q (ReplayFast.packedGroup 6 0x12dc220886b0f7e099c17e827d012a255a28dc04b065a1ed44b3851b1992099c17e86370dfe21e443b87bf15a209f422984408c6f13ec4f8451b8a36259c2428cd11992249c454826705fa18dc66786fc8c6f099c17e862b0c6e08cc50b8a1305ae168c3ea87d90f7e21c45d588b30dba05845bc8a1099a3259c49388a911d612146648cd099a7099c43588650f7e1df43e882d905ae055c2db81e5008e05a406780910501334613382fd199a2b6c667c87910ee1efc56887d3193e32b422082d9097a332c3c48764999b099c17e876b0ee21e3c66684410dba12f425f87650fe732b410187f30f753336133886b10ca1efc3e88ccb05b11ed613382fd096e110443287d115820b6416b86fd0dfe2bbc278896310d6121417e82b504661efc1338bab195a332c0b1878f0efa1ed42db81e4812f025c1404ccb84ce327c13e8091019d332615d8948998f20b43bb4c278a5e2d4a0ffc1e505b9012e0ff804b184e11144be4cc58a622622661c98b0c46261a660c9890c3a262a65fc6f10dde182c53a48158a6a14cc3a8404b83fe012c40a8cbb888a277a40aca1d12ce249c4758267090a0bc415a8815197609f265ec62d1429205615a82f1065a099c3dd87bd0fa22b043ef82d905ae1bf437f8363022e08cc20880e50ee21d5c3c88815027a119c27e4cbb812a2522611ca170c3a2852025cc23009630e265bc15d03f1012e61181ff009632da65cc2bb12ad329e1788ca6996f11844ff4cb5865626aa657c779103a15225f7c2bd0f170aec4a9404b8096146e2278a4884af1e343c780050f6a050629e81e480972fbc15a8bef0096095c48e8cb509da1be40a0878b0fc232bc37882ef0a360d8a657c4cd05e232dc452885882830b4430c82670dde1bb41778bd5099a2eac18f87bb0f7a086410987df196e32bc0a089f2996f30bc1b0825d12a10506346868f0b46050420a85cb17661de265acbef04ae1e2c43c88fc99670e2c2a5425784ae05b447e84ed09e232cc4f985f50bfe27e430e89f699670b4437786ed099a0c7c377821905de1be4276816d0c3232cc3de87df185e0d844f9825d195e2542659c6ef04320bbc0b4816302da18641338485193e09f4048809513e632bc4a8825d0c3a18ac1b087df0fa60b6416b8ab3819e2acc0f24caf8b4e1a3212bc257068232ba655ca230c3a288212bc48504ad012e0258cab170532c629889f6995721e43c5c7bf05e22eaa025c04b1705089e0c7890480972fbc65584ef09e20cb443c87bf193e05b4242804b10fa1d84178836306c201ac12e822711de17fc47d404b90f21efc64f88770fa605a40b1816d04ce121416886ef0dda0bbc48e84cd04fa0b6416b831f0122033c025878f0f161ed443e876110f22d540b0836306c201ac12e8251037e070c52781e5120a23bc47988fb0b422a92655c6fb10fa1d846558341194932be43e8761194932b617c8169175532ae2428bef0df6095e43c88770fa621f43b087bf193e099c13f832d05e230bc1b08bab04fa0b6416b825104ae058c04880cf0f1a1e3c3da81e50a7a2324002453d8a7a1df2654c4ed12c5329e04a8c2f15c209f261fc2f1187e1bfa652c2f1026a0d8a651c0ad1271328615386ce993f099c17d8bad812e09f2113c87d0ec221dc3e988790f7e099c19682f105b20b5c13e836100fa033c1138bac993b0044006803a993709f407382d88b7f16f41ef85be99331e2c3d881e505ba01f40674c978f62293a64ac59f0ab917862f084330ce11f160b685950f8a2eaa632c16d0a95308e61181fe98c721f43b088770fa621e43df8267065a0bc46314c23984611144f64c23888a25846118c648ee708cc3b94c6584ce121419682f1056a319437f4c9394ba1bba528c5390a762942648c6390ae9323e30e8a58991b1f6443e4c8b812a24e2561c32d05862b0a644c92b11e61d9a643c53d0ff932162af855b043e061a641c97118d628f2640c25d06c131fe0e581c90292068263ec25d11192a2e2fa8a8b17b21bb263dc197120931e651a843513a12a2e30586ef043a084c2b085c90b9a0e4c2108a8a98ef0e743b2427f803e008413f41ff83fe2f7a63ac7d5101a077416b4c41820e137a0ffcc4108fe07fc639ca1b1897312c4fe4c718ec221f20ffc1ff18df28744ff846913b107fe0ff8c6d93062f6e623897e83ff2ddc16881ff12ce0cb417882b50dfe21e443e87bf0ec22eac5ed81610bfe31a62d3855c98cf168436541ff96ee07fc4b188fd10fa1d8419682f1056a0d8412e8c6683ff11a423689c904ce113c19682f115de21e443b887d0f7e1df43e9876105ae0b640ab80c7019631a463686d3054e0d8413e822703fe02643c387b50a6e0792636c5a713a6257c635c25d056a0d82634c6cb0b42273a633cae713f1319643c887710fa1efc3e9876118c709f416c8c2f06c6039403e810d019e02643c2878c98c30cf414a4c5f8a6e18b43fe88770df53176212839a98b716842ba446b948a287423589fe9883310462cca1118af27cc62ac46d1295314e50d8a4308d627f2628c341067e1d9a620cb77188227fc4b18acf12fd313e2d186cc989b286c625c46913ad31066208c499306311e234897a988b09b45e74c41988a11a46238c4112e9311e56789d8988b287456789669887032c5344c41865a0bc45778c3f90fa1d846178938987b) (ReplayFast.packedGroup 6 0x2b6c37e8163022e01f41198059149e1d443db8cfc95870ad45618d03865a33c467dcc710dfd2b0e51e89d30b3a2b0a641cc8305e21dce3f087df0fba1efc3e98ac1195a2eac16c877305ad33c61788c8099d722645014c8385e2320a674c5990d8d33862d186d0970b18ac1298b848097012c6364cdd85fe336e2f286dc96c7110c2ef8b6315552e165c286fc99a716842ae4ccf858204ec1b34c6f832e2cd20c8c53b032215a23e2c32d0f89012e0258c6e999733ac09e4a6b8f1e1edc53585cd07a22bdc0b082810122033c3be80551993055c6644c638f7e09f217cc4bd097e314422982f889e31db43db82fd04ce13c2025c04b187f25244e5847113e10e8e19f834105fa099c15d8b2b156210dc13e8c1109821da40b1808d085a00141d183c28ee72b6c37e8163022e08cc25bca4f0c3a338223ccad10f91012e0258939009612044af404b80960bf41338c3f065a336c23c8773096e110443287d115820b6437f8adb0dfa045c6654773928611e617e82670ee60aec66d847918c61bfa665c8c91216099c43287d105ae08cc02c876b0f6e1e3c6694af7831a15823b9c4b7195213be57b844088f30aec23c82670ee6336c44f88e109dd32a615d81e0994f2bdc13e447988f2247a64dc5a10da113c621b8c9b09e130fe0258c3f194b11145bb4c3f889e0cb466d8cf10dfd30e600f802105012bd62bf86d095df12a42204ab383b6186431581e50f6e1db42e4892c8f0301bc57a44f185ba058c0f24257856e329a025c04b1952012c1968c3e809711fc025878104ae30e44f5425784ce1d0412b84f1065a0bc415a825d06c21f843ef87dd0f7e1f4c560827d175632b416c86ff0dfa2b6c0738163022e13a4315861d11d2249464c8a4e89e3099c4f38a0911f622e44978cfb09d2129c19682f110ee2b3c3e987fb14460b5c0ee848f03b628d41de85f50b99095e2428aef09e221e443b887d0fa61d8468087bf04ce279c47d88b9065a0bc415a8ca506c209f45d582d905ae32b4128807d02c6095c66544f1890a099c4a888fd09e20cb417882b504ba1bf41b0862b0c3a1f843ef87bf0fa632b413e8bab05b20b5c03e80e702c62aca577cce905760cb45778ca713b51e06222878118952cae15d8b2b195a1d4a3c0c44f08fe012c3a08ccf19ba21e443b887d0f7e1d843c08d01865a31ae1788c6a99ff14bc3be47818fa6099c47d88b9065a0bc415a836306c209f45d582d905ae32b409c825100fa058c04c87810f5e1d3467ecc8703c933761968cdc99f72b2c5044ccf809611fc6678ce990fa1d8467a4ccf85761d0419682670dfe1bf456d84e909e223a44928a0905e233d4674862b0fc21dac3df878f165609f404680ce85f3099c17c8cce95a72b4c2204cf98ac233de44485cc99df22242ae44ab8b3e17fc2ae4413895633ba1e1c7530eca293c3a686290786104a5cac08b172933d61968cf385e230ba678c2b518c5175e21885d70ce133be063849099db1fec24a4ceb8ed61e4a674c26705e230bc16c8ce78fa61f7a60ac267182933962fa86f4982b0bec60a4ce387ce1d4a670c7b103c92cae13382fb1655329e1338ca699bf0b7466cc1db0b91012e0258c6c98c30bfc36e820305ad30461a0833f149d244e236897e914f09b4630487585ee1f1609d83628c67244c0068011001e204a025c04b18dd12e61df848e8097012c1538cd9056a012a187c4b71821012e25c804b061e259c4b2832d19b50c3e25c826700960bf41878a01065a18cc3dd8ac90fa22b0443882d90dfe12242204633865a18cc17e8bab195a22cc0b081631422337c5008927115223ac13382fd05a221d422085d107ce12d43b48b770dfe21e443b877d0fa60b642ae80cb0b42001429c8a128c67280413382fd14321f145088cdf0882229c3dd87d10c65337e4328ac119bb2ddc37f48a785fa099c5d5816105a221d422085d1114e1ad42bf855c914f215c42a87d30c672b0416c84890dfd146e3e9851a861f12e4025832d061e336c45388e9124a33743dd8ac9158221c431986fe99bb336c49288e9114e0c3c13382fd05a22eac6568163128e13bc37f887910ee2b443e9887508820b6416b83e70eda18dc3be87b700aa332266dc4a909d2110458b86fe9977044c03f80ce897312e46374c9b822a18da28dc07d05ba1ff41188cc88973146c25c8cba9023099c17e84410dba0f9c3f984c101d203c416c827d0f7e1f52260c4c10eaa204225cc51b090a012c1968c9b09720a9c66cc2bf0d9e25c266bc00f0fb512e6445890f04ce0bf41878ca90dfe21e443b87bf15a21f4c5d5827d08820b6416b8201029601f425c87690eda1d543cb87b70f1e05cc067871900aa0792668c00f1085326e2228c9a861f099c17e830e9937334466b430f861e21ac43287bf0fa2326a66bc8e1123e227c242826718c61bfc4a184ef0ee70c3c57b8ab089df13bc278826705fa18cc43588650f7e1f44560827d05b20b5c37e808d0ee518ce27784f104ce0bf422086dd09721fcc3a9876d149e20dc31986fd10f221dc3df87d30c6e0b62319c26705fa18cc119862b05ae17ac3ea87bf11651fce13387f2857f0afc49c4cd5857624f2668c2bb1285333e0b48280999316cc0f24cb9888a27a23dacbab195a058c534463784ce32b413e875500fa1e3c067451b8096146c50e89751972))) (q (q (ReplayFast.packedGroup 6 0x94c27a84f705f221ac43287bf0fa22b0421b8cad05ae342437e8163096d0be627b84f505fa099c2208cdd091212cc25a82d90ea61f64527887d1a11094e01881c9126623fc45e8a0b04a6219415e8cb884a700c40e4893311fe22f417e82670a2e204415e87bb04a50af617e82670fa22b0416c8d0915b6045c66641ff8bbe19c2034c031039224cc47f88bd057a2b24438844119ba07fc50584f500d107fe49988ff117a32e40ff82f8857b072417e82bd09e627ea15ec267141611144f482539952254a0ffc4f913f5072617e8267057a1664674885710ba215456887bd0fa6210456084410dba337461c8a5b1a1230542e885e30baa058c0e482d715661bf20e4cc1504ce0bf461c86f91a161d9427887af091207fa02bc2d70b621bf2018ca3d057a167417e82670062279c654895080631114681402b83860bf4133804b0a2e320c01580310dfe21e443b87a70f7e1d6c56887d308821b7466e82d705b217442f185d5067e03a413382fd18720b4421b827d19d205840b18933119e1d4c3b2875510021ebc3c3855d03ca15fc02a805704a62e14117863707660724257803f0b6d00c6018833f857a27ea018c03110f21d6c67489fa806300c437d892113f618a43118cad04ce09fc19f833d05fa1664674885710ba2b443ae84410dba30542f1866d0ed231443d0802f18fd00ae02581c319062fbc01542f9897e12f46284069896612d4628402b85fa099c018827d005601a437f887910ee1d6c5688ce90882114c4f44069874601a41df82f910f221dc3ad8ad119d2110425789e8877f24cc48f8ce9095e2b4a17cc6fb0c5210dc0b18cad04ce0bf413e827f1182304417c8ce913d2327c04884af18a21d4422083bf06e321943f3848e85f31bec3148c110f62188c5a6833f0682099c17e827d04fe215c42e8ad10ffa110436e854106e23054259866b0a360f0a034c33f195a099c13f82fd00d221e443b875b15a21f4c67484410dba24cc4f484bf097a17542784069867e0cf41a083a30df62d3417c862300d10e8e47f846511c101a621b8163195a24cc0348ce90342215c1d1879e85f31bec3148b4d067e0d0421b8163195a099c17e827d04fe30441d1885719d227a464f82f91932110425cc7d910e10e8e13382fd04fa2b443e98441182a3262018c2fd04ce1eec56487d1158221c442f86ff0df62d3422086dd19ba33a430c8629146e17442f188bd11fe24cc62880e919bd00ae17e82670a2e0b4413f827d0116111401586ff10f221dc3ad8ad10fa633a422086dd05ae0b6447f8933119e282c2528c15096617442ea81db0196116c51b87b50efa111c1ca85390b9a1724517864d07ad00ae13382fd04fa10dc0b18cad04fe113c015887910ee21ec3ad8ad119d2110436e88ff1266282c60a84b30eca1d543d7878713aa146c1d1809880570cfc19e843702c632b413382fd04fa113c46086fb169a188c314802b09721ad43cf81a100d2304401a803111fe117c4028ce880d301a403689330b3233a444181c88d6b1e0c3d881e50b6e0b743ea87d70efa1ee42a08373092916de06580c7013112e621b8163195a099c17e827d141616dc6748c1515a500ae37d8629169a0cfc1a0843702c632b413382fd04fa09fc558808d0b6e00ac43588650eb61f9c67488ff12661dd46288005096612e2015c267156218a43118619067e0d0417e827d011632b413f88c108821b7425284b30ba2199c336866b08b632242248447005622fc35a88ef1252314235ac381195a0cfc1a0826704fe322419e83290d6a2cac628879f006a00bc46e8c7f07771d7c1dd46b5925a245443f8be300c602ca2dbc33f0682282c474892519d2304442b87d319311676564885f0d6a16744e941c380962b0c0e189730b6e13943a182d11a2625943b9c4f312c5078615b81e08b6f1d0c65082f1065a099c37f887d0ec221e43df827d06c6022c09884fb1916258227dc74309a2116c296852708320fcc05041c39586099c02581c309f6240c49a8a3f065a0bc415a877289f734543a184e505a2344c15a84fb0f7a1f7c67e44fb89f61d0c58a85b7113227ca2dbc4f709ea32b43a1826718ce0cb41788cf117561f843ef87dd02c61df43e98ac105ae342437e85b70c460794479892b192d2c56675832d19e2319c3ee8b15140913ee13384fb09f213cc4748925065a0bc415a8cf10fc21f7c3ee87bf0fa62b045d5827d195a0b6468486fd02c6039c527861d193134563a184e505a2340c689c4c50a4e1bb437880ff1703088418f477b8b262e0227ec77b09f9340e5048acf89e627e20e1cac30096070c45d8a3e926310741cd41c3838622ee15a8d0283871d0c133832d05e20ad456786ff144621e443e87bf16aa1d845d5827d06c2070c0df88bb12621b2c4a885a1012a28b44f38905088a2a2c51a4b8182da2e02688c6fb169a188c5154ac39586258c4b8846f12bd2b0e15a826715851dce3b98cf09a1f0b4c37e4d0d90461dda685c06f00da19da684c33f0c561bf256ac60915a9341e4108548990727e44e9846f14792c9e29b87fc85f7125424780cb018e12b4534409784ce0bec04b4ac395862c9c68388ff12660cb46414d0799d2217c682c76119fb0cb46784b27856a099c51e88fb117224bc4e9832d05e21674363885710aa1ef43e98ac1195a2c9c13e82d905ae) (ReplayFast.packedGroup 6 0xa4c467c1bf11830c1c38f836091771b0c13282a9066202c414a48a58d660c145d6489d85520cac59448838b4a1b4243fc5ab0599218636786cb0b520b32005c80f08ce213a004c461109d001e0058009000e203c4528471113915060cb854090bf1ab465386dc90bb120c407430d861a336a1a1c6bd068602ae055829488e711cc4274857959a09f21e4c36d079121563e7829690232a0c59a48058c3614dc3ac40ed86ce03b41b048018e761c3211bc255046e19ca3ffc5010e211fce0fa85c88fe30ccc14947ef8a0a2a2223dc47b10311fae29985350e991ed63118bf28f43097444a478b875218de29b86368f0f05b42c9825d07c61f841b0478388ce203a3bac6c314f91dce1cd857c8ebf09743ed46b58ef2219231bc61b14a505be0b78b7e8c2b17e42fb80528b6f013c02686148b631ab452a459d86360c7402945998f9e1a7a2cac9ff12ae11c44ec458f8c321a322a0c8290ad114f623189d884270ba410982ec8a370bdc61e4519845e053c0f144fb85d20bac1218c1889e3060c2ae44b78d520c1c15a816d07c51176199826517362a52228c5930a6218742a3844397d6102640f883c87cb0c2c09b836887c720843df854907871a7413d43b589a21bb43788221076a014c1dbc3f70243148c296812100e50ed607f810309f5020e1638ab7053e020c1a380b2871f0f6c1c743af8d5e2ee21b5c53504d21df2115c16714cd0826354830d0bd21b7201ac71b0bbe1aa429785810d72188c1db86fb006a159c5b2886110522d5401183e5103e2b4441f8aab0dba342c33880f304120124204851910060ee41d940358e36188c35c83b70df6160429785df0d520ed42078035107e20f44108ad10a8e1b6c1b5822b0fde11741d7422b87ca1fac228838e82330b1c14f40358e36188c35c83b70df6103c1da80350dfa08ac08c85810a5e177c3548d0b0ce21dc43ab87ff0fe20f0c2a3882310da1b6c1f1851907650f0e207836b07c20ebc27683b2876f188c2c0852f0e36177c354887910ee21ec4108b5515a2210455585471576110c5b186db0dba342c104814907ca03cc3b68799152a05c21dac6230d721604297871b0bbe1aa41db86fb10f221ec4108841076a151a1dbc3a91242188c2c0871b0bbe0f0c1db8670878700d431186b90b0214bc38d85df0d5220fc41e883b10422b445608aab0a8e2aec36d86dd0dfa08241c480f304561d4c1e1422b8c46160438d85df046a08ac2218465904e19ca1e1c40f0232293a1dfc1ab059207521d1c08d04d609f219fc38314d10be629b8a6c857f16543634201801e004401c41c3838625044a9846f1289070e0e1848304010af64ea820188e227ea0e1c9d508e6271a0b1c9eb029b255423e89d6822f275423e8952817b11ec23289c6812f280c27989f280d3283427989fc8063012c0e1800112de0cb4466890f05fa099c05e803112e201a437f8d090dfa2b6c30c861d0c4625b44b5814d10d621943df87d105ae0b6408b876b00b21e3c3db81570502025c0488773019d053617e86dd0ba2177c4b485c90b4233ba034c44f1116243c17e826710f221dc3df8ad10fa6110436e8cdd05ae0b6425784bd097e17442ef85d503b625943aa876d12d229ac4b64031817a233448782fd04ce00c40a6886b10ca1efc3ad87d115820b5c16c8d0915b601a20a6c8cd1116243c17e82670882337425e84bf0ea605343df82bf067d05363ea887905b2342456d8117149d00c605e888b121e0bf413386ff10f221dc3df875b15a21f4c2208cdd05ae12f425f876d0f3200c205ec8cd1116243c17e82670a2e258405e816310ee342437e8adb0c3a053443588650f7e1f4416b82d9022e1dac02c87870f6e055c21b828100fa039c15b809882af052c10081e4829b2334445890f05f211144b240bd9116243c17e82670dfe21e443b87bf15a21f4c22086dd19ba0b5c16c80e90bc6177c26087550eda1e1c3cc877d02ae05cc21b8281017a16da034c1170eea1e5c018c2bf0b1e296c0a5820102e500ae0a681728003070c025802b00d200c4196800083932b7c4324001856a00020b1c2fd04ce2b443e984410dba337417c82d90bc6050607484c0800307240b1814115da00043dd83a28003110425f8cdd097a1db43db82fd0dba175425782670fa22b0415e82d71a1200040f243a38282110417e8267067f114c13e414195da05040e4c8c105fa24a40e4892b0b4233f43f087df0f7e2b4421b86dd04a705845bc41c98b16188c6148d0a8283145c0a081639a0a21c20a0c81109e6239417c403180d20cb449788b911f6072401882fd04ce094c43588650f7e1f44560843704fa32b416b82d90dfa2b6c0b180910281094e17e826708821b7425e84bf0fe61db43a9883704a617ac45987bb0fa22b0416b82d90dfa2b6c08b8233149d094e13380570f7e14f413e80910f69015e3ea887900ad0726018892f117223ec17e82670a2e072443588650f7e1f44560843704fa32b416b82d90dfa2b6c0b1807d0283045c119877500b200143db8140839324bc45c8acf102101a645d82fd04ce23ec45c892f065a1bfc43c887715a21f4c22086dd18c20b6401880e907ce1db441b87690f7e0bf413388b3086e09f42f5816300fa14f4002403185762542015c1c3009600ac01881c90f1601a401881c9126623fc45e82fd04ce)) (q (ReplayFast.packedGroup 6 0x369601a898a9b4704d43c04da18d321c6c2c88d289b3f2e0c6cecb171a69366e3fe88770e0936665b68ba29b2f01e43a6415582aa07926cacd351b272c5c47e4d918c5a20aa6c7c567075225ea6c6c97d1b17118c4bd4d898bb62d926c3c38b075216145b24d8592f209b44bb4b3185522cc26c1c6b50db5360615482b512b535fe4de85df136d35f6158832b10e935ee2c2858113a535e64c5897d130e214c4bd4201923a00341004ba18a5e2e82187c30f13be12bc5004d77998e2daa0d4c1a9053d35d616482ed02ba06d26b8c34f1ae135ce328870c9ae3194c3874d6f8496197242bc8570ee935b648e800f002200344244d6b93fa35864aa847113ad322e39f870c98bf09245d2c91d191520162c588048f0f1ac43c34001837a0002228c5d308a100c637b803096871ae462f4a7d856229f2474c6bd11d1117635e845c91e316bc47847238e4635822eec2ad174905be2ee816e8ef71ac43bd465b8d722d0a32cc91d01ee014a270c65900ca196a26ec4dd009e1382402c6c110091e1e15a878680031bdc0004cef8bbe33ba694c6a91a512e160108b84959f1cb456747b58e361ed2228c72508a100c613a803094fb1aec53e43e38d620f8a22ec2a908b91f1639387c490eb1cbc43a42578d66095a478c6a911e1358635d8d609ab31cb46ac4d3d8e5a34f268fc5311a3d1fc635e87f0974b1b0c5d2485b856a216a186c6ad0619295615a8a5486d71ac41b5416f8d6205ba67ac72719e932a63598ca8968714dc5a14ba38d522e8a3c5c5890f151d3e298874e99cf18b46734b298d762ca244cc71f170d0e3e358889886db0db41c74cc98406332265bc241196d30e60ad8c3896f32474007800d0022202a043c08716f135a648e800d0022003c45f4ae9923a2ba2645c00f1915359e009817d17992d9e1548b6691d31ab447441cb807e0b040e54d658e6e1b2a6b1c37f07ad35862768b4c9abf0d2414f40278026009a6aec2fd10bd356e04a82ad04f9356617b87a09aaf0e6c2bc4d558d5a0bf436e4d5387362a726a8c3331941215642a882e9a9f056c0c44d4d862a1bd26a5c1f70b912cfe1958b3e9a9316ac5e84d4785961b3a0a4c535029215221ccc45b088e0e623cfcb6f0df906863cf81a09a8b14bc2b442c38d52176c29887190a920bbc0b08288857f0b0c15f482b8d7a0ccc2978587032e20ac2b442bf8d460afa6a1c61d18522faa274c72709d22c3a6a0c5ef0dd934fe01f8b508b3b1aac18584bf0dbd095612a859c9a7b179412d86729a770d6c0ae82ec9a730ac43558095060e099442b8a7c9a6f05f41474b0b8b3600fc1608b0a9a6b0bdc36e441181460a3a203c407082219c253ec33314f934ce12e83689a631cec3784d2f81b60baa696c5db0a9134a62ef8d290a8d1d3e35785910e9d34ae2c48b3a9a53208c43686da9a4f09b46634d258ffa1f2453e4b25979e2ca22cbc59702da2c9444c4d238b560b243664d21862a0b9a68fc5d30b75347643e8d1b8ec20d8268cc2a315a60a82673c6b90df92256195826d112a339c16b4d1783ee1732681c28d0512040c6814d158512344e188831300a5341614682890aba157c08183fb1a0708840294cf18b4a2b1a012c2cb004933be3548ceb8e5a2fca3a7c5d30e9d33a6226844b1095337e1fe810700a5333665c84d717ae216465fc3170ddd30de24a848f022a03a461b4cb98de21bb418c88589667297418e86f0922f1aa42f38b32845b245c007800d0022212a087c6fd15b6043c1168a4e8e431ca43908a468047008c010854a878715141e14cad813a027c06f408981122312486c90d001e0044006880e994309941548292993f0a7c151812901650f0e34a83c2993b27e44d889f10e6a31aa5ecc91d17b1326663786c305260a540cb80ad1299221612e8735110931be4fa89b10d8231ba2cec25b0ecd001e003859c8403001c1004ad5800e2b5230ac0070c29324e0038c92876b001c1da4c97800e32fa645c00719392a2e0038a8a8c1f001c307405d800e017202dc00700b500e6003803880bf001c02f403b800e00ea01ec007007922fe00388be97b3001c5ec4603800e180a5ebc00717ad306e0038c1a979b001c5e64b23800e2c8a42cc00710b129d60038a749527001c5494aa5800e2a9253bc00714ed014e003805294e3001c5384a5d800e2972539c00714e532261fd8398990713cc37d4c7f87da0f5a61cc21103f12fbe0038bee982303ec06f4bef8c32188c45f880a97730a2c14782cb03112eb64208b38973720644278471101d29a639d86ec90d32aac4348a68970b05ac534c16514d111ce239884289df13bc21b47f38c9e1fca5bfc64b0e1d1ce639c870e96f3048c0594aff8cfe14a242dc2f104ce216a27cc4f915fd2d8e01a8018926b06d4124893496570cdc3b34b2989e61bfa1dfc7390e2104462d283be821f043c08886fe962b1c54341871095bf01840594ad3848e06d2567c6ad04ba0c1c5f94ac386c21b74559cad10fbd08d611a8ab282a305440a4827a956708a41b04ab184e21ff203dc07b14d12a2639e8ae494db0c54147447388e6203a535c74115c9299e3a38ae494b7097421a867694ab0c0c0b4827a840b0c0c13d820506c1294e3ef8ad1170d24d612085c8924b092c1ad4903894a149a474c30706660994154887910fa1efc3e5876104f6) (ReplayFast.packedGroup 6 0x1a03dc3070d5a0aa413286fd10f221dc43e87bf0f962b443b08293052a2e1c2d8820504fa054407883e700f522ce3bd8ac5116513a639a8dfc84070cb410142338c5a2e3c4824203888a37544fd8449088e213c27489fd05ee33ec10186fd0dfe13941198c9d13f2188c5f689f504da099c4cc897f03620b1c64f4c9d9baa27ec3a38ae50d9627d43438ce70a4627dc2698c1a97db17444f786ff09ee1bf430c8adb124223944518d090c3a188c52789f713ea24c44f986a90dba37c443582d90efa032c40a49318bee168462d8577018605742e74233888a27bc10186fd09d227f417b8cfb1baa27ec2248447109e08cc49886ad0d5225fc4f9817d0aba169c2d089f90c4627d2498c6fd0c322b6c49889f90e8e2b9436589f50b4e339c4f989f70a5e17243be81db1bd524c630c892111ca228c30e8df113ee336416b42338c3237544fd8449088e213c1368267133225fc571874713f2187431189f713ea171c0d889310af9080e22284e913fa0bdc67d89ef1baa27ec2248447109e051c49088e5114621e443b8b5515a21f4c5f685d119fe327436f8dff09ee13d425984b509121a74136826705b626644bf8203058e2b8c3a986d10e8e293c2bf89f9046608bc2ef856913e6326c4fa4bed90ee1f4c568887916aa1f2c17b86dd1aaa1a5434b86a912fe0b5c4f981db02fa057c0c78e010da2326c2bf85a713ea2fb44fc4e01854e0b1c3f88998993b11144f784e913fa21dc64e82f719f637544fd8449088e213c0a38cff1b2a37fc1368267133225fc1638ae30e8e27e42ef89f302fa158422c828c9bff27bc25a84b310ee1f4c56888791242239445182d705b21df463081db019616cc3b489f7000a17342e485330a7210844f989f518fe37b62d0855a99ff21f43b088770fa621e43e582f71baa27ec2248447109e1a5c35686a905ae25fc4f981db02fa15842ae815f08b2169c14689f9054e37b264ec7fb0fa62b4417b892111ca228c64e87a899f71bdc4f7892111ca228c4f88b7709521bfc43b8ad10fa61fec55f8c9d8dc2123c34b85d1077a0b5c0ed81dd0b9a27da274ccfb0dee11141688dd513f61b4436787410e862ddc37f887910fa1d84274897f04ce32744b185a90b4a27cc4fa86b119fd13a66ea89fb0892111c427844513de2514367874313e21d044fc84e91332327c0d289631bfb097466744e985a20ac427487c512c60bbc6fdc175051133ee1688dd513f611144f782a719f625fc16382cb128a26644b184e913e21d0c26883b51bcf1bc437686058c0a001a274c4e910f221f43e5876118de333c535825d13f133ee2228dd513f633ec17882a70dee1d0c4f88b770dfe21f43b08de699f7099c6ea89fb0d9633ec2d385ab0b4627cc4b189f519fb0e3c358852f15ad33ee15386f7088a37544fd89f91bf626641648963076a33f45bb8cfa9bf727e46ea89fb0d960bc437b84451bf616a42d289f3128a0ed44fa86b115522ddc31187f49bf727e41788963006230f435889f518ce27ca6fcc9f11bef25146fac481138d37ce36281c285ab21e443b88310efa0b542de4df18fa61f6443b88711a121bfc66e86df09ee12cc25a87669bdf01cc29541f383e6003a6f6c18f06c22cd412e8999034a258a6f5c7d505ad37a60bc831b051d379e3e289449bcb195c3874a579bca0c6c18e8a569bcb0a3c6f0845715aa1bd26f1c2eb024a037a6f0c09f051d377e18c831700a5377637886ed06322b526edc3c10ecd295e0298ad514ad376655085c914e608841f886169baf0c5c5ec42cf859e0a22666c745199931762bb8c5d0af137564a28483138d337e35486ad1309247648e8cde804b24740124d03923a340a68ac91d1a29333648e8ccc9973247465c4d05923a3412003c91d000d2b5648e8ad48c2b247430a4c93923a324a1dac91d0769325e48e8c9695172474545460f923a183a007c91d001d003648e800c802324740084603923a180a5ebc91d17ad306e48e8c1a964724745914859923a216253ac91d14e92a4e48e8a92954b24745524043923a010a1cbc91d072d014e48e805294e324745384a5d923a2972539c91d14e5304617582e7024a30426e9c91d174a0034008800f007a15ea696c5311a59374615b83a29b9f247400386ef043e0a3a668c91d002233426e6c6ad011a09f252ac7510ea609a452a4dcb8e1e317c1524dc9866629026e3c99d032e284a6e2c33305292e6634a86930c4616245cc4dc38d5a00c21fac5270a560fd40504b6b8d822dac54182949a2724746894dc1956634d257fc67d15fd335e48e801119ad20960c1828c86bb2bec33841c58556065c36085870a5e1ac40b6854d103a209453287ad15920a4c0e2835d04f5133e48e84cf09a6014a6dfc6b90e062d5c6a241f98b9a171c12281f880cf2474007800d0022019a6dec24303f12cce48e8b330dd91c863908a428ad7065c2c6856a818710741bd83d6811f16942bb40818ea61d4404780c30101005600a80b29b7717544c44db98b3e15da6dbc4af0db5218e06b82ea8f3b18b44c447958f3a1e520b8c197033605c23cbc30904b60d8211bc7650ed21dc43cb8863046d36d63d787649b67191c3864dab9b5625f26d8c4f312fd0a6e19e826d053536be1cd85749b5b02842914dab9b1625fa6d4c8410ce52db636d86bd16d9369e36d8b17161d)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c6734ad395a6112c7338d31109220e440d80190fb600e431685d5156e2b3c3194ea9889a0d24733822d002235b45bc8cd7103600643608e6b08cb0974396861b0baa11920a8c33b02a111ee226847282a31134225847a821f05440874ba785562e9a753cea713d61acc4c74ea78d5a1aac4be4e6197ea2ef401889bb132626e44ae880513792fd64c5897912ee26244ac8e61130d27a608b89e89087197c6b4447b908611ec42640bd817a2fd2752c9c1148e00c44c74cc199822642751c9b90c4626f2750c3ed06ee0632637c99918de258a74fca17142628544ce8e6b12cd00265d7833b0012397c1ac4e1f8e5a387a74ec9b11b8625fa74dc9d11d33118c4fb4e9799ce0ea45ab865a9c2328ec2ea8a408013111419d8e110a02002274ac9b1135a211e238893e8013112c226884d0012211a5d7c063175e38d2749c26705e20b62748c537179e339a747c6b300953a3652386b91461384619d8e110896113472f805b06a53a2e03283529c230cec1a8844b089a3a2470884a29cdb11147364e89975e0ddc02f4e8780963a0e66f8e829d0b27c424089448f3b1e744c34b6587522d92741ca270d62263a1bac37507353a0651c862d146139fe396872f142d39f64e68e7b93e639e6238894a9cef1cb44c54e75860e1e1a739c9d11ce311a44fb4e6f801a006268cc0391a3139b622581429cd7065c17c4e6985720aa44d34e539476290472989ff1466276440e8aaf0f15399e225844d00bd39964e5846313e128be2418a2f0d722912731ca3f0e6a286a730c26d1009397e225844d00b939764f68e5b93b2118c4ff4e5985921b3a72bc8d30db939565268d349ca723d45234e51809e01441924e4f948e1c9451f4e4d860e2612725ce3913561b045194e4990ee2b4454a4e4793aa27ec23889528d43391c35086ad1319391e52186a7131d39161cd89089c7b234c71e8a269a5b1aa4696433b888a0cea721c2471c8307c40af4e3f86960d340074e3d9472174c51f4e3392d2287c510899f19ce2d5c63d4e2d857e25d219dc33b1c6538ae37f86fd1c56188c7164e3b8496090c2e44e398d721af44d04e199c32289c35789ea9c6f256c274893c9c67005c0a1818d0aae0fb47198e35825a04942514e33801e2ba4121815e9c630d441a7800e8e3b1a8c2d385a918e61c7463686ad1c53012c713c9ad136211a44da4b378d4627fc5198b3713b10cee222833a9603099c5804e1d930e25fc4c4878b12f50cee00b833b079a063270dc5370ad138564f2853713c5371e6e389668677386c2ab833b00c6005c0098af7009e037471484a29c230374027818c8677111419d4e0790422d54668854d9c42337c2a64cd1944227cc50f89cd0e430ea432d454d8a9a23c44c4816d12d91a8e7088be513fd167e35086a3144d15ce703872088ef28843168a1e8677334400b833b0b4e050a19dce1d19a2386c7198017031a0fb468b83f30b3e155c194857f1c2a128c2b982e50c321a0c0af8523031e0cec5f28e31105a389c23b433b948a0cec4f64e338a12191c2b94e3190f6314c70386fc88ef284c517847713c533462228cd09bf70b2c6fd4e2f85960a22711c8d3148228b451a8a2313f2388c5f2862d0d522d920e2ca27146225cc4d4898f04ca0712716ca1309da27d2715ca4113f213b450b4cd19c363344714c4ff17bd389e482856d13a20ea44fb47239466284c4fa896b145625343918c7109d108ce5208a2d046628d2712c47112a9388e51683a913a52f9635c8be49c432ecc5108537143d1c767108a410e3a285a710c71b0e56287270fc71f1481387627f8a489c231afc5f24cd18aae334400b818d0ae60fb468b84a309c20b942b8815e99a3019400b83490a12334470885570b4216a40dc844502be063417283ed0945386e00b81429c331aa435589e09c2f385c36186c113e9385e4cc86bf1341385670983cd1bbe1bd2709c4a305c21bd2668c4451c2214247098aeb002e06341f9870d19a22922709c5090e0e15ce2ab8017031a0fb41f984a308520b94131857302bd384600b8445028533461258ce30a4a148c08f8707001e13841e98d1690bb017c42e8cd09c1f2a041494b6396c62022706c5c90be2306c431cd1310c5382e094812305d90a6e35e829a9c1328c42578a04838f05b415a81c6867711dc50e433986720cec5274ceb801e33aa6bbc5371aed181e18d86070ddd381e394871f1489381632587149c0705dc5514da39b460d9a621c0c71885380634c869302da15226ffc5d5159d110e3bd85d3088512e625c82d88e73192439c4dfd869e0d440084df1890227c2400c505100137ae18383629bab02842964da9847e1a3a675c00d002220e2671c427025a092c00748178d221a2c10d80748f2b0bdc2ea86b784ba33aa2b2c011001a003c42742c58baa36a20d4c2c503511486050852489071adc4e386b70906251211ac17d0519081e0c28d030ac106fe1a48714833f205c290410f860e08d41b086ad04f608140df819f0f2a05ca03dc71f06661af42b2853900f503be183871f0fc221ac43c88c106c62a545c38207021e03bc6714903860e1f844358363170e04c44814cb78b9e224465b4d31889611344054cff86c22b8413d4cfb89a234c264ec2c90da1040e56a85530206116a302cb230c0a2fb2577c72f15dd2fb637786ed09b2) (ReplayFast.packedGroup 6 0x98c75085a701ba048c004857f19d23c5c270844517be0c8c7648e41064e301a78bc4451e2d33a62228ea7089a204c01d8819007234c4427801910360a941d486bf19d209946bb4ed38b42050a421ced312e5017e02e805f00b6210a7a9cdc913493d4619989a09e9f111405e400b801621327a6c307182534ce51a8d3312d93d2e0fb82ec9c67267c1998e328247111409143b18e8e0482091c3b10245068e00781a31c81048e09181429db723c452687188fb727d44b189f71b222662239c9e312c227946c889968647036428184a2824703740048323089a155c23985a70b4216a457b804f00a20fcc2088bdf089a35343ff8f4504c61ffc2708ec91c9e11343ed8ef31e92048c1998f3682472b6416381231db53d267798ecb0d463acc37e86ab10f22d547364f37932e1aac4d44ef3948e1aac4f647db84c61ffc2708ec905de11343ed8503093e3cdc1768ef3031e39047a3ce5f03f51f6e2bf82ef0ffe384413184e11d921134251852301b20b8c3648edb1de6063c0af87db066633a2779c57f1c223b2c3518e4f1de63d1c58d887910ee2d545688e6d120a304c5164f47934226944d482f916ea304a779c9d1145627dc4d183a91de538467278a47146629044ba8a3b1c22186c12e8bf29d1318744d24e419c82003a239ca4901ba0024191844d031a013c1f98e8909fe140c239800f03e2127c1764f459a2e017c7a1c5c71de21982744c4a30a4a0364039432387da0c8c689855705ce0ba470980db0cb207bc0f58e889e0b012c7828f07136e25744bc861d08851446032851081bb111406e4f4180ba017c02d8b629e7f28c45138a3f12e626a4311882a9e7b00d44db451b8a36291a78ec9751e3a264206ec143088a03740e183b11e771bb479cc74317bd3c6634a86930d5a25ec4c589871306262455388270acd3bce1998b9698931ab462440dd888a037228dc9c3146629044ba851b13551c7609180b281bb070c2d085a70aae3c640048af70762037438e4eed9ca2279a730c6c902411c761f98ea10762155c38e4e5193a6118c4fc471d809e169c7278e511e6a3a9c2d385a109c216a42bf844d0e3a098c7648e611dda3bcc79b4e618d46398459b4f3781123bfa79ac44d08213cce50f896b071e261a798c9690a36267a797c9f11e5b11c44a44f2b93a6285c23489f89e53284c793c46913e93c964bd8f2392fe3c86238893a9e33111478c4847908e26c278fc32b13413c762ef885a9e3709746774f198012070c78bc7ff17bd398e73f8e629e2b286c4b3851b13391ffe39f87fe9b27364c3d44f138f522c5c5c14f118c462e0a5e3c197178d3c3e17b830712f13c366388b82966f270c51d8a3312ea26ac13681970a6e2cdc3bb4f0b8baa19ca784c44d1dfd3c1e4de803113153c164dd8031131136ee6dd898a996b32d44e14b37905a2cda095c32d1371048e09581229e07270c5238e111a69048e09184a29e03140c251811b0a510ae615c899082a3305426040dd9d4206340a885c70b9a3bc4027801301ba018c3304a6f94de284a77fc2a5174a3bdc01d49e99d9a274a05ec0bd13d108c616e82d90462079277ec27f111d3bee1d4856a9df326c44cc832b18dd3bde0d682a49497292c72f4ef58656265a484c25d12d122fe6b48909117d3bce2818eec81bb03740f9842709453bc62e382450b99238e4dc88e313412d8e0068d6d16f2003c5b18cea9ddf01843304eed8946149408d80dc9dd705fc1444ee9933e00d44d24ee79aaa260a772ca250d622632771c3331325323664682d69dc307cc2e44edf83da173276ec32b135136165de8d849db70a8414f8039035a080276cc33d132d3b5e19689b69dab0cb44dd4ed382da263a768c9d31d9f27e4766c47112a13b2e76586230c3a28aa765ca2d0c5a28d25d3cba713213b2627f84289d8f258c234895e974f28cc4ec8a41135627fc51d89750a6e0ea430d8265174d088e121823f04453b160f785cc996332c44f94ec38b9217341e986609d83268c2ea89a49d7f186c5674b999322262c4c3897b173225fa75ec9ad08d226c275dce9d13fd3ae675c87270e4a285a75cca1d0e6a2902747c9c313da3a3c4c84eb7898e014a004c44b0011393e70f8e4e9d6b26bc4f6803112f93ace4e289e713b627b44f18b9987522e62757c9e51d5e27b2758c9af135a118c4d84eaf99ce278a756c105020e0a3a004c44500113aa64d880ad127d387670e898a9cdb28e44eb89fd14621e2c51f4b6b815a2daa6d4c24b0e1900261d8800896c3286439a8a3c95a7279c39a89de8e532b4c394872d14792b4e5218731147d22161258da890bb1c7c3938a1a8b3f270450d89a9146228fc442897288f7167c51286a914850e7e1fc839e867709b45db4009888a11ec09680091cda38ec2268b6106763a842e3842700222064569885c96c3002423d870b093a171a23dc47b00123a845b04e139a260a3a5d7c9a512de23a44c54b6189460b942e6485d801a217223dc44508f52b4e2d38b6088f7002419d844b02a10e46226805a82a33a840c6805103f1002619d8e6d175e002472f81510dda1bd418b831900a60fb41c8844d1c2600ec01c870906b60a8c364847a82a3111419d8e6d0012397c5d783290afe05442d385a10b5211347548ad308961f6e725884b109220e440d80190fb6202c38d8e6b1d57)) (q (ReplayFast.packedGroup 6 0x386435c901712c6248447289db13320e2c1368fe9178e2edc1d287c90bce207c5688ab1155a16745c250178a5e1ae42318384a02b1de440e8aac981b118c606501382b200ea808c9af201f118c4d6500d938a11844e34ed994263a6679389ce8e67111439981c30b4e15fc74c89b9143e28cc51589e3139e28c41c5871f05ee3b6a74cc1c30b4e1ccc2bf86a3201605343518e191d3227444ec89ad201a273274cc6a31c32388474c8a2913e611dc6688ed707521c7c4148b2f0ff93a66351900b1c323a6435185db08c627fc4d890091db1402e70c89eb135e27944f089ed162a402a806cd892017176c76cc71f1b3d15361c5854c9a4f3b644d74c7b92be27444d689951a4e31ea804c9ff0c5a27da757c463139d23d63518e21160a20a4416881f10f61bf4757838b11e9401e7b289c48f3b1e744c84d8993a218b44ec447788ee28a258ac9e50c5a27b2399c4450e652a1e4e089d712e63fac4d447338e662f7a3c1c565001e003400887828e6711140e1873d0e1a192430c8db30e22169c2bf8e190e662c541a88e311bfa2de42b2800d0d7e2064404881b109a0ea41c58d888e671a14324873d06a61cc608f852a871b0e2c5b24385938a265c7f58960810309b429787770d3e2edc416838d070a159c2b48c01075a06745438081149d18263988733142d132e30484cb0dd929e613386b31aed22de13386b318d61d8434f4499893229e445b44b984da0bdc69a832b097140164de8b4f12b9400e21083d8a00328b47ffc9a5178e25ba7feca2b13462f1c4b64ffb93ee1dd44a74f91889a112c7338f909ff327d430d89f89d17018c7454ff786561dd232ec06300c219727fac6150b82131c06984a29fcf3f9c2e44ff382fa016a47cc53711f135165ba8d449fbb1c441258fdc9fe33f944d24a7987a229e27f7c9c1135209b43bc4fed809e0ff45264feb87523fa65e38a830ad53f9e61c856099b30bdc56887d31a6a0b5c2e88cd89fcb09b43fe4fe3801e00444044b4b969625ea7f0c9e313b63df44e24b159b662c527efc34f0e1d2c563868b150c923f761a88d6c83df07bc2e44fdb869a38fc008800d10993f2e7e589d68c4f27c44fe8875136108a641688410c4e351411486728fcb1f9467344cd94ba13347ecca730de13f5e0f78d2e9fab07dc0af4f11947e3c444e04fd3927e1ea44aa4fd193ce00d44f54fcf93f200d44fe4fc58be23f1a0c4c18902b63f127e4c38b13b121663438fc910b13f3612182e89697099c3bc4a4d9696128a28cc7af0a3108264da82671305002621e800882df05bc526820885ff17a417f86dc9f3b3adc2914ee19f3a003c31f8ee09f971ea44d64faf81ae3adc7d78fc981fe14a27e3c3d11a2d3f1643183d10b99218e43180529d8b126476247c585821f12595c86b01de0cd45954fc38f7e03ba6a7c635075a159a036cd131a9d01ae035806d06cd335e0068cd6880b10142b34fbf800e1bd26a7c2e905ce035c7df40098be200246a74fc18bd20c2436e4fbf83de014a6a7c5f107a2130c1ff4c778422353a595c59d16550f2663b83c89f7b207c56882c29f77046c7cfc0f500e50b5643b82d51f3d0b165c1825d058a21ea7dcca2d120a28d2103c051040d31e651a8a1518f219c2540c26d1d262cc4089807f15013ede4de8a5913493ed6031850317693b0e41a887a98a31f2c5aa8f73160a386a180cad110620c0460946b785ee1ada27ec92111ca13f249ac5550bee340a207c5390acd101e203840f107e2d5432d41ad926a31440d68ec294ff1ef45688d55086e174453f4c5182ba24d22dfc2fd04ce0b5a09bc1370ecd0c0617f830105a616fc6284fb38aa600227d8c25d0f693ebe25185c505d53eb637f86fb1ea6188c7a84efb84ca25ec77d89589b6714246d94fab88e224327d4c9d7075227f27d3c31714e93e961a38345001d3e8e0cb8c7b04ca2a0c3f84fa19a2e07dc0af83d30b9209243304b1996321bf27cfcad118253ade2618eb69f3b0f4c31e85c69f37259c50a8c7b13393e3617482eb048607ea1cfc21d064d00262228f8d073e00227ccc44517bd3e5e7a486ab065a26ba7cac32d1969386e4b189f513ee26640cb8e1a9f27126c1094f9180ba19727c7c9df086a27127c6c557088a00241fc844b15ed3e2e4fb8f8988c627927c3c0a31c253e164b08197132d3e0e51d889913113e0621d8ec89eff25ac5198f5119313df62978b049ef71cd450a4f7993ce262c3598f069eef28fc3548a229e0b25844f289e1088625f2747ce8f1e0a2eec4be86af13093dd626284c917bd3dce4d6895f139e2f1c4ca4f71896e21aa004c44b00113db67108f6c9edf109c32f4f6d90422d542a38cd098cb1a8c78b48e798ca239c4c44c6591ce31944b64f6b93ee3da67b389e490bb2174523872f14393d8e7b18f6788c63d9623389409ec7271c23e89449ec327344f0847d12953d7e3df8ca89ebb0cac4db4b4d8dfe3d645a68f529eb72c3c4cf4f59961e268a7abc9cd08d228427aac73d17813d3e39e863b0e1d3c5e76586fa9c830ccc4d14ce981b20bb23c1c783109930165a6861d18091c8e21184270af90fce72081af001d048e0f5815e80131114004814281bb048c5194009888a113406e8ea10012345c00540099e9e111479d8008824728b47a8872280133d3c222855715ee0fcc028804f1da6) (ReplayFast.packedGroup 6 0x110c4fb4b65930a174c4c44a75930a2fac4ac4733859a1b3a0d6c1c3035a1ccc5ef8743098a2d1426586ed0bea2b5442cc0f901fe2ed425184150a5120464e286b312f51e5664b84cb000d1cce0e181ad0e662f7c3a184c5168a1bb442c822117aa0c7c30880f901fe128c29483d30141095e4db898514522784508894b065a095a399c1ad03862f7c2b6c743098a2d14376800707e20fdc7808fec8973087c14442d58e82181c53a8de6835b11140d6422b84ba33fa0d6c843088a1ccc0e1822b16ca16a40d6857f17be1ffc39f83290e1a18643ca8e1705aa27044eb897313fa263c4d483a90556065c408856c85ab1ccc0e1822b16ca06b42d48bdf0f2a385c6c287ff0e7e1c3430c83291d4e15fc25c82d518762fd445b8b6b1c2e386c5418c6e96d722dc2bf8b6b08ce359c4a04b6b938a250c4cb89e507522daa25cc4b9038522de1558cd48f2b1cfc7538795138228fc4f589d713fa263c64582670d7e359a3cac73f0e1a18643ff83291d4e15fc7768cc70f2a35e435f88b712ba37fc4dd4d799af2258a45bc57f17f6099c61d872d116d30ee4af8963187625b245bc2670afe35e46b389d10a6e22da6bccdff13ed359e2bf8467075235dc4a74bfb97f63fc23cac97912b21e544c44cc78e7e1c343ff83510496194422585651c6200344868467109922064408ca099171c343288fdc96cb11146b58733035a070c5b2822a987714dc5404b658b523a9c3518e4f1d6a3aec6c5900f1c9e1a8c2d48dc30a792a066638b0490a70cac540422b888a058c3998e531c2e06b46c28d6703863a0c2bf822b144627344f983a91aee28845ef84b98ffe1cfc745870d0ca60d4c1c4c11f07e908ae7298e171ace070c0d68e830e6615fc61d85df045626c44d789ad07162f7c6458b64845714bc42982f70bbe361444f891f11c225f44cb89c510a21cb415484b910d62edc1f18d5d00fa039c1c18389045530ee74189f913ce35e461d8c8b8c32322a729cd67038606b4399857f17be1ffc39f8b4b8e1a3a0c0b18351069e2d2c51189b7139a26144f983a904ce1afc6bb8a210ca237f47188809801a20225a5c619169635e42ef8e53136239564d68d878d7e361a729c2f710a61afc2b289c70e5a19441c58edb13ed214e39688529af314bc4de89f913a6262c35f8f7d04ce331a5a5c9e713b61afc5ba48538bbe14bc69a886b10ca20844298b4a9acf06b474187331c9e058c68cceaf1dda39547b04c7b98f61ae47468a411ace270a63dce4f1d0634647528eaf18f6359e78e8a289a333de45204d0f9ca628a263dc035166f370c4c24541947e188c52344fda02a3aba27cca230c4628a2203c0631ddd0e366bc8984835b11140d643419e6226da113cecb0c3628ea0d6c1ad03861ccc113834117be1ffc39f870d1d1635ba1a0c227035a070c1c68fb317be1ffc39f870d0ca6112c1a98ff50ac211347f94227835a070c1c685a90e660b1c1138bdf0e7e1c346b38f90844f3ecc49a8561089a112c0be8d18835b058c35181ad03860e342d487330afe12141138bdf06823bcc59b43418d463b2c16a871b1d660d044e8853718f50d0635188471d960b5438d8517080e13e44fb8e1b16ae0d0227ccd0f0601101e2ea89f7060311c44a742d5937a28d44f385370d561502113ce5d0d463b2c776871b080e226c46e891b138a26b44e389d10d5614dc2ea82d50dfa13e41948301023220a411344078d462f7c776871b1d963e2c7cb871b0a2e3e244d889f70a6e0b541a0c6fb0dfa3424203834109f93e267c48463135d3e267c48d0f8e3614dc3c58829105a2b44418887b1826343c2de4f8b8baa3e2a17ccab715b2063c1948eab05f106b66b58733071a1654768871b038606b47258fb31cf23b4431185d11d663f9c6cf89ac9fcf211c3118d9e9d671aac6938eb29cf315840c2817d03f20f4c72f86611fcd06b62d48fb3058e24d4226844b0ac206b40be8e2380722ada6a3cfc913d90e360b18bdf0e66351c1c68f609a8f070c39f8d470b590e361c687330afe394c01a8fd113a60e2c7114e539c3227b44ec838b1ca50e361c68f6099df39e44e64b5396a627ca1c6cbdf1c32070c399857f202e1ffc39f870d0c32194c32890191c2e0d4c0858ed10bbe2dd404089b1071a26b2040c5df2036226c46e891b138e265404082f704b633ba80dc5df10a6208c4368fe18e5a34d25bac5df135e3f843968b751a6940661a88c5f04022ada80bce190e663abc72790159dda39562ef803513da39544ec433b87160cea1aec35d0db53fc635b89609d5f3abc4e14fe3835a2adc08c81291c760d622a0c96f134a3fc42a04fc3801a3f8a72ace5510a53cf64b789a51fe21f245e34eaf9e7a26f261dc461142d1cce222873295633abc4fa47338e66210e4e789e308c627d2399c44503861ccc5898e5d088a2ac44f581c30b4e3864513852f13ae270435c85ab0afe30ec3a389fd10862b8c5434843931e210c1339014987730ec558c44515612e16238893895631c7c5584b5388ce252a558c1c30b4e3d840e185a71c322ac4758852f0d7216ac5a9895f169625ec3dd838e96a716ac35c8b8505ee14bc231896312fe0ad41338b52970b227c48f88e112c225f41c782b5065a3f0a558ceb10386169c2d58bdf0e8e2b8c70c852f0d7215fc5588f73132a3f943e44ab18a5e))) (q (q (ReplayFast.packedGroup 6 0x1cbc4e54d798b561a326b4c5a717a1357639789489ab71cbc4f84d438d66356a05ec081017933561838cd490d3161c434429b8d7a0a6a162c61d058901ee37b807a9a33174c6a14d018d8634621dac74307690e16132838496fb1cb47a64b678e4a34025a5c71f16f92a2e2c28b668e8b162c5a542278cca089a303c44515150a563a2860717ae379a058c64b0e7e1c3428085050e1e04b4574857d1ad2090c2e78e3b07e2030a057c6bf052a02c40578e0e846f008c11b4b2b8e3e2caa66ac6ab19a9214e360885290d3008c434429b86660a6a6a7ceb91d1d331e3618cc695031afc5404a878d7e2a1a17cc6b905f10b1639682c4969b1bdc5a6407b8d4638aa019c03300f534e635c8e9091030aa44404d1d8d723c42632c6f718c9346634e8efa9a0b385c70d4cd9809a3eba592c6bb16490e16359838499771b047f442298b0208a263fc2b51f45120e2418e2c98f71c7c7894c518e3e364a5b1c01116c530f60fb8dd897ff1c7c6ca4bf580a2373a5f4c71f1b4d165e358859697cb1b0c69c400184ea00020f0c6b303c12f1e3578d8685ff1aa417f4b8d8d76353a5bec6a91f812da635f8b6896cf1afc7be4b5f8d822d7a5a5c6c11cd51bae2258f0882071bac0814b058d7e2c123cbc72d0f2d15ae360856a93271aac6db426b84d637324aec2671ab9247635c8bfe844f158c11349198d822f1a453c6bd114d0afe24182be8d8f120c36348d985a23e5244bc6f717c90dde1bb8c7e90b3088448e48578bea15720ccc1990ad102060d680810ebe2f7a3b1c9cb12f633d44a0475f8e861b2a393c44b15451ad64ed89431b16265a2b6c4c50ada2d14376822117aa216418f458f8e4e27c229ecbf5131514e629c858d0b1225ba29cc9d30b16257a278c17d1a090e1604a82ad10ad02060408d6a8303362c4aa4151830231ea040c1ad02a22bf40408bdf02a234641c28e4f0d4606b427889b9138626f44c9862306661bf443c87cb16aa14ec4ae858b032e0abc5be8b5e89e306b40408bdf02a234641c285391c9e1a8c278853b0a360cb429e89a1145a25ac1368d590fbe1f7466c8ac1171914f646d832d05ee163c226844b0a7a0cb417b8b831b3e21e443e85d10f961d842ae8fff06c205f43af458f865a1a741368f3d12b6188c12e8d1d170514f630c862319b21f247ff45399c9e3acc77944f18d46393c6ff85391d962e0c6cf88790ba23b0413684f1169514e672789ab14763c0c13686b4870b34640d6874703f23a54127c4fd0a761a8c12786ab13c60e144ed424f89fa14ec2ca86a311b6093c3e58ef90a7226841368f7e8a77060c1658d048a73236c29c824f0f962d2c6c58ffd1ee61a744ad862d0b1a3142127c32d0e3e0bdc3f0886b10f20d8469a86fd049e17442c74539929e24f44a089390a6e3faa0a8cea71b221a8c65d90111d4e364435181ad02a232ec6bc8e4f1b1a14e429e89ec8a7332746e141519af2364472786a31d4e2f7c0408d8502a2225c48c89b911b2270c4bc899306661d8a0a8c2f70d4606b429c8151114627e449088e5133225fc4ff862306560aa46cf80ef0ba21efc2ae816116cd14e645888f312562fa44f1415185ee36143518517035a12140a88e531316223c4688911132225dc3118c3d1706367c789895910f217442f185e5097e1df42ae844b0eca14e429d81771b2e204a729c6a31b0a121428b815108ce255c196893d110e23244858763855203bc3e5877d00f632820a8c2f7113e247c47089ed12fa265c77a89e70c461d8c15480ef1b3e0f9c3df85e502a137fe5198a2b145a3b2c2ea8d9e9b2334645ef4d7f8a523e7c2514d19835a33de39f86ca97d3261c5198be9129932ee4ed89b111462484472897f13fe2fa44a24c7b8bda156c2ae8ea119ed0e1670a838497d30cb46c84b7585520ac449d41f98bda156c2ae8ea1030a05f40fc41818bda156c2ae8ea1030205dc0fc46b58a6e1ad25a5c7cb0efa14dc7fe4b3182fa2a8a481cef118721732369c11f00810d063e38d8a810302040b1429b84da0aa4598408196ea02044f98a1f0d7e26dc17b8d7914461cb449488ad17be38640d6848506821cfc51484f91dae1bf46cf8f1310f221dc2f185e5097e1f4c3aa876d0f1e1edc14d899f18f61b4214dc7cb04da2fa43be82d7197633240ce829a868326dc17b8d7914461cb450f8bdf035a1b4c153834109fa0b2463d894b130a25a43ff826719520ca43df890286830a9c39689b7133e0d041368f5d0596252c4c287750f96240a040cb751af22f7c70c8081137235fc75789b10e7e1c3430c8e5481032dd45588d7917be38640408d7b16961c5c39f8d18969735e470c8b4b1c9e34625a5c1ad09fa2f7c5a587fe89fb0b1c36640819af22f7c70c80810e2e1cfc27e408196ea35e45ef8e191c2e3b4401a85810b2a1ffc38686190496020408583529b230bdc1338cd49b1709b41588ff698f70b241638c7a96eb35e45ef8e1913c627844f38fd113b616044f686bf0e7e1c3430c8b749af32f7c3a381ad0d950506630814105b1359e7e889e099ff1df40774b3181de1f2c5984cd5856e0254631cc6301dd331e13687fd0f9229f264bc21d00a52f36226844b193e404c5e64c8b942228744b38a151b222672637c9af13c2276c2978384987716344b441ad888a06b25fac73513052dae4f9897f12c6) (ReplayFast.packedGroup 6 0x38b65aa8b5e962b2c544f14e2b916a23dc4968766923326d44ce891912cd388e4e08973123226a26c4cfcd05d52c2658489cc98ff284c4b3858d1f353096518897313ae3a0451c89a90b1a2d7c1998eaa9613273c6c4895f10562652556ca3112e6275c2c68c7e838b27ac51389d707160712482ca2713ae28e42c28aad1612241248ec91d1ea21bfa23ad00d08ea309266ac26519a9247648e8f589c371bf46738f831d01383e8028671086a3c52706d001137937fe4da89df1292260c17881e0837716a416581ba8a7314e4516896b0b36273a63fca39131e28c44b98c7f13512fe61648bf89bcf28e44c78a3f088625ca6ecc3330cb5375678289e68cb73aac32d4dcf85520abc4ac4dcd92ee268c4d2844312b52d965b2898a965b0aa459647038e063d44381891d1c8136de1a2834716c536ae10e80289b4f088419344cd899a16726cfc03900760a8a5adcb5b0df9329e65386de9b2f31dc17343d19b2e17dc1e88e671e85365e2fb8fc69af33d5439e8db311c615926bacfbd10ed2f0e39e8bc29acf09c40024d41810e0bb267fc9e113ce27b44f28d1912c131f650f8a23145225a42c58e328e073b2c3814c6f83ee3114706863d001e03641758fc51a25314642e86fa988b18fc0fa8e0c8307060c4f14bdd889a112c01d8e22979b013c5e643fb8aba157c1fd8f87179b01343094bbb82fa3f525d4c3a90ad52e960be81f71f4217e42fb886284032e941008ba904592e4e10981fa97230c1c63e440f886a095433b43ab8d7e0eac2074b538592308247ac2650552365c12748e38a160d3438848098ce62e4c1b444cb8996377a3f5cf550e7a36cc1ea8d8d0a161c423cac76106cd02be1328333055202ba2cec6ed1f4e1bba220c0d91e96110229dc34b1c7e0d3400888088883112c1c843d586963f6a16ac2a11aea0a92130c6ff0df60ca430c860e849f099419982a919fd08f61328d82844b276c4f189e1132e2c544e283330b0a23d20fcc3d503ee016a0eccfcf13e5075677489a88307359c4f641819d62020428086a309fe13946d581d503b206044f18a3314620cb4355871f17fe1bfc2e8887d0ec207e45168dff08963d0c1e88af7030625ac7f18d59134107e60ec81810102140451887470b4e07e42d7824e83b31d0c3ca4181950e08f429b81f9010213940ec85010d46393c47e88770fa62b4443c87cb0d3a1a5427f850311b21ad40c08921114627f42b287a91a6a0bdc2ce8c61044a12f422082d6830313942808e4f11fa21e43e5853709fe118c4e88261030226a2130c4e511fa21dc34a8ad11a6a174424e8f4283f3020428087470b4e07e41278a38847b076404085010d4613fc272823d1c9e23f443c887716aa2b44130853b08c627f44fc86ab05ee34d460985d105aa27da29dce4f13a6275c35582f71a6a304c2e889d105ab39e47508f4284c3276c4f38d79138908f604085010e8e169c27e81f9049e14ec0a841d98102140472e41d59b56020428086a309ca07644f18a33143e1abc11e8a3105aa13143a18a87145a2ccc4d087251c42075211ec9e3143e1abc04085011466140c27f8b79125622c447986a309ca31445ff871f097a12fc2e885df0bb617a43b28a2d14561d1c770844b00ba2b8c03c87eb11c507666d580810a021a8c27281d9047a0b5426287431666388472e8ecb150e09844f989f913ee266439286af04da2d0a543c2c71799098623182610d5e2732130c8d90e0a21e43be826d132908f604085010d4613fc28184e51c3208f44ff89fd13e615945ff871f11fa3f3c2e885db10f21d1c4fb87cb0c7e098457189631232266211ecf6703b3020428084e513b627b44f0832d03b20b544f3872517220ea44e241d98102140c27f8d8d0a0227b435184e51c3227ac8058d6717fe1d1c31f85d104c22b8c63741d584da2f720ddc18309e207640ea823d0375238e4dc89a1188a238a462cb551a09114e1658c20863f06d400988c482a32a1c4fe41418b022fac4138b5e817b02f45ef8bbb1d6213fc13a8141098a1d0c5a286ed04422f5418f80ff02a21d0c6ea415195ce350471041418d3a1a5428086a309fe140c28b84e5090a05040a888b112562de45198a31044a04ac6288bff0e3e1bfc25e84bf10ee2b443e98c610b7e11063b687b71991054624284e50a2e140435181410d3a1a5413a852f0a6e05447278e5d00622d4c2d4814d0d4623f443b8ad110f21efc17e84411a6a17442ae816108a60a020a8cb530b4e054474d4d9780661fc25ddc84317763ac26bcc6231b2d2eee05e8bdf0a0213fc2728d790e86131437686f1044209d45ea831f01fe2eec6ea4d978b122c125ddc743098a1bb42e882670d462b9c2f78bbb1b2e367c4ff89c713e64024196838b0b0a1c147b688789b3f1ff443b846313b2362419687049b2f2eec13389ed162a0cb46cd4d79817a2f7c28084e504ea3a9c13386a30a2e12140a08d7913fe27f438f8bcf11f935e63518d7904ce365c4aa82f115ae07826cbc26705fa1de43dd871f03c2255a6cac71f19d535e613386a30ffa21dc23188fd13b109861308d78828309d47538267123e227c4f689eb05e21c7c628832d17fe23f41f3887715a21f4c0a04d8d801a00446c64d93801a004400788189b230adc49e4d8d801e21322c7c58f13fd2b9e3a08ae69b0f003c7188ef68e5f)) (q (ReplayFast.packedGroup 6 0x2ad45ef403981121baa00dcbdf003600ce05e8180805b15947d58d928037006c24b80388037006c0d480331cba0b0c0c181d900590b0e01c84e5006639740d4801b17be1a8c3a186ed0ba23b2c5fb8e7d058621e4381843909962f1c3928a2c85872fdc4108e9b1dda1d3c7b289c68067006c5ef8033030605340ec8e5a8353006c5ef80390a0613fc27286a3079e39742668b631c9e060c6db8e3d031a053478b83d110f221dc16381a910422d5456885391ed20b0c66844cd97be1d0c37886ed06320edc6ef44cb8e4a27e221cc72513a50f3e5ef83cf00671d0c266401b97be10e472780390a06139435180430996006c5fb85951d963c5c43c8b55006606ec29c8f671a0900ce72786a30b2a3c5c43b8ad11ad62fdc355803307a21b647768c131d350f4678b887910ee2d54568872680370f4400d8ba500da397c1ad44cb97be10e472780390a0613fc1e7844b089a022437583291f4a213221cc74309961bc200dc44b089a127c24e801b154224947a543cf97be00e428184ff089a112c24f83ce871b26644ca847112790b5638d8b1883b30144233818d83b227d209fc2651a8501464a68951006a252a01bc1851f0d00ce0168e4f0d463a9c53b8aad1ea23d4c720818d16f500b672789fd1462291c51f89d714721eac4d4401b9d4e393c35188131092212c40c8019003600b4405884f006e20e42c4862307520ccc1278033172d00e609f8bdf098a393c35180391c32060c0a682d503aa0e3471e8ca71a1e395c177844d0666203c556887900a237ec584853918fa0e2c7b6438d83aa38640c1814d1c9e112c2268f4103ee0e34492835b0b9e30f42508d88871b113422586a31e96183c5fe84a10c320bbc7a285d10b8a1b744328ac116350b565ef84c5007238640c1814d027e393c351838d09c238f4653844b089a3d0416a8329150e203a16ac44d05aa128424d843885ab0b5417644398896098c2268ecb0946035c5ee8ec9085610e402981eb05ce0bbc10e8e57024621ac436818f034a2d5442085390ce23ee21cfc2ed010e0a921c6cbdf098a00e40c1814d1c9e1a8c225844d1e8207dc1cf83291b6e0f4c7a285cf0ba218642e28a870719171651989ff13b22f1c514438d8dfa21e443b882115a216c41c6439f889a3d047a58bfd01ae12847a28a871b4d00e65ef84c51c9e17141cf83291e9200e475b84c30896113424d805103d605ec175885915ed2ab676586fc94ef21e443b8b5515a239b45c38e1c873f2f7c01c83919f263ada0c6c86b1a1e2d544cc878b132900e65ef84c50b8a04fc72786a3089a00e41948f4900a206341ad8e4302fa05dc29c8ba71d962ab440786fd175e3b0443c85d50f9628ac45a88f7125a23d44c4418d97be1314727844d06523d24028844b04c613843518fa5073e035c25082e11d9210e40c6805302f60e442088af70afe16a42e8880f1c22291c1838990901f3b2c37e887910ee2d545688e6d0e4f2a5470e439f889a13142518ea1082a0f341cf804d03d605ec1758af71f0e369a1cfc0530c261584292815b01fe0baa028c44b1a62206c40c8019109e20e41138d390752162459740398896098c22685c509c204fc5ef84c51c9e00e44078a7701ae128402882e703d607c4029800f08723b22028c44b05de1c9c193839f1b4e014457b472788a605f429c87271f6615842e88bef1de638425f7ce4f0d462fbc61289e3145a268451586ab1a1e304a612ce4f17de14e43518c251a1e0ccc7a486dc984b269479b8fb112b52fbe5188a390a6e309253bc4a304260bb475081f102b6003c2b083cd0c2500e62258263089a2f7c53b80d7094200e45ee8ec90872014c0c681eb02f60b9c110856097bb021c77f40398896399c01c4a77889a084c1768f4705ab07c405982d4909b206c40c80191016213c41c83a90b12196a407c81b10320064405884f1072212c3d5c3a90b1237622e2cbdf0b8a131c75b86151d891716226844b0b8a035c25086151e8917165ef83d108960634226813f098a128c1e980a1079e17141ad8e3b1b12185407f85248b8b3d2c036821305da171453b43cf9c9e1a8c1e783291f4a0d143d58bdd10320064016884d1016213c42480371072367c5f786330752162415382c9060e03bc5978cd71ebe203a1e7cf4b007300e477f43918abe087c2ad413f97be13142ce80d91c9e1a8c09f8e19030607540a6839111a638846538ecb1a1e395c36d82ef094a11341918fb5079e013c02d82e905d6056c19484110dfa21e4410877d04ca0e32687c86515822d12653ca331a1e35ec5144b459d962c6a24cc0d91ca60c8a1c8c13f00c601843308bdf098a110424c844b01b2113471a839103f230f417541d5935607544d044bb84ca0aa4653413f97be131406c8e4f0d462d142ca8ecb027e0ca408f8f490dfa21e443b8b5515a239b425d8e531c6912ee25284c71d6e2e1c36f844d014638741778185051d04fe262859d01b2113405a812f027e112c176821300b63adc029815b06460fc425d4b4580c6018433083d1168a04fc30a81ef00a5394e29283eb1f692d1603180610cc20f440508525098e3adc30a81ee8b3b0364030834705aa0bb4109844d05d23adc225871d00b607e40ae8fb50232013c19344c58e8613145a2859d1bbe0fdc2914da5930e26444c78da51309185e027804d0c2d) (ReplayFast.packedGroup 6 0x8ee2be88bf02ba33a2116cb4717c62b7c32f42258af2317c2ba40378b4a0e6c54e803683df16841fd817d00bd02061cd8081154505fe210841d0ae904862bb84250af102068098578806f0e6c01d857880132f7c00485010102131439f870d0c321ffc1a6834b006e04843f58db3162635e46c98e3f00223f0c0068b791ada206c2ed8bc682432f7c00485010102131401b8e190e7e1c3430c87ff069a0d2409081ef0ca2108420d8e211c7a35fc39384a50986131c75b8eed089a3e1c0b0817f007208944108b550a92006a112c72d107e21ac5a78b7b12d907be1a6834b1b2638fc1ea80111f8600345bc8d6d0aca00642ef8bc682431404386834d0242108420d81ee84032dd46c8403797be00242808081098a1ffc39f8037040236cc090403780122f7c28080810ffe0d341a5873f0e1a00b4210841b1afe130c2638eb7089a00da100cbdf00121404112808082430d341a583290c660f541008d6d0aca048448642258a0213143ff83491c2e0d2c39f870d0d9616a40dc82250836148c75b8e6702f6048a112c34d06960ca43198e3f040200440068b791ada335c00c830704ba065c3968880844701444aa4219806a20ac4b742138a6e16f2107c58b169d07e67278a47144e28fc4b98d19147107d65198a41135626444ba830704ba065c44041e99c9e28c452389a9131e25cc2a08dcf04ca065c5ad41c58a06047c24c418193da27fc4d5899112ae0486183838480eb162c567406d84ca2f3a035cbcd1b4d00ce3118b5a80132f7c004803280732c7403a89cc803727cc4e68a1f133e2ea44b4400980362f7c004803900d6091412582e71a260c4c21e84c3076101ae5ef801b0e8e060424b803915c600246668e1900d608fc121806d0afe3114090843d0d0e344c431822302c2071472e884d101e089438f84630fb5071671089eb1462291c4d48973032e2412090c01b17be333400480390302125c3a38ae300d6090c11f806d188a15fc70c88850ba216dc09081c509ca3974351884d101e08941c58f6d10f21c7c48e41c5848606d46978411043e3e720dacd1305c221641f884a28243291c740872680db303c3468d1310c634bc026821280d7386406d82ef00d615fc03681631cba213438f880f044a0e2c3ed8edb1ed101ae5ef80db1a2610f403540db85d20b9c06b80db18ee1042035cbdf0e8e1a44345823b04be01ac2db8eb7024101d661d8a1e8073002424b801b17be33340c08e190d4600e430c863f048a092c1248e21073e0714424880f044a01d458e820f133d01d642681e910f21c7c37e87db1ea2212c5e340398012125c00d8bdf0e8e00e41a2873280bb1bfc58b86dc807301742728009092e006c5ef8ccd030238643a386a30d9615fc036807500120184032803880eb0714424871f101e089448e81e910f101b60fa85c900d7306c06b82ec80bb002424b801b17be33340c08e190e8e1a8c3d5857f00ba0ca41a28243038a21240368687099617244078225109a07a403a87e110f217a42ed85e70e3e373c0358adb116a23dc595898880db0d1442483290d4622142e88813101e08940f4806c80bb1eac2bf8009092e006c5ef8ccd03023864351844d036a1a2402e81f9038a21244078225109a07a42a6886b103a1c7c3ed8aaf1c42076412681b7180e0bbc3bc86dd0e322a446808a2a83f31134004806100ca02cc37541e990422d542a68cd0836b01843a382c31d6e07a412f868f10b20b9a03ace210d46083c58e838b1c0e01b643c886b0e3e16c43ce86fc80bb183c02e4009892e060400d8bdf0e8e202c3d5807515c601b4342800906b6113416184c3098e344c6cb8f8680131a1403185290cc6047c637800908961494689805b1fae3ada036cbdf00361d1c0c0849700ea2b8c666880b0f5615fc0da843d08761a1c0fc835b001a35b46ca8011001e15946c98b7919d608b403683331d2e206a0fccd1301b207e417584c718ee3cd20dac747036a0d6c22685c505861a3c26184c71d6e084e10f8f86836b1d1c39880d90b8a0ba410982ed0d1e0c4c75b8a93064501d65ef801b10161eac3a381b500ea1a1410c873106b508665ef801b199a202c3d580750d0a1d1c2ce8783084207be6bf84c71bdd01d60da8bdf0036060424b880b0e8e01d41ad811f0a56125c0c0801b17be333440587ab00ea071442481b506b60ca42bf8e190d4610f434381f9094a3adc0f7880f044a21341c58e07156221ac43c871f1c35083e45688ef1252093c4c241f981b211341918fb503f2172203acbdf199a1d1c2ce8783087620643478075043201341078390903310ec666859d0e8e204c2db88191b4e0e4603982eb093614920dacbdf0036202c3d58747036a1a1429483910585213638f8e3290970ccc5484849946627b44ec8a29135626444ba83071b9e0994613481998322a4c00b800f04c63e02409ccd9183506d624b801b17be202c0da87470e65089638f8224901f1c7c58441b597be333422687470b3a17143c180b308760a94161868f036a2164603480b89fe140c3c147ab817a006a393c9fd13d628c45138bc713ad171603a820f04320b9a294c0630882198a266c1d905d9132e4cc8f67132d125e5ef801b07a31d1c49143cf802e3212161c5291f7601cc07f82e883b311340f8805d889601720d4c5a71569060600d85a7017b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dea262c13906c5130e1bd8574897f1cf46274341868228fa25ec641152d12ee1a78de4893f0d3c38a449b856a24e224bc3070975110623489ce887b1754739443b88d2274220ec46d1281105e4fc846913a51006413820e849f093c50943f3928211b44e343d5929a27d41e9c471139d0f3623889d08793164c694439f859a1b421c8c46912810e1635489f2868325444d28a1713f226f41a08d7c864f194c016432394be3b32171c35100590b0e3978d5b08e235720a8c151146109e679989b8849f12044e7422d8a122baa10dcb71160907e61d486bf032e0acc05688550ad507c61cd822483df1d0c2b641eb82fe0dec11240d98b4a327201ec64f0b9d006600480370032018c285834d01b2238c70287ff0e6e11340f582e905da13340ae8313023200f20f5c0d9069a018406d4019806e002400c85a30e7a3d546d986411ba507661a58de4803300645ef418995f619e20bcc90906c1006601b800901621cfc28087ff0e1a2bac262834b0c3238fc1ea8d6d0022003440d80190baa1cb40bc85a50b42335c29d8d9317d610243a7417999ee00da0b1c7cb165902d65b786fa80b73a6c11d40378016002401b85a30286016c00b8645001e036409680b4828b0ccc4d441438846109c2ba4037806e002c004844b093e016c0a18061025a0bb47a5815d0cbe1dca0a1c00f03e20bb41258e4480b700dc02d40db97260bb201bc00b00121c8c03280631cce127c0d88d3a80172f7c004800b006e168c3a3864308761a44345821b1f3902f64ff8991135617744ab403783b2005c0048bdf001602f40328063098a050c2d285a11da618340a2803702c6344c06d835b084a0b1c2518289051605e432c4163879a2c1a01bc00917be002c031806503b205140a185a10b4a15fc05e84c5006e06c421284a301ae058c19482e502be05840c489fd148e1aec0fc41899c32393c0f58181198238f40c48a411cea25d20c4ce191c9e07ac6608e3d031216c44358821045a0c8a0f5ce4f036a07ac6f38a2683d738f472781eb14822644567897483d71aec37e887910ee20845688e571c9a06246968988836b2dac4fc41899c7a39220b1c1b100260a7c16184171cc100de0048bdf0016018c03281d9028a131405e81430b42183400b8ed30b4a10041ad803702c636ac0af82e309461074210857c82c70b9c17481eb01ae12845838052806f12140c7815d180e0bb406b8036828b3adc24d81eb1f260bac1ad821d0362048a0a1c1d9002e004c0048bdf001602f40328063098a1214090817f031e069c0d8815902ba0d6c1768c0701ae126c0a181ef00d615720a1c4010c1a050c01b8b071a2500de58f82ef1c9e386471e8be7006e1b744328ac110d61f2c410832703fa05147a98163036a06040c48d4711cd06d636e886d106a210443588211baa0e145f98d0b097e12f448480230792239a0b1c6dd10ca2b040da8162828b2c7c0a24163963e2f9c0b18dd51ea6093c5b5890908c6373419989d8849b11f44e9423b849a279a116c6990a9230c20a2c14508790766733800a838b20842a782790ef902f61e98e6680170024005805f8b4602f2005c05f002e002c004839b038a07641f9806101b2197c175815d0af907660ac815b088215f20e2c05f002e00241c8839b00162f7c26285a11c7a38642d2857f1c9e004c17781d907e6018432f823b0afa2d1c194818f17ce10f401b86dd10d620843e581451a26130c0e2414582c633040c081451f92239a0ecc2ef00be005c004839107362f7c262800b0b42183471e8e190b4a15fc727801302c2056410e857d1d6e18641cf81d9045a10ac5f380370dba21ac436886510422104560867114823d4c1914441873e0b9a1c8c00900be005c005825e828b05146508390864733fc37e81811a5a0c8a02fc00b00be0022127c6db10ca2b04436884110d62084339818111ce06d421e838b049e27621c2c1631ea619cc4848a9b1c8228ea01bca47006e26a2188c9d3049f18744e841b597ce39740c4c6f9169906066558a28806f0ccc0fc400b8012002c0098017073600dc007864f117d00de0048bdf001606042d085a5098a093c7d281f7002e004c06c82eb05de30f430c8571006e057c0da8311031106060048bdf098a002c12781f707620d1c06c82eb05de110430c8529030206d47e38d128303005c009803682c7058c4c881811309058e0b181811482138c4ba41818dfa21dc5d78ad10bbe1b720b1ca29133e125c4b440378652002401b8e191c9e2f9c0b181810dfa21dc5d78ad10dba177c4f089f3130a267c1c2894a8a53002400b80130101110600b8dae849f1104127400b88961134005405b8896113402d8e5f0f05138e2ef8786899b138c5da84c7809e30b224bc8e90df90f4e1e98496893314c430e812e892f1934550443d986633fa212c421083a2d1a1ffcc8112e9017e225844d00bd0fee225844d00750ec61128ae9072e15da1cfc24b0cbd0e467448dcc828b0e444d1412f8b763b0c37e40b585da05746ab403d816a0514097403b807600f42bc425f8736097a1c8c989146a39044b6825d11010c8e65989d085c32614132899e85872d1c5f184210e39097e2bc85750492197a0ecc00900be050c11d865f099a076452580d709420b9c1ff8c96849f183c327800e849b18744f242439846287211fc33316b5) (ReplayFast.packedGroup 6 0x1324608810517b2084422b828e820b10440ad821117360fe408288ef05161b241bc855a87f3028c029828b17720fe4364855a81f70c5437880fb11c60034264c4c9006d03ee18a86ef0de20ff407d801311de324c02984fb010a2fd2477c04d020a2ee2471c3150dde1bc41fe80fb182208545ec8053082204140ad8bb8843f0c5410f48ab862a0a2414588ab18ee027c10fcde31a4107ee18a82cb1bf63bac145821f013a027c2fd84fb01be018409281fb1a4103ee18a86ef0de22ae456a860b01f63ab40be8f8c91b331741be8578919f401c4e348bf8e561aa42ef8c02910b27342e989d0910330244f047c38c36083a3b7c5f519f10e8e1d183168de7297437a45fd97ae1bca1d1ca730bf902a60cb86fd16b621e434e8e2c811b099c06580a9011a0e8c3b787c28f8f099c67e46458d5a0ccc15482650a1d18be2798b5c8c4f0ca4650449f86ae127a2ddcdc116410bb60808072816b0f1431785ba80bf13b427389ab001a266a01dca670b4600ec02f8bd11439017e01d805f151227fa02fc03b0b4611b45e889568077168c3e38ce1058e017c313844514ce112401d8645002e1bdc6528be718ba05741768063073615d430c881b05de02d2176c15d06b6301c176831301bd1a2e24089d08077168c02f84470075189e02f844519c20b1c15387c714ce1bdc40586d516ee2f9c476887710fa2b443b08fd31f9611c431342f585ea1a2a431c99d1292362c4da4855898605fc6d7484f93e227f425489ee909b06c462e47c794d61f1c625805f0f8e12a43e3844513de212e23689468f8f168c3e348498952283c50187c50d52017241cc85d133a284450e8a1b0d520ccc02e482b93e61abc4ed481b85d60b9c0928924901732d446c8ee290072cd475482988fff1bf438284f310051f16199899a8bff2b943a387ff02fa325430085ff0ba2168c27882c7054e2a9400b87170e7a19f46dc818f08a62f9c551809f0b2a0a3c7098445194a0bbc476887910ee21f43e58ad10ec215343e286e10dba12a434b899b13de231c6e247ff95ca1ffc3a38bde8fff111c3ff48038e3e27f23ffc5a30ffe1b2a3e2c95512e61f144e047ff8e8e168c01d844917bd1f1e3658747187d1e6e183885e82c72c3c199816310f11c9e4c1899d06662cb2366cc7119e517f637885fd17ad1ade08e80408d1b056462e455782da164c2ef83e2894f0c3c5068a1b094e27aa23ac4751cc9144e3a183178dde1bb418b8bd68a1f0c1c631450b90b22fb2280c5a50d99137e5a7887317050f660bf83d8826f0d841b18251026d1356287800d0a25127e1fe84de881306344ff4277903e34b456885310e3209dc3fe43978836109c2954353888e112441c428d813e0b1c57e828d0516155c083845a86770abc0cb8a8f16bd001e3a186ef0dda1354003421f8516345404f821f00a509ee183825d0e5a294c1b0422d860e1ab4199889901de21c43df87cb0ec209ec46787f0844b1aec15b833314fa04363e580ee80cf1e6c401400d888a3e6428081c300120064058873f0ffe07bc25e8827045a1c3400680671fba1cb43934067888a070c0048f990e7e319c2228f990a02070c00484bd001a043411287ff00321cfc4138353016207bc033870d0c32386471e833b0d1228d44d28a2305ee09b4298880b0efa0ef44358e35094a1b8a19dc00d0e5a0432112c72d13cd019e4e0872d137900360e18f990a021cfc3868619088a00241168827097a006405881ef0ffe0cec2858fdd0e4e1cbc0068c5f00ce0e5c2ea86ab0af2089406c857f0d190cee19d8f9919ee070a19dcf990386111400c85010e7e002408684090e1a186405881ef097a15fc2d285a11c3238f424f86b70d1228d44d28a2313a614c419d46b7888a3e640e180090162006428081ef097a1cfc3868619021a10242bf85a50b42386424f8e3d0d1b34d435b886b12da25a44af88210e9d127e3e389e68813070c222800900323e6428084bd0e7e1c3430c89af016226ec4de85d50d9626f42bf85a50b424014204868c821b3e640e185010e7e11140048019016207bc25e8c67135227f436189eb147e28e470c85e9144e3fbc40e874f13ad0396329849e802304340728cca801f0d24388400d80220034007881a904f195c386481985ee25e2285c50b177d204e3248fde901728d451186af0a621df441985ba8d131a244fc47eb8b4a2d22271c9c11dba138a3e3cbfb13d5104675684108f57273c52d896a8f0f2464509478382ba06ca3b9c3511bfa00346cf472f95d61cbc388474582fa0fea397c3511b1903b60768da28bb3096c2ec86728e4f0d447188dfd1cdd09662ec82590ce51bae0d381208d1f26d4195899c8d1b26b43a789b6881f175c207468b85e61d4a112c5a104491a2636189a48cc7102459c465985e222022a6c54d1369193e13282a51341190e7c789e68adb1bc42b686ec8c67018403283b11c0918365138af3146118265aa87448bd328e42988a268bcf27c45458a108b8b337455987968b6f28ac4fb89d1151628820bdc17b0ab9167656a80530dea08742ae457d945627dc4e88ba912d915b61ab8b808ad718245b04565947e2d3c4b9454f932a1e844af454d978a267229dcee7136914a64c1898b167225ea284ca37144a176c52144e3943626a44fe89731382255412e8d8b0f8e333a266c38f158a)) (q (ReplayFast.packedGroup 6 0x271c35f8ae30e41035631f85a307aa1b9c3a086050dce03ec7b1863f0b562b9c4f089c512c2265c4a189af0a5e09b406a480992be2e144b1431f85420c7c14f467f8dde2f5433f47739c621dca3ebc32b06a91f0e4e4875b88e2251a39dcd2713d91ce671087fc8e5f27cc4d8897f12c61f1c4fa4721939a25ec4d6895f0f8e273a380c63f0b46111400446e78c7e16ac16687410d9d1b9643c87cb10c611a47b946cd8dce238a357c74114ca2c8a2c7c80b136227c44a2858f12fe26643668b0e8d5725f44ef8961135e250c1c78ae119e90cf619e87748c7f1d043654529927225842338962881b25b44af872112c50efe39c8579077d0f6e6628984862b1c3c096870c85eb00b426a8649152d0afe4bf885b12c5087e4fa84f3140907ee12e866512f6166c29440238ba6164c3928b4f107e20842988d190d2615240b0883d1062347c22883db0d7a1a6c41d8ac10e02103454f875b057e008c3e98ad10886121427b8487091a2e8c0fd81df05b20bbc17a8315167a2444468821e862b24cc47f821e85eb245446a821f85ea293a0fdc5d30b261c945a7883f104214c468c86930a92058435d883d10622a7c0ed816513fa26c4042c31514da0bac04280f7043d05962c985d3169e20fc3ad82bf088626344bc816503f626020b2c4430d560cd419b88d11222164c2e98b4f107a20c454f8d1f078a293c3d881651b6218fa0b2c16b02ca078a0fdc6f703f51aae2218c351a311a964bd874f12f918fe12e85310ba62d3c602883f0d26341a080c3f5009e04046d64105820a250a231ca41137a28244fc84f311f90b4e12e813b0d2a186c3e18809107a211441887610b7a0b4c274414d865a2b2c6388cce822f2fdc352814d022d104630c8a70829b2fdc357814d139a05345fb846310550c76599841110b2001a0a6c63f17ee0c74355814c8da7005c59846c7825a135218ec31d17bd1ace3928b82863b1d0c003863d063a2b52340c5a9169118fe5fb86b30c7e24ea33fc6ed18821bba31fcbf708fa204218dc67f06360c7456a863e8bfb06142fe467f8e7618f231fcbd714d118f637786f10c162f5a25dc4bb0e5e15e628285788bdf166c52d459998562772213c73703f31c44213870e81ab07e44ed409b8136035417486d30211160e2f68c688af3141c01645738d2a1a4c5828b57190513f63dc87d689071a4c34a812e87ff005c62e43cf860e17442f686151482387c2d888710ec20ffc1948bfd01f23d2a1bac1210af231741ba83ce88d71d0c37644058b0218942028670842b018c10a445d918e11744cd42b995062d7a0e9c63b0c7217bc60d85ed0b8218fc31e802d08d6074c2e182b886ab09b42cc8b3485730494175835483a71a8c19485d10c3219ec33e8681068e1b9441c82b90cfe28cc0e98a2885730d1c30c85d10652270c38f88490dfa39244bc41d38a5e0d1c19485d10c3219ec33e86810dca20e433f82b909fa15cc5228d350b0621ac4108b550eb62aac2b486c7090605840c781d28573264442d89751a4615cc5228d350b060ae4435875b0d8d19fe33d867d1072047c096867f0c3217441948a2f0a562172517cd9d0df9212608f812d024a19f433d86190ba20ca427e8573163212940848e3515fe027c18746e59072289c5188e8d0dca270241cc47b09fa3a0a372c6e509fa263c42d8d2312e51b962978a470ae6290c37e858310f220845aa875b155615a415f86c702c2063c4b981d3854e074a235c11f025a19f433d86190ba20ca417788591c6a2bfc372834710ba0c8427e847b08d61b74629446b945e219456086fd08d51b9617786e506260d52372c85d1c963a0c1948b77107231cc424879f0dca28a44c88a33135621ac29782650ef92a1e2e484210b9929de2e485cf07e20f5a036c06d161d29ae386870f178204b40164a659bbe1d0426c8cb894a7274c4eb89cd006a273a1adc2eb05ce04941ad4a4b8c46320a32ec73513a5109e213865d09a9244e4898982944b07dc175437189520dc4601462782be0b9c0c7862693b3021c059811d823a04224ddc55d0ab606141ca8052936f255c30e894e8e4700b40d987229253008c4564923889a24662258b9a8737187451e417f82fe0e6a486c00d13dd2416298852f129e02c44a648ef9ece2512471c945138e22ae23e89da8dcf3034803466993fa213c4a2897f12c62f245598b908a47252c2c98938885b28442c98966867311b450b40ab84da19c4339842d18160ce40558a4e85db0bb429142398df608e437f435d886a1cac254835c8bf700b42828d7286f30de44cb44d7862e2b5426b83190de113ee4b682c913450da6334866d06d113263a1841105de0e8c5de81e10f7611f44d68a6508fa265422bcd8b138d104637884d719250fe64b2838f14050de6231899886473a2c38784270e210a2e070804102110856032835a820b0e2c4a040fb81f6112408241fb888a00da082c10501f73ce407d4105820a35340fd8ad5013e29b4108c55908b507ee10881051a9a085414580fb1a9a17443a087370e861c5c1bc844503f6111c45586c9163e2bf462e859518fa388406e8ecb0fb62c241918c8a86f329742fd809f07310a2e18a824102ba30645dc809f14b908560828d4d062a34841758125088e11146568c8908b508460828d4d009a0854222821e820b03ec39b83150dce) (ReplayFast.packedGroup 6 0x1b4c6f082ef0682167c1ec87e1107e21ac370884f07b60a344dc894d14263c7c43a43db8a9e26b2146cf2d095210d4146896487b3385c3e587871ee611a477c41b98ca6170c0dc814d07a705f40af435799ee002a108c73f0e221c3c32985788017002c069c2c7126a2bf2005c00b08a617dc01986150bea17b42e880d304220f4c2ca87c506ae0ede279833313310d5e1e98f5306ae188c7258e4f076e3eb21e9c1171c96393c77683d3148e28cc4d589ed141e25d44ab89ff015a065c46d84af053211e436d43d386ae188c37e83b790ee21ec5688841041e25cc4b0899312c90d5e08b8a311342278c704821f17d10a362c586788423027c26982111c25034e00585f71a26034c0a6cbdf024311241ab40d383ee05f45fe8e4306b5002e00580330c2a17d42f6828d1c9e16542e88e4b1016034c3a586810a72048403d834110f221ec31187cb1082383c7b94121945a26e4502896b129a284c12e814c81a7202c7258e4f0b2a027c2e884d308a6116c29c80d30aa615643688de1054e0bbc0908695076e0f521dfc3d312990ede4058e4b076e21e437e862308c50ede29c87cb16aa383477c8f730c462c12090c6dd00ba21ac432821f0f962b041db8b291df1002e2fa80330bda1744229800b126a1b42005c117054e0b1c727880b0a36392c06981210712002c2578a0912ca162c1db400b9c963e1400543b7941225944d9862309bd0e2670489e282431b6c58c886b10e21f2c3b08e0d0c4626e44d08d5912d5035e311821e81a728c47118b59071100f65238ea50d7627f2019c44517be00240e1400b935e279c4f6873b132e278c13680328013113448c80d700161854069844500121684250803d0c9a32dc09040d78bf23adc22280090b42035c25185c110a9035e28184ff093a00f601681f30079002e380800b0c2a035c1db850309fe00b424e81071cbd0ede2228a48820f3d2c6718aa080170034222800b1492185406b8923144a041c00685f50bda1114005874901fe149a1d8c4db15a90e16293852d0a0a02821abc447173506de0ac81b6844b003439f8a090952285a086c10d1941080615782650401085e37884db192508060b681d683df09940b68cae83d7107c55041d781de0c1c60f41cb94821aec4fc41c5825a0ec20d5c7e90fda1ebc3b88049153213ac209418b801a1652088ca13197a2872051c38513f90256199830700b902265ba893d056e25da02fc3331321015e4ce805f133100de22280890012169400680370096010c02b82c9035604440eb83ff042e062a02bcd8500ae227c48f88e113d627b44ed8943012a25f202bc11700ae26444bc893b07b625fc663897680af202c5f38e5b1b0a045c051871f00ae227c48f88e113b6250c04ac225132d015e6c28201038a025402b8a910f350716464890b110e253c4a0894b01de143c29885db0716071202bc307012a07845f2879b0f7e27dc02b89b08147028c4aa40f78aee073c34840a3822e17a44e089fd198e26a2047c5b1060e08045b9408999e20022025cf750095020635d88e2809711342228009001a00dc04485a100962b542ce86f50aba1d145ea404b81aa111400480890b4207ac0068037022e023c05180170102050c09081ef0946063c0d890131d7203dc07c8be7051e012c75e81ca8103111404480090146005c00485a10101028e2d083fa811f111400485a107f6168400b8e0281130354222800903d6003401b80a30ada1d0c04783570dea03e42518089089614445cd8f6f17a62f8c5f383bf1a9d023e0068445006e0354051856d0e8600240f5808f0e3a0f642258d4f17362f9c5f18e3506b1023e06a844500121694006803707b20fec37581a70cbe023a051c0d50146013c1ab8fbe8147246422280a31bd2014c7cc80070e860eda1ecc00d00c2144452642578dd21b2a0f5c1eb088a3cea0f5c0d5088a002400683f103d616942d0861104421bc438b87430d9212e4222800d006e095c72e84750d5507ae0f584c307b107ae210865f200601840f541638d7a058a380c44500311b9e3888aeb104e0d3401646638b3609742e986630ef5182e6ee8bd90c1632fa26bc74309ad1abe12381b8847f1b04311823e81531b042b189591322330c19980a88d4b099436082910ac6045c6c0833303d22d6c1838f85032e1e7c25789648aaf099415a86bd04590e5e15a8851060e155c43543899a3a28c2176c39708360bb2039c38900e519fe257827a8c7f1f7c5b34605931620644ac8f1b1309088e11189568a9b179418487b489370fd424d893a87eb0adc160895880e70fd408080728a6b33cc6358938875f25041d7894a893f1b2c43f86ce864f194419343bf834e023a1dac56d093e19fa15dc98b0d4a2612128c11713ce25844f289e3100a265a0e5c99d130609945ba8dff159a15320e3c3c51bb506861da80d581aa33343578bde81ab181442386050e0203543ad89ee81ab18143a080d50c7e168c0d086a310260efc79486bf1d09068630286e701aa0a4431f85a30b5615fc573872f0f8e22c450f88f312d625347998987007e05b415d87c115921ac417882670eba1a7c04681c7039614d440a825103410efe3f782e3077d1f1e573863f0b56168c30286e70e5e11c44a589390f8e24ea408c4691e591b9e3a08ae301a9181606a863f0b4616ac5738741139e))) (q (q (ReplayFast.packedGroup 6 0x3dc42d8440594ae0fee0be812087e30cdc5f043db8c560cd437e43d996fe3a2c0e28b9e879f18544dd4389836204821c2ca1b086a28fa09bc2c1026d09de358827685571cd420741d78d5a075a116c2ab045903b639a80ec86ff1b0447a410d85520432047c275011d0d5e37b858e86a71c9426f41ef8d6207ba1a8c6f716110cf637b880e863f1bdc628429d8dee3eb2119c1cb046508fe392823e851b1cd429a428b8a5e101213dc0d5084d093635e86448437162452f420f8b12086a104ce390e0507ee71c891c83eb1af45ad41418a5e0502011c61d004507ce15a827a83d71cb42e241e98d5a125a0adc58b1d7d05363928d18828b1ae4525410b84da0cf205ac537016903fe3608a7a81cb1cd42f740e18d76320a06fc6ad16f9027604e8b9a80f301e45cd40138026037a059c0130165035e4a8893918d624fa03ac06500c213540724033941e28245028a011392188c695400b808216a400580330bea17b42e880a916a633dc7278074815330fc6fb80a188da0e4203acd6b0b2a385c03a897f133227e419980d680eb01d4279845d130101d670b8fad10ee2b4403a84710b6225ea03ac5b11275010608585ed0bea17dc30a804100ea038472780a90066174429c80a101fe28c42a08d1d10e6159207fc5ed0bee1854019804100ea038408580a10bea393c054800b0ba21a8c75d80ff09e626046e189b281ff3c3c29c86a31d76034443c887716aa2b4436e86950d5a261c6618d8e81a31bec47e8ea28143134c2238449173603d406885250142105420d8aa081a307dc07f80f901a20b9c28a8ce303d503fe7a58107083e3e9207ac0ff01ea2892085c5ed0bea01040708e4f015200cc00585d1021631cc3518f2b16ee111c2248b9b04c221dc43d8ad1108207ea085c6a318e63a7462486a31c51038602085f50bda393c05485f5006601042f685d101c228fc7468a31141a25cc2a0858b0aca20ec5608c8313f903860548033001617b42e880e1131626044c38cc312b225f44c9886d1082083a070c0a90bda174429c80e113ce278c0a2896081c317b429c80a900661744070894713262194560894d0d72254431181451906258a070c5d10bda02a429c847d13a6273c0a2895e815301042ca4091849a279a03ac5f50066010400585ed0ba214e404880a91016017c085807512ea0ad41e7835280eb17d402085d10bda00cc00585390152042c02f80751ea502a67278e4b03d2038472580a9117223ec4978a2d131625bc4d2849b032e0432054c0e11c9602a44bb895b134205163118ace8153373c06b80a9130d035e3568a95060e219402e8ac101ae1bf2070ce4b03e9024629c8e4f1c96038404881e9028a26445078975135627b4155867e828b392c0f48145133625dc4ad89971b0219fa0a2cdcf028a330c311826511e624ac458896b071208b20a2ce4f1b9e045c58c83890d4a02a2048c09102170514523409180be024403ac0751ea1017e02f897680eb188c199807512b5024608b8e4b120e230c49b8a331322283c4ba89ab13da12bc2c58265092e0cc4567832f1b0602443128a5081c322e447d892f147e29044c58951134a372466a89e681a7256c4ca84350cf10106069804117bd01be57d8b40808317b406985f5029a398c00580330c2a174422484471736010422a845906fe3cac626806f01c20d2430740e18642276407083510515038638a82a5196e107c1bb4041888e11240a685f70bda034c03b800b006618542fa85d100821554223826308922e6c731849b06fe3134795806f01c202cc6c3810b06520d24787815b0d9e0a740af81db0412311c35686dd10ca1f4423481f28413260c4da82090519056e1a48329093614e43648709193e10a40c783bd02b6259c4e589490a7600fc43587a716a1056e7878c470d5a1b74438876102b6139c4b284e9128d056e1b8884a82171c3c36482a081c301841a8870f0e2a1b2418f406f8a72038c30c86530ca238c4016810b02b60384787849b0a72311c3568bf106ae2fcc0378435086610bc01088dd04a9056e0688f4a80832e6c2f6853901a6002c01986150bee17d42e886cb0abe398c24d837f02c205640ad8c4d0082186432986510e0e00b41528e0b1e1e038462383578d5a1b74435886d0f7e21045d5900481c3285c4c18acf12cd010673185cf07ae018c20f8041037e0c840708357094a042404583850952260c4ae89b4870b26044ae89b286af398c6398c6d09de389a0a6c14d0e2e034c00580330bea17b41ab837f93f219a44f8437d8eb6139c79641fb8b6207ec4ac435790220d0620e89ca851b1ab42df82fd0faa1f643df887104fa1b8c04584a508b507ce4bd85bf13590536005886081a71cfc10880d301fb35c41a885fa81a7002c39f8860813709742dd400b81fa002c2fb8d130372026c5fe814c81370a342fb85ed001603f40dc80771a2607cc0698453006618542fa86af069a0d2c3848bbb005a048426e809b17360df41bf8428851b002c07e81b90bee344c0f980d308a61c3c3578bbb029907ce32986510b8600b41a682e683731cfc108834d069617ea07ec0d308a6002c30a85f70bda0a342aa89350d923ab40dc838501fe03f414741b98bee00cc1918d6303720534387870d0b9e04b40f9428d81a6114c01986150bea17b42e886d1054e0d5c731814d02fa) (ReplayFast.packedGroup 6 0x15fc39f8c670352003c4fb89f91ff2097403980930e5a25fc7858ae3118a20fa039c945138e27f40d088aa801f003c0038cf70afe1cfc63381a90d7e0b14039894113a6186c04689d709ae0c6c0d08e9512f6045c26e826705e21a7c5648ca8811b186c12e80930e5a25ec7858ae3107e18244ca4073858a001c67b857f035201cc74a84d71ad6026c76840738752003c162800719ee15fc39f81a9197602340398f21063635aa039c2c5075232ec39f80070352319c67b857f011a01cc30d86bf04ea29e426e81a11c4901ce00381a9147e269418d807304ce262a046c3a9011a026c4c58ae31349026e232878a811b099c356808c812717540ad408d8d7e35dc4f4407399ee15fc39f81a102de045c30c8a80801f1cfc0038c6707aa14dc26d89f6800f1cfc0038073001e1cfc36782cb054e33dc57180071cfa16b432486470d0a15e4016852b023e026c1c680eb07a9003e003873f001e01ce32086570caa13ac0aa400f800e1cfc67b800f0e22092c03986470d0a1cc401640738e7e001c039806305d9003e39f86cf19ee001c28385790e16194c3248249048a16b416480b71e4a1cfc3678cf70b5a0b24710857f000e186473e809317ee023474a8105001e02c2082c38b020a119c4e340938e7e1b3c67b85ad03a2024a058c6b11c2e151c5db881d155e0994327899515162662046cbf7022e385c71082d11b0a3b443bb8823119e1d3c74d400f8ba20c5c71e40078e7e003c571838d1cfa1cfc046800f15c633dc36782cb054e03ac1ea80b11d2a0cac0a88007138e25144fe81a108fa12ea003c00f02a21cfc0468e9506562b8c73e8cf70d9e0b2c15380eb07aa02c4136857f0d86358400381a10ba2045c25d813f120a0eba0a8c73f011a003c5718e7d19ee1b3c16582a701d60f5453380b11d2a1aa4237815112c627e412e872d0b750546354826d0d8604fc482893912a21ff43ef8d58827f0cac13681e509bd03ae74a826d0ac614bc2d680d50656054435480eb1272137c4b140eb8d521b0429781d88127057c090403d8d52177c7f0400f807a003c4fa803d001e0efa023c4711299003e7928e7d0e7e33dc023800f007a023404985ab1c2e3a54768838d0a5e1ac439f86cf054e0cac07589c709be2502075c6b10a5e1cfc36782a701d60e9c1d483a51242228c3be87fd0fae1f543e4885281d70cac17886b10a5e1cfc36782a719ee15fc0b389451242228c3fe8d77027e03ac3e486b5034227f20b3c32b0d621df426f886b181a21440d0895481271cfc36782cd008f1cfc023400f8e7e02346c2816f001d0236387870d069615e2007c69b007a39f439f80fd001e3a5413389871312263c36785db059224ec3908471057d011e3868fdf0af100f639f80b1007a3a54046869704ce361406c816f14ce126c4ac8e3d008d02360588e7d0e7e07ac0468a67012605bc0b3898914720e5c51a416f90020c547ef802c82cf07ac39f86cf054e299c73e808d01623a0c71e8531007a3a5402384cd0b2e274a023c03d1d2a1cfc4c5898f008e097473b8f0f1fc21c4c43883291a35024e39f81eb0d9e0a9c5338e7d011a00f474a80b112ee268c4d288b313520684265408d81621cfc67b86cf14ce15fc2d282a709f625bc4af8963007a3a544ac82f112721ac42e98531001a2594466890f111602c40468529034225cc7f0872d10d6217c0b7882107c6024c473891702ce0cfa0f5ce7d0e7e07ac67b86cf0b4a256415380b119ee16944b685310e7e1ac44b183550652379422e435589be24e20f5c1bd05221cfc3994047808e263a0f2c5310799003e39f8349001e1c3c28385790a0a09141b240eb8d820aa40f5872d06aa1ff43be8779033a066c3ef87d510d61eec44e82d70b6209f407581e50bc636d2275c57900e512ee08b89e50976276c4a1899712c22784298826d0566137e3618d2489bb045c4f189c51c2a25f41338a80895f12bc39687a889b714dc16243f59fca26521b2cd411b950b6e45b893b056625da162c30113a1055639f815483b3065c3eb409b8e7e3d5404d41559bca026e2bc8710808f1cfc6338cdf19ee16944ac80b116ca1b3c153803d1d2a15e46f2898b069e39dc04d8976807b1cfc37381d90af1004674184b91d2a1bdc01e84cf0bbe136c4bf86bb1d0e34d428b8e950972133c26d897f0d7625642c9891111a221944388ac10fa21d846848f0f0c0a0cb412e83f10c520d841b28771149e0fd400882c50f221ec416c82db027a011c0aa44db8bbe00c46aa86bb10d6258c41085931c01133e37b8c31166d130e2d28af089731bdc0e58f06884b1fcc0908d1703ee10947d2802d1c162f8a251cb4f094321cc070449d932a12044ce4497939a257c207897a827f1b041328ad7027d11d639e86e7083229aa237c49708ea234c53386d508dd11d624e846908e9118e231849708e211d2237c50908de11d224eca110bb6285224bc9f70bb627ca23ac9d10bb62732231c94f0bb6252a22ec5790e25113631a8abc850b13dc19b86fe830b0a140c28559099e116a225c3fb0ab90b5601f85a116162d440b0818f0aba2e242e8861905a91126198813306cd0056163801482530b1c0d88448802b0a7c55b81290029112614f8ab7086704a4059442f8b3619e2213c0ff0d3a2d7a07ec0fd0421106e39e8d22882b085c2858b32881f)) (q (ReplayFast.packedGroup 6 0x22641f387d3065a2c0407486ad04ce1c7c630820105fa1ef42df81f3003e1da43c2876d0f3201f42e886f704ea113c04c82b7086e05840a5802b037a0e3c00084cf19a61a8a015c1730056177c0e587fc83e71ab413e8281056a0adc010814b12a21db442881f28403246c4908471121500ae2a2802a83e71e640b941eb83d6375c10b41eb9fb21bb20f3c0170301074637d81d10df907962048097043e13cc01a8a0c83b325444d28d8b13f107461db87c4839b217406a8eb882d7111c09081f703022a1c0b541c9824a004a0e2c12103ee29c451241818b92173421083d682d7131c0af4169894219da0b3c2e710360d6c123857682bf0b9c1a383450059056e03280610a29055635e871b0666072406f4119888e213409040d38152000c06940e394c6071453040c593e61ac44bf40bb93e22674508898302d62522037c3f31395016e2af8159190901662118a6280073b4430e86f7136e000c0aa823a8007187437b89b700de28e4062892d116a23dc02d86d1054e016400180bb19823e0c438876101c613ec35e8333049a2e7405c8dea81c718a4315861d11ee24b40378a39018a1bdc4db805b0da20a9c05d8cc100b2000c7c188710ec204cc3b5878f060e21ac3df826b10ca1f9c12e81f316ce0f9476a86f9019a1c04248815e8177016c765861d0da20b2c4b6825d058e268c35e8e4100b2000c15386f7136e01bc51c80c50c3215dc0c780e31c7a060436d859310d621c43d387cb0ec22d4414c80bb06cd038e30e805b1d961b4416389a30d7a0b2c4b68e4100b2000c15386f7136e01bc51c80c508960c442e8859b05aa1e9436d405980b63b2c30e86d1054e1bdc4db806f1472186434b86a90d5a32ac66082c705962e2418889a312da063c2cd803f0fe21e8c5a8400380b618740ad86d1054e113c37b89b700de28e406286290c56000c16382cb134639044b686bd04ba01643ef87dd15a22b040b380e302320c2466d40e381c60c2c36e8e570ba226ea08cc92d116a04642604167818a178c25986dd140e1c045e54059818a1e5c1b083e5089238ac5e584b30e02281a001c05b0c3a1b4415386f7136e01bc51c80c5125a22d447b86290c563304183816710d621c43df876104d60734222815f096604cc25a8e2b04aa016452787970f6e0ccc19684fb14aa05a400181e7041904ce19b81331bd5073633685e30bca0da41f281331c55059e30e806f14720c1c0628ecb00b6186454a8e570ba219ac3338c5b1bda0e845c4855d06220e040e6816112da2c2c01f83ba82b71bdc4db861d0d1501be02d861d0ebe1bdc121868b136d016e037831100b61874767405b82b6016c73981a11429057e504861d140d056e037823b1ca2187474d406f80de056c4fa8595000e1104509415b8b2a001c037815f1e5501be2d085a500de016c30c85950e6e0c5453180070afe13540b3815b0313274c4e8895f139a271c4428995031225ea0dcc967142a28444ce89830ba6062629886c303dd056e2ca80071022056a0b5c6b1055a099426f41678e6e03ec191415b800e37e2037c59500b61cdc72c800700de05ac768816702b505ae2d08c5880df016c30c854314c61cdc18a8fdf005a108c53083490b5a2d1c0908737000e012c57183b480b701bc006859500b618744fc805b0c3a27a202dc06f001a28ec222805a82ab11f44e840c58e561c6c50a8007147501be76881550b4201bc2bf85a5018a1874069c0070b2903160038e4f030238f451a8a3912da281c51d86a904ba18a431580c50db62d2c25a84b31c5627dc19b86bb07e226dc43e82c102661e52062ca350d52001c51d89d110d621b4432882110822b043f386790862034c2a3854b02d6031434c84b502330a1471540c58a6624b445a88f71b420a147158757149e1fe440a83cb018a124a069c3b913a101be0aa85a11c7a16942bf8e6300de28d451c8a2113a225b45038a15117e10d40c4406f9cc605542d08e3d0b4a15fc79580d300de286c4b38a11072e260a037cec700de046424b84a91406198c4c0406f9d0609740378119944e275c331898e80df125c0378b7a81a7398c0aa85a11c7a16942bf861f0c42034c50d89cb129216944b3825d0b42284429886a9140223ac45489270afe074418784b50966076438c83090ea6293c08c87e103721f8a08cc1330b4a259c160844906ce267419483890231076629886a910d621b40dcc821108206e42a341d18a620f245d1886d108206e61dc867881a7034c763416f890224e2069ce631c7a31cc12e816f0582120446e89c91136273445f886b10da21c441088410ec234b433c84e9111a0f940b0816b05de1e0459e833101a505be4a58947128222fc21a8afb085d059e46f8f270c3639c20afc8df0c3639c40ad415582aa056c765815f02ce186c4a741679d96056c4a6815f82ce057c5194167844e057e003848111bd056e4e7861b13a1055676589511482274c0038481142d05462a08a30827f1aa4479892b116238e44d08f51040104163a183a281fb187468f40eb8e5202de36a8e4f000e39fa058cc850abe156c0ac867d171102364ad80e51329003e34986a712e2269c51e89bf04ba0cac32c4007800e1cfc63381a9001e06e410880fd00163a2c71d84ea801f1cfc0038c6707aa001c67b85a9001e2022039cb8512bd003e0038cf70b52) (ReplayFast.packedGroup 6 0x48a0dbc1170d2e25044af89d3132a097419981b70247384c04f809d079e014c15b82d5024506de74a8b210fc21f2c22b416f836e0bec20b806f0b3605ba17dc9cb12ce166c50b41b7822e35ac35680b118da0e542bf86cb0e2e2f4457e81b7022e05fc04f85ff0b2a1a5c0908ca502fa0f4c2c18e13051e076c0fd8e9510160bbc64641b78bfe045c2ca8693036e05fc04f8e131d2a329410186e511f902c62bf86cb05f60b844ac897b016216344c342fb8afe0b8417ac95912f6166c4c542f18d961d1c63942ed834e0ffa171c34f05c50b8608b812102fa157a013c45b004e048216ac18f03e90b162028116856f034c15b40db805a0d1c06d42bf88c61b6a15bc39b146d02de2368a108093012405b42ad81f631b2155c3050989094e3e189ee81df0aa407787cb04a50a8e11381f28537288c06a8a26842f085c0f94281855e109a09fc13f143d093645189fd049a25fa13ccf5112d628144748b288447294c2388222840325ac01a896882a3102427981e5141101a6518806902a23ea45c7860c81ef25bc38d897281e303dc07841ab81ee08040d541c7840203dc0e3410d81ee080408641d7840203dc0eb40ab840203dc055424d81ee0804126413781ee080409b40ed81ee03b2135c0f704020aaa057c201015d095607b82010535094e07b820106fd092e07b8201188503be10080f701dd08de10080f7046d092607b8201186d091e10080f710d1091607b820105f5090e07b8780847703dc3a8422d840203dc63a400581ee0012113c0f70e99089607b8201149d085e10080f70ee10846100875480930804024420d84021da20f9c2010ec9077607b820103b907a663c8a2b0b1227420f0c6ad1e49062e5ab8a8a82ff169c30189ba82e716345824161840203dc451897f12c627f42ab899882bf080407b8985133e0b844568969045a289a09fc98712d604fc51841579a2e0fbc0f34147854610cc14f412d8cba272a08ac5cf083e29da07bc0f711c904265468b5081ef232423888dc81e309bc6b340e380c2018c0af835a80af296402b86fa816f1fe41e54059816e169432580590986001c38b8e6307b2313c23a80f6816f038c003864b0986127400385a50c9615dc0d3800d01e2048405b40f181c603a62368df481c7001c4a28391129101662ba805901c502de4ef85a519e235944c18a1b094e2a140f4402f94a6165200ec201003a00bc3b340999bbe33ea03ac0750ab9022e40e88650a921b740b082ef1c5d01d60bb812080ab1f4c56882fd0d5a007c08480750e2e022c37185d108c603a43958055000e02dc5114055803e2b4417e86ad01161b8c23185d100ea1c5c08480070fa6099c0788055013103c60458ad10212007c17e86ad0dc6118c2e880750e2e001c3e980b681d3042400f8ad105fa1ab404586e308c6174403a8717000e1f4c50885df142e02de31d80f0811701d405b81150daa042400380e904ce1ab4427808b1202007c3208e21025a106c70b87fc825b007c3de86ad04ce09d479986bf164d0456084800701d2022c03a86d70e2e007c3de881f0d5a099c1688a970e1e04b426a806508320c8c20d83f9102e12a42bf85a31422259c7008738811701d438b8109000e1f4c05b8b130c761c3c194812d0b7e076c26a841f0b9d0156078864b00aa14bc04540758212001c074801f0fa62b446aa85d108c6045403a85df14222bbc50140f181e21c3208ac0070e7a2c4c31d870f065204b42df81db0b96107c17a410980561652078c70f065204b42df84d503b6107c2e540e98056062a04cc9f90e5627c2045c6bf0ff9007e0158ad10b2a003400380990b4e007c03aca1715de282200fc01f15a21ab417e802b0b2a02642d380b70dbe129400386d5001a129c2238d5507ce17441688275064208043e987bd04ce304c1868901024201d40a380e9054e09fc13e8c1514fe022c3b683950f6e060411881db02ba07b406082d700a60ca408486b7054903a6090800d019e2a1c0c08773072a0a7c0ac8560819f076c0ae8b8b05ad02663de8ad10131007e3de8ad1003e026636586d10e2e0a9c6aa8253086d007e01582010fa61ef456882fd0d5a099c2d385a9016e16540c58d550dbe001c2e883e701320894609830d003e360413e401f8dbe240436a84a7094a111c168801f011603c422d876d0eaa0e5409087b70f1e06040a3823103b601f416b868f022a2afc067409984ea218202aca130e5628b2015cad1152a17443e9832d0b7e076c01580550a86118c04c80e90a861ef4356826704ea0b4413c86b9176103a601585ab15a22a542e887d3065a16fc0ed80550a86118c04c889700aa2b4454a86ad04ce1ef417e86d1054e0f0c3fe40998b4618e464885cb06f605fa02acad1152a00ac33286ad04ce1f4c196871f18c222641f38201160203a43de805504fe1db441b85eb0b5e118c2e8843702c232542df85b30dee1a8c35682670ff9015613a849b056e0aa449e8b53129500ae56888990fa60cb458080e9152a0f9c2df86ad04ce1c7c63082010f7a0bf40f9801f00fa1db43b487650f321edc3c2878900560784428815717560adc04c84af019e015466487fd0d7625120abc14b02ae05ca0f0c9e703c225420abc89901d20cb438f86ad04ea0b440de84b901be31ac0ab87dd00aa18ac56080cf09121fd2015cad1152a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae4068887910fa2d543b080d704ad009e06a8117027231b406985a90b2a3ae4632887910fa2d543b0825701aa045c06b8ddf06320e5401340e38386040c177812d077a0c6c08b813916ee165416280d5001e02c43658717045a034c6328c6d041e21e443e8b5316aa1d8412b80e301ad095e34a869314de27c2107c1c30d961c5c096859501aa0c6c08b813916ee003c349829d10f21f2c36882a7058a083c188422d9de2173442b83391871083e0078ed10386034c1ea838d0d2602c434a887916aa159c205887b10821f2c34b83331ff60fcc3f28aed0269040e08b810304ad04e626887430ebe18f4081846a825b070c003812d1396070c0038f2e825b070c39b80d5022e181c3058e95000e0b1400781390ba207c41918bf90936070c069800f1d323b44058820f025a27444af82d31281083e34a8435045a3dec10789f6845b02c4234894512c61cd416941f1800e09ec39b80d5061635bc18a4139801e3a640e1873702721bb2046c08d134904e60f8800f03860c6c0038737022e181c3058e9503320bbc2528e7317b207f416280d512fe09ec45189ef13f20ca409c84e5091a298c7498d6f0fa60c8c3ef8bf9051904e634b813883e3003c0e1831b000e1cdc08b86070c163a540cc82ef094a39cc5ec81fd058a1a5c13d832908d227244bd889b09ce04e61168b55018e124427e8e92826b04e409a826a8333045c37783b10de1031e1e083c701621a5434980c90496031c0e38631033106de4e686b112f5003e00781c2810b04a4090400f801e045c0d080a8801f003c2d08085034f1aa44a58295139903ae72780071cc502164aa800f13ae168414a400f801e02140d381b715fa33c40f880ea853725544eb829588e2028a110c481143507c60e082f081d7028c0ec80071ac21aa44a580eb12d107660518c4d0d523d5a0dbc117001e069c67881a30ba217fc04280b1077a1a5c34986cb0da22bf438b82a70242111446c82e102b2063c1ca84591c260a3c74a82210c2632dc30c864b0b2a202c10181f5134a256c251899a834f02140d381b18d5a35aa0d3c1170232003c04281a700ca25fc53380071c9e16544bb805f036e24ea032ca1b0d5a260a030c06500c207c20d7c9730d5a25620d3c0851ad61ab45ed4193947e1ab44c5417792d21ac44ac4169818a02fc5ed86b11ead04064f98963029a27da042c1170232021205fca110d62260a04cc6b1188d021608b8445001e1d7c06a80b10d26359436586d10b2a329438b82a7010a026407d8e95101623b4101887910fa1f2c3b0886303b238dc0858803110e251c49c818f03261e8412e857705e61864076816881330e7c042c2bd022d003e6f980851dca003c08b82fd0abd003e08b81191be602147728117072a1a8405f859d13aa263405886970d26269c7348121088a236415e8a0b13f6063c0d7815d02b225c4255855d147a1744317825d148a003c6ef862701321f345d68a18801f003c38b856b064615e408040bf810a045c0bb86a0810b0c346f9811713f61114090829b01621a5c349830f031e069c0ae81b112e202144d389bf12a602b415982970f9a1f2c3ae87e108da286414a8a3d059e09745a8832b05de02fc1af430f822e111c62e430d822e0bf6223868d02410a6e6f988bd022e1a5c3498a4308f6068c090844505c211640be84f114160e541478e13054e04641ff82bd05de26fc4d3818f12e20cac5e287c90f961f4c3fd87e105b20b5c6ac848d0916077451e85ed146d068e225811682ef134423f40e39bbe0e542ad40b19be6391c14d80b1058a038c74a80b10afe1d7c14d82fd061a07342ca869306362ddc47e887910fa1f2c3b0876316a60d5c234831081c70a6c17e8b53016203541de857f05360ce4069830d022e1d7c17e831b16ee143418781cd0b2a1a54349831710f221dc43d87cb1062210418884170242111c15e817704c613842af855d072a1744374807703d210a42de81a303b6038a19cc1170bea345c090431b888a045a18bc11701aa1a4c15e829c862325244f8899d015a1c9a187c57f0d950c36058857f1ac90c2e26a802d1b521c4217ec0b10afe035429c82fd0da1035e74a832d19ea035a17ec11702320b3214dc0b11be60a6c772857f0ebe0bf47ab80c485fb0354358898b0b2225ea14dc0b10536070a176c2ed0b2622ba176c96f0b0e28b214dc29b0afe1d7c06a8ac705fa0bb4291895085fb258c2c989f885db0ce4236842c853715fc3af86d5053627cc56380b70a4502c62bf8d6b016211ec7418ac705da2c7a075c0a301d61aa4511899f08f61a5c5148a7d0f961f8443c8d591eb63a54380809685db11ec01c81c18d52252c53380b713e502c60588df30382254a15ec2ed024107066f982bd016302c42298d6b03821ab416ac93b0352244a0e0c0b11ad61ab449d80eb030a001c2ca8b5312ee017c4bf81b7822e1a5c53e87cb10f22ca42228980830b1ab4636416f938e166c4fc4123882e166c03740b182de001c2ca81a9022e15fc36882a70d961c5c6b586ad1be602c429c82f5072a0e4c57e844b030a06dc0e0895b0666048c74a8939022e1a4c23882028383045c2bf86d10896061457e80070b2a06a415386cb0e2e37cc1de859b1ea626940918e950382186415b8cb70aed07064d286971f6e07d443e81c10ec22c82091c1170d2e) (ReplayFast.packedGroup 6 0x3a7a06bc9f106fa272a067cb4f1676257a065c9cb0bce284a064c9fd13e627e420488bf1219031e30d88f90426178433981ab06d902c635485df04ba2b0a02cc5a900b201d60058074815f1af40864041808205aa04cc68d0ab9023631185890ae5021e00380a880a311c402840698f96042a022c7cb14f9009e4eb86a91399007604c89548037286c3548a10801f009c043895513ae088400e8027010e006c022800f1d06070c05881170d26001c029859501d611140344087804e00740d340538e8e2b8a022c99f0d5226a200ec01b071a009c0e1800f077a045c00e80450016345c76f85c71de21734481815d0b0615841ca845908aa014c0468321015e0a94043811d016502be063865105c502361638234808b045c0e1801d004e003c0588d6b16a6011404682c702fa08d4144809f08b21b3c2b082070ba2340c1fb80af058e0c943a58d5f0692057404d40af83860b1c3678717022e027c0698017001e098c01380b1077a1a4c003859509c20c944048083031e057404d83291f4a2ab4214887b09ca21045a782328137350456c408d835e02340c940458386169c0138afd00890236356897b131225fc04d8986803b048408b401b8036078400e401b8036009c0d380270535006e0e1801b0522003c02181bb101100fe4b986a912d100760138d6a8037009c0e1800f01621a4c01f801b01d6034c00e8a31145628b44a685d5169e20ec56080571636165202bc007049d00760588027007e006c0e180eb01a60a4446b86970d2a065c5af882f0f9e03fc3f88331065e16540038ed116be2d5441f882f0f5a065c14888d704ba2d445a7833b0cee0f7c1058403003a015c1c289d680af2d5441f882f0ec23c2c1f2894e8037009c0078057011a065c14888d70d2e1a4c00d882f0f9e0a5c0518d6b015a0266354894a80370a440de86951ad61aa400d40578386009c02285a7022e06a40d1817f0c02027c04c8d6900ad026608b83fb1c25015e0e18595066607340de8027001e0a446b5803f11ae1a5c34a86931d2a326417b87c90f9a1f2c3e9882d10f20b5c2be85b900ad01160d88f24807f06f40e1800f077a00fc022800b0b4e160c2e681a31111011601f829111ae06f401381c3001e02c41de81170d2e1a54741808d008a1f243e687d3105a2d7c30c85c70be617c460d809f013202bc003873d16261c3c19186c6815f16541998e8301323a5434b80af05de0b5c0ed85ce815f0a3c63b85ce81332a846898bb8808b065c07f87f106523d3c2ca403f804e070c00783bd01d600fc7bb8045011a1734148869711ae065c11f8595000e174404c8a27028218642e740998d52252c05b80a2811b287c3548a30808b009c01f8f7704ba070c07581bd0522003c08b81db00923a540228f3f0b2a001c271403f8386009c075829111ae003c05883bd0d2a002c2e385cd0c3202344aa8a31147e275c0cb8b5f007e0422046c1db037a0a4408b80491d2a023412e8044809307dc090404585ee2252019c4a312fd009e0e1811701aa06840138a1701aa105a013c117038606840198027008a02bc02480c50132070c0138033022e06840228049015e315406240498092045a057c117017e012607d84151d2a1cdc1968594808b045c0e181a10066003c0588693015e105438b87370b2a032431186fd10f22d5412b831b001e070c0138033015e045c20a87370b2a1a4c38b80c90c461bf443c80b10d2a2d542b3836f081621ec42088770ff603ec74a81a10b5e2ddc07489471296221c02284130bc20bcc02440c9822e068476c404581621a5c34a869310f221dc5aa87d30ad2159c16b82d908160dbc117814f0196032411287f7047601141e540af804e02ba063c40706b100ce00781c3006607c4013807704f61cdc05780fb15c63a2a057c0c5015e1ac467740af927611c40db408d8d2a1a4c51689a512de0ae47ff4033838600cc03bc1a1022d00ce0e1804b16ee165406a80d3004e003c0588eb918ca21e45aa8cd104ae1ac420b8e1d01f63a5401985d30b6d00ce0588b7718ca21e45aa825710f6210443b88310ff6208434a803318f224a433885bd0a3a0772013c1c301aa003c05883bd022e0b1418d812d0b2a04e45bb802703321c5c06780d318ca21e443d87cb16aa210403b85d118da095c0198c79082e0f1c1e28b3b169e271c44d89cf12be02bc5a9899480ef070c0968595004e066438b80d5001e0ef418d811702722ddc0678c6510fa1d8443d884110f22d543d382c50dea129426c8bd903fa02340bd81c30b2a003c5bb8c6510f6210443b87fb10f22d543e584e101a6143405883bd0d2a31b412b8077082e035c4e389c91136273c4e88b8d0c6e0eac24880af07420304063899508523a546c480da81af1a54349843508d2067c4fa89f71146113409a408d8386034c38b8595001e02c434a85a90d9231b412b808d12de27e44e981731459023600781c301a602c434a86930f5615a4206818f032e0ad412e8b0d032a023433b829f065203b2067c1170bea33942e68bd903da0482013c2ef025a0ef40e1831b022e04e45bb8595058a1a5c349810301c616a401386070ede171c2e687170d920e5430c81db0df6377c09088771d2a1f4c067880b05ad009e0e180e30b5204b418d811702722ddc2ca82c501aa003c058869301a631b401384d91bbe)) (q (ReplayFast.packedGroup 6 0x2ca44fa40038d9a0084001844504a600c44588a1f060e001c2ca871f0d5a1b54168844700720f441648a2d0bbe21440f286a3031a21ac432805d100e0dac56087e706520cd413086fb054201e431480a5049204b422f836f047500e63668021000611140188a1f000e165438f82750daa25ac01c8093081d00c600180210d9a001c2ca82750daa1ae401880510e8e1b2c36782a7012211140558e95088e04840b581f7183619ec343811509a603d429240ab84a61c7c196805504ce21dc47e8b29012e258c451816d03ad024602882750155014600380210b2a1b540c6805114a500c636683d1000e165435c800300420c1c38f86d514a6063401881d5088a094c0a8809101a2051476640d18d5a09d436a887715a21b74049c5d102d5024674a80d100aa21da018c0070b2a0ccc35c86ad15da03ba001c021000e165438f86d508c62a544328ac100061ae401883d100eb00dc003859502a23c5a018c003000e16540108463152a21ac5aa88210072334421f840c8007001c2ca802108c62a544358a1f000625ac01c84b68007008413a80030e8e348c0554003806e094c003859508c62a544328ac10e3e1b5400180e10811008618380070b2a1c7c36686ad035200840de8b531842392c03a8003012200c45168155134101d62d480748063001c0108b531c9606a418385950e3e1ab40498951134a3d4c01840938d5a001c2ca871f060e1b340d48021037a2d4c6108e4b012214dc00182750112175406f815510d621b44328871112624f43df883515821d846e88133088a23e410483db04a60f1c1e28487044a360c134823a812313ec720894f00632aa455640218d9a06a418380070b2a1c7c28b86ad04ea1b5401081350d7200c474a844504a601040018139012622d44b682b504ba162c08087b50bc6053c43b887b10fa2b443fd88410ec2024433b8d33118212d419b8335042238ac3c7879309ea100c09e88790f7e12546e880cc829f03844fb40938e3e037c0498865158203844b1413983523b4209ac0210d9a06a4003859504ea1b54516896b003e3a5422280410269007e00f863e826b000c51585d50a722b3a010c6cd000e165438f84450042268413c89f48043001c36681a91c96165438f86ad00623a546c082750daa00844d2895b0c46162c0498acf1346174409081f703ce1724263881a80430c1c38f86ad04ca0ccc0828021117208ac445410586661ab4077410184b61532073c9f31332258c17b82af016102ae3a3849e81232dec7c1408192fe27cc1cb896280fb034c6a282be80ef0ef468b407197fa07dc022c1c905d5009603880251049008e03e80e7019900066b58077000202040d080070b2a1c9474a832d0e86045c022897b063a274401189cf0d7214dc673887715c60fd2011c743063a012c003825313a2165474a832d0fd6257c0118c67139901160228171127501163a18ae30e861b3c1bc82cb000e1d0c18e80d501a616543928e95065a1af41368a5910f2208404880ab008a0402055c94f12861d3c4a54091800e165435e82a71d2a03543a1831d01a61c9452c887915da21ec42088770ff61f4c196826d03ea0b2c0258253022e1df40a98091129e250c49c8c870b360d4c12c85d7029d024600385951d2a03543a1831d01a61c9452c88790f961af4165875f0b423ff400385950d7a0a9c74a80d50e860c74069872514b221e43e58b3f014e2bb4025825310ee09b408b8c8705961df429f823b10f621043fd87d30afe168405585d90bae053c12840819ad60354768400180ee35ac06a80011da2001c2ca8e9501aa1c9409c81170ebe16542d485a10d4600c2000c0771ad602440d08f611d2a001c2ca80d50102034c0008e21020a1ae44214105822e099c5e786b28003001c0258253022e16543928267065a1d0c06a88e30d762c945948031000214c443c8501129e011427d4081822e001c2ca87251d2a03545fb8105026a03640408030826b001c2ca874301aa1a8c72c8030820b132447740919ad603544a881a1012101de6b580070b2a035407d81050a261c0426b81a101a601dc2e8825302ca132c04486bd066605cc776826506661af439286fd10f21efc77e8f6b0d7a0ccc43c87cb165a0994392887d0ec21efc102887b108220845608877026a27844a189c5029a126455483430b220f141e08305046d04d61328c87114a1ff4298853f129627340538135054505ce4c5898905761c9457c86fc82cb001c6b5874309ae041407d82d10b2a05940b980070e86035408280d30342135c07d859513ce1c9472c8f0482cb035406989d313a2273421c81651cb2257a0b9cd6b09ae06847b080070e86041403b859501aa0e2c23e894f12a2114472c893882e311f44be414f8ba2001c2ca8e950496053c2da81df048a124c27b84f50962085a0a7c0071d2a1d0c16e82df05de202c2fe8b3c826b12b41c3843107820fa2096c2850472089208ec1a51fa9043636085810a5e1ff43bb877f176e20a441e883504521ee4600828b0bb2031a071c2410f05035e06b80e31bed035e7cc80d6818716843258e050c66316c5c48c1d0186171c44885cf126236f40df81b282131ec41124103954e271a07fc6c10ad234f40b8403b8bfe070401d40ed92ce038c4b140e9801e120a071c4ed09ce1654006825281b7284c50b89670802) (ReplayFast.packedGroup 6 0xd9c21581310a490166242803b000e1654279805910f62104031c0fb0076299c075800b01a600a44b189f902de2d3a02cc033071a00ec00385950d7a03ec53380eb0016034c0e8403b81f635ac01980290d9a002c1c680630b2a217401d80d300ca016404840658d7a285450b896705f617541998c29169d016607d80631ad6217401d802900b1018e01480fb1ad60034129801701d6017e61f80598016034c06b8417087a105c038883d1d8e048c0674049888a1b32016c86b0f9600cc044838d0b2a2f9c05587f104ca017a014c6cd0b4a0af2010c033071a022439b85950e2e002c06a80d300962f9c0e888790f960c445ed82650fe221f43b0887710621efc129816918ae0084011c46d0efa14c44a7402184ca09fc4fb89f9128a2a7c07e8333040a0aac1a1822f038d006e0dc89f0802f168c32084bd0e7a3d545358475102e12fc3488423039e15ea005cf6300162fda002c26505522c3c0b1806d16ba21e443b8aed02a61efc3fd8491091e01fc0898373000a1e3401180df0199002e019800b002e1864222825302422ff47a580f90182008400d81eb0092297438b859517ce329468b81d1077a33b443b401b80160484222801b0042035c2228253001604847a58bfd01f2004c08d80c105de02f400b86190066344c01487110b2a2f9c18f887715a21fec0438077092900a6005812117fa00846b580d7088a094c7a580c101f20bbc00b86190e2e00a42e88c1b0c2a1d2c32581d90dba21ac4328b550fce032c0498490805335ac00581211e96030422282530042035c68b83bd092a1ee4437880d16aa2ff407c801300c60ddc04d80b5002e186422d8283050e1b447ea86830ae2032c76888bf18ad008600581211e9611145fe80f90026046c04d80bd0342149400d8d1307ee0fac68b401b9e962ff407c8020802f0474005c121002e0b9422284470392013c0c081250066020c53b8115042a2c4c024800a802f0ca4019838d088a006c09081f7144a026c02c81e71a2e352c71d8a8707da0fac30c8ce3005a38fc08f84c70b2a2f9c29280d516ee3cac33087051bda21e443d87cb1082019400b8029031e35444bd80e512b1005e00b8d5280cb00cc18840598242289453985d105de07dc00b801b088a094c1948da7014a019471f8651022a2c4c005c6170016016406140659ad6035c019859517ce2174130805d10ee01c403240a582422894539801b1b4e03d42638445013607dc00b8033000e08541eb8a77020e074c290409b83ee21640ab40498e6e07aa00dc44504a603ec6b58329006604840248a2505de344c18981c50c32338c041811f069a16545f387ff10f221dc5aa8ad10ff6021c0ab8d17016a0ef41f5852510ba035c24784a91196006c36e85df142e00ec06540879ad6174460d85f707fa0fdc07586dd0dc21aa429288ca81070c9c49240338d9a111401940219b4e0082019c087006502064b189c701ca27e2026ca15142627c429b8a6e806700cc00080a880533f546d58029009a1bca038cad10ff612a46018041801e123a01ccc030dba0c1c4c1403381521b542ca82530d9a1b1401c803301b2299c0758041013625a45118071058e2bd44f984a30c320adc21280490242185c538804480e3288c06c809b00e1010636685a1023100ce36686d50b2a094c001808116a606a407585390106330c4c58959008236ec01940838d9a2d4c0d4853901d6094c2ca82c7014a034c090817d046a0a2405a85d1010602cc404818f09e6128c11940b393f21b341638121028e27d44fb815d05f2382c05940a58d9a002c0248121014a0f4a040c00300721b544c280530b2a00bc4a58471031900e635485430d9a094c2ca86c50e3e020401c8a67039627e404284f313160c1c04d85b100ba21941948ac101c2186415b811d8c1e048204dc6cd0ba21094231403980723c9435186d5010204742ca871f0a860b1c0298a2d05da054404d8a351aea3c5a04dc2ed058e150c2ca86cd024201240a3809b031e02940ac83291b7e185c2088288823b150c2ca80d907a2274c766818c8103165438f86a90a861b3436a8665006a177c04080d9139e00e410f86a30b22369408e8e211a222b04045411d824205d408e40818b2a19942a186d5010200e46d285ad15f902062ef85430d9a0214038c6650daa094c36686c5010204ac15b84250c2e04846d3807082571c7c070887710f62b444208a9514e9043e50b8a1113062854221896682032d5423485e6808b011417340ff81d21af42988499153e15241e3814b1b362a6407887b28177388405d40ef878e0f0415140df860a09f2068c5d1094a1bd205ecbfd1e96049c07c8012816b344c1ca83fb0ac102be18380af04ca043a033c52f03fe03fc1f08067076502ae43588650f962b0437f80bc814b17342e484070842317a00fc01f12fd02564b189590d76370a049c4a9012311141294079816a031a02bc965001a25d202ac19d065e0a4a028c71b096a12cc0a2862310f221dc43d8b5515a21f4c3fd88410756064466e81f304961ebc1ce8227092a09cc5a1823107961b6420186708073000c000403180ae2532010c1f717fa131c0f340038d9a001c2ca86ad04ea1b5438f80210062287c001813f1c9626841e88a2d0bbe111410f8094800700c400385950e3e1b34222825300063a54095805510ee))) (q (q (ReplayFast.packedGroup 6 0x1c01180251ad600a400580d3001e00cc1c6802d008606ec7958e17068216241d48f1918da09942348d77142900b60028595001a094c0038023004a017c6b540298016034c0078e2113e6118c5088a2304362732012c0070e6e182c62c4023800a1654010c00717bd0016007800b00420004019838d066635ac06a807b10fa1d8443c87cb00963cac37b8b7704a6034c70b82ad04ca32845968aed055200144fa89f713e201540cd85370556251461783430276029c177830301de090c09780d1033d0016019838d004235ac00082ad0552003c19980d500f621e43e585dd000a003c4a6400580660e3400580211ad6003c70b80010666035403d88771e560ab4132887b1082034c00281e901d22c9a002c0fb18da1744005804b04a6003c019838d0666035403d887d0ec221dc3fd887916aa3cac37b8b7701a6385c1688005094a1bd4177836106c619bc28f804c804300cc1c68333001e385c014887910fa1efc3b080210046009413286ad055209fc08280ae804b002c23182d51b75008e019838d066600a443c80210016118c00780430376008c06985390075008e019800b0042118c0078043037606a40378033071a0ccc014887916aa003c01080250016118c0d48c7f1d322d5400781a90066002c63f86f7005a11a48048022805b2d542c68ec718fd009600584631ec627942ea89e70352305a010c033071a0ccc014887715a221e45aa8f63001e385c0058021005a009408b801913ba227c4f289e313b6385436d86dd164a300409784b5061209c40774025801600cc1c683330052008443c8b55001e3344019838d066600a443b800b15a216c4016802110f22d5400780250352387401dcb550f9600cc1c68333001e002c22983d505021032012c033071a0ccc014887700162b442d8802d004221ec420887916aa1b5437b800f1c2e31b4011874b18f201341f9868101022da406e4023801e00cc70b800b004600940dd8d05009a11b420e894f16d22532016cf630dee003c00586c5056e2c5423b81a901ae0444038809080531bdc00780331c2e002c55686fd03f611dc0d480d6804300cc1c683330dee003c00588790f96008434b8029056229f47fd89f5201203a2014c033071a0ccc007800b129e03a4316894c804321dc5688f6300660e3419986f7001e385c00586db0dba03cc184802100322c544ee889f13ca276c70a812f09660f1c59280f10419008643b8ad10dba0c2436d80f305de16c4418887916aa00cc1c68333005215fc36580210da100a637b800f0066385c00582d10f3a261c4c4897f111e14dc109812f12f60f741d481f30a3215ba010c00f0596008429c81211a6e008e04f817e80431bdc007800b006627cc63e894b0e8e02da00bc00b13ce220406989df13c2003c4f1801904a6045c4e28585002e25f41ae80fb1ad5005e019838d04ca278400789e3138a1614360800b022e388406989e715a6190c440867100271df441f400f80661b340148013001e174400b85a11bda0e4c04c837500c206ca00bc017001e1744009800b08c635ac00080210ddd005e005800f002e118c6b585d10d9a377c26c86ed0002004c010401b8ba625b200bc00f0ba2004c01486cd0b4237b42ae8393043a02640c3400f801e168436680130052236402d86cb072a00cc07184470242026402480170076002c00d8737179a01ac022401b82ce377c3a54017801e1684014801304a603546b5801700760dd40c780d70b2a1c7c0c2802d0071003e01d800f002e0734019838d001e005c2ca86bd0d9a0244009800f01aa3a0c6b5801b0db621ac00b859500761f2c0098e830052002c019838d1e4a057c13283110046058200dc4850076003c06a8d6b1196004c25489830052259c0b68033071a0994741808e801f00ec0098029001600cc069801b021e06d458f846903110016247800f0009006e0148b1f001600ec0098033071a14f402087350035010651a86891446013c4b7403b8066004c014803b059a326a01dc04900161b3453380d3000e16540d08001002600a4019838d007615fc0c480590082018c16d895880c7360402040598d7a1c6c07b8a351316288c027c53103dd01067918cdf04a61af413280410df6038404b8cb113ee258c4fc8d0d0ef501061328cdf0d7a21e443b88210f7e2b4436d84a51cf6239c13b838112da2e5422d403b8066004c014839e80271b3400580fb1ad600ec009870104a500ee2e884630b42112a009c48500660e3401d80070b2a1af401486cd11b603ec53380eb0016034c6b58059169a21e443b887b10fa1f2c3fd88410ec20104252801300c6013c2d0844718ba063c00385950d7a0ccc14c80ad12a224e412e8064809f002c07d803b14ce03ac003859500660e3435e8059169a21ec420806313d200cc1c6803b000e1654168800b005203ec6b58a6701a603ac35e8059169a21dc43d88410ff60104199887910422c7c4948485094a004c43e87611062236c0328b4f121203fc4b64013801603ec01d8a6701d6001c2ca8033071a1af45a6887d0ec221dc56880130d9a00ec53380070016111c2d0814304bd004e019838d0076001c2ca83330052236c07d8a6701d635ac00982ef0dba0d847bb825d007d01060208b6c802700cc01d80070d9a056c56e802905d2049c3918cad0026013c1cc40658cea) (ReplayFast.packedGroup 6 0x6b41298097043e13cc27b82ff0a5e258c45189c7128a245c17b81368017001474a838d04da32644538ca31df1000e000800914ce000c7924009800a001c004800f0022002c5a9838d10160224009400b8012003c0088005000e002c06c8883071a202c15380138002001478786d5000e165474a88a312fe2514126802b04aa02e4433401180021b540038cf108a61022007c0010daa001c2ca8009001e114c6788222801f002400385950002001474a801100160364441838d10163614153800e8023002400385950002001474a8b53071a202c6c28089001f11141298b2910f221dc3e5802b0eea24ea004c0010daa001c2ca80051d2a003c00886bb1b86002400a809505ea111412e888f000e165435d80051d2a000417b832d04a613cc594887d0ec20d841538c9b1986261c5cc801280130044007807313d2001c2ca86bb000a3a5400082f7065a09740048afd0afe1684222825309e62ca443e876106c20b044a08887129a188c046801380a231ea004c0051d2a000417b80070b2a0cb41c688db04da1e843f087dd0f962b0464c8d8b191e2ca42d0894f04a6002422540118022001400086d5000e165400a801312c500560e581931e0d004e0028e950002001c2ca801f001d00460028e9500020bdc0038595065a003c0088afd12c627e44a285a104ba0b0435189f506c2188c7864011800a3a540038595071a1af4101400f9da2005c58f80051d2a000436a80070b2a0cb417b8013088a094c0078011058e04a4450809d002a063c00d8b29003221e401f8027003a1e9c69f401b92c602c44f9401985ee0cb435d84f316522ffc43e85df0ec205e2007c0051d2a001c0008595002e3b4417b832d071a003c0734017802e0a9c36885ad0002001c2ca80051d2a006404a808511b500660028e9500020bdc0038595065a1b54160894b003a25142ef86bb00ba13cc048401792a20b044b7401385ee0cb410080b104ba287c1b086b909f23c32007c00f127225a408584790079003e0588d59129601a43f0400b80021b5400380031b490016002800d0016003c07580fb0a79003e002800d001d002e002800d0016003e06a82c31ad5002e13a8005001a073438b800f001600cc07581f906523cac39a8f6315a6182c05d400d800e000438f8594800b3d8c00689db000a1b5406a80010025001600689db001e00142a180170306001c009c01313bd005e00580050a8635ac231800d001e279400b8019176600cc70b801b0b2a2c542cc8d9907a2129a00dcd6b0032045c00780331c2e0e340038bc3094e08f44be4017801a0014007800b0066005c2ca8f6308e5005e006802080270034002854308c2005a006c00d138e00344a2801b1be1003600d800b000a004c0118033071a00340128585075235242ca83330cb610ec50a402580360d02006c01b0682004c06a8d6b0036035c00580050a86118c011800f176600cc70b838d0b0a0ea4012800d04a600a4016882908d2371c2a8402d8b0a150c23186a91766207c5688071164e23c448b82bf12ce09c41c184b5048d00a650a857d00e220a2012c023075200142c2801b0016003c5d9854300660e342ca8c8b06662c4432d887916aa15f200dc01301aa35ac01180050a86003c0058033071a001c1e8859516060cf419987db0752196c1804013804600142a1800f0066385c00580d30036004c00381a100ea10240c5802e8027009400285430016034c011800f176600cc70b838d1e56160401489f1005a03ec062897f04ca271c0098b3a805b00a44f888a3001627dc00280230a86006c01b8f2b0b02009412980d3089e003c5d980331c2e35ac06480a3109e035c038886b10da21941ae807d1a5220f4410883504521f9c0a48d3d00f100a600280230a86002c00d80371e561604012825301a6113c0078bb30066385c1c680291ad61aa4016808b155e0284065402d8d5216042a1803910d621b4432882116aa04043be8841106a08a43f38abb15562e8460082651a7a0a2c03380c7131100a600285430016008c7958581004a034c0078bb30066385c1c682d101f600a450a8983017e09943be87fd0eee35dc419883f0f9220a411483ad0426176445d8c010212078a014c00500163cac01280d30046003c5d9821b0839009600285430016174471e85131e5600142a1800b1c7a03ec5b286b100660e3413280d30046003c5d985d30b0227dc54089d08037002c0698023001e00145d985430066385c1c682ed0052009471e80fb16ca09943588759003625ba014c007000208642ca4025801e0014176800b01a600cc70b80db082e008c227800b001e00145d985430066385c1c6814101da258c4b6888b043600946b5803f006a015c45f807106e212a4086886d10ca20f41e28d2904de20d411487e71a7a031a012c00b001e00145d9802300660e340a089630436222c4b6844f0a86012c07d825312b205dc132810c8047003c76c80050016003c5158023145a174c5d985430066385c1c680070002068400185950d522d146d28333158205344b5808b0afe2b1a011c00f13ea00142a1800b0066008c00383d10b2a011c1a84023801e3b62002c00f000a165401880050b2a001c62c8023000a35a42ca4023804600142ca8007001a094c00580251ad6035c01489f713e227e42ea8071107a040a014c0050b2a)) (q (ReplayFast.packedGroup 1 0x2a40068f6317ee001474a8001000e16540048a6703521d1c1e886cb0d9e15fc153800300a6202c725800b0f921f2c40f8ad10fc221e447e8adb09ca) (ReplayFast.packedGroup 0 0x386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 6 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h32 h44 h61 h76 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u6 Z1063 6),Z4132,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1958,Z2791⟩,⟨⟨(R Z391 u41 41),Z3897,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1294,(R u44 Z2241 44),Z2889⟩,⟨⟨(R u70 Z674 70),Z3974,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2411,(R Z3235 u61 61)⟩,⟨⟨Z884,Z4054,Z884,Z884⟩,Z1693,Z2648,Z3412⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3778,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z2000 71),Z2810⟩,⟨⟨(R Z468 u76 76),Z3918,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2320 105),(R u57 Z2947 57)⟩,⟨⟨(R u71 Z721 71),(R Z3995 u107 107),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1529 u96 96),Z2459,(R u32 Z3271 32)⟩,⟨⟨Z924,Z4071,Z924,Z924⟩,Z1746,Z2675,Z3501⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3829,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z2060 u100 100),Z2837⟩,⟨⟨Z580,Z3936,Z580,Z580⟩,(R u32 Z1392 32),Z2351,(R u57 Z3014 57)⟩,⟨⟨(R (R Z786 u76 76) u96 96),(R (R Z4020 u76 76) u100 100),(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1550,Z2511,Z3301⟩,⟨⟨Z958,Z4088,Z958,Z958⟩,Z1860,Z2729,Z3568⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3866,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,(R u44 Z2224 44),Z2857⟩,⟨⟨(R Z632 u69 69),Z3957,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1457,Z2378,(R Z3182 u61 61)⟩,⟨⟨Z845,Z4037,Z845,Z845⟩,(R u32 Z1609 32),(R (R Z2592 u113 113) u122 122),Z3339⟩,⟨⟨Z1022,Z4116,Z1022,Z1022⟩,(R u6 Z1918 6),Z2765,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1968 7),Z2796⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R Z3904 u76 76),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1317 u89 89) u122 122),Z2280,Z2904⟩,⟨⟨Z682,Z3978,Z682,Z682⟩,(R u32 Z1496 32),Z2422,Z3247⟩,⟨⟨Z894,Z4058,Z894,Z894⟩,Z1705,Z2653,Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2005,Z2814⟩,⟨⟨Z478,Z3923,Z478,Z478⟩,(R u32 Z1376 32),Z2332,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z729 71),Z4001,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2485,(R u32 Z3277 32)⟩,⟨⟨Z929,Z4075,Z929,Z929⟩,Z1754,Z2688,Z3512⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3835,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u121 (R u105 Z2100 105) 121),Z2841⟩,⟨⟨Z596,(R Z3943 u76 76),Z596,Z596⟩,Z1410,Z2361,Z3096⟩,⟨⟨(R u1 Z795 1),(R Z4024 u76 76),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,Z2563,(R Z3312 u96 96)⟩,⟨⟨Z976,(R Z4104 u100 100),Z976,Z976⟩,(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125),Z3574⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3875,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1225 57),(R u44 Z2228 44),Z2861⟩,⟨⟨(R u6 Z642 6),Z3961,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1477 u89 89) u125 125),Z2385,Z3199⟩,⟨⟨Z856,Z4041,Z856,Z856⟩,(R u32 Z1613 32),Z2616,Z3375⟩,⟨⟨Z1032,Z4120,Z1032,Z1032⟩,Z1926,Z2771,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1089 70),Z4140,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1978 7),Z2802⟩,⟨⟨Z431,Z3908,Z431,Z431⟩,Z1322,(R (R Z2299 u41 41) u61 61),Z2910⟩,⟨⟨(R u7 Z695 7),Z3983,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,(R Z2431 u107 107),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z902,Z4062,Z902,Z902⟩,Z1725,Z2659,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1124 7),Z4156,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2023,Z2819⟩,⟨⟨Z493,Z3927,Z493,Z493⟩,(R u32 Z1381 32),Z2336,(R u57 Z2955 57)⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,(R u32 Z1540 32),(R u57 Z2493 57),(R u32 Z3282 32)⟩,⟨⟨Z939,(R Z4080 u107 107),Z939,Z939⟩,(R (R Z1794 u100 100) u107 107),Z2704,Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1168 32),(R u44 Z2128 44),Z2846⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,Z1428,Z2367,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),(R Z4028 u76 76),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1579,Z2567,Z3319⟩,⟨⟨Z992,(R Z4108 u100 100),Z992,Z992⟩,Z1886,Z2753,Z3589⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3879,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1232 57),(R u44 Z2232 44),Z2880⟩,⟨⟨(R u6 Z651 6),Z3966,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1482 32),Z2392,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z866,Z4045,Z866,Z866⟩,(R u1 Z1656 1),Z2627,Z3382⟩,⟨⟨Z1041,(R Z4124 u107 107),Z1041,Z1041⟩,(R u70 Z1941 70),Z2782,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1097 70),Z4144,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u71 Z1993 71),Z2806⟩,⟨⟨Z443,Z3912,Z443,Z443⟩,Z1347,(R u105 Z2307 105),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,Z2437,Z3265⟩,⟨⟨Z911,(R Z4067 u107 107),Z911,Z911⟩,(R Z1742 u100 100),Z2665,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2039,Z2833⟩,⟨⟨Z528,Z3931,Z528,Z528⟩,(R u32 Z1388 32),Z2343,(R u57 Z3010 57)⟩,⟨⟨(R u32 Z755 32),(R Z4015 u76 76),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1545,(R u57 Z2502 57),Z3292⟩,⟨⟨Z949,Z4084,Z949,Z949⟩,(R u44 Z1810 44),Z2716,Z3534⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3860,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1176,(R u105 Z2152 105),Z2853⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,(R Z1451 u61 61),Z2372,Z3178⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1584 u96 96),Z2586,Z3331⟩,⟨⟨Z1003,(R Z4112 u100 100),Z1003,Z1003⟩,(R Z1901 u69 69),Z2757,Z3596⟩⟩,⟨⟨⟨Z368,Z3883,Z368,Z368⟩,Z1277,(R u44 Z2236 44),Z2885⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2399,Z3231⟩,⟨⟨Z876,Z4049,Z876,Z876⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2644 u113 113) u123 123),Z3388⟩,⟨⟨(R Z1051 u69 69),(R Z4128 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u70 Z1949 70),Z2786,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1067 6),Z4133,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u7 Z1962 7),Z2792⟩,⟨⟨(R u65 Z396 65),Z3900,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,(R u44 Z2243 44),Z2890⟩,⟨⟨(R u70 Z676 70),Z3975,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),Z2412,Z3236⟩,⟨⟨Z886,Z4055,Z886,Z886⟩,Z1696,Z2649,Z3413⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3780,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1105,Z4149,Z1105,Z1105⟩,(R u71 Z2002 71),Z2811⟩,⟨⟨(R Z469 u76 76),(R Z3919 u107 107),(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1372 u89 89) u123 123),(R Z2326 u125 125),(R u57 Z2948 57)⟩,⟨⟨(R u71 Z723 71),(R Z3996 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1530 u96 96),(R Z2482 u108 108),Z3272⟩,⟨⟨Z925,Z4072,Z925,Z925⟩,Z1747,Z2678,Z3508⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3830,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z2063 u100 100),Z2838⟩,⟨⟨Z586,Z3937,Z586,Z586⟩,(R u32 Z1393 32),Z2357,(R u57 Z3015 57)⟩,⟨⟨(R (R Z790 u76 76) u96 96),(R Z4021 u76 76),(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,Z1553,Z2541,Z3302⟩,⟨⟨Z964,Z4089,Z964,Z964⟩,Z1863,Z2730,Z3569⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3868,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R u44 Z2225 44),Z2858⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,Z1462,Z2381,(R Z3183 u61 61)⟩,⟨⟨Z847,(R Z4038 u107 107),Z847,Z847⟩,(R u32 Z1610 32),Z2594,Z3341⟩,⟨⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u6 Z1920 6),Z2767,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1971 7),Z2797⟩,⟨⟨Z421,Z3905,Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),Z2285,Z2906⟩,⟨⟨Z686,(R Z3979 u76 76),Z686,Z686⟩,(R u32 Z1497 32),Z2424,Z3257⟩,⟨⟨Z896,Z4059,Z896,Z896⟩,Z1707,Z2654,Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2011,Z2815⟩,⟨⟨Z480,Z3924,Z480,Z480⟩,Z1377,Z2333,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z730 71),Z4003,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1535 32),(R Z2486 u108 108),Z3278⟩,⟨⟨Z933,Z4076,Z933,Z933⟩,Z1760,Z2691,Z3514⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3837,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),(R u121 (R u105 Z2107 105) 121),Z2843⟩,⟨⟨Z599,(R Z3944 u76 76),Z599,Z599⟩,Z1416,Z2363,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),(R Z4025 u76 76),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2564,(R Z3314 u96 96)⟩,⟨⟨Z977,(R Z4105 u100 100),Z977,Z977⟩,(R Z1875 u5 5),(R Z2750 u125 125),Z3575⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3876,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1226 57),(R u44 Z2229 44),Z2862⟩,⟨⟨(R u6 Z644 6),Z3963,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),Z2386,Z3204⟩,⟨⟨Z858,Z4042,Z858,Z858⟩,(R u1 Z1644 1),Z2618,Z3376⟩,⟨⟨Z1035,Z4121,Z1035,Z1035⟩,(R u70 Z1935 70),Z2776,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1091 70),Z4141,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1979,Z2803⟩,⟨⟨Z433,Z3909,Z433,Z433⟩,Z1344,(R (R Z2301 u41 41) u61 61),(R u57 Z2914 57)⟩,⟨⟨(R u7 Z697 7),Z3984,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,(R Z2433 u107 107),(R Z3261 u125 125)⟩,⟨⟨Z903,Z4063,Z903,Z903⟩,Z1727,Z2660,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1126 7),Z4157,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2025,Z2821⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3928,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1383,Z2337,(R u57 Z2956 57)⟩,⟨⟨(R u32 Z745 32),Z4009,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1541 32),(R u57 Z2496 57),(R u32 Z3283 32)⟩,⟨⟨Z945,Z4081,Z945,Z945⟩,(R (R Z1796 u100 100) u107 107),Z2707,Z3521⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3854,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,(R u44 Z2130 44),Z2847⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,Z1430,Z2368,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u1 Z808 1),(R Z4029 u76 76),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1581 u96 96),Z2579,Z3320⟩,⟨⟨Z999,(R Z4109 u100 100),Z999,Z999⟩,Z1892,Z2754,Z3591⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3880,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1235 57),(R u44 Z2233 44),Z2881⟩,⟨⟨(R u6 Z653 6),Z3967,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1483 32),Z2394,(R Z3208 u125 125)⟩,⟨⟨Z868,Z4046,Z868,Z868⟩,(R u1 Z1659 1),Z2630,Z3384⟩,⟨⟨Z1043,(R Z4125 u107 107),Z1043,Z1043⟩,(R u70 Z1944 70),Z2783,Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1994 71),Z2807⟩,⟨⟨Z453,(R Z3915 u100 100),Z453,Z453⟩,Z1348,(R u105 Z2309 105),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z714 71),(R Z3991 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R u44 Z2442 44),Z3266⟩,⟨⟨Z913,Z4068,Z913,Z913⟩,(R Z1743 u100 100),Z2666,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2045,Z2834⟩,⟨⟨Z532,Z3932,Z532,Z532⟩,Z1389,Z2345,(R u57 Z3011 57)⟩,⟨⟨(R u32 Z758 32),(R Z4016 u76 76),(R u32 Z758 32),(R u32 Z758 32)⟩,Z1546,(R u57 Z2503 57),Z3293⟩,⟨⟨Z950,Z4085,Z950,Z950⟩,Z1822,(R Z2721 u61 61),Z3563⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3861,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1178 32),(R (R Z2169 u108 108) u122 122),Z2854⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,(R Z1452 u61 61),Z2374,(R Z3179 u61 61)⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1585 u96 96),(R (R Z2588 u113 113) u122 122),Z3333⟩,⟨⟨Z1004,(R Z4113 u107 107),Z1004,Z1004⟩,(R u6 Z1912 6),Z2758,Z3613⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3884,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1291,(R u44 Z2237 44),Z2886⟩,⟨⟨(R u70 Z668 70),Z3971,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2401,(R Z3232 u61 61)⟩,⟨⟨Z878,(R Z4051 u100 100),Z878,Z878⟩,(R u65 Z1679 65),(R Z2645 u123 123),Z3390⟩,⟨⟨(R Z1053 u69 69),(R Z4129 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u70 Z1950 70),Z2787,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1069 6),Z4134,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1309,Z2276,Z2891⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1493 32),Z2416,(R Z3237 u61 61)⟩,⟨⟨Z889,Z4056,Z889,Z889⟩,Z1701,Z2650,Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,(R u71 Z2003 71),Z2812⟩,⟨⟨Z474,(R Z3920 u107 107),Z474,Z474⟩,(R (R Z1374 u89 89) u123 123),Z2329,(R u57 Z2949 57)⟩,⟨⟨(R u71 Z726 71),Z3997,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1531 u96 96),(R Z2483 u108 108),(R u32 Z3273 32)⟩,⟨⟨Z926,Z4073,Z926,Z926⟩,Z1749,Z2682,Z3509⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3832,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u121 (R u105 Z2096 105) 121),Z2839⟩,⟨⟨Z587,Z3938,Z587,Z587⟩,Z1403,Z2358,Z3052⟩,⟨⟨(R (R Z791 u76 76) u96 96),(R (R Z4022 u76 76) u107 107),(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1571,Z2548,Z3304⟩,⟨⟨Z973,(R Z4102 u100 100),Z973,Z973⟩,Z1866,Z2736,Z3570⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3873,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R u44 Z2226 44),Z2859⟩,⟨⟨(R u6 Z635 6),(R Z3959 u107 107),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,Z2382,Z3184⟩,⟨⟨Z849,Z4039,Z849,Z849⟩,(R u32 Z1611 32),Z2607,Z3372⟩,⟨⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u6 Z1923 6),Z2768,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z4138,Z1079,Z1079⟩,(R u7 Z1973 7),Z2800⟩,⟨⟨Z424,Z3906,Z424,Z424⟩,(R (R Z1319 u89 89) u122 122),Z2291,Z2907⟩,⟨⟨(R u7 Z688 7),(R Z3980 u76 76),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,(R Z2429 u107 107),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z897,Z4060,Z897,Z897⟩,Z1710,Z2657,Z3445⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R u7 Z1120 7),Z4154,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2017,Z2817⟩,⟨⟨Z484,Z3925,Z484,Z484⟩,Z1378,Z2334,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z732 71),Z4005,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1538 32),(R Z2487 u108 108),(R u32 Z3279 32)⟩,⟨⟨Z935,(R Z4078 u100 100),Z935,Z935⟩,Z1763,(R Z2696 u100 100),Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3839,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u121 (R u105 Z2109 105) 121),Z2844⟩,⟨⟨(R Z601 u5 5),Z3945,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1422 u76 76) u96 96),Z2365,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),(R Z4026 u76 76),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1576,Z2565,Z3317⟩,⟨⟨Z979,(R Z4106 u100 100),Z979,Z979⟩,Z1880,(R (R Z2751 u113 113) u125 125),Z3577⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3877,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1229 57),(R u44 Z2230 44),Z2863⟩,⟨⟨(R u6 Z647 6),Z3964,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),Z2388,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z860,Z4043,Z860,Z860⟩,(R u1 Z1647 1),Z2619,Z3378⟩,⟨⟨Z1037,Z4122,Z1037,Z1037⟩,(R u70 Z1938 70),Z2780,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1093 70),Z4142,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u71 Z1988 71),Z2804⟩,⟨⟨Z437,Z3910,Z437,Z437⟩,Z1345,(R (R Z2302 u41 41) u61 61),(R u57 Z2916 57)⟩,⟨⟨(R u7 Z700 7),Z3985,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,(R Z2434 u107 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z905,(R Z4065 u100 100),Z905,Z905⟩,Z1736,Z2662,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2028,Z2823⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z3929,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,(R u32 Z1386 32),Z2339,(R u57 Z3000 57)⟩,⟨⟨(R u32 Z749 32),Z4011,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1543 32),(R u57 Z2497 57),(R u32 Z3284 32)⟩,⟨⟨Z947,Z4082,Z947,Z947⟩,Z1800,Z2710,Z3522⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3858,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1172 32),(R u105 Z2148 105),Z2849⟩,⟨⟨Z612,Z3949,Z612,Z612⟩,Z1433,Z2369,Z3158⟩,⟨⟨(R u1 Z809 1),(R Z4030 u76 76),(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1582 u96 96),Z2580,Z3321⟩,⟨⟨Z1001,(R Z4110 u100 100),Z1001,Z1001⟩,Z1895,Z2755,Z3593⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u44 Z2234 44),Z2883⟩,⟨⟨(R u70 Z661 70),Z3968,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1484 32),Z2396,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z873,Z4047,Z873,Z873⟩,(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123),Z3385⟩,⟨⟨Z1045,(R Z4126 u107 107),Z1045,Z1045⟩,(R u70 Z1946 70),Z2784,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3775,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z1997 71),Z2808⟩,⟨⟨Z457,(R Z3916 u100 100),Z457,Z457⟩,Z1353,(R u105 Z2313 105),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z717 71),(R Z3992 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,(R u44 Z2446 44),Z3267⟩,⟨⟨Z916,Z4069,Z916,Z916⟩,Z1744,Z2667,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2051,Z2835⟩,⟨⟨(R u44 Z543 44),Z3933,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1390,Z2346,(R u57 Z3012 57)⟩,⟨⟨Z761,(R Z4017 u76 76),Z761,Z761⟩,Z1547,(R u57 Z2505 57),Z3295⟩,⟨⟨Z951,Z4086,Z951,Z951⟩,Z1852,(R Z2722 u61 61),Z3564⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3862,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1181 32),(R u44 Z2175 44),Z2855⟩,⟨⟨(R Z627 u69 69),(R Z3955 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2376,(R Z3180 u61 61)⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),(R (R Z2589 u113 113) u122 122),Z3335⟩,⟨⟨Z1013,Z4114,Z1013,Z1013⟩,(R u6 Z1914 6),Z2760,Z3614⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1292,(R u44 Z2238 44),Z2887⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2404,(R Z3233 u61 61)⟩,⟨⟨Z880,Z4052,Z880,Z880⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2646 u113 113) u123 123),Z3408⟩,⟨⟨Z1057,(R Z4130 u107 107),Z1057,Z1057⟩,(R u70 Z1951 70),Z2788,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨(R u65 Z405 65),(R Z3903 u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1312,Z2278,Z2897⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1494 32),Z2418,Z3246⟩,⟨⟨Z892,Z4057,Z892,Z892⟩,Z1704,Z2651,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z2004 71),Z2813⟩,⟨⟨Z477,Z3921,Z477,Z477⟩,Z1375,Z2330,(R u57 Z2950 57)⟩,⟨⟨(R u71 Z727 71),Z3999,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1533 u96 96),(R Z2484 u108 108),(R u32 Z3274 32)⟩,⟨⟨Z928,Z4074,Z928,Z928⟩,Z1752,Z2684,Z3510⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3833,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u121 (R u105 Z2098 105) 121),Z2840⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,Z1405,Z2359,Z3074⟩,⟨⟨Z792,(R Z4023 u76 76),Z792,Z792⟩,Z1572,Z2562,Z3307⟩,⟨⟨Z975,(R (R Z4103 u100 100) u107 107),Z975,Z975⟩,Z1869,(R (R Z2747 u113 113) u125 125),Z3572⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3874,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1223 57),(R u44 Z2227 44),Z2860⟩,⟨⟨(R u6 Z638 6),(R Z3960 u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1476 u89 89) u125 125),Z2383,Z3198⟩,⟨⟨Z854,Z4040,Z854,Z854⟩,(R u32 Z1612 32),Z2615,Z3373⟩,⟨⟨(R Z1030 u5 5),Z4119,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R u6 Z1925 6),Z2770,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1976 7),Z2801⟩,⟨⟨Z428,Z3907,Z428,Z428⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2297 u41 41) u61 61),Z2909⟩,⟨⟨(R u7 Z694 7),Z3981,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1500,(R Z2430 u107 107),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,Z1715,Z2658,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1122 7),Z4155,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2019,Z2818⟩,⟨⟨Z490,Z3926,Z490,Z490⟩,(R u32 Z1380 32),Z2335,(R u57 Z2954 57)⟩,⟨⟨Z735,Z4007,Z735,Z735⟩,(R u32 Z1539 32),(R u57 Z2490 57),(R u32 Z3280 32)⟩,⟨⟨Z937,Z4079,Z937,Z937⟩,Z1768,Z2700,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3840,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,Z2117,Z2845⟩,⟨⟨(R Z602 u5 5),Z3946,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1426 u76 76) u96 96),Z2366,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),(R Z4027 u76 76),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1578,Z2566,Z3318⟩,⟨⟨Z982,(R Z4107 u100 100),Z982,Z982⟩,Z1883,(R (R Z2752 u113 113) u125 125),Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3878,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1231 57),(R u44 Z2231 44),Z2872⟩,⟨⟨(R u6 Z648 6),Z3965,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2390,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z863,Z4044,Z863,Z863⟩,(R u1 Z1653 1),Z2620,Z3380⟩,⟨⟨Z1039,(R Z4123 u107 107),Z1039,Z1039⟩,(R u70 Z1940 70),Z2781,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1095 70),Z4143,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z1991 71),Z2805⟩,⟨⟨Z440,Z3911,Z440,Z440⟩,Z1346,(R u105 Z2303 105),(R u57 Z2918 57)⟩,⟨⟨(R u7 Z701 7),Z3986,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2435,Z3264⟩,⟨⟨Z907,Z4066,Z907,Z907⟩,(R Z1741 u100 100),Z2663,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3816,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2033,Z2824⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z3930,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,(R u32 Z1387 32),Z2341,(R u57 Z3002 57)⟩,⟨⟨(R u32 Z751 32),Z4013,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1544 32),(R u57 Z2499 57),Z3291⟩,⟨⟨Z948,Z4083,Z948,Z948⟩,(R u44 Z1804 44),Z2713,Z3524⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3859,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1174 32),(R u105 Z2150 105),Z2850⟩,⟨⟨Z616,Z3950,Z616,Z616⟩,(R Z1450 u61 61),Z2371,Z3172⟩,⟨⟨(R u1 Z811 1),(R Z4031 u76 76),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1583 u96 96),Z2583,Z3328⟩,⟨⟨Z1002,(R Z4111 u100 100),Z1002,Z1002⟩,(R Z1900 u69 69),Z2756,Z3595⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3882,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1274,(R u44 Z2235 44),Z2884⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1485 32),Z2398,Z3211⟩,⟨⟨Z875,Z4048,Z875,Z875⟩,(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123),Z3386⟩,⟨⟨Z1048,(R Z4127 u107 107),Z1048,Z1048⟩,(R u70 Z1947 70),Z2785,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3776,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1102 70),Z4147,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1999 71),Z2809⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2315 105),(R (R u57 (R Z2929 u41 41) 57) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3993,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1528 u96 96),(R u44 Z2448 44),(R u32 Z3268 32)⟩,⟨⟨Z921,Z4070,Z921,Z921⟩,(R Z1745 u100 100),Z2674,Z3500⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z2059 u100 100),Z2836⟩,⟨⟨(R u44 Z545 44),Z3934,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1391,Z2348,(R u57 Z3013 57)⟩,⟨⟨Z769,(R Z4018 u76 76),Z769,Z769⟩,Z1549,(R u57 Z2506 57),Z3296⟩,⟨⟨Z952,Z4087,Z952,Z952⟩,Z1857,(R Z2726 u61 61),Z3566⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3864,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1193,(R Z2196 u41 41),Z2856⟩,⟨⟨(R Z628 u69 69),(R Z3956 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),Z2377,(R Z3181 u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4036 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1608 32),(R (R Z2591 u113 113) u122 122),Z3337⟩,⟨⟨Z1019,Z4115,Z1019,Z1019⟩,(R u6 Z1915 6),Z2764,Z3615⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3896,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1293,(R u44 Z2240 44),Z2888⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2410,(R Z3234 u61 61)⟩,⟨⟨Z882,(R Z4053 u107 107),Z882,Z882⟩,(R u105 (R u65 Z1684 65) 105),Z2647,Z3410⟩,⟨⟨(R u6 Z1060 6),(R Z4131 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1952,Z2790,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866923 ok1866923)
