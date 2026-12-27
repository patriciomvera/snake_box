import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1544199 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16779067570) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 3187075) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103916399665309) (lf 139653681234026) (lf 103916399665309) (lf 103916399665309)) (lf 53332690034775)) (node (node (lf 1187857) (lf 70926889525345) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 12080701492) (lf 3288703019) (lf 3288703019)) (lf 141300197728433) (lf 6778560549)) (node (node (lf 10330428900450345598996) (lf 3522841) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497320592) (lf 98966247473176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035269) (lf 136905372803301)) (node (node (lf 12819095703) (lf 3457353) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023593) (lf 128655343566906) (lf 66524816023593) (lf 66524816023593)) (lf 1810629) (lf 69826572574767))) (node (node (node (lf 1122437) (lf 16712016057) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 1105925) (lf 26940786663433) (lf 26940786663433)) (lf 69823350956063) (lf 123710025195735)) (node (node (lf 12013707411) (lf 141303419248833) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 15301927012) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3227943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 100066832859176) (lf 103916265447603) (lf 103916265447603)) (lf 893005) (lf 7449976939)) (node (node (lf 106113677893785) (lf 3539287) (lf 106113677893785) (lf 106113677893785)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 122609976533143) (lf 132507192058031))) (node (node (node (lf 6198790635083801870468) (lf 2089087) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 12885426181) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117047) (lf 9371954918371161194654)) (node (node (lf 12147957909) (lf 3514795) (lf 12147957909) (lf 12147957909)) (node (lf 11879702699) (lf 11275477032) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 1044962122311188646)) (node (node (lf 4093878299) (lf 3424567) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103861798) (lf 105565196386356) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 778319) (lf 68727060930667)) (node (node (lf 15235080355) (lf 3424613) (lf 15235080355) (lf 15235080355)) (node (lf 1414163272302936090) (lf 136353804124246) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 16711950489) (lf 62129856946225))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 16107217008) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 17248821469)) (node (node (lf 100615985504407) (lf 3391763) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 15033573472) (lf 62125695672361) (lf 62125695672361)) (lf 8486466154191170060422) (lf 62129454227497)) (node (node (lf 1302559) (lf 3440961) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 125905692598437) (lf 3375473) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026805) (lf 15033401440) (lf 35738222026805) (lf 35738222026805)) (lf 1810525) (lf 132507192074417)))) (node (node (node (node (lf 1204359) (lf 1024101) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 3416479) (lf 100617059377319) (lf 100617059377319)) (node (lf 864795044787683484) (lf 16644014200) (lf 864795044787683484) (lf 864795044787683484)) (lf 69825498701911)) (node (node (lf 663569) (lf 70926621089857) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 12483354682) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 128108474425509)) (node (node (lf 10268893321) (lf 3408159) (lf 10268893321) (lf 10268893321)) (node (lf 12148170915) (lf 109961363914776) (lf 12148170915) (lf 12148170915)) (lf 8560226109437932765320) (lf 136904835899561)) (node (node (lf 1318945) (lf 3195211) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 139650460008506) (lf 101717107974313) (lf 101717107974313)) (lf 14765555860) (lf 69826438324271))) (node (node (node (lf 1105927) (lf 17114816699) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 1089553) (lf 57727649128485) (lf 57727649128485)) (lf 69823216705583) (lf 140202833862871)) (node (node (lf 1220629) (lf 1157564758318907584) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 15704580202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13490495683) (lf 1612349146718330918)) (node (node (lf 120407060603027) (lf 3457321) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 117659019165736) (lf 99517816152213) (lf 99517816152213)) (lf 7315497029) (lf 1630363545496281130)) (node (node (lf 8265006124671490523280) (lf 3490139) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136902151184553) (lf 126457259802696) (lf 136902151184553) (lf 136902151184553)) (lf 2040023) (lf 131407411994831))) (node (node (node (lf 368657) (lf 14093889002892771967038) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 14362001413) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309471) (lf 70925010313249)) (node (node (lf 17044108140563) (lf 3178765) (lf 17044108140563) (lf 17044108140563)) (node (lf 11745452199) (lf 12215001142) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 62129454243941)) (node (node (lf 6241361941) (lf 3359035) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973036613654) (lf 123157382692916) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7449862223) (lf 68726792478797)) (node (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (node (lf 138001528627387) (lf 125358956118106) (lf 138001528627387) (lf 138001528627387)) (lf 6376104027) (lf 62129722499121))) (node (node (node (lf 385055) (lf 70927023841393) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 1089660) (lf 129204227498147) (lf 129204227498147)) (lf 96718788228421268288241696) (lf 15504023779)) (node (node (lf 118209782145171) (lf 3227925) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494582086001678942224) (lf 15436226662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57729796874311) (lf 66528037642281)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136309) (lf 128655075131446) (lf 66524279136309) (lf 66524279136309)) (lf 101553310987325458780586000) (lf 1080994218401956012)) (node (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860085) (lf 131956697071716) (lf 68723570860085) (lf 68723570860085)) (lf 68725718605853) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 2039929) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 3539325) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 52232909938767)) (node (node (lf 1712273) (lf 141304358969569) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 13422878792) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 130307766132933)) (node (node (lf 10268876937) (lf 3211553) (lf 10268876937) (lf 10268876937)) (node (lf 12282388627) (lf 125354526933016) (lf 12282388627) (lf 12282388627)) (lf 7181393987) (lf 136904835670185)) (node (node (lf 35736342732825) (lf 3211601) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719513) (lf 123158187999296) (lf 106115288719513) (lf 106115288719513)) (lf 1540282755446259734) (lf 110621361578709332299202606))) (node (node (node (lf 581639) (lf 1144052309766652090) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 11274616837) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96111964126363120197550110) (lf 140202699612375)) (node (node (lf 10182836931263069331460) (lf 3195139) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228259887) (lf 16644104312) (lf 4228259887) (lf 4228259887)) (lf 13758963909) (lf 131407277777123)) (node (node (lf 120409073901723) (lf 3457325) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 126455112319016) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 1126030764565946594)) (node (node (lf 2886000675) (lf 3375457) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433594024) (lf 13422788680) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16711868569) (lf 140203773452495))) (node (node (node (lf 1286289) (lf 141304358985919) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 12987084341976450596896)) (node (node (lf 47830836387863) (lf 3326221) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 12886089792) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 66528037642343)) (node (node (lf 14832345243) (lf 3506491) (lf 14832345243) (lf 14832345243)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 62129722662957)) (node (node (lf 88255274414894044026257412) (lf 3391851) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 138003676373211) (lf 111225898279995991998988336))) (node (node (node (lf 1695889) (lf 70927023808609) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 1187847) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421873) (lf 15772475619)) (node (node (lf 7896026202252887867526) (lf 3227927) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849705) (lf 16107315312) (lf 132503030849705) (lf 132503030849705)) (lf 12101532526851584983048) (lf 136904835916005)) (node (node (lf 6375858207) (lf 3260741) (lf 6375858207) (lf 6375858207)) (node (lf 31339772715033) (lf 139650191573046) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 25841275035683) (lf 3252619) (lf 25841275035683) (lf 25841275035683)) (node (lf 68723839311917) (lf 128658296356966) (lf 68723839311917) (lf 68723839311917)) (lf 123709890977997) (lf 9445818464107210014896)))) (node (node (node (node (lf 73733) (lf 1693423836756508728) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 3441023) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956091) (lf 69825364451359)) (node (node (lf 1812127763) (lf 141304358772929) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 1062977070778040516)) (node (node (lf 32437673631771) (lf 3178789) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 136349643374616) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 87045020344130017658339344) (lf 3408215) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614297241) (lf 131954281152576) (lf 136901614297241) (lf 136901614297241)) (lf 1540282755446259734) (lf 132507192090831))) (node (node (node (lf 1630343) (lf 8389501021) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 12214255621) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 140202699579599)) (node (node (lf 10537312403) (lf 3350935) (lf 10537312403) (lf 10537312403)) (node (lf 4228243495) (lf 17046757502) (lf 4228243495) (lf 4228243495)) (lf 8412634141899923931268) (lf 128108608413863)) (node (node (lf 981886983952629915) (lf 3211569) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846776247694688404) (lf 11275305000) (lf 846776247694688404) (lf 846776247694688404)) (lf 1695823) (lf 1126029664987136170)) (node (node (lf 12013838499) (lf 3490145) (lf 12013838499) (lf 12013838499)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (lf 2040009) (lf 9372026984762097385646))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 32438613270563) (lf 15436128358) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588751548574) (lf 15101321425)) (node (node (lf 47832447049751) (lf 3260687) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 14362484822) (lf 35737416622121) (lf 35737416622121)) (lf 127008023044291) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3309887) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552530070) (lf 102266795671606) (lf 855785096552530070) (lf 855785096552530070)) (lf 1712209) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 3342701) (lf 99517413499043) (lf 99517413499043)) (node (lf 9224227824150619963546) (lf 126458870415456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 122060556427418) (lf 141303419363565))) (node (node (node (lf 1433759) (lf 70927023611969) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 10201653272) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744817) (lf 15772442787)) (node (node (lf 18143619768329) (lf 3408153) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 1187964) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 132506789404873)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542169) (lf 119859250413626) (lf 35737953542169) (lf 35737953542169)) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187765) (lf 139653412798566) (lf 106115557187765) (lf 106115557187765)) (lf 15101305037) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 1204357) (lf 1024121) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3219847) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557138605) (lf 136355548954736) (lf 106115557138605) (lf 106115557138605)) (lf 69825498701915)) (node (node (lf 139273) (lf 70926889525313) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 12214255623) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 13134568226422339960868)) (node (node (lf 10330428896601853558792) (lf 3244315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497287824) (lf 100065759117336) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15638012101) (lf 132506789388489)) (node (node (lf 14966579351) (lf 3490121) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023577) (lf 131953878499386) (lf 66524816023577) (lf 66524816023577)) (lf 1810581) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 140754200363192) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 1089543) (lf 57727649128487) (lf 57727649128487)) (lf 34638576148527) (lf 123710025195727)) (node (node (lf 10403111059) (lf 1157564758855909600) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 15435874311) (lf 12684992677) (lf 12684992677)) (lf 11953832472922519257092) (lf 1892455)) (node (node (lf 87421711769747) (lf 3375401) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 102265856147496) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 61030211084331)) (node (node (lf 123708011454621) (lf 3359067) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614280873) (lf 119860189937736) (lf 136901614280873) (lf 136901614280873)) (lf 122060220711062) (lf 140203907735759))) (node (node (node (lf 7379382255801213173892) (lf 1720445434923434078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 12885991488) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117039) (lf 9371954918370892693662)) (node (node (lf 12147990677) (lf 3547567) (lf 12147990677) (lf 12147990677)) (node (lf 11879702695) (lf 12080021521) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3473719) (lf 2214830101) (lf 2214830101)) (node (lf 1396149973103861782) (lf 109963242962996) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 909391) (lf 62129722712141)) (node (node (lf 12013887651) (lf 3359079) (lf 12013887651) (lf 12013887651)) (node (lf 1414164371814563866) (lf 14362312790) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16711753881) (lf 70926084202577))) (node (node (node (lf 253969) (lf 1148555359906676926) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 16643981317) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 17248821457)) (node (node (lf 118209782161559) (lf 3424531) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446957) (lf 15301640209) (lf 62126769446957) (lf 62126769446957)) (lf 8486466157489772093574) (lf 66527500738633)) (node (node (lf 2214846487) (lf 3473729) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 125906229469349) (lf 3408241) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222026797) (lf 139653010145376) (lf 35738222026797) (lf 35738222026797)) (lf 53332555817037) (lf 141303419363505)))) (node (node (node (node (lf 1335431) (lf 1024053) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 3441021) (lf 127005338443943) (lf 127005338443943)) (node (lf 864795044787617948) (lf 139654620758136) (lf 864795044787617948) (lf 864795044787617948)) (lf 53332690001951)) (node (node (lf 1187977) (lf 70926620958785) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 12885426183) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 130307497681093)) (node (node (lf 12416393367) (lf 3440927) (lf 12416393367) (lf 12416393367)) (node (lf 12148170899) (lf 117657945423896) (lf 12148170899) (lf 12148170899)) (lf 7181393997) (lf 128108474212521)) (node (node (lf 35736342749209) (lf 3244363) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974297) (lf 109964048269376) (lf 101717107974297) (lf 101717107974297)) (lf 1761367) (lf 69826438291535))) (node (node (node (lf 73735) (lf 16846250203) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 1187973) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705567) (lf 140202833862863)) (node (node (lf 15944596496403) (lf 1157561459784024256) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 16107044871) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 1612345848116068390)) (node (node (lf 120409073885339) (lf 3506473) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 119858042454056) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 138004750246123)) (node (node (lf 1335331) (lf 3539291) (lf 1335331) (lf 1335331)) (node (lf 136902151184537) (lf 128656283091016) (lf 136902151184537) (lf 136902151184537)) (lf 1761433) (lf 131407411994799))) (node (node (node (lf 630801) (lf 14093889002892771967038) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 14362386518) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866551) (lf 12987084341976450695248)) (node (node (lf 30238247673875) (lf 3195149) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 12482723857) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3391803) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091763) (lf 125356405981236) (lf 105015777091763) (lf 105015777091763)) (lf 14027448519) (lf 68726792478765)) (node (node (lf 24741763391523) (lf 3506535) (lf 24741763391523) (lf 24741763391523)) (node (lf 103916399648939) (lf 126458467762266) (lf 103916399648939) (lf 103916399648939)) (lf 6241869851) (lf 111225898279995991999184976))) (node (node (node (lf 9961593105864873607174) (lf 70927023841377) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 17046683653) (lf 129205167038635) (lf 129205167038635)) (lf 96718788228421268288176160) (lf 15772459235)) (node (node (lf 118209782210711) (lf 3277077) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645491191824) (lf 15704342545) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 62129453998121)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (lf 101553901283135817486237712) (lf 1067481769849749676)) (node (node (lf 8412526037914533249156) (lf 3506545) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860077) (lf 136354743648356) (lf 68723570860077) (lf 68723570860077)) (lf 68725987057741) (lf 141303419314353)))) (node (node (node (node (lf 1597603) (lf 8658034793) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 3359103) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 69825364451415)) (node (node (lf 1204243) (lf 141304358969537) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 14362001415) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 565315) (lf 130307766132901)) (node (node (lf 10805780617) (lf 3277089) (lf 10805780617) (lf 10805780617)) (node (lf 12550824099) (lf 126454038577176) (lf 12550824099) (lf 12550824099)) (lf 1486237360290627650) (lf 9150666052579048063176)) (node (node (lf 53328528777241) (lf 3244369) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (lf 188022797295638) (lf 110621361574202983892762670))) (node (node (node (lf 1122439) (lf 8658067565) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 11275378728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96114251527134608588390430) (lf 122610245099679)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 1015815) (lf 7449485359) (lf 7449485359)) (lf 125907840344261) (lf 128108608643271)) (node (node (lf 120409073868947) (lf 3440943) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 128654135607336) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 1306066984232058915) (lf 3408225) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 9150418326558640242840) (lf 139651399532616) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1843401) (lf 140203773452463))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 15301640197) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 12987084341976316379168)) (node (node (lf 47832447000599) (lf 3162383) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 13422362641) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 62129454243913)) (node (node (lf 10805813397) (lf 3522875) (lf 10805813397) (lf 10805813397)) (node (lf 105015642841255) (lf 136351522422836) (lf 105015642841255) (lf 105015642841255)) (lf 16040714439) (lf 68727060930605)) (node (node (lf 95119098552483) (lf 3441003) (lf 95119098552483) (lf 95119098552483)) (node (lf 7010609527555859234970) (lf 14630748250) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 122610379350171) (lf 111225898279995991730552880))) (node (node (node (lf 1302663) (lf 70927023808577) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 1105937) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744829) (lf 15504007363)) (node (node (lf 7896026205551489900678) (lf 3277079) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607919) (lf 16643981329) (lf 132504104607919) (lf 132504104607919)) (lf 12101532530700077023240) (lf 128108608659657)) (node (node (lf 86441664369572614550798358) (lf 3342661) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 30239321546787) (lf 3375481) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723839311901) (lf 131956831289446) (lf 68723839311901) (lf 68723839311901)) (lf 123709890977949) (lf 8892402629997261095088)))) (node (node (node (node (lf 172037) (lf 17249018089) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 3473791) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211759) (lf 69825364418639)) (node (node (lf 1234000593027235859) (lf 141303956250849) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218155) (lf 15033171975) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 1062977070778040484)) (node (node (lf 50031738724379) (lf 3195173) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 10201563160) (lf 33538661720085) (lf 33538661720085)) (lf 663629) (lf 9150666052579047833768)) (node (node (lf 87046201075363972919820304) (lf 3424599) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 14967038151) (lf 132507192090799))) (node (node (node (lf 1122313) (lf 8389369917) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 12214902838) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 140202699579551)) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (node (lf 7449468967) (lf 10200743953) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 131407143297191)) (node (node (lf 1286173) (lf 3391797) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 139649252048936) (lf 846777897163456660) (lf 846777897163456660)) (lf 663631) (lf 1126030764498763946)) (node (node (lf 15235063971) (lf 3514795) (lf 15235063971) (lf 15235063971)) (node (lf 34638710399003) (lf 126458199326806) (lf 34638710399003) (lf 34638710399003)) (lf 1646745) (lf 9372022478413690945710))) (node (node (node (lf 1417373) (lf 1153061709118554334) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 15704342533) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751483038) (lf 17248821471)) (node (node (lf 84022336846697872777953286) (lf 3293455) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 14630469649) (lf 62125695688745) (lf 62125695688745)) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 828762948696850582) (lf 105565330604086) (lf 828762948696850582) (lf 828762948696850582)) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (node (lf 9224218816401005428890) (lf 128657893703776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1126021967399051418) (lf 132507192107185))) (node (node (node (lf 1695903) (lf 70926889590897) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 11274616839) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171377) (lf 8634112179769926238370)) (node (node (lf 31338296188951) (lf 3424537) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 17046683665) (lf 132504104607913) (lf 132504104607913)) (lf 14027399367) (lf 132506789404841)) (node (node (lf 10671579287) (lf 3375433) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023605) (lf 123157785346106) (lf 66524816023605) (lf 66524816023605)) (lf 8855446076609906966672) (lf 62129856897103)) (node (node (lf 56628540153895) (lf 3473785) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557187757) (lf 131957099724906) (lf 106115557187757) (lf 106115557187757)) (lf 15101304989) (lf 2056419))))) (node (node (node (node (node (lf 1335429) (lf 991333) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 3375485) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557138589) (lf 16107143280) (lf 106115557138589) (lf 106115557138589)) (lf 53332690034719)) (node (node (lf 270353) (lf 70926889394241) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 12214919222) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 130307766132963)) (node (node (lf 10330428900450345598984) (lf 3277083) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12282405043) (lf 102264782405656) (lf 12282405043) (lf 12282405043)) (lf 13490495625) (lf 132506789388457)) (node (node (lf 14966841503) (lf 3539273) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 136351925076026) (lf 66524279021593) (lf 66524279021593)) (lf 1613973) (lf 61030076833839))) (node (node (node (lf 1351813) (lf 17114816747) (lf 1351813) (lf 1351813)) (node (lf 57728185999399) (lf 1106053) (lf 57728185999399) (lf 57728185999399)) (lf 34638576148511) (lf 140202833862875)) (node (node (lf 12013756563) (lf 1157564758855909568) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 15436144742) (lf 15906218149) (lf 15906218149)) (lf 11953940561512599404548) (lf 61029808136231)) (node (node (lf 120407194837147) (lf 3408169) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 105564391079976) (lf 103915996995749) (lf 103915996995749)) (lf 7315529805) (lf 7315742763)) (node (node (lf 123708011454617) (lf 3391835) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 1843415) (lf 140203907735727))) (node (node (node (lf 7379454313395251101828) (lf 1720445434923434046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 13422362629) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 9371950412022486253726)) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 12080783412) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 1071983720075411622)) (node (node (lf 4093911069) (lf 3506487) (lf 4093911069) (lf 4093911069)) (node (lf 1396146674501730326) (lf 117659824472116) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6375989319) (lf 62129722712109)) (node (node (lf 15235113123) (lf 3408231) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559979) (lf 139652339056726) (lf 105016045559979) (lf 105016045559979)) (lf 1117015867253129368) (lf 70926084202545))) (node (node (node (lf 385041) (lf 2105473) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 16644087928) (lf 129204361732267) (lf 129204361732267)) (lf 35738221944865) (lf 15101206689)) (node (node (lf 100615985488019) (lf 3178773) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446953) (lf 15302008932) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489704943750) (lf 57731139051561)) (node (node (lf 4228128799) (lf 3506497) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 125356540198966) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192781) (lf 1080994218402152652)) (node (node (lf 125906229502117) (lf 3441009) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222026781) (lf 126459138850916) (lf 35738222026781) (lf 35738222026781)) (lf 68725987057755) (lf 141303419347177)))) (node (node (node (node (lf 1597575) (lf 827445) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 3473789) (lf 127005875314855) (lf 127005875314855)) (node (lf 851282596235411612) (lf 17046683772) (lf 851282596235411612) (lf 851282596235411612)) (lf 69825498701903)) (node (node (lf 1319057) (lf 70926084087873) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 12886007872) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 130307497681061)) (node (node (lf 88520954912905) (lf 3522847) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550856883) (lf 119856968712216) (lf 12550856883) (lf 12550856883)) (lf 6107553859) (lf 136905372803273)) (node (node (lf 53328528793625) (lf 3342667) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297269) (lf 117660629778496) (lf 136901614297269) (lf 136901614297269)) (lf 52232641372183) (lf 69826438291503))) (node (node (node (lf 188423) (lf 16846250171) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 10200743941) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216672815) (lf 140202833862815)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 16107233392) (lf 3288719403) (lf 3288719403)) (lf 13758931139) (lf 13208364209916567142438)) (node (node (lf 102815008776339) (lf 3522857) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 123156577386536) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 131407546245291)) (node (node (lf 2617548835) (lf 3318163) (lf 2617548835) (lf 2617548835)) (node (lf 136901614182553) (lf 131954818023496) (lf 136901614182553) (lf 136901614182553)) (lf 16711950551) (lf 140203773485263))) (node (node (node (lf 630789) (lf 1720444884026638398) (lf 630789) (lf 630789)) (node (lf 8560081976655523119240) (lf 14630821978) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 12987084341976450695200)) (node (node (lf 47830433718291) (lf 3244301) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 12483436602) (lf 16040452267) (lf 16040452267)) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 10537361557) (lf 3440955) (lf 10537361557) (lf 10537361557)) (node (lf 101717107957927) (lf 126455917625396) (lf 101717107957927) (lf 101717107957927)) (lf 14966989007) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 3539303) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399648923) (lf 128657491050586) (lf 103916399648923) (lf 103916399648923)) (lf 6376087579) (lf 111225898279995991999184944))) (node (node (node (lf 1302673) (lf 70927023841345) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 17046741118) (lf 102816082649251) (lf 102816082649251)) (lf 96718788228421268019740704) (lf 15369789635)) (node (node (lf 6715326495144419672198) (lf 3162391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 15704662122) (lf 132503030849709) (lf 132503030849709)) (lf 12101532530700077023300) (lf 66527500509225)) (node (node (lf 4228112407) (lf 3195205) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (lf 101553901350691461298487312) (lf 1080994217999302828)) (node (node (lf 8412526040113556504708) (lf 3539313) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570860061) (lf 15301836900) (lf 68723570860061) (lf 68723570860061)) (lf 68725987057693) (lf 132506789224625)))) (node (node (node (node (lf 873787397950718084) (lf 8658034745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 3383707) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244527) (lf 52232909938719)) (node (node (lf 1543675923) (lf 141304358904033) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 14362402902) (lf 11879686315) (lf 11879686315)) (lf 581699) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 3359011) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 128653061865496) (lf 12550824083) (lf 12550824083)) (lf 1486246156383649858) (lf 9150666052579048063144)) (node (node (lf 53330676293661) (lf 3342673) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107875993) (lf 126456722931776) (lf 101717107875993) (lf 101717107875993)) (lf 188022327394326) (lf 132507192090855))) (node (node (node (lf 1237127) (lf 8658067549) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 12080021509) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405495) (lf 140202699612367)) (node (node (lf 10268876947) (lf 3227907) (lf 10268876947) (lf 10268876947)) (node (lf 3154468903) (lf 1106044) (lf 3154468903) (lf 3154468903)) (lf 15369576645) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3522863) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 131952670539816) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906611405) (lf 1071986469458690218)) (node (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (node (lf 9150449853405433495704) (lf 119861129461846) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 2040033) (lf 8855513644349823500462))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (lf 7084410014100092207262) (lf 15101321437)) (node (node (lf 47830836371475) (lf 3211535) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 13422960712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 62129454243881)) (node (node (lf 12684894365) (lf 3277117) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 12080611380) (lf 105015642742935) (lf 105015642742935)) (lf 16040845519) (lf 110016382146554406048989228)) (node (node (lf 99517145063587) (lf 3457387) (lf 99517145063587) (lf 99517145063587)) (node (lf 9224227824150620029098) (lf 139652607492186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 138003676356763) (lf 111225898279994892218925104))) (node (node (node (lf 1433735) (lf 70927023743073) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 1187975) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691389105) (lf 15504007331)) (node (node (lf 7896026205551422750854) (lf 3326231) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 16644186232) (lf 106114751766697) (lf 106114751766697)) (lf 12101532530700077006856) (lf 128108608659625)) (node (node (lf 10805829787) (lf 3162439) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136281) (lf 109963645616186) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353741) (lf 62129856929871)) (node (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (node (lf 95507501207548606221221916) (lf 136354877866086) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14832853197) (lf 9445818464107209818288)))) (node (node (node (node (lf 303109) (lf 141303956185273) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 3506559) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 69825364418591)) (node (node (lf 10134659219) (lf 141303956250817) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 15033491552) (lf 11879686309) (lf 11879686309)) (lf 124258103099587) (lf 1044961022799544484)) (node (node (lf 50031738740763) (lf 3227941) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557072917) (lf 139648178307096) (lf 3557072917) (lf 3557072917)) (lf 630853) (lf 9150666052578913616040)) (node (node (lf 106113677910173) (lf 3473751) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703129) (lf 12885917760) (lf 106115288703129) (lf 106115288703129)) (lf 14967038103) (lf 140203907735783))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 12482723845) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 9371954918371161194702)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 10201735192) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 1071984270166999238)) (node (node (lf 2214830107) (lf 3359031) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (lf 6376005711) (lf 1941613)) (node (node (lf 11476983971) (lf 3539297) (lf 11476983971) (lf 11476983971)) (node (lf 1414164371881812010) (lf 128657222615126) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 2039961) (lf 1974385))) (node (node (node (lf 1679517) (lf 1153061709118554302) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 15704563818) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588483047582) (lf 15101321377)) (node (node (lf 84023517546408279781031942) (lf 3326223) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446959) (lf 14630920282) (lf 62126769446959) (lf 62126769446959)) (lf 7896134315035445444742) (lf 66528037642341)) (node (node (lf 14832607389) (lf 3375425) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552431766) (lf 109963377180726) (lf 855785096552431766) (lf 855785096552431766)) (lf 62127843434569) (lf 130307900350669)) (node (node (lf 125906229436579) (lf 3309935) (lf 125906229436579) (lf 125906229436579)) (node (lf 9224227823600260169882) (lf 131956428636256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 137453719216282) (lf 141303419363561))) (node (node (node (lf 1695919) (lf 70926889590881) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 11275395112) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 1876069)) (node (node (lf 84626873552489231146975240) (lf 3473689) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7084346957107568115856) (lf 17046839422) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15638012103) (lf 136904835915977)) (node (node (lf 12819095707) (lf 3408201) (lf 12819095707) (lf 12819095707)) (node (lf 31339638497305) (lf 125356808634426) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609906933904) (lf 62129856897071)) (node (node (lf 56628540137507) (lf 3506553) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557187741) (lf 136355146301546) (lf 106115557187741) (lf 106115557187741)) (lf 1008927827197264028) (lf 2056371))))) (node (node (node (node (node (lf 1597573) (lf 991285) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 3391869) (lf 127004935774371) (lf 127004935774371)) (node (lf 864795044787683500) (lf 139654083887216) (lf 864795044787683500) (lf 864795044787683500)) (lf 53332690001999)) (node (node (lf 401425) (lf 70926621089889) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 12482723847) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 128108474425541)) (node (node (lf 10330428900450345582600) (lf 3359007) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550840499) (lf 105563317338136) (lf 12550840499) (lf 12550840499)) (lf 15638077641) (lf 136904835899593)) (node (node (lf 8191210140627843104918) (lf 3162443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719541) (lf 12483264570) (lf 106115288719541) (lf 106115288719541)) (lf 14832672917) (lf 69826438324303))) (node (node (node (lf 1613957) (lf 17114816731) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 1187845) (lf 57727112241161) (lf 57727112241161)) (lf 69823216705591) (lf 123710025195679)) (node (node (lf 801725406134829203) (lf 1157564758855778496) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906349229) (lf 15704342535) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 1612349146718330950)) (node (node (lf 102814874558611) (lf 3424553) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 109962437656616) (lf 103915996995733) (lf 103915996995733)) (lf 6241755205) (lf 7449960491)) (node (node (lf 8264866511433774596240) (lf 3440987) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288604825) (lf 125357748158536) (lf 106115288604825) (lf 106115288604825)) (lf 1761481) (lf 140203773485287))) (node (node (node (lf 237585) (lf 1720445434923302974) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 13422862408) (lf 128104984289417) (lf 128104984289417)) (lf 105015911309487) (lf 1843297)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 12214255633) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 1908841)) (node (node (lf 6241394717) (lf 3522871) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 119858847760436) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731143) (lf 68726792478821)) (node (node (lf 8338730055520019054755) (lf 3424615) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (lf 1794139) (lf 62129856716849))) (node (node (node (lf 647185) (lf 70927023841401) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 1015813) (lf 102815948431523) (lf 102815948431523)) (lf 96718788228421268288241712) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 3195157) (lf 118208171532435) (lf 118208171532435)) (node (lf 91880723694654925561987088) (lf 15435874321) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 66528037642313)) (node (node (lf 6375612447) (lf 3522881) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813337) (lf 126456051843126) (lf 31339772813337) (lf 31339772813337)) (lf 62128917192777) (lf 1080994218402152620)) (node (node (lf 6641602578041397330052) (lf 3457393) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311931) (lf 128658162139236) (lf 68723839311931) (lf 68723839311931)) (lf 53332555816989) (lf 132507057856689)))) (node (node (node (node (lf 1335443) (lf 1675407239156629556) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 3506557) (lf 127005338427555) (lf 127005338427555)) (lf 864795044384964764) (lf 69825498701855)) (node (node (lf 1450129) (lf 141304358969585) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 13422362631) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 125909316706469)) (node (node (lf 10805780629) (lf 3178785) (lf 10805780629) (lf 10805780629)) (node (lf 12282388643) (lf 123155503644696) (lf 12282388643) (lf 12282388643)) (lf 7181393999) (lf 136905372803241)) (node (node (lf 53330676293663) (lf 3178833) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288719529) (lf 119859653066816) (lf 106115288719529) (lf 106115288719529)) (lf 188022797295686) (lf 110621361578709332567638062))) (node (node (node (lf 319495) (lf 16846119099) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 10201636888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216672799) (lf 122610245099727)) (node (node (lf 10182836931262867980292) (lf 3187075) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288719399) (lf 16643981319) (lf 3288719399) (lf 3288719399)) (lf 15369543875) (lf 1612349146650951718)) (node (node (lf 120407194820755) (lf 3326251) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 125355600674856) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 131407411962027)) (node (node (lf 2885984291) (lf 3342687) (lf 2885984291) (lf 2885984291)) (node (lf 7084382990303170461848) (lf 136352864600136) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16711868617) (lf 140203773485231))) (node (node (node (lf 9887797121271134814212) (lf 141304358985967) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 15033171973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 106390194929471084095471648)) (node (node (lf 30238650343447) (lf 3260685) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 12885426193) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3473723) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 128654940913716) (lf 105015777091735) (lf 105015777091735)) (lf 16040730831) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 3359083) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (lf 1558297154291458074) (lf 111225344864161882050265136))) (node (node (node (lf 1433745) (lf 70927023808625) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 139271) (lf 129204361715875) (lf 129204361715875)) (lf 96718788228420168508112928) (lf 15369789603)) (node (node (lf 7895918115861830975622) (lf 3211543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 16107044881) (lf 106114751783081) (lf 106114751783081)) (lf 12101424440460528091144) (lf 132506789404901)) (node (node (lf 6375596055) (lf 3227973) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023607) (lf 12214829110) (lf 66524816023607) (lf 66524816023607)) (lf 132505178595529) (lf 1957999)) (node (node (lf 1368103) (lf 3277173) (lf 1368103) (lf 1368103)) (node (lf 68723839311925) (lf 139653278580836) (lf 68723839311925) (lf 68723839311925)) (lf 15101305051) (lf 9445818464107210014928)))) (node (node (node (node (lf 1089541) (lf 8121032761) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 3408255) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244511) (lf 69825364451407)) (node (node (lf 1812111379) (lf 141304358904001) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 130307497435301)) (node (node (lf 1269787) (lf 3391779) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 131951596797976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1486246157188972620) (lf 8855486620552901755048)) (node (node (lf 53330676293657) (lf 3359063) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297257) (lf 128655746220096) (lf 136901614297257) (lf 136901614297257)) (lf 1540282755446259734) (lf 140203907735787))) (node (node (node (lf 1368199) (lf 8658067517) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 12080685108) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 140202699612319)) (node (node (lf 99516339626131) (lf 3326211) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 17046683655) (lf 4228243499) (lf 4228243499)) (lf 15369609413) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 3178801) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 136350717116456) (lf 828761849185206420) (lf 828761849185206420)) (lf 1062970472298815684) (lf 1126030764565946538)) (node (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (node (lf 9150449853405299277976) (lf 123159664394326) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1843353) (lf 9372026984762365821102))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 58827026571307) (lf 15435874309) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751548590) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 3244303) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 14362001425) (lf 1450033) (lf 1450033)) (lf 127007486173379) (lf 66527500755017)) (node (node (lf 14832378013) (lf 3277119) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552530086) (lf 139650057355316) (lf 855785096552530086) (lf 855785096552530086)) (lf 1071978771065200838) (lf 132507057873125)) (node (node (lf 125905424130211) (lf 3309933) (lf 125905424130211) (lf 125905424130211)) (node (lf 9224227824150620029082) (lf 125359358771296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 137453853442267) (lf 132507192107241))) (node (node (node (lf 1695879) (lf 70927023743041) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 10200743943) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744825) (lf 15772442819)) (node (node (lf 1253401) (lf 3375385) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 1015825) (lf 132503030833321) (lf 132503030833321)) (lf 13490512069) (lf 136905372803303)) (node (node (lf 10805829783) (lf 3227975) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542185) (lf 117660227125306) (lf 35737953542185) (lf 35737953542185)) (lf 8265082710607389065360) (lf 62129856929839)) (node (node (lf 30239724216359) (lf 3424633) (lf 30239724216359) (lf 30239724216359)) (node (lf 95509714816837451367415836) (lf 15436054630) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 14832853149) (lf 9445818464106941382832)))) (node (node (node (node (lf 565253) (lf 17249018041) (lf 565253) (lf 565253)) (node (lf 31339370061863) (lf 3539327) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956087) (lf 105785658223678075989245982)) (node (node (lf 10403094675) (lf 141303956119745) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 1062975421309026468)) (node (node (lf 50031738707987) (lf 3162407) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 98967321215016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 761933) (lf 1925227)) (node (node (lf 123708011454623) (lf 3490135) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (lf 14430036119) (lf 132507192058063))) (node (node (node (lf 79790579942186610048679940) (lf 14020102025498287898684) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 12483338298) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372703) (lf 8265145767599913156766)) (node (node (lf 10537345173) (lf 3482023) (lf 10537345173) (lf 10537345173)) (node (lf 91277957943850287122169894) (lf 11274616849) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56629748359235) (lf 1071984270166999206)) (node (node (lf 1946378261) (lf 3408183) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 102266661453876) (lf 34638307581975) (lf 34638307581975)) (lf 647239) (lf 62129722712165)) (node (node (lf 12013854883) (lf 3375461) (lf 12013854883) (lf 12013854883)) (node (lf 1414164371881811994) (lf 131955757547606) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 16711950537) (lf 70926084202605))) (node (node (node (lf 1679533) (lf 1153061709118423230) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 16107044869) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 15101305041)) (node (node (lf 100615582834835) (lf 3358995) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 15033171985) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 3408193) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855784546461073558) (lf 117659958689846) (lf 855784546461073558) (lf 855784546461073558)) (lf 62128917192783) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 3342703) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (lf 137453853434010) (lf 132507192074449))) (node (node (node (lf 927837191354318982) (lf 70926889590849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 12080021511) (lf 1417261) (lf 1417261)) (lf 106115557105825) (lf 59930162274341)) (node (node (lf 10330320810210796666888) (lf 3490073) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855234388183685070992) (lf 92369177608216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027399365) (lf 136904835915945)) (node (node (lf 14966579355) (lf 3424585) (lf 14966579355) (lf 14966579355)) (node (lf 35737953443865) (lf 126456320278586) (lf 35737953443865) (lf 35737953443865)) (lf 8855446076609772716176) (lf 69826572574799)) (node (node (lf 56628540203047) (lf 3539321) (lf 56628540203047) (lf 56628540203047)) (node (lf 103916399665325) (lf 15704490090) (lf 103916399665325) (lf 103916399665325)) (lf 1826911) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p1544199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ae50a899698cb33a4325495785ca08ca218c06b086223644ed895698c7078c382869a94bf13143534a4f817604cc0534a498736330a51cc39b193528c618383f9066524a61cd82fb09050c7e18f8c6491bb01ac45c88dc863f29240698a39018e0c7c1b080fb1252293c51a837d1462318c4114a4f818e29240698a39063e03ec4948cfd148233dc4628a1319fe32dc2208a6b082233cc4358a66925324a4636493b8ace1942494c865196e318420889291482227c449889d149e29ac52f860919e6284c46289b10ca2159c49d4929859e0c1440d836101ee11841bf8a311252299a49dc5b9148924a65138a21002e202452985b903c6010c19b833304a61614061829f0d4201843b083009177270c50a897a863f031c52480d314720c7c4948a4118d628d467f839310461b1c6608a3d003e00644068a530b721c043788a4514be295c2b384c509ea25ec4be88c51176270c49d86ab03de31da635ca4901a628e4063831f125229041c988230d8e006400e8c9f18c233e4208844103de231453589c31a02299c518822f125623044c18c6b14ae1bdc37e8a5f148a21a463f49299252065c67f49298036006408388fd117e24a44c08cbb190131fe00f8019124624ac46288c11426260c423858d09e10c7e67f88651472207c18f81971482224c5338a6b101628d464f841119e6286445e899b19990c7e432801b0032041c47b88c514260c7c520889314ce29ac65a8cf2863f006400d810711f622f44b088f7118a284c63f8cb706b228d4186831f07c228f263fc865082211a46798a6b089631fa640cc811469344e09985de949316a45244d118f16210a687ccc511ed343609983dc9a171d840304d0993fe341e117892d918624b2357c7790d5d249e4fc8926937f211c64689be9a0b12d434c4d038882327a640cc81063d33f61b0801f00320de41bf8a3514623184106882314ae1b1c3888a4519fa131463acc75139534064118cb10d8e1c443878a57148a297c26287790d4d33fe2da8a4e99fb1b1c0f7820d0e22295c5228cfb898a1aaa67bc36112f633e451a837d146233dc4114cf9937e25ec491801f003a006463081ef10461b1c67b8a31045a31ac52b86fd0de21bdc5228a5314be13d43e4868298d7007c00c85b918d533de363801f003232c43888c6b14ad33d6262858e998310d46604cbf841a1afa65dc01f003a0064630838d03de208c3638cbf045e32ec5224c7f98fe28f2668c30d08963342679c609108d32d62088cb7196933c62a987f699df1ec442d4ced9086339664689b0863f007400d8019020e0c7c67288f899d70b3c03f4ce9917a26d2673c4bb0d4d32fe00e80190d8e1c4465f4ce5941224ea671cc25124533864fe88ff937623fa66fcc5d136133763c186ae99b7286445e89410681336649e8cd7942a257266ac8bd13ed334e4fb89f912c1334641483d6999f107c1a04ccd872611045358609144e288421e801708e6202c404858f146a294c25d830518c20cd419981dd03c6079405d80c3042e018400a8673199712b424e4cc98cda331e257849c998b2314509884699870bec2454cc1861a0d6265fc22f146132f64948467117e258a65dc4f1146213141068a56997330e43544cb7860a0e341ac4cb5901628d2659c8bf125132c637f83a9104532be0db8276995b1e7442e4a079412281a655c6690de21af2631c70918c532a64498ca7873e208a652c82908763072651c8711943180c4234c9f860a0e1c1ac4c9d8c66168a64dc2fb091932663b786be992f17bc2ed4c9587520bec1284c93860a0e241ad4c91991a25ea647c9f3191b28545094c8b8d4e31744f94c8993ee321e4fc89e4990b18c42d14c8393f62062640c3ef14cd31fe1f38a6698fb0c441878014924327c44904c7b8726208a63bcc61146a007400d8c77063d2526462894898f331cc4954c7787d2299a63ac4f118e723044c14c71933627e450c4c6f873e2274411497793e225da636ca351016299a635ca45098a13c2634c7831089319e30884c90b1d3196531880314cd318e4068a5298c30c141c6835a98bf1be43614c5d942a270a62dc4b70b0a0ce42028c5988060182130c2ad04c1315e4c38a0112d5315634e869b0a661d8c0304c4b8aa6312a629c7b30aa601fa628c2730e75313e39f8728989b081c37f86c0939f28544e74c4b85a601fa624c88f10b5311e33a8014987f19b461f4c458ee22f62621c22b1883270c50a8922987f19bc00a4c3d8cde200261dc943187327a44e44c3783fa07fc60ccc19000130d6227863b10c530ce0698342986307ec1a04c2f8ce2200246ac8d51197013c459c8b3119530b63b886a8915b22b40004c2b8cee1ce2614c6770cf20052613c001009e22b450088c8984b285449e4c23918a1314610c9c30d4d307e31a85d6983b0c1c1fc83d69837109c4224c1980d622c450188d4982f23540354c15942a27ca608c2070d810dee10686c086d30dec5cc8b5b182a0da41b9837506c22c945838805182e2e4a1bdc37b16d62fcc1b788190d8e304436b8699096a2eb21bdcc1506c20dbc1c0838306f62cf45908b03100a2d9460bc1e301820cda60ac8190d8e304436886e70d3212d45d4436986d20dbc5a04c1398222fac5fa86c9180530466088be50da22fa2608c6cb0dba2fca607c023013e053409a806d00c1) (q (ReplayFast.packedGroup 6 0x78c1244e3380da0144718c0a5026931f65158a7518f938be3348e2d860a2002715ca2b14ea35744004e2998722672713ce1712c538964c387289c4735bc5724e218ede1cc270fc3071c3b19ac70dc82d1001386637886be9b3b367440c4e1793d2279a70ac6d314bd384e2628e118ace13b2707c66b0e6138366e28de30b1d382e18588009c131c0c6824e078e021fe2702c66903c61bd434e4e03883221126facdf51bbf37546ef4e018ef213146ffcc81108537f6069836d1b2e107c6fdcda30685235e46b806a9b031dbc3ce8d809bf313142ca4df78dde1a626fac05100aa17f260ac4e90c95284e5098c15103137be410848a9bd713146f2c58f133a37864f489c90d4d37263768818987f1dbc3fa4c29832e222c32689f793ee2062462c9bb13711cbe02a805115f21cbc61485fc8e5f1cbc4148645118a20041e785de918b20a457c86451a2629d45158809187e2b92397c8290c8a015402888c50cae223c4488af910c617f46e487ff0e5e0f5a6e4c801060e3722397c1330e5e20026e7c4af188f1a6435a849c918b20a4322805500a601444628307079a103c44c85df0bf9231657c88c5185322446e848c59052191402a80510bfa195c44788631002344c397c07100de29d45158c4718521ed232bcdd115f119162f085ff1ba62b643228de1118a2bc46ea8af51bd62b246e7872f0cae215c5708cb71bde031c6cacd9513611cbe6f58ac91b9e0c146ea8af5071a37943228dd300e201bc036805300a216d42c1863f066a0cdc41385d3081620042258d7103760f7439782769be7202c57c4df18b7a2af26f7c64b0ace37b62dc8ad49bd7374c56c8de515a2375457a8de10bfe17842de85b5157a2b846f4c1971b2e379e6f1864c9bcb19146ea8af5118a2bc46f08dd315b217fc2f08cdf159216f42dc85b5157a2b545708cfb9b2e31962b38c651335337e449808f011a11041c9848a918b2be432288c5111e3742462cde115f219146e98ad90bfe17844628ad119f62b246ea8af51b9a024404788230fee16f42dc85b5072e1dbc3ce8abd15aa2b845608ae9032e131436d864d19be1a9a67dc5e11ba62b643228de1118a2b4457c85ff1ba233ec3ce8ae90b7a16e42da8abd15aa2b840698197098a19342cb8de398d626c267dcaf90122023c6e687f6918b2be4048808f011a378c5648dcf1bca122c246885907be1fdc3fa86c70e7a20fc50288c51386200c57a86f70e1e1c345748ac115aa07ec67d4de5873e37426f1caf9011e0234220848b072637426f0caf91ba2219457c8de3104616d457088811bc1378e57c85b515c22214568839f1b9137866e68af08c8b374c038806d0c8617bc3224ddf8b6a2bd26eec7cb1bb7284c6ecca1513c1375e18383d69bab200c57c4dd395f216a46e8c80315e9373e6e48af89b9b1c046e5c80915c937264058ac49b8f1dc43534dc5910e36c26e0cdc108d9370e208885c918323044dc4dc188221dbc42e4dbf81760ce26dec3b101820ed26ddcce9100122fe4e488bf12860d026dcc6f70fed22f64e388bd1432210a6dbc6f10f7136d60cb864c9b6707ec3544db18ace192a6d7ca191b5b27e44a04dab943236a64fc89c69b4f19c439848c19ace23044f54da580a628ac0dc81e69b47267c6d0c9bb128933a600780110cf5311e53a8a2b0ce6311a4fbcce913ed367e17282309b3b31ac4f94d9b871a2b226cccac91b2f034c2c94d95918a265c2c94d9385ca1f326c8c411196e2b226c7c091011e0154029886510861dac6c6c76f0fe5362e0dd88009b131dbc3534d87872e34fa6c2c773108532ee43c8cba9b070e8c4114d8194be2ba26bfc7fb1afb08443624d7b84221b02650c4191941259e50f84691187230c4b34d79898a35de3c186a69aeb18244214d73832e00f41bf81069ae320a442e4d6f90122be26b6c56711021f526b5c38d060a0cca6b4c5670f95359e44685670fa935963c186a89ac7034c6b0c4130685357e2f0849f0b113576184830b002924f649e8a1511ed356e2d48ad8990f321c47d4d598ede1af2458ca031161355e3ba88d49aab065446ac8d500d524be0698594917324bc28988b91319354e146828708dd354626285670f96353e4f08c21942a30826a6c78319f9352e0c7841d08d935261d182529a8f07bc35448c99192013a457c43b091122b645788ac9a8b1cf43a087f915e1350e220848a930f096c12f85cf0236047c288850b184d212643b8419109110265008986880f102402d84069a830e3c69fc20d04a134f6297852b0d3134ee3d0820f0d7d34e61c783569a6f216c42f84451895345626d8d149a6b04942ec4d338026136435e86c10f420852691cd231a662c9c3708ba69a671bac36f8b2e9a631e843fb4d2f80a60154048876b0ff134b65d986e517dd348e6918be89a572bc443a8afc9a5319a434e4d2786fa00f40834d258b522f12691cbad0dca2cd2367c6cf17521b9459846cf8d9a1b3c5934d219102302268fc7a30ade1fda68ec4d30d79346e3ce86bc9a3312ac34e4d1785ea094a4c0c9e9130134563cf86bc9a031cf434c4cff884e33ca67ec41f108933e61d2882298eb31d43534cf783de0d6a666c8c5132e163a661c797189131b66368a629977182465ac41f108d326e3048cf3190331c42c74c7f93f2266a63bcc41045d31b618f85bd1459) (ReplayFast.packedGroup 6 0xa4e4f48292901f27bc40742bf926a0afa483c933057d0a4e49882928367245c0d948e3922a06ca0b9c90d02e52386483817291bf24240b948db921605ca04dc8e101352366471809a91a3237c04d406b91b601aa467c8d900d5013e468804e919b233402748b7919e013a000c8b7000122d645a80009d931b445788a610d8e1b6459a81e30dae2eb425a869d0cda2ab43378015017616243ff833902ba1a84153853500c1314633c882d18a13a2e4358e8a98b7009c62d4dcf8ce6373a623c673188d34ce0068d32986f00bc61b4e5d807239726ddc0a51b7534de01c8d369cb3220472c4d4d90e6353266bc30f19ad395e1c88e569a7719d469d4c538072314a175c08705d50ba604382e8833302140cc419b810a066a057c01b015d074600e81d081bb00b406e40db805a036a100c02f0401080e0178202899b00c426644cb8062132a251c01f0945129600f84a48ad302242b44ec79056307a626c675189900fe00c803e8163006c058456d811215b22b5c0890ad530be4128c2e9cf30e7c5184e73873639ca727c0911c9d330e4128cc29a43221c690457d812215f2272c03909c9137601c84dc89c300e427044e38072138a26fc03909bd01160198044986b20a461a457f812215fa2bbc0910aed15ee048857a8af302442bc40c58046031217fc08f05fd0bf604782fc8607023c1814041806601020d4c08d0351010e019804284c30a0413041a7811a069a625c039189503b601a80ec81df00d407740f3806a03ca078c03501e1086601b8218842b00dc10a40f5806a03d2180c08f0601086e01b821a842f00dc10b4c2b905630aa25cc027097107b601281ec83d300940f441eb804a07aa0f3c02503cd39560468e789ca739547294ec5861a39b2761c19706f211a22a7c7f10a9e1fe2760c6710f521cc275fc6710d893af61b38c329d771e746b84eb999ca19424eac9e913a93ade0f784bb0d813ad61d48e7493a328244e84eb38296121a758c6091d293abe0bf83d69d5b1d643ad806091a7234c0354eab853609da754c62b10c13a9e314885e9d4b13cc27a849109493a8e15e82bb06813a8630788469d3f184c2c74e9d8cca1fe274dc7f10a5e1fda74cc49f09d9377643485671bba35d274bc2d704a5279e4f389e9136d3a560698367068a368c2cb497f940e2662459c9f912fe13ca458c8b100010b9e173804f116624e24b7c9f112dd3a4e15882af068125b6501896c9d231c444114e8f837e06f41ea4e8d89761af2745cd751d13376c3e64e8798e2365a742c29707a93a0e0f7834483fb07f43544e818f06210a73fc1ef04a139f631888629cf723dc0824e7982ea052c0d34e778e1e208a73ac7091045266e4fc899b0b2537663e589c39bb2270a739c1e3146139c650389e29a1712cc34c47678ec6342a3b2c76500be1d9a4baca0112e939be41587329cdb08341ab4e6b8dc2364a734cc1b108a37ee20c8b5a99af08441af445981a637ec497445788b201e422b499799ae265a733c61d108d39966ee8c1a9af719d46bd4e639b422112730c2e50832119a72fc1030202065c596803d1749397626e854b0aa61fca72dc18508b539662b387710da61d043e54e57887e03841ac4e55904e20bc5c44e5397aa20a45bc4e5197020f9c5cb4e4f8a5e15da726c36b1c97104c1a04e498e1e360a723c1fb117e1a9a675c03719d539163d28df5889a21726e6c17d0bbd372e38086a09b232ac403f4d8f829e1772469ca0111a536065e885b9174534be01180270b11271e431885b087622aa479c06b01b623644ed88f29373031c2ca494188960d7a397cdf515f217bc570872f15e22504432888515a220244058ae5158a1c0465349418e5e2bc46fa85ef15c22be47228d8f15d219142f085830b7a16e455e8ad51b9a131457c894115fa18244e3889d15a2065c32689b5137227e44dd899b143a165c4058cf3196a031c6c88ac4938f024404787f91c8e372a4a0caf90122023c037806d104e223c624885f0f2e208c3fc84111a5e1cf44a089f9141620fc40583df158a0e7c1c68455060e2004346833892830d844a089c71b021b6c560839718662b22723c6090eae2bb43c18c811ae938e60f786aa93930b943ea472f9b1e2ba42dc8ad50da639142628df50bde2b842b385bd157a160c57c88810c8a01bc036805300a217844e48e39103e1a9c3b787710ef22bb457e882b0e5e224c43184550816202c5628305066938e636984c51c721a9a4e4c9c3139228544f489b112f62674279859501f2194a71cc76f0ee21de45768afd1056216a6aeca2b14ea35726c7cd8f0ce237d4415864515f2202c5628801060e38e271fc82b0e61388e4178d99861a20026c7cd8f0cd2388a6c7caf91b1e1bc46e54d8f95f239146fa85e11b3221943308ae10b7a2af471f888f113a2bf45688609032e19344dc89bb143a202c4238d8f196a2b1420c8ac9159a20bc7174d999b3238fa4e0c9f9138138fe02a80530ed22be42c086991b9536664118df50122023c3fb879d15fa38fc722808f01221fdc3b78af90c1221ac42185bd1016286455e8ac513f20e344cd8d989bc3286447dc9f911f536866f08a1a930736844c14e459baa356c57a4e43905e344a720c9f912fd38fe2f78ae09c7b36b41a14e3b81760cd24a3c969128d38e671985de9c6f12ec06385a29c6b))) (q (ReplayFast.packedGroup 6 0x5fc2ee41998332233c4894fc384261b127e0c14d013e03127dfc3bf1f7b245c4af4f57807a13cc7ab84f49e2700c40158f13151d3eee11086ac9f731e0478e4fb7885610a460b4fb58ab613042794fb388323ec61f38faf832e11a27d6cac50012003400589a29f5719a46824a6f8a2a26340278a6f00013ea60b6816502093e9e00589689f4b002c4dd4fa3922e0efa7d0ca0f1f3f23143264f4b8bd63d2a7cec70118f524464888c1703323e6e2ad8650863f16a42de8b0a8037006c00c831f02053e663ff86be9f2f12d43504f958132164a7c9c1650c993e465a8877916993e3e5a7877316a13e36334869a9f1719a43358f8997b23e1e3c18bda9f0b2f743b98bda9f0706f413a4f81973e104c5b84f7f9efe08442d1862f1edd3dfe10884db1edd3df6041808704653dee24f869e9ef319c47374f5997263d64380877917313dde5f4877317cd3dd65cb8773173108a63e582290fa13dce3e687cb05b63bea134c67904d239ba7b8c3e1031e11a27b7c00d001200da7b6c7570e353dae335875f0d3d3da601e84f49ecf19a4377869a9ecb13642e24f638e9e15943e54f5d9eba0efa7b0c7950d793d7e3b98c1a9ebb243450f4f5b8de21c045ec877917b93d665c986f117293d5e24884cc9eab159c3b987ca9ea72b9c55188d49ea3065c0824f4f83f207d460c4f4d8bc63d2e2b0864a9e931a7434c82a503cd34f669e85769e8f0b942334f4581c60d627a1c233046206b41014f4192ea25aa79fc2e514453cf60fd8d649e772e2c1c98b5c9e732fec2b38baa9e6f1bc43808f270ace2fca79ac8c50c953cce4a689a7130e0ef2798c49f039234a2632cc650b1d3cbe63888429e5b230c50f4f2b8e021a6a794c2e506ee119a793c6f10e0e2ea2792c42706853c8e2a984dc9e4319a434c4f1f8a9615da78ec2db0fa53c6e215842911a93c663ff83589e2f1bdc4114f15818e0d62613c11f184d3c4e2b384f29e230224042865095bb2f5c5dc86011791254e56e800d0012002c4a94f0f85ca2852786c9470681389648a89cf1c493c2e0f782309e130c3c10b4f07833222dc48944cb806214fc265800112f1262e45a898a9e0b2d1c3008b449e073c0c7828bc70c262eda782c6030c122ed2781cbe3178a18045ea426584ca1cda780cbdf0bca2f4277fc6390c76003277ec41307ce119a77dc5650abe235277cc80313753bde061840506693bd606985969de73bcc590838516053bce1ba837315fd3bc60bf81369ddf0e1401e82329ddb2f8c2f28bd49dd705e40d34ee98ece018425b869e9dcf0b3416881c69dcb083c3624ee39d5a1cc2770c07d1dbf1cec51282749dbb154424e4edb962e2c4c72c8b089db3060c0794ed78a9a15f276ac55109c937ee5ed85e517992a266fd8a889da710642138b5a9bf7211c7668dfa9da33b345b58d8516d13b3e0bf813495132dcc65a8b588e8f2a245fd874717d12a16003882b0cd619145424ecd884e211a765c567007a13ca699c5550f72331e03c8642988b00940118336981f19e4320c309100118f6320807b0c792ae603b80730c852ad63ee87e50e612ac633b8800955b060c0774aa99b460d12552c6730d792a866228bda953b1b843748bea95330c2440081bb06652a5619a833b061207a2022c08b00892a465468b2106da2bfa546c37f06d62c0a544c7410e9a2f9a542c66b095e16243988a250bba1d746074a8197ae17945e44a7d961a034c5b04a4d83861cea322c6450bea293253cc9530bca276a53ac4ad14c128fe007830b147d29ce18b8035006e0d72534c039006e1b12530c731144a1db252ec69f144306dc5104a5996020e6459e4a4d8bee28940304a3f817628ce19b8335054607a2517c41306d6119a515cb5d061e0c444d24a298cd6331a512c73105361cea511c19706fe11ba510c29703cd2856209836b03f60d04504ccd908cd280e3398d32940321ac6ba401594c200524fcca4b140527c65218a0093df28ec4fc49e994d227c24edca5113dd26ee53289e8935b29b44ed49a994ba26ea4d2ca471359268e51b89a8933f28bc4d2498994b2268a4b8ca55133d25a6519898892b728fc4b84953949a25a203fca2b00fd252e515895a806728a44a94021804200ca014ca230051005e00b894a808b0084022404180420102021c021008500fe041802b007d01fe512807e801b003403f400b801601fa004c00900fd0056556801494072a5400a4a01951a00524fcca85002927c655a801493df2a7400a49e9956200524edcab9002926ee5548014935b2a4400a49a9950200524d2ca790029268e5528014933f2a8400a498994fa00524b8ca89002925a654c801492b729d400a495394e6005203ac075002901ce0398014807300e400a4037806e0052019c033002900a601480149297288400a407780ee005201ac0350029013e4ad804e8003256c00048f592b623d2035c9ad00d5233e4ed88ce916f276c45b493593b625c245ac9f1116924764f8891c91e327c447848e993e223a2463c9f1118d24ce50189889237280c48d48e79406239a48fca01123d23b650088ec91b327e446c41b3941206ca04dca09013524c650489a4922f28244a548e3942a238a470ca1511c1234650a88d0922b28544d142bf92d20afa0b9c96902e524364b48952920325a4480490b937626a2484c9bb133d) (q (ReplayFast.packedGroup 6 0x105c0b950198c2a164a688c0eb06bd186e30d8d1080ff085c168807e9f3f121c24187eb11453bc60bb848a99ef031c67b4e3d8c26164a697c0c708220d62622c613108d29b6300859294cb1bfc80c4a518bae292e2aa8730948f1eb431a886294870b14180405790c61f7442f40279c521652011c2cf042d001e8208dc6800b13148224003800a000c00390a714ca008c842402585a2085a011c057004e008c012838d066d28ee10b835e946f225c220885c80b30ae4157846680af001c002800320d231147788a3720f6290c51d80270046001c0028003004a0cdc19c83a3074a207c1ef8969133e016400a82e5148e1044209841f00ae256c5368a511052065c446885f08de34bc2ff8f9f12c9291e00380050006423483d8a43000e00140018ef1146e009c0118025066e0e8c4b48059002a0b941d2899f06720f7c6228a3b01a60d0c6d6896108ce220c4f44059800e000c002805914da27a40038003000a423452386092151291e83d8a4310da28ec20f8007000600147788a37004e008c0128337074a267c19c83df188a32d450c8a1f18fe230c234819714a216b46cb8a4a80b3009c01180251de228dc19b881f20f6290c51d8059000e00140018a470822104c4ad88291ae2391442f90630f2e09dc0bf83dc948f001c0018005211a001c00180051c7a26247788a37004e008c0128337074a267c1d18969188a41ec5218a3b215629442df8463148d42ae0038003000a38f44c48a3b1de228dc0138023004a0cdc1d1896903f631141d2899f01a60d1c6d690aa9c7b38f4854c5b514a138f651d8c45004e008c0128ef1146e0cdc2d48a4b000e000c00283a5133e034c40f90a91c7a42ae4b0833907be41ec521819708d222144f450a9a0f6290c51d8007000a000c20884131d76256a02bc003000e001451d907b1486104c4ad841f14da20a44488056988b3bc451b802706c23112853c007000a000c83350a585ca428e2b387d2a1430a1c23348c78df61afa01fc8c7007d01fe164873280af41ec5218a3b004e015c003800500061044209885f10ba256c315862d0c4a01fa84fc271089a0f7284ec363083a03641a1509b99a611a284cc61b0982163a82bc77310893e6e2ff885a8c0f181c7cd4ef180060014003905680ff3bc403f82cd07b9425e081893d068942560fd84c51d29424e61289b0a123085436247878f0e234a217c42f211f033c1a14955916e255283dc007000a000c83d89e8a11b16a44fc508b8926144a844c1ef1551421e4a38344a10b415c4d150839016268a7c9c60b1f25420606c859287eb22dc4aa83f4a0ff18dc2eb507d898a24ba83dc027004600944018a65101628dc1cf8336a0f320244f450778bae29e283ac361049141ce16382fe9ee3105c7b84ea188563a82838c6011b610516236814508cd0f2e1e582749bff186c6ff506f8c4a217a836c601209541ae6d68a19108d34be2f08d2e804f001c0028003004e41a64dd9067900627a2832c1810229418e3d287a300fd41866398964a0bf1af482ec6c10f42085282dc24f04a60b0c18040278b5216d4013505985ca28ba82bc80b13d141562628dc6a0a720344d15051882221743b78de4804f000c0028007004e27a252acdcd08a9009e69785e114a2292c0038005000616e42de8a47133e009c4048a54a09f10ec449885e804f1ff43ff8027000e001400180250d3a1a7c37887090d8e1c0440d873d131225a400a84c5007a22042b384f3130239044db89e51b621f2c2ff86090ede216c536504d8e9a00527f6cfed08d1412e4468db0a0931d7c3ae8060a08f030419a476b80ba016c3b550458b2a38a43555043898a1b6c01e86ab208322ec279446383f6034c26286db007a24bc4ce89a1196624044a38231020a118c1a3503f9fba13ca81ec4c70992306281dc12b0bb940e60698b1ca06f202c606503587ae0a641ee503387ce3c3a818c1e30d3540be17286e90fa540b61f9819108dd40ae414844b07a9128e28e84a2a053078c3af875d06660cdc0ac8060a04f2b84005800913b5409622980ee9ec319c47b05023871a0d5a2a2c03111961512810c9c30f993a9e44c8ea6a03f05ec076501d8ce619d44d445458a8a05c460b501b86860ae41a244bd897a165280cc20d072e093a7cec89d1f39316677b8c58a02f1a4c34a8536a02b1ff43ff8edea027002c0068034a0231e5435f4df7896e37da807c089010613d456946178c2e210a7f3c49f1fcd403617c87f49bff1dfc2608dfea0171b745975009820a401e48089a093af275c3aa50059b52297a801c98f0ad1400670b87ca9fff022404387d2885310a47fec78110893fee1bf8fb29ff3159c6d88f4b0ca217b47e84ff785c21f5215dc2b3057608c27fac37f032e11b27f9c1f50d513fc647380ae9fdf3f042c44faf88323eba7d5c6f31f55231e46388cc9fdb230c4de4feb9fba13b27bdc1c91ef53fa625e858e9fcf02a42c44fe58cd21c6a7f1c2b104613f862b38b269b431e2c2618da11a213f7e17087530f993bee0448efa9fbb31ac4bd4fdb81ca0d627ecc311061e27c27ebc91513613ca61f08f289fab10644234fd38ca23d347e8c18d11a9233e46785d69f9f0c444004fc78bce3f1a7e6c3e11d85051e2b38db1028e19427e5c30f1f9319e44004fc78236173a7e2c03d09e1244e7e085dc919f) (ReplayFast.packedGroup 6 0x2b440cb837f1016041c326822f1aa623aa293cdb919be2bc4568837f0a4d3e6e6b78ae5158222cc57486f12222333425d86bd0ede1b042d48ad90b722b546ef8ae100de014c02a86990d3a06d410a8fe715e21da46ee87a715f9333656088b315d235bc57286f10b522b646ef8ae10b722b542de8abd007a44446668af11b722bf43048f9b09e2127c34e81c91fce2b241b88ef5133a31fc6598a19045e280464cc1ef19313f9e8888d6f15ca1bc434c85bd157a01bc03680711f3a2b447f387d910460e348864fe786fe377c5708197222235bc57286f10d3a07242dc8ad5007a1cbc35f81ef045e162449580a911fe041a7cdcddf15c2182489b4ccd958222cc5748d6f15ca1bc42d48ad91bbe2b842dc8ad50b7a2af401e911100de01b403888810ace13cc4bd8e41191a27944e487cb15a21dbc65586bf09ba004400984af01de08547a48cb719be10446798afc916716a456c8ddf15c216e456a85bd157a00f42628ccd15e2159c4598f9a999b35bc57285b915aa16a456c84c50b7a2af4048808f0e023334568889d1f3a208c3fb8ac906c21dbc0fd80d30d5a366e84389cc999b35bc57287010b722b5426285bd157a00f43978ddf15c20244047819706fe333457e888f10461fdc3b786a7139623fc405915d1b362b12666cddf15c20dfc0cb84c5007a182466688f712f6041c7f384f09f37377c5708567110226d44f289c91ada1f2c56882db05c21dbc6ef8ae1110229c40408a271cb21de43bd8aed15fa3fe441288931f3545864128f9a8a4f377c5708567110200f40408a27032e0b944e489e513d627b44938e41118a230c11882331ed213cc329865108de11b481682b9051a149c2a2515f9bbe2b842dc8ad51bba356a8aec10501a6356a4aac1b703d10fde4aa83f6a21f023c046805300a2443c246515b840a0d5a8acc43b10b9455e888873099a30f7c66850f1904e216a475cddf15c2020451385eb0bda22dc47580ae9b73223c6dc4793a1e21e4a8aacddf15c2220457c5153888234e28a8c45f0905338e1a28ce3045d38e66d48e388cff1b9401e837f032e0b942b38651136a26dc4938e411c2e08cc7b4867f1acd0a46145829108dd453e07480a6a29b180c421514b860a408a8a4c1b503d11d463a888c8a28f251c667499b93362862882c82f2209451643c86031969450e4d88650a28318246198da31de944fe8028a1894eb12bc53a42e385ba0b8a784c3591e120d7289ec44110bd36e6048808f0f3a36e289dc6f1104544e62629137999a25ea89ac0c7196d1876068861d0b2544ce1c78e6ca26304cc897c82f0bb544b63758957807a0dfc4ab512b905a1cc2680c49f1a0138ce88885db10020c1c719512987e2119a893c3070671449620f8c3286f71bd41bd449b8936137a272c49b09c944861af823f06b1444657c91111ba1447605a85c4a22337b48908af122222b846b78ae50cd22ba43358aed15f21b4c72c89e51b5241546ad51119ade2b943348ae90cd62bb48908af10ee21b4c038872f0ff601bc03685ad15b244742628de50cb622442eb911115f944866b78ae50cd219ac38091210d162be4337866d12961cbc037806d00e24434891c0bb0b114486048808f00de01c43f987f9111e1eea88fcc391436280288ec72f012202342d6866715b217fc6f5511b8da635a288cc1330bb9445e24c84b8915f023c04688aea22b1b4c6f551138932431a888c61312a5443e245843b081944364058fac885b10b43c0884aa21731ac84c4caf8822211a0a9c435070e016c884814d02a630741e98483105a0b046578332a2130e1c19a51078e1e0e5c4115105860e0f52854c8252151440e4378842a2032d645c48f3d170143fe1ad802306b143f62098a2f1f7b3ef41de50fb905a09cc39c50f3866e0ccc0ac90f2a1f30c1c19990f787fe100403050f5861219bc19b83330d361a740ac853321e70a9c03050f191ba277a877c313062a27ba7fec2b11ff943b629a815d00c143ae1839046a1d3175c2ec882f02ea052c09a50e785861fca872c6fb21c7082c35f50e1888a217a86fc7b30886217286ec8931961436e564800b001200344f750d98cda19bc4f74873a1ae2e744398c0ca1af219c43f8b9e93b32e745c38e4b16dd007e18483072029007600f801d0d051d5602789d90ea9435655e800b001a00244cf50d386c60d02868cb4316a22d1436984c51bca433e3b88b4ea19b217c556835ea19731641a0834303f6034c58950c9963e2d3459e8b5116822cfc5a48a1585ca223450a4c5998622eea171c2e311a9000e0018c58a027000c809504980064122814c00320513dbe0018f6e9eff000c7bf4ee980063ba203ac00300e92ae60018ab89dc7000c771464580061912039c00300e500d6001803494e7000c5394077800601da01bc003006d00e6001803894d3000c534476780061d9a756c0031d5931560018c5480c3000c03050c78a6612e2862c61310850f2e14c83caa187053c09a50c1852e09d285bc003216d42fe3fe8334a17b054c24450bb82ae069a71ac39b1c6942e61b0833aa16f1dbc3bc8a69131142d619a8339074607a2859c5671cc942c64028970a15f18243254ec5871e10d476250ad871e0d72855c0d3020142a63d3885ca14f05ec077508d8c26361283dc6010b1d418e26f85a2a033034480c4173823a)))) (q (q (ReplayFast.packedGroup 6 0x19162e8864495f31b4c82a4af58f424392523c82b148d2bc6416909e95db19d47724ae990523912572c67921f52b864158ec095b31e9c75f44a38926128a568c30d20552b361648f8295931a2c88943cb83860f2a562c1b721812b06051901e957b19c480e4a2780a2002c004800d1311252e028800b001200344f848b39a3a0242457c0a3214d02460288009001a002c534408f966e08345fa408b80a233aa040c00b1edd01be24f86a080db12d42c44055870e11041ab405195f237446f68d6f15ca377c57091110122023c0288ad100aa3f9c57c8dd515ea1c04513869b0fe6223c0e4876f15fa02040368ac91be62b14045838d060a2b04037819706fe00f40388a191402356a038c8fb124e041467b822e80df37546f88af480db2be4037806d00e244340288ad11baa2bd40458ac106d622bc50c88fb1bbe2b842de8abd032e00f48ae48af95f2375457a80551fce289c4478afd011e02446b78ae50e021fcc3b78ddf15c201445688885222201bc03680711c06210c4228acd0c06107c4a98e23159102066ea8af515f2202c562808b15821b6c5748dd515ea35bc57280551fce4444380869b03ba022c57c8a27111e2bf40288ad10102139c0378071095e16a426e88b3042a1b0232bc4c509da30844bd45298626200202acaf115f214a46b78ae5010212bc57e84e700aa1dbc3bc8ae91ba235bc57280711aa632aa02ac52915fa2bc457c805500a2377c5708ad1111a159c4018af50cae210c50e88391e69195e66f8afc8a5335bc5728081095e2be42948aed00e22094888806f00da38ac88645299f362bc2046c18f1aa901467f386571ade2b94048808f00a21c0444e87f880a32bc40288f9b15d9014e6488f6880a322bc038806f00a21ee457e8ae915e21de46ef8ae10ace34ac03691571056254c57c860310862874462891080a3139c64488af1ade2b9432b911100de014c378869b0a52003c0288e1d011a09d43b78734811b023457c45299ade2b94378894b0b5214a2046cddf15c22bc42b388af1a562bf432b911100de01b403888011056254c2f285a915b2280467290ae80a3023c046806f00da014c0288d5d18fa06e40f3894b07520c542069150991335bc57284af0101289e6b78ae50122023c70348af9ade2b9432b91110122023c4498a27002622bc400882515f22bb402a873d191122be44987fd115e3f9c4498d6f15ca4444048808f0e722be4576805519131d047038af0915f01bc0298275079622ba513c6571ade2b944498eb50102289c6448da51a8a20848874d459ade2b948888fe70d35322632b8893222202440478c891002209457c8aed1a8a0152644c6571ade2b94888870115e22be402a874115da29c64128800944f224c6b78ae5073e357441185850d2a0cda488c6030bca192a397cc8910311ab601e837f046514a68888071002606d426e86c0810302046b78ae522223f9c34c40819ade2b943638dd315b2375457a872f0e021c243788af115822ba4262808115fa14a4356858f098a377c5708567133a2604279803d1be11ab66ef8ae100de01b403885ff0c02254c4138e328a53375457a8dd315b235bc5729111226e1b1c6b78ae50e022bc43848ac10de22ba40408afd098a44443498a210a52317482a8aed104a362439945299bbe2b846b78ae50de22ba426286c70e022bc43848ac101022bf4038806f00da369434991551442444429489cb1212163c3008953104e2002294cddf15c213142b3897b09e627840408afd2222415457688250e661dbc7dd87d2810313146ef8ae10ace29c40408a2710ea18243bc8c21136227844bd81470ca21f4c3e584f309da0b6c17282e10a5200f411088cb0d5a244461c81651436212a7cdcf9b0e822be28b1c6091b09457e2cb8c7119e5038e18280e307160d6a89bc69f1fcf1cf47cd4fb38c1a1dfc8814f9b80aa2be27aac70118dd37863758f549b730f9c82c4d7b895e162202ac80315ea0154038806f00da4434045cd6f15ca1c24047808b199935261d08336982313746084ccd83c6352256ac39b066523ae414880080ab3744560805511d62ba43638d6f15ca16e456a86eb15e236e457e8ccd15923e7456888b39bbe2b8443585b915824444037806d00e216f42d48abd15b20dfc0cb86091af608446f08c7d09ba1af43b788011086287450f88c5118619347d988b29bc32b046b78ae50b722b5455e803d15b21cbc6ef8ae1222201b400884af01de3d242c48cb7015210440838de119e535ee2d485bd1ade2b942dc911100da01c436084dd0022004c25780ef18c23d22666c0550d8e2b044758ae91ade2b942dc8ad50dd62bc46dc8afd067a337c888806f00e233343b78cab0d7e08540098d538b52137266fcddf15c218246ad4ccd958201544758ae90b722b543758af11b722bf46ef8ae110d6210c50c8c7f0b7a16a455e8d9715b123ae36c86db1bda2bd202ac0551ba122ce2f28acd105e254a293c1bf042901565608d6f15ca377c570911100de014c02a85bd157a16a456c88b315d21bc466684bb0d821af43b78f9b095e149c5648215037e06d4400869b0e561da46dc8afd0c123a1c50045279ade2b9437891110d7a1dbc36081ef1bbe2b842dc8ad50b7a2af401e8d7b1296024c2938afd10d6457c3048a0115e2286450e8a1f1f3a23ec49388c51186) (q (ReplayFast.packedGroup 6 0x365a919c7990f363912918c7f50fde0b0414a870505f9435e86b8b9b10da302a253c4a70939472603091c323913e0e0ea8f82a4571e9c915522f90020c241858038a3b71ffc19b40ed8cd203b48ed800f0d7a1b1437a8214a45b127c7024d019c2e26043e58d0109d925660ef833a807f06540cb803e886701ac4ac8432a45720944314f9b9f3611b2914c6c50d8619a438e52278cd21bd435f4c278236309a7a3c88907023d1a912c6750ce627ba1dbc0df076d488e229862d10c5488659c921f963630147658be0a43b20344b8521b806e0d7a90cc30f00e5485e228845300193bfe00684d51dfd485622980e106b9231e3ce88c6a427136401c520b87de11a2903d20724150dee334837aa4230e3c8e3520f90f6301a906c2c50fe9482e0c2855505a64826004800d1359481e2aa818505a6002a146c28d05be08ca902c0e90b45480e17a8278a40310fc0458305070e10f4722835aa3ff1eac3d48e44a3fb1e7c3d08e44a3f71fdc3f782a105f947e66598981046213cc16b85590fed47de3ce889710c147d618283891cd9136e26c84db001200e28f9c00d0012002c4fc51f1860a0e248e34ea9842602043d88ea89f5f1d047d751ef812a03728f6c64d1fae173a8f5c405034d39f64138e7c99a71ba466991b286030944127829d060147a641287ad10c5388e18283891c45479e33a8673006933861c2803d103233840814d09870a00f46848818a3cb0a7417f51e38a9613728f0c2fd1cb9477e0ee8336a3bb084c2288356a3b71ec43d98e44a3b305742c451d79156216a8eac1e521e61a7a77fceff0b45334e6698818a3a7112c4148862a3a306fc0dc824ca39f0c2c18489aca39b1ff42ee85d702fe190a3c4c2c305fd1e1e3c48786a397111442e4d558f0635528e4c0bd0669471e106835aa38b1fac3f282a8a38710142018060a38314cc03051bf99f2170c38b51bd87120c1487951bba3762c1c1b78b02a3770e0c1ba8b5aa3730a6413c51b788a2084c82a87fd06ad46d65dc8809178546ce44691b2917b1e0c45e8d64a3670b947fa51b183aa0cca8d7cb45235b202c5e151ab90122ee2791c6bf1e461b028d4c80b168909be137800aa34f18fc43151a5870e3bda8d1c07d1dce1b1435f86f309b946863d9885ca33f0844102871aa33b0ff41fd8060a143142c46a4dbd866636f419c428d851a42828cdc36b03e6333a8ccc80316a9465e404880b169543b642e885f059a1554004405180a243b2879c05121e543e602890f8a1eb014487a504980a24122814c05120513dfe0288f7e9dd30144774400b80a2002a004c05100110036028800c9dff014477f476780a21d9a756c0511d5934de0288d3698b7014462d4c5380a2314a62ac05118a901060288040808701440214c4b80a2312a030c05100c146565e98c451819464e02880810012003400580390d85464602885f70bea01828c7c60119e946361c1881880070e2c0608002a3170a8c0f651898cda19bc4dd5187854a0ce27d2c051001a3e928c2c5510aaa35fa6c8c0510c6a18dc6c8518390ba37441af51818a6614d42c4517f80a2078c818869d0a6643ca8becc07083e2e628bdcb6303f62f628bcc41f0685398e3bc86d31cc543de02890f6800701448238337000645de151917582ba102a8b9c2a7054a0cea8b8c6730cea25a28b7c0510dfa14242e180409f4f01440068fa69ba701441ad86c11ba61afa642c5df190a175c8b6c1511dc145ae8b5887b10fa2f728b5cbdf1102300a8b4c87b10fe2e62757c1851d5d459e20f8427173a39e45c3455b8986156c27951658ffe1b04552916385a208527f5cfeb0b2943ae2c485b30971352e02885f90bf60182370c88d05ca3fd458d83a50dc2119c1ef8af71566299c0fd8d4b21d62e1a6a5c88d1a96119c0a2834107c6250c70b8c390d561aa42a3877d1df6305c3ea874f119545766d586a8a2af17d42ee5155883e212a8a8c7390e620b3413a513780a2002c004800d12b5449639891250e6d3b8e02887971dc61cdc42e91258cf24456165827490e721cc6045113939624243048cf4a2231824700510f83f61b6c35550fb898a2be4872ce290b2d433e37f86be8403087c1578200a19303a41af50c183ae3b9a853c07900fa137484fc01101dd41563d988629dc305ec770503d8e822d3a817c6ef0d7d40ae37986bea03f04ac1ed501d8f062d3a809cce519e53fee22984511f593f9e3d1885a9f7711142218fac81cf039c0394fb1884e0d227d7ce170f9934e61048d389f37063c77d4f83840e093a7b7c2130d7d3d4e1c983569e9f2d0459f83e721913cd60c084549ddf177c2eb815102693b965c1874d16f93b8605181349d832d0459e8b01167e3afe1b684131a3939160288009202538ce5a890cf169938ae0f782d70495388e10483569c0f11446f84df78c7237ce3d6885a9be31ebc42e4ded85a61ed26efc0510016003400489e89bab0b141284dd38302312a6e8c2d1010301440404db980a218ec77f800b0012436c01b803506bd36961b691249adf21d48b1446386d6118a6aec0312079356e0178f4e9aab1b5c6f54d538ee244526a2c8791ff534ae43c8fae9a3b22147d84199810a066253ac49914e933ae52b8f5298530e0c6144cdf910636e2648c7611bed3226444902e899712542654c7d8aaa3b8257ec6ed1ddd) (ReplayFast.packedGroup 6 0x16f497c92eca4bf497c5cc888517b94be6942880925632e9c5b28be717ca2ee49738b10a50701d405292f91b76140c2de88210dfe28cc97d928325fa497c95852fd96a2220c5a052fba5c62d445a58b43163e2d245a0867f16014be605292631c1636ec35985030b8a48a425c926507420cd2280c5010a5615da97bc8270bad42c631190b0a5eb07ac15450918dfe4242979c009002942c6006800921623e92978c1fb185921c64388bdca41f301c5f188871815480e9078c0b10d2300a04fc09f24054bae6028b9d111a2f82935d26b181a301443a8be0a5b31ff409a8ee1013e324c0f48338a4cb017402f840a83a7074c962800b24ca4bac337869525b14bae93281d3258a002c41785dd078e04ac18982c505960b4c94e92eb24d94bbe6068c0510ee2e72975d26900264bac97791b10e2e12c403081d905514bbe38687f50a5612e2975c81d15314b06401928aa4cb074c962800b058a0b2c169808b002649943378695096a39bc0e392c306120c3c2ee85d72582053c0a585ff25a62bb497587010e1216f440d88210b5216d424692cb25db2ec45ff8bf71786301458d92e716dd4bae045800b059619bc0e392e986124662907c867241d4b9e06990faa5bf202c5a952658a06499296dc2e517254b0e3fd92c2a4cb4b7c0e992db00f2004c00784b900ba04d42ee85d90ff64b0493292e58b5216d432152e3901a202c5f652e19e5a3512932d2650e314b7e16992df09f22bb296fc1d305a601e4009800f0972017409a85d915da4b4e2cd84dc8e8f1d1c9698bec937f26fc3418b7d17d22d945f38bd7174e1dcc85952dd9012303296dc82700f2004c00785dd026a017428184b8a5b30c4c167826d038d4b5e226844f00154b564349266a5a72ffc39f8c04a5734ae45fb52d1965e2f945f38b6518d236ac79e52cf908e211493c877924f54b3616982cb0e654b2e4058f4ea5931ff42eb52c791421fd2960d2c1258b06140be85d8a583002c04592c105964b0e3fe81c6a583003c09a85dca57b114c228800a83a7140c0e952b5861e4a9c06181d900c1480e0a6813483a701ec0e9807d2566117c187845b256a19bc34a84b7254e4614901862f0c46155471f919925771c0495f5203a48201ec03e845f0cde461422d92bd2576480c2da92bfa4ee202c5a68b4516922d5c5a88b4322264ab2901c30f0e36467c901838f06b6042402152bd80f601f422f866f230a116c2d58043257616a4901c30f0e36467c1c781c72406092295dc7012331496e405925a9b174a346058d8b181946668cc880b100e302295ccc8d18d146668cc8b52a30b0c3c03e807b001e2b841088801038e461413c805b026a176295ac07b03a601f4959845f061e116c009800f082212e402e805f0a5604d42ee85d90ff620ac2ff862f0c4615548c28279256a4ae493b8717232e08140ea81c6a57311dc44e87f508e2161419a926ca56f2d244358b56a56b1b1c949928d108e4a6450c8da9100a4a7a959c827183d4ac64068be8a55f270c72c52ad969a2d145a78af916854aae36281bf10014aa64018c04a3af11048eb52a7a3864a961c383329b1721f45f14d799006302a0e9c82f062630f441781d30626004c94e870d0972017c2958c1f1b1635e27c4cf89254736a4404929ea5434a1c6064d79905e175c31785550bfe2b942ee83c7062635e473c926da32e4a0a7c4ca19108e21344358f889af31bdc387870d00fa104436382fd0fea219440e833324da211c50c8da9232e2ec45e18bff1af22fda94fcbe717722f946bc8ba6a53b4a64928c80324a111de23b84750fe94a3694d928d18114a6e433887117c1435e1ce904690e7435c439529997d62024604529797ce1e0c5f2529597622f0c6aa8bfea527302c948c80318194a3e4038b54a51b21ac5ef528b90122faa92ac2fd114e1fd20e9c313105e30f4417831303a649a42ee83c724aa494c317862315ca140c38b9277232e46c61d191b0a4ef2ec493b8c04a5130e8c199528790122fba942c80917d14a0e5f69281901a2d5293fcc0d24fb2f0c3048be0a4c349845dc527b97b218245dd5279980e2efc3048bdca4ef30345e18bff17c22fdc8898af8a4eb2efc6038bf317f649bc939c7831bc949c65878edb162949be5f984c5175949b65f7880d16ad49ae9358c0710d62f72935c86911022f8a933cc0710da2e620e9c313105e30f40e94715978218245ef41d3905e17741e3812b07a20c4c93384b100c2495c18992690e2a074c154824521f2465a934c6751001499e389871d0cea081c0e3926583aa498e8cb9256a4c318245eb525f910622045c8525d96ba2dac5b48b671cb22d8a92dc80316a549668b58c051812221c5f05257a4a2302292ac63524a720bc2eb5251900a2fb285bd0b70ef21dcc55e8988a49f200c7d24fc1860e3f02926c8031bbd492e00692499bbe491e4048970a48b0c1c41787330eb23ab480fd0f7203d44ce0bd80a301e9346e4138c0d10562ffc6028773176221bc68d8a1919aa1b9c43787fd0ff62064402880706c22fb45aa86f522fd346e4178b87104e30343fe88451836380c2088b6f22662e7239bc7fb0dee346a39ac7370ff61cd2921c80b16ad490641585d6a47f108c2128c16a47b078c1cd833aa4770634326816f020948e60fc87850d5148260059208a46f10f424552359332))) (q (q (ReplayFast.packedGroup 6 0x11dc1a781d30d8e4c842549079a0f225c2990d2c508ee17fc415841108be17743b78555240e0f440068739134a4c5c3388a27109a28646d48a5f263f16a48f9531d886e44941a7885908bd4c6e21b834f05a6117a98cc80b16a14496920834e88bf20ac39a83d10bb910de21b84af03a64b141a7882b0d0e4b3434a84b7248231f400489e9224a116c22f92a722194c5e0049068a24b4b141a7882b086e1a1c96681d3093e12bc25a924118fa44dc00489a5007200a40198017011617fc20886c710ae2164318862515b239bc4fc8501204e289c12a8275098a09fc14a87f5002a22042b384ed12fa25ec4c0891718d630844db83c30b2e1dec3be8f4b028e05a446a4db78e0236da21bc437069e4b1441585d7262e004400485550a06449298bc1d3069e4b14281882b0bba04d402e805b222e4542892d125097110de1a7882b086d449602f9124886f0b4c1329124869f10dc1a7882f0d0e17741e78800a62b4bc4986cdab18d1408617288830ee21d048104477905e44621a7c34f258a10dc34a81d308ee12bc25a84b7261a4c5c22f807526221bc498a53178de24a9c98ac5b50b524aea986c437096e12bc23b834f258a1a540e9930d08be01d48cc9311a38636fe1858dbea61b10dc25b834f0d2a4c0e8cc92a7860a4a9a63acbfd175e2fd459b8bc116321e0c262803d18e948465d58b3317e22ef49088b14a5b32ffc5b78bf71e7a2ce296ad243181944065bf910116454ae63db80909f1f480c6068c0910de3012761cf8f16ad11de21b8827096a12dc2ee92c5013e0d3c2218441104e10dc34a868703a6175c400863510b2189405280910a020c5c8e1833b247a11dc1cf871a98b32d7c62c8b28983f2f745ec8bdb16c64bc45964457a3860ce21a7cec3258a307c22d807d03a60b1416582cf05a6115c21b86950d0e12bc25a84b700ea4a0c969831110021754053834f0b3a037c362864300864b6412485b50e354a0e05d80b9080e0aa40305267a4ce4b544418b9ea4af2efc9378598a49713147315221816e029a908c4c51f893b0e9628c1f08b601f40e982c505960b3c1698457086e1a5434384110d8e175c2ec87fd095e12d425b930300ea21cc051812906b601841b082a9080e324c1c58ec309f21b148588819100627cc5ff92b9181942c66058bfd175e2f045fa8c69098a36ac6bb401b803628b2761c873093e1b1c2d285a325f612ec761881913f626044019043a4422ec2761cb9b175e2f7c59b8c03163200f48d9906109e1346e6008741180d307e96284370d0e074c2088827095e177408b809f25ee18d43128801014a04d403a89f113d2008401a895b13b6052c22a83e7110a38b41a583bf1ff6045448b90d512be3b0a317cddf10063642238c3e1077d117603e8454886f074c9628471105e177409983cf0bae117421b843b0c5d1176238882f03a6177409985d7079e4b1468d8c1f08ba01d424c88009f1307ec8214c1f905e113460f924a9a3720bc223844b0c5f18bc311924a8c5f4a7440084990b522ae2238d2c503a64a0c92b84710c5e117c68d930d258a18bc22f807d0c8616a494e462fa58a10f4908862f0b6a42c2317d2110bfe4b14208849f0d8e18bc2818585253a0e4c98886ff24ee3e249435311a4d61d1c95088471432286c4e08e17262207249369313860a0cda988c68326132e9c5f38b2f17ae37845f45211a58a4c242da85a50a0616dc38e85d70bb21ff498092110e254c26962931126124a741c985030b0a1c5c93b85d70bb21ff4981823b066e465a984c50326114c4621e92c5253a1bf42eb85d90ffa4c0c04086b90d6e155c295857ea61f4b7c604501da03a2d32238c471261b16d494e52e1870e28ca238d25725064b14238845f00fa0b4c16285010fea227494e4471a4ae4a0c96281d325c2161431786430aaa153423b929d0e1e22743fa82f908e24c2e54a926ca27f1e0c89f884c8c5f10f431785a9260f0024927d24f1bbd4b86962929d0e1e1bdc01185d70bb21ff49815257a5064b140e9845b08ae0b4c1678d1b25c24c1c31085b500fa13e492b930b0a061c4a985c6c50ff619cc8cb85dd00ea028c8f885030e3913e627c9304a60f01f432193070b4e4c262d48712a60f16a492b85030b36167491491f1232d4b86962928308b6346c16282d300fa4bec96cc6590cb61fd2963d2e11fa9346e94181d3082201f403c82d3059e0b142eb85d90ff61ff428192c725b2346c2da85a50e264c143624d1b8bb2175c28187fb0d8e49ac68d85a90b7a206c4108e55091a053c09a801109ba1b1493b9287259e4b069518a189a37140c389871d2582346c60452d98a06115c98192d8a60b125c26e53038b5216f4410835b2603028c07752d98e261c7436284970072028c8f89198a58f01e404f85030ffa1fec16282cf05a601f496c93010b6a4b1c450852b0cca12e40088497026a1b140a7871914724662980c5010fea11dc40d8473066a466296cc2c5059e0b4c03e928303a6115c97d85b525b2466297fcbff0f062fda96cc0790b6e16942da85030ff64b64008849701de1b146498718a5b301e404f807521d604a402f926525b14bee28087f51036229a941c1d3104e17740be92f70bfe18d442c88570c4a18c40458501250600340049248a50705f404f82c508a2110c3fa9283092e12a424c86c50e26) (ReplayFast.packedGroup 6 0x1bbc12393d500f635fc38184df193a1a1c34a8d11119e1ff43dd91b90bb2189c2809255114e1fd414f9210a37301e410c812f00e6071c8dc92119b7a46627c0cf811711344625b869526061bbc6bf81d3119e1ff41af835906c207bc381849f0d8e21cc90892931a2242c65c285792161344640c89fb13e630e46468d1126ed484637787050e0621cc36385b7252631d440c89fb130230e49088d119aca22964018bf68c6722849eb457988322e6a1b4d3d500f635fc123929d0d2a1a1c0e986c7096e12d446785790ffa18cc37a84df2716327468888a527ae3e3c93b836925264dbc9a543699432286c66a8e1706d249745c29391216135fe0c193da8c674a7431986951afd4f864018d7d17c22f0c9c389f30c1233126bfc8cf0ffa344662d91988c674a740e9824727aa12d438d807b119e12dc2bc80790f6e1a5434386c7114a0c0c9eb8d111afe18cc2ec8d35025e05ec03080730b461ae42c2939b233149f620f8b729aff35fc9ef9293100649f29efc715181535fe7c792931512286450f8cd5118635f45c28b371812300c5cd8cdf16d935f6401881916720dcc5b74d118ffa01ec6be84dd0d7234426bec7fd00f235f46bf827d025e039494180a6a7bb2e149c490b0a7b705ec2ec53d78c4e4f5c2ec53a9a752210a9ecc8cf0ffa176469a812f02ea01840398489052a071a9c9cd85170548c69188e6ea6974e4c7018b8726962dea9ebc1750ccd4f56415929d0d0e20049e193d49f3f16ac72a42459f3e091424453d5a33220ac607906894a320ac5284a4b9056292a9e9c30507120cca9e8c14f1c614f3e03a924ea79b12d494e53cb861e0c4484153c99ba20d729e3c8270bb94f165ec8a5f17494eae5dd8d97162541fe58b8b6b24de24ba145c7d305161f2a123c247104e41fa123c8272756091a77cc3ef16e5091e77c82471d8e4a7425a84b7104e1a1c0e98801278a22ac9e388531c7d4f1e76388270bb6218c915809f014a37443d7871b0016391499c90ad062d4f16413885f10ba1ebc3174c8b898a322a9e1c30b2331091e94e84b5104e074c2ee8ef9048d4ba62e28d4923313ace0a78eb2848f027c41386871002175c71880a50c6218d402d814f0296171427c92e9278644cc9e2871b074e04541238482a78b1bd49da907310a612229e1ce2d061e0e4453952e98c6a209c455885d27861ed49748074a78718d43d9862e9df34a7425a88270bba1a1c0e992f70c623be42e2534d9872443a77cc705008a027c4008e31014a053c0a5934d226604549e183b11df20c244f453c3912e12243f0885c9df30ec41848ef8a7830efc1e084130846109412f8a41151630629dfcb7716be2e342098c58a77b2d7467a8b66a77721f46ef50bd82b242f29dccf1115bd4ede5c28b3717ea300c5cd903316d94b6e96d8b2ea76b02445768a68a767027401a53b187360cda9d7c731059a1ce29d6cb7d18362d929d5c6250bad4ea69d4877916d63b345c153a996fe3b345b35219862248629d3c7b304161b129d2c1df06654e8e4048b64a7430bbc242539f90162d229ced38b0ffa0e241ab823b040a00dc04e9340a7371ff43fd81d9038e4e6614c83389aff1fec6bf8a68a72f20345a9539596e6107c5ac426f8cf209bc7374269824a04bc1348060876f0d7c1ab83b700694e4e5cf8b8d1aea2e420bfc5d702fe17729c8c413173509a61348072a71f2f0c5fb8cf517614dde5de8bdb26ee33ca0bfc17f013d4e3677085dca7171ff48905389884e2db29c3cb87084e2dba9c2cb8717622fdc6048b6f17862c6c2138a5f06ea30ec6195383970e2fdc5ff8b6f0f06306a9c0cb7d08322e4a9bfc4b90a62175a9bec5d91dc244829bdcb8708322e729bcc7831c054dde5c08419172d4dd61da8334a6e70bcc3fa5371801204d29b7d36f0ef21dcc5f8536f97e61e0c5fd536d873e0cd29b5cd1300ed4da6380870d09714d9e16582c505512226602888917394d96226863500194d8e5998bab1ed22c529b0c7a30aad4c963ff86792649222e9ad8be11812222c5ce535f97862d545b78ebd16354d7631a87ad0aad4d6e9ad8b9b110a2f7a9adc87d10fe2e42990c30726414d660c08e44a62b302c5fe8b3717ea300c98a8b6ca6af2da43a08b6aa6ab09ac39c5353860e20029a8cb5716a22d345a1924b16894d3e9a49198a69b38b48cc534b94022dda9a4c801181e0c2c0394437905610da9a2d345268e2f7443b8b90a68f21d443c8b98a68b2f8c603888d173d17ce2f98060a5df01d422a5267a4ce4bba0adc15b02ba0ce29a1d19926830e24989533f96ee034c582533da55a2d4299dcbff17622f0c5fb8af918094ce68e1923ca66f0b4c42d533590024cce71885dea66344346ef4cd38706334a997d32f22d2300c4418b9aa65f2e74604888918094cb61c59312a5c30c14970532b830205f40398311014d4ca69658b87173a2d5450ac3e114294c9e1f483e716814c96053807283a716040e95323a32e49da98ed1c306694836169920ca6374c6c5f0887917394c6e436886b17214c5e77085dea24b00340048ddf1b6f002c9234a15970e2f845b78b9d17ee301450a8b38886f004421b445f861e0c4403b44378bbe0d3e0a8817d0269074e8928185086e0d3c415931b0d0e4b3498e81d308be15540068db7262d4c8687b8338a6374c7421b91252636)) (q (ReplayFast.packedGroup 6 0x43fa880ca1918ea36a4880880916ca109c968525da4de2efa8d4c6a9177544462c09110993b49ac96a91a91939353e4058b4316a22d345a48b4f1a9e396260fd26b183e49da888c2190e0e1bc4380903d24ba16a42da926b25aa46a45f08bf7176230148888bc2a35346a44058b4316a22d348888b48a68720041878311279627a2981c42722830dc48a0525d84321a5498187fd24b94c565cb8b6917e23c3c59953038d2a1774467817f26024f44410833aa4bb16144108336983f4c0c9b7934b1432286c50f8dad1b52385c46193bf183e440492e8d551da630cc76d530397122fe46038b3b173e40cc5b853018d0e200281ec21903a6209c81e86f10dfa12e402e8531239a20043589300a07b074c10c903d0a06209c25c937f00ba455c31b86351d9e4dc46dd87af2603206c42e52fb901a2d32975c80917c94b9e5978b9320662d92964c305071a4c4c40081bb146548a64048b7ca07b08640e988270d0e2004914903ca5732dd45bf92b9170548a644988270b0220848e68eb30bb940f610c88270d0e2004384870103a641bc908922925224b245aa903d14294b269e592caa5732ddc5828b5925ce2e02948cb8724fb202c59f525590162d32925c00900160c5a914ce2d1c160c244b4895b002a27bc4f88989206627a2908d25f25d5285650a8b9ca39b17744678e30a0df209c448906e8433160410c501397be2f0480990aea3772f7c5d78c0b17824f7c6798c7119e946e69888457061226ea8d1c7791c0545a6726934d128539360fd8e4ca07b0c3c18889e89c272fdc5e18c0517c2384c5d84ef9a64e3be459f4f9f861626ea444d16911111eee31085d68583095487e42479872297a10cc247253a127c36393d504321c0c377870505821eec2d28d8b2526140424f87bb0b4a362c9498d7d900631d696c8dab27051eee94987bb251a31d49ee47bba5261eec94988030b6e2fdc5ff8783270914065c28bfd166e2fd45b687831e7a36ac60d42c1a332091c94e93d50a021a5410c86ef0e0a16946c584b70d8e4a9c94982c1170a2ff459b8c0917ea2f7c5cd87831c06286450f8da9118635946a281ef01c62c62160c6c7048e4f5494e82190e0a140434a85a5096e4a9c9498d8b0b560b0440c8803173a0e0459c42c1896e1a5495387050dde27ec4f989ff187232344618d551afa0b045bf8bf716622e546a28b1285831a1c71684b70d2a4a9c18286c70f0635dc6b28843097607bc2ff85a3240a161401a939b038e09e4166807d05824bea6becbd916f64de45c84d5597022ffc5ed8b971666351458a4501848e4a7410c86ef0e064f5434a86c7096e14049818d8b1aaa42c46054d55a52631d64018be117ee2f0c5d88bff0c1235523ddc5b718e9140636386950e061bbc25b9199254e21cc94990b10b6e200c5ce8bf717862ec45ff8b1b231a1e0c6454245810239141ae4219a7aa091c94e81d3043212d428091990b4a228c3dd84b70d2a470c6be824515aa3e7c3fe85dc9afb16943dd8f8f0d2a1b1c9498d7d170a2ff45d78c0918062db45ef85670ee646e26bec5ab1de620644f98c8d1da217fc81e47bb9f1e1a5436387bb0dea4a4c9b785a51afa468c5c28bfd175e30246018b6d17be159c8dcc7411cc9468e2d591bb103135f69b78d7c8f773e3c36387bb252246642d583b5237620644f98c8d151217fc96491858b0a0cda773c7410f9911ee19b847b067135f64fd89f31c2e32349c18e69108a49f492e4501896a3e3c3638ee70a012b568e18ad48a0312dc28086950d8e35f4604880b16a64c444dd830918b535f67c79293233240f42ff8ed1191e35f281ed2c918b53b46768939317013dfe1ef80a90671140625a8f8f0d8e1404773c6f525264f74688c803193b30145fb8bc317624e1c92545018a021eee7c78b8517fa2cdc6048c0b18062e6c5b687731c063cb466f45019f1e4a444018b87180a2e7459c8bff0ee6380c1d9c38114250da65c293892629086610c93d5048e4a7434381d3076612d41b4871b0a0203a401a830f0f762002280d121061e0c4483443698d2a1a1c0e9836901d200d4187918525723b9c2cf93b486d30da47bf92b908be0d7a1d9d29d03a61a5410c83b30a021eee9ce91988a03177404f934287674a7434a84b726064a740e986870d2a091c9ea8219279a12dc38d83b30afe14043dd918500ee037c2e247bb8c864ae48e685d90426468c2eac0a30069140666b836906064ae413e845f00ee0d7c40092830d721adc05385d50aad0ece123929d03a61a1c34a93d504324f3438d83b30a02188c8c2807701461762319d03d16a1140638d8f8f0d8e13e495c8213245216142db876f260203bc2ec800f062217fc1db835706720d841ef92931086286450f8cd5118620645c28b37180639845cd43b3a53a074c343824727aa08649e6871b1f1e127c36383692572188c22f835906be0d8435c86b70b6e155c2ac9293076620645fe8baf166e30246018b9b16321d047b489c909bf31cc4f543b393f627cc70b8981191a4d8c1d98773108a1f2c3a0937a87672eb459a8f69162d0da666b821300ea0c441af4219a7aa091c94e86950d0e074c363807b00f235fc1b487030dde1c1426f8c9d096e344410c85010766362c94993e127b90ece31388a1033e18cc9ec87ed238616dc1d9848a8a0301e494e83690e0a) (ReplayFast.packedGroup 6 0x188e33587050fba288473742618a6e0182121c2610cd6188c0e287b91496090a3dcc66b1172344c3dc48b9893a38fc2a9824284c34a4c3118f8f038a1b1c2e3936f2332098445c85ff2716286450b8a1b1b52274470b93f914c62abc5fa8c0318122ff48c493f5117a1d0404987290f9614ec28d84950a2606c44c553f98d1219bc336880313d202ec99085f50b1122e645c8d13231122e6337866d1006344c4f44261a332188c9b78f8f0772071436385c70d3e078c9fc85ff2716286450b8a1b1b5233544e88e17281a2fd459b8c0318122ff49fa8ff30e824ddc39487cb04c214ec28d84951171503631181c50d3e078c0f28f8f0d8e501e8c885890182502a9fcd199038a4fe434f53fba32216229fcc1e520c54f8e5fa8baf180630245fe8af91cb22f043108bdea52b2ffc6e38c049d1f0fec7479368a39328849fc81e68c47188c335914fa6a64662877c39d23913e960048fa4a0c746442eb45f3861a43ba2f8c5f10be530760068e4520c5189e3cc8e3e8c474a4ca0385ff0e061b1c8a79199252a2fd45d78bfd17821e0c52f8c391436210c42688651b1621cc20886230c4e0fe460e81330cba4f8c7d252958bfe22944019294a29f501c2ff87050d8e18846c59199060e50345fa8b3717fa22f40fd8b6d27f604cc05d914ea81b16ac2ff940b13e63234421940d0f062292a06c80317fd502e40c880316720e1458d54098b1203042e250678cda19bc8335407a33250162eb93ff860e17d48c890f703ca160c19c5205a40a4ffaa01d03523210bae469893705d550062f785d6a7ff4fdc2d153fd9bae0f6c1658276a5b3219c96c53fba31220029fcc2a307b14fde336866f00694fd65fa8d7717f94fce1cf8a32a7e3337c71389c8a7db003409885dea7af159c5d04ed39da63e026a6cb8117122dfc5b98d4d16b14e6e5948bbb1b662d7a991c80b169d4c660ef8336a6174c84183829727ad4b969428c04a30b4c64602513fa33a0f62872ca5f098a43920e2c581038944069c18be09d672dd45938ba916ba39345c54871859a0b24362486f90de21c20e9c31304ce0f720e2c1d3038a12649cd83cd227e3acc2eb88270ffa004c92985d90022126424b84af095216a425685b522021bfc99183a32582049403081df23094b0609a809f2186016c85a51018e2e440403d80791afe1edc9f89090a203176409a809f2186016c410930a9d671bdc38787010bae209c3fe801324a6176400890e90d8e16a425685b51d664a8496080791afe085c1af9100a5831c043fe85d9026a027c861805b216a49b2759c89d10423acc243848b053e018289fd13f038a12641e6939b0022074c96086350c6e003425784a90c6218dc31a906f104e17fc24f86c70b7a206c4108aad10ba46846e8936306ba4be2960d13f038a12641e6939b03a64b0403c807d25c94b069f6926b0bfe126424b801300221b1c25784a90b524a849f986ff24ee4b049c553f3a7de1c5c84885bd155a4fc665b926ca7df15543db53ed8c46189c00653e997ae22045f453e790122e9a9f1c2f3091144fe0e981c50022004c9cd8499079a4f9c9f193e90dee1c3c38687010bfe1b1c2de85a910362ab489f88270c6a18dc42e87a5001944fe9509101196e4a848cb913ea7d31c3c380889d104216149f485dd0ffa4fae519926ca7d33acc76743cd90560f3298dd31b181a2f8c4428b9ea7cf16d49cd53e590122e4a89fcbff17622fdc5e1937b227d4f8e0e2939b105e1c0424c8801060e49b29f0c8430f0626fa9edc7fd07120cd269cc7fd1a714f669d3871ca7af43dc1ea53d5908e26fc6c2917ca7a32db420f8b9aa75b2e4c65a8b64a73b26d4326539b838a12bc94e49bf972e32d45b443cd919e29449d7800c8433444c52f41c58432071441785dd079a26fc980926ca10b223c57441c5843226fc0e9882f210a0c4c1ea81c51001421623b9084a727223c3cb8d70a7233e3c31292589d0b0c4c742538ba6de210a9b9c7a5112e4dca9c4cb69083e2e5a9c2c13107b94de61899268a6ef36143b98e88a6d3099c0e353639c264d2e45d933aa43b48744d15309980a1dcc606517da2fa2daa958cb95083e2d9a888d3bd16bd3a1613983dc937f086441781d3060e26fc2988587232243dc7429320937f0864183882f137e44442c28821066e200423b81bb20f14a8e9588be8a2230c1c980503d860e0fe486b49bf8432161494e8695096e4c823dcc82f15ca01dc121ce3f275e1ee210cd111207a08640e99363048649b437e84b900ba14c48e6805f0dee49ac37f849f0d8e161440d8821066e28cc51f937903924524934902310561d1c95093090bfe26fc76892a3270d4c262ec90e9026a122c03c82fea547286c70b880926112a566bf80ee84874d8c10c9111207a074c1218a9524d9331e03e8cc6952b1c349b4805d0a62473402f870f0d8e2a541cf85850b7a16a419b8a33229206ec811880110564a849518bf717622ce45b7938717862c6c5f084c522814a8e951886b27054a8e9518a1910124a5c9d64a9580be49942c288211529440698d910126964ddc544878324f5090e9b182192222074c281926d0972017429891cd0e2e0e8c9bc8585103616f49d8824309163bac72a85d8a70720245eb537980ba14c48e692650b0a0cd28e6c7fd23994d8e2da8218a69b084c1ab52d1a766))))) (q (q (q (ReplayFast.packedGroup 6 0x67c51c47159056418a310c307203e01822d0c37f1a55158e62889bb0cee38fa2aec78b09921a9a10fc30721ee087a1b4c085010e11b2135c0091f4d087e41583d707aa04ac10f42218cee127210fc26b00c107f616f912882b30a5c4aa407fa53a01fc94940e3818e041203fc07f105e20ac3fe87fb0d221b1c0718d8b1f1e21cc382919903fa056479e41fd8e0a1a44363886725b205661c387ed1a8e17c477b876704c1038e03f882f10561ff43fd86910d8e05645fa8c0917fa2e143c180e318061d040fe870b166e0da44058b530a022e6c1c38d470b6616ec8c88b190b4e162438a80a927164ddc45e8a19043e08840f788fb0206031c1ad45019c060b947d78a1a83fb01fc0ac8c0910562ff40718c030e8220bc3fe87fb0d221b1c2e3871b261e4f8c0f1869f03fa0e249e9934119ce351c20280510bb23b8404f843f224107f65d78bf517fa1e0c5c28aaf14c61fec9ee8b6d1836399450c8a170aba158c6d489d127ea1aa40fe8729097612fc0f782550a26168c961849d131a00d4049800081c701fc417815910561ff43fd86910d8e1c143818b370a02466407183871a8e3bdc8c891230b123ba406081dd21fe26ec7708cc90bb2168454a40e397ea20ac5fe8783105e2e146048b9b2162380c50c8a1f1b52230c35481ef01c62c646a283b38b4a2f7a0acc07f105e20ac3fe87fb0d221b1c1d9862126de35f438591990736078c6a3869f066e0ccc028873d02b234447308a19143636a470b8803180a2ec499d87cb0b4a159c5f04e61905e20ac3fe9413271610442ff937c9a234dbc68885a510062e1c6028bb116de42cc5f04d7d8c4201fc41586c70e36200c2d985bb0b4e502c93f89f3191a4e2a310c3b300fe20bc41587fd0ff61a4436387052332200c6be92ff070e18846a394068fdb22841c385750fda15c48e192010909353690083589a8f017c8ea4621905620bc6be838713f627cc61c8c8d108a104431088a499a746442ec46218ffa351c1ab43b380fe20bc41587fb0d221b1c8cc83b326de334c0f1869f19ce188450c8cd510062e745b7836f1031339e8de926527a5334e417871b2552200c2d985bb26f62e7459c8be119a62c6a1d9c07f0d8e1c14417882b10062fdc5ff937b173a2ce41d98c6899172fec5ed8f390f95284e6d58db28c4339a46a6407fa5261a446458ce700fe466418283892051090e2ef8151209101fe64582430c422e146048a1318063e3c59b880b16a601fc50f88c3282e0d841c38b9b07ce3982a0bcc8b0c423024121880b16a60c14673866b0d2250aca1192d080ff322c673866b0c42284c7c78c0904862e144058b53060a2fd46018779108a380c2088b9b070e50ac03f835699cf322c3108bf51426300c3bc8c0904863e3c3638bfd0e82505c3858baf27c64c3c0f1830507124d0419983df19ce2714503883f0bc205fa673caf919ce2f02a0bca130c42300c6048bfd0e822fd43bc8af314c63e3c363871b166e16cc2dd8bdf1632169c5e093df14023a2c45e8de514320b6c0fa8c7f0c3a164c0668d5c991718845098c0304863e3c34886c719161c2c8cc81e3282e19ac7b5869f283a4122a0bcbaf170a2fd43bc8b6d1836286c70b8c0917fa4f7472c8bdf0f7717bc3dd4c8b8c422db45fa8a1318061de43638243170a3e3c60d8a191b5236cc59b46218486284c7c786910d8e4664a168305100650c438581e326820e2406090291636188440c8383173a4a9c2fa817e8c432fdc602877913f6322ca0b8c390c42339aa18c803142650b48cc8f8f0d8e1c6c2d985bb2816505ca17c66b1c59505e5fb8c050ef227ec4f98c39191a1a9c9c584bb0bfe505c93f502983c619ac814869e81bf037c01a52d1860a1a7c19b866d0cde4b42673ce2d19ce4812a16ca131f1e090c363880317ee2e1c6028b6f0ef2306c50c8da919aa1aa40fd8b390e1634442d58b1b06ea2062a15c6930eba43ca03fc07f0e7150a627e85a299172fdc5d88c0517861de46455427a81a46447f74a1394261d5c33582430d224664a12c69f284707940ee9150a843382c4c4541f9c1627baa0ec0c327f505be46e89952839059e0b78166a83302b46ad407f837a01fa7f1c1f91fc5284e12191991426362c43994192525059e0b38104a83b13c427985230ad9506638286c7283a3024a0c92d996722fdc96c8b6f270e27341b981fb1e19507638286c710ce3cf4a0cc3872831506e0bf85889e7b2e1459b8bfd17ea2db479e81fb084e27344a3834106e250562db8b189427284c9494d6581a2338263ac19111a9284e8cc82430e0a1b1c6b28bf718122ffc63a941906c20e1c9bd8a1318d135968cc82430e061c14363941510062ebc5c28bf517fa1e0c59b8af314c61b1ca0c8e2d06c20e1c1c5918917362c640498e0307ce106450c8a1f1b52230c9fa8d6508d2130c25f818b1ab550661828e2d0cda19bc34492d123b5505e9028e2ca82b200c28046918d220712800c567200145f6423884322fa1de49584243a3320c1c12186851001504e9b78844a8230a6c1ea53e38bfe3e3c6018c0b17fa361450c8a1b1b52385c9f1540fa32217729e8d3d1181550368c885daa79f015c38191990cde19b43ff86250c624f3c099903527f34644a0453cf8c6e18d49e74a4b8f4a0bcc16a498b8c6a3f9a45ccbb1098a2f0a3dcc7a310c1) (q (ReplayFast.packedGroup 6 0x1fb404f87b5058e0b4403c929d0e161a4403f88270d8e4da48c881e11856200c6028bf717c22ec45e1933b0ace13144e58c3918e627ec2798819007641d2615c07f104e1a449b485f70e164cd4413849b1909027e134855300fe209c642807b253a1c2c34893690bbe17dc8c8809f1c62078497447eda53a09a403f87af0f5a19ac34888270486200c9a78dde8487090c3af8f6b052e30aa121d24104861fb2283d063076f07847b54269a53a09ec03f88270d8e41344018b6f180a2fdc1348bff076e1c2c59c92f1187227ec2dd940a876f09ec4018bb10e3609a45fb807f104e41345b7929d0d221b1c13a8bc3267613144e58c39233224244fd9409125e20642fa8b1b06de030499c8b9c84eb1a4413d807f104e216c73e88ab08f211cca09943b088617dc8c881e11efe1a1499a4269a53a1a4413d807f104e09a438d866b1cde141c9b4426980fe209c13d929d0d221c2c13a857d076e138c3358e6f0bb609a49b4514f873640a21dbc07f104e216c1db88aa84eb19ac413807d144a1cec13a81c31001141e73785db0a0e13f41344e6f8bee46448248f6b052e39ba134c125209228a429b8268876f39f41db9413088650a460e504da3ae218a7bfcf6b0d3e50e41544ee390be0b4ca0b4a5da44611446ef49af96fa0f9c5c948f58012002c8268970917f0e6c98e47eb8bee209c98b94288a73110c2228dde876f110ca098e4484f74a7413d914f253a3b8c13dd29d0e0622fc5d78bf500fe14e43188bc1098a36443d285ff0e0a2cdc348827b0fd62db41db910e8fd7209ca1a885c84f7225c5cd88570fd61f943818baf0c622f042628d910f4a17fc5c28705166e209c363943d22d22db413d81ef0c471aac1dbc9cb121233d213dc2d504f638b452e427b8ffe19b4337868923120edc13d80bb2731187ea1b8bf48a7322fc5fa807f253a2e143818baf0e0a2cdc41385390c462db430f9359178213148b48b9b0fba3e9402bc44500ad1f763d2844310c1187e45f807f104e14e43118b6d17ea4a745c28703175e1c1459b88970c3e2e6c5e08723898a45a2311c62300ae114c7d2462388a2015a30fc8bf170a302403f889717360f9c3ee853917ea4a74348862317fa1c1459b88270d8e39f4208943b282617847d2845116da393449f8943140e245c61c883f077a1c8c6d9453980fe209c4c5807f0f4614e403e807b117e30245fa929d0d222e143818baf0e0a2cdc44a88971736187c5e084c511ea45a45b648f5912e225403e807b0c46209c02b943b0bee46442fa93350fd61f94381866f0d12462413e91c52506101c99685c48c3f2e6c5ef8b85175e209c42085c70b1639f4208943b08aa178419e85ab1632065c1bf8d1d007a25844b288fb118a041c082864d2476025430f80dd11ea26ba311c703104e19ac3cb87571efe1a7c4308e7d0c46225496648bfa53a22fc927914f80fe18dc31a914f00fe2ba4983514f80fe1a444138857279e453a927d29d1dc622fa918c8271a2601ca771c07f104e1a448a793cf1dc6344c226844f249d40363b1876702565032771c07f104e19b4337936a8c4f19ac31348bf80fe22fc94e87030e0a1b1ca1f426f904e19ac3cb87571dc64b64399826f246240349b98274a87f18c431b86350bfe209c4018bf716722ec46ef8bc3098a1e94a1f8a3716de443c1b98c839872320aa1ec6250c62209c33587970eae1ccc322943ca87f2ce45ce8381103227cc635938ea87b502452e541d9b9a50c245fc07f104e22fc02b53f982ea052c9b84c978bde325c2c4866702ea027a966c1e527f10fa67d683e9226d3dfe3cb8757259922fe03f8f7f26b2104494e87030e0a200c5fb8b3917622f0c262941d16de07ec1b988bf221d5076413941c9eff01fc44b889508224a7438187050d22209c363943b232217d44018bf7173a2e1c59c8bb117c20e0440c89f313fa27fc61288ff118639345b78f7f16364664001c30500053dfe7e68197007a2d54234810703ca0c147bf543b8bb616240be809ea87319bc13e52cd8cd64b343998ac50d3d158e6c887a5089a209c2b18477062a500a2b7cfa50e3215bc03f87a31b22155aa1bce4d16d950d6413845308a2262c7d24d1195ce344456954338c4a5002a16c00b001a25c29acc63126b250b2a01c5d3280507662c48a33066e07648c853f5973a2f845b78bc327ea2c6a9acc827234650a44c580570f4a4d62a18d3710bbd50b641386312346262c02b87a528263072a0ec98b2839508e228885ca83b216c02b87a5282f114c6ef54138c62501e4138dcca7eb065c855416782ce00f417453e38346199a281c07f234642f42c485030b8a1c640d083a709154f7631b9330a717314403a537d904e4da62ed809f0b114b6695486350aed3b8e02e805f1dc54aa63cb90f0a3ab016ca0e4a4b8886292a8d1c8270c62216a771c8271dc5456e222863710c144a65db8bc316ee34745c64c69943236b46d2496792ce31a2890c13300ed0926151829f049142ce5128714a16325548c8503b980a2e748d18b8695cb1d64572502786264da280fc2cb07ad3ebe4a383469f4f00348134f3d811202143294e61861e456a2b1c82b0ac61d6c7569191207535f659f8fd516813446044808315ae13142794ce787422c6251cc38916d925561ff81df060e0cca3f6c82b002619dc8a8478b9142) (ReplayFast.packedGroup 6 0x405a874d0e90bb204d403c817d05fe122a60fc6c72046015c83a87090e461a442da944910561ff43fd87072322351c1b0839f074a16a460f544980ae41d434885b523aa1c2438390230e461b1c2d490f128920d841cf83a5183d51262eb805720ea190434891d50e0e16a48c89443a84a02eca2691d709c63322320c66f0c8150960f291db22e61a7a878c6912092509283ac0570e46510c38883a320ea209ca2490f128a350ec40d885ea1e31c8c811944320ea015c38883a3104e512487885f52322077ca25881b2881513e3ff849ca89b01cc03b807528612a661848a9910020704124544ba38650a62c1833aa1e3015c4138c0f074650a438891d52632511483c507580ae510c38887230d8e43c42da9074a1e3015c1d187110e4620ac8789449a6fe07142eb84ad0eda161c8b950f180ae1c4441585a907464754a2290f12633448c18580bb26324642a22c82b0442475c271544380ae1c8c2dc8716a883217c42d845d1bd94b9e40492e716f94b469b78771180143c66079078a047015c1c6830520461a4438491d50d0a351c8c885a9224616f4878840b0666077454a90fea1e30c141c68d47232216f489185a923aa4b440ee90f0a5a30c141c690ff288603ba342c6890d0a4b42811c30500ae0e343919441104e50a440094450eca33a40e291d5288e19ec0e081bb18c2408c9898453018203baa23c82723ae485c8b68cb6a88b209c40d885f10b6381c3d69416a88316e4a205443860a01e421f821720455106a2085b50d8e41d683a85a924ed5106182838d1056303c8268ab10e224dfc83c9123017646440ef9312a87f2cb45b1903317214bce00592f2a87b3e4c5c05041a0821a9aa1ccc61196e07bc208930d18595096335882b284950a602b8723104e50a438894139036217c13a885b282637dc1698c1ca853209c39194290e2d50de9d98a32a85b0a7414f8338a82f114c6e88e4518c14d66449885f10b61eb429c5303801250b2954c893227945060e480a926251c8e02b87010e463dfa843c9cd06e2034c843472380ae1c043918cc325421c8c02b870f0e021c349548bb10b6a16a45f08bc3098a49b459c882b209a16f45b7938722822c6a954c0570e1a1c8c41585a90b6a1c3c3808809174e2df45978bd717721314936904d0b7a2d949818b10a53f36bc1a34faf925e034c1b88faf13414a5e0da80369937131464d504d871a303c18292c9100243fc33b93b28e47015c3808f7f209a1c8c02b870d0d8e4a5c6068bb125fe16a493f8deb17854a5e36380570e1a1c04391904d20eb202483a50f18b7a4a9c2fa85d9152a04d40be8cb6a0eb2fbc5f38bd710d616a4930929f1b563a02831c51b0ad941362da80569eff2f944048bf6992f2f143c18bbc985740745ab47eb97561e0c5d947bba52e2fba391c057111e209c42f898b10b61e943eb81c5287617dca0e409f9b5a36a404f4713970e2ec459c8b9d0e462dba283c8851715027e52f8eb280af015c04f87bb24b2141c2d987128fbf110c222853900160024006887b00291eee02b809f10ca4aa403f456f90ca218444587dd22b614e40058009001a276c43e8fa484eb209c42d943d10bd015e02b82750ade1c0c928456f80fe027c13a856f10ca4d6438c86910f76222c3ee9199281247542fa91910ece0be43f547bb904e1eec3ef8c968fd7470c0f28f7e8f77209c83188608adf015c13a870524a1015e04f886500fe209c3638bf504ea4d645e087bb166e015c38c85b3111644f45b681fb0ade1dbca1b8db28adf01fc04f88650e3216cc44587dd22b613f42b7405780fe027c43288270d2243c43d287df0f463e9464b805711151eee382929c84eb027c92c809f10ca01fc41385b30e261a448319075249e218204fc07f104e1b1c13d809f253a505c6018bfd209a1c2c5d794390f7609d492787eb185550f63f58deca87330245fa87711782297c6d489e51cb250045ef504d84f6027ca0b929d0d2201fc41386c70e3641349279439285350a48b6c5d722da177aa1ccb3718062ff4604874117ea1dc45c2882717824da42f085f5232239c45cd91990b7607949538b1916da034c1b881fb1b364bc2738c3e71b2639c441f504d813e2cdc13d871b282e01fc36385a717fa2fd46018827178216cc8268b6d03f64bc4a1bc9cd128e16ec58c943581a60dc41a2541780fe209c2eb809f253a1a4460491911ed64f3e0f292de939f273c4f05399888611147d2534f83ca1a7a99acb831646364c5b9531d97e64c5e5cc8b6b1c9a2cd298acbdb032e2c52974c1e326814b665dd8771177d117603d845ca3af01ec00881350bbd3e4e7289314813f4a747c9809f0d2209ec03f882723ae493c83a52838aa6127403b524f80f601e43da5223913244f28ebd29d013e1a4403f882720c6218a8e2c2a7067141d62f79368a0c717bca1d4f93813e4a7413d85069b8f226487047ed958a1ce2283c69100fe209c2d985070e351fae4138553190909a61c38356813f09a413d87ed1f261ed403c809f0e361dbc94e869100fe209c9b487eb1b8d3e4e13d809f0e361fb4134876f253a01fc413807b0aa632146e3c6910d8e4da42ef85e10bee045c09a80930b76502c4fd89fd19aa30e44628803180a299c57b8bf717c22ce45ff8bc31636371c91c8ff31aba182c7c980d1031a236a04fc26904f6))) (q (ReplayFast.packedGroup 6 0x428a4a0caf1148e3a1451345f38102003472290db0be62502a56caf1148e3a144a554aba06a09daa54c567295145563049154a9530b8c3e944c7898e1a9a765c4c51d95529e5d586db166552964178b17210a223c4c594a121a9528e4178b51210a223c4c58fad294318dca4fc44f10bd389e3e68e2708dd0ac615887c9182e0594328549d83261932a4dc18f0ca152663b8856715f21b4c6ec5497806200b40179044a8a3113c742538ba8a23a149818af1a7160c540998af09d0b04c47429494a8a3113496b844f001a5142a4ac0790c6e4fb49185493889a113c4a5538b905e1ebc138938b0cee1cea6dbc009001a36daa48d3a316dd523e6388ecca91b48a45c3548b8e1240c27cfc1e30e161a7487a917f09563e7aa3bc897104e522c4c58d91273251daa45c827112e217c4c59398a157078c87a8253049e0b0c10d493d832e0db46b1893d21553a461d18e90a9132c445b294879b2e368c6b15485a85e4132a41d4811c8a0204630548188a251e2a3fc713178551f60f7914a9cd71b2473589c31b6539c61d48e709c9f1fdc72787f09be3110c6f8547b888651e644794778f4a2172a3acb5d1e1e2c9a2bdc009001a002c4d2452f8a5e15eaa39c30f1001141e2838ba4a64b2c3c4428b06a59f2edc4428b8c8dc30dac37045018ee61402343c841259d1a163438684807f021401f4d098dda3422978c6d525e14b4633b9324990b209c64250c98f7a4b42703c8251c0d3fe618890c882a710040a94f7391023fe274ecfff1ee539c64508e9c8c4f220c738426f8c4e09ba280c8830a014f5642093d4a8b70e1ca2d4fbb8d463eea504c36314114b1e43592c6938f20a44e3467f911a19fa342c6690d090bae04382ea9acb1bb46b253fd860e4ff2747c3131d1d00fe00c803ea55719d49554ce18dda33826f0c8751bc136e631c8db8a577209495d48f5801a23d2737c66b1cdd505e16994168fbf1f7c44454038ba2500a9f6c82f27d94c2e02f930aa8e3161c0bf546f905a175a8b2c01322c924464358910990b18c4642546d905628929c5c7af2715371e3168dc6a5a31a8c96843cd8cee0f329aac82d26a9188641786209317209c4c54437886e49029b2c18526c946c618491b0a05719a4815546b8a6a1da2860c66f218137de4128df682a70c140a94ed387723b4aa09c46128251f7644b87dc9a7310f469c4e85905a3a12969c55125a5477e18491dea11714748454c918cd23242903c859240d01461538050a8d30214043846ea8cf39841028451060151963c2946383fe1aa2a30c4532861189e3ab8626a7574eac5b3545d8ff2153c2bb4c2198422d427e6cfcd19b23af26a7c89328ba353aa2fcdaf1e49353e413885b04ea217c6fb87af1a9d5176413885b10be262c3d28d4ea8b7078c9e994598902094aa2bd4570db61b4c59a5457975a1b54593545596c639345965453913e329aa17c82b285d43d60ee90f4a89731c467f54499126208a62ccbbb177e2ca436a8c58a843202c5805413a26a0db45804ccd8826065c069836d1ac625146d688ff12c204148d9846d00762ce416b8ccca75f4ebc3f653f18252029a9e5c45d10c54d666e68862a697200499ec1b90d353fee4058ffaa64f347497eccd91ac54abe1c688229ac70db46b1518b83f6411274ec2fb04a2094c0da918b03da12341528e9ca26b0d8c1b38b06a1e350fc5ee4d4f904e16bc6e68c1c993b1b6c5974a59969a2c7c5a28b43169229642628567007a4102610cb41111a2d2250acb4b163e39ac5a04723984227843e94057942a2fdc92a8c9d00ae285434885b517b23cdc5fb872317e622043848b311a9e209c5bf86c721e22fc43a0913516ce4abc9f88b94a55f209c449839f10be50ec2fa919103ca512a89ac709071a1a1471650f18c82090c33594209a9f28545fb9255193a015c50a85b517b23c9c3918bf717f22fcc3638d4f17e24dbc3a08ddd1e9f16a45dd4d4f993a1a448ea90f0993b28547bf4c1f882244d250ac72300ae1b1c60f94490e0e1c2464e8827282616d46a78f4f17622ce45e18b55098a28542de93592696487a7a7cc1f00ae51242da87230e0e32747a7941310163eee5a88b4916864cf49578b4e9e9f1c8c02b9449193a353c60f85b5104e1c244058b511e9e224c42f885b0f5a3eea6a7c057289216d43918707193a504c4138709183e1b1c95492111a9e2e1c5d88b3917862d545ce84c507c216f49a14d4f80ae512434885b50e46327441387072826307c36390d310162d0c5a28e33098a353a869c66b04864f2c4004c59a73630ec62c436586ca0df45814fbb967e2c7c59e8fbb264e4bf47878b40941328248695343980a0b945f08b1b243e41868308a22a577216c3d68ee2993b015c2d4805728921c1c3488c1f0e4616d495d8c9d105619ac121934289bf137c2794a15942a2e1aa09c8272826015aa28c00912e1512660f926ca8870b3c10d526f980a1de4606507597d21de45f750238a6a1db260fc05720ea1a4460f882728a2307c41390750d22408c02b8723232207947b5926f103a0e7ca20526fa32241d434880570e0e307c41385a90c824754a21409f9b52027c9cd50e997062efc59a8bad24de2dac8b48b98983f015c83a86910b6a475438487070e4651243fd87fd183e448c410881b1a8e01842ec90e9026a102c03d83330afa) (q (ReplayFast.packedGroup 6 0x36da358c00b0012003433486b12606329c82944e58b6a51ec2de8893104e139431a904f227a217c42d8d4f00ae10443b787ad194e51241b083a90b72316433d8bf716722ec45b79087163513962728dd90ffe16d4a3d95470b7a224c4138009088637c442f885d0bfe18c46e882c70b723d4c9768def194e19ea6f7d2ed1bde02ec33dd25510163eea272d547104e4becaa68dd90b6a51ecaa385bd1126209c9d0867b08863bac42f85ff0c62139403a866f0b721c5c78644e59bb2224c41385bd2a8e51ecaa693a10cf6110c42f863109ca17fc2da8eeb0cda16e4aa58f0d994e4a8a33dc00b1126003433d8eb51e1955366ec866b0cf219dc83c4dd9aa8e209c4008dd9001e0c4caa6800b0c6a3bbaaa6c8932a8e3764aa6882710020c4c0dc8309061e003ca3d85bd088641bc42f885d0bfe18c4163954f1bde16e4951869b0d3a530c2c091ccaa9f42f4062554d904e37c400586351be5376641388011bb202949e488932a8e37644138801014a55340508fcf1c1651ec2de80090bbe110c2ff86310c4a217477582c71bde16e49518f490b0217726f7cdef0d2242ee3b281c49bdf162485d8deeaa9b209c6f88009279318d42ef4dd9aa8e209c6ec92fb8c6a413c7774dd9904e2004a3d95470b7a224c9d092fb1be200345138ddf0b5200544fc93c912d20ea475a94490b6a23d42dc86c71f4e15ec44085671bb21dbc42e843b202937666ec8a5ea793436c2de90d5001a16a44fc85b9210e15ea765c6d51d954e86aa38893104e4aa422083930c62217455693c8a5f751ecaa385bd1126209c97d85b50b5216e4775800d21aa289c3da90db23e615ec00a89a910b6034c2ff90fa9dd70ea4449844327420bbc42f848b02aa3baa97dc82728f6551c2de88931e1a110c03a906f10be17fc31885b909c6552c65392a3095e3d22951d2ed25464bec4068fbaaa97332438b4f0d84d6003486a8a270f6a436c00a89a925e221740fd8371139a1044786547baa8e16f44498827131616e4a3d8e77001609ac722800d001215ec86a85a913f254e45139549210e27baaa4c44107263c22843c4c5210d54e637b9538a10f443c0fd9086aa8f224c413863721c1438e3d590e2aa8b20ac3d48a60aa871374a8b5541841a0e5c6e98e6caa7f2dd45c186eb164554f63d5873aaa7700e401b80752a3a1b0c33887b6a3af177c2eb815123ad54e63ce9192aa6f2e7459c8bb117c219fc58d4aed8026002c26e87b315d9083e33a831300164b5c3d9820eaa6b113482a5343973a2ce49a18bb0aa675474a98951f20aa0032a98c7b109ae1af2a97c89d18f554b602887f2aa5701e40398315295554a62a885550d7952aea5583dcaa4f0b1c16186beaa4b0b2416686beaa472eb43b98baa9eef3ddc5f7552184ce0f6aa8fd5170116312c35f41a985a61eda078c0f10352061aa8ec03700721b02269c4d322dd546e26b849ca70b13448b24f859f0a2f8a107c82f0d7e083c0de9385232545563048c8122a9545e3608dd10d79313637f84dd189a545aa8cc6bf0aa61b02a8bc4dd006e1b02a8ac44f089a4b5ca4985f3001a4c0c0048a271bbe09ac00a874d110639aaa89c5df02660f3ca8588009413113c22684111f5a4b5ca4985f3001a00245138ddf04d600541f782e503f6220c50447eb8fd62ea2919d2331d5a1cd2a88d501163534364178d0ca8230c1c87b94110ed1543e36a8d92aa1b19b43378074aa1719b433780769a1b0c546864c9d8cd61cea367c6cf193a2e9aa84cbb9174e2f945b294bb165d39c63878e710b82010a64ecc9d17c90a5617e8295053e0f52a83c0131e915416417847724354e861d493a0aa07010c129550190122c4290dc529061a366433693f7243553fe34e82a50d31118e5e18bf717622c6c59c846316dd53f60f28338a9f710ec42f4e85969a202c5fb4c3580f630d42278e85249d53e603d9494a99b0bcc21e94cca9ef296c5538aeb11a953d65298a9f15c62352a79c039006a168a73bc3a9113a39daa78c2f104120942a77c1fb164951565bd9455172114a63378528a03f407c1ed54ed8ff21fbc16382fca9d703ac7224fc986263f229f0d3e12562211aa74c1ef19b5539e580880b163553965b7880b167950fe3f18250a66b4cd43e58567287e2f8298ed31d1705538e38483a32155537ea6f8c60a9c32dd48528b22a9bf022c65b54dd81020c02a2bd45717e62cc43758ba8a9b7107c66d54d9872e39d2071c0e30b45535e5ed93151e721942986d30d1aed53563288ce51d01534e70b894295832b042ef54d1858e0942207c2a7081d533e01a803706b55336245848502aa069a66dccdb1089531e5f7907514015286842888f131649148f9528983c64a22922c82f29412b964478e488f332e745ff8b6f16721dc47354273860e20bc33c8273298e49143cc800b02620f6c57290f6a9974c6c42154c98892039465b54c78f3609c492254b78c6e48c2685c7611a154366337866d21b200544d489e912d227c4a5b8988a9870174a6154c5980a2ec4a4c8bfea987016c3b454b78ee21d04a5b54c1a9322e2aa5fc05b03ca3152a5ed0f7105e018409593fca977131488754b98db637aaa5bc6d525e2270c6c9434799b20d1aa5ac709074645faa59c30721ee43e419a81e5017a0182a58c69f038a1a6aa57caf1148e3a148f950a38da6) (ReplayFast.packedGroup 6 0x16a42de85b904de07ac27288270c6a18dc31282f110ba1dbc3d791371bbe436c4a58a270012003486a91f30af63e9c0058ebf002a1b4c802896085e3139431b81eb104e216422a82f105963272391cb87173a2f845b78b1b16aa3f345e142f185e249b2283c80b16810bc62d4834704de07ac2728827181e3a441d18d830b6a39d43638057242218d431b84e305e221743b787af1bbe289c004800d23e615ec7d388f51aa200521a3c1eb068e0cf47038507248a112c52385f28a0f209c0f58347290a381c283885f148e4f72283c827290a381c229850710b61eb40048eee8a0f114c31a9330868f09bc0f584e5104e141c9228af11f920d1c6db86c7141241bc42f885d148e52b44a092110c621dbc0048fa704d60034a57801505ca16e42bd84c50ace1c8a504c34703d6141c13784e5104e39ac42d87ad141139ae31a8a08868f209c0f585071f922bc4922826f09ca0c1c5588e1d237e0d1c837885d148e52b44a092110ede17cc6ef800904d64e2c47a8e6b00290d1e5789245104e3cd442d862524220d1a79ac76f0f5a54521a3c4110c6218d4a4985f321aa47cc51380091f4e09ac548819701a6005417281fb068e11b2283c5b509ca141c13793289b6f208c2de83ae8a0f139413792110b5207ac4138c0f0a0e209c42f885d148e18dc3d78ddf1296289c004826b001a44dc86d90330029141e2dc84e508ba209c0f58c0f09c6141c3358a291c1625569a492ee8a0f07ac272882705e2216c21b87af26fe115479a943b269205f42c192d085e3209c60784e50c6e216422a82cb05e2141c16687348a0f0884891807485e3464432285830e6a1ffc15291c484df07ac2728827131616e42d487971986217431b8625082209bc572870f220e208c72785bd06c20bc486a8ddf23e6252c7d38fad21b6065c06988851b6d09be0f58cc30c6e16a42dc898b04de4214a5085f30af6289c1e8c26b0b7a421c86a426f904e07ac3cb885d1986189431b85b9131609bc1e8845122490f460f58cc30c4a18dc2dc826f104e1e5c42e84e50a0e0b2c39a8ead059a475493643cf96ee2d645918b7505a7421c58242cd95921cea0f5c4e5104e0b3403e86351316217c42d876f0b52175c2ef91910bde0b4c2259513079e0f1c1e8880103d649b43ccc3a312a907ae3b28303055206ec0f591bf0b723dfc908874719de270c602879917d9270ea2b89c3235533be5cc8cef172d270e7fd93831aa22c5c4e18bfa9ff72eb45ae8ba71cd62c9a4e1d49916d61ed68438b3485a70b3431a84e51316209c42d85d70bde48442d4876f2882015c95788230b720e5ca2b867b180a2e7459c8bb117c24cec4e190a4859b209c16682d30f6a216c42e91a30bfe18dc0068009001647cc4d48ffb0b7a17cc513800d0012002c00a90d501a643ec2dc89a49ff71394722808b08aa377c6308ffa85a716a42de85b9059a0b4c883882720a6217c42e85ff0c6e1dbc513857b23e652e4135505388a6377ca41910c85a716e43de82cd05a649142f994a1294a289c6ef857b210e09ac572880b294536de1a18cd924150b4e16682d309ca209c2838db70e1e208c1b0905310be18dc4a590d51f4e377c8f990db226e104c9935053904e115442c8dcc9b6f0b342dc88271b6e18dc827cdcd10bd36de51390d50af647cc86d908704d5141e4138c4910ba18dc22a42cd8b7a139416982cd0b722ba441394810f4a468ca3c82c51c9e1c3c38080791b6e200476d8a910a0e3d4c3b58e31278d3eee4048f9397ae2c445b28b7d127a2ee27a9ce4f1dd70714a0d45079a1a10442f085f50a0e15dc39e920c9db72e545838b8d17162c948438b5a9b6f1c3c3808d0d08221ffc358926d283617848c885f50aee483439e8051054a0ccc1b085079b6e141c96793251bde1314404845916c937be5ec8885172936de4d78a0b1b52353e4049508935f20fc40489ae9a1b51fc5fb46b195920712169c82728650b3641382cd10b621748d185bd058a11442268411104e343440085b90bfe0b4c272921125da3bac35892b89a1b17fc208844d08a20b4c2dc8d0c85a7139441382d31c1636da169d21119d216e497692b905a61ac66a786b115423e4c3a0877125b233bc5898b6714b32a4499342d38086538c33d42cd8b7a16e44138def00f21dbc1698dd1058e0b3452c885f0c622ab42718edb28e632dc1ae8075072e49b4786c4af10423d2276dc8271002217c31885ff09ca4bb476d8eeb060e19ea775c6310bfe4bb402192f90e12538c8e883169db717fc6a7830706264a8c66480749bdf16e441380790ede0b4c6e882cd14b2217c31887ff219a343631885ff25da543497c4a59904e217c31885ff1a1a29647058fcf1b6f16e46db4dd99db62c3a52cc82710be18c42ff8ce90b72010c52c94d929c636de33d92ec94b316e43ff84e5104e217c31885ff28ae353c19e918322960d5c0638a5917ee2ec48728bc294b3515c52c8bf3175a43945df4a59a8ae202c52c4d4fa4224ae497686b11f261d0467783e71522027a677cb95172253045c646b1a1d22fca04fd4571f261d0404f8b1316622f645ca82e5032e389a04fcf9328ae43c404f89e51cb251d45c544e5912613943588c59904e18d467746b1904e224c27290df2a8e0034004800b1bbe00e43588cab1b6d1ac6004800b001a377c358951d0de2)))) (q (q (ReplayFast.packedGroup 6 0x19ac2de88011f9e1b841cb881d0696515c7868f49148e01d490c8fd9145600544b4899f13b6127c1f4856705ca41847b446e18c0e209c01f80230cd63f3c400942f1f9607ac1ae86e110ae214c5428a728dc3209c335803f1f9e50bc7e5835d21a612bc84146078c0e00fc1c6926c8c0f008c2de8827007e07ac303808b209a49b2303c03f00460d742de88271f96181c2bf904d284e016ca22921d062245b487f467b88a2218a2bfc827007e181c7e5857f060a4c6455894ce8c0f1604920457f89ca00fc0f5888f06ba16f4303804328ce2244413942700be016c2bf944509c24d7433d8dbb24323f6c039467b88a61144a6e46078e2e022c02b435d867a209c2258af11f92291c3704023807e1394413802306ba0d8c3038305071a38b433694cf01764c4c19a81e50d1e4754205460783d62244447867a8933509c0f0825305421a821b1c30f18790d7601f882708960c341ae8e43280654121aec44b2435008e2de802324d9022e31a863710ae0914104835d06ae0c445564023807e209c182838d100233a404581c1006e008c104849923aa027ca2390b10bad027e31a86370019008e10b82d1004643fc556886281170e341828c61204a0d5a01fc5a90116027c0a485b9007d05264138af11f9253e43918dde807f07ac448809f17c2223c6028bb10ace2fdc3698bc3098a2dbc2728b9d15662bdc5338865267653145ff89cb139a36a43a387430e8a1dc447f88c5128e27943cc9041214a2d5401f8363213a194c30385bd27ea0524a54409f8b52027a1e8c49726fd027e2dc808b104e027c29487b51c3a0c1c40583d08f6b027c0f5888f112219ec3ccc08b104e14a40f5888f10ca139418385bd1002010c33694e3296e43640798a4e8e47209c3cc409f8b72022c0f5888f112221942728827013e28247e494ad10ae215439194928f3318d43d68723a166177c33b9120813f16f404f43d1a9f22bc441387231f5a19dc31a87ad21650bc6004800d0041027e04581eb111e13944138043013e0bc45788fc904360f44936472395e2209ca5b89a31f5a04cc9e446e1a92a17ca1e8c3a310360c02178d2eb24da07ac4328891111e0bc404f808b250a4e0c9f3888f0e8e21948d59499162a1e648c8888f11222194262949907a217fc92943d1a9ae0f3e6f18ef485e32d8c5ae8a5516bd027e936808b104e0c1c04f8af11f922ac4a5b83cf05e2289a1e7c6351c8601da178c5f323e60f442bd409f83d6223c04f9457152222443a382f116262cc45ec8bbb17522d9c0cb82e5007a034c6b38c8702090bc63a3809f10ca0bc43b889c285e32c545b48bbd1756421c5994247939e1ca204fcbf3162e2dac5df87b51759022e2de85a911ea015c0f5888f11222194272882701162e1c5fb8c05173a2f845b78b1b1786104c0cb836d1ac6034c39189451b5a333447f896117da0414370803b16722a64607408b8b721394021808b10122e4c6778eda8117010c47a805703d6223c2728827048e027c1e7808b10c62554927866b10020bc42ef495591ea209c27281eb00ae010c12383cf0116218c04f888f112219ec3358a470f5e492c400408b9b9a207c04543cf813e07ac448888f09ca4b2a178c66b024a04bc824933d062d027e0f58891111e1c54021886509ca209ca71864105e2027c3358e0b079e291c2718a29283e25a4819895a879f19ac705864108ba138c5148954813f1c541788a91287a1dc41e783e7013d091e0f58891111e010c47a886509ca209c1238d5124da303e413886300ae0e8c6dd8079249e0c04607821a9b77209c43180571b6e291c2ef8dbb1ddd36dea6e8dd129a135469368a9980ae0e8c045807902fa0c04a068a990435022e22e84550116375247ac5bd11e929565b5935729322da247ac1eb0c6217fc447889109ca29542dc804311ea2e545cc8b0717222e345ce8b5b1716131477a899d13023b2c5928cefa9c6141a47ac1eb10ca224444785ff0c6216e447a8b87180a2f845b78b1b17862ec40cb8d630ace424c32848f583d6224431885b911ea2f645db8b6316f62c3c5d2841306da3366262845891eb07ac448888f0c621c5443285ff0b7223d40f58891111e18c438a84e510ca17fc52a85b907ce010c66c8b1316063c3c57f94e32841336666c8ebf06da25846d68d6310164efca718b4499b3065c5ae85670ca226d463f911094ab295464ed3e51739295652a8b8716de2c6ca438bc294ab29549144c1d940e48d252aca55270523d65bb8b7f16b22dd447a8b0494ab54049d18ebf12c236b46b191aa94132e645cb874119dd250602194e28e2b2c5c5b58bdd177e2e0c1a3d2fd1d7d091e12392e705e32c4c5988bbb16fe2d9c97e8cde848f2c5c5b58bdd17064c7466c8ebe83d707ac1a3824705e2381ca6c83971046015c137c6350c6e4492123c5bd0b7209bc0f584e5104e49145788fc9048e41bc42f885d148e52b44a092111f4e17fc318876f001243542bd800d032e47cc00a86d30ace40144da8650848f209c0f58fc915e249141a385bd0b7209bc27284111412216c38a876f0f5a1e642f98a27001243542bd800d183a3eb44fc80150da63af41238942941317fc31886350c4a4d94a4985f3144e002486a91f30af63e9c908801511eb065c26285671dea378c32842f183d6139441382f110be216c3d78a5485e3) (q (ReplayFast.packedGroup 6 0x6e42c480a1062d031641380230cd22004378937926a60c54a8e84af29fe1a7434c8f49232208dc2de8589118e530c06243038076008c272835d0dc20d7418180f10076008c41390bb069a0f449bf8011002619cc400916507460c5a1a6c0f1060642ec1ae803b0046139441386350c6e4c14a8b8399222e177402e881f26e21ecc1a64799aa6a4dfc339953127d90e662fa91170eca0714a8b435d904e008c078881f1042316492283990f664492181c03b004613941ae83030dc3223c37b879d06990c0e1ae85b501e200ec01184e5104e16f440f882118b21d1c90883e9069a1dbc3d983030bc2162405486e10c6e50ec42f46e1a1b647cc4a58fa721aa24f489b434d98b2209c42d885d0c6e1154167834d2a3d0c0e18186e086bb008c413835d111e262c37b879d248a0e621aec35d0046209ca9a80f1103e3164922912486bb0d74078457f862a500a1aec6370c6a209c01193790b6a13942de881f10420e643d9885918a60024a8b87ff06ba500ca5583a31fdd0e666fa9192832b0c1c99083ff052e0f6a078c023104e03c40ca86690de212bc40085810bba0294a8e81bf2a324c14360419581e2008c24c84e5104e16f42c08585119e175c31a9305032a42ec411419580860e64576881b2a2e1ffc9f540f18046209c07881950cd21bc4a7f81eba322506a0cac0f1004612642da803b09ca16f40ca81eb0dfe208c2bf88650e8e0fa4121876f0dc20c0c2f085890e8702a438acfbb27c91b865ce8be116de2f0c5d88bed170e2c6c2b386df1ac6534c3e54303935e28345078a111c2e2314461830317222e4c5c586df1ad10c0e9c183030ace1f2c32986df032e2c42181cb5d16123afc5ba4243904e4d620f5c0230932065441385d701e2008c24c81950afe01e441384e50076181c2de85b50bc2160c64e81eb1036413a0f5c3e903d62f845b78bc316722e1c58d841325fa46ca0f5c3e924221d1c69189af2706283470b81eb03b21ffc29386bf0ede1f2c6c98fe083d7283470b92110eca1d1c181824303d6004c33a876f09ba1af22bfc82709ca008c01d860726d217dc2bf46078f624f2a2bfc82728621ecc82a885b059e206c361951f0ce6137224cc88f1e2d0fa660287151731065627280230b7a010c31a863707322bb42ff80f10b6a49b48ea8a3f1d9e0d74155803b09ca209c2ee85e1232209fc64e92110e8e348c1f48a91032a54dc5f64195935e4e0c5058a0f11f63904462801b1e261934325818f032a3bea1f4c715180903c601184e5104e4de407886690de24d4ca7f88230b7a3d248c89427111e214c0219227256618dc10594dc81e3008c07886350c6e0fa4842953887d316f407884e50046010c31a86370732209c9bc85b524da4d4c51f867300ea0d7631b86350bfe027c98190d512963e9c135835d0af50e6637f8823111e214ca6e820b219e0d36361867325a503c6011882701e20d2e3ce8c4881e300ec2de804301e2209c01193790b6a1394691926d26a628fc1838673157a45c491281d913b600544d289f9133e27c44b882e506d602a44468567007a034c39f87d5190e040a122c67300ed03c601188272a6a16d427286ff1046223c1808207048a03c42fb9252848b004418a8133246203cc8988583014d03c641380370ce654cc227813101e1022e51f8673007f19d483c403b8046209c13e803b0ce21e9c6178fcf1b3229a480a8a252902464453a941a8077209c011827d00760e5c1c6803f0cd21bc47e78f0d2a3900fe01d8023104e00fc04582450c6a18dc982834d00ba455c9b8881f06950d3625c9117013e1ecc7e14245904e0f449bf867323ae485c400885f069a2074360408b904e008c13e833d1b3219cc88b937f0bea18d431b847700ea17ca01fc38d072e0e64413802304fa13942da803f103e31641a5808b0bfe18dc04f800921aa252c7d3826b0af64c0ca9c835c8117209c011834b18b2509c42f805b28c100fe19e8023104e207c62c9245069617ca01dc827004609f42de8043007619a43788e2f1f9e547441184af1e92022c24c403b904e008c2de85b504fa139401d85810bba175c46792b3115e0fa498288232a2e215c78c403b904e008c2de803b008616d413e84e5007e18d431b83e91046215c429824504263e649a643e98c6e18d42ff88270dfe1bdc40d834b013e43544a58fa704d615ec981800906bb19fc00a434b88a2468201fc827004609f427291b7007e208c447876502920c0c121830523aa28fca2394ce8487101c121942684fb0c3c934424384fa4bd20f5cd230f9a285440692da82930834180403f8046209c40d8c5910be216c90b92bd08a6505c004921c8077112c6cc830d0cea0d648ee88af2955008e2d485b9007e07ac447889110ca1394413802317ee30145ce8bc317621314369803b02923f2c5c3834b285e19ac2de8b551f9e0f844f49343095e090c1cb808a8697008c0f5803b02922e1c4488bc317622fdc262803f111e219427288270b7a0d2c1cb808b0afd0d2e6028bf717621b4c5ce904d26860f845aa403b83d622440118be1111e30145d8856717ee1b4c5e184c509ca2e7401f8865104e2ffc99d94c526c61dc46d48747093e41044f285bd007642948518b3905ae1c241cb808b04a6078c24c4023807e0cf40f5888f11222194272882700460d747e58607285e) (ReplayFast.packedGroup 6 0xd4c0508625004602d44458865041e18d4318803b104e1e9415482f308863d4c08786910ece42f42c4410f8e32140c2e283a70916121408782a72382162205ac20f0142189431b86350c6200ec011882704f60ec47d29299016a51c42ee84af096e15dc1a687670d2e04a40a789bb06ba46621e8c2a924990ec6050803b004609ec10786310c4a18dc31a85ff104e0314a0d94710bba12bc25b85772332200c9c78bf71762377c48486d7069a27f43b386971032053c85c435d86120ce21a6c7a5104e1fcc1768061025254349a58074841f189431b86350046083c1a68353859636421a6c0a1041e219457442cba7763e9a107c023253a18dc011863504da3e94050803b04f6189431888270a5202d4257820e816b16242e280bf016a1d9c8c4869885531e9444b82f31c9d09b601186370c6a209c928919910060c1c6ef880108ee5432121cbf1177a2eaca5d8b328143008c3188625007617fc05085e1272202440a5c803014b2fdc5e18bb1098a0f42051c3a122fd028631880230c4a03141218827014251c42ee84b7095e00ec348939102960294400868f0146115c8cc40a3904e00ec3188625018a090c011939101421a4425785dd029651c42e284b7012218dc31a88ab0145052e767814b298619bc9a540a3904e029409480a300122004030868f0d160aa49b3845104d90aa6004885d21da460c16382a904db101c6a488031a19090e06286250c6e18d4318803b0046209c9c880a10d2212bc25b85dd08ee04ac030814b0626076c005826d25ae19bc747869b07aa5044207414b935200544ed89f9134a26244f48741293102465fe8c0318121d0404840a1804618c43129409233102465d78bc117fa2f7c601949917e900ee01d8631018a19a4048879d0dde39f468a82432a3d02460628669007618c441385d7232202442c094fe812300ec06280910f621ecc05086b5190902864138669100218c4294831527da53ca048c827018a19a4400803b0c62028404885f70dc102862d280a081e304bc2ef40a18c62008c4e34091904e18c42eb403b829600ec2f78625248100ee0a58091026a052c01d80a1245610dc3d38671104e3b1ca1d84dd0d221af2050c14b185e1e9c338803b0c6a18dc32280f1150a13749da869101421622048c14b0122209c2eb81358f4e19c4a3691908123052c3d386710076008c4138637012219141a984e515ea0b2c09a834c8597209c338953d156a0b2c85443538c6a18dc0a586710f4e1914048803b0046209c1a984dd002229842ee805d1d9d0d4e9ec9516829700ec413814b06ba0314334880106a650041d84353904e1e7442d886304861afc44b835308a90ec641380c50cd220041ae814b0076008c1d885d70bbe17dc8c880a51c6253fc03d84af260a486438e85270d81181e3738ba688ab218c30384550ce6547a22ac86308aa181c16784dd0d851cce36f8bea8e3b15fc60880728aff19cc33a807286bb052c01d8023104e031433486ef10021a441ae85f70bde0ec42bf86e10f621ad4a1885ef0bea466496686412622127403946e1904e218ca0393328aff008c1ae85ef018a1bbc413814b076217dc01d88ab18b2507442f44f9980a2ce46c98b9c87631ecc82a885b088622aa1aed2f702970d7406286ef01e104d602280110ce62a9435f817f0bba125c1098135226650241d885c502960452272c89721bd0d761ae80c501e318d431b8aed0cd203c4257834c86bb008c31a86370c5e008c2ff862506ba17849c8929d0cd218d431b8aed104e200427293c300e9139694e8cc9097613945d78bc117be319460144e590060f466028be1178638345d8435d86ba008c6c883998c6a18dc926435d8c6a18dc576862500460d7433986b100ea44742c4435d8f6618d431b803b104e0e6440083d109ba0d749da43d1895e506a1ccc03b104e1d94775435d814a4f1a01dc827007619c43d38af12166024631a863701210c0e98188051f49098e226857f00e9083e23b8074807700ec10786ef018900ee1078023104e00eca9a80c50cd214a437a8801062a4bdc8c885f50bde271c3d89069104e20041838529004612bc0069245089e04c445591c9227e0a6c34f403b904e00ec3348801060e07160119198807718d410780230e3a00ec27c81c50d62431c9d3809e8077008c31b86350076008c3128827089a4684131940924c5098e8c885f50ba6098c89f88aa841f209c10782cd06060d72166c669095e14a4166880086bb209c3cc4303841e008c31a8637260a545c334929c841f008c413820f2a6a0c0c3ce8863089e464c1ae929d0a524daa1aec6732a610c0e10780c50cd21a64a7f946b24a50b3618a951c841f18d431b820f01e203120dcd1910bea174c13182ed0aee54b41ec40f18c4a18dc31a80230cd253fc34e834d2a2e4b340f3809f18a6082c91340c580464a7201dcd91100a4c0a011c5b90b52008c27288270076031433887a701e20c0c31a8637037202449828871059a1cca181c7a70ce2209c9158607086e137456c86bd25560b3c84841b9818a03c401187a70ce2209c322941a81e3008c61787a70ce2209c7e48af1062a1c8c534809f27d9031601d802309ca209c07883030cd21bc440080c5037212bc1a686070bbe4c14aa180a50d8201e46268526869b18d431b9542837353fc34e91910646))) (q (q (ReplayFast.packedGroup 6 0x76e0ed81d38c6e18d40be802315e218ba0bec023104e05f49c8820e82fb209ca19802300064f340e2826503a60314001882706ba015c8ea88270c8205f48c881e529fe1a843368051047d05f641385db02fa4da21aec6f30cd219040508e0b2a390aa67c98b9284db1bcc33494fe82fb493c0be886284cb074c41381c5280a03120e9c0030046209c2ff8631018a12d41368bfd18062f7c0e982a90b762c6413285e1232217d40f28c090e820d748c493111b7e2e6c1ef81971f4220fa1aecbc11c5a53fc5b6870b0de6034c59b8bf525e207ec1b88d9a8553008c136930e84cb000c25a81da83a7008c1368d910006031425a882703a60d7418391230551074e011826d1b221134062826528060c540e9426d8006031425a86370c6a18c42ff882704da46442e981c50b7607941cc87ff20ce02ec0048dbf014e01440638ed90d42114471186c7281627cc6358803074f164c5e143999c5a53fc363870b281627cc635834c86bb174c2fa9191104e160c0ca41d3a322000c25a844d2a1a074ca7f835389fa3322136c003018a12d4413858904da05fa1a6c80317862c6c6cb8b6e8553543440042758cd223aa132c0c5000612d42c485bb104e244a131c18d1df508862518c572115074e2e99191104e074c13141db904e506a050c4d1093900ee339867500e9000e01181db044200ec05080570006209c062866b0bae17dc8c8904918124f3c34d422183b6000c0118af1029651447d2420fa80249620edc0a10006071492091910b0249440dcc1e51ed5059e33594fe82971eb462887228143008c31a86370c4a02841a980030142052c43288271be102860a586250c6a00ec01180a11b22059c601827b0551059e01180a1175e00ec5fa8631178213140018d910f5e18945ef85ff0da6159c8cc929d19ea19ac4ce864502cd02860a580230c4a00ec31b8635014209ec1e8414b8c4a008c44580230c6217fc001803b104e052c13d81b9175e158c5fa8bc117362e148cc929d19ea19ac3ab9031134238b459b89470c3d06e6001814b0076008c13d8631104e07140dc9251100619ac3ab903117ee2f0c7168712837318dc31a81b88297008c3188625007618d427185ff0006209c0508baf1b222f7c5fa8bc118062bc43d784c50da6159c89c84ed093e08844558c091c0e4edc8cc94092322191413281df0cf201446df89ba814318c431285ff007602842f0814a814300ec01186310c4a071445280a10dae17fca04849f10064e3c7ee8e1283732bc4926416793023a64a0440a190062ec2048c38b06b1000e05088272802028400188650046222c92c803b00de015c0ed85f7232217d417c81b928b901be43280231116209ca7d40038142209ca0080a10076008c413806f175e2ff45ef8bf51812000c048947718061dc43698e5913ca36a44048beb0bae46442fa91990d4e19040f284bb26223324a7940918006008c0378c09014200ec048805704ea4bdc8c8858125be4a74098c1e50ec61a82048c1310007008c037803b012251dc01d802300de024413d8baf17ea2f042628c0917be02844138b9b041e2e140e281db0bee46442fa929d0ece52fc0f286a10ffe127ca38833706c20d344b0816716da000c9a08b19166e347436d803d082213c4431897b0ede308a0b3d1691d7e059a1a6cb8517ea13146d68e4105da000c9a08b19166e1b6c7e242ed96da187c6b1816799ce2cda037c0a10076008c41381db232217d403781c505da015c2c08167253a079432094ff0cda4c44a79416780de00ec05082ed0b56076c8c8827f0bc2008c13a87bd10062fdc5338af715662f845d88bff170e2c6c5ce86d7070620640cb8c2913f627f44ff8c3911fe231446186530a7a158407186a70ede1e1473e841108d211b41f288cb1272059c60b40e3897613ac0714275915609d2176c1c503b6464441382ed0876160c98542ed80de04c60e2830703b617d487b9191014200ec01182ed026216ac2c19321066a077c1da4131889604c2176c023104e22ac4e38c3510be112c62585a30b562b02037c80300dd0b5617b81df04a508fe6df944c80df00ec0ed9191041e028402b81c500de17dc4138bf717862ec426286d724a21d9ca5f81e50cde19b43ff86a113d2127ca388dbf066e0a7c1b0881913f6260461c84ed14be15646c6406f90062fdc6028be11786531436892510e7a4d8c0f2806e841f008c0ed85f52322028401d8827041e10ec1fd823f038a5044183930b07aa161c14b8ad50e361a8494e423f8876209c44b885e841f076c2c08023014200ec413820f04f6071494e900d259a1a82098c827067a0c348e990350f4a1e8c09885f2841f008c050803b104e22ac1079199060e344c4e388011bda542c94e420f8142209c42f41db81424bda087c66f03b61a6a05ac18f05c5028601d80230c6a18dc31280a1016a17dc8c885f50aee043c432888b06a60be4154844326e601443b3829b090a1c6411f8a4a821f189431a80b50bea15dc8c885f70bc20284011803b0c6218dc13d820f1f4a2ebc5e08c0917ea1e9415482ed021e13145cd8e4f0fe62e141f388570e7a1d9c14d883f17d60b5450586cd1c71083e050803b004609ec3128635016a17d42bb91910bee0e643d282ed0fe606e63b3929c821f189431a88270f4a11340dc40b58c4a18dc31a8023016a) (ReplayFast.packedGroup 6 0x32dc3d9c585265504be18280e5025e32dc05392c5016e14c403047ab85e21e745f186f70cd21eac5968c6f17221b040f787a10ede0cf420f836b042a43d41d28b0f2636034c94f88448f5739243ec90308f331afc3f9952704291d46606926f1085151e4b5897311a6013c2a3828a87af1dbc3b88863104a2ffa104c20922a50a5e50589a716820cf45448847108617942e78117100620245cd8b931eb20a5c1ef90f7107e12dc39e87210d3219ac9c44297867a2a2418388470822210c3b7928907a60f5c3fd882d27aa4f840ba9525052d1d3e734939510891cce18995208e474e94030471d81a629b238cc74f0ea11c4e63f907c8df319ac89546e392f631ac8c746e18a061b760f280608cf71fec00981b51e45191625d8caa898716f481c8d24897f12fc2618c188c7f179ca4e463797122ddc5ac8b7b167e3ac4582463588ce11a416c8c748c63060c31241ed84a2093c17a81ec8c5f19a465f837b087e312a312c63f0006190a21bc437180634845ef461f98062fd46168bfc80ff000c03f420b84160bbc128460b979e2f745368bbe8c0f2f245eb8a6d177117ce168821a8ae7470c4ac806081eb004407a456f8ff6134425345638ffa1fec736820d1ba5158616c84151fe9153e33486f30d31140e2dc85028a0f549c3f945038ac2153c5cf85bd163a2ecc061805d0b6a16a45f181972636141c5b892e9071a2cec19a850306fe00f487b8bd51e0630345c485e50c9a26d44de88fb1186041460f8d1c8a0f153c2da931b0ac616f458e8d2501a6153c5cf836d0b6a2f8c0cb85611766016c02e85c70a060e8c59d803d020a23dc6128d631712394c70e85292979140e2b091d50d2216d45f18d250a9e2e7c2de8b1d01860cdc41186971152141c28145638b6a2f8c692854f173e16f458e84b1181915862a78b9f0b7a2c74061805b060a473c5b884af23aa16246a58d25181a4c6c2588be28a9f16f458e8bb30186016c1cf8f551dee301c18291cf16e212bc8ea85890bc2352c2d48d2524d62f8c7818cfa8a7b0e7c77b45038b722fe402d85030a9e16f41c6853d1639153e3ff80c323b60cd434791d88a7b2dc407b8bf91766010ca7190871675141e2c58bb30e02030c3348f55173e065c283869920621a6c2578b3b03ba473c4d6837f007a382c29e8b7101a6041447b8c2518d6358c5368e528a7b19a438090311eaa016c1c68335029e029c072954323fa01f48f08caa8a0f3d545cf81970b16191c38080c30e7a303498d85070d2e47545ea8f030bca12c43268b7113660e341828a07066a0f7c41f4507818601746949321095e2e248e790f3071a0d1c5b845039766131434c90310d36127c25b84af1676077403091cf135a1b6c06185bd163a065c1bf803d09e225ec4c28c6b1202463c0828bd5018e4fc227ec4ff0d3201f416384fd0fdd13fe34c854f0ff213f627f8d3c89cb0dac0fd8c431b651306183833521f2030c15280608963191c2c58bd51e0617946f444a38152128c080900714d9128e72980bb26a64de433989ac88ab000c5bc41bf837e1ff43ff95190d7e1eac467800a889b214c42a818687f73e9c8f98a2707f6254c2bd860119ea131436985671a0226720e1c82500061cec0e19015222a01f403c91a6887719a4400443790de483a207d5251d5510360b281630685101e0f2869a87f7003497943e58f5e19ea1f0c6f520610f460f08c5485070a0c1fa43b1801a002400589a887331e94a11435d8a0e2e721a7c6ff1b050c0e48b847085f31d8c3f942f18cd21bbc35e42ed83de231a165d45517b10a5e0de821484f7301436886a884df06d410d42658cea28ca0a2c1451f3508fe14b8276841f0f8420a825d1f7a3ca2048c3050121076e3bb8f1c83a70834913409181c202420e2c74505c21f320beca9d20162cda0b3c16718062fa43718bac82cf059c3998bae82eb19a481741678dba181a0aac60b210104d637886692a2d04c61ef8f4681e300b447940b58ce21bfc871409f890a122c8ce91c3054e0554206406f871a0c148ee40238ace13046b380b50ca1000e00185b3026a000c0118827013e219444581c502ce1f7403781310962470c2eb85df0bee464417c81d301e104c609a809f02ce01bc011888b10ca209c3ee81c523aa05f43d185d723220be4201813082cf027c0ba816683a704d400181d31a3d05d631b8635026a008c0ba888a82fb027c03781350046222c3ee88650ade05f40e9cc5900ad05d63d282cb28ed059e31b8635026a008c4458865104e51dc42e8443059503c607893f9069e1222098d431088a12240ba85de813f000c0b3809e818b2e141768b9a813f027c8c885f7038a008c0018135026203143b381da813f027c97b417d826a225c001882722b64df42fb919105f2347ca1840f181e250c204fc00302ce027a098c6f904f5027e04f81350006031438181c50616448c05d91910296076a04fc00302ce071431b8635026a000c01191d502fa027c040800b00720bc40e9827b0a1215cc030813104dd076e0f286a083a71e7462f417d838a475409a8003018a54343b38e08826b000c09a8167896a03120a5c051230d04d60e2817d03a6076c09a91910046052c02b81672539052e0be802315e2052ca2893ff0605076e97b81d382fa074c0ed80c5232217dc413866b1cde41247b587af0fd9)) (q (ReplayFast.packedGroup 6 0x4892058c6f718de04bc2da80b115ca39244329101048a130c2f088a511d6209c5ce85e5171e44c419648eb8bc22c6c2f29253161922962f08bc30bca494c5da48278bc212e42f287150c7b494c5ea44b9981a49fc25c44c3825e16d405891010dee39241d18ae5025e31bc2dc8043098618f46068bc5163a1e661a38b888c7b544431e8b770e2b31a465d463da36a32ec6d78d62898721945838b9f171a2dcc30480d319fe28646d68c7f0c7a3ec2122c6f718de16d40588ae50746392443285ff1db209145838b9f171a034c2dc80431f06130c2d08a89143236b463f83490c7b3bd40f784bb287e1b0a122ced90dee31bc09785b501622b941d19101048a30345e28b1d06da16e40218f83098616849938b88848b17fc7248865196a16d4572863d0dee3924432812f18de0914a8844c38c7a0c1c41788010ce6293c55c4245943e230c50c8dad083e17841b681971b4a11a489483df060e20bc8d88eaf1002189423b8244897331a465a40b18b6a04bc37b8c6f0162000c24c888f0f3a16e41b083a50b520c9425c8b9116c62c3c5db84c31342251c6b18b7b1052421475d8c4923f6113c2a68624898724bc6cb84bb0bfe1cdc1a544b98006128e2f28320864b2c6c59c8be1173a2dbc5e98bb11786065c38e803d01a64022190c809179102c637b8c6f0b6a4c6c09785bd0b5216e41908325064e44042dc85bd01622e7c5b88b3b1a4a2c745d984c31522065c01e810511ee30946b18b890946449a058c5e51b7e16a42de80b1160e2d6c5928b8d171e0dc40698609065a2a24a2f8b72865b0c1c417880124d219cc4f840b18bca36fc2d485bd152202c45af8b2116062d849128609258e2d644179352816317ac2f685b90b5216f418c91ab0037107c65d86091432287450f88fb1b5a31fc46288c300363c446d28aff14ee2c248cd81fd1fd2233447488b50162035c7ca88d8864f4c6c58d8b3917c22e745b78c0d24fe2f0c5d89167032e0db401e80d3198a39ea192c5a90b721bdc63785b50bc24c6c0978325002619cc82f81e90976125c26b805f054a16242bb80a906521e64400876f22020c9c5ce8b6f181a45545e143278b7a16a438a43258bc20c943fd867503d2017c25c8589017627a455c9076864b3c8c8a481b5053a0a9472e905e864316e42d4812f0dee0c8440f832706620c941518a3304ca45240098f22864f04bc190881f147e16a42de86f718de16d42f0832d0152209c19386730cea491a193c6f718de16d42f085bd0b520c8440f812f147e0cb40548827064e200438ad1010bca229438a8f02914b16a42de88110f6a1c56417871490e32c7449e8b888f6b2f545b08b0d171e095c1b687b4904f2c6c5ce8b6f181a0db4413432d866e476c184858920be125ca8e43218b7216d409786f718de208c1968321114a21c48638ac90026125c82f487190e2017ca16945c914b17842c44871a9da14aca2e91172a4e0bf23dacd8117aa2ed45868b8f165629f401e8879198a065c73d47ab9c823da214bcc7f14320a5a370c4dd23c601f437045a19f023b4c9ca44c194fa2ed212bcb61083e2e3a097c5b509820bc43ce86f7025e43d41c6866903ba3d9c2d48757103a05843b7876118aa04ec39e83a506c20c240ad869d296a31bc98d87ab0f6a00c42c285030c820ce4990883107be1d3c2e38d351432285c50e8a1f0bfe23ec50389d1118a230c00d93b91aaa168441f85eb0e52125429f8513131a013c12b88dc904f4c6c5b7916724fe343c9fa47b58dee31bc26082f10f3a04bc0ee8f6726361d5c334876f103a1d8434e90f5074a0e341b08c550f560c240ee815b0b0a140c320833926421d3c41883df1432287c69a8c7f118617fc2c78b0b171a34ac5bb44c1898219a437b812f03ba1a7418494b51a76004c63784f70b52478c26e86e18f3e47ea260c12f0dee207c87a412f8dc2226c4478865025e19a437b94bf18de324425780610d32030c8ea85030fb216a440f85bd0b123c0c65585e100a212ec2608335060a21c454446e1825e19a437b8c6f255e360c4118cf914061ed425d849709a2135c6948699065e1d9c3b085b50b12475469e85e1104e47ec3b7879d26361b84781884310e3286450e8c7f118a163c437cb0b176e36d45c6486d978621b45c6412f8cd21bdca8e830b296a16a409792af0f6a16e48f184dd104e0854a8c4827aa4e34c23dac66920ba0bc2097c6690dee54740978e0a8b432c6c59c8b9d0b422e1a258cc0d173e2f8c5b88bc509622c72167c8471432285c63f8a070b1e20fc5e1412f8b5219a437b951d061652d4167807b00f204bc3da80e5042a1b042dc84dc825f0b3c03c807b111e16a433486f72a3a0c2ca5a94bf0ece018434c84b309ba3d843608215299204bc41842cf8b5219a437b951d061652d4a5f8c6f103a209c167876700c21a6425993051cba216603e82fc904f1afca8c87a100112076178879f02690b3e37b86692a3a02dc44785a9061652d435d82cf071a0e9410a80f32a4a029c093812910621fe63ab8734859f1aec05b805d111e19a418594b50dee52fc637833521ee053c8ba80a70ff2170c45980f3059e4d323fcc4dd25a601f42ec82fd10621d5c72e47ed87ce20fa3dac30b024648823d5c2f10f3e19a437b86c11ba22edc3d58b63255e08443ec86991b9e0c141c694cf01ca) (ReplayFast.packedGroup 6 0xa404085c1051648240018ad912a60ec4300873f0cfe252c449857f12b60ac44d389b513ca3f1c3288f4d0f96209c0ed818d1aad0ac600189530b5247cc0058009001a391463f880d0e3a3eb468189ee8517170401e800b001200341358015007204d44b886df0ace16a48f98033002e00a430490b70e1a0ac47b484a11aea286c50e8e17118a0a2c3e981470ca20b6c7e842b18c121b7c2b3897b1302390464689b713ca212c0a3828b1ec61f4c3e588cb05611c36885897b1f6909ae13585c18b7a4352135c5a923e61704904826b129623ac86d871511e91706006800b001227a400189530012002c00685a923e609ac4a588eb21b616d42de8fa714f24354442857b8c0237a2135d31f04d60eae2dc857a84d723cc2e088eb21b654e45138081001a002c0048021122609ac44e908721aa0eac41145c18102003400580090042244c13588eb21b623cca9c8a2703f6000c4a986c70e1a15ec2d491f3098a1aac82289cb01a6242486a918f0b823e9a479c00d001600246ef88f30e02491a49cc6250bad23ce040800d00160024010891311e631bc7d649138e1e3252479d20911e623d62da8fa691e716e42bd85bd21aa0024005800d0b5247cc13588eb21b600e43049095144e207492448eb9c8a0204630933090f70e8c00d426f84de094a0eccbc326360762298c85b10ba18ac52e452b96aa21ec5a843d98a5614c433343d387b21ff41e94871860a45fa193ce4f064e47ea413c7451fed1ed6208947c8f3319a46558743a2c61b02371c37b09b2083437a86692a32074c7fc951d061e335c86094ea8cf712bc2c480510d3d18f656d800315f5181e304860116e2000c5b0457f905253ea25cc6e31d9512c617286d30ace00f40cb8653136a26dc4938e411c2e367c27986a5214511de3bc86d30659116e3098e00865b447c52f43278aee017c17e42a9904a369a14bc843151226fc3b783070ce220b46288ab11c1629a2122c19716e504f612e83bc80f730343018bd280774c545cb401b8b6a04bc880803b0b7a16e402186f700360b542d484990b6a04bc637807b1e0649fc2e39191235617fc3048b9f16e22c7431e879880f700ec2d485bd0dee208c4328499006e16d40978c6f027a076403d928683b3076458d407b8dee31bc2da80370932208c43285bd0b5200ec09e85b90086006c16a812f052e193403d8a1918fe02c640485931622034c5b2407b86322a24679807b04ae4644122882f083e4464196407b80f645140584297825e1bdc63789b1191a20249d6413d978a2e345af886f19ca32d201dc01b0b7a16e402185a90dee208c43284990b6a04bc18291f52a8208342b191c7082219cc12880c7115e1f8c36184bb25a6177c781882700764a1c8af91b480772f8c5db8bc70c0e311200dc5b5025e440440886f7063231bc09785b5006e126441188650b7a16e42d48a3f0076006c1828f03052e2ee45c68b29063e2e84437837f007a065c372813c852f1bdc637812f193a204437b831918de04bc2da80370932208c43285bd0b7216a451f803b00363c0c14b82a90c9a065ca8842a9860a26d44d888fb18fe32344238411229632dc10880c7146638f405488f4852f0c1459d8d2d163a2ecc1bf8197007a193409ec9b511f601c48a08106803712c48808f030f6a006c5c68b5f10de33948a2401b9e0601ec5488325052e31fc2c784bb0552285c50e8931118a173c326864b0a3604f40cb801b16050aa6a658cbb0ede489435e4297936a28643268cbb0163065c581407b973a2c1c5ad82971b2d00fe5c88b63161e358c5bd403b8b5216f437b882310ca12642da812f18de00ec3b7879f0f4200fc0098673001a01ec183830522ca168425d80b1108a28646d68c7f236a0aa45c88b631b4a2c3a154c6090b1d07665ce84b916dd02c62d08be3173e2dc46068bc5163a29645c4407b947e16a42dc8a33100202a42c1882f11d6168415491010162211450c88fb101223ca01fca3f007e16e42d48a3f2a3a3c8c1849269042219ec19b882f0e860c9a01dca3f0b5216e40ec803b0d7e1af4a8e929725a613741849269066601ec19b882f2186160c2ec41d98b52004c3398aa50d7e125c26b91d508b618940ec87fd060e4cca0ecca3f03b220042c1882f2582176222dca3f0b5201e410a830511d6160c0ec403b8cea15fc01d8077232502c65cf8b7110e22f1201bc12f0bc202c41c685bd0b52116c51f847711d600da479cb1b16722f845ce8d73176123ae54a92c5196d00de058838d025e116c51f84770afe1bdc2d485b90b7a126418285b518de3c0c45288eb006e374c22482111466030c40088310f2a3ab439a8159159a0a641994037a55e2194182838d229632dc1088037018e28cc05488f311ee323463588430b2e1dbc25d8aa491e723d448985e516362ce44798b9c92272e4459688f3161d23d65868b8f165623ce1bf8e5e91d73bb460648a5976e2f0c2f28bb488ef02c41c6812f08b628fc37b85a90b7a0c1407794df06b61e7c108803709ae2a9222dc0b1071a16f42dc80430dee16a4957886509320c142f085b5025e31bc8fa9541041a471ca7884110302479c063845b23fa11dc3618f030976209c30388471dd9181e50c8c7f1012181a413cbc3232a31c42cb44c38302452a058c5a90b7a04bc0589490848b0c1c417880108ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e47f34c1f980a2e7458d8be1117e2ec2040c56705ca28ac4f289271c8202022d8d413226a2d022d7c5b10b5e538a608c3050616484c3a14c0f8a1e4282009c4dd002640545584b7d968a30ac6f54623898a188a59fd08716892ab61ac8357155a003c10b4af18016038421f8f0895db2c9c5948cf516612ba62138c32814f029c03940e5801618943d28c48806b039401a4ad987460cd256ac2d105861fc227ec4ff09fa1a6a564c82911264562560c07929992af63818d0a95730bcc91b4259a27a371c12c4ab5860a4a923a1c7430d792aa620c8ca11e5a3fd2460c8c1117d26b60cb836d1359273e18489ce920b180453c4903a0da279c51548b789b248ba315c7211acd098e32682630c950a2e56e828a84b318ac0054121877e0ef47ca81211206241445a8259116d2a765a28f050c12000c5ab4a9981a60dc46cb8da31e492a1633483a303c60f8412982a115092a569d7869e950b078c82d49bb8dd626ea53ecb7b16e62c145918b75152212c253cc88d1bd129ce0c28624804f13140134a69898a0eb2530c8771c0529763848d8294b3034c554871c80e301c49ce44fd89fa0a7417e4a55987630c2529c4bb22d11fce17e87f294a30c241858072949f104c7269169127e250c6d6891718723ccc1de94650c0a097c25f4a4b8bc2173a523c74504b61ca251fc0bd07160cd205bc0b700e518b6315862c94571bac8524a2989760dea513cd6f1bb63782512c0c7004128561be810502060634a0c4a0990be217492789f98aaa18924f8c701255d27be45f81970b9219424f4cddb1b09276e503883e92af21a4375837f05ca0f9c20c8cbd12ad273e3fe830722a1270e33587571e55141638490ab0d3a141402149bf890e123416282fe937742944d7cddb1c0526b67f688be8c5b18b400549a994be36ac86247ab8f5626d218ac31500e5269626e91e319e1268e2a881830015267e00986751e45262e0828107012a02ba4c4d5190d823c8c982950692e7004c00792970d6e1a6a4b8cc3b1b6525a62c785950c0229f24add3e7176116be2d7804292b31de4862490f93ce192a45fc88d0ace00e205cc0b900e51d463a88bf691430c141c690ff00f2060410b914a8f6f43d418293130f1643fc04e93b327ee1e86257869c8f1719a4694869b0a6643ca3b6c8a127c51dae222844300150c0618080791b6d1cb634d869903ca12dc0304723963a1dcc58a401d803a294a35dc207038d08ee35e823b0d8910e602e805b080a02f491e876c85ab302c5e0802117a1075635f95190f6d01d63b98c02803f007c03b85330a6a448c702839b00ea081c0ea8675038e0b543b2872d219e4a7216ac6fb05f6092a03ac075003e01dc2998e0500e619cc050843901820cc4021929d07361bfca2c8ca6849f20ac0bf4075803e01dc2998e0507360cd419980bb03aa01cc3d0824e80e701cc03a424f8736007c19981d5066a02ec82380770a66381433980a1093a010c25d84d72426082c005824f0eca30bc16a8ca7100216d4aa08865105a20ac78192a1236a1aec5878b6316f6523c77a46bb8b1e31fc50c8847270e15ce40480b116ca512c5be42d5803e01dc2998e052539066e487819a849f0e6c00d878b0b8901de1cd8ef723861c8a00fc39b0ffe0c2418588bf2a3a007c03b84af0a661dac2b980c10652093a03bc8bf003e0c2c18487ff2a3a0e6c702876505f601dc29a80a10b120304194950280ef22fc00f8e050eca1dac18583090ffe54741cd857300c2030435d82d480eb01dc03a800a917f1bd43d0c6ff25391e566058b1917a22db45c28bc10c263a1c766401f8f2a0ca418480c3018202ec338839b2a3a093c00f46bb8142010a127c533095201840218d16803f19c4871801f093a028435d8043049d1e5633887a121c646043ca443987360cd445f805108711e561cd9173267222fc3b68795003d1e8637a86fb073645cc811876d087314cc2c44125905604942ee426fa33a10e424442518e1e16f4883804304de09423cfc7a10f3e002a4aac61317a5254e338901092972dfc5ca8b671ac62c4a49ec89318f5244e41585d7119e189452885332a8923d60bf8fc10bb918a644a862910c123ce6478dc891d706d410a47bf988a31c471e470d90062e72361cb9f00062e3a356cacd0e7519fe4128731104a1d7c88a873a8b8318ec31c800a8aff00b4017834515050af642182bd108d128638494488763002c3158df2875b184c93943ab8dd632cc4c08d9f1d6e13c2181c7bf0f8211ba158c45300150a2e5dc8b9329122df2135c45d10ba155442f4219871a0cd209acb151bd22da2040c6ad1ef63da201cc1970ca500ce3b8950e802f07ec4fd8c390db21aa200ac6d71b3a37e2006c8871275002e9838009802e002c004800d04d600546ef888111e900a608e818b082e1854068830311bd008671e86131e5d005e47a83ab0b5247cc0058009001a09ac00a8017144e1b4c01092090ef20862010c00b001200341358015002e289c2b385a90c8e47cc00189530c02463c63f89b50c9629e44f4401780160024006826b002a159c27385a923e600e40108081026a25c436f801712d21bfc626953b0d862af4001876f21ba1cfc4a987cb29ba27941cb83ad18fe436c38e90d4802f002c004800d04d6005401c813512e21b7c2b385a90c8e18948f98033002e) (q (ReplayFast.packedGroup 6 0x18943188af1242a395c08a823904821e8490c43e5904a01f403c862507c929e64328f8f1c0e209412c443988722ce2538cc6b125d26fe5e98be10c022f0a3a8c07b0ea1118e4328eb5242104262d485bd0b6a14142dc8709021204943ab8a7929b22194231893d0fee29c44df8bce94e329c453e44638a0a29e4a6c88650cd6317c2dc8109024a1d5c39e918511ea46bc66b860108c62bb418ac3151761118e4da89b318fe281c9c785e508c529e62dc8109024a1d5c53c9211230a23d48d78cbd19af2d1c4058bd2997b18040e18c7f136a2bb41fd8bb095db18042b390710ca217942e14a798a0a16e40928757075212849358a7917ba29f65e38bd9174a2edc22d8be294f31d5c09285050b720ea4250926b0fee0424538c9bf14bb2f3c5ea8bcb174611dc5da49bf90162d445ab8b4d1686116c5a243b196f20ec4582494b968e2cf45a48b4516820ec458048578bca22fa3fbcc05181a2fdc5e98bb108b62f0a3d7cbf717a649bc5d889a917851eb62de8b168c771fdc59e40098b82527c00445db904a224c6f885db1bee18ec00445db904a224c6f8885b10be1eb422280088b872f845ce8197163514162d485b5021204943ab85b90b7a14122abc8570aad16be6b48a8f1d3914168d78505273e202c5a88b47169a2c7c58084b9168514166028bf717a62ce45f08bb109722c6a231cef9107d11362318b9c87f72e945d18b0916ba2e2c1d8c5e512090c564058b4286172ce4165cbc31636421c5d841c3a7564ef42c98cf501a62c22089c8251c0e114c1d841098b6a0422088c6ad1b5a31fc9df8cf5129504262ed8307060a0c54092875f20921d5c33582cb0746538c0f185050b86297438485af02260424088833b10ca053c0e1876f0f5e1eb422683fa8597176c184830b00e60c1c1828315024a1d7c82487570e7a030c25785890b7a16e42d485e100a2055c4df921107d21ab419282cb14163b6c3f68a7d16fd26fe1cf8893137d1ab65488b07164a0dc45ad468796f62d8c5c88b0f290e2eda321cbad174a2e845848b8b14f22d72165cdad18fe0b2c75993bf129613144b441c783ba071a2f8ce0b156201ca2edc66b14e20c52246c61316be107c5c643178daa272218ace1f024a41243ae87570186140c18a853d073e470c99c83050b720cec2de94570d2e1a4c2c48ca70bf616a44328f032752286463f8da92756444457681fb1b661aac3bc925c862b04948248757062a0c141c6942b0b6a22a44114315a4ce140c39e85a10b6a22a452e85b90b7a515c18a85a90d0e0fa450c8a1b0ef236b470b93351d650c565f98b7f17962cc45898b9517b20b9455442c5961e180c58641bf981a2e1c5b78bc316722a6458d4129891a0b1424341258ebe0c54092882b0cd60f647058cbc824b466433585db0ebe0c541ec8cd7232217c4415800320921bc440086ad037e0c5c094940d0b5204943214cd790563f3c7e580728d5b20ac3d486ad2a31049609290488bb71d5c2ed9184999b1de46668be08bb7000c3ab85f1233216e42d485db181a2f845fb926f199b2f0c5d891131c29176e92a882b0ebe0c541ec9049232216e400187570be249ac39e8cc50bb6490a662cb8916ea2dec23b8b768bb71de42dc85db1436385c405939f22362d0a2edc843183617fc2ed85a90252181c1b180728be316d48cc875f062a0f642f8882b209219ac8ea80c30d2e382c03983091b1e0ce265ec64100e532d621482db1d11327636a86d3166e3e7c5d748b3825201ca23fd0f5016e0cd21ecc82b095e07aa18ad049025620ac3af940e8627161ca7e919085870c4c18a423580161ea4459409d993a470c20183571a0611fc16187890c5a09648fa8e61046a21841ec87fb104a493c6e89283013a0cda64ec357090a0b0c199823523c9325629a8487090a055c150806098eb162c323860118ea49e2643c7ff06b6070487f42c5858a4792642c01f07c131ee1838e1a98eb000c5e74c6981824cb262fc82d1b31316650b884698a71dbca744c4d880a120a61ec1852a3d23d69cf8be08f774c8c5ff476583be1c5a388c003176616f402192a1000616f458e8bf916e2538c59d90871a491b265ec8f8717c51a0e38783a9113a0bec2dc825100fa393a2becd2f19e515ce5ed8bf117560cb45de4497a5fe20243dd423b8b5246d2110cc01187a301a0efc5b50442000c0ef91010b5246d44048be917de2f9423b85b9174d0886001926b03be1d1c6068bff17da30145fb86c90442072493683a30b5249dc93f8711117a38ac9bb422183be000c2e385a9180a2fb45fb86c917fe3034880874724ee46d42738d6f143227046d486830aba08820efc0030dfe16f42d485b90b6a010c936887b1b060e8c7c187470eca49ac454820b189623d412981df07f24a8411d8bff17da30145f08bb116de2e1c3b985670dbe399211dc80917ae2ee4930857283bf077c1858e3a83bf310c0ef9191000601cc2be8589217e125c2eb93ef047515f68c880c30b0a0184a8d857d0a6d23d600182f50902464462181d5046a0ccc19d87fd11e9310e3ff8e3b1885312e69f847923e907b64cf81ec8fef2d0420f8b568c0f2d8c3038b5e847b1afc11e87f682f305e42434c1186123042621c6730cea01ca61ecbb329322fe21edc6511bc6365a13bc3db203e09da61dc77929b530d64058ec29847) (ReplayFast.packedGroup 6 0x36b4141930f253a1b1c3fd84b50b761a7458c81e301a62ba459b82251f610a0e6018b85105220b44178c0918162ff45e88465178242343098a17143a23141f28283175d0f9648186c707ca2db45c2882d17fa300c4178bd11052302c2328bc1211a286463f861309ce1bac0b38b371112365c58c48898ffa1fec444490387ca2db45c2882d17fa300c4178bd11052302c2328bc1211a28744628a1918fe285c3098c090506365c5d78b190c9e22ae2db8bde9113028c8cc43e5980611941f246e397ea1fec36386eb0dc50f965c2882d17fa20bc5e8882918162f048468a1d118a28646d48c7f142e184c3b98c090ff6163c16a84bb07ca1b1c1418baf15f21bac5fa86e3811e1b02141c9d1140e1d043b98bd114c62bcc2dd85b316322f7c780864d0c7e20fc405850b032e0a0c39443e5970a20bc5e888291816184c4168bfd211a286463f858f143a231450d8e17142e281c60487410ee6298c57993770f960f945d785bb0b662c645ef8f010aca193431f883f1016065c14483f487cb20b45fe882f17a220a4605908d1436385c06384bb143236a457c8bf507ca2cdc1bd929c87cb30244168bfd0e8220a460587731b262e6c21a83e488cb2e144178bd1105a2ff44148c0b1812300c23286e30b4e16945d7864f17bd1b8e60185a7175e059c36986eb17ea1a8c41688290ff62cdc04786f50dc6111c0ea464f8e821dcc30189e91ad111962d3929d175e2e144148c0b180630244168bfd0e821dcc4178bd11112211450b8a1b143a281c70b88c50b4a2f7c78086030ace22ac41f87d10c9e11945cd4889975e2e144148c0b105a2ff460193d11112361450d8e17120526b626c8cc892070ecc455cc090e82378459b8e73233122264178bd11052302c43cc603076521de2da85a90c491f7e5f0856718091e863788f3717b11dee89688bf16591dae36d8a4e8c6b0dfc31a4765911a52a2397cb7d169905164468144864b1ab4192467f999a3032333c88d29c1196e42094ca8387162c0e1453190ee30ea295c879155112c644689ac88c722344814131911a04c222fc6d1193910e6528943686df29e492c431188c64962154c76500fd090643c8ca0825b04b4a954239911a28aa0e3c309038d06de1828a3e826f1e9c15440bb861e04da039c0bb00e5049e09380728247048c039412d825a01ca074c0e900e502ce0598072826704cc0394137862201ca049c09300e500460088136801f003c09b40ef801e03ba0d1cb391a122ec2098c37f0961038658d8b3919c22ec205fc0e1173a1d5c0848c09111202fc6028bf70da2049439e85ab0b4a169c58d85c317c222ac5d883830ace20644fd89f313fa385c64688c51ad21d44328876f22c1038605f85a5017e1d5c0848c0901c230145fb86d1024a2f4c57b8ab314ce412409d875d0e7a19ac5f0824124de1df43bd81a3104a20042f185ab0b4e2c6c11c8bb113f627f42b38e17118a1f5416b81b70bfe18e4328876b0312063460b88cb05c22ce4403813116a906de3ab926f0ede06dc602424197c2302436885ab0b4e08e45d8900113f5068e3ab8c0901c23014824875d0cd61dbc93788251002068c2ff81b787ae271c412866b149a19fa0d1cbe1181216ac2d38239176227f44628dc482630e6c62640e190ca3e3c92c8df7104a1f7c75340bf8eae04246048bf7178602fc58d8241026222247c78a7916de20943ab888910ca41243ae80e11be218b2070c5fb1112068c43286670b6615645d88f89100e2ce4070852a826309045e18109181202fc58d8757180a2fdc824875d036e27cc635813116de0dd4069801506dd04c65fb8bc3048204c46fc836f8b662ec2098cbc3017e0424604812517ee1d748248757180a06dc4ff88c313e632341b78411232a20942208b9d251e0c143ab8c05209219ac06185f125d2077459c8131067106de6048b1b0da24634a0581b717390dbe0638109181202fc58d8757180a2fdc368836f231a2e741f2cc9f23310dbe5e180bf163603440848c09024a2f4c5fb8c670482191c3ab8c050da22bdc559873d13f627cc70b8c39191a2564606882507ca1f2c3e6843914be0dba21cc2ab05ba18b49118b9c86df23744ca836e87cb2fdc3b783d70cb614c21b7c51b0ad109065e18109181202fc58d812517a61d5c6028bf70da22bdc5598a67209204ec39e925917c226fc12088ab173a170c1c1918d185227ec4f989ff0bc6385c6468c6b11861d446338a6d104a03441718dc10f99090609289bf17c21d5c0849259178602fc58d8bd3180a2fdc824875d047227cc6468c6b0ea229b46cb80c716de340c8cc423998121b44a0581b7a33203860619338817f1d5c602810918122fdc3688125209216dc92c89bf017e06dc070881923320dcc21c41b7817e042460485b7024a26fc3ab9259180a2fdc3688b9d06de2064070c9f318d616ec9c740bf96de16dc084875701c222ac39e9049024a49645f082392576209433580bf04821dbc42e844b08a6189463e873b036e4cb48cc4241980a30245fb86d104824ba48cc4241973a2ce427c83810e5d08e66028c0917ee1b4493787511436466470b80bf25d213e2070c5b70eae2fdc602904901c230342dd8ccc81c302fc0d0844107ca08e48f4800b01c2395c0c3921902a235ea11cc3e5104a19ac11c85511992117c40042398722))) (q (ReplayFast.packedGroup 6 0x537a22ac38d060a0d5c6308181213d093e1c683050422093a1fbc245071a16e45ba801b170616d45bd85670b522ddc18280130b060cd498983df02ba0a8c8c88b79170e1804440864b1366281c41f87411dca2e04378866902f90f66182827d100219cc039424f86ae31840f6c18101dd004e2da801317062e1c122803724f9004e5bd81ed1712093c00985eb170d093e2f68b8683db2dec00187e916f102d637589c880272e1c2dc85bd16f617945bc8013164617845ba80b516b216a45bb933f03aa11545c081ed049e16220f6c24516f617945bc8671105620043b787bd0bc229d44898a510de20fda05acb750b522dec2f28b790bc209145bb81d5170219c44158fcb248231f405a41d58e82289a05ac8cf0c49004e05a8b7310821ef45bd824507521bfc65885bd0b5216e40218b87041617945bc801318963504106847905ea07b41ab866901760f640ea4013848a1bfc1d485b90b7a010c1058b870b522ddc5bd8b59267e49f400f84550ede1dcc5c0867110562b8400986bc88ab18244cd8a0087ef2104122876f0ee62e0433886bd0d7e12ec0f78636816b02d42dc8b7486373a342c742918ede210a05ac5bd0e3218345bd856709ce118443a87bd048a2c14021819705221bfc2d48b770c121c543288b5913620e5c64681491ade02d45c042918ace139c43a87bd147a2b2c5438b232a7e199c4e4803d0f020a444de89850c1e13cc22a85471d490a461bf803d05ca065c480892d1186041c8968a2305220c6c41e83f68e332dec2b3887513d623142de8b05032e194430485488c1b2dec306856710ea16f42d48b0516ee065c88591428c1f183ca4d44558dbe159c17187650faa1e0446987188757294440042d386fe00f43348cb307563cc4896416fa47205ba122d48d16fe1d3c59182d3048a16d47ce8b7b0b722e0c2de8b050b5211545ba46e38e0e3412122c5b516e60b4ca468b7b0dc616e4948838d060a224438092af0b7a223c1228b04912316e45c38b7f1706224400185a9198922465c18b7b0b722e1c3a78b7516462dfc5bc85e50b7a04c458245498b522dda22acb770a9212e422a42d396fe1d3c5918b590b5216e45bb8b750b7a0b4a3a7c74f07464a423f4c5e5170d1d3e3f48b7f0b722dd44e388650b522ddc3a7888f113a226c5c485a119362dea3a7c5a916ee271c43285b916ea2dfc3f48b59170628fc5bd8891113e16f45c48b050ef21d3c3898a18947f191c5c189c710ca52342dc87e90b1628fc00184a116f216f465e4a3f8b162e0c2a48b7e938f39d4a4647e9a91a1c245bf83970b7253642de85b50b522dd44328b0500862dec5bb84c5138e2e2430482450ffe02ec25786990e7a04245c08e81293228645c18da90fd239fc66e42458b6a2dec2d48b77171218245bf8b75098a523451c8b810cd620045c3882b198a2de45c189e91f3a091251cce81143231fc6d4859719ee3372438c87125d243d4515c66d00e527a62f2872a938f2deca4694d910ca0e5c5bf8003094222245bc8b8315da240e6f1918e9113223c883472b8c02379c8c7416f898a25f44cc859518ce03440b746e3910a2e1a35dd3af296115263238cc5170d13260d28391091512162648de488bf11545c442b38a920acc469439585f6225c2208d03072a29240bb91ea872b11041c784848507084401a41d78842399a0d4c62d10bd05f6824872c82cf1ff43fd81d70d75023e0478c0b104a1b1c0be81a91806059c2d3839482cf169c0b341a998062fd436985a7175d05f694e8c03011e302c604882517fa1d0400186c705061fec0d48bf502fa4c3c22f87ed1736119459b86eb175e12d468294ff0d3a02842b7d46b03ba01cc2c44465803e40c222fc6c718063c042d98baf0dd608d622f8b3682fb06a45fa929d011e302c6048003104a1b1c601817d08ca3c020bec1a917ea05f45b6929d011e302c0018bd1178220943638c03046a2f7c232c5b3072b2ebc3758395166d04f645a88b111ae48fc09e439588be466211aca0f118a282c63f90710e3a2ebc2dd8b1883534a7460186c70ff61b4c36a8baf166e12d434e81e3261d05f694e8c03011e302c41286c70ff605f459b86eb175e12d468294ff0d3a0284a358589261e0774039417d8d8e158c1c49198811f21043638c030ffa1fec0be8baf02ce1b4c3758bf5166e08d42328cbf011e1b8c2b185531e460e549828c470e5607540d490a706bd11965e0828318061ff43fd8b6d084e119425d856f17fa1dcc4228a191b5a4c3c8bf80a306c22ba458c456f978220ac5e8861319023112232c283084e1ff43fd86c10d7a07bc3b78cdb06c245fc9874235980605f45d786eb166e1b4c5fa81670d8e0a0c11a930f08bf1ff43fd81e31c0a40c42c284b706720a9c3b442358dd62cdc36387fd0ff620ac6048bd10b4a2f7c78086031b62202c4d88b53191a45fc7668a3882fb05f42d38bc082fb05f45fe882b1812210436382830772300c3fd858b253a12d42dd869d0f2a08d45fa86d5166e078c96f42358ff634143959049096a1ff4050902b1ede4664108823501860f9601a81238246029a0bec8410b4e2f040be85b327bd05f6601871f0d8e1fec1f28b6d02fa12d468294ff0d3a51ac2c4930f03ba030c197807300c2117c2b78bf482fb1b1c6018beb182605f42b18389272d0f966018d851432) (q (ReplayFast.packedGroup 6 0x29345e98bed180a2ce45d893090eea1ddc2da8be10fbe16f458d803d14ae26d44f281470f8a16a45e1928103062dbc1b8871d133a32cc4c082330d023da20a3c5b517c216f458d8b3915ee2acc5338827028e29f62d48bc2828f18040a38fd294af16f458d85b517c22fb463f880d16aa16a45e181830e3a2dba526ca3f0de21bf49f38545149a28fc3788a57101216f45884a578de24b9452b832083070e7c449818294af1bc407b85b51012465c9f48bd70bca16a45dc8add1b6226d463f8a6d0162293e0638d0283071104681824f10c2060c84f8438949b28fc37888c08a8b16d42a248c190123dda333c6671eed151651f86f10a8a16fe2df8bfe8a8b28fc378854525c9178e5c785e51739151651f86f10dfa1bfc36387772202073e0e784a39672202459741cfa4221d1c2518a6715ee2f4c5f68bb1173a159c05a89e513d627b42de89271c8223144619537163644b460f91b3039e179c2f185452085128e25193e505ca16f4a8088c127cd28fe37e86c726de28dc51f8a4d149e1c2453c80030b6a295c5508a7d17e22cc45e58b950e82179417288c10b7a2c4a53ec77116662e5c6fd81310b7a2c5253cd0c917f1295e52786fd147e293451b936f0ede29e45fc8bf114ae2b9c5518bcb0b6a2b243a087771542004c44085e50b7a2c4c53e883f07da0fac2d492d90c0236c44da8c7f2032303a53eca0f118a41c47a74a798e121dc45e685b515421dc45998a4d0b7a2c5425c8a758b522ef2527ca3f146e293c9758a36949f1dc42df4a4d97521dc45d54a3fa5ca4dbc51f8c070b6a16f43b78709149a0e4c220889310c221743fe835903061674312807d155929363d686fd175a28dc9b78c070b6a2f740018bcf0bca2fcc9088b99032e1cac51e4a49901638ca51fca3f16d529064149352947f1bf451b8a3f166a1c249424a3f97e62eb43d69087147b16a45df46fd8e0e4b9438386fd146e16fc38386fd146e1dc49754a3797ee30143b88bfe8993003c41843d987b24b221c8c82b061a2ac41c84487a4de2fda1c8c82b1f9604cc2ee42ff8de23c8214fcc570a2906962208391034a1324243829f0f120bfc83983570ffa508a0d4c89921be06a2308c611265d185e1aa88d30f0e185a518c4af14a119ee19b867b06751b0e30086090d8518462da925e879b184430a88d686bb20bc4004273905e087c13987590bea17741e6813283b72e745c88003171e17945cc85670de219a4592803d01ee2a2c5208acf195612ec27989811c8226dc4f28aed1b62194c5c6860503260d746088c2f172e209c0ed8c0e84330c1410c4a2b8ede1f1c78586c48f57159c3d58aec8cf71ffc33d8a50944f338467b8d08939319bc51549c796422d7411c8b5a92272d5492d889b875e226c1fe8b3d16822c042dc8b431226000c2da8499168e2d245a88c210c02065c4cdc56707b5244e5808b3d16822d5c38a85b51691226e5a685b90b521d3a1fec5a9168909de34e86a10ff619bc33687670ec60ff409382769123499c8be8a191b5a0d141a1841f29de4ac241ecb1f10162ce23f4d02115f11f864058bfe8ef7521c58d474f967a2d0c5808b3f163d1c6642d94230c59199e4048bfe8c6f19a4378879d118e32ac11b93051a5118c683f8bbe86cb0d945808371167918660cf84870916100c17f460f8d6e0d5a306c6ff197d17ae6c985d59bb643122aac6f7113a0e4c56084412a9215543fe8357155a085c43080ef0fc23bc22aad2a9146e1554318416f807a27140b74009911e42144148c23001116fe4048be68a9316fc738454799aa3722292c30500ee34e43fd838f193e398407580e900161354665447989c601f43d1854b23f5117e1c6801a817b0e748e180bd20ca121a21ec00f060a340c64381bc886b227478b4421887a10fc005423f860a35320dec831100105ee316886082a71e743778f67112e05d456a88ea801f0fe41838153070e10d46608357001e0f4c16481bd047e28c2007c42102f6003a210c5d502f600421fbc8991a850f3e3b18e08811b192c326852501190ec637a807e86ab18642108846848b22fc16989b683d3378c38e4013a52216f42da8355073e2dcc0f48b59048a004c5c1812f2919004e5828b7b0026152438a890508bd0d561aa8245227652321aac2450b722dd400d8b830b6a2dec2b38b0503d22d64009886506aa2c8c37f85a916ee0ec45c490af0c1226d44d88c7f191a2e1c77a8ed1140212ec3388d588763004c122800321ba2de44828b7286ab09142da8b7b00362e0c58281e916b20d540018893170e2dcc1d8854886ab07a45ac821d10ca09142dc8b7500362e0c5bd856700262e24a4686f10cd216a487a874316ee12ec8578609079d07a61aa8585048a0e342dc85bd00862c141aa801b060a004c19a9313054616d42d4824f03d21bfc1a791f51a7e312c52141e996ea2e0c5bd856703920a8c24f8b232a7e07a47b484b7130a26048e1892d136e1dec5b943558b7a09141c685b916ea006c5c1833d00262b2c5438b050b6a16a45bd8b7707ee093c2c480a907b201cc3fd8455041a2c8c1aa8cb7018e427c0b084791ca618045c388811b2a36c223cc03d10ea18246d889b5136223ec646910b020633cc15e837f08610d56122838d00362e0c009841106aa11e4229843f17122dcc9a38cf319ca22fa23cc2452a36) (ReplayFast.packedGroup 6 0x16f45878b2d06fe00f437589e5124e44b46cf880b039207bc5a486bf071a0c143c5808a839f0fcc3b781470076060c90885bd008616fc00185a90cea159c0e78667162a2bfc5858b0d16362bb43a08681136d073e1f99211160e19d41f98b250dd62e5c3bb8183000600ec3b781db039d199e33a85670ede051c01d85bd008616fc00185a9111a065c09a8b291656180432889b518fe199c3fd866907b249b2333c0031656180418d41358cea22342b3803b028e1dbc01e837f026a15144f58747016915161bf803d0dd6065c2b388ff18e623140838f69117e02a46af41358dd619a465581350d7d060e1f98183028e2e7c5d98f850a8a2cec33385bd163a00f41bf877d11524aba3bec67503062ecc59d86eb0b52159c01d81470ede3b0c4068bef0cd232ac4c48135897607bc09a466783062ecc2a28b3b07e62e7c5b886670b7a2c72333c36b0cea1bac1728f850b52060c5e28197007a034c08288fd181a385c68d8d6c8a8b060c5d98f850b5219d42b383f3268a2e7c01d81470ede16f40218b1d032e16fc5b8866703be15145428b568ccf2f1478183da8b7f2994306820d072e34fc3ff8357053a290a1f9c03b0306051c1f990dd0a8a2d5c00f92a10cd240c22a2c183206d0fce0a3803b0b7a16a433a81830ede0fcc3348cab0d7e12ec0f7854506c20e4c1cf866711261dd4982855110c210442df8bb716c62c3c7d78b2c8b7f0e7c2de85bf29cd1dd634e81b51e9116fe001839f07260d843b786690d7e07bc65584bb08c220442df8ba11b023cec37e8b428b7f224c3b78cab0b7a46bc001876f0cd21afc0f784bb0b7e2c8458f8b2b0dfb180474a45bf8ace000c3b786690d7e07bc25d86eb007a13cc4bd8985184a24b411781c91a524c142a8886108224d7c40585be8ccf2ecc7c28b1d16762f145b885670dd600f40698345130613ca2a2c14700761dbc2de83f30cd21afc0f78cab097616a433a8183227651249358c0d18022adc5358afb17663e1458e8b3b178a1ddc3ba85670dd600f4279897b130239046128c6b136e27944138f730a8a08444058595153a031c65b8305240211cc26b807306690fce0c1814725c60c5c1f992dc8a8b2f14a1a8b7087e732a4936431797de32a45a54303882612c209ac4f318f2367a01dca37007619d40c18a79028e1dfc6548e84807716f433a8771162a060c53c80030b6a1bf401d8aa1026a199c45f85b9175504d60c1867514f2051c09a403b8cea060c53c8147007604d66548a48807719d40c18a790b6a2a8400187711366281c4048545137a230c4db8e17136a31fc58a877d11021bf40a386670076202c71983170f8204d40098e511d7e0c0c5118b6906c221c459941358cea060c53c85b51542000c37e8771136a31fc3338881101638cc53a830700062f34300813514da0e342258f14862f000c5e68a5b154e220441f83df1ca20fc41f983070b524a245de8b3320323bec18b477f8cce19d40c18a790b6a2a8444080030dfa2fc45e587410b7a2c4c2d4819717761804482864d16ce26cc50389310fda202c41f85cf16fe38cc1ef81171052112c6eb46fd954237ec2f28771179519d68c28183180e000c5e785b517ba051c5fd8c050bca1eb465486111732065c33a85a9177e180432689b3140e24c42e78721022e1fb441f8cd1170519d60a38183180e32a45cc8c050c22000c5e785b517ba17943d68b6b0af628f2264c30704e909960638117014d060e0c18c051082060c2de936f028e1dbc1328f750b6a16a45df92790efe0e7c65385b90086132463f867516d60c14625824f0a7a1bf465586690f6e1cb40f284bb0d2e51ac2cb8589018e01cc26b823e8dfb060c942467583061eb44208bbf24f24dbc0a3876f01a63bd430584bb0d7a2a9465587ff0cea077c0398a328993051c9b782651eea1dfc1cf8183108216d47c285a924f249ac3b789b51432211c20884c91da239e41fc830718861afc1ae86fd0bca1934972818908ca07943c48482899321040c1936f04ca3dd42da926b0b5249e450c884708221dfc1cf85bd193e0c14457934d11820c1429e936f028e16f41cf85b90086329c62588410ede32ac33487b71c5e1cb44d181e528d61764264477f908230d2132c84110163b0c23081830f5a051c2d485b5177e3e144548715255e2daa0c1c5bd0305075e0eb8c710c39060e3b9826503051c8e417801284cb21043b98bff186a210439187e11eea1dcc5ff936f028e16e479c826516661dfc4888bcd03be1e0633484648eff1dcc42087230fc23dd49b781470b72010c653839f04ca2ccc6258b6917fe08cc4da89b118fe32342d48bbd0c121c747688bcd1ce6077a132c21d10821c8c3b98bff15d6296c553877f0f02548c375803d04ca260472089e5147e26dc7b9860914e928fe37582e10ea635b2132c7731e72548c0a3936f10821c8c3f08f75073e1dbc27984bb0d7a2a9465587ff0cea09923f0c6470ee621040a3846111521f8476192af16d21c5453a47e18ee61f823e2d0091c791bf65e7877317991a0670b80b48ccf2e645cb87711729099603982648b7f2d1c5808b3d0e3a368c619454597ca2f9c3b88be8828f28fc378814700063ddc2a288092611151651f86f1028e000c3334147947e1bc40a385be846722040c1c5b517b5051e2a28a3f0de21bfc37e86c70ede)))) (q (q (ReplayFast.packedGroup 6 0x124033804b00ca011c0318083010a279447d810701fe0d841b8837f018e0ccc5638acf193e11cc388caf72276219a17fc08701121f447ff873d0e7e1b1c7c68ae2843f08743888af7120a1e2c10f88c1048a021c0448ca910fa514c577893b136a26dc7208e170faa1cf43a68ae3028e0bfc4a5c49f201d24ee56f8afb277218242d48ad69183199c49d8af2843f2bdc10f824590062bca10fcaf700ce0194031804b008e012443385b512762bdc48287110f1621f45778adf159e19c42dc8ad302fa16f402e8abb06fe0914460946906d217941f3841115b6087c565493b95ee241443e8aef0dd621fe2dc8ad290fb019c03280630096011c024812f10cf2024a7a478b95ee1e2c567887f110a0b44579478b90ca329c579887d10ce1e2a49cc80b15ed241657b88cf90162b0a460c7110ce2021c041896112c6249c70b823119323ffa388c0490096018c0328067008e1c44406d4f510122bda3c5cafb0f162b7a388c6f10d011ac60608aba8d032bcc333c80315ed101e335840688930c14884422194a201da10dc5b525aa0884224821b10f622a41a742218892086c37f8681044219c481b8b5708ca4a8210dc5b90b7a010c224821b206e2d5ca7192a08437086c22483a9206e2d5c95083d18e1221c210dd2d517c616f458e8b9f032e4c6c5fc85b91766349460689e917aa086c1e8822111521ac45b883470e262e244da946f0bfe199a358c82b060a4abc7e58ab1100201cc358858887a33034224870f0e220f4494347118b7216f45f18d2517664c6c58e8b9f032e2fe44f4871117a91f862628a708f831d5c3d447498e7a1d2434d866b17f91ea633594b0835322640d484430f624e623c5c82511321e9c221462d955e298c60c444390ba216c221862c8f030d5c5b6477f904a1cd412a8dc307791c1e05c85888df72efc4408bb68ceb12bc09a454f97b222045f9450591020b462da8ade8437000c950821b05a20be428243d1872e21c217cc00308920e5c43892d485a3000c16886f12525086e00186fb05a2086c60642d1800601fc33a844884371bec00183d10cde19ac38384490bee08843b391910bea17bc2de81e105ee372c25a8043049a086c03e82d10aee0be21e8c3d10006153c3838221232204940f094b08e0f000c6bc454f8006153a1e8c0032526000c1e884488df71bec383850487a346442fb83d08e0f000c96a8003089217bc1a7812f11511bee33480030df61414224870908c91bee00192d48d0339dc22446758e1201fa2a7c449252514be8ed833b00a252c2282c003252513ee377807e89ef1bec03f44d1919e24e2255c69929fe1da216ec6f300fd01664ff88c319aa0b7402c84150eee097448342579086095c422448d9c524bc20a3c66b0e0e0e7c87a81470a0a1a6c34c81e5096612ac4e791c30cea01820a3c707073e43d43ae81470f32134427b86810a9d051e383875d073e1e2c0f29453091a153c0a384fb0a5e1ea4655448d8e0e0e7c87a84b30956470c03080b70431095e24682568efb2cd458b8b6b15322efa091c0e7024511262dc84488ebb0c149c28a508a0703bc21c4449a06e2d5c59d85b50b5216f428192a1163a2ecc5f1875d178a2fe436d84491f3a301c11084b9285e2f52281d03716ae16f458e85b517c62ecc2d48bc516762e7c0cb8c0d26364a843ae8bf90db627a42248bd5071a140ca1782210e021d9c3db872d03ca1a3c4e493fa8ebb04bc33486f10442140c0be46818eba41248e18675816e4db2333cbe3180e4d1449d4645832e0dfc08245d58392341a2b7c76f1c3111265e28b7101a613148c544478baa1f4a1eac3d50892111c00544d380be14d4a76444f913e3ad2110c5b517c649ac2de8b1d254216e496a844f1766301c59d86eb0ace00f40e78c01181a1d046b489e51c8213cc25d84f5093e134c378822089a730046038c0d0e82134c110c2211a49134e3348d2905fe53fc664856e889f30046038c0d0e8249ac5f187090b520e8c5e2882304421e04454432181a2033460c42c78b7e34fc1638148850715144b241e980fa4c120e7c5b5007504b6227812c830724f45cb4147872645bc26984d1084202ec9a6835706b20a0c00541358176200205ac003181900ee2dc83f3028e19d401d85a9030648440018135177a2e845db8bc3114a2e343a08567235a2d142de8043161622fc4db8e17101202d45dc8a85165104d62de83f30cea16a40c181cf2422000c16983fb026a2e3c5c88b5b160e07a457641358cea0fcc0c18003039e16a4908813505a72f845d88b6f137e2c6c2e1899a826b010c1f981470cea00ec2d48183039e000c1fd880b12960b4c5e38b0d026a2cac542832085a71dbc33a803b07e6060c0e7921100060fec169860115da26d463f89690c8a02c2169c1cf0b5219d40c1800307e61dbc0a3803b07f6202c4a5804316c62c3c333899d27062a141698b2c8ccf24bc25d8cab27050fc66219352839f060c00183f30b5200ec33a81470ede16f402185bf2422073c5d28bab17162a3c5228ad316122e845938ba317621ddc0cb82e506fe18043a085e50c9a26cc4de8a071262230c41f85cf1fea40b41f8816b181d073e1f9876f028e00ec0c185bd008616fc2d48675039e2f845db8b91161e2cb49c18cab05a612ec4ce880b16920e3495783051c5e21444dc835883b7) (q (ReplayFast.packedGroup 6 0x11043fe860f10c100ae1ea802b0b7a29da015c02b156e16a4549802d0c120912016c5a915260224273802d0062165c4ce8981005e29fc2da8a9b1e261b7c1168a9e805f00c42d48a93005e3a545418245006216a4549802b156e00b42cb8c7f143226744c0808909ce019c55188751e261b7c3758a9f14f60a440e9402b8112139c2d48a9300ce2a8c015802d0062000c2da8a9715360b442c8899d134226044808f130dbe1bac54f8a7b045a16f486e8a7f14ee2a2c1bc8f5081132aac559824b1566019c551812f0111092e4048a9e845b019c551802b006204bc55586eb0ace29ec91684ee829b288439a410d8c721ee205bc69d0d421ffc337866d0ece02dc19c40b383c60e6c17d870521ea094c12580b3247a4f4c11694430086043449440b387361c140f182fb04a643d48e184050ec23154350866d23b612cc059804280cf2acc033814c810f31046cf406780ce16a45494067805a00c40438a9705fe2adc10f82d10b6a166454d8c7f136a019c432888f15662aac2f28db107a9019e10f949700ce2a7c36683d480cf021c54b802d0062087c16885991342251ca4b806706d229ec36d83d58b722a3a1b4c82306c253642bf421f843e2aba17fd497010e2a5c017802d0062184c2cc899d1872337455382ff155e1b4436b86cb15562a3c54f866b0eae382217fcab31012021c54b802d0062184c2cc899d18722acc0178cdd154e525c3518a9f0cd6042440586e314fe2a3ca4586db14f50b4630082458b6a2a6a10fc8031565021e5598087029b200c55740878b6a021a044c80b14fd021e0018ab700ce00bc0188a9b0c12021c4ce89a118fe30e44a389b514323374553808915562acc2de886b14ee33cc208814d150654bc5458fd5032e004c32685e1072105360018ab7005e00b40188e951f6229fc1398012811300bc01886ae810f000c55b8a9b0c1200b40188598810b21d442140678d8e525a032c8b3014d018e5dc8b11125e2d92025c9551785012660d86071085011e33887a7104a3b7a00cc011003200ac46a40118cce2bcc2da866715e6021c1b48af70c7a087c17f8ad705a2018c032804900ce011c0258ceb00222afc042808915be05349dc94d5048a26d44d88aeb1c823234500876f0ef22bbc3418acf0e2a10645638acb0b720c345698d111c3a1b34a7a436995ee0bfc56b82d100c601940248067008e012c0438ceb0cce2bcc042836915be1794395887e843f087c55d42d195ee199c5798011157e0b442828acf15de0ea4387836915be21aca248afa810f199c5798011157e1bfc1ea88651b06021c57b82d10a0a2b3c577844f0a91021e1ea808715be21ac57b43d5810e21040088abf0cce2bcc17f8ad712722b0c43d8aef06d22b7c49d814d048a26c42088c8d23ea36145638aeb084e19c463d8aca86d3199c2da8af285ff199c2d48af2848b0214044814d1d7233ca043caf715f6199c57982450932021a122c66715e6004455f83a3119d021e577863d0cce2bcc57d85b515be179404382ff159e2bec122866715e616d456f863d00222afc37f85bd0b7216a455d804315ae15ec2df8ac6810f09143338af30b6a2b7c043806700ca018c0258047011201243b787a729ee1d043e889eb118a3cf217fcafb0cce2bcc00890dd157d09163338af30b6a2b7c0088abf048a43745674245910a2bda095c12b225d08b638581e306661ffc68c8a50829b1804304863c81ff0e24385887081072264220820902f50156182805480231a0457b85b90b522b5c0088aef0a0a018c032804900ce011c02580ff19d6021456985b515be11dc4f4863c8023233c0088acf1eaa0bfa008c01106fe16f455d401190162b0c16880ff043a020ca34836907be0f9c2088acb060e0044563841f15f600242da888f1052217c42e8eaf13f100461838d6b0432452c65b81b5042e22849d9807d05920f541e9882f029a0042041c80b00c601940248067008e012c07f8ceb12c2020c36d887e81fb0e343db4083924e23ec561806300ca01240338047009603fc6758087010602147be8231039207bc0fd8ac7060a0e346308337018e02a407e86b081ff241407f821f8cce16f457940ff95ee08b443280ff060a2b1c1838acb0092019c0258065008e018c10f94f7010e0224122887d15de073c3a087d113c216b46468acf1836224c57d422d8d021cfc07f804900ce012c032804700c6087ca7b821d010e02243de81cf045a2b3c26f85ad0f9e1b1c375875d15a516b607f830715960c145638413157627944f68dad1186358c8d98ad70b5a2b7a26fc74115ed08b60248067009601940238063073e1c4207fc0490096018c0328067008e203407f81c9043e021c04180890cd21d34569866715e61bc43c58aef039e1bac4338f7d045a0d840f7913b0d82219425d84df1ffd219e3788669010e0224495892718e627943e7873d12961a623c5c66715e604bc482474d8cce16e457940ff95ee03fc46742ff8092012c031806500ce011c43342d1910a0b4207fc21f0cce2bcc3a680ff066e0ce41b0839f07be2b3ca34896315ee385c43e82ff15dd03fe3338af301fe1d363a68aef0a0a2bda3a6c6f70b6a31bc57b8adf110a2b3a07fc66715e6087c07f82ff0e7f2bbc43e8af685ff0124033804b00ca011c03194f70f7a073c17f40ff81822aec054866715e6) (ReplayFast.packedGroup 6 0x19419580c313920a6a195c81100064a4c401880517da46642c484b5096e12bc5d8806114a23bdc4398b9d108e0e04479406583ba0c8c197832b0b1212d425b84af00c222cc032815f0b3a042c32e85c4881746641f794b1026601fc3fd87ff0cda19bc4e486a10bba0ce462d88b308150e9e03385ff025620440019293100620145f6919900b6079414d87a907de1fec3ff89c902664bfc2ee8339170e213408b83df1eb904ae40880032526200c4028bed233217bc8c8929b03ca211c1f794b114322fdc03f89c919aa3e5c2978bb106c21b5c40c40679022000c9498803100a2fb48cc8411054a04ac033813326f64e1c1c38ef7074e17d48c881e5254d0e9e14d87fb271a3c6214dd4b10e5a079434884fb05ba018429b86591dad019e2088067105e175c8c881e526162724a584067854a10449bd9387070e3bdc03387fb2962327c0f28ee119a5019e2eb916d23223c64033412b900620448cc800325260a94095829a854b0c1c18293868537000c401880517da04945ff881123324a4c14d87672612301439e84112206285c4e8872904aa0a948828133105e01442eb42a59022000c9498803100a2fb40928bff23320a6c3b39309180a440c50c8c7f08224dec9c384a5054a017c0f5848f193e031c2ce83a6854b1da415292a6894b14cc34b92a68537017406191d5095e1a5c5289321094904ae40880032526200c4028bed233217fc14d805d0bee030c8ea812b0d2e129622b937a853717fc208881100064a4c401880517da46643b3848f0bae177c2f780512322228c93f85ab05420a6c72a910509124dea247c411000620bc9bd9387070e327c77085d90bde01444518c9482e3200c6c2854120ae05c424782b70949123e39e88031b0a15043b9872913a2278c2638ffd0f9a1f443738569131e102424744c7900636142a0905702e212962a4898d091f144c846842b978616945f043ff8a3a1292123c2471dcd0fbe33494b085ab1dbc7bc8075839e01d20cac7610d4104ce16a882f032a177409985292539065641791910bea174c1ff81950e6601ca1c7c1dd05ba1a7216ac307105e4a74336880080eb01d45fe40859872286c601877905aa2f7c134808485ab19f45a98c391436272c6398c030ef22f0442086a305aa2f4403f8f8f108a186c60d866716da25b41c390f50b6e17bc2d988711632515c5d78b37098a00f47e284f3093e148c2c484a5091e01ca16acc0310823e3c4ac41238ffa048a134cbdf17824f7c300800317a1080e3a087bd011e298c3fd84df0afe097410182690ace278c5d78ee70d020b8c59b8b9b10162d4c1cd8f9f251509a64e887410e510806361820084071d0412387ca840318f44258a17122e0f0a08cc7bd17be34840478e81143231fc45e81ef0ee621045e887fd0b4e2f0408c8b370b762c6438e82d516da031c1ad835f19260d841c7841116a62e6c0cb83ee82332f7c6908e81143236a43b987bd011e2f04263855d10823fcc91c85bb1782298c58c832105a9000669087730f7a023c0f7882f0232385c3e689d500021ca208ccb850ffa286c98788491d9a212c5cd8b6d082209a2000c2af105e2e142b38baf0aca157c60487730f7a34840478a630362096c08c8a19142e28746d68da9140e231400084951aee16ec58c842b0bda18e426f891f04060804217442b9632298c41f83ed04c50466766884b1d0210ac10189210b2100064178b850b8e159c5d785650abe298c28985bb131a24cc58c804f0a92000433380c90156064c08c88d911b50fbe4b383ef181121b60698b91083e1efa433cb930e2a2f5a406c77919da36c2168c2d117411f3e5a28b43210e2c023dcc28705d51e6e2cc84de8f2715fc26f478ba10e2e9a316cb290c5a2cac5988b3508b62c9a025c04b25d91e1e0fd915d108518b659a886916710046008862c8eab00443aa43cd80223c1a015c02b00220f32190c02b00220c82046c02b002202320b7c02b002205ba30bc02b0022185a09ec02b002204f23b5c0110056303a159c01100560aca218c02b002210c23b2c0111429098e0158262824300ac0088120897f00ac00884be8e9b00ac008876a8e7f004401587928c6b00ac0088634828b00ac0a24023802200ac01140f1802203c2388c02b00221d92173c01105cd0b8e015801105c50fd600883f485d700ac1754433802200ac21946d180224f02365c011005648fa361c02b0022309a358c02b00221e1a357c02b00223892341c0111ab91a060158e9c8ccf00ac0088fb68c7b00440158f1a833300ac0cc463980563bea000c02b0001183e01588b08b7f00440158f328b5b00ac45a4599805622b22cbc02b0022305a2c8c02b0022235a2bfc0110056234a2a4c02b00222372035c02b002201aa027c011009d141600888cc89df004446544df80222322259c0111ab5114e0158011130d10160088c3687ab2fdc5e18bb125fe2c6c06990e486d31c5458042ff97221b0c5c642fb895e22cc39642d197161c545844251913a1a0c1d482fb0f3616e412842918e021d9c39642538db6297a125c6db03f6391c66d84c510d907b60fd8b3882f70d6c0f6835682271e5c703811302f50916630914b08a603ba116cb6316b622145b7421f83f62fda044d05724f2211a015c02b043d019e0f285810d3d00c6528847e805f1b9c6b4402da446))) (q (q (ReplayFast.packedGroup 6 0x1c7c017850b0a22200c6028b390c8e005c4028bed102246642d285b70856502c4fa89fb13e6274470b8c39191a1ca427c87cd038a4cec0b882ad05ae34a4949803311322dbc1c383f70cba00b2019cb3917622c6c01e83731b9227f447f89f318d6299c80c80d30ed603840a18104802f16cc4018be10066005c4028bed096a20448cc802f0b8e169c2dd8bc3137e05ac26380ff1672133c2e185230dd230142c480c30ecd148e020873d096a502c4fd89f313fa385c63588c520f6194425d85590a121c0c37984f9017e28da267c803167220448cc8305100a2fb41c38ef720921d9c5ff8c050dd2502c4f98c8d18d635bc5368a4f2525131e4018b1b178620145f6881123322dbc1a6837501a626844848901128e27f41a288190d8e162405489c902061a7411384a583c62ce20b5c02f0b8e200c2d389bf178616ec5f08033002e20145f688112332178429a858300a217f409d8151094a48f42248ef302d512964018b1b17c220145f6881123322e742e1857b0c9a2dbc4da830518fe0ce483d8a6d03ba123e25d80c707dd05ae4018b1b178620145f68811233200bc403923d167211245b7834d01a626644d08c7f121224c44808947136a27f42e7834320360d14325881902d6089c29d81030b2e025c7f84033802e200c4028bed096a20448cc802f0b8e205401985890bc214d402885a70b6616ec92c8d8b111626fc2fe8757247a05445ff8b39194a14442878b8708920eee4018b1b1786299c5b7834d01a626644d089171262251c2e78343027b0d1408e811f077607cc09e4033a332030c3b38032802f200c4028bed096a20448cc802f0b8e005c24780f3018627249a7806081e7123c43284b5233216242d385b30b7649646c5888b0bfa38248e181510ff61ffc336866f066a029c1c38ed921c203ca247c86523320ec47d584b5091e1fec33689c90b4e16242fc852d0b7649646c5888b00821c0c2848ed51a6d123e70480338b66496200bc803100a2fb44089199005e171c019801703ba123c4e4807306a63412247c803102246644028bed076212d42e3801703ba169c5e18fab17ee2ce436c85890bc217e42dd8be1137e502c4fa89f3126231ac2e7907b14da0d3408b848e802f200c4028bed1f562fdc408919907622ce436c84b50d3e3e5c33589c923b61c0c51b85a70b120d842d985bb0bc220645f089bf1636005c6148b6f070e1c32019c803100a2fb425a8811233200bc01984a50d3e129e3ff89c906711296401880517da3eac5fb881123320ec459c86d9096a171c0f281dd00c2169c0618bc30b1216cc2dd815117c226fca0589f318d641ec536834d091f12ec063830507df33240534033900620448cc880517da0ec459c84b521ee470c01987031c123e5c4e491770b110ec60f1870b1f2d00ce4089199100620145f68fab17ee3b2460291c3173a43dc5c383df096a139c533802f07624a4c2058bff146e1444285848507de191c24784a512c2257c4b18da913a2385c7f98a4700661b0c39283c0894b470c5ce82e507020f7c23785bb0b85123e1c0894d19aa2062242c417023a3efc7a343ef805e200c5ff850b0a1e144451b8811233220145f68bf71d92301453383ef13ca278c6d4891713a24a546168ff3148e12ec0f784b30d86332404983c10cde09540e343ef946e2ffc60282e517ee00cc1f78725082a48e40fc8da9120d102e335882515290fbe6028bff146e143c2858c890afe400a1d8cc05173a40ec9bd8a1f11863d1a1d3c4191f450e3e2678cc8866f17341df432b9a2a1e7c7b7800a85f7150c24242e98976332216ec88713ee371206ac4df0c7a0f0c12e825f0afe03542cc4067832e0e0c84d881880cb1a5c2c4402f900a200c408919917da2f4c0018065005e3e3c439876723aa12bc34b8a5118b500be4018811233200bc2db880517da019c03282fb0b662ec4021812517fe1cf4001929305ba211450c8a171436287c63f8cd513a2385c461872905d23014373940b10321f340f183b106c23a5a174c255100620448cc85b7163620145f685b31762191c0928bff00064a4c3de87670ec61d8406191d50c4212bc34b842b170e294419b90990c3a097412d833908ae0d842bf83df173a372449b82e908cd0b760928bff00060b72017c06700ca0bec401880517da04945ff881100064a4c8cc929b005e0b7698487270ece1d8406191d5095e1a5c528932106722e1c1ef814f077a176448b85ff18b100be408800325264a6c4018be105f620145f6812517fe1cf48cc88451432285c50d8a1f18fe33544e88e1711861ca412a802f0ece1d8c3b080c323aa188425a84af0d2e2e1c5d88a51066e0ce422b836107be2e746e48d2b1672352458d402f9022000c949929b10062f844028bed233230140178bb1096a169c16e8589178649fc4e4858f071e12ac25d84a700e50bee401880517da04945ff873d1022000c94991990bde14d42fb919117c24a6c3b38c052612415c50d8e17053600bc5d884b505ba12aa14dc7ff1392052a032c803100a2fb4408919900ca46440f283ef00fe04ae2c086a080cb0194033881100064a4c401880517da46642eb85d90ff620aca588bff03c6077409586990b121b1c27d80c11f1e4c244228c8f281504ae34882fa80cb019c401880517da20448cc85ff02560e9c20581e31672) (ReplayFast.packedGroup 6 0x6941c38d0300aa11046a38789091616940cf909e805b219400b8803100a2fb4408919903c600b4182838918d24d0443886f50e0a3e3c997836f1a06454c10480830882467c12c924f00e6149484f402d90224664401880517da078c3238017176200bc5b7802d013e29442db8b1b017e013c25b80610442030c5ce83390b4a4c841ef8bc3170e02dca438413021f24fc2e68fa2817f200c4028bed10224664602932f00ee0e6c25b90291c0a058c5ff8bf701a6009c57c409f90224664401880517da078c323866d199212bc2db869f0976381402781631636169405f892f1c524cea016d19903c6219402f802d0cda3324257869f009e0a847c7932f108201dc1cd87fd013e34dc9038442805b016c02f919903c6219411085b7265e010c382876705ee3d9c087824d0be61fc200ac647100620145f68811233200b400a84b7095e08845ce85b716360e0c40c89f513e63094635842b100620448cc8221173a2c6c1c18017008620145f681e3016e02a4061807300c206ac04d93d307120814124409b8b16200c00b8bb11636299c0178b6f069a034c2e6901b097a026c2d6802a816f078c974932116de358c5c3401590224664401880517da00b40f18647002e2ec47028bf7016e1a7c4e491db0b6e4ba40b1836116362dbc0698014816f200c4089199100a2fb4016804f180a38145fb80171762078c323802f0b8e02fc5ff816315f2272c61c890913f620641b0817110062ec45fb8df9018e13142c5881123322c6c3fb892f231a2dbc681870c809f078c38280ff0d4202dc0288588805b200c00b8bb1100a2fb44089199005a013c07f81910ec605aa0c8c64702c6200c4089199167220145f685891a96198432f85b703ca502c34f8f6713f61ffc5fb8c39285a30fc12940598ec217e402c40ff818627243b3869f03ca352c03080598aea14da027c585005a20448cc8803100a2fb42578a51096e127c3de80171672191c5d8802f0b6e2c6ca05803d070a27ec4f989ff1966260463588c31ed23f1428d853b0ada263c4c8899511ce01649908457170e2e7402787631ece2fdc2d288b8809f299c2d28061178604ec80c804f0afe10541464059900620145f684af096e2ce45d888112332201c0e481e503ba068c57e85a500c2024c1578bc3027602bc6b2857e805b20448cc8803100a2fb407f84af14a212dc24f801717622ce4602802d00b2150c0178585100620145f68811233219ec990845706720d845c38b9d07be372424282e513f627fc6598981118641647a38b6f082a31a42c88b1b124200f47e28f430d4a367a07fc803002e2ec459c8c05005a01644028bed1022466407f8dc928160d840b8c0c10cf503fe4088803100a2fb400b8bb11672301401680590066466401789fb13e627f46598981184a31ac47f80ff0cf616dc323816306c2200c00b8bb10a86301459c8805005e201c58d803d057604dc57e8231035a40642cb891b03a209fc0b5cd4b0b11058e401842a826f200c00b8bb1007a0d842a18811233220143e382e509ea13cc386849107fe0e1c4b58b6f0afe3ea484740ff93fa23fc4fd89811966150c6028b3917622fb453380a90182030c0708b1b209200f41c28bff0576041c285877102c616942cb8591178625b449080d31d4a1f1c7a14059900620145f68811233207240f281dd1a9616dc58d803d070a20644fd8cb313022bf43e380fe805b200c6028b390c8e005c5d8880517da20448cc802d00b207240f281dd1a9616dc58d803d070a20644fd8cb313022bf43e480ff89ea13cc24f84bb0b12332403940598e7a005c401880517da204401984b710224664401880517da005c39e8033095e294462d8803180a2ce45ce8381100a2fb440880170e7a00cc2578bb101fe1a6c38d8dc90e7a00bc401881113e6323402c8bff026e4a4c862842a80b327f447f89fb19660e042908803002e2ec44028a671022466440387450e4a016405480c100e62c6c0d5803d225a041c0e88191123a141202cc9f5122e0e044018a6710224664017932106722e1c1ef848500b20f0408d876a81ff200c6028381100a2fb45338811233200bc335866f0cd227245ff809317ee4c8419c85110a1e2e1c1ef84850966320c13d40338d3e3f94350402d9006005c4028bed102246640168bff0cd600cc07f869f1ed641246a580c30b1103fe401880517da19ac5d88811233212bc52880ff0ebe101c9aa871b170e04dc9498c5b173a26bc27c40ff90224664401880517da12bc52884b716720184061867b08ae0d8427c854713c900ce401802d17fe301459c8017176220145f68a67102246640e481e503ba352c2db8b1b0346502c4fd8e17130213e43e687cb05c2156428d853b0066127c25b84af1f8a470c03080730126125409d844914de07cc5b740338b12030c8248260805b200c6028b390c8e005c4028bed14ce20448cc802f0a22143c285802d039207940ee8d4b0b6e2c6c0d1940b13ea27ec4e88e170e521f340e282ad036200cc2c4842b01520c840704033896e12bc030809302761e6a016c71f1006301459c8647002e20145f68811233200bc01685a50b6e10aca0589f513f6274470b8c390e5213e43e681c526760ab433480330d3e2dbc1828c5a805b1c7c401880517da20448cc94c3005a12dc257806114a20a9c2c28338805b)) (q (ReplayFast.packedGroup 6 0x16ac4df400d900600545f0802f012a2dbc00b8bb1010620644f98c8d228a27f44628c6b184a27ec70b8a6705ba00347a685e7031e16ac5e1918f20f6008c29f87111d461c8439f40958106200c00b8bb1002a2f844028bed1022466401785c7013e2e7404a8c0501ba030463485ab25d207244df8b3907020b9440c82dd13f627cc2f08e17196631ac2c4823904564e3c3478695193103765ce8be11636170c1c1881913fa231445f85c900190256401802f002e0054041809f173a0cf45d88be1100a2fb453388112332201c05f8b39070220644fd89f313fa27fc659898118d623fc46288c301ce03c42c585ab1636170c01e8645020e02a404a80dd1f8a13d429f80e30a3617fc2e080e10c7e0aac47288e90a0a15fc7d4828c81bb127c24983ff0b1225ac2f088ed24760372078cbe10b8e2f0c4df938f20f603b63ce84bb05e1039e4018017176200545f08083005e027c5ce8811233220145f680bf16720e0440c89fd118a23fc4f98c6b191a171c403929300f60d5415e82411946210c5c384110a8615fc47280e107160c147a294b319224e3a070cbe11636170c01e863f131502fe38280a5871221c204fc81123320c144018be1100a2fb42e38461070e3bdc05e84b7013e4ba4224867b07f207245c385890bc202946488091252601ec05f8b1b2816068c4f981ef191a0d5c2088ca2817f2ec45fb8da101ee16ac5e1938f13521cac64d89990f1a05944988fc7033102964089199100620145f68305070e3bdc05e809f096e477c2c485350bc211241fc8b870cf607249748b39067a2ec45f085c7180a1f7c052929300f60b746e28385136a26cc4db89b1163631fc4988e17191a16ac2e78fb91f663a845e1811f01e229b2052c305070e3bdc681805503de068c58d85ab01be26fc3368cc9014a1ae439640bd8dba4a9a04fc803100a2fb4408919913920304054830517c22ec428c84b7013e1f7c05e8d030882031c07081e327a61a7c02894090a4a200205ec803180a20145f68811233227242308305067a171c94980bd1ce6453c0de40bd900620448cc80c1163602a45d88a67100a2ce4070940b007a27ec4f98e17130232347dc8ea51f66328c4b6816d0cce10c204fc05f100620448cc80c1163620145f689c901520c141c38ef70ece3ba463181c9144e2ce2041c015100620145f688112332219492c8d8b1116020c182838700aa3bdc3b380910182272456083950e5a1bbc10b81dd013e4ad2048c305070e3bdc3b3805525d211248ef809b23861624648852d26e6085a041c0151022222c92c88151006005c4028bed233200bc2e38083012219bc0ee830908ae017404fc05f1dd102465b7888b1b1649644328bb1233202445e189bf013e026c2c485fd19222fdc05981ed0c45027e5e18b6f1116362c92c88651762466402e805b26722ce4022809d095e294422b90ef0d2e2c6c0a9908717ed027602d805d0b12055c2e290ef073a02f452880f5022902465b78bb10122017499c8b39013a16242d5815102ae2c6c01e809f199213542cf859b0a721f740c38efe813f4ce459c8b6f14a2029c22b80c70b3a039c2cf81c919c61f74076821e813b01742578a5108ae3bdc34b86950d1e517440082f308ea048c086800a8123024404dc4b7095e470c0308a5129f902463b385890b5617f458d8c910a5a2fdc05993731672170401e80911992168c0739361001502460fd84bb1a6e443c3fd89cd0baa1a7a041c80316de0054408888b1b16496440a8017176220145f691990182030c4e48b1b0ece318c0a98b3917ee00f40fd808300e6332425784bb0d3e443c0e48c7681070774184802d98b61a7a00ac803002e20145f68811002a20540168083012216148cc84af14a212dc5b78b39176216945e1809b08ae470c0e486950d1e435c58d803d210e034c5fb8ce303de3c8a04dc5a5095e21948cc932f0b6e0ed422691df0cd21bbc3708742812300b440a88650c8e200c04d842b005e200c4028bed102246646a581e51ed62ffc287851116de2ce400b8bb1013a02a40608091163502762c588112332200c4028bed1a9607947b58bff0bf2178459c9425264216dc32a8b87076a0eec22b86130ffa29449498d371991026e401802d16722054323816310062dbc00b8bb10b6e162458d80a9012300f40698103212e23e447b81f3184a31ac04d4083802a21943238803002e2ec44089199060a020c7c7932f070e340c02a8441018e07bc04e848b033e3aa40b1800517ed020e4089199060a200c00a802d1672005c4028bed013e020c1c38ef700c212dc02c40839022200c4028bed002e00540168b39013e352c0418865233200bc439811317fe144428781a50ede1e943ce87a317ee06440058091163603fc24f80be834b352c0d280ff81fe16220d2c5b716362ce4323849f0b4a10ac0b88bf70dde1b8417841719762299c45c8fc512f6317463586ab0b2a406406684b2813f466418288651762017c0f2876318d24a9c7b38b1b10e62fdc01e809f093e05c40d287f50b0a50b20d2cbb10ab215c427a897b18d6064431488610bfe4e3a0c8c451056105c658d876f017f169405bcbb1178622e412988bb1f89027e07f869f0b121fec32a87190f463b8a041d199060a19b4257808301fe16246a5814b269d020e257866d23320c144328f8f265e) (ReplayFast.packedGroup 6 0x4a086cba5165a1bac5ee41018db62f62056d1451b5e333a033cb1f16861bac5a84023801a30240118bf700ce299c2dc85b50b5216f45d8804317c22f0c45c8b1b0db61b4c59c8c051cee2e7406e8b5506f203c45b781d90fc21164001888f11ee104420e841317a64fd400986fd015a35c43cb8bff0a22143c20240f19cee2f0c5f083971112303498d927f19364dec1868e1d14722ffa06ec0bf29c5019e5f686cd002d008e0068c09004649b45f685b917621b9436f8b3910f64b92011c00d18121b1c0118b5501ba019a073c00d181203745aa40e38b160b4a06ec5bd163616e42da85a9178602d4602831101ba2dbc070800321ba0b4a070cbc301a60d9c3348c0d24fe365c4d08c7f128e28641a2884303de15ba06ec5b50b7a16e42d480b506222f0c0218669072e18342b1820d06f629943b785531b3219d418081e1084224f40f590ad181a28945e940b5808619a473b809503b2361c30687e3220d02563348499111e1e7431b82f10a9608f2041c207133d019e0118b550cd21b1c59c85b90b6a16a42de8bb113121bac3ba8c05096e12bc2c28031195620743ce927f006a08440da897303b206fc62a87d90fb606741374035903a19a43cc932b017600d47ce83e506b21d9c40f84fc80632ce42dc8bb10b7a2c6c01e85a9178616d45f084bb09ba01f4018821501763e745ce86e110ca207c4478c0d24fe163c4d08c7f120228642be8644806307bc5e18be104222dbc74a8609016a26fa017c0bb06a2029a011c12f180a005459c86eb002f16e45d8401583c60e8c70285850cf500364088803100a00bc8cc8bed002e2ec400686c71026205c37686e70dae2ce46028bf703c602fc6488f670eae38145b78767003e2ffc25780c3173a1444287850b14a2352499083391636010c5c383df08260054233846905ae170c12685a503de081c5e189d90126521c49f85cd122e1b4200acb6f173a2e1c2098a6712c2257c6d6891713b20ef41df825b03621b0a006c803002e2ec44028bed1022466401780150106003401180c3139200c459c806707c21d9c00f80dd1809019e40180311672008c054802f002a2f840068b1b012a2dbc00b8bb101060dd440c89f318d61c745e189fd11fe309464689fb1c2e010c4028bed102246642e38bf701c2033c03340e197ee2c6c5f08343068a040420881ef0b8602cc71a8c050ea20b5c17785c107ae428a033c803012a2dbc0068b1b06ea005c5d88083103227ec61c89f3184a01ec011880517da299c40891990196019c01c85430d4d01ee751946280cf200c04a8b6f001a2c6c0658023002e2ec400a8be101060dd440c89f3191a27ec61c8981100a2fb45338811233200bc03589dd00721aac353833f080a328c28884931c221e3a01cc4bb007100c601180a91006005c5d8801517c2020c04a8b6f001a2c6c1ba881913fa23fc4f98c2513f630e44c08cb3100a2fb45338811233200bc01e8ce1013e041c06780cb032e00c45fb910f186212ec7f18039999212fc0d580728063033c4018be117620dd440c89f318d61c7464689fb130220145f688110d4600e4018833f19464a4a01cc803176200f410e8375103227cc61289fb130232cc0d182311d260a1c2a482eb12f2159c7ab4023805e200c00a8be1001a2c6c04a8b6f002e2ec40418375103227cc635871d13fa231447f8c25191a27ec4c08cb314ce20144088023007218fc7a68067167200f403d8bf7013e038c07081a304623a4c143879281c7309491d8fa9081a033c2e588e081c307dc0f7803d17da299c018857f252625ac4218ea50ede05d43ef409f8a7e14ec2794067900620145f688112332078c1cd8b9d185217842c484b7095e4c845288b870672104c1ef806680f7200c00b8bb1002a2f84041809516de003458d8375103227f447f89f3184a27ec61c89811966204410e803d03f630c46d983b50ab6068c1a2823102da3f8c09b84610f7100e60118803005e00545f0800d163602545b780171762020c1ba881913e631ac38e8bc313fe230c4fe88c511fe30944fd8c39130220145f688112332171c2ff85410b92181403d809f17ee00e459c81fb221e38dc1a2403980862c6c5f08bb103c60e6c5ce85c3183e00e438280e30d561a9c0f7876f049a0b5c237846d07be104419c87fd10c5027e5d891990cd2290404f8b390736307c17689d8813f2f0c58d8b6f043a0ed401883450682031c20885a323ee12ec90f40318d4607bc0fb80308047200c017801517c2003458d809516de005c5d8808306ea20644f98c6b0e3a2f0c4fe88c511fe27ec4c08cb3100a2fb440891990b8e201c33d81c903c6068c59c81ef03f607dc57e8bf700461504302807b006315244bc8f570fbe1e740ba40238cf6078c59c8b1b17c2299c2e3863f1e9a008c5ce80e105be23a428240238cf6078c0118589096e12bc04d8695238600c2011c66917c2178432587df19221bbc2fe8c111ded0036401809516de20145f6881123320304006836106e6129433d400d802a00bc2e388030b5626fc5e18811233203040418be1100a2fb440c89f513e624c46358a6d20f6003406384bb0e1a33241ce8a511dee477c04d80a70b12045c525400d9006005c00a8be1010620644f98c6b191a00bc2d5809516de20145f68811228a4a4c0788803002a00bc2e38c05001a))))) (q (q (q (ReplayFast.packedGroup 6 0x324433494bf00c2030c0918d290cf612bc8dc83b48247496c6488669297e018406181dd02ca12bc34b8a51024616940a941238cd2171468a843b0e8615dc09184db0f3e141a0b2cc910cd252fc03080c30b1217ec0a885c51822280c3a1859f014d052e1b8800d14c61b1c25a85a70b662f045ef826901a6365c4d08901128e30cc1a2901b03f607cc1138bf51f520414081866904da34a40508193015207742c48093232202bc5e888e50afe14342cc406d804600d492d86c703c6059425a85b307621a743ff89c900da052c8c0919102b617f20b2c023006a496c0f1800d16322db4363804302ca19a47028465096e12bc5cd8a5102ce2f040d18195297e3154990833922ea053c5c283df0826521c6b185ff127e176448b833717a1068e01a8023001a1844047925b14a210ea0b3d25b1c0a12bc52886c70cd2119421d81670c22023a0b3ce05095e294421d84b70cd20f840f1819515ea52fc62a87571a2a4c8413c800b02ce048a0b2c00d006a2ebc011925b03c62db43638bf521561b4c1b0839b18062e6c0b2819526422e142098cd91782068c2d2935a834700345b68baf17ea496c855836107362e6c0f18c0302ca06549908b85082633645e08067076501ae2d28bc080cf00345cd8c0302ca496c0ca9321170a0f9c5b684131012191c0cb80671d7e25844af89651b5a281c48b88c51c9635843f683bd0c9a07fc0678749050a1c942a0806b13ad065606189c918a9059625b819480cf2e6c780883b00061f0494993d112ce2ff201ac0350b7a019c00a83a30b720f444a04067804600d403385bd10162d0458081650b6a2d2444281970b7216a45a18b45153a069459e88890436068c32686510bc217942748b470b1e31fc50c8a011afa1dbc1c881d32039069644287151bd22d5c2f28003168d068e4da89b118fe323467a8a01169a1dbc0e9419f90162a745a285bd16022d040cb888510763be46f481870c9a2cf45a389b1061a0be44178c8d1c3a366450086692039059601a802300ce16d4308880b16822d240b28b5700062d1c2f285a9030f16f45808197168a2a742bd864d167a26d42dc8c7f1686463c2c78a29169905965a485bd16022d0442085a911522d14a6c87151679019e2de880b0d8e0ea473b844f0b7216a425083110436019c5a18b5116021b4c5a68669021a044e59e803b96922d145a88a9d0ace365c63f89b5143224445008b470ede00ec0928e3e821b19a41d485a900ce2d14250821b0b7a16e40218d870ac608340e98ec50c5e0bd433a81eb215a1dbc5128b4680cf16f42dc80431d6a0054a2d94e2806b008c40586c70b7216d42d485bd006a0404086945700ce04dc0b181131651058e654821b073e43d465386091402286463f858f0b2612ec0638cc90f3201cc64f8473089104de1cf86690ede00ec35f817d18f6016c77b8acd0ffa1cea089cba10dd62efa080cc6f2a5e2c7c5a48b4516022cf41b2874f153a034c6cb8b4d134219a44c489471d0500d62da85b90046202c01a8611026e22145a48b2d025e040201ac5bd0b5216d42dc80231016003401a821b030e0434a2b8067022605940b14113a8ae19a44058067021a000c3638b27166a2ca4595811315da18049578305136a200463f884f0635059633480030b7a16a42da85b90d8e05949578305100209d44288013196e0f9c063819f0dd62c5c3058197007a0dfc804419f961236045d68ba114da265c79f416582ca1bac1fd8ba082cb2c5c5df8bcf02ca2daa0c3c0030b5216e440586c7111e04dc0c38b1f16861b6c5a6866913121e743ba82f1095e1b820c3c5bd0b5216d42dc86c7025e4abc0c38b2d15fe2ca459581651641061e0c38101033a1b6c5848d8102ca2d720cecb1317962d9c0b2c5e50af504de5c58b41033a2c9201ac5bd0b5216d42dc80231016003409b8165006a2e2c5a0819d8db604bc5ca4035901616e42da85a90b7a0594363819d16922d0c5a28b0112262a7436d8197258e2d34009866913120c341ae877504222d1c2578585006a179425d864d1bc63a7a0cec6c7025e061c08086090332070c63f8a191512196c9f0876f02121be20ccc12f071a0c1487a88a121fe427c457807302ea0cd2080c1011749061e5d086db177505d61c68305025e43fc06386090b2631fc50c8cf31faa1044009914b0802085c14882c90ff60f720b2cb25165a2c7c5938aff165204bc0cb86090e2a2cc459084c513d20e341828b2b147250bca534137908216f42d485b50b72202c363810d00ce22a49578137164a2bfc5908715165104de36385b90b52515c40580670b6a210445492af02a604dc0b1cb8b0dd62e620a9c6690d321a6c25781dd1e461d0c0f488ea826f1b1c2da88411152208c40585b900ce4abca2b8669021a16a439e81371a52054c0ee832f06461dbc01d87430b12387473784bb0bc2004c2d08f0307ce0b3a09bc5bd0d8e202c2dc80670b6a210445492af0d5a515c33485a9096e12bc2c28697264204dc37583e882a716d442088a910464abc33485bd0b5216e469494ff065e0c8c2c485e128d6464470e8f0300260fa44dd8642826f2c245938bad16ba2e2c172841f026e4c84061807302fa018403a94e9204d04de5c580131dfa25842d48dad1ac62e82089c0030dd6159c5928aff16562c840cb85e50ca626f446184c91d7e) (q (ReplayFast.packedGroup 6 0x73c1024031a4da011410485b9143226d44b086470cd2004c10887750062202c0c99185039a2d04120821b111e32b41a5867508ba30f20e6c5bd0b5204020c9c5b910162d0c2f2888120e20ff2018d26d0cd20114104896104221dd424f883d143227945aa8031230a064c2de8b1a8327191c02285b917621f7c53381ef0cd2008c1be803d1ed22614480892d045e08c40e4831d039a0b6c34d8d270e7a06340c9876b17fe1d7c566873b0ede1e9c935822880632d5493686690eea12bc00985c70c8e087c2de8f9d0b5200c44df81bf0f3a32aa10fd26d0cd22e74120821b093216f433a83ae842349b42dc8669041a039c2de864710163b045808b43167a3ad44498e770b5200ec10d4209808a0844104883d0026286493686691c32087c3b78a0b13ca274c32380230446039c18891851016179451a8b4f0c661fb441f850b148e1ca477383ed04ba0b9a111c6471cee231c98d914d0435082693680450cd238643b78a190b8e191c1dc85a90412088c73b88c72636086c6cc8256844749b42de8a190cd2386410f876f141627944da86470046039c18891851016179451a8b01153a2d3c319883f0c7e142c7738289030e0fd210fc76f0c8e254c3d3821b0c060812108c21d24da0114104c6690b52081e2dc8988840b086c9358842835b219c58841a198ea2efa0a2c567121e35a208ac07d1002149ca8c40f595d20d045168b07161a2bfc0f781f720b20b9435f83e30ede051422340a1835a2d02022c045233102760b2864c8137114c6274045801a302494e866903da1cf40228801001a2e6c334830714a22e1466484af09b212eca7f869d17820ca42c485e11a9609a49ad858f12fe1fb2022d29d0cd207b439e800d1812298c230846510020c1c52883050eba30445c28cc9095e2ebc0228bc1097653fc34e81eb06460ca42c485e1013614d45ef8269014217f42c780f7034204ec04e899918fe04544328a07136a03d441f864d1e9605841f583cc83db1a640f4c4af0755026e6a585fb29fe161c04d41bd86d600345d78bc117be09a48098cbb0a7628646d68c7f037907868e184b70d3a0cc42c441d38182435c2c484b7238507162eb8bd0837b3fa406b40a181423d920dbc66d0cde1a2c38341b58d32200425782c2835b2cf41b48b4483471894005933710bd01b606990891b2d00d65eb8b9310ce22340cb821b07b6000c56e402f90ce2d92011c6c700462024017929d24da00d45b2806d0b72360c2d485bd174e16d48da8b1102ce39dc572886717dd059e4048bd710ca4a744058be90ace059c18b86091bfe365c1ed8c7f031a26d450c8f4b122235bc21685171266165a0b3c865011e22a40018a8080db4a7403685b91a4501b6936929d00da00d401b85b90d9d00de40483a516220e7c5c98b65006e16d45eb8885011e16a45dc408f97ae2e4c433857b0436000c5e4406d8b721b3c00d8d22806b4a7493685a90b7246d401a86cf08be348a01ac8090d8e16e45d385bd00862c442da92af10ca0e342d4803517d21b4c5f28c4b058d00d64048bd7060a0e3443d8e7715ca2f945c98bef098a065c9308c9b147227a4208938117ce09cc5e4402f80461b1c01a925b00da0294011803524b601b418286c7001a2cdc0478baf0dd61b6c6018bf5192219a4a5f8061018602442d28d4b0b1212bc791821104260f94aa1879f0ae254a4178876d05fa397434b867b0672053c0174091992219a4a5f806101860c1404884af02ce3d9c0ee83e50656550c3cf807d05e2478c72e87ef05fa12042244167895e38bc6488669297e018406183050d2e1d5c63493210b8a0cac03c83e504f208449614091992219a4a5f806101860c1469486990b12077402881b70b8a0cac4d683e4811f003401a8b3700da008c92d86c70b6616ec0208091018627246828767180645ac04786d51c5e2fd2048c00d006a008c92d86c70b762c642d98bdf0b4e09a45e084b500da0c142c485e101b207940ee919117a2052c7d5869901e62fd4335866d0daa2ff460181650c9a192c0cb8559173614241c38091097628e49494165936a26cc63f89310b2609942e7414b8bc200345ef925b060a014429a84490bfa2e6c9ad8151032e19344da8c7f0b1e123c2c940d9896a16247cb8051067101b6011803524b601b409085bb01b1048606083a103c619ea06cc00d006a2ebc011925b00da1b1c59b86db17ea03642d58152821753b4a2e88590aed036603686c7001a00d45d78b370dd6300c011925b0db62fd433494bf021616dc6488061008a2db434b875723aa16ac5fe8bd1178209a4288850f01b22e14183903d296609d49ad836125264f4483580d681b3496c2d58269178203042c4815723aa3c045e88bdf175e1bac6018b6d01b2109c20992931736225c04e40d9a4b6030453180d9128a36b448488c50b7e163c41b8c1481b3035c1b08225022a031c1a440d786820d0c0f981f701ae0364008410b975e2cdc36d8bf50dd6300c64886c724b619a4a5f8061027603045b68a631a523d9c990867b095e1cf45c28361073a29445cd8dbd08260f9c0a785b717be4d6c2d5810b178209a40538121068207bc11182c1038d04861f38413127e25145038917121223143f681551fd23d2c2f2812080db003401a8b6d0046496c40586c7163201b459b814b175e1bac36d8c0317ea) (ReplayFast.packedGroup 6 0x78c34e93210e0a2e1460183e7060504562c0800d02262ff40dc85ab1a962f7c3358b6d16322e6c1b685e1003e2f4400a8bf5166e07ec09880ad18064a4c9a987570815044e0068b9b0b562c645b68113166e0ed42d2803d001a00545fa81fb0e3e0db42f08c09003e2f44531802317be17f402d80c302a2057433d91df27fa07245c28ce307ce032c3a641138e3e160400f81e30b4a17f402d815b0ffe1a7434f870528d5038e0068c09003e2f4400a8bf5004613143f48fc5075a300c4bd9293112a31746c4871881531e0c4d440a1898a104c66c91691632048459b401f802a01fc8cc929d003e17dc8c885f503ca0284054876700a20a6c2558a31062502a60f2812a814304943d4401fa53a46640068003181600545fa80230bba175c08b85ff003e2e140bf8589096a12bc5d78a5101162ff43c18deb17821694400928d0d1e3a0419c8c5b142e0f7c1d38b9a811719ac09286ba803f04cc2eb4015803e00548cc408385ca18ac11c4045801a2f7c5d78cc9135a12ec5e0826918c9005600f80150de249b200fc0150106011437888210dfe16d42d483d9003e0284183803114a2208437886ff011616a42da881b21be149c05486c52396216c26b88768153294435a87b1289e068c2568445238605e442f40a18116200200fc045002a1bc437f808307b2208404585b50dee0284183835d2422007c97240a18b5216d490892e50062023e001801e808b0054047804501422944664929c814310ec94e409b8b26163c06684ca811f00345e0808316320054604929d0de61bd43778baf0b8a2cdc7178b6d0136023c90181a90c21026e1b880d3007a008c00680a90b06040c84b88fd11ee07cc4c08c6b013e365c25e85ff006a0712047d29d1c5e020c00a86f30b8a1bd4006808f0cf610ec1da830714a206a43ca84af0bde1622047c1e50d2a05aa041c5bd0b5616dc2dd800d002a4a7437a8b370dde300c92c8e2f16da302433480831736023c06081e90b11023e94e8669001a30245d78bdf04d21784037904b252626f452088c319be2e12041c00d17be2ebc2b382691782298c0608023207a0e745c2867b03ca1a4c34a93af281207ac5fe85e117a21d046d88145136a26cc4db877718fe24c470b81551f8e209c3b5406f883e06f2022c6b3116d00de47c88f7122e31ac1e085cd0b2500d6006837101a6040c84b88f703ee31ac6cb90190b9a23440084031843646d40098031101249fc0df403196222cbc5b29261153100be5b28bb917ae159c01a401d8b6a484200ac04500620054017882310ca006c2dc85bd008616a48da85b5003a16042c28037115201bc0478b1b16de020c93f8d9709a2175c63f9529143219c40c94083843646d4781808301164d4c0df408f90122e9c588816716c9020e58d8b6f17a6034c3df9387054a0fe456c406f84fa312c9704037805e006c97285b90b7a010c0018ca9003e01bc0a483d8805f16f42d485b50b720e7c1c683a3005e00dc0ec8003064900be1c6839f0b5246d42de85b525ca484400f800304360284404802f1621007602285b90b7a010c00a80311046006c43292e5022600740018ca9003e01bc0a4401f8b5246d42de85b50b72038c4048a811622023c5b2401d8062011400d88230b6a22a400e83f907e1007602285b50b5200c400a81130b72020c2de80431046006c454820b003e04547818c4b04364b9443291b50046004c0da86730ce201cc0e787471da2162450c8a17143617844e08c7f1262274470b801d0b2602c464584c101362fb20dac21b10022944a2784bb0b1e31fc50c8ed11c42081208ac01b03be4754338873918f617c48e68ac5079650a2089c0150062011400d92e5104621942d491b50b7a16d42dc800d07b2022c08a880126a60c240098743097602d410d88a9022607ac26884030b060cec8b9815905aa012450c8c7f00c6163c404927e822746d4781858f037e31fc4048a81136a2f5c6d88ba6816b16a48da85bd0b6a16e40018ca901c6011e404828a802b00c40228669025e00540f6873d0b5216d42de880126a619047178a5100261d0c25784bb29fe1a740f58323065244ec2c4946b016a086c3d380472a4a1cea05ac8650b7200540978023108222a478181370efa081450c8a1b18fe385c2c787cb27ae2eda050c8a9255e0762018c045006202562da88f4806301142d4926d0cd200c466b88010006191c02281cd0b72086c05085bd041a0254073880b1602044c5a140a18b7219a43ba84af036a04d42934095a4da16e432385bd1cee083404a80b50436202c05041cda4da19a436095190062191c022819f01ce202c5a384d10b72464498294fe833f19a41034031a4da19a40228031033e081c0cf8045006249b433485b90eea12bc0da81350a4e49a410a41b580fa01e4aa1419f8b520112086c5b90c8e202c2f281cd16822a745a288850b1e12ec655876f0f3a086c4218a1d118a19340cb85bd160100c60188c7f0c8e49b402285bd033e16e473b85a9012a02d498d880b0bca0434580419fa4da16f432380e70622202c2f28b010b5204365a2871d030e2cf40868b408063191c9368669008a26d450582090b7200c42d482110b7a06d4166873d0d3a08dc89d8865043e39dc05a819f0bca20fa10fd26d01ce461440585e5168641c45a24211a4da19a416687748327))) (q (ReplayFast.packedGroup 6 0x162433d85a5096e0d841cd8bc126422e6c0508b84809f0054019800d0082007c03580399392030c0f1800d0b6e2c645b685b3175e2fd401184c501a624bc822899d134207bc61c8947007212dc03084af00e6088452881c704ce0a64062833280732724061800d01fe1a7c82481251805007e006804116da00cc00a8bf5003e078c0ee8b3703f600e45d784b50b4e04cc2c44039801a01045b6801f03c62cdc00a8bf5006607ec0278b1906e207245318023025600f45fe8ce3045e19ac06780cb12463174612910f1b6601ec3b7803900ca1cc2027c023001a16ec5d785ab178209a4311401f801a01045b6801517ea013c25a84b7095e2ebc528801f018219ec22b932106c22e6c5c280a100cf16ac5e0401f801a2c6402784af14a2003425a8baf096e007c6048f0117be01045b6801517ea03340338c0301b2272440040d98672115c99083df17360c0c5c24067801a2f7c60487bd032a19ec22b83611116019a066c04f095e2944980404f803e00346048bdf00822db40198bd1002a2fd401185890182030c4e48b190d3e1a743b3904918062ff43b8804f175e39644f28da910021a9c1748a50809f169c3858bc1166e123438e4041801a005400f8033008203340278c69163230247808bdf060a2f445fa84b5096e12bc5d792a71736222c0cb872b178238b43209301139203a405283392642029c0a7813900f21ecc51d40cd81b200cc027c0cd0b11010601980150082078c06c804f013903663478e2c813b16cc2c480ff13921c6c34c404f80821a3471640418b6600345d78e2d001a31a458c80330cd627248ed8bfd0b124ba42d28387093e2cdc5e080e3173500ce33e800d003e2f4400a8bf5004616040278305008231a40ad8b19013a191c2fc8d4b017a3dac5cd8bfd0a22143c28580d9175e037c4e4829b25d250b401985a50cc2197c59b87bd17821fd401e80e3098a1dbc1ff904112de264c2b640df8d3e1a743b391bd0e350366006804f0082005400f85810b6602766348b19060a056c2f08bd117be17f429a869f0cda19bc4e491db25d20ce41c38b9b111649940cb80d90b4e2f04134809c81b319bc33685c501d2029c08b83c706be085c03e849b240a17fc8f64041809e003400a81e503c607746a58041019a03641c58e2d0cda037c64340d9975e2f7c0f18b3703ba0794182833d0bc22fd458c85c51c5a19b4346868901d2029c87f8151070e01845cd852d0262300c26988a701b2126c0c892051b720d7c42990e681b301f43d187f28083013c02080cd939238b2020c1e51a9600340f181dd0b02169c1348bc109ce2f7c59b804f060a1784604801f17a200545fa8a63004616ec17d8b190082052c07980d903ea07e40668a6d133231fc50389b50c7e192c326851b032e06345cd857f0892263c26f83df0ad61d4c41f40cd801a00545fa802305f6007c5e88a6301a2033419086830a2237945fe876f1c1d036600685bb1632072400f8bd1002a2fd401180d9018e044c83d84bb19920594053864d022e03ec07c85cf045e24b44d54113804626644ce89311872173c355811709760fba06cc00d003e2f4400a8bf5004629b4822899d18fe12ec61c89b50d52192c3b785590a121a2438187310c3d013e2c0800d003e2f4400a8bf516da013c5d78113166e07ec06c81e51a96169c5ef8bc10b762c641b88a58826700345e08023018201cc58c8cc901a612ec82240d9801a2fd40898b3703f62f4401180d90182030c4e48b190d3e0dc439e90490ece2ff430f8c030a22143c3b889c5139a27444a38729068a30c415b80cf01a6032c0088bc103560e3c03940d9801a036434f869d00a20ce41a98a5081b3178460487ff0cd60ce406c8bfd0b4e16ec2d983df00a21c0c5e08b1904d203cc6018c1d0e8220fa089c70b0762078c34e8051094d013e0068b6d0b02007c5e8801517ea139c089858b098a045459b8121163224bc4ce8c390b8a00340278d4b18060edc092caf917f904562629087221e2c644e58909231e22aa089c4e7001a2db42c0801517ea298c0118bc10b562c640898115166e0dc40fd803d024a19ac09981c919c608bc06780cb12463174612910f1b6601ec3b784bf0e76095447141338cd61a7c7b6869c824b00542c084e70b4a00342d58b19166e00f400f8bd117ea298c0118bfd0a1e04ac0e481330ffe1a7c29a85fd02ae0492099c1c903f60dc4230815b0bfa14d4296869f006627248ed87bd067211ec23e87f50ede36cc4e6892d128e08c41a28e93050e033c175412b807a07ec1b8802319c608bc06780cb124a248c62e8c25221e36cc03d8727036612fa092c0c3238600345fe801517ea008c19c91b90ffe332434f869d0976166ca6187d70fce1f9442d84891816362c208930c822b078c1cd85830cf5044e0068581178216ac58c84e716da1784604801517ea2e6c1b6811300ba17e429a8bdf111604545fe812503c61a843828c031cb2279c45f4125801a2db458c8b9b06da302400a8bf500462cdc1da81fb007a04943ff89c923b60cd40e483df045e24944918a0718ba20fc3908db2824b003400a8bf510024d4c5288b8514a6332208ac00d003e2f4400a8bf50cd605f4398869f03c62cdc38d81fb0f2e02b46054113801a2e6c2c085ab16322db42f08c0902262ff433581b91a9601845ef80c3022a) (q (ReplayFast.packedGroup 6 0x36c2066c01f0b6a0c640728009067a037c00a85b90086538c59c8b2d0b522cd45938b3115fe0cf459484c508ee24bc10d899d1126385c61c80cd1cb2090a072c009003e039473b883d1eaa128a072c009067a037c00f8015004600642da808b0b6223d406e8b1b17ee2f0c0ec85b90006223c45c89bf20a2116206ec80b16822c045a28a9d0349022e04585b50b72010c06e8aff16722cc45928b29165a2c9c4428715032e086c4f480031655022e19e926d236a128c2da8ae50436076440481ac803316a400f4009867a037c00f8015043a002400c80171012202c07185b90115038e2dc85a900923d547bf8b110f1646d2024c7cf1699006606f801f002a006400bcb1b17ee16a45e19087002d006600c8009043a0cf406f801f002a20240248b930cd60424371808b8b523b6a024c01f0b52202c0248019043a037c00f801501c62fcc5898f7f169a2eec33581470b6a2ea45ec935301162f2c38e85e51bc641c2071c80b0092006406f821d067a007c00a802301c6227c449821b01ca19ac08485b90e621d3c3b78d3326a607b43c380571e0503964049101236a41d450994c681c716e4066c74f194e0e7c38b866b02124d4c9d7867b0b0a1a7a024c01901be007c00a801d019a01244408869043616d42ed8bd9161e2edc2dc90871749033600f821d01be00545fb85b90b520c2a00cc0df003e005401181cf0032033458d8bf706e207ec6d989cd128e0392066c865009222044348233043616d45ec8b0f06e203342d48411141101263d68bf30b7216d45d685a9210e1bea00cc01f039e037c19e8015004600646d989cb1212038c2dc804881c7008c00f81cf003236cc6d489e5139a251c0fd80df01c61d1c3e580f310122c441b8834501a608ea079c5b50fbe005a071c023003e073c00c8db3139a251c0fd80df01c62c6c1b880e5868a034c53e40e38046007c0e780191b6636a44f280df002a01e458a85b50b72376203cc1fb0046073c6d989cd128e0dc41a280d300f21d0453a40798046073c6d989cd128e0dc461881fb068a05b46d489e51fbe1f2c3e6853b05b615fc48c80790b6a16e4645407983f6008c6d989cd128e0dc41a280d3001a31b4405867d138a27443948031025616e42d48ba0806306bc0e84019803e073c06f801500462fdc5f88bf3162620243a085b50b722f645d48567007a35a44f28e4118fe13cc27a809f092a0ffc4b5897508123d5c38e908a8013037c00f8015004611840188009003a073c00c8bf717e22fcc58987411b2627844f58c8d118a01e467e821a80f32fcc00185b5179616e45ec88571751006601180150062002400f8461003a073c06f833d151a36cc4e589cd1212251c618841d083616d42dc8019009316a431840199b6636a44f289cd125a07ec19e8a8d05ca367c6c984e50fa61484147853b003201243ef8bb0809336a44f289cd11863b9c8168b14801300c406f833d151a007c00a8023009201e42dc8f7f03f60cf45468461043a038c4e689471c9a0d140098009236a1134069950081c70cf410e85a91a9e113203ccf7f03f6086c24b8971199d012600f85a9003e005406f833d043a118438085b90b6a00c45468023089a0124336866f00f2086c98d841f018a333c66d8dad0d9228646798c971775031619e81fb22f62c4c38a8bba80f3118410e8079210a021c3d1812d01c9021e4478c49064e15348fd4079911e000c19e8a8d08c20874009826b08260394865807912860c9c61c876f1b6602849cd8def0339012600f801501be0cf410e8461010e1c042dc85b526a60124447847919920eaa024c01f0436107c230931b043a005419e80df089a00c4546801321960f9c49f89431b5a245c61c8a19077a090c3938048810f244c2dc85a910161132018c21d003e005404380310cd6042438089c30e7207b45104031810e037c19e8a8d08c2087400f8015004649b47bf81fb018a24fc4a18917187236cc355876f0976038c3ad87591d5a030c07980310b6a223c661885d04d616a45394031a4da03cc0098461067a086c20f80310ffe294439d944f04aa12a41de85a907ce1132018d26d01e62ac407c80510b5243ac01840f9a16a0ce40dd81590e7503ce1838c5121ee42d2071c4610e621cd43ff86770cf209540ac8073067228cc1ef80e30436107c1de801304e24c841e28295103e208474d40e387be1cd4447877f10ba0f1400940c583f639346188ccf002610449c9821a810f037c19e8a8d08c2007c00a801d010e4b947bf81fb0a62023c10d4087803e118400e80df067a2a3400a80230cd6042439886e30e721dbc0628b1b17ee30145d881fb1b6600f404340c584aa118410e833d1016226c9a98013018a0b941f390fc81bf16f400f40d99016179431986271681033e0c888550aad01360118a19142e36a448b86a90d4e0ef41df853f092a0ad40d8811f023a165c499860f009a1452066ca5525e1032e5d18601174901062dc8bb7176a0c7c5c68ba1111a35a44f38040818b2fcc5b58b3512e24c5a056d14b08aa060428140a1a78a2eda03dcf710ed501964e38b6a803f007c8cc404f823a046c2df84150ed5007e00f929c8083159c4f7403383f602b200fc01f001a00545fa804116da16dc58c85b3175e00cc59b908700d500ce0068015006601045b6801f0b662ebc5fa81e3009e) (ReplayFast.packedGroup 6 0x4c6c7248c6f16721bdc00b403b908216a400487fb24da012c37885bd29ce00ec432913b0b6a0d8447a926b263621ac73b8bc324fe01b44c4403b8b7a539c936804b108216a401d8b550b6a038201dc5bd29ce49b402586f1062a16a400487fb101616d447a803b01ba39dc080404b9082012c2de926d0b6a23d42d4800900460124043883d1056094466b81d92636033a025c315108216a40049185011e16f4a73804b0026109c06f8b5510d24d4206fc80b06ce2fdc66c8bc2809749b42de9185108220bc416804b257e202c434844f0c764d42047c5a9107a16f4024c04910160b2c5fb407d8f5a210400480230ef236cc61c8a1b18360814009882f0589010e4bb8590805f109c009401fa5ca1f7c2b3938280333da44bd8981191a26dc4888750802b20b400940098046005400f80df0012023c021949100fa03cc00c85a917622f84936838d1efe46d4017821b24fe188c0f7914b18c2115404984110872326c4328e48805f49b4444802e8033023c03e8bb101be03cc5f0804324da0024a48801f002a3dfc01192e501f2000c5e98019236a02ec8c781ef18fe01544da801d15d903e697280f91efd03ce2da801e80fb010c0049491003e005404780df004620245d3807d01e616d45eb40f3a5ca20245d38f7f0c8e2204079800317922a042d491b5120641c2079d2e510122e9c7bf821b08ee08ea03ec80924da3dfc03e821b0b6a2f5c11d80e990d602de3048c9b0f6a188a03ed26d111216a4017404381be023c004801f002a008c03e8b0316de2d9c5ae880b167a010c2da8f5516c62d6c1168197016e000c5b085a913d22d7a05bc5b510162cf47aa822d16c6086c05b80b990162cf464d832d13d210442d0878316c209cc5b44043801201f400a80df011e010c00f8b6f10162cf4a718b2116ba2d9c5818b6b0172086c434801916be11dc700845b16c617fca008b608173000c2da8b6116c612e405bc5a916bd01f61b1807c81270c3c0bd408791ea086c089880b17ee2ec45e192ff24fe37aa03ec01f01be01f4084866d0126005404785a901e60e5c1c6883d0726008c2da8821103e23d4043821b263602e408b849f0226202c58d8bf725fe02da05cc015003e16d404792bf043619b404987ff004600343b381b7017217dc0a880a71e0603a4063880b0e5e03ea043c01f0b6a23d441e808f002a008c00180e910162d0c5a28b4d153a37ac868876f0732021a074ccd7003e16d447a808f01be00540118a6716362fdc5ff8bc301d202ec287851101a212ca08bc8f5107a1a8451081e700be0a8c14e945d257e073c8c2800315a2335c00980d901c904261cb838d1e1a04d2079c66b021204d43988cc90aa6138a03ec015003e023c2d4802300fa1c241e880f30cd6042433a869881e716d447a80f3257e03c4405811396862a7439740f18b6a2fdc5d888b901e103ce2da88f529b2219400188891126335c0e780cf01cb2fdc5d88bc3137e37aa067c80b0bca061c5a040bb97ee2ec45e189bf0c4501f600a801f011e16a42da80bb0cda33242578e2d100236642718f4900fa154c2a887011036405442d92be8177007c00a80df0b6a16a405d813521fe19ac06393b3115e033c2c0868f0bba4c4c66b883d11ea03942f280e8819f037c00a801f011e16a405d90ff115e4ecc06381350cd613842da8023001a16242f080e50d0a1edc10c9425255e05748c8806110ca14b4067821b1e0603ec08b80f302262fda08bcf8b176e37ac5ec4113801a0054047801f01be16a409a866b017643fc06393b30b121784072942523221a14957886509c222bc3db821902ba018429680cf043603ec1ef802301e62fc45dd8bcb14da00844cc872113b503ee5d087eb00423602079d2af10ca43fc45785b501e603ea067c893019e45dc1ab83dd059252aa07dc5b504363c0c406927481e74abc432952f111e086c78180f3192e33b443740f3898a05d451c8b9681cb007c2da808f01be0054011883d11ea039441180e910162d0c5a68a9d21a2223c39740e9811e037c00a802314ce2c6c5fb8bb1178622e45aa803d0b2a41144ce89a1130224042788fb509261d92072c5b511ea1c0440d92bf039e461450480030882112c66b801301b22c6c5fb8bb102622e72066c0bb01d243fa047c5b9003d00be182838d10024b24643802f00c701cc450909e805f03bc0e084c28013007c2dc80e50012461493680df003e0054011806310162d345808b4300322d14262892f133a30e401792ac80c7007c2d48bb1002a2fdc06f8b1b001249b4072801f00462f0c45c892f133a30e499d802f94be19ac0848e208013007c2dc802f003e0394031801d00120cf406f80150086538c57f8b310d5a2c945938b3500322ca43898cd9136a107c10d80030b6a2cac5768b2c805f007c072806301be4b942dc808f10122c445d385a9067a16d4017408f803e16e403185b5002a3dfc07292e5003e007419e808f01f1018e072833d01be007c00a85b5019a4b947bf85b900c603cc07cc5a90cfd03ce5f080df16362ec407292e50ace00547bf801f0046000c4498bd30b5246d445c89bf01a61c748228feb1aa60bec6f28c7f03fe124c28e85150ede2634564885d0a92004c208818d023a236a031cf7f25ca16d440493e917ae2e9c2d491b5098a11dc031821b18fe000c4da8add1502)))) (q (q (ReplayFast.packedGroup 6 0x2d7c5e191b516523d5437886fb177e01e45dd40178b7a002400a821b1052004c2da80030b520c943568017003200fc1f3801f16162d7c5db8b29114a3afc2098961096236b45df812f2195007e01f85a9002a086c2da80091052004c2de8003064a006400b8825003e2d845b18607045a2c0c2f2819713d219345b389b7025e385c0e78064807f16a400a821b0b6a002441480130b7a000c1928019002e20940118b9105fe3b6c2f1812f0de2054c0e7801d07d21cf40a2401f8b52005410d85b5001220a400985bd00060c9400c8017104a0f9c209801f178e00fc0878686803f004c20983e70b7a1ab43fd8347145a2c3458a85e50c0216fc6d68c7f02220d042c786f11d6d00665ae8b0917422e941a38b8a802f011c19240158032007c00a80170b5216f43788009005e0e343fe87fb049e28cc03984550d72161424e401f8012005400c802f002e117c1c688410b521ff43fd85bd255e093c2da88a91dee00ec2398359018e22bc00f93f30e5a01440f0401f80121fec01185830b0a01cc0f08053093a46d44ad9511094612ec2c9801f007a40fa01dc24f001200bc22f838d0ffa1fec9b68ab50b0a01cc24e845509ae084c11f9201001647940bb84828033005400b8019255e21942da85bd071a21042d480090ffa1fec011803b21ea012ca5a88a121fe22a484f93b31dee02f419a872d0a6a0782025c015002e0e3400c80230b5216d49578865007643d42de884100121ff43fd952f017e0a4402e80c321fe0cd487b80c7115e0574009805300ae012c5d08ba503322e2a02bcbf717b22c4c59892c71729014e2ff85d91e05012e2da85bd00962c2c5db8b8d17864b1c594404ba55e21942c9862318fe07bc50c8caf229500ee8da91011efe02dc4ad4019802a005c1c685a9004616d400c87010e1e46d48808f7f0c12256c31181ef18c216f405640198b6a005400b838d108216a400487fd0ff6008c93580190b7a20ac4178057039e0aa493b85730bfe331c2e88205296a1a4455685891432286c0c28e5b240236a470b92751dba02843a080731ad203bca1c8ba8803316d4420926b002e00542d480090ffa1fec011803b0cfa52d43fb862d0096150c0e78f5b0e3e29740298019175a1de45d440198b7a2104935806d00321e842b380e9177d01b658587ad08ee2c4a029c4930a3a0a7c1ff404b908216a42da926b004600ec2de87f71e06081450c8a1d1b5223140508a5d0bca012c5dd8f37215d012e50b8a07143236a463f8015002e0e342d4800900461aa40f7914b18c211540498411018e4ecc92b821907be0f2441f80130e82013201dc84124d646d488092e51efe256c3d78779065900be1cb86ff0ac5005e2de80150b5200243fe87fb0046539c18a926d002e1bc4aa0883d131207bc3ba849f005e1dbc65584bb0076202c5a28fc512f631ac2c78609012900ee420802317863f144bd8c6b0076163a017c49f00121ff43fd926d0de2550441e94e7004600bc5aa85b5108249fc0258f9d0fbe014c102404b86fa00f442085c32636210c50c88fb124e349c18e822e805f127c00487fd0ff649b43789541107a539c011880b168a16d447a8a011432287c7208c7f11863da42b391851f3a04345a08cd71a8a1c8a00bc017062a21042d48023005e2f0c5fb8deb007716d493f402f802e0c542d4802310162d145a6832d0129005e00a88410b520024017880b185616d441592b7002e335a017c76f24da210424392ff0eae270c078814c802f1dbc936884110163e4461585b50eae270c7ce873511ea033c51040158b7a16a400a80170b6a2eda00bc017002a16d40178be0806736946d78a60802f00542da8b62802b21040048023002a005c5818b5d16de5244a72886b00662dac7aa812f16b62d9c0cb80b880671fec3fe94b51642182423b81d516ce2da4378882d02fa004c29e92c716b5005e00a86090c8e21042d48009004600ec00b802f163607646cb839f18fe286467f8843002620b41ea801b039d00562d48b5f007616a45e185a917422d7c585864700121ff43fd8015236a2e34a5a8a91083e2ca40198bbb025e2efc14191b280672e3420f8841049600cc64b882b176900be2d48015001200ec00b8809005e0b443fe87fb0c1206b4a5a804b0d5a04bc0e18edb011603148a389a0809700243fe87fb004652d4356804b15fe2c1c3d681d500fa107c65d8b151626286450f882d10561bc46d688c301ea004a025c6091082034c38a8d9711222e645928c7f03aa286414b402f90821ff43fd8bd7161e2e945db886d172252d40698bc71522107c8bc8dfd105633646d6927b17b628640978088802b202400485a90076005c3fe87fb073e012c03694b5002a2c3c5d28bb7165a034c1b8908717b21bc487a81370e86008425d8bc708b220bc017401580121fec3fe94b5101216a400a8b0b17422efc5948567010e26d450c8911176a20ac41781cf1836004a043c03d06e2008c6d68e411b5210bc7b484f3013e124c28e83ff12d625d4204857f099a48e428a401580121fec3fe94b50c12005450c8c7f03861bc409b8162802b280467f801507e501b640492e5236a44049308ba70ace02c463f89b5143224445008bc910560fca025c39f063239dc7aa801b01c6128a00bc841002e202443585b524d64c6c7aa8bd6802f16d4432884124d6) (q (ReplayFast.packedGroup 6 0x150c3c187270d622fd41de898f05e2253425d8e4120c613b200dc00d0026298c1df83bd0236047412e801784b61daa00ac00d0026300c00e800d0026005459b846111162f7c00b8c0907ce006a00ec00910820ee438f8830802f004c00487fd0ff6003427b8c0923324a74051917f16320d8468e401580261184004888b001a2f7c42087fb002a2f446049199253a229c1f384fb297e464400d8d45002e2c6416b85bb018213fc2c485ab095e1a5c8dd89a5265a19ec5fa86bd0d822db41b08c528037257c4ae8917191a0ef43938844802f004c94e919909f6003460483e7043a11844458bdf108235145178b1916da16ec2d5809123762fd200ac01308c2222c0068bdf14c6143c288850b0c06090450b8a1f122e24c44618fc7002a2c6400b80190036096c1f183bc8037137c2bf86b104ba0afc0f882008033004c2308009111600345ef87fd031e0474236846b08e20d841ef904716a5005e3018241142e24c47e38917143e142c288850f001a004c53182d905be1dac0c7811d02e603540334015802600345ef86030482285c4988fc7143e230c48b850b0a2211844458a630a56065c2b082df0ed6137c08e81730786032412f8598802716e400480230b52005410d80030b6a209400b8cd711ea0c549368019002616f400d880b0bca2a7400e9185039e18cc029401d8e02040200dc009002a086c00b8019107a0c5400985bd29ce00f42da88f5112649b40018cd70b521fec0118bc316aa0df400d8f9d0e025394024871d0e6e1e744c4899d097607bc8fc401b8012005410d8017003220f400985bd29ce2d541be85a9178649b42da88f50006335c4128023039e0394378819f127a07bc52c94e48027002400a821b002e006441e88250f760c542da88f50006335c41480130b52008c00d9185039e007406c8a6717862d545ce8377041e08e423189e313da179c4e888c3148e01ea00dc0190012005410d801724da0c542da88f50006335c2d487fb111e1c042de882309fa539c1d78761003600a440585e5168a2d0400f8b4c8053002400a821b0032005c93687010b7a223c41183af0ff616d427e87610036000c2d480230052039200dc79d003500a600b8009002a086c5aa926d0b7a539c41480130006335c2d48bc3173a00a438080190ff616d444784fd0ec2208c1d7883d104a1eec288867d0a1e008c3b7801b17ee05c43c283ff12da165a00dc88f0b6a1fec39b8f6f1e3e47ea00cc009002a086c00b926d0b6a23d44148013000616a42de801b00322224a7280dd178626fc3bd8b9c8033002400a821b002e49b400d85b511ea1c240018cd7104a16a40e78311019e006200dc3a909410066936802301ce039200bc009002a086c41488250b6a000c2d487fd0ff6008c00b94b515ca44044ad92e50e8e073c02580e5005e1bfc1a788650169005e0048015043620942da80030b52008c00b801917422edc5e191b5177a006c0e786fb177e159c3a087cb0082279402a803b1b5207bc8d4401b911e27c200cc017071a16f40048015043616d400185a90ffa008c00c801b111e4abc2aa87012202256ca888f7f007e02ec0f78c61048a018c519403f90122a045c98bc9003f22140cb872a803316f40048015043620a400988250b6a000c2d48023039e007c4df80470032007417f83e7007e18040d0819716562f34172837f0e82389a01fcbdb178e2cb45ee87410b92189a00cc009002a086c2d480030b6a007c4df88251052004c2de81cf0032005c0118d030076031c013803e808f2c343008b0e803f005410d80030b6a00244128829002616f40e78019004601440238b1b161a2c3c58a801f0f59014e440814480a32ce459a8b2d16562ccc00fc8810bca007a023c0230012005410d8825039e000c2da8829002616f400c8deb0632011c5fb8c0517a62ffc288803b003a014201dc5a90b7a005c127838d002a086c00487fb1952340c02a803b0de21ae48e18ccb087101465f08023001a54dc3d5880f126a0ffa023c0230012005410d8825039e000c2da8829002616f400c8deb002e0e3401f804722022f6c5ee86f122761d0449e8865109e2e440ed8d92808f202401e8017071a005410d800300121ff4011804717d22f3c378913b0bca24f407e8865173207241bf819700e1011e0048015043620940e785b5000616a43fd80230ace2204023804b0f96051437889eb0bca24f42a28b8e808f22040e7873d0e8e1d0404086f103050066011800d148a2c245d280cb17622c9c5d58d81175a179444087410d5e26c44f0864d0c7e3f7c0c685ae802f16f40048015043620942da80030046005c6548019008e2d7458480cb164e256c7938d971eaa07ec4ce81cf1971011e00c80150436005c6548009104a16d42d48023008e181ca488f550de2073c6f58b66808f006400b839f0b7a002400a821b1052004c41285b5000616a401180472202128ca888371007a034c8438f7f086a073c97287470096299c4df8bd317fe365c4cc899d134224c44e88e1712021ca46b481050c92114a025c80911022b745408144808f005410d8ca90b7a002441285b5000616a40118f550de2073c072803f14be009c6d480d313ca49c201fc03f17e5009e0138a5e807f2f645e58bf10a9e1794300801f8e82051200cc0150436005c65485bd001220942da85a91616) (ReplayFast.packedGroup 6 0x1ef40048023181616942d58bdf086e2c64604803d0ace1d043278de117a227944f0882f1c8232345c2809f1eae3a842148042802b004c351807f001a004c5e8850b0a1e002c3b885a7175e1ef4004802318121d042d28bdf22d63c0472c864f028a278c6058605140e20a441f8b8507da0fac101400b8052169c0068013175e00a400a8b9b18061c7c53180090ff6466494e802b17ea02cc59b802d00ba017c3b084b71dd21cb42d580590392077403f8b1902562db41c3843d001e03340758831199213540d388971572002a016c013253a46640068015173600243fe8041001a004c00a8b9b233200243fe91c321ae2c64601929d005602cc59b8bf5175e298c3fd8b6d0256072422b80c30ece00b2015c013253a46640068c0900121ff43fd8c910dde01dc8e194bf21ae018406184570892048a014c00d002600545cd8c030e3e00243fe87fb178200a4015803b233200fc5fa8c910dde01dc8e194bf21ae01848d2801c807f004c8cc800d178200243fe86a3016600fc8e190d7003a01061c38ef7017900fe006801323321a8c0598b37175e2f0400487fb004601743b084b70e5a016403f826917a220c4311811503de01545b6403b80264a72015c013253a00340098029170a2f0400a8b9b1806298c00487fd0ff61c0c25a8d05079e2af460491990ece43bc2d980771dee475458c8f0104d200ac59b836117a22db4287851101a6365c4cc89a1122e24c44a385cf027a035a014c013001a2f0400a8b9b18061c7c00487fd0ff620a44179199253a302c5e8903d001e0fe47398b1916da034c00e8703096a34142d982770ece4a340ee80c300421efc2c48783082205445fa840f07a500760068013166e2db458c929d2332302400487fd175e421c5fa8c910dde048c0ca8456802b00340098c030012008c2308015170a20a4417929d10e6302c5e8801d178200a45d7803b0dde02a45fa403b801a004c2308bc100522ebc004882f17a220a46058613253a46643fe87fb297e00ec6a585b701fe2c6425b84af1bfa018487b847f16da030c9ed833906c22cdc0ee803d024e029c0af80c703121f1201dc461002600345e08029001220bc4148c0b10e64a748cc8c090ff6229c780803b02422cdc0378b6d071652cc3b084fc8077004c2e240298026002494e9199105e1ff43fd8703096a341455e85b30d3a1d9c87b802b0b76078c0619374803b169c009800d001220a4605882f17a211842d28bdf0c063024780880b10e64a748cc803b0b5600740148ce5057900ee009800d001220a4605882f17a22f7c3018c091e0211844398b6d228a287446285ab00532f7c6da8b18803b00340098baf17be180c05f85ab166e2c641bf8197007a19344da89b3136223ec4988c8d020e173c30b8097027e23940574015801a004c6018015082e104c20a8419181600742d9806b002600345d7800d0026005420c8c0b00062f442878417082a15fc4c7850b1806104c00e86470ada22542888c091012165c4b683ff0822008c01485ff10c21dbc3ce865717e900a60068013002a1064605800317a2143c20b84150afe263c2858c0308260074323856d0a223024404859712da0ffc8cc8b6d253a02fc59b8023005239047b49414805300340098c03002a1064605919908262db494e80bf166e105c20a800317a2143c2cb8c0907ce142c531894d134e274c014803b0bd2172c277825b078100ee00680131816000c5e8850f0a92277c2888a630046114c2e78729023e1e442598622805325341f3800d0026298c3a587251072013c1e0401d801a004c0018bd10a1e1644478929d233230245b6846114c62f7c4458f01003a18040158baf0052266463f8a07136a007c3a5808c805700340098bd117be180494e9199181200243fd8703096a341434e87670b7607740618b190296162200ec00d00262db405f8b37178216ac2d38013001a2f7c58c81971e02118444583e717a22ebc01e801d11f223ec5038917136a007c32687250b9a0f0200ec19706fe19148f78106802b00340098c0300121fec00a8c0b00062f44604929d07ce006c4a6890d18fe284400e85b717be007c39e8e09175e019c014c013253a00340018bd10c0233d45fa80ed0b1d007e230888b1e021fb200ec00d00260054605800317a230241f3801b122e257c94e919918062c640148bdf00d600340098c03002a302c00e8c0923324a740018bd107ce006c48b895f00522f7c4a68dad124e358c5b680bf166e0dfc00f802b0c2a062c08e80d111bd00ae009800d17be302c0018bd10a1e008c2a489df0f2216cc015401f8026008c00682bb007a007a015c16f175d0076009800d1812466494e800317a20f9c00d891712be00a45ef89511216253c4ea894d18fe36b428585110a1e298c2d2801d178220cc41a872904ba096c12f84530d860c8401586150b5a1dac017c0ab11b100a668e8ebf06fe2db405f8b36803b004c94e9199001a30240018bd10b4a007200fc5b3175d00761f3800d0026298c5e08d6320322db405f8b3706fe07f431a401588c200340098c0314c600243fd8841002a191c00e85a50bde30248cc929d10e62f041f385b701fe13ec2d994bf096e2c6424f8baf00c2075c09d801f1c06286450b8c7f140e245c84c83bd04ba1c9412d85970fda147c277401f801a004c60180230ede))) (q (q (ReplayFast.packedGroup 6 0x185401f8d5317e900460008013001a001c5e0800b00121ff43fd802300ee078c64285f927622fd401c8771149e009a002c00d0026000c5e8850f108200040038bc100161ef4011821d007a00a400d801116da10cc0168d0305722fd406380048023006c2878013001a001c5e080d306e21b2c21188e700220f0401b811f023602bc08140118a22143c009800d000e2f04531825b04be1dac00880ab006900a601e850b0a1e002c006801314c6008c4a6894f12a239044ea890b005e165c4b68ea50f86291c394876b08a6046c014402f8eee09743944029929e27544a68e41007a142c288850f002600340038bc10016298c011859712da0ffc7528fc50f86163452387290ed6097c0178010802f0034009800317a21444287800b0e8200040038bc114c600243fd802300522fd400b8b9b1132321459b803d007600cc2e485e91076172c01f876b04b60b841e0894d129e31fc149859303960c8201fc00d0026000c5e88001000e2f0400487fd02c240644cc89a1122e240400d84111f5210941b08b6d1d520d5a019c00d0026000c5e88007178200cc30a811d2032173c49889988067008c005800d00262cdc01d800317a2142c2878a630066165c1f683eb09dd00ee3a0877705b609741234033801a004c59b800317a2143c00587410002191c0038bc10f7a20fc5058a0511f636b44a4801b005a034c1b8901b020604142bf8143033500b62088b9b113221045b68433070e015415586191d51005e006801317ea143c0058741000e2f0401183e7002e1fb45058a05124e36b463f89491ac6406400d8b6d082210548fa8591166e248401e82e506fe3d0a00bc3e70a16143c0058741002600340038bc114c600243fd80230b9217a42e5948716da005c4a6894f124e31fc70b90190b1e0b8c25d8ee70faa0dec2758b3706fe28aa00bc00d0026298c00d83c1082e105400b4029801a004c0018bd100161d040038bc100461dc46f58af9004e17244e280c701a6281c5b687ed1a062e6a010c00d00262c640078b85002a2ebc604880b253a001c5e0800b0f7a302c7c7802117ea2be426280850af2398a010c0010e3e002400680131632003c41885ef0b8e002c3de8f8f002a2ebc0038bc1181637fc3b98b8518121d0494e91990ff6008c0108b9b190a2cdc65a802d16da00a48e185190066286482b8d85082217fc64f88af0bb100ce7208c7f0c3a165c499908b0a2612547e2402d86e22ba46d78f5e8053004c94e9199156a0e1c22481dd00e6332426b823f1afe427a010c00b0ee60034009800f170a4a748cc8c09000e2f04011850100662cdc5b686f50149003e0068013002a2ebc0058c090e8246640038bc10f7a1c7c0048023105220bc6058f8f17a21dcc534802117ea031c0698b6d23e2003c59b85eb173500562d98001801a004c004871f00161ef40008075181620a45c28c0900063c043a0919917be34843fe8015163200a450287ed107e2e6c1ef90d6805300a4006801300121c7c00587bd000201d46058829170a30240018f0117a21ddc003826917be2f045318c6b122a29b42e78fc702d21daa014c00d00264a748cc80151632048459b80090e3e002c3de800100ea302c4148b851812000c7808bd10e4e1dc43a08bdf1a42001c1348bc114c60fac170883f141628345028c7f1c2e0a4c4a48a6d0b1e28fc0e583c10132132a00ac00d0026002438f800b0f7a000403a8c0b10522e1460480031e022f443bb85430e822f7c690800704d22f045318029002a0fac41f8a0b140a283c63f8949118a406438e801b0c9a065c21940299f8e3f5c31f40158ed6098c6f190188003002c006801318121d048cc800917be3484003826914c61ff4000800310522f447808b850a1e142c3578a0513621fb441f8b9b07be0fb41f590d704062c6403482628003002c006801318121d040048bdf1a42001c1348bc114c6008c6058d6f1bba286450b8a1b175e31fc6d489d11c2e1ca43e58015105e16ec0008b85163230b412f809a802b002c006801318121d040048bdf1a42008c0038bc1181635bc50d8e170f96146c7458a1713a21ca4140929d1bba2ebc25a8931140e202c8cc82690e3e298c5e888311e0204641dc883f0b9e2fd40a08e0507ea17ac59b4007801a004c2d38baf001616945ef8567007600543de871f00121fec0119199005a2e6c014869d0d3253fc2d581dd03c651ac58c8b370b1200f403989ad19922fd425d8006805b002c006801318121d048cc80090b4a2f7c690803b002a169c5d787bd0e3e008c0168c0b000620a47808b850fda283470b8e59010608d45fa402d8e8234843b9864f1ad22f444f0882f191a29845c24029807612bc25b849f001600340098c090e8246642d38baf0b4a2f7c2b380091a4219f42c587fd0046470c11090d7166e2c647b48e4113ca39646b48de10a86302c001882917a23c045c2850b00590056009929d001a004c2d3800b00120054014800310522f446048b850a1e142c3a085a5002600346048bd117ea1bd459b867d175e1ef45ef92591e0200fa016c00d00262ebc5ef856714c6008c016403f8ace162c006801314c6008c2d5802d963200b44be89811c82281c4db89e5107e36c451f87cb1ada0fb430282b309bd00b601e8f571e823a92014c00d002600545fa86f5166e169c5d7858b0016) (ReplayFast.packedGroup 5 0x14841428fab07c214143aa8baf166e2474018895680172ff44158bd1104a302c30988791781001e0068013001200045fe882d170a2094605800517361064439882b17a22fd40038241188a01ac5ef4007801a004c004800117fa20b45c28c09000a2e6c1f38825181610644158bd1253a285c02689170ede1de41de8c0304aa1fe2002c00d0026000c58c800900022ff44168b85104a302c94e91990ffa1fec011800b166e00140078bf500222db42138007128630e46d9877918061d5c704801d00d50046007800500121ff4006801300022ff48cc929d00160e1c77b9049017a12dc2fc809c801f001400487fd001a004c0008bfd23324a7400587fb0b6600ac00783871dee05f482480bd096e17e434f8589202e0cc433186650251003e004800d002600045fe8825000a16cc0158f8f000620ac41685a50f290016006801300121ff40008bfd23324a740058b3700062c644158bd1105a2e144128c0b18122f7c6c58f010c0600145b684271d9a286450e8dad18fe231438e8bc1000e2fd42d38baf005636c4601400ba29e12dc03b400786e230c2002c013001a00240008bfd104a302c4158bd117be180c6c58003105a2e1494e91990ffa1fec1c38ef702fa412405e805f096e40a434f81dd000a0d5c1ad8411087e445442381a724661cd4451876f23fe04a45fa83df0099001656687350d6e0092001c00d002600240008bfd10562f444128c0b253a46643fe87fb0046048459b80030eae38245d780050dde2fd400390d703a60e742018d4b17be362c2d58603178246ec3118115082207bc3c040078b6e0034009800900022ff44168b85104a302c5cd841910e6000c94e80050dde2fd43fd87571c1216ac8dd400580121fec009800d00022ff494e80030eae38248cc8121104a1ff40be94bf00ba16dc87788a70215000e0068013001200045fe9199253a20ac5e8882d170a20946058c090ffa1fec6018f8f000605f402e805b0b6e43bc5ef8f011736090420c8a17140e007c39e8d050b562ebc2b3901280070024006801300022ff44128f8f1806466494e8121018220ac5e887fd00062e6c86b81d3073a470c2f091df0bf216ac2dd8bdf178209a45d7871b008a05946d8400380120034009800117fa20946019199253a048459b80f710562f444168b8518163024531841907ce0b942db8bdf0c06090450c8a17143e31fc50389171262230c00f83bf1f8e337c00c85210ea6047c27788ef0b56036c5368bc0800300042db800d00262c640038bc100161ef46049199253a20244058741002a2ebc0078b850042000c5e8801710ca4cbc41a88371106004459b803d000a)) (q (ReplayFast.packedGroup 1 0x45fe8825105a20ac6049199253a302c5c28bd11012202c0018b19000a2e6c439841907ce001c0058fd5142e281c48b83bf077a046c2e587ed0e7a) (ReplayFast.packedGroup 0 0x1a00243fd801314c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1544199 : (runProg 6 (evenMask 217) (s1544199,get4 s1544199 0) p1544199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  intro h37 h58 h105 h106 h108 h123 h126
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1544199 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3866,Z921,Z921⟩,⟨Z1513,Z4161,Z1513,Z1513⟩,Z2383⟩,⟨⟨Z315,Z3278,Z315,Z315⟩,⟨(R u6 Z1060 6),Z3948,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1628,(R u58 Z2561 58)⟩,⟨⟨(R Z550 u44 44),Z3439,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1213,Z4016,Z1213,Z1213⟩,Z1837,Z2684⟩,⟨⟨(R u71 Z729 71),Z3656,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1393,Z4085,Z1393,Z1393⟩,(R u108 (R u106 Z2154 106) 108),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u108 Z3098 108),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,Z3896,Z957,Z957⟩,Z1544,Z2409⟩,⟨⟨(R u65 Z402 65),Z3310,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3966,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3501,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4033,Z1296,Z1296⟩,(R u37 (R u6 Z1915 6) 37),(R u37 Z2703 37)⟩,⟨⟨Z777,Z3724,Z777,Z777⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,Z2214,Z2839⟩⟩,⟨⟨⟨Z188,Z3211,Z188,Z188⟩,⟨Z987,Z3913,Z987,Z987⟩,Z1567,Z2431⟩,⟨⟨(R u106 Z463 106),Z3337,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1139 71),Z3982,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3575,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4050,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u37 (R u7 Z1973 7) 37),Z2755⟩,⟨⟨(R u65 Z834 65),Z3778,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4129,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u108 Z2268 108),Z2863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3262 u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z3932,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,(R u108 Z2473 108)⟩,⟨⟨Z506,Z3403,Z506,Z506⟩,⟨Z1176,Z4000,Z1176,Z1176⟩,Z1796,Z2660⟩,⟨⟨Z686,Z3616,Z686,Z686⟩,⟨Z1375,Z4068,Z1375,Z1375⟩,Z2022,Z2791⟩,⟨⟨Z884,Z3826,Z884,Z884⟩,⟨Z1482,(R Z4145 u126 126),Z1482,Z1482⟩,Z2329,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 (R u57 Z2951 57) 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3875,Z929,Z929⟩,⟨(R Z1530 u126 126),(R Z4165 u126 126),(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2388⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3282,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z3952,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,Z2571⟩,⟨⟨(R u108 Z562 108),Z3462,(R u108 Z562 108),(R u108 Z562 108)⟩,⟨(R u121 Z1251 121),Z4020,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1848,Z2688⟩,⟨⟨Z739,Z3663,Z739,Z739⟩,⟨Z1403,Z4089,Z1403,Z1403⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2821⟩⟩,⟨⟨⟨Z88,(R u121 Z3144 121),Z88,Z88⟩,⟨Z964,Z3901,Z964,Z964⟩,Z1549,Z2414⟩,⟨⟨Z421,(R Z3314 u126 126),Z421,Z421⟩,⟨Z1105,Z3970,Z1105,Z1105⟩,(R u106 Z1721 106),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z613,Z3512,Z613,Z613⟩,⟨Z1303,Z4038,Z1303,Z1303⟩,(R u6 Z1924 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z791,Z3739,Z791,Z791⟩,⟨Z1419,Z4107,Z1419,Z1419⟩,(R u108 (R u106 Z2252 106) 108),Z2844⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3235 u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z3919,Z998,Z998⟩,Z1572,Z2451⟩,⟨⟨Z475,Z3372,Z475,Z475⟩,⟨(R u71 Z1148 71),Z3986,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2648⟩,⟨⟨(R u6 Z651 6),Z3589,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4055,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1978 7),Z2761⟩,⟨⟨Z845,Z3789,Z845,Z845⟩,⟨Z1458,Z4133,Z1458,Z1458⟩,(R u37 Z2278 37),Z2875⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3266,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,(R Z3936 u126 126),Z1037,Z1037⟩,Z1610,(R u121 Z2516 121)⟩,⟨⟨Z516,Z3415,Z516,Z516⟩,⟨Z1186,Z4004,Z1186,Z1186⟩,Z1805,Z2665⟩,⟨⟨(R u7 Z697 7),Z3620,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1379,Z4072,Z1379,Z1379⟩,Z2033,(R Z2803 u126 126)⟩,⟨⟨Z894,Z3830,Z894,Z894⟩,⟨Z1488,Z4149,Z1488,Z1488⟩,Z2339,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3879,Z939,Z939⟩,Z1534,Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3296,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3956,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2579⟩,⟨⟨(R u108 Z568 108),Z3470,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨(R u121 Z1258 121),Z4025,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u37 Z1869 37),Z2693⟩,⟨⟨Z751,Z3690,Z751,Z751⟩,⟨Z1407,Z4094,Z1407,Z1407⟩,(R (R Z2192 u41 41) u44 44),Z2831⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3155 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z3905,Z976,Z976⟩,Z1555,Z2420⟩,⟨⟨(R Z447 u42 42),Z3319,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u7 Z1118 7),Z3974,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u106 Z1730 106),Z2621⟩,⟨⟨Z622,Z3531,Z622,Z622⟩,⟨Z1312,Z4042,Z1312,Z1312⟩,(R u70 Z1949 70),(R Z2747 u101 101)⟩,⟨⟨(R u1 Z804 1),Z3758,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1423,(R Z4111 u126 126),Z1423,Z1423⟩,(R u108 Z2259 108),Z2849⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3241,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z3924,Z1002,Z1002⟩,Z1578,(R Z2460 u44 44)⟩,⟨⟨Z481,Z3380,Z481,Z481⟩,⟨(R u71 Z1155 71),Z3990,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,Z2652⟩,⟨⟨(R u70 Z668 70),Z3595,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1356,Z4059,Z1356,Z1356⟩,(R u71 Z2002 71),Z2766⟩,⟨⟨Z870,Z3803,Z870,Z870⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,Z2305,Z2883⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3270,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z3940,Z1045,Z1045⟩,Z1615,(R u121 Z2525 121)⟩,⟨⟨Z524,Z3425,Z524,Z524⟩,⟨Z1196,Z4008,Z1196,Z1196⟩,(R Z1823 u44 44),Z2675⟩,⟨⟨(R u7 Z706 7),Z3637,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1383,Z4076,Z1383,Z1383⟩,Z2045,Z2807⟩,⟨⟨Z899,Z3854,Z899,Z899⟩,⟨Z1496,Z4153,Z1496,Z1496⟩,Z2357,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3077 u44 44) u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z3883,Z949,Z949⟩,Z1538,Z2398⟩,⟨⟨(R u1 Z379 1),Z3300,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R Z2588 u122 122)⟩,⟨⟨Z583,Z3488,Z583,Z583⟩,⟨Z1269,Z4029,Z1269,Z1269⟩,Z1905,Z2697⟩,⟨⟨Z760,Z3718,Z760,Z760⟩,⟨Z1411,Z4098,Z1411,Z1411⟩,(R (R Z2196 u41 41) u59 59),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u58 Z3175 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z3909,Z980,Z980⟩,Z1563,Z2425⟩,⟨⟨(R u106 Z454 106),Z3328,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1127 7),Z3978,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1742,Z2630⟩,⟨⟨(R Z630 u69 69),Z3546,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1320 u122 122),(R Z4046 u126 126),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1958,(R Z2751 u101 101)⟩,⟨⟨(R u65 Z826 65),Z3762,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1428,Z4125,Z1428,Z1428⟩,(R u108 (R u106 Z2263 106) 108),Z2857⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1009,Z3928,Z1009,Z1009⟩,Z1583,(R u108 Z2466 108)⟩,⟨⟨Z493,Z3386,Z493,Z493⟩,⟨Z1168,Z3996,Z1168,Z1168⟩,Z1786,Z2656⟩,⟨⟨(R u70 Z676 70),Z3611,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1371 u123 123),Z4063,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2011,Z2782⟩,⟨⟨Z876,Z3817,Z876,Z876⟩,⟨Z1478,Z4141,Z1478,Z1478⟩,(R (R Z2324 u101 101) u105 105),Z2887⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3274,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z3944,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1622,(R u121 Z2532 121)⟩,⟨⟨Z532,Z3433,Z532,Z532⟩,⟨Z1204,(R Z4012 u126 126),Z1204,Z1204⟩,Z1828,Z2679⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1387,Z4081,Z1387,Z1387⟩,Z2060,Z2811⟩,⟨⟨Z905,Z3861,Z905,Z905⟩,⟨Z1508,Z4157,Z1508,Z1508⟩,(R u106 Z2366 106),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u58 (R u57 Z2947 57) 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3868,Z924,Z924⟩,⟨Z1518,Z4162,Z1518,Z1518⟩,Z2385⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3279,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3949,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,(R Z2564 u49 49)⟩,⟨⟨(R Z551 u44 44),Z3445,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1214,Z4017,Z1214,Z1214⟩,(R u108 Z1839 108),Z2685⟩,⟨⟨(R u71 Z730 71),Z3658,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1394,Z4086,Z1394,Z1394⟩,(R u108 (R u106 Z2156 106) 108),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z3897,Z958,Z958⟩,Z1545,Z2410⟩,⟨⟨(R u65 Z405 65),(R Z3311 u126 126),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3967,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u42 42),Z2594⟩,⟨⟨Z607,Z3508,Z607,Z607⟩,⟨Z1297,Z4034,Z1297,Z1297⟩,(R u6 Z1918 6),Z2704⟩,⟨⟨Z781,Z3733,Z781,Z781⟩,⟨Z1416,Z4104,Z1416,Z1416⟩,(R (R Z2222 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨Z189,(R (R Z3232 u59 59) u61 61),Z189,Z189⟩,⟨Z990,Z3914,Z990,Z990⟩,Z1569,Z2433⟩,⟨⟨(R u106 Z466 106),Z3339,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1142 71),Z3983,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3577,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4051,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u37 (R u7 Z1974 7) 37),Z2756⟩,⟨⟨(R u65 Z835 65),Z3784,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4130 u126 126),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u108 Z2269 108),Z2867⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3263 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3933,Z1032,Z1032⟩,Z1595,(R u108 Z2478 108)⟩,⟨⟨Z510,Z3405,Z510,Z510⟩,⟨Z1178,Z4001,Z1178,Z1178⟩,Z1797,Z2661⟩,⟨⟨(R u7 Z691 7),Z3617,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1376,Z4069,Z1376,Z1376⟩,Z2023,Z2792⟩,⟨⟨Z886,Z3827,Z886,Z886⟩,⟨Z1483,Z4146,Z1483,Z1483⟩,Z2331,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 (R u57 Z2953 57) 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3876,Z931,Z931⟩,⟨(R Z1531 u126 126),Z4166,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2389⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3283,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3953,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,Z2573⟩,⟨⟨(R u108 Z563 108),Z3463,(R u108 Z563 108),(R u108 Z563 108)⟩,⟨(R u121 Z1252 121),Z4022,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u37 Z1860 37),Z2689⟩,⟨⟨Z745,Z3665,Z745,Z745⟩,⟨Z1404,Z4090,Z1404,Z1404⟩,Z2170,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3148 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3902,Z973,Z973⟩,Z1550,Z2416⟩,⟨⟨Z422,(R Z3316 u126 126),Z422,Z422⟩,⟨Z1110,Z3971,Z1110,Z1110⟩,Z1722,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z616,Z3514,Z616,Z616⟩,⟨Z1306,Z4039,Z1306,Z1306⟩,(R u70 Z1944 70),Z2728⟩,⟨⟨Z792,Z3741,Z792,Z792⟩,⟨Z1420,Z4108,Z1420,Z1420⟩,(R u108 (R u106 Z2253 106) 108),Z2845⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3236 u59 59),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z3920,Z999,Z999⟩,Z1573,(R Z2456 u44 44)⟩,⟨⟨Z477,Z3373,Z477,Z477⟩,⟨(R u71 Z1150 71),Z3987,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,Z2649⟩,⟨⟨(R u70 Z661 70),Z3591,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1349,Z4056,Z1349,Z1349⟩,(R u71 Z1991 71),Z2762⟩,⟨⟨Z846,Z3791,Z846,Z846⟩,⟨Z1459,Z4134,Z1459,Z1459⟩,(R u37 Z2285 37),Z2880⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3267,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z3937,Z1039,Z1039⟩,Z1611,(R u121 Z2519 121)⟩,⟨⟨Z519,Z3417,Z519,Z519⟩,⟨Z1187,Z4005,Z1187,Z1187⟩,Z1806,Z2666⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1380,Z4073,Z1380,Z1380⟩,Z2034,(R Z2804 u126 126)⟩,⟨⟨Z895,Z3831,Z895,Z895⟩,⟨Z1490,Z4150,Z1490,Z1490⟩,Z2343,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3063 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3880,Z942,Z942⟩,Z1535,Z2394⟩,⟨⟨Z368,Z3297,Z368,Z368⟩,⟨Z1079,Z3959,Z1079,Z1079⟩,(R u37 (R u1 Z1647 1) 37),Z2580⟩,⟨⟨(R u108 Z571 108),Z3472,(R u108 Z571 108),(R u108 Z571 108)⟩,⟨(R u121 Z1260 121),Z4026,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u37 (R Z1874 u5 5) 37),Z2694⟩,⟨⟨Z752,Z3691,Z752,Z752⟩,⟨Z1408,Z4095,Z1408,Z1408⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u58 Z3169 58),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z3906,Z977,Z977⟩,Z1559,Z2421⟩,⟨⟨Z450,Z3320,Z450,Z450⟩,⟨(R u7 Z1120 7),(R Z3975 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1731,Z2623⟩,⟨⟨Z625,Z3539,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4043,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1950 70),Z2748⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3759,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1425,Z4112,Z1425,Z1425⟩,(R u108 (R u106 Z2260 106) 108),Z2850⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z3925,Z1003,Z1003⟩,Z1579,(R Z2461 u44 44)⟩,⟨⟨Z484,Z3382,Z484,Z484⟩,⟨(R u71 Z1156 71),Z3991,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,Z2653⟩,⟨⟨(R u70 Z670 70),Z3596,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1359,Z4060,Z1359,Z1359⟩,(R u71 Z2003 71),Z2768⟩,⟨⟨Z872,Z3805,Z872,Z872⟩,⟨Z1475,(R Z4138 u126 126),Z1475,Z1475⟩,Z2306,Z2884⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3271,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z3941,Z1048,Z1048⟩,Z1617,(R u121 Z2528 121)⟩,⟨⟨Z525,Z3427,Z525,Z525⟩,⟨Z1198,Z4009,Z1198,Z1198⟩,(R Z1824 u44 44),Z2676⟩,⟨⟨Z709,Z3641,Z709,Z709⟩,⟨Z1384,Z4077,Z1384,Z1384⟩,Z2049,Z2808⟩,⟨⟨Z900,Z3858,Z900,Z900⟩,⟨Z1497,Z4154,Z1497,Z1497⟩,Z2359,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u108 Z3095 108),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z3884,Z950,Z950⟩,Z1539,Z2399⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3307,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1093 70),Z3963,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),(R Z2589 u122 122)⟩,⟨⟨Z590,Z3489,Z590,Z590⟩,⟨Z1286,(R Z4030 u126 126),Z1286,Z1286⟩,(R u37 (R u6 Z1909 6) 37),Z2698⟩,⟨⟨Z763,Z3719,Z763,Z763⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,(R u108 Z2201 108),Z2836⟩⟩,⟨⟨⟨Z141,(R u58 Z3177 58),Z141,Z141⟩,⟨Z981,Z3910,Z981,Z981⟩,Z1564,Z2427⟩,⟨⟨(R u106 Z457 106),Z3331,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u7 Z1129 7),Z3979,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2639⟩,⟨⟨Z633,Z3564,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4047,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u37 (R u7 Z1962 7) 37),(R Z2752 u101 101)⟩,⟨⟨(R u65 Z828 65),Z3763,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1431,Z4126,Z1431,Z1431⟩,(R u108 (R u106 Z2264 106) 108),Z2858⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3258 u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3929,Z1013,Z1013⟩,Z1584,(R u108 Z2467 108)⟩,⟨⟨Z495,Z3388,Z495,Z495⟩,⟨Z1170,Z3997,Z1170,Z1170⟩,Z1789,Z2657⟩,⟨⟨(R u70 Z677 70),Z3613,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1372 u123 123),Z4064,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2016,Z2783⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,⟨Z1479,Z4142,Z1479,Z1479⟩,(R Z2325 u105 105),Z2889⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3275,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),Z3945,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1624,Z2537⟩,⟨⟨Z533,Z3434,Z533,Z533⟩,⟨Z1207,Z4013,Z1207,Z1207⟩,(R u108 Z1830 108),Z2680⟩,⟨⟨(R u71 Z723 71),Z3652,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1388,Z4082,Z1388,Z1388⟩,Z2061,Z2812⟩,⟨⟨Z907,Z3862,Z907,Z907⟩,⟨Z1509,Z4158,Z1509,Z1509⟩,(R u106 Z2368 106),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3873,Z926,Z926⟩,⟨Z1519,(R Z4163 u126 126),Z1519,Z1519⟩,Z2386⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3280,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z3950,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,Z2568⟩,⟨⟨(R Z552 u44 44),Z3446,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1246 121),Z4018,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u108 Z1840 108),Z2686⟩,⟨⟨(R u71 Z732 71),Z3660,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,Z4087,Z1395,Z1395⟩,(R u108 (R u106 Z2158 106) 108),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3142 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,Z3898,Z960,Z960⟩,Z1546,Z2411⟩,⟨⟨(R u65 Z411 65),(R Z3312 u126 126),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z3968,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1718 u42 42),Z2613⟩,⟨⟨Z610,Z3509,Z610,Z610⟩,⟨Z1300,Z4035,Z1300,Z1300⟩,(R u6 Z1921 6),(R u37 Z2710 37)⟩,⟨⟨Z784,Z3735,Z784,Z784⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,(R u108 (R u106 Z2250 106) 108),Z2841⟩⟩,⟨⟨⟨Z190,(R (R Z3233 u59 59) u61 61),Z190,Z190⟩,⟨Z995,Z3915,Z995,Z995⟩,Z1570,Z2434⟩,⟨⟨Z468,Z3341,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3984,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3578,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4053,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1976 7),Z2757⟩,⟨⟨(R u65 Z837 65),Z3786,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1456,Z4131,Z1456,Z1456⟩,(R u108 Z2274 108),Z2868⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3264,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z3934,Z1034,Z1034⟩,Z1601,(R u108 Z2479 108)⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,⟨Z1181,Z4002,Z1181,Z1181⟩,Z1798,Z2663⟩,⟨⟨(R u7 Z694 7),Z3618,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z4070,Z1377,Z1377⟩,Z2025,(R Z2800 u126 126)⟩,⟨⟨Z889,Z3828,Z889,Z889⟩,⟨Z1484,Z4147,Z1484,Z1484⟩,Z2332,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 (R u57 Z2955 57) 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3877,Z933,Z933⟩,⟨(R Z1532 u126 126),(R Z4167 u126 126),(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2390⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3284,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3954,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,Z2574⟩,⟨⟨Z564,Z3467,Z564,Z564⟩,⟨(R u121 Z1255 121),Z4023,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u37 Z1863 37),Z2690⟩,⟨⟨Z746,Z3670,Z746,Z746⟩,⟨Z1405,Z4092,Z1405,Z1405⟩,Z2188,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3149 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z3903,Z974,Z974⟩,Z1552,Z2418⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u7 Z1113 7),Z3972,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u106 Z1724 106),(R Z2619 u59 59)⟩,⟨⟨Z618,Z3515,Z618,Z618⟩,⟨Z1307,Z4040,Z1307,Z1307⟩,(R u70 Z1946 70),Z2730⟩,⟨⟨(R u1 Z795 1),Z3756,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1421,Z4109,Z1421,Z1421⟩,(R u108 Z2255 108),Z2846⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3237 u59 59) u61 61),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1000,Z3922,Z1000,Z1000⟩,Z1575,(R Z2458 u44 44)⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨(R u71 Z1152 71),Z3988,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1772,Z2650⟩,⟨⟨(R u70 Z664 70),Z3593,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1350,Z4057,Z1350,Z1350⟩,(R u71 Z1993 71),Z2764⟩,⟨⟨Z856,Z3792,Z856,Z856⟩,⟨Z1460,Z4135,Z1460,Z1460⟩,(R u37 Z2291 37),Z2881⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3268,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z3938,Z1041,Z1041⟩,Z1612,(R u121 Z2522 121)⟩,⟨⟨Z521,Z3422,Z521,Z521⟩,⟨Z1193,Z4006,Z1193,Z1193⟩,(R Z1820 u44 44),Z2667⟩,⟨⟨(R u7 Z703 7),Z3633,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1381,Z4074,Z1381,Z1381⟩,Z2035,(R Z2805 u126 126)⟩,⟨⟨Z896,Z3832,Z896,Z896⟩,⟨Z1491,(R Z4151 u126 126),Z1491,Z1491⟩,Z2345,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u58 Z3065 58),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3881,Z945,Z945⟩,Z1536,Z2395⟩,⟨⟨(R u1 Z370 1),Z3298,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z3960,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u37 (R u1 Z1653 1) 37),Z2583⟩,⟨⟨Z574,Z3477,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4027,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u37 (R Z1875 u5 5) 37),Z2695⟩,⟨⟨Z755,Z3696,Z755,Z755⟩,⟨Z1409,Z4096,Z1409,Z1409⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 Z3170 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z3907,Z978,Z978⟩,Z1561,Z2422⟩,⟨⟨(R u106 Z451 106),Z3321,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1122 7),(R Z3976 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u106 Z1733 106),Z2626⟩,⟨⟨(R Z627 u69 69),Z3543,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z4044,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1951 70),(R Z2749 u101 101)⟩,⟨⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1426,Z4123,Z1426,Z1426⟩,(R u108 (R u106 Z2261 106) 108),Z2855⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3926,Z1004,Z1004⟩,Z1581,(R u108 Z2462 108)⟩,⟨⟨Z487,Z3384,Z487,Z487⟩,⟨Z1158,Z3992,Z1158,Z1158⟩,Z1783,Z2654⟩,⟨⟨(R u70 Z673 70),Z3602,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,(R Z4061 u126 126),Z1365,Z1365⟩,(R u71 Z2004 71),Z2776⟩,⟨⟨Z873,Z3806,Z873,Z873⟩,⟨Z1476,Z4139,Z1476,Z1476⟩,Z2318,Z2885⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3272,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3942,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1618,(R u121 Z2529 121)⟩,⟨⟨Z526,Z3430,Z526,Z526⟩,⟨Z1200,Z4010,Z1200,Z1200⟩,(R Z1825 u44 44),Z2677⟩,⟨⟨(R u71 Z714 71),Z3642,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1385,Z4078,Z1385,Z1385⟩,Z2051,Z2809⟩,⟨⟨Z902,Z3859,Z902,Z902⟩,⟨Z1502,Z4155,Z1502,Z1502⟩,(R u106 Z2360 106),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3096,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3885,Z951,Z951⟩,Z1540,Z2401⟩,⟨⟨(R u65 Z396 65),Z3308,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3964,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u101 101) u105 105),(R Z2591 u122 122)⟩,⟨⟨Z596,Z3491,Z596,Z596⟩,⟨(R u58 Z1289 58),Z4031,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u37 (R u6 Z1912 6) 37),Z2699⟩,⟨⟨Z768,Z3721,Z768,Z768⟩,⟨Z1413,(R Z4100 u126 126),Z1413,Z1413⟩,(R u108 Z2203 108),Z2837⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z982,Z3911,Z982,Z982⟩,Z1565,Z2429⟩,⟨⟨Z459,Z3333,Z459,Z459⟩,⟨(R u7 Z1130 7),Z3980,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3572,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z4048,Z1322,Z1322⟩,(R u7 Z1967 7),Z2753⟩,⟨⟨(R u65 Z830 65),Z3764,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4127,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u108 (R u106 Z2265 106) 108),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3259 u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z3930,Z1019,Z1019⟩,Z1585,(R u108 Z2468 108)⟩,⟨⟨Z500,Z3390,Z500,Z500⟩,⟨Z1172,Z3998,Z1172,Z1172⟩,Z1794,Z2658⟩,⟨⟨(R u70 Z679 70),Z3614,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1373 u123 123),Z4065,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2017,Z2785⟩,⟨⟨Z880,Z3824,Z880,Z880⟩,⟨Z1480,Z4143,Z1480,Z1480⟩,(R (R Z2327 u101 101) u105 105),Z2890⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3276,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z3946,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,Z2541⟩,⟨⟨Z548,Z3436,Z548,Z548⟩,⟨Z1210,Z4014,Z1210,Z1210⟩,(R u108 Z1833 108),Z2681⟩,⟨⟨(R u71 Z726 71),Z3653,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1389,Z4083,Z1389,Z1389⟩,Z2062,Z2813⟩,⟨⟨Z913,Z3863,Z913,Z913⟩,⟨Z1510,Z4159,Z1510,Z1510⟩,(R Z2379 u126 126),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u58 (R u57 Z2950 57) 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3874,Z928,Z928⟩,⟨(R Z1529 u126 126),Z4164,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2387⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3281,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z3951,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,Z2570⟩,⟨⟨(R Z553 u44 44),Z3460,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1249 121),Z4019,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u108 Z1842 108),Z2687⟩,⟨⟨Z735,Z3661,Z735,Z735⟩,⟨Z1402,(R Z4088 u126 126),Z1402,Z1402⟩,(R u106 Z2161 106),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3143 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z961,Z3900,Z961,Z961⟩,Z1547,Z2412⟩,⟨⟨(R Z417 u105 105),(R Z3313 u126 126),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1103 70),Z3969,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z612,Z3510,Z612,Z612⟩,⟨Z1301,Z4036,Z1301,Z1301⟩,(R u6 Z1923 6),(R u37 Z2716 37)⟩,⟨⟨Z787,Z3737,Z787,Z787⟩,⟨Z1418,Z4106,Z1418,Z1418⟩,(R u108 (R u106 Z2251 106) 108),Z2843⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3234 u59 59) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z3916,Z996,Z996⟩,Z1571,Z2435⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨(R u71 Z1146 71),Z3985,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2647⟩,⟨⟨(R u6 Z648 6),Z3579,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),Z4054,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1977 7),Z2758⟩,⟨⟨Z840,Z3787,Z840,Z840⟩,⟨Z1457,Z4132,Z1457,Z1457⟩,Z2276,Z2869⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3265,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,(R Z3935 u126 126),Z1035,Z1035⟩,Z1609,Z2485⟩,⟨⟨Z513,Z3413,Z513,Z513⟩,⟨Z1184,Z4003,Z1184,Z1184⟩,Z1799,Z2664⟩,⟨⟨(R u7 Z695 7),Z3619,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1378,Z4071,Z1378,Z1378⟩,Z2028,(R Z2801 u126 126)⟩,⟨⟨Z892,Z3829,Z892,Z892⟩,⟨Z1485,Z4148,Z1485,Z1485⟩,Z2333,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u58 (R Z2972 u42 42) 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3878,Z937,Z937⟩,(R Z1533 u126 126),Z2392⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3295,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3955,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2577⟩,⟨⟨(R u108 Z566 108),Z3469,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨(R u121 Z1257 121),Z4024,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u37 Z1866 37),Z2691⟩,⟨⟨Z749,Z3689,Z749,Z749⟩,⟨Z1406,Z4093,Z1406,Z1406⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3150 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z3904,Z975,Z975⟩,Z1553,Z2419⟩,⟨⟨(R Z446 u42 42),Z3318,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u7 Z1116 7),Z3973,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 Z1727 106),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z619,Z3525,Z619,Z619⟩,⟨Z1309,Z4041,Z1309,Z1309⟩,(R u70 Z1947 70),Z2739⟩,⟨⟨(R u1 Z798 1),Z3757,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1422,Z4110,Z1422,Z1422⟩,(R u108 Z2257 108),Z2847⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3239,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z3923,Z1001,Z1001⟩,Z1576,Z2459⟩,⟨⟨Z480,Z3376,Z480,Z480⟩,⟨(R u71 Z1153 71),Z3989,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2651⟩,⟨⟨(R u70 Z667 70),Z3594,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4058,Z1354,Z1354⟩,(R u71 Z1994 71),Z2765⟩,⟨⟨Z858,Z3801,Z858,Z858⟩,⟨Z1466,Z4136,Z1466,Z1466⟩,(R (R Z2299 u41 41) u61 61),Z2882⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3269,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z3939,Z1043,Z1043⟩,Z1613,(R u121 Z2523 121)⟩,⟨⟨Z522,Z3424,Z522,Z522⟩,⟨Z1194,Z4007,Z1194,Z1194⟩,(R Z1821 u44 44),Z2674⟩,⟨⟨(R u7 Z704 7),Z3635,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1382,(R Z4075 u126 126),Z1382,Z1382⟩,Z2043,Z2806⟩,⟨⟨Z898,Z3847,Z898,Z898⟩,⟨Z1494,Z4152,Z1494,Z1494⟩,(R u106 Z2356 106),Z2906⟩⟩⟩,⟨⟨⟨⟨Z35,(R u58 Z3067 58),Z35,Z35⟩,⟨Z947,Z3882,Z947,Z947⟩,Z1537,Z2396⟩,⟨⟨(R u1 Z373 1),Z3299,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2586⟩,⟨⟨Z580,Z3479,Z580,Z580⟩,⟨Z1263,Z4028,Z1263,Z1263⟩,(R u37 (R Z1876 u5 5) 37),Z2696⟩,⟨⟨Z758,Z3716,Z758,Z758⟩,⟨Z1410,Z4097,Z1410,Z1410⟩,(R (R Z2195 u44 44) u59 59),Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u58 Z3171 58),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z3908,Z979,Z979⟩,Z1562,Z2424⟩,⟨⟨Z453,Z3327,Z453,Z453⟩,⟨(R u7 Z1124 7),Z3977,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u106 Z1736 106),Z2627⟩,⟨⟨(R Z628 u69 69),Z3545,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z4045,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1952 u101 101),(R Z2750 u101 101)⟩,⟨⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1427,Z4124,Z1427,Z1427⟩,(R u108 (R u106 Z2262 106) 108),Z2856⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1008,Z3927,Z1008,Z1008⟩,Z1582,Z2464⟩,⟨⟨Z490,Z3385,Z490,Z490⟩,⟨Z1163,Z3995,Z1163,Z1163⟩,Z1784,Z2655⟩,⟨⟨(R u70 Z674 70),Z3610,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1370 u123 123),Z4062,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2005 u101 101),Z2780⟩,⟨⟨Z875,Z3816,Z875,Z875⟩,⟨Z1477,Z4140,Z1477,Z1477⟩,(R (R Z2323 u101 101) u105 105),Z2886⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3273,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3943,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1620,(R u121 Z2531 121)⟩,⟨⟨Z527,Z3432,Z527,Z527⟩,⟨Z1202,(R Z4011 u126 126),Z1202,Z1202⟩,(R u108 Z1827 108),Z2678⟩,⟨⟨(R u71 Z717 71),Z3645,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1386,Z4080,Z1386,Z1386⟩,Z2059,Z2810⟩,⟨⟨Z903,Z3860,Z903,Z903⟩,⟨Z1506,(R Z4156 u126 126),Z1506,Z1506⟩,(R u106 Z2362 106),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u108 Z3097 108),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z956,Z3886,Z956,Z956⟩,Z1541,Z2408⟩,⟨⟨(R u65 Z399 65),Z3309,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R Z2592 u122 122)⟩,⟨⟨Z599,Z3498,Z599,Z599⟩,⟨(R Z1290 u25 25),Z4032,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u37 (R u6 Z1914 6) 37),Z2700⟩,⟨⟨Z775,Z3722,Z775,Z775⟩,⟨Z1414,Z4101,Z1414,Z1414⟩,(R u108 Z2205 108),Z2838⟩⟩,⟨⟨⟨Z162,(R Z3182 u61 61),Z162,Z162⟩,⟨Z986,Z3912,Z986,Z986⟩,Z1566,Z2430⟩,⟨⟨(R u106 Z460 106),Z3335,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1132,Z3981,Z1132,Z1132⟩,Z1749,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3574,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4049,Z1339,Z1339⟩,(R u37 (R u7 Z1971 7) 37),Z2754⟩,⟨⟨(R u65 Z832 65),Z3775,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4128,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u108 Z2266 108),Z2861⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3260 u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z3931,Z1022,Z1022⟩,Z1586,(R u108 Z2472 108)⟩,⟨⟨Z503,Z3401,Z503,Z503⟩,⟨Z1174,Z3999,Z1174,Z1174⟩,Z1795,Z2659⟩,⟨⟨Z682,Z3615,Z682,Z682⟩,⟨(R Z1374 u123 123),Z4067,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2019,Z2786⟩,⟨⟨Z882,Z3825,Z882,Z882⟩,⟨Z1481,Z4144,Z1481,Z1481⟩,(R (R Z2328 u101 101) u105 105),Z2891⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3277,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3947,Z1057,Z1057⟩,Z1627,Z2560⟩,⟨⟨(R Z549 u44 44),Z3437,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1212,Z4015,Z1212,Z1212⟩,(R u108 Z1836 108),Z2682⟩,⟨⟨(R u71 Z727 71),Z3654,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1392,Z4084,Z1392,Z1392⟩,Z2063,Z2814⟩,⟨⟨Z916,Z3864,Z916,Z916⟩,⟨Z1512,(R Z4160 u126 126),Z1512,Z1512⟩,Z2382,(R u121 Z2943 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1544199 ok1544199)
