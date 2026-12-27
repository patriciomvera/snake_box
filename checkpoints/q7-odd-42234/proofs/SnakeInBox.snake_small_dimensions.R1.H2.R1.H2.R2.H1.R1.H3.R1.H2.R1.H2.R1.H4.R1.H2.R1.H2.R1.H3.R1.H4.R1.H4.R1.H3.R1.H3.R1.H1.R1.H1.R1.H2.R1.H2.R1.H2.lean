import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 8412670172895966150788) (lf 15504007331)) (node (node (lf 139273) (lf 14362402902) (lf 139273) (lf 139273)) (lf 1466419) (lf 13758980293) (lf 15638257833)) (node (node (lf 3246879176145877778440) (lf 100066832859176) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524279021593) (lf 119311307415701) (lf 16040943791)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 1794139) (lf 8523800631))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 127007486173379) (lf 130307497681093)) (node (node (lf 14161207443) (lf 17046757502) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14966972619) (lf 4501501009324950700106)) (node (node (lf 7969822190145161576584) (lf 116560312827956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 122610110881991) (lf 16040960177)) (node (node (lf 29140078370853) (lf 136354072559706) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833759) (lf 68725987057755) (lf 8389615723))) (node (node (node (lf 6198790635083801870468) (lf 14630821978) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 128106595147973) (lf 131407277777123)) (node (node (lf 99516339658901) (lf 14630469649) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 6107603027) (lf 1941613)) (node (node (lf 4093878293) (lf 125356540198966) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 48934106603545) (lf 958547)) (node (node (lf 8412526040113757855876) (lf 138553901154406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103366442483872) (lf 53332690034775) (lf 16980476092))) (node (node (node (lf 918828892453732484) (lf 1187975) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 14698569875) (lf 15906676941)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 66526426767385) (lf 8389599349)) (node (lf 100617059360931) (lf 55531042054213) (lf 1144036915530088606) (lf 8523817057)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (lf 101716705222821) (lf 47834058006599) (lf 1876069)) (node (node (lf 1187977) (lf 1106016) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 14832771277) (lf 16712016101)) (node (node (lf 101715094462613) (lf 117659019165736) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297269) (lf 972894631594852500) (lf 17114718415)) (node (node (lf 11476967587) (lf 119861129461846) (lf 11476967587) (lf 11476967587)) (lf 17114325179) (lf 121510733439179) (lf 2039929))) (node (node (node (lf 73735) (lf 1187845) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 8486430125394151096454) (lf 130307497435301)) (node (node (lf 1220629) (lf 11275477032) (lf 1220629) (lf 1220629)) (lf 4279896855820162596884) (lf 16040845519) (lf 131407546245291)) (node (node (lf 102815008792731) (lf 125356405981236) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 122609976631447) (lf 15906709681)) (node (node (lf 125905424130211) (lf 15435874400) (lf 125905424130211) (lf 125905424130211)) (lf 12819341473) (lf 139103053766869) (lf 8523833435))) (node (node (node (lf 368657) (lf 15301910628) (lf 368657) (lf 368657)) (lf 15906218149) (lf 119311039013061) (lf 131407277777063)) (node (node (lf 6641530511650192507012) (lf 15301640209) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4353710855362368127014) (lf 5839151171) (lf 68726792429645)) (node (node (lf 14832345243) (lf 138550679928886) (lf 14832345243) (lf 14832345243)) (lf 855786745484361882) (lf 66526426882121) (lf 974931)) (node (node (lf 30239724216359) (lf 139653681234026) (lf 30239724216359) (lf 30239724216359)) (lf 15235326147) (lf 52232909938767) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 100615985488019) (lf 109961363914776) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 4280059004650550607940) (lf 139104127590605)) (node (node (lf 12819095707) (lf 13422559304) (lf 12819095707) (lf 12819095707)) (lf 12685058221) (lf 136903762043081) (lf 8389566565)) (node (lf 6715398561535624495238) (lf 117111478853827) (lf 3579091739248066953248) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 56630687948871) (lf 4280131071041755430948)) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 15906611405) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 126455112319016) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 12013854883) (lf 128657222615126) (lf 12013854883) (lf 12013854883)) (lf 17114325167) (lf 999920078253867210) (lf 4464643554372395663416))) (node (node (node (lf 1122439) (lf 11275378728) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 1646665) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 12215001142) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740197) (lf 12396644407632502292496) (lf 131407411962027)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 999917878962176150) (lf 130857723297968)) (node (node (lf 99517413531813) (lf 17046683744) (lf 99517413531813) (lf 99517413531813)) (lf 12685090993) (lf 139103053717709) (lf 8255135803))) (node (node (node (lf 1417361) (lf 15704563818) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 7969930299079227113608) (lf 127008828350631)) (node (node (lf 1237015) (lf 15704342545) (lf 1237015) (lf 1237015)) (lf 105015777091763) (lf 14430150867) (lf 15906726093)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 66526963769429) (lf 811091)) (node (lf 56628540203047) (lf 14161633475) (lf 140202699612375) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 1053955576194228418) (lf 57731139051561)) (node (node (lf 6715326495144419672198) (lf 10201333784) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 4280059004650550493204) (lf 69826438324327)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 16980091037) (lf 119311307448473) (lf 7852564533)) (node (lf 1384489) (lf 125908377182403) (lf 7181492323) (lf 3350935)))) (node (node (node (node (lf 73733) (lf 3342673) (lf 73733) (lf 73733)) (lf 58827831861283) (lf 118211393167559) (lf 4280131071041755185188)) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 14027448519) (lf 15638012073)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 4353827965996922093590) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 14630518874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866551) (lf 990912328639266970) (lf 16711876792))) (node (node (node (lf 1122313) (lf 13422862408) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 3837319128084159971336) (lf 4353927054535982596134)) (node (node (lf 117108257235091) (lf 14227767313) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 14027432137) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 1777753) (lf 129757943038128)) (node (node (lf 6641602578041397330052) (lf 138553766936676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 104466222612656) (lf 1135028616763703452) (lf 68726792364093))) (node (node (node (lf 1679493) (lf 16912523388) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 14698602707) (lf 130307900350637)) (node (node (lf 1302559) (lf 126456320278586) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 66526426865689) (lf 1859795)) (node (lf 127004935774371) (lf 55530236715075) (lf 140202699579599) (lf 140203706269886))) (node (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (lf 11879686313) (lf 5436448837) (lf 128108608659657)) (node (node (lf 7896026205551422750854) (lf 136349643374616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136281) (lf 121510330785989) (lf 69826438291503)) (node (node (lf 10805829789) (lf 119860995244116) (lf 10805829789) (lf 10805829789)) (lf 1564735) (lf 977398781112287384) (lf 8121147479)) (node (lf 3837138962656239321096) (lf 125908377247941) (lf 15369789635) (lf 3195149))))) (node (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 8412670172896167501956) (lf 15772442819)) (node (node (lf 270353) (lf 14630469639) (lf 270353) (lf 270353)) (lf 3691421747) (lf 14832738507) (lf 136904835915977)) (node (node (lf 3246879176145877762056) (lf 102265856147496) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12416639157) (lf 121510330671253) (lf 17114718439)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (lf 12819325111) (lf 122610379350227) (lf 7986798679))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 12013756563) (lf 10200743953) (lf 12013756563) (lf 12013756563)) (lf 2213861519564692815892) (lf 16040714443) (lf 4501501009324950700074)) (node (node (lf 7969822190145161560200) (lf 117659824472116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416524441) (lf 122610110881943) (lf 16040927441)) (node (node (lf 55528357437477) (lf 138553095848026) (lf 55528357437477) (lf 55528357437477)) (lf 9371806279240076607646) (lf 68725718605909) (lf 8389615707))) (node (node (node (lf 7379382255801213173892) (lf 786437) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 119311039013063) (lf 128108608643271)) (node (node (lf 117108525703317) (lf 14630920282) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 5704933443) (lf 68726792478821)) (node (node (lf 10805813403) (lf 126456051843126) (lf 10805813403) (lf 10805813403)) (lf 855787295844221082) (lf 53332287348809) (lf 958515)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 69825498701915) (lf 16980345020))) (node (node (node (lf 253969) (lf 10200743943) (lf 253969) (lf 253969)) (lf 16040452267) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530086) (lf 8043744303020015894674) (lf 15906676909)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 119311441764553) (lf 8121131109)) (node (lf 127005338427555) (lf 55531042086981) (lf 1144036915530023070) (lf 8389599329)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 56630151028807) (lf 59930430971973)) (node (node (lf 1319057) (lf 15301640199) (lf 1319057) (lf 1319057)) (lf 3959873587) (lf 15906513101) (lf 15638241481)) (node (node (lf 119307280507029) (lf 119858042454056) (lf 119307280507029) (lf 119307280507029)) (lf 12416639145) (lf 990909030104334484) (lf 17114718383)) (node (node (lf 12013838499) (lf 14362083414) (lf 12013838499) (lf 12013838499)) (lf 12819292335) (lf 121510733373595) (lf 8121147497))) (node (node (node (lf 188423) (lf 1089553) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 8486466154191170060422) (lf 1062977070778040516)) (node (node (lf 29138736029715) (lf 12080021521) (lf 29138736029715) (lf 29138736029715)) (lf 4279914870218672078868) (lf 8781650092566125297862) (lf 130307900334283)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230938) (lf 118211661586583) (lf 15906513073)) (node (node (lf 99517413499043) (lf 15704342624) (lf 99517413499043) (lf 99517413499043)) (lf 12819308721) (lf 121510733455517) (lf 8523833403))) (node (node (node (lf 630801) (lf 15435874309) (lf 630801) (lf 630801)) (lf 15906349229) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 7822122132367603810436) (lf 15302008932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4353710855362368126998) (lf 5839151123) (lf 68726792429613)) (node (node (lf 10805813397) (lf 139650191573046) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 48934106505241) (lf 974899)) (node (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 69825364451415) (lf 8523735135))) (node (node (node (lf 1302673) (lf 12080021511) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 129207314800843) (lf 57731273269289)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 3394597273064513765396) (lf 139104127590573)) (node (node (lf 14966579355) (lf 125357748158536) (lf 14966579355) (lf 14966579355)) (lf 12685058205) (lf 119311441666201) (lf 8389566549)) (node (lf 8486285992611741450374) (lf 125907571876035) (lf 1859683) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 113812943986883) (lf 3984965149814424109092)) (node (node (lf 3422740499) (lf 15704342535) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 101715631349909) (lf 128654135607336) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297257) (lf 4353854988144777773126) (lf 140203773485263)) (node (node (lf 15235080355) (lf 136353804124246) (lf 15235080355) (lf 15235080355)) (lf 17114325151) (lf 8191345281055680184474) (lf 136904835801273))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 57729259987013) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 12483436602) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995733) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 972895731106496662) (lf 1071986469257216176)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 12685090977) (lf 139103053717661) (lf 2072701))) (node (node (node (lf 1679505) (lf 16643981317) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 15704662122) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957927) (lf 14698586323) (lf 15906726061)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 53332287332377) (lf 811059)) (node (lf 88859811120685952352403462) (lf 15235375299) (lf 122610245099679) (lf 17114710238))) (node (node (node (lf 1433735) (lf 12482723847) (lf 1433735) (lf 1433735)) (lf 11879702697) (lf 1053962173263995074) (lf 66527500509225)) (node (node (lf 7895918115861830975622) (lf 125354526933016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136309) (lf 121510599237843) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 136903762026649) (lf 7852433461)) (node (lf 31338833174565) (lf 117111747322053) (lf 6913024035) (lf 3227913)))) (node (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 127007486189767) (lf 130307766132963)) (node (node (lf 14161191059) (lf 16912449543) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 14966989007) (lf 136904835670185)) (node (node (lf 7969714099905612644488) (lf 100067638165556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622837) (lf 4353854988144777674774) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 125358956118106) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 999919527894007962) (lf 136904768684216))) (node (node (node (lf 40134926082057) (lf 14227767301) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 3837319128084159954952) (lf 4353900032388126785574)) (node (node (lf 99516339626131) (lf 14228267092) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 941365585509941392) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 53332287348821) (lf 974965)) (node (node (lf 8412490009117514285188) (lf 139653278580836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 104466222612640) (lf 1135028616763637916) (lf 4612235521360850026556))) (node (node (node (lf 1417373) (lf 17046683653) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 47832447049751) (lf 16912621692) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841255) (lf 14430134467) (lf 139104127639757)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (lf 12685107357) (lf 66526963769417) (lf 1859763)) (node (lf 100617059377319) (lf 55531042021443) (lf 140202699579551) (lf 140203706269886))) (node (node (node (lf 1695919) (lf 14227767303) (lf 1695919) (lf 1695919)) (lf 11879686313) (lf 7315529805) (lf 128108608659625)) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (lf 31339638497305) (lf 121510330785941) (lf 16040943847)) (node (node (lf 10805829785) (lf 14227865684) (lf 10805829785) (lf 10805829785)) (lf 34638576148511) (lf 1117012018962530456) (lf 8121147447)) (node (lf 3837174991453258285064) (lf 7822338331541218279556) (lf 15369789603) (lf 3244301))))) (node (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 1630279) (lf 15772442787)) (node (node (lf 401425) (lf 14630838362) (lf 401425) (lf 401425)) (lf 3959857203) (lf 15906480331) (lf 136904835915945)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974313) (lf 990910679573217476) (lf 16040911055)) (node (node (lf 3615787041520735256611) (lf 138552693194836) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819325103) (lf 122610379350219) (lf 7986798647))) (node (node (node (lf 1351813) (lf 1089543) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 14161240211) (lf 10201735192) (lf 14161240211) (lf 14161240211)) (lf 4279914871868140961828) (lf 14966972615) (lf 131407546245347)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 119311441649815) (lf 16040927409)) (node (node (lf 55528894308389) (lf 139652607492186) (lf 55528894308389) (lf 55528894308389)) (lf 12819341497) (lf 68725987057749) (lf 8389615675))) (node (node (node (lf 7379454313395251101828) (lf 1089632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 114912455614601) (lf 128108608643239)) (node (node (lf 117110136316053) (lf 786449) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 5704933395) (lf 59930565189709)) (node (node (lf 10537361557) (lf 128655075131446) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 66526963769431) (lf 1007735)) (node (node (lf 30239321546787) (lf 136355146301546) (lf 30239321546787) (lf 30239321546787)) (lf 13356277955) (lf 69825498701911) (lf 139104060407996))) (node (node (node (lf 385041) (lf 10201653272) (lf 385041) (lf 385041)) (lf 12819226791) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530070) (lf 1744981) (lf 16980484301)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 136903762043093) (lf 8121131093)) (node (lf 127005875298467) (lf 97926090784102505085681668) (lf 1144036915261587614) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 1450129) (lf 15301927012) (lf 1450129) (lf 1450129)) (lf 12282405043) (lf 14832738501) (lf 15638241449)) (node (node (lf 119307817394327) (lf 11275075624) (lf 119307817394327) (lf 119307817394327)) (lf 12416639129) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (lf 12819292319) (lf 122610245066907) (lf 8121147481))) (node (node (node (lf 319495) (lf 1187973) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 8486466157489772093574) (lf 1062977070778040484)) (node (node (lf 46732801122323) (lf 12080783412) (lf 46732801122323) (lf 46732801122323)) (lf 4279914871868140847124) (lf 1712209) (lf 130307900334251)) (node (node (lf 102814874558611) (lf 128654940913716) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559987) (lf 122609976533143) (lf 15638077617)) (node (node (lf 125905692565667) (lf 16643981408) (lf 125905692565667) (lf 125905692565667)) (lf 12819308705) (lf 139103053766861) (lf 8255266907))) (node (node (node (lf 9887797121271134814212) (lf 15436128358) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 128107668906181) (lf 131407143526599)) (node (node (lf 7822230220957683957892) (lf 15435874321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4353683833214512447510) (lf 6107586627) (lf 15906726117)) (node (node (lf 12684894365) (lf 109963645616186) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 66526426882073) (lf 1007715)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 14161600707) (lf 69825364418639) (lf 8523604031))) (node (node (node (lf 1433745) (lf 12080701492) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 129207314768067) (lf 66527500738633)) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 4280059004650550607892) (lf 9298226494919463764140)) (node (node (lf 12819095703) (lf 126457259802696) (lf 12819095703) (lf 12819095703)) (lf 16980091061) (lf 136903762043033) (lf 8389566517)) (node (lf 8486322024707362447494) (lf 117111747289283) (lf 6913040483) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 118210990497987) (lf 4280113054993776934948)) (node (node (lf 10134659219) (lf 15704580202) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 6375989319) (lf 16712016073)) (node (node (lf 119307817394325) (lf 136350717116456) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297241) (lf 3468384250458863616022) (lf 140203773485231)) (node (node (lf 12013887651) (lf 138552827412566) (lf 12013887651) (lf 12013887651)) (lf 105015911309487) (lf 999920078253867162) (lf 16712007896))) (node (node (node (lf 1368199) (lf 12214902838) (lf 1368199) (lf 1368199)) (lf 4094009387) (lf 3837319128084159971396) (lf 1892455)) (node (node (lf 83418980732527781374738436) (lf 13422362641) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 99517816152213) (lf 14027448525) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 999917878962077846) (lf 130857723101360)) (node (node (lf 125906229469349) (lf 128658162139236) (lf 125906229469349) (lf 125906229469349)) (lf 12685025441) (lf 1135028616763703500) (lf 8389566573))) (node (node (node (lf 1286277) (lf 16644087928) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 47830836387863) (lf 16643981329) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091751) (lf 14295916739) (lf 139104127639781)) (node (node (lf 14832607389) (lf 12483035194) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 66526426865737) (lf 679987)) (node (lf 96218610196643) (lf 8338874188302428700867) (lf 140202699612367) (lf 17114710206))) (node (node (node (lf 1695879) (lf 12483354682) (lf 1695879) (lf 1695879)) (lf 11879702697) (lf 1053962173398212802) (lf 15638257893)) (node (node (lf 7896026202252887867526) (lf 126454038577176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772715033) (lf 119311307530437) (lf 61030076833839)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 136903761928345) (lf 8523817079)) (node (lf 2066251531580122365960) (lf 125907840344261) (lf 15504023779) (lf 3260681)))) (node (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 127008023060679) (lf 128108474425541)) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 16040730831) (lf 9150634525732254580904)) (node (node (lf 7969822190145161576596) (lf 102266661453876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 4353854987594686316566) (lf 16040960233)) (node (node (lf 29139809902627) (lf 126458467762266) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 1810525) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 14228168788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992683) (lf 114912455614661) (lf 4353927054535982366758)) (node (node (lf 117108525670547) (lf 14362001425) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 981886983952629915) (lf 119858981978166) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911211163) (lf 48934106603593) (lf 1007733)) (node (node (lf 8412526037914533249156) (lf 128658296356966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 104466222547104) (lf 1135028616360984732) (lf 139104127525053))) (node (node (node (lf 1679517) (lf 17046741118) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 120410416455883) (lf 1071983720075411622)) (node (node (lf 87421443301523) (lf 17046683665) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841239) (lf 14430134419) (lf 139104127639725)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 16980091067) (lf 53332287234073) (lf 1728691)) (node (lf 127005338443943) (lf 46734412161093) (lf 1144036915530088654) (lf 8523849849))) (node (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450157) (lf 7315497029) (lf 16712016103)) (node (node (lf 3246879176145877778452) (lf 139648178307096) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 66524279119913) (lf 121510599237829) (lf 17114718443)) (node (node (lf 10805813401) (lf 125358553464916) (lf 10805813401) (lf 10805813401)) (lf 69823216705591) (lf 1117012018962432152) (lf 8523800679)) (node (lf 3837174995301750325256) (lf 8412634141899923931268) (lf 15772475619) (lf 3293453))))) (node (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 47833655337027) (lf 8634112179769926238370)) (node (node (lf 663569) (lf 786439) (lf 663569) (lf 663569)) (lf 3557187619) (lf 14027432133) (lf 128108608430249)) (node (node (lf 84122774184073) (lf 116559507521576) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974297) (lf 990910679573217428) (lf 16040911023)) (node (node (lf 11208532131) (lf 139652204838996) (lf 11208532131) (lf 11208532131)) (lf 12819325087) (lf 122610379350171) (lf 7986667575))) (node (node (node (lf 1613957) (lf 1106053) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 7748434236364146507923) (lf 11274616849) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4279914871868140961812) (lf 16040714439) (lf 131407546245323)) (node (node (lf 87421711769747) (lf 12080382004) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 122609976631495) (lf 15906709713)) (node (node (lf 99517145063587) (lf 15301640288) (lf 99517145063587) (lf 99517145063587)) (lf 12819341489) (lf 121510733455565) (lf 8523833451))) (node (node (node (lf 237585) (lf 15301640197) (lf 237585) (lf 237585)) (lf 12684992677) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 117110136348821) (lf 1187936) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 6107619411) (lf 59930565189677)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 53332287348761) (lf 974947)) (node (node (lf 56627600613411) (lf 138554169589866) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 53332690001951) (lf 139104060407996))) (node (node (node (lf 647185) (lf 11274616839) (lf 647185) (lf 647185)) (lf 16040452263) (lf 120410416439491) (lf 66527500755017)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 48933972254741) (lf 16980484269)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 119311441764505) (lf 8121131061)) (node (lf 127005875364007) (lf 112713432342723) (lf 6510223393) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 56630687883331) (lf 4280131071041755430980)) (node (node (lf 1712273) (lf 15435874311) (lf 1712273) (lf 1712273)) (lf 12550840499) (lf 15906480325) (lf 136904835899593)) (node (node (lf 119309428007063) (lf 125355600674856) (lf 119309428007063) (lf 119309428007063)) (lf 16711622839) (lf 1761367) (lf 131407411994831)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 17114325175) (lf 122610245001371) (lf 8121147449))) (node (node (node (lf 581639) (lf 10201636888) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 8486466157489704943750) (lf 1044961022799544484)) (node (node (lf 29139004497941) (lf 12214255633) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447603) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 999917878962176198) (lf 130857723298000)) (node (node (lf 125906229436579) (lf 16912449632) (lf 125906229436579) (lf 125906229436579)) (lf 12819243169) (lf 139103053766813) (lf 8255266875))) (node (node (node (lf 1286289) (lf 15704342533) (lf 1286289) (lf 1286289)) (lf 1433647) (lf 128106595131529) (lf 131407143526567)) (node (node (lf 7822230220957885309060) (lf 15436226662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4353710855362368028694) (lf 6107586579) (lf 16980484331)) (node (node (lf 14832378013) (lf 116560715481146) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 53332287332425) (lf 1007699)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 15235342531) (lf 122610245099727) (lf 4686022498755334094910))) (node (node (node (lf 1695889) (lf 12214255623) (lf 1695889) (lf 1695889)) (lf 1369121227842879504) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 118209782210711) (lf 119856968712216) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 4280040988602572242964) (lf 1957999)) (node (node (lf 14966579351) (lf 128656283091016) (lf 14966579351) (lf 14966579351)) (lf 16980091053) (lf 136903762026697) (lf 7852564565)) (node (lf 8486322024707295297670) (lf 125907840311491) (lf 7181475939) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 127007083520195) (lf 4280131069392286416932)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 14027448523) (lf 16712016041)) (node (node (lf 119309428007061) (lf 138549740404776) (lf 119309428007061) (lf 119309428007061)) (lf 12416622761) (lf 4353854988144777773078) (lf 140203773452495)) (node (node (lf 15235113123) (lf 139652339056726) (lf 15235113123) (lf 15235113123)) (lf 105015911309471) (lf 999920078253801626) (lf 16712007864))) (node (node (node (lf 1630343) (lf 12483338298) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 3837319124235667931144) (lf 4353927054535982596166)) (node (node (lf 99516071190675) (lf 13422960712) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 14027448521) (lf 1071986469458690250)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 999917328870719638) (lf 130857454665904)) (node (node (lf 125906229502117) (lf 136354743648356) (lf 125906229502117) (lf 125906229502117)) (lf 855787295642878112) (lf 995415378645057692) (lf 8389501021))) (node (node (node (lf 1417349) (lf 16912449541) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 14295916691) (lf 130307900350669)) (node (node (lf 8117414157133615939732) (lf 125356808634426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107381) (lf 48933972287513) (lf 4501537042519412064306)) (node (lf 100616656707747) (lf 1613893) (lf 140202699612319) (lf 17114579134))) (node (node (node (lf 1433759) (lf 13422362631) (lf 1433759) (lf 1433759)) (lf 1450159) (lf 5167996997) (lf 136904835916005)) (node (node (lf 7896026205551489900678) (lf 128653061865496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136297) (lf 119311307530389) (lf 69826438291535)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 1117012018962530504) (lf 8121147495)) (node (lf 3837174995301750325284) (lf 125908377215173) (lf 15772459235) (lf 3178765)))) (node (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 118211393151171) (lf 128108474425509)) (node (node (lf 12013723795) (lf 17046683655) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 13893198023) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 109963242962996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 119311441748119) (lf 16040960209)) (node (node (lf 55528894275619) (lf 128657491050586) (lf 55528894275619) (lf 55528894275619)) (lf 140200551833775) (lf 53332555817045) (lf 8523849851))) (node (node (node (lf 110512261243017) (lf 14362386518) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 119310502125765) (lf 4353927053985891008550)) (node (node (lf 117110136283283) (lf 14362484822) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 5839167571) (lf 1071985919098699946)) (node (node (lf 981886983818403986) (lf 12214599734) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 66526426882133) (lf 958563)) (node (node (lf 8412526040113556504708) (lf 136354877866086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 104465954111648) (lf 1826911) (lf 16980476124))) (node (node (node (lf 1679533) (lf 1187847) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 129206509478091) (lf 1908841)) (node (node (lf 100615582834835) (lf 17046839422) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 14698569923) (lf 16980484325)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 66526963769369) (lf 15168323762)) (node (lf 127005875314855) (lf 55530505183301) (lf 1004422578034032798) (lf 8523849825))) (node (node (node (lf 1187857) (lf 14362001415) (lf 1187857) (lf 1187857)) (lf 1450153) (lf 14027432139) (lf 15638257865)) (node (node (lf 3246879172297385738248) (lf 98967321215016) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524279119897) (lf 121510599237781) (lf 16040943823)) (node (node (lf 725166411895472272) (lf 126458065109076) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705567) (lf 1117012018828214424) (lf 8523800663)) (node (lf 3837174995301750308872) (lf 8412670170696942895236) (lf 15504007363) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p2457822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c1544a818aca29fe187879894fb10745344a7b87ee116253cc6770f2929de36a87c094eb15bc3ca4a73880a144a538c31b0f2d29be20e865894db1d943c845c98f06131c2e484110a2529ae1818a6494d313442b1853294cf1c0c39b4a6586da0f02531c28d06120b9a530c36d0f81297e3b3879094bb0a141a882a494b70a0c17782a894b312340304a578ede0f8430a4a558bda1842529c3f90a020b0c1b58a5186d20182527c7ad149b13043ab4a33890628ca525c4d10aca14c2524c62f0c5a123c3718060948f18bc316848f07f528f62538a3c948b08b435f4a4383b21a1432c4a418df61afa51fc5ef0d861a8251ec26900f928ee30080149473089c1a44a2f87361f52502ca0513561e844d78a2f146f0d743e14a35839a18e2519c4850f7d28be50289ab0f4e26c43d089af0f5a26644638889108a16b42d7806106ca28bc51887d7143a161c10e834494630e741cd807c945f28bc14e8889108a0a6c00a875d140a26ac3d689990f4e26c42ea84670b360cec3eb4a2f940a26ac3d089af0f5a26642d688c7108a16bc0308365145e0d0411f87c0945f28144d587a7071226c2516c6010ebd28ae2fd875e94531c243e941cf81b603640e74a2791e202c449341cf839e07444f5c9eb0001285605484ec940b281451489b09417027c3af4a0789ae1d7a502ca15135e281c502822b045a08944638889108a1ea4505899908da11ac2328a09002a01f40308137053a16bc5134a29940a281c359822b118e2224514839d00fa12843e94a29940a281c35987d4942b281c502822b045a08944638889108a1e7c3d189b1133211b423584651412005403e8061142a04dc14e839d02aa0d0a513c34302e2165250aca07140a08ac11688c7111221143cf87a3136226642368a1d002a284e09b8594940f28141168889108a2854503875d141226643d489b114260e241a14a2581ae0b2a510c1cd0591287e06b8516942721144448a05045a281c504899914261ea44d8833d0fa9284e4228889140a08b45038a0913321e8c4d78a151445281e502822b044a231c44488451426281c4d8879f0f5226bc4cc8135026e04bc03e8a0113f2018435b85ad09521642503ca13140a08ac11288c71112211450f89af0f46266409a8137025e28745038a0100c2164424886b6943f2814509833f142a287c50988c7108a05244fc8a150f81284e5108a130b3626643d487d3136128865028a151426166c4cc87a3144626ba50fc7c50d5a1d7a509ca15140a08ac1168225142626643d487a3136226bc5108a1f14471aa43e04a218d5a1f0250fc7d506721d7a509c8c7111221142cc8a1d13621e7c4d78a130b5e018250aca05045608b44638889108a0cdc50a89b106ba26bc3d189991412166c50ec5d70baa01f250dc5fd0ebd28565028337045a08944638889108a1e7c3d489af13320d9c0308a138b5a1664504c4e109be0052502c8c7108a281450487590eb60d1c5098a1513621e7c3d489af13320d9c1b28599142f16b40304a1594262814504875b068e0d243ac88c7111221141ce839b140e01f435d8a19135e1e8c4cc85d50b35284e5028a090eb60d1c1a488c71112211450589b1073a0e6c03e845f08d62852504ca05118e22244228a091362286c50386bf142e0d1c1a2829b053a284c00a4a179112231c50489b11436281c35f86b9140a211450c8a17135e1e8c4cc846b00fa0e6c5068348943728244d88a05118e2224422839d068a0d243ae829b053a005450b86bd143226bc3d189990bae166a50cc36713f1285e463884508da118c50ac9990f4626bc1b3836500c1282650288c7111221143cf87a9135e2664504846d14160d1c506c29b053a0052505c79f135e0d9c5064a098d7a27e41b385af068e1d742cc4a05918e22244228a09028e281409a81371402283c50389b10f3e28344d789f91415283e35c86bf049612140304a059412051c46388451332283c3d18a049413231c4228a09026e04b44cc87a3135e28464fc87c0941321144448a0114220a6c19d80151412266450a87a902d61f5c4d84a09918e22244228135025e280c23689f90d7e26bc3cf8a08942321144448a01118e0d040b48a110d721afc2428a13002a2854097846b00c201f41248265033128564cc813b0f4605243e189ae9427231c444846d08d2266403e87a9073626c2508c169118e2224422826900fa1c4c25189b114161e7c3d489af133204bc4fc4a0f93321e8c4d78a0b118e21140a3836500c2120c4cc87a30f7e26ba506c8c7108a1e7c3d489af13320d9423280609417231c44488450d7a1aec3018605002a04dc09889990f5228264d88a078e2a1c4c03e480190021fe602687eb8fd61fe2502c9f9135d1f963f280009407180c23686bc9403180c302801493ff000402687e510421fda4fec5d50b2227ee25187d293f31b7436d806093ef11ac2ea859093eb0a3c1ab834293e71d9c15249df8eb6277a4f8c41d0a5d27be1f0896893db1e0c31b49eb80d21fa4411880093d3200403449e785161d5a4f2c3c9078e1ada4f1c1d90cb12786073853293bf077c32c49dd818a14224edc9db1316156c4b249db8a8a15244b449d9931a15144d349d593aa275c4bb854512f5275e2a8853f131527564c189930a7626b24e9c139000601824e8c023012e051409c806b00c1) (q (ReplayFast.packedGroup 6 0x1f7c2d088df11861cd439c8793077e0e243e889d116f12f9e25f85a509d92f961f0861697c722dc5e4c4bf07c213ba5c7cba711ae2e3c192831b115206944564b8f974e235c5c7865f0f2d2e3e5d388d70f2e066c5d388d7179222a40d288ad0c120234045805300a20f041df836d0dda19f45c74be181ae22925ecc28b05952e3e4548b8f11a617bc047808d00de01b446787350dde1c6c31c838f039a22c25e4c08d01121a5c10b4b8f974e235c0cd88d3011a022c0448bd9171e22b40d288a9064a085c34283bf119e1df43c288df071e22c25c7c73b0bde0c6c5c788bf0ada15944048bc906da2dfc46d4b8f811a022c3c3877f171d2f76184828d05792f665d388d703360234044865f178622fc2b488b70ce2198c45488cf042e2ebc18988df0f0222c25d3c5390336234c046808b174e2f644548bdd0eea1dec46f88b106162e325eec7630bde0234045808917ba0bb418b830b0f2222b4458865f0cc20a0c10888cf03862ebc16488df17bf0de41be83bd06ba22ca5eec08d0116022410682170386197c3c883c106da22b41798bb51162237c0ef88cf17b71bc431c4bd98ec6023404581a50cde22b41b68bd90f220bb41e04bd986da0234045877b11622f5618183c0974f066c46985ef0c120234045805300a2236c3768ba7115206945ea88ad0eea1dec46f88b1071e0c0c1df4ba7811a02245d387770ef6233c45881df061608325d3c763174e023c04680890f220bb4106821703861a0439a88cf17af1bbc31c4bd58ec60234045866f0f220bb417b87dd171d2f4e1ec8407086d2f4636187ba979f073431d4bcd898613144ff4bcb85220a4c00a4bc9809e20b415e82c50526032a5e3c67d0f2d2f16047808d0d821ce25e1c77f0f06237c4678bc18cfa2eba5dfc7af13cd20262b48565116e0f8445d47e98002202441187e8977b023c0448687083a114a400c80100d12eee20285189773035c1664bb7863e085a5dac08d01160bcc5c94bb3815e0a9a55fc0b1157d2ec63bb8790975f023c0468a66975b13045d5c59f09d12ea638187348fef1fdc0264ba7811e023432f8738974b069452b4ba38bde023c04686c10e721c0c32f8637119d2e861c483bc973f14e42b48575117e2e764528b9b897e2e6605884ec8fcf19b45c147e58fce1f925cbc37906960ef25cac40d0a252e4e5c688b09723197c5acc08d16b12e3e45888df171b0e3c1df4b8b85fa297a5c4c0b1054d2e1e3618b82970b114c45b4b8387c2183a55dc4d915752da63af83d116d216243df4b818e961cec05881a505f60aa25bfc6c30c1d2df61e3848108012dee0c382d905812de62698594955f2ddc54a86e5155d2dde3e187c10b662bb25bac09f01e12dce1858b7183be085254ac37115292dbe24584870c552db638381e30cad2dae18582e296d328cc2374b678fa61f5c1c98a3c964310945904b65891a0fea5b1c4db08462d8432a85370e0e1c14077807c96c3004c21186550cb21c1c0f44b5f891a10025aec7070e6d2d6e01980370a6e22025acc05100a6023c376873896af25d433889ba969f2d2c37486eb169d2d565aa865f16a2023404788b70e7219c436f88ca96ab197c0128027107219ac338884d10922d4e2fa862e96a32d2c37386e5169f285c0308b4d86e21f0a5a5c7bf0f820dbc50b4b4985f600ec0814b47932e15944c34b45968a25b43388910968b198c3328904968713642cd85910a6e02742d78138968305840b683bc942f16bc50b4b3f8946125c39b4b3d87221c2c3ec4b3b8e1212dc39b4b39871e1f5a59bc36d057d2cd620d865496671d642844b318ef6297a555c56715552cbe33f865695a3053c2488ad0965b09fc1dc4b2b87d618ba594c279042d2c9e0d38b2583aa084a591c1d705cd2c863828654963f07941734b1d880a197258dc24700c12c661908796962f1bf43e94b15881a18ea589c3210f312c460da868d0c592c3e37383730f812c161ba837316092c362068636961717dc3af4b09862e2b12583c31715412c16372806096070a3c1ab82bc900b0c5c13f83b68fe301a43f8880486570d441954a5d8eda2972580c75b0d712bfe176879895fb0f142144afb86c61f1257cc13706912bde370806095eb0db43e14af387ee18aa578c6e50e712bbe36f87c095db1b945684aeb871e2a8a574c5ed0c6d2b9e20686198bda18ea309c6130e7e1862561c38315852b960ef865695c7129c39b4ae18bb22b7e38b87d295bb107432a4a9383be2a4a54bc7d5152e1f5a56dc26500f92b6633e879495af101431b4ad586121e62569c31b0f312b463738060959f16942754acd8d2a1e52565c28b059113c634d8a9089d713ac3a084f095930a541ae8342958f0db418183ba958b09fc1df4ac3852a0b92560c3f900c12afe25f84ee957b0a3418482e49577173c55cc46b0b352ade3758060956b1a14559c3250f2d2ac638187d4955f16c43df4aad8aca1e62555c4d10a652aa62b48794954f0a0c1544aa5871227d2551c28d06060b92550c27f07812a7e3b382a8953b11b42cd4a9b864a09fc10a4a998e061f4a54bc5db0e1601f254ac36f00c12a4e146830505cd007600e801b05512a4618f879a951f0c5c0da820e951b1d8c3c84a8b8ec61852544c5d10a6d2a1e14c829700292a161878796855b1dcc15442a385461d0c1564a838e76) (ReplayFast.packedGroup 6 0x232c2fc85fb002a2e341908309185a22925c6c7970d1e187c2bc80b705812da6618875f0bd601ac03785df0b0e22ec45f8b9d097e16fc046808b10c220b461788cf0f062da42fc85fb0bee00544698b8d0af6301c61bc117021e029a5c6c8bf0f0622ec25f806b10c2013c4168b8d064e0c6c18780f7019e029a5c6c08d0116301a5b4c8cf117622fc463853b173a16fc046808b119630f445b8c37171a235c5d1879316d12e3645d88bf118e14ec5ce87890af630745c64b69877e0f043e883890f7a2da25c6c8cb117e022c04484f7188a2e3408c82ed18652e36046808b00d621840878b8d01f1311600780110c0d30be3af88bb117e231c29d84bf143617d451d88cb09ee029c0688baf185e2e8e32f8ba298872e5445b4c41839a22a261fc3d709d130f63c18c3b897e2e5261bc08f011230dc61cc3cf0792114a61bc08f011201bc4308053105a10bc2008452986b197c332879711523074194831f0866229405888ac9477218441685ff147530a639b87390e061b7c46786611195309e32f808f011a022c1b683bd0fa21cda5cec8bb117e309c46b853f0eca2e742ce806f00d6014c02785e50b7a30a44528c331727023404582ed05f22e4a619c779011e023404587910cbe1cdc39c87d10f7a0ef2614c53f0eca022c0448c28984f309c3cc4c2d943e22c2615c1a50551287e3c38a1e984f2e7445d88bf097e16fc2ce88c70a7630ac4568ad5184e0c844588a1f114930ae45d853b011602243b98c2b0ee614ec5cd4b9d917e22ec2df859d118e14ec61688d7186622b461a8773173930b645f853b01a230b261ac08b0112013c4168c3501be0c540668122986b022c044806b10c203e404a8327024530ce045808900d6218461a8c3311ae2b5407b8321024530ce0688c33117d30d606888bf00d6218404a80f915aa235c619c53f185b12fc6164c3180a6013c2c185b6985f235c616c7790a2d30ae4528c299846046a613c7790f0e235c18488b0984b150460f4c2381522ff2610c04f105a026c0664c1f8ee62e6a5b4c7bf00de01b40288c1f045e06540cb8b690d6d307e03780530d761ae42c283d308dd3076047808d0dfa1b3c39a4c1b87c213a2605c8d317462e3c6054c1986960a9260bc6c30c212e8e34a8ba3116d305625f84e8954f06343af443388661a545538b8f11a6302e2f78c0a97930234044831316e12a9e32f8bc9171e2ebc3cb88cf05da19944548313063e22c455388ac982716745fe4beb8f7e236a5e4c4330a7215bc45d88c70a1e01bc03585e5097e023c046808900da014c0278bfd09de16742d2859f07ae236c46184530e6e1f0c38d841708e216442cb835d09c204e2219c8b717d622dc21984c711861d2425e8539179222ec45b84f70c12234c035805300a2013c4168c130dda16a428587c307fa0f1c1e480110b321d7c19a8138982717bc047808d0e721cd433e86ef172130462d488da886710cc5d1cb8f11a617bc5d18611011e0234037806d0d822f1433e871b0e692e8e6068bc3171e234c047808d0f2e19f4467840d14aa1b0439a86ef1745303e37787d2981b2e3c46985ef0f26302e5e2861098130c3c458443391a614e45c788c70bde197c33188cf17862ebc46f85c5178a185c219851293a30c4c17344f78a7202a427b88a513a222ec3b78c0917c715b42ba8be3117d302646388d711a62e3c27b88a513a222ec2f78c09117e15ac45b866d14ad302646b88d309ee22944e888bb0ede045c2f7808d01161de425f87e111be301e1df8389071e22cc5df88b097e70f5c27749d1822e14e42b98567018a15c446b88bf118e22b445b87790cda297c3f08bb511bd13de5c78bf309ee2742600c31f0f2d2ff625f84ec97232c3446749d191b61da430488d30bde2e4430844f78c1203ec4e884f717fa013c41687c309fe033c065800f0022026c1498c010ebd30161458c03897e1d5a600c607175e2ffe33f857e97fb013c41687c309fe033c065800f0022026c149875f1782181a27bc9d109ee2fa43e14bfb83ca19725fcc1e50cb12e1604780890cbe19c45c24be980a6013c5f444f791a617bc5c780fb13a22fcc037806b00a6013c41687c309fe22ec065876f0022026c04b84710b36179427b88d71012185a5fbc59d09d92ef62cf84ec89ef1d8c3c48bf301f62e3c46985ef011e0224037806b00a6184430b865f0cde198433683d71152233c45b8bbd08a615ec2f2841709fe13dc238859097eb11c42cd4bf393a21b0446986c30f82236a5f4c4ff0b6d27464698be90d86236c1b689d111ae0d2c0548b8f17e52fa64e888d7069602a45c78be917e722b417f82a297d31d8c46985ef05760adc308808d0112197c337821711511f9e3b187e693a303ec5c788d30bde013c41689d1117e159440488bb019e032c3b782b3001e004404d86170c12023c04686c10e7219f45f949d1869603ec304808f011a013c41689d117d21b0439c87bf0cfa13fc06780cb0566003c008809b17e7181c3af4be9869627445f4877106da22b25f8c4710b312fa607d8b8f11a617bc5f48bef8cbe18425f4c04f105a2fa45c788d30bde2fac3084bed8de218da5f5c6710cc622a455a88ce97d322dc2b780cf056e1e5a4e8c0a911a6182429c805300a2236c3768769118e2f9c45d84ff0d861da43d0808f011a022c02980510f76))) (q (ReplayFast.packedGroup 6 0x32c253dc68f14f532c653d88b6995f131c2e085450a2529ee047808914f532b6147875e99572f1446b4ca98dbe329e047808d0d121ce25c5c6df011e02345c586750e712e2e36f808f011a233c39c88c70cbe1a24345868d11ae22dc45487770ab630a45c588ac994b13442974ca38bea06d433d862e98fb1dbc60d4a65811a022c18d8a6498ef003c00984e2985b0a141534c0d8bde18425cec2ed176a2e744564803900601a25c8c6ef0e0631dc5c84be98cbe1e425cac3790f9d2e4e33a862a94d70be417f88b114d622b2320c38f0fb10b5e29c88c3011602240278053118e16dc2dd8be905ae2e4c08c85670ae215cc17688bf116e235c3bc864111be329452f8319115919062b986409727231c4528b9311ae15bc2b288b7117e131c2e08c7d181a237c3bf8539172a233a606c5c1098e14e4047808d18ba19f437d87970e721b7c4658c2d0cfa2f2418488a9115a19c43b88c0c98fb159445f8539192630b25c9c8a50a720acc5e288df17262f6463e877b194d31f63c88a5f0ec622b44658c2986da2bba5ecc08f011a197c6144bc58fc2231a5d3c4c70a2d0b5e16b88df0b86034429c8ba7117e131c3bf8516974f159446f86418fc2235a16bc4f30566328c45982d70ac6159c2b288b711ae329463e87d70fa632a43af85eb17b2233c320870d0bea232c5e28ba70ec61842654c06b10c20b745ba4bd98eee1f5c1bc8b3901a22f644584c7d98fa329e59c88b0994b197c3338baf119d0b5e0358861117e131c2e08ca5194e1de43c188d7119e15cc07987d70fa6027c16b875f0c821e5a653c8bf01a214e428b4ca5917e170426380d10a7222c43c3851699470acc650c3890fad327e26385c10a2d27c626889f0993b004409b8bf499371bf43ed4c9981160224190857318f5325e2638a1e992b151c4634be18f0e0bb41938be10595324e046808b071e0c3c1df4c91811a022c1e04c8f8f4a32361a887ba98cf234c37e873485670acc46d8c671917235c644c7e3118d31de38186fd119e17c44694c678566236c63b859d011e02340458c670f2e0efc1e086890fa20e241a588cb0e6a22cc3b486c10f4a1eea633cc770566236c2ce808f011a022c644879306361ce439b88ad0d821f4437e876d077a234c1a587a10f750ace63382b300de01ac2d485de99131e5432f82ed061e0c9456983270cfa1a5434488b1115222b445288cf116e232c0e6803b190f06940fd4c6798ce31de46f8c77190b236c641c7df118d320601d81fa98ff0a3c1a14c7d8116022417682f305f222b4452856718f703140914c79870622ca63bc2b300de01ac2d485e298eb17c431b4c7386f20b225ebcbd70fa931c605f82c298d7039c5554c67809e014c2e885bb0566319c63887bd18e6235c2b28c6b0f3131ce046808b0ef622c41c783bc98d713442b287950e3a1a5433e87d5119e31ac3c288b098e3023c04687350e06233c3c2877711622a0446b4c6f988a1d7a636c771034a2952635c06f10c20b5c16885330ebe0f3c2144c6780a6174402785bb118e023c046808b18ce317c39a87d50cbe1ef436f8379071e0e241e088cb116222cc1768c6b119e317433f88d7116e1d8c2ad879098d70a2c1768c6b11ae1a5c6364c6b85160bb4636831718d622b2636ca211151319e2e8804f00a616ec463808f011a022c3e883bf077a0bb41a587bd06ba0db439c88b3115a197c1428c6711ae31ac634868b116e156c52f4c6b8cbe0bb434c8323116e22942ae8a5e98d3232c46b88a9034a27ca633c2ed0d2e1a2445488cb034a1dc415242b380a6013c1598c670ba216da633cb69056622ec029804f11be231c2db8b550d9e312c3f088d70d2e1a243e088a911960d2c1ae836d116622b41428c4f05da0bec3cc856d114931960d2861498c71ac41a44c618ada2c4a625c6cf011e023439c4b5591be023c04687e111ae31843cb87950e720c942b486c10dbe22a445b88cb16aa312a630c08f011a022c037806d0cbe1a5434b867d0d1222dc454871b11961cd436087bd18960f0262fc08f011a1cda62ec08f011a19f439b4c5b811e022420e86830ad2115a62cc5690f35315e05882a898ab155c629c3e109d531461418756989f1dbc0d282a4989b0f843094c4b87c20c6c4568c49834a184a619c5ed0ead30c6367871a973f1d945cf4c278bfa1ada5cfc5590f212e76046808b05da2992535c08d011629aa5b4c053009e16f2159c06f00d61794029804f0b7a01ac03785df0b0a22ec45f88c70a762e7461885bf10c22da45cf88d70af61d943bc8c33051a0a4c07c82b3184e1e42159c08d01160224176811905660f02619c8d70eca14ec4568c33180f0bb45da4b9f9176231c2ce808b011201ac430804f105a2e34603800f05220a5c06688ad01f21dcc08c8b9f0af1301e3cb875b117e14ec25f859d10c220b462488cb0ede2e8c625870d119e30f445b8447089a0f54603801498971d6c03680510faa1afc19c822e989322fc33b868f119e22dc623c78317292e363ad88bb117e231c29d84bf0f262e342ba8b19065222dc4568773185e311c4658c3f0c5d311e25f8c1a985f0144416818b03712e3645d88bf118e14ec25f88a50af22e34456828d1859301e14988ad171b1dcc5cf4b69917622fc463853b173a30c425f85bf10c220b43af8b690eca1dcc3b788d7115a) (q (ReplayFast.packedGroup 6 0x17045c24cc18ee224c465f876f130a1d0429c856f12e626bc2068b850b7e17044d1859502d21f5a65fc73f0e761e643ca8ad5063e197c4a48a35122d32de38587090e06321444e8995130a272c03e84d10aca176c29785050f2a110457e4c858f7e1f0c62f8c8509a232dc5768cbb8046009c2854cb789a205441ba85070aca24ba642c83f160a248a62fc921107a2c12625c98d137226dc42487bf0f861c74576879506ea1594494877312f90ace15988cf18be2ed446d86430fba235a5dac64311ae0acc4638c4b176a233a62fca9911bd312e16b85a90c860b7c28788d7118e275456b88cb11ae19843b18ccc986b0a141524c0987320baa5c2c7830a252dd60e6863c96d32994456464385ae2da42d488bb0c86233c16f8ca911961dbc5c28c1d16ea2e4661a8c0a970b0b5c5b485a911760b7c463853b0c86233c46f8c090b8a1a5461e88b696eb0b5c5b485a9117632a4465876f05be12fc463853b0b3a1e5434a8b7496d30b7c32188cf0566236c5b488c70fbe237c3e987d7162e0de45c28c4b0ae615bc4528b91116d312e3b4876d119622b4608c68914e12e4660888cb0d122e443cb4c118cc6302a5c8c2ed0f062e4433588a906260c7c45888ad17470a0c5124b8d8d2a2e2a5c2cc930fae1e6456988b106f222b41418be096870a5417546438c862d0c33e8c4a96eb306c45b4b438cfa190c2fe82d705be0acc02780530b7a134c3af8b4314ea17f4287886100de109c5aac6fb0ca92d0e2fe846d0b3632ec19f8a4094f715bc53d4a73867e1d7a51dc543097e31f2321c67d0c8528063b78b828c87190c3ca46ab852a1d7a321c2df0a1e0b5c0478089105a014c50085ff0bea232c3558a3b0b5222ec200876f0f2e190c6058453170a32dc2bc4a3b8d5628042fa8b588d5728042fa88cb05be0b5c3558ba311761da46084a0185be280446d8a3b0cee232c3b48ba294772804047808d0e6e1c0c64288de94131f7c46d4a0185be143c16b882d10c2014c2ce85a9118e22ec3558ca9175e232c5e1879711be1dbc60585c5171a1d7c26f8a09080228045c28a431151280616b88c705be17142d488bb097e14e453946ab8cee232c3b78ba285bf0b5c159806b10c222fc26c8ccf11ae33542b68b550a6e1aac3af8b7505be2804467867d0cb1280616b8cd30b5222ec45f8ccf11ae33542b684d90d561d7c43082b316aa14dc0358b75051a22b43b9882d1686234c2f88a3b11962e3c5004a3b99a6333c65488d6940315a445b88090cc61852355c8bf0566333c46b82d709b22d5429b8cd50ad222dc66985a9117617ac51d88cf0d5632fc2fc8c5e8d570acc16b88bf09b2334c66788d716aa14dc51d88cf0eb617ac0688cd50ad222dc2b688a50b5222ec4168861140217dc076809d012a232c458859b0cc633043c286ab14ae066c66488ad05060bc41654cc9999e235c66a808f011a0b043c98738997f136429b8a3b119e17ac2b488b70ada22ec035886100de014c66480f11996317e465876f1012198c5c78614947701bc0298a3b0bfa33225aac8bf199e235c66a856919a621840378b55079e317a5aaccd305ae22fc26c82b3105a21843af8cd90b3632ec19d833f141a32fc5aa86cf14052d5645f82d719a616a445d8b55118d336645f8cd3199e235c66a856910c201bc1e58c5f98be10a266ac2b305ae22fc6678cd511ad335e0d28a5a99ab1364297853100d6218403787990f2a2b6434a8429061e0c9c00880f099a722fc66788d705ae1364159806b10c201bc02988db19a614c446387df11be1f4c64987990dfa0c9c66480f099a7333c46b88bf009e014c2b285bc99a317b43328c6493e3158c4f84c5f85ae1364159806d00a220b4430806f00a6108c321875f141a32ec2cd84710d9e1bec35c8195045d190e321864d18bd2f165e288de999f231c56b8cc785ae0acc66385a917b22a6446388bb119e1d942a88ccd973a2ec2665c82d10c200545438a2a9993004404e8bf49963198433388cb116e158c6584cc7918e33163f188da99871ad41a44cc18eb60b5c0368051105a21841bc8cc111be0df4459835d06860d0409b8197140208c2660c379197f0acc3eb4cbb80d6013c65ac0a302712a1e4168861150d2d0e26c853701da0a5414b8b4308da0052634c5f51861310e38687d298630a343af4bcb905a21845e5875e97bf0c8c1db42d7809e014c2db8bdf11ae231c15982d7176b2a6456bc7e111bd0b5e5ef88d7118e0b5c46188cf0eee2ed456b88bf098e17042a28c431717023c044886100de115c22c83e9085d2b5e5da8c5f0dde2f7c46b88cf0eee2e2c46585ed0cc20b5c15984d115ae14ba5dacbdf11ae233c3bb8b8b119619843b18cb5118e0b5c159886100de30c43f088df0fae1f4c38e87c106960db41c78389115a22c45da8283197622fc2688c69194a1a6465ec4290022004c1e7829f0ebd32ee2a2879098632f7c46b88c70fc2237c65a82b318621f5a5efccb505ae0acc5ef88df0fae1e643ca8c318fa61c741d287c09813023c046806d00de317c618873897bf0b5c65a88c715b2233c3be8cbb1186170c3d487cf011a022c1bc8bdf18120efa65dc08f011a1bbc39a8c5d0d9e233c37888d297bf02340458bde9973131c6194cb7865222a265ac04f00a616ea659cc9911592e2e0278053171616ea658c65f0cce) (ReplayFast.packedGroup 6 0x5b441043d1854233545828b811686336c005800d104e223434486df0f2e1e543df87c10aca05545b283d106ca16dc5d684890372082439c4cdb9a06202454b8cd517022d0c6818b05101228c467c83d10a7215942b687c30f82167436f899b19e225f447984c11731335668188090e062a6456c867d0faa176c290865b15b700d456d4b818d9e1bf467387c0968720245a1856519ea0d7467c4b439a0620245c08a2f19be3354019803507322d0a517c70b145d33563b88cdb19d6337a5c0c7711a062c144048cf907a22e0429c87c30f821a5c2ce84910f2e12ec1898cd919a9340e2ec8a2899ab33cc6758ccb054201f42ed87d702da208425e8d0318363352681ccf3129e25e44bf89391a031ec467dc7850ead33564b68967126e13043c28cd499d7332c4488885112a21f4675887099b309d43858736970333e42b68565160a0f443e086df0d9e1b044048b810e062a6433e87d50a421e5c32a865b0c0200d413282d503d12e066788ccb19fe33ec3eb8a2919b62e045a283a119b133fe3858cfd87221f5267dc5db0bb2332c66d8b8180fa2214434889510fa21945c08a4e99f32c141e887c10dbe1f0c2ce88090f2a1c743e987d50ba217642ed8cf519e20e4403e8879110a22344448c4b10f933666658cd899eb13445bb8ced8046009c2844cd9997e33b2625c54f0982306a582c56915990f46673870b0e121bf4404850f07a22c142e884d90b5a1f5c5ad807d02d205b42cd8537177f0f2c2384b0586de0f443de859d19de339c38587090542202458285db00fa002c4138879111222140dc8a95155e123443e87730a9e13045d68c1b11192eb63448632960b2024384870b19b60d2c3eb8b39074a0e4c3cc879700fa1594344887110d221f444682ef189d0f464048ce70e121c2c66d87b30f121efc12586df0dca1c7458283d10f2e1e5417685390ada2efc67a8c4b175a223466c4cf787421f5a67ac5d109b21f5c2ca8169028e274a677c6971565336e14082850506336a625c7890f660f4429c86fd0e062efc67a8bad1366266c67789b4975b1c0c1f08c4b133a2eb44d44cf58f121ecc1e887031282312c4a14ce790121f4c3ea85d90bb6339a679c285050624d2678c7730ee225f2677c7850be2293a676c901199624444858913120e33ae3c28a4e99d313442b2850699cf0e441b78371074e01f44138aed00c21efc672c4890e692026287808d011e0b7c6548c1d0f7e232c360880918ba1cdc4678ce38cbe1a5c4548a6518da22b2404c6c111a617bc38e87950aca20245c788bb0ede185a670c8cf0cbe1a5c63688a899b7336c66f8033006a30244384cdf80fa28c465e4cdb90ea24d466cc07d074232f62ed87d698971efc38e879705da1b0438186fd19961dcc5df866317052efe3b9834b171223a21e8cb050e161c243818c4b07a232f43df871d18be33643ca8565131e1c0c384870b07a22c146258cbd0f7e317c66c871d0f2a159441f8aed06ce25442b789650dfa26443cb86c11996336c3318c6d12120c4c49d8785177d336644c899300fa13442838cd90a15336e1e88b05189632f43df8c5f0d821c0c37e8ccb0e161c2425e85070a16336c2b28cd919bb226403e4cdb87ae264c2b789650cc6183a66cc0710ac6176c57e87d7198305b429b4cbd8e061bf466582a10e161c244bb8983130221f441e897f00fa1efc2ed871d15da1f5c3ca8367074205b42b4894f12721e145df84bd104332f429b43d18e061bf46258ccb160a1c2c3848821130221f441e897f0f061efc3728aed06ce051c4a782850f5e0f444bc8a1d898e1d5a1e8ca1d0b2a165c1e8847090431c0c37e8ccb0e12208466087be999717b42f789bc9983317c37284d30a16009c65b8aed190b051c2cc48218dde1c0c37e8709160a1efc6608c5f0e3a1b04410850d190a26fc42689bd0f2e15bc576836712b2334c4a18313168a332a669c787177d332e4888cbf834a1842642c539190a15bc65f8839108a33244204cbf8ade1e0c29c8aed06ce32fc4cf89530f5e333a65fc78319aa10345c285c11356334c4aa4c858f0621544e289a115da1eb41b38ccf12b9208637787030dfa1c2458287bf19821b9438e86c1004e2bb41b38ccb0f0632fc6428795138a33644d047ff90421ffa642cc8519aa15bc4e28cd999a6257266ac96f129a334e3d68ccf850a1d5a665c02707ae0a844df87950f2e15bc27a83fd0022004c1e4875f053e0c4c5a2860e9983317c37284bd0e92131c285802715da32dc28381470b3232144ce8cbf881a198c31b4cb7878e11c2642c9a10ade259a62fc02302a22bb2625cb050e161bf438189b7111a21244d989b512fa17c43df871d15da1e541b381470aca255c4c687af050a1e0c3ab84bd098e266c50e8594960b1c0c39d8741196e1efc3e1871d160a1dcc3b889b7109226cc625897d0f2a2bb42b78539028e25ac4d3840d0a2616fc2e08b7913352c163e187bf0e823304582876f190a32fc62f4b0590922c144944cc190aa2c144974cbf8f7e1c743e187030f2a1e5c29c856f197e20cc495891f124e2bb42068147170a16fc2e08b79124932fe15b837515da009c4268839108a142c20684d3170a17044204cb78e821c2c38487030dde22744e589c1137201f43b78771130a32dc4988cc109a6268c65f85390ade25cc4d78cc9881a)))) (q (q (ReplayFast.packedGroup 6 0x2e005807c8013002403e40159102005243ec87d002921c643880149113227400a48859112005243cc899002921d6450801490db225400a486990f20052432c86d0029218643280149047224400a481f911a005240ec8690029205643a80149023221400a480b90c20052039c073002901c60388014806f00dc00a4035806a0052018c031002901d603a8014806700cc00a4001902a00023fdc81d10211fd640e87f48fdb207c3f647f3903e1fca3f7c823101501363fd804c80031fbc00047ed8fda0002522c6051489293e2f78a4e94a7009c52948098cc620225b1c00d16c52d860068b60839f00ac0e74ad181162b42688c0371a2131be0518c6e973f0bfc5cf4c9d89c232725b3c03716cd206e3b6881a9a2717dc6954d058f0e344a5c6c56f17192dee14b8b7a98db0a5c68c4b6d861a3412521c66518d929063008b6c84df021413740b58bfa290200dc01b0169074e01681d287cb007c1f2403d8c02290a00cc019007912c604384b0947f1e8451f4d578476355a6bfc31b1605349e18b8d269043023c4104afd806e2bf25b2c02716c92f263428bc896bf009c5af442f806e10ba213c037084d10ae01b842a885b00dc2164429806e10a21ffc02707fd011601880448977023c25d40c980460322065c0230195033601180cc808300c402040438062010a0bfc08b02fd28f601b8a3c81e300cc07840f3806603ca07bc03301ed03d601980f483db00d40f641e9806a07a207cc03301f10fee01383fa819f008c06741c1804a07020f7c03503dd07ae01a81ea8803009c20043fd804e0ff2201c027080506fe01281be837700940dd41bd804a06f20dcc025037134de0458d369ab3008c6ac4cb7890232da5bec02716f935f60d381b1046135ee2a68a1e9af317dc36b862c9aef00fc0904d7588d6164269ac46b0d79203e4078389130e34d41928cdf130534d64078389130e34d44bd4b85881a172c2638b849a6b1f8469a4d738d9e1f026b8c35d15a20f026b7c17d078135b6254849b0e6d35ae398849d0e71316650f88ea901f09fc4078c5913062ac46a3ccdf130d316655a880e95671f8c4bd4a0d8fbe25ea407c97f1ad6258c407865f18b22acc4c18a0d130e1f744c2835d15dd2836407865f1566260c43e88bb107a1f544bd8a0d0fc60d744c24c599ad6258c407897d0cc2260c1928c591a8d35ae40786670cc635aa102c20508a5350e01f8122941b0ee41918d430eb60ee419183bd1a6e350c1a2829b04c628343548d60941b18ac3168a0d07ea06cc0304d498386352a6a3cd491a8e25da6b5c98312fa34961928d30941b18ac31683eb0352283469280149ac706cc3164d2d82860eea695c6d70d6e1204315480f9a5a24e4407896319de260c3bd8d631a560bb4191831711d624842b08a5e9ad3131c4bb4ad18f822b443e14d678da21b4c0304d65844a0d023ffc425095501a63ff80689ac725ec4c38cef130622ec3f1898504fe0d741dc83bd064634dc6a183450faa0a6c13186fd0f82358611f823098eb103463a481b815e0d5415347fd809a206c3fe4d5f8b96357626385129ab716844bc4d4f8e62122c39b4d4d82ca0efa6a5c2830f0e035c6a74cdf8fc225ea407cd2d1272337c176832513060c8c4758317101e24826a1cd430779203e3b3877b12f6157c3c847eb809a1fac4074b0196020d0269cc35d0f8134a6179879099bf34b449c8cdf0f0e34e44758d4b130634a42a682f90f21352e34d87969a8f34b449c88eb07720d5c49082f119e20efc0ba834b01ae1a6c6a38d4b1a9934e613f83b906ba26144bd8d391a931a6c6a44d59812e05140664d57831206fa6aac03f0231354e0c8818f068135463ad85f70bf608c41a04d4f85e20b326a6c283042e066c1524d4b807204026a4c5750f35351e29c879a9a8b08ec1a04d439a6e0d0a6a0c22d068134e63f1898299bf34e44c18cdf1a56261a69fc3d70c29337e4bb887d11761f543eb85d90e16337a69ec5d10fb534ee26c875e9a7331644bb4d3782be050c0bf4d2d861634b469ac9831a671a5c3cb4d318d221e5a62cc69b18b134b6185829505c6076c561887d117634b44c387d50fae12a40b7807c9a5f131c4bc4d2d861634ae3ee898504fe0d741dc4d298ec61d9c4be89211a4f06d45814d25825a0d0a691c3f50c55283e1a48341028e283a57bc6e315ed31be0528c6e9a43077c1714d1f9a3e1e043c389969a3f24ec3bf894a9a3b1de43bd893a9a37270c3bf898e9a3307941754d1789a616a43e18b791a2b16441258147146601825fcc60117f1344e06b854b0a3134462138499094e1cca687c263046134362d985b100c1342e18a87989a1314ec60a4d0785820af40a880ca9a0b0e3407182e499d71e1466ac5f10ead291e5238a97804e18ba410c48b097520262f68b8287a3202466a83d110422a5c0198035104e21b45318cf506da1f0c3e08b770d9e1b9c57681530dbe21f4413800b111a06ec3b782c3050233aa67cc5f10c7133d634b8c00952f340c4048a9707222024681839300f9339e0d4862c99b70f842cf8bbf8ede13a25c0c28b16b71e145104b43898231f2518c7850c6d208668188090a1e174426c87d70fa62c5c5ad870b00fa05a40b685950b3614dc2d68bbe87a333546818b051012143c15083d10ba213643eb87d316b628c4385807d0742) (q (ReplayFast.packedGroup 6 0xa40168c8711152ade3748ab69dd339bc0d288c897db17c45f6434f83fe07ec128826e81670a141a780b29d5f17d47574ee789a23a5a772c0b109dd3b8e33e879a9dc307f40fd823704dd17ce2f981c70c713b7e1e38edd89020ff221ac40d08693b6e26084e89da3101c7684ed989a2158c2824ed78902166276ac62d0c621a3c1fd4b8985f62e22769c3f70a113b4626485129d9f19dc3cd4ecd8bd61d5a75bceb70b213b2e366862a9d9318c4763c89d0d793b162f586389d87138414c875e9d8319d42fa86df0c593afe4e285ef136d3af606882ca9d770a5c75cc6050ebd3ade0b585989d6b079c32e4eb3828a025c0644eb1828a142a757c67915b93ab636a87c497670a141a78bb283471b2c0d14e1985163862755c47f09753aa64568009001a002c4304ea78a8a265a6adc5a51ab53a9626885089d4717b433286149d43002c40e4e9f801621d274ec68915093a6e37889be9d33039c08f4e9787ee1412059c0b305553a5626c856d1c793a4e6ab89a69d2317bc4964e8f8f861f043758a169d1b0f8421b4e8b8cfe2b72744c6f113553a1e34587309d0b17d470a8423148d3a0e1ee84ea9d03063c1174e659cca27e45a54e1f8aea387a73fc4bf132d39f661589ba9cf715b46854e79852e0a644364e7781ce39ca72cc5c51cb139d626c8e7103ca14dc2e78e529ce715ac20e85329ce307942128e529cdf020404281fe9cdb20d441788390aea29fa735c5691c0d39a636f88489ccf0c9c18788e49ccb16bc5a64e638162398641f8e49105d397e1a681a1186939762ba8e069cb71a243cb4e59897e145a72bc285069e02cc1534e5582ca0ef2729c00d001200d2728c03b03f9392e2fa86cd1c95393e2fb86d90c6139362fa8e4b8cea18b268bc1a5186934563e187bf1a2a16525e6c5a90f861efc12584d31976345c5e686d50dd201840a381510b32142c642c4a1196d2f362d487c30f7e092c2698cbb1a2e2f340a880611466166404b8db8979b092c26985a91976141c285856f091e0ff403083c719091f9660d891e833b06740d08bcc898b167c2608e468987130c26287e49c9315b46fd411d81ce0472723c553173139162b287949c87233444788009c8319cc4b54e3f89a2159c71ec0e70a6138ee0e581c713d538e62b385049c6f18bc3158249037138d65b784ba9c67039c1724e31839a2f6a717c2a706961f1a716c7c1146638ae0aa85b69c5307a40098187148d389e25f85129c4b38944bd853d12d1389629d854312c5388e2f88cd29c431a243164e1f8d1e1e5270ec3270f39386e1778a209c330df41654e17894e109a70ac5f50cee1952709c4d507e20f52708c75b05c9383e2b98d0a9c1b15cc6fd4e0b82ea0efa704c56f1c0f1a0c3ca4e058bde1d5a6ffcdff0b6616c44fc8a950f81380e4d3898d0b82266a461c8c3001a002400588109c030c543cb4dff8f7e1f0c1b889f89bfb0a5c0f54dfb864e1e626fcca3307aa123c24687be9bef24942e089229beb25ec4bc85c112ed37ce6f982f705fa246a6f9c8ff05e624026f8c7ab0f52254a6f7cdef1be226642e5898a9be3170c2e289889bdf26c44cb85c11349087e10f86ba9bdb14241e285329bd717642ed800c9bd3126c25284569bcf37041e78532941f08b45074de5818e0dac15f4de381ae146a6f0cde112020c044724de185f20bdc4704ddf928a1b0c4a04ddd937619bc48c4ddb82ca05fa6eccaf700c2375e1fc86309bab098c13381989ba7078c32e4dd19ace1ada6e7c07b0942373635f88a1045d372e33f86549b931e943d0895a9b8f129425083d49b8b016402a85bb1975370e03880750bbd370601b80330a6536fe2a58a1e9b7b1e8c3d0899e97b717c43be8bda9b6f36dc6ddc9c90d8626ea6dcc16b027136de4e48db1137536d627b88ca96ff332c5bf4db390d2207c6d8c5ef0c1d2a5e0128a96979f26ec48c89c3129617b43c28bce9b5f01dc2f24dad804a008c1604dab8c0a1786148875e8bbb178403c85dc9b5301d403885e49b4f1e943cf89609b4b1354301875e9b4705bc0794da19b42368c2ad856111e1368e4b4855f11d136864d688f90aba25c26c6c3e908a136266c68d889b3f05bc07c4d9d8bfe19526cdc2910ebe063415e4d99857e0b1414881ba808b02240224d978006001414f4d8d9b1a262c2a688f09b2b364c2dd85049b2714240a98504940f0a4c5034d9181da0b926c7c7a30f4a254a6c6c5450abe23b26c5c8790a8a0052695c00f052634aa6c4c9ad1326151c47c4d87924e248c2a2892e9b0b017409c4d83804a008c1624d81806e00d432e45118a220b3244ec1891139355e0d28a5c9a5702fc68cc2c1057e091c0dd4b6387fa14125b0c56f0d061e6a564c46d07a9293e347879a91431adc11f86be913b08ec0dc48998a8e287a0d1c1a314a922563b78a4e90131dbc40448918bfe2d8a446c5ff16c1222629e8c3c910b190c3df4015907e005243ec83d10f921c641a887090b321644444879908a221243ac85510f121b642e887490d321444364865907221a2430c83310c92106417886090472134411481f9092207a40ec8311039205641b881490232104408488187062b2203ec82d00f9202e416880a806300840184827804a355a022c021008901060108040808700840214019810200a400c407d904e01f2006c00d00f9) (ReplayFast.packedGroup 6 0xa0473182a887c7001c0028003159e3ce44e98f33107a3d2c42483e11e8e2b3c32f850f000e0014001879907c6398419280b10aae207462981a50f72184a1f1c9d31e6620f47a5884915fe2b3c14083e29e971a245674f47959e274c799883d000e001400185390ad215b441c8841108a02c42d28c531e7b1a244244f3b8faa176c2ec839100f92bfe79d8afe9d33008c0108e989e772b3c4e98007000a000c2b6884105f61a5c4184acf93a63ccc41e875b000e00140018a9710923cec176879b0a7215a42b68839108221141f080b1159d3cee3ad8a971092274c799883d1e7a15a43cd8f4701623cea7a3c9d31e6620f47a2c7730502001c0028003064a30aa79ec83913a63ccc41e8f3d016220bc7a1c56d1c393cf63ad8a971092274c799883d07c221142d2854f09d530ae615881c9d6b1a241f18848981f02c43b982a693ff12fc2a08a1e93a7303c3cc8c0f107e21140018005000e27fc42c89d30b3a14e47a1883d1e7a1e5c75a8695109228ec41c4f438a72303c41f88450006001400389ff10b23cf44e985a90ade204441c84c7178e3d1a7a0c6cf0d6d303e41f8c0f10ba1dfc4228003000a001c4ff88591e7a274c3ae8f430b5233b42b78573102220e442084c70a72001c0028003143e311c2898871109a10147a04f43908a20f429d84bf1e7a16743ad8007000a000c19388411e861e4c54b88490ede3d1472388609e8b0a3450f88349e87211441e853b1e7a001c00280030f2a3ad44248a3b1e731a544324eb5907a12fc304868f1e9220e2607c83f108a000c002800713fe216479e8eb5052a20d46078f39107a39b479dc327105d3ce641f8eb5052a20d44e98003000a001c4ff8859108a3cf43ae85a919da15cc4088539192d303e41f8eb513a6000c002800713fe216479d88451e7a1e6429c8c0f10463ce42d4856f102220e42638c469e73015402c85b70baa175c2c3807d07361f541ae82630689303e0018005000e27fc42c87990a721e5c41f89d31d6a0a5441a828f10c2211479e859d0cee1a0c42488390ee23ce4607883c9e7314e40038005000616a42b98811192f325c4204eb59e721f543818eb49e831d6c16987930cb13ad60018005000e27fc42c883f13a63cec4228f3d0eba015402c88231d6a175c7a04eb5907e001c001800510461e0c4e989ff10b23cec79c87d5095220dc140807d0bbe1c542d48851107a1ebc2f884bf1d6a0a3443087730ead3ce60018005000e27fc79c88589e8320442db84c719da15bc29c8c4710713cf62df85c510ba3cee3eb8f3987120e3c75acd971e6a3ad24ffc84513a6015402c87b313fe16ea65dc6630bda27b620689ec93ff27fc3ef885c93ff27fc2ea85d717e333fc03e49ff8eba001c02c87d3162e1f5c385870908e201f40b4859a93a7211441f875d000e00140018cbb107a274c42c8bf113fe3a7442449ff8b4a14ec25f8a850d2a31f441c43e3800e00140018697189e20721edc3e307b627fa5f8c83f0eba32ec41e8003000a001c4e98859108a3ce41a58bf110660c6c3cb84bf0b4a1dac14788370f4a1a5441c853b0eb6009c01287bb0d8218c463e8848981f197c3c384bf000e001400184e907c2212433b8691104620742068c47039a16fc607863c97e321143ae8cbb107a000c002800713a6216479c8835107e0a8414f8335065a1f7c42e87d717e216fc1938e6d10812fc641a875d197620f4422883f00460084003805900061f5c3ea85bf1b3e12a4736882f023205ec03e85df0e2a2fc279cc835107e008c010800500063ad414f87df10ba0e243eb87d50b7e367c2548e6d105e0c9c08c83b902f6097403e4eb58636360a736c53b097e287a4e9cf390eba32ec5428a7f13a61a542bc49d38f7e1b045428a7f061e3cec42e82950eba32ec41e80050006001c14688610ee60b1c422883f0b8a1dfc29d84bf05021d6c416805700aa016407d85751cda3cf44e98f410b2a20442cf8f431e9222544048f4510d22134213807d0e223ad27a4c007000a000c42486771e8f311c4114f4580f60a040038005000622544048869109a1c3c6e64f43800e016423986d5183621227a0c75d0bba179479fc4a10b313cf6011802102f6038c08c4f3b8f7e3ce41c78a850e3a1f5279ccf350f853cde50f88409e6b0014001836d06ba0a7a799c75d0aca33b2798c78714491b6636c86d700c13cbe06282be9e5b017402d86ec9e571e0c28c4f238f063c8a794c40d1a093c9e1e68499085d3c961b9837500c129663e087bf06e60dd452c4b1b8f821efc316815516353c8e2068f218cd618ea78fcbcd0b521f0c3df836506ce123c0304f1d897e15047724f1b878a10ba60ccc190f813c661a1823d06913c5e28489869ac331fc1a382611ac13c560da862c9e2718443a982a49e230c241838d88940b28143d889549e1f1e9450289549e1b231c005800910f12d562fe8b549e0b0c2417147f9805e1fe47824f0b8ee60d441534f0986322c0a783c16701e13c1624a815d13d10956165825505992b06283850902aa2b02528cde514a13c0e01f84548c4b189431384929b9b1d6c6e64f01801600340194eff8df6195a77ec533094a2bf277dc3f917253be60438081087622d277bc27d07793bd613e87349de702c407f411d861a0472778c441078a0ff2777c67715093bb605484ee9dd7))) (q (ReplayFast.packedGroup 6 0xa9c1a682a91cae001c0028003097e00542b48839051620ac41280170592060c2618e830fed21361d6883390ba1f7c42243ad906a015c0118007000a000c01288991ed60eb442c8d7b06f20e241c8839300fa21344198d9f85820e94161484d8006001c00285d51022176441f84c70f0e129441b87a505161db47b3884d10d23b346e7484d85161d5c16485eb0be2070c32e884c9af722643ea44f3898e35ea1d6c8990faa3dac00188991e76367c41a83ad1e9a215400280071eaa2184178882f1ebe3d144188ab505da0084012839103de0ebc10643ad906a22647b58f3b107e000c6cf85bf000e00147b788751eda12f43ea8391072601f42ea84e31b163cdc01180211ee21f0c279811f075a046a7b8c02300420ea41d281189edf001400180071eaa21841418f3b107e015402c87d506f20e441c9807d0baa3cc44178e0d1ebe16dc1d487c29edb20d47b58899000a000c0038f5510c21d9c3bd828300ae1d7c3ea85eb07120e441c9883700fa17642ea883f10221ec450e4f6b91321f4a7b3c2ed05e60bbc42a8d331061365e29d85531cc1036e06d8516913320d47a38d971ece20cc00380050006226443a8845000e00140018f550fc6216265ec39319793d9e003800500063d1c1c98f67197a00527b3c007000a000c41a8f471b2e226443a8077004200947b3865f0e06208c0f78669106209fc1084f6996a621327b3c005000e000c44c88750a1e362c3b38f6585e63d8e3bd87909ec3175c2c848998726001c00280030fae16fc2ed816f02ca211441f8f5f113221027afc02300420c9c08c4f0b81623c2a6cbcf471b2e3d761c987d69b2f001c00280030bae176c6cb4f5b897a1d7a7acc3891eaf0d741a04f5580ae008c0128f5386da0b0a7a8c55b10893d3602b82ed05e637127a2c05705da0bbc6e2cdad1065365e40884c7107d2fa61ab8340952f1ec43ab48518ad614c21f1c71900f90b460ed838b05d10abe11586b880af015c003800500060f8c43a82810eba3d4c42e8f4d152e21f416887030e161c2437e882300fa21442f883930fae05942ed85d7107e20446e284c70f5a2fa415788611b071d9c3ab4be9877a1c843e042d1800e001400187d30faa05c41bc82d11b2e0e4441a831900fa21042ec8f45107d2a5e7a9885d1e9a2a5c02b82ed000e001400183e310ea1d6c01380250eca360c4248be90c5d360e00380050006360c40e83e310ea1d947a9885d1e9a2a5c02b82ed1e6b19bc3c84d839ea6217402b8007000a000c18b830b0646365c41a829f10821f543eb8a2f0e1216fc03e85db13fe20fa606c66f18192a5e003800500060f8c43a875d004e008c29c85091b0620f2518c6fb1d15015e00280070006015c7a8885c80af28c46cb80230eba000c003800500ae21f4676853907c621d4518886100421f543eb87030e161c24411807d0eee05940b7811910820bfc54b8a5e80af28c47a9885d00ae365c3ea87d70e161c243908d4d00f9365e1c4838f1b2d015e7a9885d1e9a139479a80569e9b001c002800307c621d43bd877710e221347a5c38f15613cd602a80590f821efc79a8f4d071e2ce43ea870b0b6e175c03e40579ea621747a580050006001c518886107c621d402b80551eaa0bf4179883110e209fc14a838f06ee0ee27aaca97000e001400183e314be21d2606c767034a30327a9c007000a000c7a8c3e310ea1f844224f398042009464b4a97800e001400183e310ea1d6c01080250cbe2a5c424866f1e713d3e0b8816b06893d3602a8059145217542db4f4b800e001400183e310ea360e2a88844946328c442e8007000a000c1f188751b060db43ee88589e7320c464bc27f042d28c664b8a3117e317642ed8bf09463325c1468835000e001400183e310ea1d743ad87d70fa61bbc381870b0e121bf4411807d10a205b42f885310a6e10142148447152e21243308a30992f325c3eb87d30e161c241c9807c992f20fc79c828d106a360c01180210006367c64b8f45105e04641d487d51e8f1c2c384807c9e8b001c002800307c621d43bd828101ae0be41654c978b7e20fc003800500060f8c43a80230042175c0b28d8b1022046464b4f39851a20d414788371b06001c002800307c621d41bc837d10ba0db43ea87d710b21c0c38587090dfa1d84411807d10a2176c2eb85f1107e20444e9c4c719a50f8e4e983e310660a3c1468837106a3ce41bc837d10ba1f543eb870b0e12176c03e4f399e720f8c419828d106a0a3c41b89d3000e001400187970f3233d433e856d103a208c4208f3d85ea2e0279cc3e3063620ca799c6551857196438381e8983330ac42443e393a60f8c3ca8007000600142b688410f2e3ccc41e875b152e212417680b11e890ab60d282ac87c70f8c79e4acf86960a9a3dcc1cd0f0a18e21f1c7b91072197c0018005000e0f8c42c89d31e6620f43b9850f07c239840588acf05f620c434288230bda3062731c007000a000c33e86971046334440e4acf8f7220e44e98f33107a0f8432f8003000a001c1f188590ee62b3c34288230bda2bfc42080b11833155c30786c10f7e16742754aff8ada0ca43cc4acf8f7220e44e98f33107a197c0018005000e0f8c42c881d034a0f843b9828118921b0460c47b98006001400389d30ad21a3c34d8799109220740d282ed13a63ccc41e87730a1e) (q (ReplayFast.packedGroup 6 0x1f0a417c14b077912560018495060621c418d88750ef60c644208317103a0bb4405836d1a1a21e443e855f0eca1f0436f8f35103d20960a7817e89c7052409d449590160db424a827f04fa1f040018aed0dbe36640a987c2892b000c1b68ad107810f8e2fe870d0cb9015e15f82c3063e06ea012c5fd0cb9008e28c84950a2d005e0cf82870551001e1c7800586160ba2001c0170046000c1858f3680070014001800707c6138c43a8f5510c200944248057104619843b18831103a0bf45d844e38046005c03ec6951509015e011801700ae01f442a4057904a005c7a5805680fb1a0c5424057802e20dc2878057000e0014001884509c621d403e830d06162ce41c78da30faa0bac38581ea89c720bc00b8023106e143c0128057000e001400186950dfa3d1c3ca8607074215bc3af87d70bae138a417c9eb002d008e0018007000a0f8c41c88371062009442480171eaa218401182ed061e20cc43a40238006001c002802310fa20f460c882e907b0014001800707c63d54430884110ba21d417f883c90bb20dc287801700ae001467687971d4a3b34172867d1d3120f60038003000a009442483e31eaa218441b8839106220ce3bc866d14bd008e41c80251092001c0028003004621d433688370ef21dbc418883305da1e42419c007000a000c011882f90ea211403ec7e100f9008e012884907c21dbc00b8007000a000c0118861106620bc7318e0080fb01f442e4833800a000c003802310c2009442483e1106e12fc3b788311dc90ab605882ac87c7000c002800710b220cc4228017071e000c002800710b2015c3f18855061e33b417183e305c920de0018007000a00544228017106e21d43f0885d17e22ce241bc0050006001c00a8017106e0c3c41e8b05150a2b3c41c4dad8d2e1e72418c017000e00140018539106220bc6d68dc5002936b60038005000636b443a850f1b1536b6418882f0a72342c00b483190623ad441e48318a7220c429c8007000a000c6c58dad10a93d262fe8711055d3d1638687d49e771a0457242ad8ce20ab279cc4290a6d0d561bc87d6854703bc17540af86aa02bc15143e38faa1f5c0b783e29e6f1a6479c43ad875a07aa03ec01700ae0e3c59c807d02de0b9203ec01700ae0e3c59c82e30faa099c03e43ad84ce0eb2766c005000603cc03b867d03d53a9600b805700060b8c1738e69871a03ca567c0050006001c5678861004a21241f087711cc50ab60d282ad0ea6295a730c5a51a1139661cc87d49b5b29fc00b4c199c1e005a1f1c00507c639a203ec4a900f9304e3bf8e58959f015c6d64a3b897e146244cc59109521ada426c5d50fb5009e18680e7158500960138025109a001c00280031d4a21d444c8859147620745678c131cc21d845d888229133001c00280031d4a21d4013802511321b7c40e86331c9a304c567868b104620e43bb8f511832297c4304ea59d3a005a74cc26503d539a613381ea8047005c02b8023004a0c241604e61800e00140018d8b0a72005c418883d0ab220bc6e2c30d1d31306600b80570046009418182c0959f015c17682fd1b8928ee00b830b0d1a3ce24f5c38f0fa9226636f8ace909b19d45a9483f8982168c27648358ace3a92408c22b069117363d6875687c71c5c1f143ad84be1ae202cc22b0d7d01562e684090a250086342879a802f005c0018005000e213442c835d13d621543e18d39004a35fc43083ad10ba20d40138023108a2264010884100aa1424268883f0a8e204202ac2f1108a0a0c02b8055000e001402c8003107a16dc3b980b11af6005426c87990f2a1d7c192861b18312266422835d0f86167469c80050006001c0128d7f10c20a0c02b805500b214e444c80151cc215942b482f1107a16dc41c80b109b21d7c51d8797064a20747348c5381620ab251dc61b18a6212244cc53906ba204441783270ae615d441e8a3b107120462e28781000e001400180d71af621f444c8ba710213ad62a98844972f05d41368b969d0707346a54d978d1e2aa26bdc5c51cd933b634b8f389827009c012865f0cd23da25e6c7810702034c1654acf804e0094346863293d70eb44124899804e008c2d4882b89a6142a00bc3ad002e20aa203c40713d520ae0038005000621d4412c8450fc2217200bc003000a001c4268859075a217441a8f5510c2211400b882b05e2209400a882d10fa20de2b2883189a233b2416c773098920ae1d6885d108a005c4178e61064e008429c85750ae620e441e859f1131005e41a83ad10ba000c0028007109a21647aa8861106e1eac1458781105a20445e6883d0ee6005c17882ef1cc220c425f8ab510461d5c69285ed1091005e0018005000e213442c8835075a2174422882d10222f3441e8d971eaa218441b828b1056005c058882f1cc20c9c2ba883914760d2c75a879694771f0c2ce88998f2e12fc2e28a3b1e9120ae0028003000e213442c8f5510c220b45e6883d106a0eb442e88370516015c0108841104a005426c87950ebe3ad456c8689069635cc3034825906e0d361be828b1e610086011802100060c9c72481230307047c0bd80f8802f211442e80171cc221140028003000e3d54430877305162b3c6cb80050006001c7aa88610ee6304c3e140179b2e001400180071eaa21843b9837d05161e04153834b0f861674723828b0ee6) (ReplayFast.packedGroup 6 0x3eee7068ad301912d8e00884d716c53256321804f00a633a42b28f6f1c922b4c1fe8c5d802203225c6ca7f1c9203c25b0cba511762d845828b8c96c32e9445d856f118e023c0448c5b16c21a0c45f830f064e115c2e2877f1162229420285471bc52e964638a09174a233c036806b00de299455a8ea9115219f43cb81a50ede0bb41878327116222941418c56974b01bc036806b1906236c5328ea918ba17b43be87c9011a022c64a83bf07820d741d187971f0a197c34a88a9174a22da64ac30f064a22c44548c950cca3ed262ec08f011a1bbc39a87370d821a5462e4fb988ae0f142004fb78ae63b8a7dac5ed0c713ece1468f04982714ec6094fb1830e06ea7d7c7810bda199451a4cb38ede1dc465988ba9f5b085c10a8fab830e06fa7d4c3cb08513e9e26e875e944b1e045124fa58c9a13d41f88a870ebd3e8e2e58c469f43056c28b4f9f811602240278123024202540664dfd85ca37f41744f9d8ed630527cdc6770f2d3e6626f875e9f2f1a3c45b4f9586163482509c4e114253e4e0d782c29f2311b42c84f59858202546644ed9879e10ba68bced9085d0b5e2d482d699c704dc1a34cc787c222da067c117019d071e0e387ec995315246234c678d82202262ec809116d2dfe3b48b7e97cb0f242004bd7826e16625e1c08f011a1b043618c6697530f241fe4ba1811a022c5d0464d8c9a2ea446d8bd711ae190c42ac6cf0f7d19365d488db17ae235c32187bf0eb232a432688df10aa1c743ca8db5172222ec2b7885d0a152e465e088cf07a222fc65488cb0ede2e4242acba911b62f5c46b864d11be2f044678ca907a222fc5e186430f7e1d64047808d0fa61cdc2df8695116e103442a88c70a8621742828e27117521761e4885c90ab2f5c46b8ba911b6193446f83d1117e2f04467808d011e1cdc34a88b7081a197c3e985bf19522f0c465853918161d04289464d9752236c5eb88d71952232c32187bf0d8217ac047808900a6331c2ff8ad918ba19f46da8b8f0c9a215445d84010ede114c5f288b690ab1d642b78854998f2ea446d8bd711ae1f2465488cb0c861efc360808f011a01b403788cf0e36338c39b4bd7978a2ea446d8bd70dbe331c3df4bd79752236c5da87bf0d8230745eb88cb0ec6233c5ec87590bd6023c044806d00d601bc57a8ea9148622a4307861107ae2e3c28288bb0fce22dc648c69908b12f5e5d488db183a1d6c036806b00a201bc31a85f50c022ebc46582b304621a043b187c311520d2c5ce8af51eb23aa468b88b29753023c046805100a61ecc64188df17ae17f42fa86ed17512f5e5eb8c8a97c3199c3c84bd79906237c46785eb011a022c64988b10f0a32545eb88ad06362b4c67a83c1077e1e5c454835706f2197c34a88b3116e2f84452856d162a22fa5f0c28b0f0a0bd41644bd7919e1ecc046808b00a2013c1508be1117e2f5c6488c73877e0e241bb4bd7960a22dc72488a5192622c464a87850bd60c94454866b17ae324c45882f1050631ca5f0c8cf192622c464a8be1097e22ec7068d4b1149325604680890386073445483250d2e08525f0cc93116202340458be1077e1f5c19388a5192a16fc50f4be1992622c414182a10f6602340458051009e0de41c4837717c20f0263cc283050a31e44584f8f9aa607a2505c0a114153e3605080f89f1710145aa4f89818a141a78dc4571e3611627c3c27f0e613e1634b83130f2d14463c387550a213b764f28edc9f0724d44b08e3112b53e061738e9905c93dfe11686bc9ef30b0415e81511ef13df614782bd06c30d7c1b080609ef70a442fd82c1057a18b43178151091e3de612580609eef0a6c14e88709eeb0c6c7338c2512353dce2a58c469edf13447b74f718bf618c27b7c5650a093db627084df10e13dae248815500c13da61b287c09ecf155452f4f5f93f20dd43e14f5583ba195a0d1c76903453d467a683bb02f201827a6c27d07713d1e5708f3f197a3cda79fc71919f93cde458800b001200344384f3584fe1ce26e6c2930bfa0a446b8828d051e37341e586550cba1a040f44f2789a63cfc5bc4f258142368a78fc8a50016003400488409e030a0c3c3877118653b3622c8f2708a93ad60a880c89703263c5c089509d4b11345b24e8f811a0224108879304192966036806b00de12f426985130b82230a001c00314b139d60018f1e94a3000c5284e7180063c92732c0031e012ade0018ab68db3000c36c4a11800628426ffc0031bfd2c6e0018b1a9583000c5604d1580063452731c0031d1d394e0018e649697000c5a54de7800639c26ecc0031ca537460018e749b8b000c6ec4a0f8006283a039c00300e5370e0018dc29b53000c6d44dc180063742038c00300e100ce001803280eb000c03a4035800600d26c0c0031b8100de00180369ae3000c6c04d678006379a568c00315a134360018d709a0f000c6864af780062bda676c0031acd33260018d0696ef000c5bb4aed80062bb2557c003155d2d3e0018b4e952b000c54a4b5180062d4250bc003142d29260018a4880c3000c03049f9800627e250cc003143130663bc8bd90f212fc60aa814906892b3e001880b155d217624783fc90ab0ff42854849898e3322422c48108dd20f60a3813890731f4429b4837847608ba419c4910f8120c61b6814f0f8512561b684950dce1f0224ac36d092a))))) (q (q (q (ReplayFast.packedGroup 6 0x299c32f860f07ae234c44288c716b21f9c37e864d00d6013c03786431ede1f4c50385df1b72134c543859896b30d5c5d04a878c9a134c2368bca94d71bf4504c3890fa9234e02988db171e234c46386430fcd234e02988db11a61b0c3b48885004a233c2f68609011e02240378a09116e2a1c533865f14d6183a504c05311b6234c36186090ed2221401288cf0bda231c2ae86630c1e0f5c5d284d1117e1e0c2068c9280a7221401288cf0bda164c46f8609118e01b4035806f176a30743df87c30d82295445b866316c22e3c029860f07ae2e9425e84d116b1014e30480530ec61dc446b88ad14120adc3cc4b61804a233c4428a55116e198c2c988df0c122ed43df86c1183a17b4463806d00d601bc30886130e821d8c1eb88d7174a0f445acc4d3117e230c2e08f7294ab164c46f8609176a1efc3608c1d119e2d645c7856f11ae1d8c3308a5496b32d643048bb50f7e1b0446785ed011e02243ca84591716235c1eb8cb10ec6183a5acc609176a164c46f8c1d150e1efc36088cf0bda023c044806f0cbe1a5446b876314aa183c5c78a6b87ae345c2284885918e22ec2a98b61004a233c2f6888511ae29ac330876f176122162c988df183a1dbc4428b910d822d643ca4b6191761dbc01288cf0bda164c46f88db19162f0c5338b598cbe1a54663860e94cf164c46f8609011e023439b86fd16b11f9e3f188d68bcf0d2c5d042b3801e0aca012c7e7116e19fc0124433801e0644159c1871991009615980250fce22dc2c988df01f618243818a6685670acc5b485e717922eec45842b38fce22dc012859311be3104386843301520acc456860905022d8c62d865316c1316e341864d011e022403680530cb2114c20080131b8607a25b1c2b3115a1f9c45b86831801179e3f388b718b622fc2f38b69179222c45b18bb896d31f9c45b80250b26237c620870d086602a415988ad0c122da45b081e5051a370e1848d1896d331043f388b718b622fc34188c7004a22ec2a98609011e0224036805311622d8c06b8b690ca607a422980130801310601288bb0fce22dc62d88bf097e1a0c15988ad118e154c326865518821a0c6dac3090f2d31064588b6301ae310258ec0d714c90ace2c988df163a164c46f82b30e1a00943f388b701f618243c4867f14cf1934047808900a6195456e84170af6100422c42b3804a22ec05887e7116e164c46f88d30866235c15988a90d0e2eba219c8bb0ede1824047808900a6316c34188bf08663ee422c42b3804a22ec3b787e7116e19bc7b140258fce22dc3048635056601b4035806f1b6a235c3b1802511a6299c5b081e503be22a43378dc31d523d8e0d285ef0b26237c047808d0c221b04381867f0e65370e304864d150e281c4054a8789aa0fa45d24a679b6a235c458859311be2eec3f388b716c6231c2af8763011e02343c8865f14cd299614182cc804b164c46f870d0fce22dc3048635056603ec326806d009e2994008801309aa0fa420b8da50a16195401280c90d0e0a340f44a658b26237c38687e7116e179c035806f14ca286c26884d3195529961408a8711622d8c5dd8a65059936d63f38e09116d2e962828db50a151f9e2c988df1782235c3b18703174a231c2ae864d011e023439b87350d0222a41808fbd0cba1f9c7b188b09957177c3e947e7811a023c2c988df0e061cdc34088a90e6a1b045e088d70ec62e940f28fbf0c22183c3f381a507ae22ec456828d1956134426984d709aa370c3e94fbf8b26237c5e088d70ec61d1c3c84fbd80760c045d288c70aba10147de88b1086e1b043b18ba507ae0f8445d8a8d0e8e1de445f84d108462a1c3088cab8c1218d41598cab0a093ef61808763174a231c2ae8f629957286c5c74ba58b26237c3368b1d9782235a2f3c59311be19340e185e70cbe1c0c32b45e78bce22c45dd88c7174a22dc2ae81c30c9a2c7432b867d11ae1d8c7b14c93918e134452c88be963b164c38188de8bcf164c46f85e71926235a2f3c6090c6a0acc2c988df00da01ac037876319563ef42f3828d052a3aa47df88b28bcf164c46f838f174a22dc7de803b195619b4463855d0386193417580d10202179c21c870316393efe0d28d57186a236c1a587c29f7b070c304808d011201444548fbd051a0a5c0df868104213ef645481c30b26237c747c38f16d532ae176830105fe22a4456838f051a348264ac59318f3324c46f4c41880a107428c88be97770bd417c88a9156a235a5d2c1c316c12da645d864d18b61a0c45f8659097e2eea5b1c7870ef622fc62d88d696c319342c988df165f1c0c5974a6581a2035c53e88be8b2732ac2c987690ee22da446d459396c22e9445d86430c12013c029859316c52826286850709aa0ff22c9cba51176159445f859316c222dc55a88a90ce2302c047808d0cfa1bec39b459396c22e9445d86430c12193402988cf0bda3ef42c9801109ae0ff4285809981321d7a2c9c8cf0efa325445f88c7116e150c2068a0914b2164a504c8c714ca28222c9c573192a01ac07988cf0efa22fc45287c900de1794321808d011601b4028804f00a63aa4064850b07fa004c1e381bf18820c3c56183bf116604e463c87ab0b261d5c26388c29883233c03688b103de352c7478c409f7b2d843048ba51176190c027805316c72d8c7de83fd09aa3eec2834fbd8a1a) (q (ReplayFast.packedGroup 6 0x2479b803500660baa56bc2fb18a5234e33b88d295231a7c5bf48c785e2231a543c77d17d929ee14c8d908b7300940a280608b6b16d402e85b894b300b471d48df850a3c2a46dc7711e25235e3b98f1c91a73abc74248cf89aa37b2465c84b1c85231e3c38ba280ab1dfc02a48bf8dc23bea45dc7731c8d22de3b98b88916712a46e748b18f0e378a456c7591acd068e33281a2907f1dac41f40178ee2005a454c7731cad22963008dd290bf18147bf42d186160b4242ec5f91c2520de12f8e809053127c7d446218c422172405c189106d1f9e04e8f068e8b115424c84588c9b00940058009001a208a321cb350bcf0094004800d001635c227bc91503be26fa1eec02515b50b7e0058dd8811f26144e78c13132902360dc8630807b1a3c3cb4025804a023c046803d0e71022e1fb850a804b0094465808b0d1622da16ec30317490b5e1be8aca833b003c0d78cc882370a6c3af408b811600f40128ca7119502660e685f11e45022e46388d7198a046c04c88ad11ae022c57a876505ae22ea08dcbc511ad026646388d70ece322c46d8ad70117231c2ad8b9d011600f43df408b98320b7a044cb190af101fe14a839905c501be2e2851a80db0a34073830705cd01ae00780c8807b009446586c10dbe00f2028c77318ad013e1468cc91eb2003c7c0403d91b6322446b805100fe22cc0278745007a22ec3b588c70b4a1f7c3dd85e711bd013e01e88bb118e013c2a9853b033a22fa027cc8911ae01bc036806b1d52013c01e88bb0ed6231c2d2864d05ba22fc5cd8bfd1a12229405483d702361d7c45f88bb118e022c04484e1064e026408c80d1182631e208dc8bf004a232c463864d01160224036806b00de230c64f80d10232046c19487931c6e31dc3af42dd80de01b40358ea9009e00f445d876b118e1694326819d1eb6391a0cecc8911ae00f4452856d064e3e7a03fc06f00da01ac754803d11761dac46385a5191d013e46387e7007a22ec3b588c70b4a01b4035806f009e0a7414988b3191e3aa2027c04f00a3009460888ca809f190c454803d117601b4035806f1d5230bc02788a505f602c4463855305021dac2d280251196193442f807f1052391c27584f7103606741eb83dd1f2e18ba027c03d0f66013c066808d0116022402883270232026416e829506ee0eda04cc04f019a022c044806b0131190e0128d25119513de140876b0162315c15582f106a222c414a88b281333e7c5d08118807b00944658c8911ae190c04c84f719d222fc01e88cf0f0629ec45b840d14b2142c1f88507150e2294037806d00d6234c75486910c9a0234044875f1f4a22c41788a91101607bc14e82111166066c52e4a91804a232c0468089035206441084a59918e00944658a7b116e2a1c452855d14b1026664488d709ee2a1c469864d009e032426b8098950f00944658a678d22299a469c02511961a440468089150d2216062831d058100f627b80251196231c469888500220fc426a87e70c863dbc01e4885910a234c27b8025119619ec326806f1522109c3818654952313dc01288cb0cf639146454a87836a2eda01ec025119601bc3218a870a160fc4405842700792a1e01288cb009e2a1c2b9850119460322543c025119619ec0278ecf15220ca40644a678ae60ca43cd48d3804a232c4638a7b0fcd13de46387e709ee22a44698025119619a433588d714f622da27bc8c709ee1f9a2c9c19103d113de45484f70b26234e46988ce8a23144450f48d39782221664188de8b2700944658a7b116e159445f840d0f06023c04686891d3a1cdc45886ef16e913de01288cb00a71a243ca402580a6234c2c988df00da01ac0378025171e3aa45e08ce114cd00962c988df11a600944528c1d09ee32645898b91117513de469859311be0f4445f8bc1119e3074543864d0ebe221401288a50116022403584f7175e22a43328c0b1a163e3408d44f791a6164c46f83d1183a190c3df8a870c9a1d7c035806f09ee30843ca84d30e3a32aa5dac38f1e892ebe4698025114a0ca46994ba5871e0b8a5c7ca8711a6014c01288a50642326458c8b131176197c2ba88b7171e0b040cd8c4c971f234c01288a5162615d445b8c9911760f8429c8a870c9a1d7c25e88851dd9014e46986430d82014c5f54a87950e234c01288a516262a1c5c780a9004a22944698c991176221429c8be2971f009445288d3150e0c841498b8f01160224035811902462e862b680f8950f234c3218025114a01b4035806f1d522a1c3df86c11c1a0c9c45d8f9f0f2e15d432f88b707c2312469988a8950f234c01288a50b26237c1938a86971f32544694b8b8a8a327a5b4c18903752d8e0738aea96c315c42834b5981520b12598c22d0d71234e46b859311be234c32f8bd914cd234e46b88c711a63312544c4d915112a1e046808b00a2013c63983c094ab075c1714a07863a15c40628d4291a7235c46388d3119e164c46f8baf0cfe22dc2ad87030faa18245da8af500da01ac0378ea9071e301c59888b091a7231c31a88d30aa2156c45d8a55116d234e4428593199a237a442c025114a1d8c65988d680a7164c5e188de804b009446785ed00a6221446d87690b26237c5e18bef14cd221602988db118e01b4035806f14ce221475481a511521a5c3f34885804a233c2f6805311b61da42c988df1786) (ReplayFast.packedGroup 6 0x17fc0194e65a00a3ff407682e103ce39942ec87d8a0073324065805b03753ffe32b81e70c853ff63bc8777131e40144f546258932109a03fc28d060e01fc7fe8fff2006038c80290071cca189403a81e50c021974805c4a50fa540260d782c08c4b400c0718ffd051a0c1c03f8fff200e399480280e70bfe1084312865d0152031417087db0ef225dc3c487490e7617544c589d5177a2622803c1e7073e0b8a312cfff0bfe01fc80180e3200a19740ef8624a00b1c5c38c8bc28c4b3ffc2ff900300fe197417087db051a0c1c03f8fff2006038c6ce85ff0cba079c7fe8e6500261284312885d1a3118962ea84a109360a3459b80130b6a0b0415f8d190c4a3fa2801caeb00fd40066f584db0a6d3ffe3bb8779131e2d8c03f4ffd80fe037c575407f80fe0c1c14687770eea1de44cb89c31c6601b407381e703be07947fd803509ba02dc73b80a7008a05a408c8dd102fa04f27fdc7750eee270c0f38779132e039c3a4873b0bfe108c26d8aab0a6614dc4c3853902e226c41ee8dd11b8e3ff44d2407f8eee1dd43bc807f1ff6265a7fec3d717553fee183828d070638ca03fc307051a0e6403f82e51c66038c4c781e705be1c5c3ea4d298cc234a27fcc4bf0efe1d5a7fbc4911fee0ef41dc814f064e018411f8d3706893fde248824500c205245f8834304ae0a6c36782309feb1aec35b8197045d29b63398a6c9fe71a0479a4ff187261f527f6c7bd1fd93fbe06082be9fdb0afc0608aec9fd7077c1734fe986d60da40304fe799d23dbc0a88fe5891e01827f1c4d316f21644097846500c13f864508836994b15946524d6586ca35927efc69b0ade0c4c3cd4fdd8eee1dec4a14fd98f5e1eb44a94fd196ee3f447ec4fdb8ade2b327ecc7c10f7e16c47384fd78d061e5a7eac1a90c5d3f4e0d382bc9fa31b947384e178cae385c32c4fcf87f23f360d786309f9726547e4c7df13153f1e2688fc5955e3efe7df8994845308a40054fc38bbe1f6a7e0c75d03560dcc1614fbd8e321f526ebcfbd06e60dd46eb4fbd8eba0b0c7de84fb156e1f127dfc7e313153ef63ae80c705853ee61ad835900c13ebe3e28fa986ce0d940304fa58f861efc1b38ab69baf1d640308ab71bad3e7e51b8b7706ca341a7cbc38305c53e363b4876d12512d8605c8b609eff3dfc487866913653dfe330866f12213df64dc866f122d3d464d6859f134100960128f509ed700947b54f7b804a3df27bcc0251ef5000e01280029ceb009473a4a51804a2942738c0251ce139960128e64956f009455b46d9804a1b62508c025142137fe0128dfe9637009458d4ac1804a2b0268ac0251a29398e0128e62969700945a54de7804a379a6e8c0251ba137160128dc4941f00945074dc1804a3702005c025001500260128008801b00940064deb804a37aa686c0251a19341e0128d0695ef009457b4ced804a33b262fc02518bd2246012889096ef00945bb4aed804a2bb2557c025155d2d3e0128b4e96cf00945b34a95804a2a525a8c02516a1285e0128a1694a700945294a49804a2922020c0250081010e0128042947b009451e4061804a01824fcc02513f128660128a1889c70d1c1a0816909c53d8e33f87050836196a7afc02505be0024006800b006e196a7adc6cf0d753c8601285ab0b4e018278ec0c5029a053c797875d0a0d074e3bb877b03a5305e2f78c169e27091c0df4f0b804a39c43e0824905853a7e012800d1d3d337601285d50bae3372783c6c310113bee3ea8b1305d53bb624784910a153b3e01281b51e2a18bc2478f789d4324fc0e689a886c300941b04e85849609241624e8181820c646cc4e57804a27e435c4e53804a00347504e47804a39c436f8d2296ff0094173865916fe195a721c4a309b2166c54485911c7705245e44e13812a03c2257c40b095e10e26f6c6650bda31963b88c649bc71d6c32c8d9d04ce07a26ecc543188d374e2d385989b9f373c4e787a31349373e3cf87a91345370e18b81ba99fb1c5467e4dad8d7a1adc131822e9b2303d40b94d67804a002c004800d1029345e35b8d170d75356e1b68d729a67009437e8dc10d761f5468bc6051a1709841174ce1804a3d7c3df4ccd804a394a663c0250dbe348c58d4cc5804a0fdc74b862b0c5e364c248824900c132ce0e68f2099630c946d64cab802611a41184a6f8d0e29ba653c0ed05d5326614e829b10c1325600880f29793059c5e44c938cea195a645c12f068d3226330892a99071bc44964b198d322c6263cc2f9123531ce3ee893098b70e4c1c88ea898af1b04256872e98a7125c7554a018cc628025b5c1db16d531362a784e8988315a44144c2f83b2084a610c6710c1d30761be87ce9833222448f4c138de23eba605c30f05c5301e236842697df14f43bf84bf0bda10343318c470f9618da5f6c40d15d12fae48e828b123511c6241847097c7255c0d2890297b3166c2c8814902712f2e02d85bc9793027409c4bc5804a1f5c5bf87d2978700940048e649783356c4bd85a313312eee5be859b0b22052424685bc976f076c1714baf897e3c025d2c7b11e012e8e0b78b129743176438987d2973b1c543ea4b9b8a7630f25c8c025001600340048858971f10bc5c4c45508ae121c2004b7f82da28f25bac59f11752cd601f8216963300fc10a4b1384ce0b7e01282de95b700942ed8deb0016))) (q (ReplayFast.packedGroup 6 0x26a2322c00d083e4002293c68703be10745378bf913be196c3ac82d305aa20e21ecc3a105b7038c17442d9884600da16ac0ef20090b4e15182eb194e4014803812700650a8e1d082a280ff1ddc3ba8779132e270c03f875d2042079416982eb03021dd43bb89c30ef2265c03f902103ca1d7416982e705aa0c3447e42d58f1203ec3bc8775132e0b4c3bb89c300fe40840f2875d05d61d6432e82b90a6a13442bf87790eea265c3bb89c300fe40840f287590cfe1962169c7750eee270c3bc899701de01fc81081e50a56093a15cd031152509b65898658849f180432e87050e0e002a0e9c0ef071a0baa0c0c425071a0e2c81441278846197203fc77500fe060207ec383068501fe3ba81d3130e03f4054878d0e921cec5fb877501fa02a43c7807f12661d2c39d81271232093c71741278eea074c3bb81271385074e3ba81d2849f1d2c39d86df1cf903f63ba80fd03a72abc0c0c9cf0fc626c209ecb7f1f2903f63ba8777138603f448c81278ef2265c0938e79027a21b4076830b1fd504f63ba8e79130e1ddc4e181df0ef2265c3008a6f027a26ec33d81a9148d04f63ba877713861de44cb81df0c0229bc4ba878d00fe24cc3a4873b07c20604073813c83031dd43bb89c30f1a01fc49987490e763fac188813d9dca23f2093c7750eee270c0ef8779132e17fc21186810cb103f63c7878d0f1601fc3ba89330eee270c3bc899703e2049c06880e701de03b480388fd008206040e182e105b2079c0f282df1bce21b407e89bb03a6261c058813d0e921cec5f9413d83e21dd403f89330eee270c71b8679027a25d20e9c3f10cea38da07ec1a503f607dc01d826d12ea074c4c380b11c1603f20e9c9f10ac6126c6c641818eea1de44cb812701ce23f407687771386401c077878f0f1a1e2c44f807f1266216c80e865d0cae3a2c2028425084619d44ba8bc310da26ec01d824f0302069454180ab03f610dc0e983d90fd104f6058878f0f1a00ec07f41278eea1ddc4e18779132e049c3ad82971cf2108c29b8533027a197432c8a9305d20c343c489b10fc619444e7413d9cf2108c3ad82d305b626c43f189cf1bf22a5456883ba824f1dd43bb89c30ef2265c09381e50c0231b41c6838b001610942938536824f1dd4093813d11fa01fc499877713861de44cb874910da17fc21185370a660ae417581e713620b5453e867f130e2c8400685d316ea269216ac77513621f8c4e78789155e15fa15cc7790eea265c3bb89c3084617fc47e878f0f1601fc4998789071a0e2c549800d1b3a19746e384a1038611342bf897510ba00ec64389ba827b1dd43bb89c3061a0b941738ffb204d049e3ba877713861de44cb80a7024e0c3416a82e6824f003c3ba877713861de44cb8127194e0b9c0b48383074a0e2c00490132046173c4d8813d0fc6052415c41278eea1de44cb877713860b5432285370a62403420e86530c96049c3c489b10afe1f8c4e78aed0e6209f41d88d070f8d19160f3878902d600246f389b1093612a429987e3139e1914576872f0ca32abc5ff46458292051c3e142d583ce0b9456181691ba204f40a4814713621f8c15cc7c3139d01fe3bb87750ef239944cb89c30ca201fc212902b0a5a2a8a03fc7751cca1de44cb82b920420b5403f886d01da2a8a03fce650eea1ddc4e18779132e0ae481082d5202a194403f828d0bfe19140b78bbd178612842548dc70cba367416c8f171a3226c43f189cf158e052c0bf4f1790ba189c7ac4bbd93860a340f390248c8b1dd47328779132e0ae48108aa305ab1dd403f8e6511fa1de44cb865102e23c5c1ee89b10abe0b843bb89c303ce37444d281df05aa0ae4549828d0e921cec29986451b3a195443685f51a3234ac0548bbd130d19163ba877713861e2432286750cfe15fc6958d1910da14046e34f178eea399432882b915261ddc4e18779132e0a3432e85ff10da03b48164a9382e212a413487478012003443642b98ca21dd43bb8e6513861de44cb81e50c020ae454990150a5a149e818865c85731dd43bb8e65138618040f286510ef2265c1468919205e40cc4ba9035084a1484296852705d60b9c0b8800b04c206640cd81af057226ec3a3873b0c2a295c1eb8f16a06b18040f2865d206231b40b7901ca0671dd47328779132e1ddc4e1841d0cfe2fe2818c4a902e209a4005502f8cbe19cc5fc841d12e9408e07684dd0a6d19463ba8e650ef2265c3bb89c320461942816c30305cd40ae1c683dd051a0c0c1c58bc305cd408e1468303071a0e2c81184252053002c8095023a04614dc17384dd09b6409e0f2886ca04703b4170901d200e1972328c7750eee39944e18779132e0a34328902301da401c813875e82eb05d4080502781da0a3426d886d03ca409618182e2a04731b429b902189ba136c4364651851a108c81082eb18da19447d3886ca0430a34076852b200e1d7a80fc7110e1e2f0a80ec7050e0e2f0a80dc5db01de0e8403b8c6d0ca6400429b84dd00e1399673283a1154605bc59c50198e061f6280bc46d1b59405614683051a41404e2118425001200da732ce6515d54046006800900160052806c1e71bce14da732c07f0eee39941c789a90fc62704181900ca01f0dac0bf500d86da2bd441283ba9ffb054c0654e659ffa03b48028e65200e1974212852d17860e7c3ec50078c02) (q (ReplayFast.packedGroup 6 0xa147fc50998fbe25a44d490979112262a41ec83d0f8942563b78765136d424e84987ab0f4e256a849c9610f5e2722847c07f211e2732848c07f137e1df44e65055812e4152847c77f132542361e4875ea117263479888f29b9337244af87af138d422625f8ceaa10f137c2708072a10b25d44e18889132d420e3a5877d12fe24444d9892b15ae23d2840c9bb130e25d44e789c31b76202283ec26904b6418439a507187fe100c0088d84a0c3112c243840293fb11041e283fe824341c409089fd20f24182831d06312961e144e15071824227f483c800b20e20fdc1fc907d001541ee83d87610eda24ba83fc521084d41f612d826909761cd283dc9cb0ece24c283cc17102d22de283bc7710c2941d612d82690e6941ce03f8781128d41c6838860520cd41c603b89fd09a6004c0078c2f0272415402e906ba07e0ff24fec121002627f483585fb0c4e41c4005813502e2165c65b8465207141c614d82650333089c0cc506f87360e74005506b93fa04845be906b02e24182836c7590f8a0cc42cc506b8b2e04d4830c38500153e566db89ce8f431e847ca49fd824227f43459060a0d3369c3d5895ea0cf09a413086b8a0cb1d843b58982a0c30484009840116fa416c02e800f0272165c830859909b217927cacf95139d418e3be8781128538be7178986a0c30e440054ffb9ff626e43b7898493fb004c1ff83fb0bf6189c02e848113fa416e0b881690b2d27f6007800b07ba04e413085990eba06620f6c3a1073e002a090c1ed024227f4226807909a6003c793850720ab051409c49fd83da27f4090905b20a9417e2518734a0bb276c4b889930a8626b282dc4d300f201ec1d190578bf6415a82cc6892079415e14b875ea0ab01e40f681210026003c1fe805d02723c9a829d0331bd92c5668d899713862c544ba50339f1a36dc81990518fbe269a827c927209b1f7c49949fd8242134c4fe503f889a141a195c285065531263618c48954f19740c8875e8243004c553903f08ba40e2066c11f0242052c066504b80fe40dc4c95049930217c44bf4ea19d422432823c4d90a5d40fe5538689207d41167f4904386060af2820c951097e253a81fca2b154e07b403c8013001e40c409c805d20731a2c1fd503780fe1e0c4df4aa783da01ec03c8013001e10045be83ff00ba113409c9031074629fc0098aa6a06317542cb4aa796fa3d1c515cb51207907b614d81ed09a628ac0f684d30536004c1eb90310d2a0ff42408f47154e134c2c885cf0cfa217c34b86951e4e0cc43e2865f1afe40966f69025206a40ce6658f8d206540d64da898d136625ac2068a86a0671854548892d034a244a812c9cf1f1a36da68dd0251a36265a818c1ed1e4e0cc43e29029871240f27d7c7610ec626e27cac79f0f4e271a74dc3ab0e6934ee18c8f2e982f1da460b4ca99d3627120f6c01303da1a5434483fe83db07b42fd868b0cea40c469d85bf0b9e1efc14d875f097a40e48199035139625cc65489949a7707b481880130d160fec240885f0cea189c2fd829b0cbe3ebc69d85971f2a0cf43778199038640e468d9029206540c634585d50e1234ec7ca41ed8536004c1eb840116fa0ffc02e805f0cfe1a6481b87591e8e40fc2c681ed038206241ab834683db0a6c03d800f03da1f14817903083db0a6c1978199070607b281fc01316fa3d1c7d7903da07240ee81a903a9e8f17543848f46a06f16642c883310baa40da81dc9cb0fc226ba81cc9b1139a1f8c4e750378536003c3e29031154e40ba818cded206240d63ee87df135940ce4d487e1137d40c64d887e3139940be1618f09019537b64dc89c1122e37b4498502d939e26542e289aea04340844c6502997b618f44b7840d1321346e3be8d1a9997332c4da85f11365398673089968f431e7c3d089c8a04f25244ff88fa9cc326c47308986a04b1e0c68d4d3b8bf60a6c69d5023932617144d64ea793623a9c4e650218b8a269a802c2bd05860c7406550018c02046a7fdc7690ed625f27eecfdd1ff623ac2a3897a9ff714ec2a088f09fbb262c4bb855311d93f1e7e387870f0a263a7e3c93b0f06250a7d7cfc708ba3eba7e3c59706621f127cac6270bf60a6c00983fb0902121c2cb84ab067a10ac32581989f2301fc4a3878713253d1e2c884d308020ffc243844109553c5e24383fa9d2f3f1c74b4dc180c211946e04c8b851e1ae43688ced06c2322a772c167013a03e273ec05d00be0dda73ccc9f134939963458af29c5f15444d84e0b89be3e426f3c1b5062e0b125f0c07f05fe2f826e8c1cb0dea18e23a3c00b0e8d36761c583be9b1b09fc34082149a3b1dbc3074ca78ec62ec2617c4d31e4e32dc2cc4bff982a13a4260898897ef0f9c229847f07a92fce0308fe91fdd2ef60d38c2e96eb12347f44ac78eb60b02549c5f50caa197433d81e8906b06c4162478b818a20d23bdc5f50cf6195a3bac9490fc624fa03fc07f0ef634743ba894b1e8e3f723bcc26503d11dde2ed85d905bd01fe3bb8f4b00fd0b4e2ed85d90ef2079c169875b052e0b6432e42d383ce0bac169852d11491de614c800903ce329a3bbc78b00fe1ddc3bc898f0bb2176c3268a83873e1fa253ec7bf10731f0c1b88ab68fd31c2c3ea46518ca22702064c5091b2603223c7c687082e277a1ecc31107b11e36139820c8f172ce403f46518fc6) (ReplayFast.packedGroup 6 0x41e483690a29a6b088c00586051a69428e2d490a2a13f0a34857507996fa2d7c00884df13ed41b658b812486cf2e4400490d88657123483c8402824b028c09284fd06ce427c0b8906d216a0caa868cfe9057d42d684f85cf02e2028c2468ef1024a134c27e8533178609a48548ef51e41427e836869501461234092907989a63b7c1fe801113ed41b6051812506ce416e2d4903c9dbb01ec1d14367814604942d4848d07ae197c1b381710baa42a476e8391001a40a634a83fc9dbb17543e8817116c243446d9cb911aeb003400580091b650d9e09284d301460d9c00889fd878e27da1b3c12509a6028c790848d07fa112c1b38d7513f93b5e63781389d5b26bc2a289949aeb1c2477a4b619f5e26dc3b489ca93fb110465b800913ef04842cd444180f205a465b859a86cf09a43e9412596960492195c5e500f629fc1d14125814612345be8b5f08061a5481e80110242137c2cd81710baa0e440064121829205a409c40a381460494090861d06563ab41b28367065e018424086bc86570484220905885730d841614121824a0cac26981210f8a0d941b383311dae0182090c441065604946ba81210146428c83c85bf09a60de476f89fd0b321bbc25482b9067a2e443cf86bd0bfa19343be87ce88830e2409241219aea0cac83c84d3024a028c090807b04d20e6c1ca89f713fa3b7c226844116c2141c7098a690bc935d6195907909a6049405181211c16284c5bc859100e601d41988edf0f8a2e4434a90291d3d294637e86b886570494051812116fa416c5eb832b13ee27f43e882b909520034528906d0d7a0cbc3e24a5187fe01d442c8695213d27f635b86bb0eb20cf42cc49f784d22794039432b8b22165c3ac833d0d7904963df89f720b227f483c80a313ee187483381210c4e0fc41fc812511661f4435c90a9045e08e439a412589a6419c1bc8b790b2235d4092813908d6205402d81471a161f1435c88590f4a1bf41d18a5106563aa24fec0a313ee187483381211dba05c4459800d13f940fe26c90b49dbb028c4fb861d0242382c4fec68b13f935d62708d75001136160b4807109c216524fecf6d13fa0fea4fbc7bf21c604840518d8520f2134c87289f70022002479384a920aa40fc76e49f7a1c604840518d8520f227dc26990d7089a0fa485a8da8a1af3b7c2cc813900ba016c5d48dac93ef438c09080a31b0a41e426989f7172204840518d8520f2438c26989f7001a002440f8d6721ca1f4476e844d205221d434d8799103a0bb46ab831b1d5140a600690d69dbb3b7481483fca1cb134c2c885951dbe415481f50e38242028c6c2907909a601ec134821f13ca3b74039844d0882141c82a809516f229a41c885e4a1c31d9c3b189289b0b2df482d821f1b0a42742c888b309522f94814c05f1a2d36165be8d85001a1664200875913fb017c6d6421f84d2087c68b40a38f7e27f434490290145437e50990c50b212f5e2708bd681471efc0514c719fd20a4c6384a51851a0c0c52882bca1bb43744c28773126143763b6876b1241435629b852f0ada1f9a867c2c520aa16627c1c9591f06240a839c07f20e62732051c9fd0d12028a835c441208d3db624083c707f5028e81e89fd02423db426983f9185e433c82a838f13fa189c30e812120d61d7c2ea87d1014642a414f8fe91d360b127b6c391071e433c30e8f6d21a92e0649d8b811211436e7f482c29edb372425e84df09c242747b6885910d2205443e828b0ed6436433b8ceb0c99436674f90d78fc63c3286ad0cf07ae41ac2ea85d1001a00245c88f0d202221f47cec53b0b4a3e72869c7650ec22612868c25b0e69433e03c8cb720b543364e7877d138141ae3af85950b22028c86249fd824227f4269907920d630bc09b833106761f148628591070a0e24866908da11a36a2866c5cf0e8e00345c890cb8fbe21e2864c917218f073479150c5996e0f1c03a506b8f7e41aa861c28d058142ee7c690ba97c72f8c48e4c83990624aa85cc9491262265485bc8c711f542ce4a582f3126542be1818d18a0d741ac4fe9079216642bc1d150b3a0d637244fe907906f20f5c32f90b30b7e42dc28090b90bca12a424d8e9b207a1a5c33e8d1b0e6a09f41d38d992066271c4e789c121831bc43e750bf9376258447e8919217b0bec6ab50bb93721dc449850b98aca40f285bca7f207942d62e7800d00123602859c4d3207a1a5476f8590a1630f1421350af84b609a403d90aaa15b271c37889c0a15742a439a506b93fa04841eb865f185e05a483585d5072200340048b9110d2207c36187691b6142a622590a7890e12ea835c9fd185e05a482a84d30b2212041e3906a93fb1efc4fe50a5837a093283ecd811b5141c62a7898a93fb04844fe907120fa2df434a83ff09be0f242cc90a186761d7a84cc7df213225ea83ed07d2079427e3ee8e9ea0fb3fec5be905b07ae197c84f800d00122e446d9c869103e1b0c6d9507193fa2df409090870b3204dc19d908d00e527f6090907d0f7e27f2818c28d166d27f65be905b13fa197c81890a120e2428e34a903ca1432df42cc859709be13642708da8a0632df484f83d71b0a40c284fc5d50b22427626f84e100e940c681885990b2e003400483dd17221d643e88869103e19745484d85801a00246c28400a137426c5068984a13742644af89951262)))) (q (q (ReplayFast.packedGroup 6 0x28c33e80a32292134c838914d0d2a40a476f805d00be12348ae85650b22166475b8db90bca003c637807b0dfe456a819d03322a536be03d8daea2bf23ec512c28b1449457626991070a0d456e11786baa2b3079c171515786fa3cc28aad11f1f01454e87d90b8a2a3134c8838c2f196e01e482a4a2585ea28928a7c351116d453604f80a3229241c4269869520521f5c76f805d1ba61f542eb85d50e163b5a8a5c28d0612430c3af818d1a3145260519071228f1a541ff5129897e14ec5df50718d12028a712ce2512ca41c44bb50eba1d625fa88dd129132943ae88d89c0a15f0b0c15e8321019532d63ae85991d6e32d2051c0a3169e028c33a903d21d60d9c051809f0cbe42bc1fb8f211a7a412c8a386ef0e161bf48a48cdd0fad45268a487e3138226544b98c75138d45264b4898b135231d44d551479dea1f6424d90a89a7b34d469e84a7085145160718bc2a1d71efc87551439382271c37890f8a28327244e18919129607342f88b14a27f1294214409d813a00ca89ec95f12aa16944a7513b82de44ea811d023139944ee0b385969cff39fc4c350eba1d640f244cc46b113100160198035000944e614683050579090e1218376a26f051c65a51358b2a16642ea8cb6a26726a45868968a1d71efc8755131931e287c47a4abf92f6262c4938abf11e143ae87591018bae027c3eb50eba20243aa696c1471a5943ae8758c2f09a6028c30e809f225f1d7c3ea8cb50e4a051c0a183bca25b10346595125926e311c4a150eb813e449427087d70baa1f5438590eaa25725fc4bb897b1bb2258a417c151105d419683290d3139544a64c585a512ed449e1dc83bd064634da426ccb7221e2132892c0a30c3a1a2c7b683fb0b32017465a875ea2470a2c4a348a58bce22946b851218ee20a9a88fc095006544763b1897ca23716944d45119862e0b0288bc6b704c61af288ac2f305fe2392889c995130a24c455f88fa8fb71f6c8878590a22306c415e432d865a30bc8768506a21f128c65b510393761d8c4e640a38146440c8558854a21b26dc3b8892ea2171bf481e5103a20640f2884c533012a3602114c60504521ae2883c59121da1662882cedf0d3a1bec61351038146440637e809f0fa933ce4ca89c1188e25ca5f5ccf317d5078617282e3006607845e150ff86fa24e25d8c2f7176143b60b59054814743b405150fd935a23e42a98982a1f7257c1be89488307048c69581828147028c81e50f992e627045868994a1ef3b7c1fe848d0b21028e04f83d70cbe028c26987d716be1efc3f48db2a1e7069449840a3814643b63df90ab8b522d7a051c0a30896027c1eb865f0fae428e6d9908d8e163d8613b87349b6717542eb8b611b653b5e00481389d4b3fa469d8ab99a6e0ef2196c59121ca01e465b41258c0e1fa400540a3813e2ac476f83fd07fe01742468dd31ec23b5a04fc32d0d12027c19690f3014643dc790850300261a5c1ac81251d4a06f412dc31b057d049605190f71e42027c19690f309be0f248518441078e0f1455c825b04fa13f483580130022049484690aa84b71a5c12d875f1d4a049255cc39b157243b43e9849d001943de19680a3091a43d634a8402a1e70cb4051848d205141ae2698ca520d614ca752c28f1d4940a63449028a157137c2cd833d0662093439690aaa1e3166c850c1490b790cb604f832d2142428e1e483c709be1af483389e5067a166c0b890a2a1432d2c85050ef9ed2285a850c09f065a137c22083c9078e43bc26f90a0a1df40f4876c39b0baa003285bc94105e624a285ac2250d794286850859aa157093483a87250956003255cc39b073a00342ea870909550cb60518ab90b520cb481e506b8b9e2f0a220c1710881411e30e875e9d4b0a6c0de4e63a16e252269ac5d1208d0ae614782b89573028c196907916bd27ee0b68bc293ef285c3e8c3651cc50cb61c4809e824b0ce4196824c813f0494344809e86cf13f4752409fa16a27ec092861d20ce189c051848d0fa20d9c04f8ed509a616ac27e8f210ebe0e3c56983931a6a27da3e8c5850fa21ada2c4d011118e3c7a04fc0a313f60d9c04f85891e4127de14f8cb5157200222c4c9fb024a187437e86b70d7211ac11c90aa86cf137c4fb409f813e27544fd81250c3a419c051859d07ae0d9c27085890d6e1c4c1c9800b20d50d9e833848d07262d3c2de81490b3611ac1b350eb9d3e3c34874c7e3172141ae8088e9f17ca21f204fc9fb024a187483380a309b21d7c4fb906b09fa3c84298816d013e34d401949f7802211b44fb506b96ca3a9483549fb824a1a244fd50e7923224cc45b88fca16b049483ccb4f207927ee0928b4f207a41e44fd81710baa00348549074a0f3049434490790146416c85a5079814642d479089fb0baa42a483c49fd85220a4c6c049fb814627ec00884df13f9438e05884eaa1b3054c0aa82c29dbb01e476e5059860a430a4fdc9fb014642d42d49059024927ee05190b50b560494269861d08821d7c65a859b13f632da86bc95101ae239a85ac125014642be3458b64a0db1d9c3b28920a08b0a348224be58eca305210fc30721850496051812520da05c42c2821f17ca2794851c4a900192f9609280a320da161410f817117ca3c842d4848d07fa112c34a903d20f31f4477a4be5891a2d7c5f2801311660032836c0a30656) (q (ReplayFast.packedGroup 6 0x3c840518b5f1e320a746d4433796960cdc81e85d71a89160e82d812486cf425488e8982866f049404f80a3066e0d9c4fb90aa86cf12341b3903908010d9e2c383670b063c845af8f19053a0f5c32f87db10e92d7e14d8221069121d60398db320f91f6e823829b22b50cde092809f01460d9c2c285830b3a0f5c3ed83370eb60a7435e88751b02089400a8f2110fa27545f243378b0e160c1a49047044a3c845af4125824a137c1e383370b2140ce4af8995129226141458ff89f7732d449844039996100a7cac5cf0ba600326dcc56520d532d64c2891713722b5c47d4c49851e0d5c18d82568807183c81a42578682095c1dc43378f7e3eec19b867d0d2e1a543448125078e0f240e383c509be004c008809f07ae197c8298c491ff6100c65a8f949aeb09dc1de4cb580ba017c0dd8cb5199616fc32f8d7506363324569856d2132346c8a14d7580ba3724665865f1cfa36e453f8d749b733fec2df87930776376c2b6909a9aeb1e6419390330ba6432a624c3c9078a0f1c26f801300220fb434b8689219e312489a85d7225d31266dc86970d120f5c32f8d751392273c4dd8919189224ca6dcc30f1b721662867cfe906363d3401281bb219d35d633e86970d120f5c32f8d750ae615948194d758cfa1a5c34483d70cbe141c3cc83271aea09dc81985d320d5414e2ea85d70faa1c2c0064db99a5a36e27ddc7bf066e19f434b8689024a0f241e384df07ae197c75b81c71f761d7c1479052a1972e342994fbb8baa28bc0064d75905e3eea2a0c53d0a8223a241ec97d1ff2263219bc125078e137c2c88125078e137c00883371aea166475b883ca147258c2ad897aa05f287c4784bb992722ee44754f47877a09dc00643379aea04941e483c709be166419b87c49bab24840d289069aeb04941e384df1d6e40f46a2c5d5001a42a48464d4186c20d0244cc1a5182d0ffe2aa8968866f0cd43af42b7893612a439a41c789be3adc44c91170019049615b81c7024a16442409028824b028c0e382b7013e0cdc6428bd71d6e04942ea85d107fe28bc00543ff87fe0052092c0a3056e071c1eb81250f7e0cdc6428bd719860a6c516865f0d121a5c8294cc390b2432c4364c65a06a26ea574c945132227fc47b43ff8cbe1a2434a867d103e21945748822866f027c05187db038e1a2434a83ff1cea0cda539c33f0d79163e53986bc866f071c34480a30d2a3b7c5eb881f0d2e207433e882307ae049485d8cd110c1071e04f80a3056e071c2c78c650b320cdc35d87bf221531962408fb88b1f089c3e3858f142621d442c87dd193621b22c7c2270b1e2f5c8ad458f8b1e0d1435987d520791f6e42f858f0439112e3ad858f1985089e14d8d40843b0a6c10e41c78f7e40f40e38d45056e028c04f9135026a112c34c8edf1e8e002c385822703aa09d4135444b9a8a319432f869d08961f6c3df83d721451f6e15b809f0fb5351615b80a30c3a046c0e3c2b70146437c6428bd710ea28dc8a9404d838e0132632cc650cea19fc340910498df0a743af4c65856e19d4051867f1dbe197c092868117ae40041eb8861103e21a440e85ef18c9163625284a90cb90ade26982b7228e1a2415bc7bf013e028c15b858d207928e687989168b1b134c200805f00ba13843ae875907ae197c3eb914922b6163451c8db2856f1efc270915b0f7e40f4269868b07f6121c313875d0eb2028c04f91010fae17546ea421d845a0d22092c0a3013e0a3c6378125091a140c79083611a8a0ae2092cc6f09a6028c147809f0cbe087415b8125089a14042b287931dbe0ff487b82c10ebe2f5c75b805f031a06ec4328073103e01d400a8da90d0a1934574c7830faa286e20686ef15d1049610e867d18de134c28380bf1f12028c10e82b7051e027c50d8edf07fa43dc6e98125205e35d46d4502f8b9e10a489d87e70a6535d610e80a318de134c656818d1afd34f67188948824b16fc2698eb70a0e02fc7c4828f1a7a17543af913b024a219443c882310820054438855d081a22c2092c85f0249286e06382b7051e0fcc1b0806106821d7c11082250c0d0ade1479046843b028c57d8c6f09a60a3c04f821d089a140415b8edf07fa2f5c02f8d75143640bc039823117d140be269902e9d4b0a3c1ab8d3a9aeb0a3c34e8d75034e456a6bad1190d390ade31383f9057108760518afb18de134c04f83d70cbe141c06380bf056e3a945b0821d1dbe3adc3409105195a18040398d74a05f0a3c516421d96c20a3c1eb83f306c201841a08c7f0442089410e81351aeb216403a8d749d4b031c14783f906c201841a08c7f04723a9215bcc6f09a6141c05f80a315f6456c0518c6f09a6027c57d8f890a0e031c05f914d205e12041f980430d3a3adc15b8f47207940be1478361205e01828a6c28f0c3a189c1fc8dc506c240be1a0822122b50ade14781a70016089c0ea827506820adc1064c6f81460a3c04f8c6f091a2d7c1b0862718fe436409b902e98df45341ff869501462bec637903c9bab002c0cc8dd504b21cd2637d14d013e028c6378afb17ae456c1478f472202002c1138be8a2b721d48a9c8590fc621e289dcabd061244ec0f041998332002a8a6c6270146027c6378bd70d160fec02e902f851e0d5c81751498dfa3702637c28f09022df41b08627068231fc15c81370b72089411090c48147) (ReplayFast.packedGroup 6 0x41542ce861903864664646892e9c77164471d859aa0f3035c83c51b187220e4c74f5059a096300c4c941ad8dd606b43184e4f836a4162721c4a71c85093623588a08467393c3188233049946be18b81a70589434618b90d0a35b0e441c98b90a31309e41db4ed7930a265461289308def138437b4d338bee40e2114c5f70dfa1b3469991890d7208a477a908d045d050e0af81431dad46ae241859aa353253c6a28acb1271469e4bf8d45177146966598948a0ab2de4415816920a908ce2fd8232a347202c31851a1942e1b9c7b450e59d3e4284515432b865643928cfcced207146764f38946a33705a48c551918cbe1f5c3e983932321466613f84d3062e409479083690362083458382c50222010a8cbc9850a7e26528cac8cd22b622d269ac00b001a207a4fdc5d113f634d287ad19512d531fe2c38c7e93f713648c390f521421f5c38589faa32b26cc4be8c3d1319464e4ac8951129a410462351918dde1c2c326800b00120034808886517da207a5faced7001a2fd269ac4d90ba2461c85087d70e16464479c4bc58a72275469a84d90ba22f1429851918ba205b40b4859b21ea414a8c7c4d31456461c417882b0a0e11342be869d02fa463619183bea317134c2ca90550a15462658b85d5097534ce02e805f1a65071e301846d038d1fc602d87f084d70e4413551878ba21f4a699cd3300c146161c985d70fb11be626f86f8a3070e74837800d001221f28c0c0e1006534ce2328d32a2ff16a426987c30f7e0d8c738848f090a441c41545598abe15644bd517d924e157c471517b942e09e41dc5179826e01d28bbc5710a093a1613283b896eb1174230842e824b134c74280c513ba049479049fd935e157c47d478d8ad61e2c3c683e913f91e363c58e8516ea34ea0eac1d50f1945d60a5814d057d3aae39a8eab0d7545ce5218932a2e31f1c1e0817d15d93a162b88f88824b3a14092516f930e30544cb516d8da2454a8b5c29b068d39560b88e54a2d309841a14c2f9d6620aa5bbc5a916ee21543df8aed18be051c617882aa26744cc4c551678dce0dbc3e351658336295a786c00d1e19458e7dc8385077931be00780ca841b0c5c0d8820c988b3114637515d86f20df48ae8946a2c325541428926a2bb2a541858b2c94ab0a5c52a515b810e020445e840d08712b267dc8ac895230f8454851438da6450a8aac4d30a090d7e1af81b1051e0af25acc19b16b1405e0098603202d454e232885ea29b21f42d28878a293180c2369039055e10028a3c12f0b35450e1af827b044a06c4126507189b204dc14e907115760d242e9822b0011283e302829b141d44ee42f822708ca3ee237bc29d20e1104637b84110c6d3f8e7908fe2a26b00247294ac986860d0409791348df3180c56441cb83961be47da5135844a018231dc02f005a18ea5b4c23b16d1205e1ae87c687cb205c1f2512f81a20b9a88ec415006d442e81582e493bb15c44ee510581be00ca880c28d0c620b042fc85fb22a943de06082c493bb134c4ee50f58a6e111c29850f3923e0bcc49b50f192420bcc49c507985ea0b3240cc5f718611fc626980c720f111e63f8881908f143be0558a58a19f252487d8a2089630bf418088e288f310dc21c84790961432e48182f7126942ae311812481fb0a5407e50a99e422de2135c70b04ee09aa851c2f70f2142862ea8a28a13725cc2068994a133003419d84670b35422625a873499c70a7467150799e42142a838c13714263c641a1859b1e42055424185bc8b0722742c181b8a0d70c645f94e9f80123a7a536c55514d94186005800d001240442a488649eef0a547bb42af8e020aba829c8290a6d3ce60068bc31e7140e623586ff0d6d35d61c28d74a04b141428580c50af931fe78c8f20979701a4406826e96fb017c5e543ffa14615441ff4b4b921a26ac718893e827304e429b47d198fe0d1c13082308b07091c1a241398bf217ec01940a38636346204fc1250cfa028c04f87d70271100626f800d026a166a09ccb4b20790496051809f0fae160c3e88b7d024a123420084df014640e42cd80110b5e414c09c807700f2285c8128a0320b708f43e05025a0c24092829c12521de40e62c187d1024a123420084df01462eea3e8cb510fa13bde77b80608fa31f4483883c709be160c0518125091a43c23e8c0a3013e1f5c3e8503580fe26fc3c289468fa3189c30e85830146049424690790d1e3b547b684df0b36052403087d1214136ce4bd89ab211224fa6a2c907039a24e22c1c0a3013e1f5c2c180a3024a12343448ef1194a40a400886950d2e3b7c2d48f210a0616ac269809f07ae197c2cd8d451b6604e403c80772152409638d8ef49b6740946a0c2b9051e08ec6a04d458b061a2434a8edf09a6028c2cd8125091a2ea48148f21013e279450191170dfe1c9411e800d02be0ef2678c6fd13c9160e04f858301461f5a5c6c037006614d219bc27d1f720932051c125091a0cdc0518584919f235c47845858d1243d2051c337024a123427e85030cfa028c2e9902900222e3446740a3824a0cdc246809f0146414c81440a3824a3c8419b8585091a027c0518daf04fa1a545d482b72152179477a81650e360ef463ac23d0d792f967dc834496bf2efc4da49f78f0631d243ac96f137a30f44c047db99e224843b78928814704942c3809f07e2))) (q (q (ReplayFast.packedGroup 6 0x183e5f591be886b17b41f0866317da10d430786ef18ad473604b8145019528561408755142a0afa867d0cf122d296e4dd891911fa296c4a551cb9292245c79e88fa9f5f252c49b8faf1275304e4d389b1121a26ac609893ea38b12448e251c9a34a1e5a8e2c4890e7146fe7dd91bf238a471e3ef8960a38b1f7c8e0904f1376313c48c51b392f646cc49351c3a09e1f7c5dd51c186a2413a8dfcd15130946f619391bb8af21e526accd59023146e68d28a70a36f19ac4874727934e25a42f68726a36b40b467951b39316309447851a596a201328ccc799023215e28c8c0ed1f0145ee499891915ae23f28b9ca170b5e16b41898a9504f245ec1e0838d02fd45be4ba8e7f18f945965878a1715e9457e17782fb11c9453e1bc8f30a26710ac2555101918e23c287dc379118d42fe5218908a0a3290c4834e9589b216542c8882921a934d613281ee94b706940588a5a97df24cc5ddc987132e2e1e61288fc8bc317ec2f0461f8ade2b4a30dc61f0c3644020cec2910339276688f8d1889930f844ba447b801234d2026c04d1382276458b89c303c31f7c4d441258f561d5a026c9d9024a2c5c34a86970d12197c0268975139e07842698b87132e103423d8933217e383c5e7447b95222f3a0f0c1250d12276458b804d13761a544ba898707c2273c4b08697123226c42d281e112660a141a88ad7189e44a447e82ef132e3a544a541e1824a276458b804d130e273c4d885a50d2a25d42a7868913760f843b48697177645ba026c9d9024a2c5c34b86890d2a197c3be906917de257c42b889b11b225cc4dc89170bda07845c389af132a10342a19051217624c451c82850eae1324265804d11f6383c8d2404d881a00ec17d8a4303f6397c5d9843908f60132828c4d3122e257c5488e0d129243ec8af41e1824a1a245f789b90bda2614092868913721a544b986970cbe078451c8a5683c304943448ffb13b22c5c83486970d2a2eec0f0903283070314190857303052fbe092868917de4142512c37d14492fbe092869513b22fbc5c3877d162e1a5c344865f0fbe24344b48955131610348a7904f22661f7c70790bd11e1453e269877d0cbe2a44899cea10c312e1e2b28b86a25b0a148a750f997d61d5a81cc31b1fd22d661f08a5716b213ba80bd165057939a60c3803497df049434489d9162e1a5c34a8e690fbe24344b4897b12aa2fbc4c58bbb170e413c8b0856d06a2313c17d88f09e0b25444a7894d1f5e2552393c90d131644b449f41e186361a5c344869514fe0a3454885790eb2138426f8b6d0856078423586ff20721c9c25541e1851a40ac0f04b8789b22e1c2984a9186122a4271dc5ed14ad2eee26c831b1b562a445dd88290b3616440a48b7d19da06ec80b8dad006e025c5634bbb89b236ac5dd853721aa1be471d8595223e11945be85bd02aa3662734c1250d124142695c2f515952a466d5828d22961d7c7c08603223d27664ec8d3d15222764092868919961a5432f8d2b139e271c86690ad21f2273c6528405150d34ae54889d9024a1a2466586970d2a197c6db9133123225d46dd9191132e3c148b9830f1a5639a2782c40d179d39a6707828d162a070c5318e691e0946462b28ad31b7645cc48c5133a32e1bc432f81250d2a1a245488ccb23221df43ef9132a32332942028a87232d2a464ec8a911a7b26a44e187df13812a464ec81250d12332c34b86950cbe2a444af89c7130a25cc4d7854f1a7a40b487fcc3d132934f648b89cf1a7a26e44b98985061e39248c88931050a32d2548c1250d1227645488db7a0a226ea548c12513b21a5487f865f13b23c1c1f08db71522465e3ef89aaa32345940274f3d86fa3cf26dbc1250d123fec4ec865f1b6d4506783840321ff25d4810c7df12d1100e7128403137626348108c3c88073fec1f08e61080626444d58faf8b8a2222201cffb0d86100a783c97b1a2b1f7c4c34c83802203c25d8d0ff129d2e1e29788291c752c362878d1b199645045c38b0d120a25bc7188936970f143c68d8a350de210344898cb312892e0e6418932946b25bc378897493f72604378898693b31f5c85087d30e161c7404f89d909a641542d385ab07262fd24ecc1250fa61c2c3eb90a10d121a5432f8393235a27640058009001a219440f88691e0e21f24eccffb199626f45c389c0824b049458b8a2a86571f6459e9185235a002c004800d10f21f8c74f423389a616a468a412596a228ac32f832b13f62ce45c18a3504661a2c7d786510eea3efc5d889d91b1215144d7890d13561b0c5218d8706320492119ca3514560cac59c8b8313f6197c34e90ab13b62cf43ba823320f62ec4328423389a640943f885a71e422bdc13e823297632ec43f1919097632ec44864a3594560cac59c8b8313f601fc32f9065232e24444bf898f146a250a8cbd065232e1f8c4ea890d176224fa8cbc9c1232e25248c8cbb1122d08ce7f481b70465439603f8756a1471f8c4d54dc992be1f8c4aa4b87936625fc5c3896c97070cac51589fb0d321a3403f90a1232128d629f90a286573724515865f137e27142f889fb20960cac48a8b39128e2e0c3778a34970728ac59e918521c9286e177892e865728ac4fd8993209626fc4e5865f0d321a344b889b716c2286c4ae865f0be2264c34c89710d1a26dc3618b83130610343ec91850656) (ReplayFast.packedGroup 6 0x467c3b587a5097e301468d8a710d2e1a5439389e71f5d2c368cf8c0522ca0c6c307817102de059455e83bb077e0dac7f4836918223f2c7fd8b0d1b833c944e74b0d84fe346c3078daf0b7e40bc32f86950e4a1ca458684651b821aec302822ea05f12fc3ce8539205e47ac39387df137610d44ba502fa3ea1f7c817893ea33f30148b291f29d0f2a443ac919e981725ac50f857511e5301630785d70baa2d448fd91e7045233fc6088b911f8e404479b8ffb0f4a301234dc69b0c1d20661408c0b17d51a6e5a88931209e17542eb8cff1d51183640c8a9084532a0c5e182df14c5049609289bf0c1a1a6c2f685f1138a08a44e68b51207508a64db85d719ba1c5413b86cd1d0e08a234dc12512ba260c142904b13261a6c8e387af199a271234dc2850ee6272c3d2905883531a6c3ca41258c1a04948ff81a915d326a4467c9c1239e470a0d4c7510bda17c48f485bf16a248040d491eb119e3f2a0d4cb510b7e0a8457486890352271c8cbd19713912ba671290f4919f2d441508fdd24063a743448ae9119e23ec50f8948a40736dc4dc520196a247ca8f4c5f10bda17542eb91e9209147fe5a78ccd199547f64c88cfd202147a62eb85d50b7e33fc004800d2022002c8f48841103e27fc74e8f36a093412467e91eea3db1cdc410c8210e6147a6004800d001621a48f4881ea327409c4ca41258c1a464c4bf898f12b21dcc25f8285239e270c68d8124a39f17542eb8cff0c99464e30691931a361e0c85085d719fe40428c9cb510b7e473c4a89041129e255489e853b1176239c8f59192a3cf17542eb8cff1acd473e1508b5121ba0a148fe91cf1f960a148f391eca39f47f45a890dd0baa175c67f9011172212fc8e751fd96a2261478391fb8baa175c67f91eea3db47b44e74fcb9f96265a8fcc7df132947de47889ff127d47d647e8a1f129547ce7838984a3df002400691eea3e30024006800b10c947be005887ca3db1eac7fc51eb8d2a453214fc01100260a7a8f4ce1f0451479e3d282850eda300a8c8c27903661bd27fbd1b10fad183630789d5130625748d2899316a21832578c4b915e118364d684bf0ee6272c81e87a506a2169459e84e916720f5c4a38c250f7623e43608ff714ba066c3068633136d3fde17682ef122a09fc6b58e9f236205ec1df432d89a60cb230ec00f1fed186e30e861aa07f174c81f42d3873e0b4a694c7631a511ef63de8d38998f1a2c6634e478d16391a740c36b1d01072e3be81ca94db01fc5364be18ece2f827f3cf6b1fcd40e63c38c02a0671dbc81c4f259e4a40ca196c32d0a09360e03f8d82886b1dbc21a42299a6608a27b3c07f1ecd28563a18a14957f3f7455f4ff78532464230dc5f50c352f2e0428bca84af0e1412b47d1851e1f42169c71905a52a9e3008aa69a531e1469447bd8f7a3fda785c05f1e152b6e2ec8ada9d03016c7404f75861e3dd26b0c28f1ac110463bf841098930e1462441cb8cca072a19bc05f066d350602f8d40a2a3140c8a84d8582e236120ccc29b033137462f88dd097c315845f051e58f0a32ca6f1c0131bc52e7e03f8b9e81671dcc059478d89a21e32106c279041904e63ac81389deb1b9c77a4caf80fe32ba7f3c24b1fcd2fee3008bfa994f198465351e38a8621226e9c4d31ba538663c08e18a39301fc52f515580fe1e420d6c5fb035944de2d49154a0630c0c818507f894a41fa804c291201132ae03d8caa917f17d445f5069866a44da792c7c920d132661478c988a5314a47924845878e21127b5c24b1ed51bd61918b3483a31bd40e88cf89a671b3469951c78ee6300a620c531188214da898d131128545ee0858f80a1cf45ec4dd4c13982626a2829c7391ad612ea6bdc92711c6246c6bd89328c1f2d448e4830f0c1e414c19383250636433e17690631a7a2fac87390cf139d439e5f5904f1e0e439c1a891c6a1cf413c87387df11e222dc4865053a34a1e543e987d721421c2c82951e19ef206d48efc217042609cc0f751dd96260852889cfdd18b13de60d78f788c1f469453891a5150a183a463c1cd14c9183e4638995130a26bc29d90dd0c1e46948ee89cf20d2477c2fb86cd035218ac8a683d72225477e4e090dd138e17c481951dd8fae42848d651c38fbe270a467c5f70d9a18ac1eb81a9229a233a88dc955227a410446bc8bb1239233e467911b2386262a467d04f11ae28343ef88cea3b332c413f84490e71235e4c3893311ae23f28a6c5751c39231e8d2914d118e471e8e38954918f46948a688c713161f7c4cb48c7a34a453478384bf23b2475c46351db84d21c6a463c7df209e24fc478837d118d47664d889330b4a22ec47e91d7864e1e5a8a6c7d7167a1e5c8508393064e003462d90110016002478f914d184a21f20d4c1a91d8f17dc366862b0c5a3db47634c0f85e2303a8eac5f70d9a18ac3168f6d036e06bc6d641a98bee1b34315862d1eda06cc0d48daca3a706bc523480ba22e202c35e51d1829e05ca21ac53d0f0610d28e7c7a50ead394e49588f512da2444156c2fb0559183e30791a50fa61f5c850870b0f2e0bb418d8325235a0e4c62d8009001a359c0058e531aae207a829c4d90ad23ce40b4816d20a6166a5e8c9a717a226aa8dfc8fd2373169445d4c57848e0182307d1b923920bb4192830f064e183c4d789a712aa249c5f6cd571219)) (q (ReplayFast.packedGroup 6 0xe0c53d8dc1052a38cc26c881b10f2295416f800508ce166c2c8812f22e616f4244849104fe1a5c39c41f781ce0c540fb8e32949f09d40ed82148563136434485f70d9a47543af862d0ad20ac452749d1938226e42f689d0823717ec08d4d7da2d20d1a02cc60308da3e54380805887a70f4c1e78bae9af725fc4c089071272258c69ec6f10be219ac3dc4d3385062b5a645c98511f624c44dc8917055a25ca604c1a51c752f9e4c289b912e60f846f64bb78d8624b25d7c4d921aa166a51fc29b1d71206e1898879103628fa4e8c66314ad206e189887913a11f9e26c852f0a62206c20c87e68b1f163c4b1855311d1163e2a7855d11d50abe26c85f71b661b347b682af0b1e166c2cc8f9516c92e1e57b862a9647298c1ee8abc95d325844c38933050a439a564ce3112711f9e3f384718b3611c42ca46079f2a181a4e8c5cf0ba6148c16f89d0879311541e48b88957f25fc4c38a87130128fe2e785d3001640fa43cc295072a2eda40dc4d90a5e14c41e587e70b351fe62b481a888ef20244ba441181ce2c8a0fbc3dd05cd068e3c4812503463dec0fb4403877e0ee40a6817e83ef068c4c5899716a247e20d1c789024a21e40d1828f1afe0d5c0fb838919ea2da41a041f783460c6c3c48125051e0d5c15f80a910f22d447fd81f712fe26a4875853b17f907de5a891f303460c6c3c48125051e0d5c15f8c491afe21e40fb89a7136217b4208840313560d1c37891cd197647ac4b4441190f2269c3c48125097e068c6bf8c8b19de0e040dd8b451c4a25a402f903283ef068c3c4812510f207da201cd7d16d107de29d831b051e0d5c15f80a916a23fec1c08be7137207dc4b943818d2a29c20fbc5ed0cc6405a0d1c789024a068c1c48ae919fe42843eb8c0b0c9a16fc6048f0d111239b48f891eb1b6d068e5a88d3d03462d4443c8789024a07dc1c0880f12fa260448389871a8a19945ed43819a363fec25f8381124e210c46289a7136226ac4d78c13127e1bc46588283197614e44b491eb147e2afc478847705e2035c50f8c0f1e62206c12a851906a61fe21c0cf750b4a409c3ef89331b7620244ba91eb170d07de0d188790f1204941c1830f1b82070c03e81f7101e25f44c08987168a2f6a0fbc1a300fa2d4443c81f7134e26bc201896883ef1e24092829507060c3c17280d116a22a1429d84bf0d2a3cac20689730fbe25d20d1cb511a7a2b2468d88790f1204940d1880f124225f4483893905de0a0c0fb91eb234d07de49c85ed218e258a0d1cac91a3621e45a88baf124e221c4d389b1135e24fc2f6828319de243475081a50cca0bbc0e581a303ee0b24208838117952ebe25f8ac91a3621e45a8853b1eea16948138baf0b8a24cc8b788bb23d623f25d7c8890bda14ec25f8b511ff62ebc8f586951af647d43cf879718a234ca5d7cfaf123e25d43cf8baea04f14ec4a089bb0b8a39b447991eb21e93dd629d84bf205a409c8f591b495931e24092829507062b243689153061e0b946e08f85150a29fc43a81eb0d2a01cc06f85789a6716947ba4b4f87121ef63de8a3696972b0c068808e90f3304443c4b1588d642742cc48798f120494344887907122ba467f879721421f5c60583270b7e30247868e6d1e3d21e65a78789024a21e469291f31d3a3f1c3448b151352249c4d8890d1d4224fc1778a651696035c33588f1229a25a258ace9d21ba34cc8e190dd1d3a34cc7e38689205e413c3ef89c9123217c417781cd14ca035c47e914d12ea19ac58a5049864e15e2817ce9d1f971f7c4a54d33897e1e847e389c11262271c4a4828319a921e63448b4f0bee34cc6d986cd07ae0abc3168fcb1d8e227479283eb1f72338c82488791f3a47bc817887c90f33c348178878a0932e4442c902f870e44ea7e5c68904fe476471a87389ef728bc8508c0b2021322e1478605045a3dec64586ff001604d41a3916d06c13e661cb80e915793dee380822b19153dde1bc82ce9e4b1b84691431f863e34c2782c05b036e2922765c28f06c23dec15f81b701820182604c2df001a2f0c79b8f7718113a1e78c82309b830a541714db7945e42846058f1e93ef25a44fb89aa9b671a241144c0b8bae0e743eb4ae9945e428457491ef0bae1f5a4e8c29513a130162368400973b11b435f4ae98736460a467d1a1146d21d63018f988807198c20147e98d223c523d2c7a50f56273a092c12514560494393474d839a41e2393c727214233748d887e88e4f1f5c85091b08d3746744ae42298bee3b2a092c1250c1e1a6c8ff8ae9024a1c9c34d91ff0bd6183c2f685f1045221d44dc89c706361d3243ac1250d361c9c11485ed182236da3a6c6cd1a661a2431585e523aa0fd40b88fe9004908a62f885ed0ea61d4439f874d0c1e17542eb904915a6183c2ea85d706361e5c11491fd0a7216fc467868f10ea36cc67e8f0c90eb2e6c43a8cfd23e1233e29c8941134e2e6c60547278d3647fc307892b124e24c42f8892d209a17542eb8c5b173a3aa234dc60f0d3626a44959165119d1a6e393869a961b1a3c5384727980a183c39389611e0a2c3434a8a8512692c364b08951129e255429d90410b7e3c148f58a1f11cd1c9e60291650c1e16fc8cf8b0d0bca1c9c74e8a8514fe3e1432f86950a7215e47408e87228243fc4b94727980a45947e59165180a30447fd8dc11822) (ReplayFast.packedGroup 6 0xe3c1878dfc90c32a1453888711d062182067c67d019d2ee620691e510e12d162eb8f5c8e231c447aa4b23884e296a520ca471c6e06e402f83fa946b28d41e58a5a919f400c68c481b87c236c2097c059181601640d1867d145e4284067c7031ebd01660d1812f00b217fc30085fd019e04d40b88642819f068c33e8a85034619f402c86010eb204bc6778a710f2e1e54193881b119e173c29180ce919f17946d7857903d23d8a40dc5f50c0217fc3ac881b1b5120765198bd680b304bc2df81a30cfa233c02c85d3150a1e5c193881d14822c8c4c24a419e0e1f7c8fb898a8c8701dc038829d157d1486824879680b3068c097867d16fa179429084d900b11486520800a80b3068c33e812f16fa296c2f285210f3a0c3c53c841d00b2108c1588a71168a190c40d4865847208c2321c64310c92df625284a90ca92d162f2901314b52afe74383488def097412c86568c87097c13186568b7b0f844b28c2511d115062a08c1488bb2ee44bb4401844a1b4c35c412f8346233c09787590c0217f420081371426190c2cd8b7d00f611742de4643826e2afc509412f834619f409786f7001e004c14d8a41168a01e43828b21136a190c32a81d903ca061c0c78625008a03e46bf8737075e0eac1d3879d068e35642bc4be78ca61cca5d7c985135e14ec4ca46f7834619f437b8b450e0a28d432a859b084245e25a2c12f034619f41c382b08b7b16f4118815519c52afe8d58c9c8def137c27088a48563296c1ee8a3d0cad04be0d1867d119e1bdc15884d9157e2c84800812e8563233c37b81a30cfa10041588705136a1954210849900ea354c39b83b10f2d2a761f08964880317fc3008cc28563233c37b81a30cfa04bc14d8a41001604d41a18a850f2e0c9c1d98d90825f233c37b81a30cfa04bc45284df05622df42008a5b001a105c13b870723d9229601a80370cb10ac62c88595026a296c1e58036825f1bdc15888a50df633b42f38d71025e421c54e4b23a05a464a57cc00d00160aba55fc5ff0c020aba55dc92905062502468c98712ea234449948a58dee0ac47a4800d001600dc136c26d11492a4620b8de2950f22ec4764a5b8cb22c4c32a4a358946127c32a49b58cae129c32c48d19376246415688fc90db28d44b648698a7a2efa432c29d15f1213e5a2896b236e26ca423c98722de26ea420c249037d208e0098e36903b261c4cb894b13fe23f237cd1ef202247c461e864c8c1f052c1e046079ca626ca2c2c043042d11de1418c0e880718bc124862a85630ac409a86f7043a01c2158c07700f230120d1c1a3000a1744650860e80b30c94658827f0d2e15b48f6804323b900160d18b0500b2068c0028b5119de392415884030c0e3c1c2c289c3137636ec23b45858fbe25544d4893f11e23cf448644038562068c7248cef000a183c2e985cf061e29fc542861d07a6148c32f8f9523e2002c8f791350c9a11ec5918c0910c10ac60d18e4919de2d440028e9d0d123044867879680b3068c5828ccd0346001430785d30b9e136402c82b119de3924201831b1b5629c45698521100220743ad829300e611b437c9117091e161240ec8751a321c0413b8073017633b46ed8eab04c20efa400cd671e6e1d1c89a8f1f1e7a1932303c9c1139e472c4af440397d63eec8278f07103a23c44868ad7134d0ac600281a319de0ac43448ec680b3068c002860f0ba6173c26c830f1d3a33bc7248a9107a6359c754828500b10f4e13b838b080501668f791351e3e3aa456b847a800b068c582805907a6068c26c8801000a0a3c1ab831b18921d7c6cd8606800b00140d18cef16a20164724880117ce304c40ed04f1e0e1f7c4a5828321cd20060d1800519de01641e98e490ba6173c26c811b0d1230443cb87950a46033c4008f950bf20e1413b8e371c6a1cdc1f7826322c634dc5f240cf853a04dc00480a71afa0544067480190da219440e8869104634f44384467909e224c4688800883f211c44588c910010f4e5a881a3000a3a545be805919de13647248467188a0f4c009829b0ebe06340cb8d7f083e0e1c1c280f11e72310429b84990b36101451e812f0b7a1244397865f157e21044d98911128624ac69988f49083420454389b5125a244c604896e883f2f9c831834106923ee47b590d5091210a4253872f0cbe107c4bf89fb1a8a3b1220fcc131ff6413c3ef8a5a87a7392426c82af07a61d7c20f8387070a426220fc4d9055e100441280f1188214dc2cd841f20d23d1a233c1a31c923a5426c86890f2e2aec1d58387070a471479c85bd167e451a157c037006614da02cc1a3160a2d446778005034613641578ffb08ce01644208bae903741f42b6881a975f28fc724887d103a219440f882310360f846bf819b1d4521062e985cf20e20e14004481b90fa207440f8871108234cc43044678346136440d8a3f08cd206e26c881a88cf068c23384650da22ebc8a48036855f0abc0d14467834613642338e949b8324c44a482831262252447d8db785e2014255dc1a309b2046c5be86f7080203c462085370b3600dc09783d3078a16f4248862a880301e403b813500e21004118848317c9206e8388137070e0e1455d8f3888cf16f4097859b188211b401940058706001414a830f034638cc6e084d90d56064c0f5825904be0d2469b83be800b068c1878ac301de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18662028618968b03740bd8d54966b17ac30a4af986363792547c0c7064215cc78e812290571d44863425d951218ac03d825d10561cba544c62b1ad61ce4415c4491c691c9e26089a48db317dc36c8631036e06bc6d685e7890601822ebc2831b0517562fa867b14b513264c384c9137517464158982886b19ec78a426187321f5a092cdc11309005600a8125086a068c7a2870d0bfa1f4c13085e6886b174409284350baa2c5a2e8ccfd024910d66668125824a13642e887d30fae09a45448af90712390a092c015024a068c5dc8f3f168a033a092cb51024a33dc54190a11b7104965a88e3b0e4e00548328bc519fe17542eb91a5024a1dd43288e87166a381c3f184351bb62a3c75a8916886b10d4653897305da0bdc17c8917196e23ea59ac7750ca225ec4d789ab166a376c547890d1d6b0bdc750c66922a92cd63308435194e305c4b482ed05ee0be40cd890d11e209fc59a4e878ca21dd46e48e3b20ca3a1c7504eab82f64632750c97b135e249c1a882f322aa19a43f88a5d08ee24340cd88f104fe1bd22ebcca10bab17542eb4e958be21102743ce070fc612fc71189c69d07197c8aa4e3b9f7e264a703c9830fc62612393cf3f17722a642ebc7270bae341267bc5d719ed381629c8e071c4937b625f83769bc743648574471826a11c2371c6e30e6535de2fa86750ca915662ac88eb0aa223c2428c0e510a12a2626c816d02d235dc5444af980122be266ec18f03d132de13f8c9396321bd4624c18703dd2a3e13f8317151e3de40f74c0792760bcc4914bf5816e393a5bac6011a3108ee11d8230947706d418e82bc93df077c3bd49dd805e00ac51d887e905725c41f089b68f5f25ec4f789a68b8f17d464941b3949206cc03040db8b8e036a1bbc7af1c09099633b85f514b5098600a81a30bfa1c542eb85d50ba2099413082b107c61afc3418c0684970ee41df8fb91fd2092c0a683768fe326a433389688fcf081c4b6866d1365165650f88f888830a2c3c3875686573e448ce415f880a389a0a1c687189104868588e36813f26a44bd909712d1005604f86fd024200543e9412199fa027e04f84d30882050c59e8ca102be0fa41f98cb71fd216442cd85ab1e4209f46f1812082bf050c6508b39167a110404f84d30fe2277419587e70e061c246f691a513ba1fc4269918b0b22165482a815f16e900562eb85d516ee005466e4441813e134c41583f302862cf46508cb70b2216ac790827d1bc611045fa4de3813e3a0c59d4cb7813e0fcc1fb8b77196e3a0c71d482b89a620ac2d585a702862cf4650832b0e12378a6edc9a70fc626e2195cca116ee005459e832b1bb63a0e5dc91a482270ef408983b89b733414393482b813e20ac0a1cb77002a17542eb872702861c2c68241438bae17545bb80150e4e1f541c88d04824336e40a18121077939d641283bc96eb2dd47f48ef696eb12e42428b750e72114c13f80409ca70904399444188821f5a71dd10f196e12dc59d872f04fa1bb26f6c5a71bc73d745fa4ddb813e134c8c2918b0b563c842d3827d16762fd26dcc13317e935de6bb859a8fcf027c2b187e69b5f15c47814da98e0619fc32d4d9b95ee39926c8c6931fa931e688a8c7911c5100e33c85f5080535de24f83cb08e135661918d769057134c8bb882a98e306bc7b84c2f832e1d7a605c9c70bde26e25ecc41707a9090e343820e813f027c1218b16967f0bbc4a3484d92e6265457389b89057134c6178594892f262c65d89a68487027c00a85d50bae37fc66e8cfd013d08ce3a08c46813f3564269809f0466461c3eb8269105508ce00a8727013e08cc00a8b3d20ba356426986511942469412185ab1e42169c426827d06d2414c57b824916c2081c63884970e1234141c983b905da4552121cd59013e469400a8b39167a134c2c882430b29213604f823316721dd46508d59234a19442d58f210b4e09f48298af7109a1f8c4d38d29124d213659c8775126234a44dc482ba1420e4c79c44978e6e47b48c2849717b11a7613d81b1042d090e772824322a232dc4268b3f0a0e0eac13f83af0afa011408c424389a6027c2ca8015204a466c5bb84d30b2a1f643848143231620ac282812b1d66045c12142078cc2199c4b5409f9ab200542ea85d716ee027c2d58f210b4e12ec66e827d1b220e448468f6b15ee08fc1dc869d040e09aa196c0c50589027e5bb85d70baa005466e80151b3617542e88d590e16364413b839118160cb404f8af7105e20aa196c4d30d3a463c196857d06460efc1dc811504963f942854d9b96ee175c2ea8015145e33726c8c70b04ee47b26b8c27b042e09243994623863a3b3a121c3bb04860efa099c13308e1027e311809e9ab3356454c4d678e321f4a6accb77002a17542eb8f3f19b934f624287c48bcf17542eb85e699bb3374682d0e91e192f7e0bd8bde99c727144db86c31395330e336866f120932760ee877a9893077432d4c418d0a1e5a61ec5ed23c9304e2f690c6981f02e428446219dbe1aec76f86210d7d302e8f684d30e6a027c25d850b08fe441a604ce75226d301626985a922fe1f0c73a8eb50a1506a62b781a89773175456f4a758d1e29d2430d0c7081a1d446824015968a38348508fdb19fe33bc00591351786003400491f11e3e00dc6dc8015019e19344308689103e2f5c2f68bb897af) (q (ReplayFast.packedGroup 6 0x2ef64c584bf12f52ee64e78ffb099239825c7ce7f002a0aba5c4c3e117fd2b760f4865a855f2b74157897696bb377c4a442cf9596435c1674b599b76273a5a2c99b13461b0c4cf4b2792e60f844dc40cb8196054c3e34b258bde2bf61f086711a392b761578d2e95471bdc5ae4a2b9aee1c141324a078cfa29c20edc1db1d1d17562ea8e128a6b159404a85350bbd22b63d387a9133d179688880608bbf15942688efd149514d62b284d10a6a175603c816f15fa329229ace1301e2141c00885b107f902562688509019202540088a4b227e14ca259c0d70f0e151c64f448b8ae6135c607444d8ae61e62223d1e3134909ce0db8060841b077c53741ef8dbe39920eecbc1134626bc2cf898483ab163c4b4855711e106c6179866d1ecd04663b78b58822b254449a891d1a96239a089c16f0a5504160308ab71a45037601f832303ba09fc6c686f505be05ec06e82470781037601f803504fe0c8c6c686f503b203740bd80611d560f040b681510231037602e805f097206fc1fa8af717ce114a01ac323007e03742ef81050d0e07745de811300c209fc6c686f5022a0b7c0bd8119016e00d420b8e68822b12e46e087051d0d044e0828687115904162ef81130ae20c8c01f81d506da07bc226844704e620d403080b7022a06c41068105168a44e469a427386da0c8c1398b37235e0a4c24a8413090634f2139c0b7020a125408a836d064609cc15e875b0eba37e2209c75b0eba0f52139c20b078107be0ea85df022615c4191803f03de09e41398061082602dc082849509160f9c61c8453079a1d7c14682b523bd104e1b680dd064600fc59b8d55235e0a4c0bd8413092907be0ea836d064600fc10a81ef20623a1424e41ef8bbe1bd40d88061034e0c8c01f821503aa0db408980b7022a39a467b81ef0825122e1b6848909161f12209c3e7001a104c25941d5822615d406e81d5088e110c13f903d15d6336424e41ef840214d40f741d58226179408a85df0baa075403d869904fe127437a82bb17a917962ef85d503aa01ec06e83231aaa1a6413f849d15460a341d482be8bbf037419180c102fa35522eac0dd007e0c8c0bd811900ee1a6413f86f5093a0aec29ac38d17bd12761918c9283ab0c8c01f81d5016e002441a82730d32085458984b91d69075634c803f0646075401ac323007e1a740308323007e09fc25c8b1908a60f9c01a411381ba0c8c01f811f093a356405b817b0bbe17940ea85350226281c08985e501ba35640bd803f0646047c06286870baa07740068b88940f1a6478d8455090e1a7403041138d3203746ac803f0646047c05b85e502f6075401b8417001a0b4413991df042a0aec1ee81128a6b14d420a8b8c915b06c413c86f48bcb037401f8323023e02dc34c8323007e09fc25b82150dea115c0c384130069177e01f85df0d3237a22efc0dd1ab205ec01f8323023e02dc29581d5223a00fc19180dd1ab205ec0ea852b0bbe17920eac1a703aa002a2f2c03f0646037408f80b7018a22b401a8a6f00da1a648f08b888bbf14ac26d85328a57177c00a85e489e31f0424885b6893b0c8c060817d1a85037634c80dc8793005451543af855e381c27642af898212fc4c44105834e0a441b6900481bb03745938323007e041403c80e501c605ec8f08a07055e004c5c742af820a2c9c191817b1a8600fc06e80e323be05b415d83ba820b03745938323007e04146a18ccd09e20abc5e184191bd2104c2538cb7001e0a4c06f8b3703de08541d787d920790abe5938ccd01ba0c8c01f82730dea08540d381db1772038420a852b0a5a0aba082c0dd164e0c8c01f80c5016e0304082849d223e0f2422a8413082a2f0c52780f8893b004c0d38f79164a002c65b841917110f2688f83e71fd2018413c8db881bb2c9c191803f0d0e2ef40ee80dd1786106c666845708aa031405b911f093a0fac1e48ae515ba03e206ec687064600fc5de8b2701ba05b40bd80711a86105c060845708aa121c5a2cfe923120182593c323007e2c9c3438bbd1d8e01e475c8fe9168a3b12763c03f06462c9c34381dd021604345e1841b1d8e3fa476f82c5040219643ad90d09dbf3fa41e04ec7964e1a1c01f8b451b8107760ee827304293b1606e8071082e12e42294eb982162c9c3438323007e2ef408682c519ee2f0c06e816d00e2401c1db8417040219626e0c41b096712cc2294b4582162c9c6e08687064600fc5de810d07ce00cc1498b4501be0afc343835704fe08540ee83a3077d3ad62298e87891e1cca593cb271b830c8c086869904fe2cec58c8b0907260f72593c323021615d459382c517ef0db481e4b27864615d4085856b17ee2c9c81e8fe9166e40c414980f902da2f7c1058dc097ef1d6c7214b278aea40f40d38e87006615ac0858323007e0db459b90310eba03e40b68bdf04162c9c5fb4e87821615d419182931c872cdc81e4e079782167c4d14dc1834e0434191803f1fd209fc6dcccf7042a0edc17081ee99ef01ec03b8273042a0f741db4ccd864600fc6a1845708aa05f424388359fd220d40304b27864600fc66680e1083210540728033164e2f0a666c323007e09fc10a86f5030e33345dc8b6d01be076c5e18413196d2ee60f7807b00ee2ee2666c293051a07bc03b80f8996f00cc07c81a703ae084a5e2c0151f852ee6217801101f1) (ReplayFast.packedGroup 6 0x2abc3408279194609fc796829305221d6c452875d062e3fa441a8061018a1a740218bd90ca628d2039c07500e6001a329c3c102c6092a13ccae7056a0a443ae80c7018a02fc2fe8317114a1c44329806104f2085c021841717b21a9c32a4711891e0fa403080431651194e2fe87110eba12146e683d517b2194c021821295cf17f43408b470e223bb45734b8d862e0afc8688f6b091e142a5a3c75d09ae135488c81a711492b9e86886fb1b9904ae0958598959f154c81e4ac59f720e1c1de45538df61a043678f86842b1a5c2b98f850086312410a40059c92270c28788fd000a261c5a38e451fb632c456986890a6a24644998095137642ec1eb8cd0800b26c42728553000a2694260859f105a24cc5828c1112ea31f44dd47078e0e1c1400345cb8b96268a05ac5fd0e0a310c53584a10b1a3f8405a4a9b8bfa3bfa534c8ed121225944bb82ad131929062ec85db083a050c0034a2b860e38ca42cc7031d1520de3458cc4903f061c0f448158cda4552400c8370d7d188e18e803f0d2606d43118f7923c22d4c14983eb11491f46015802d14ca21ba3a3c32315891936058883e8b7317dc36a85618f7e18ac27dc48d1635138e1d08006892b341c27d8fc085bf123c282426d87c223a202cc309057d00362828507091e16e2005c3630f8600340058015006f16a402c400d86c61f043e1849100120a3c007800d142201846b080971e15003602d815300ad002e1b187c10f861244004828f09c608fc68380611bc6054c0c4805680130a3c1b187c10f8629dc55b86eb029243640d787d0800f09b43a3800b001a002401b88710c9a0b7c4008007226a033474f85611b521c0c8f88d770ce6207c3b1915484db001c89a80cd1d3e1584005800d00121f7442c8815092a3aa417e826d187a207a136c8710c9a17d4005800d001200dc33a826c918719bc44c4871800e44d40668e9f0cd21584006800b001220544388859092a3aa417e915490e321c43a380cd0fba3a7a400c007226a033474f8bc3001a002c16f8009100121f636a85f71d9121c60039135019a3a7c33485611786003400582df001220548aa880185da0bdc2c48870806319ec40040079e1a033474f80070fc21d1a003cf0d019a3a7c005800d001200c416f80151186001c32f827f042a0c5c1918ea91e3e20b443e8aaf1a09233e26088ba800f2f0c16f80071e6e20540668e9f0ac20034005800922aa0bcc75484951a0920560668e9f001a002c00487610ece216424a8ea8900317d432c4589871e0ba2067c5c1143d0336005800d0012033400a88c30b1229c475480cf202239141e8887d172213042d18e491aaa3c7a067c0cd002a230c5678f370016003400480cf23e23f6c8f58f0d10fa3c7c37cc5c11cd9033e0668589159e3cdc067864d05be00340058009006211ec89a886123ae3c7a2c4c2df001a002c004803108f644d45678f37019a033c32681cd0f0a197c34a868923e2207c2c48ae720211626066800d00160024344881f0d2a47c400a88c30ac20f445208b9110fa3fec26085a31835033616f800d00160024018847b226a2b3c79b80cd1d520c6c5e385890d2a1a248f8881f0df240446308a411002326446746f98c9a197c0e687470f022b9a2c4c2df001a002c004803108f603345388ea888f71a5c54d40cd8e8e1584005800d001200dc2c48a6900b2230c40a80cd2022172c5c6847b14561be25c6d1f100160034004887d09821dcc2b083e117563c3209cc67d16a9033640a91f100160034004874714d221f42c48059226a0a840188bc30272207c1568f1f064e15b40664139801600340048037027120562c4874714d20164461800b001a002443e91eb1e1a178c78f859f184a40442b48b8c8b132b3c79b874700160034004881506fa36045208e0d0b113606005800d001221f440a8acf1e6e44d41778283006e3604515867d103e1e5c0d2832700a23c7a6c0cacf1e6e1d1c1be913505de0a0c3c08d8a959f2f0c006800b05be00245318ea91d3a207c5428cef0cbe1a5433e913523e219340d285ed159e295c43e4acf97860b7c18782e9071e1d1c534c009001a002c5678f0d0fbe2e42520c56514d104e63448a410bc604e26aac8bb1e192aae2e088888ac3355478f80090016003429c8561155629a480891eb1b0247c26c5ca210c993556004800b001a14e45558a691aa936062a18f0c9aab3c342a390109557002c0068009155621f2273c4e705512aae2b08aab1e1a154c1938f1e955714e43cc856094d313446c045619d3e002c0068009006e2f0c53491f120c215542b0887d15563c7a534ce9f00160034004803717863c346c5855114d221f269ec509091a33a2624cc49042d34be4c385a5139d2a8e1468ece90432a8c37b87071041348e2cf8b42985717d46158e148d4339cc74580e52039116e22d86f30d4131d67b581550c0618c424683c718ea018268ec4d507e2142c7b58630987b19bc8aa435f862e0d7a3cec573064e39248f58fb70f3a32c44cb897513861a2448c840d187a26ea67bc015127a267c66cc6fd13d52306460801511b9234e3d188d2999b17142e088d39296005449e42039c2a108c75785f50cee234c0c38203148132de02d85ba99271dfc28d4c3986122f1a607c4b313292ffe2ff83c51e652f9e4bd87af03aa13a25efc3e11f39))) (q (ReplayFast.packedGroup 6 0x1dc1e94adb8d163c923edcb9305da303c4708de105f20a3448687db0fc2246459c8cff071e2b6a607cb93181e243263ac27707220efa607c7e3122e30061b687c118523a045764b9385da23fc6f982ff11c224343ed87e101ce24642c48b3919fe1dda571c9130d86243a564c2750fa92a2613b8d9c8fb724343f0891916720e3c54189eb0e061c240898dfc84db09b4475476f863a43da278c4f10f8512064918df70b8a005449943ad89020eb23b2c0130bf6474a065c2bb01951cf60b8852a84171cf4105876f0fb63fec3b289b719ea29c4527c31b10fb0db43e0860f86da2bb437387290c1e366239ec73d10f928d625988fa936b303c47d487d84161dac86e87651822272a39ecc290e791fa63df8e2b0f811cf610587730eca24bc34486df0f7e1f0454a836f091a12245d6862b1e6a1cee2fd81b88db317d45c943fb85220a4c038436781820c1c15f400380121b546708a770006055436c40bb817601c212ec43d1e2d082e105878906ce41b461490d28417260c105825d140e437212ec983041619f456c8bc719de29c454287db0bea1b7c315862d1512097413e83b1103e06e43e386590026123421f83fa8e1f070c41146dd946a25e2105c20b130505de17d810101fe05dc8774275895214aa105c27515a609d438786dd12fe351449c820b120e1d0c39d87db12421a241778e1d08b91c3e56a80530fb5082e13a86dd120e25fc10589810f321e5432f86891ff61f6c1e883091592261a13ac27512f6068c4bc887d0fd20f444c385c30dba241c387896312fe19ac105898117b6070c10589fb130e1cec39e87cf06f23ecc74e87da90fb09d436e890712fe1c3c4b1866b0416260449c8e31130e0f4486e8c111ff509d60d1897912ee25fc387827512c51fa686e8ffb0d1236d2387c6dd12fe15d42b48695150a23ac3f489068dbb349467a87da8c4b37bc3e74275a3c625ea105c20b21ba09d47f486248daf09cc15e462584163fec4c2827512f61b346d9862507f633c468a46258416437413a8ffb0c4a06dc03085f7035e1b346d986dd0dae281c4bf81b507d601c405d82bf05da0c246a28b050e1d1fa66a2893905ea1c3e3a1873b08b91b7614782931b5a0f1c03846d786423fba348c2f5190118961058ffb084f17dc3668e20841709d41d687db1ce23384508842704ea0eb43ed8ce11ce228440a781530f821b7418d8d990782082c600442782a60c6c16243ad8bee1b5453b87bf02aa01841238c751da909d61d682750fb6109c240c6db0f7e1116519848d10f9109e34885b884eb09d41d6cffb0dae17dc1d683f50d1e18aa1d6cffb075a1a246bc43ad9ff643740d789630bee1b5c3f48907084e25fc39f84450dde0eb435b846300e20a4c3af84dd014225dc531840d23ca24e2222cffb21ba06bc213897f0bee1b5c3f4890712c619ac39f848108c601c414984450ebd12060d7897f0bee1fa4483866b0e7e202c656844589ba27b44bb44278bfa109c86e8ffb0dae19dc3f4862b0c5a0fd424083ef035e01c4689880b222e341438780071c2e3e6440f4427884e19dc2dc44278fb609d636d8a6084870a740384213884e189457140df83be1a046908feb02da2dfc80e90070c02196c07680df048618940218d71037e084a121c1df0d02196c7b1800704ea293c121844510821cca16dc31105b5208e4da86591c2e42c44114dcd8026003c73486490c591c0637f8701000d370633b852114f136ee14783469b731f7c4864db78b861f3a6d4c7590d72128c35e44858d721afc242846e9b2339244788cef121a2c144b489271b220ab44bd4d919c9233bc4868927034a1dc458289a90aca02541eb8ea289bb137426d80709b1b1f4c3ea8a2f02e2001a6c5c30b15853606246850890230e544084d618ae60c84062811e9aab15cc70e49df93be3faa682c29d1f4d312662489a4987b30f44954cd18be226aa511ca231e9d33065708ca3073a0e6c0034ca395c21f5c7de8c998bb6001a624c82d11f92a8609785b5064a0d7469c84910b6e053c5504c3d923e22244914bd98b56068a05ec0bd00e12f0e1418db69427382c5098070875f0abc712809f075e44aa0bfd17502fd2eae116916a90e30e4c1c888709723135c26a80710eb20fdc6c84b8d8c5a18ac0db83f900c115662ac90fc968f17d433c880095cf09240dd480196fa296a1f1c5fd0e1a20041f14a358b8625ea452c9690b8625d241ac9bb134e170c4cd471188260af2353c38706811a761c380068bcb17941b6831704fe2bb4583814f22e101d616c865d00ea0f722f2c36d062e17941498b37057a02ec124806109222bd22f2c36d062e179457a8491106a053c58345e580e63ff457a44df89c2137c038448f8a6e14c420e857e80eb05c4660407380ea09e424784910bca0c5c03981d9034e194e340827f041d179605f84d70a1501ce039807504f2123c242831700e217fc26a8bd9171a031415d80430d02325a2c2d02b202901ce03a8317057e0af405f81a70b0a01c603880728b0b01d426a8279091e0c5c79784850bfe2f642488505057e02fc15e81a707aa0b6418b8bc70af909e618b8de51fd2179203ac3170eb60a441498681114a09e4557807507e2123c7968835018a0ad438840758d020a4c148875b114a1d7418b827f00ea12142488bd90a16031415a858480eb) (q (ReplayFast.packedGroup 6 0x1a5c0bb8a4f1ba905de55780eb0d2e19f45bb8a21003a351449c86950ea21504157865f1c921a44203401d96ee2abc1578e7b080e03ac34b85410d2a1d4401d867d144211242de83d10e4e1d543a487410e9e197c53f830f0a7218741e980cb175a0b2c17d801d034a2b5c45c897912f61b7426784cd02ee07ec257875b052a0a5c52c894f045e0dfc3e786ef13f61b3c35c417785f600ec0fd84af038644bc0bb4ad78eaa2b5a510c99d098225fa3a8c9670982258a2dec99b098225f22a0c90b0982241a203c8eb098223ba165c05f00b616dc8b340cba0620a3430780cb19910b265ca83be8427263c5ed899083931d442638967121624f4863899c81b724ec263893c81b3265c26389a480ab03ac33e85410d2a1a5c32f844900aa37fc7cf8ccb1c1a3e0c06c8975132e270c6ec89b081b30a0c574837d05e2455c5c04055889203ac33e869516ee0a0c2a09063186e036434b865f00a9036604f90851be20df4109409f9762261a02ad063050601544838e1b12fd015671290630506465404f85bd13ba0bbc5108b8105920b2c425896d1386036c02a85130392071406c8406876b0ed40bd87010e6930de5bb80eb0d2a19f434b84491a721b3c3948d0d064e35c22dec9051212311c488454187a22ddc55782af01d619f434b8b4f19fe0a0c55d87710d2a11242a083790726001c3848a29093612847128ef514d216f4177912b186e242a2decfc7170216f48d4897e94d31b3c68b45bd85061dc46658d21207115061e88aaf01d619f47e386970ee21a5422487d70faa12a4295871d0e4a05943df83bf0b3a0bb41938a69234e16f42a04abb81d61a5433e844912522aec4a0896b136636744dd83d1155e2634444897c9b3b1124075867d13661e1434b890f05de0734164837906fa1ef44ab4d99898236461f0854f177d2dde075867d16ee068a689c91b120224e447282ad126d312661a893c93db24ec4f68936988b269448588ef12a624f479e899c97df30dc699892717de247a61bc90d17de241261ac99b121624944778d3312f12fbe2cf8c1a975b2494260892095d323b447b88e911ea2a1e37889ec81d72eb457680eb1699285e03c80770e35236e2bc844907a22ba244ac903050a23fa436c91d129e20b447347ff8ee2069461a88db053f240c338894c814f029c0384213923a25444ab8f0112b103c67e3891b12821dc43ab40eb975a03c439080eb053e1f52075c449175a1b3c3738a1701d6341c0788aed02923dac1098a8514e21ffc68d8ccb055e21b44d289c911231eb468a486d99960abc4568d148fff0a045f58343053f0eac3cb421388922eb436786e7142e03ac68380f10b3a2f1c5038e051bde0abc18783ab064e347c3de8213053e0c3c48d893f1cce22ec49c429f97d6082c50f829e879b3a44494429f91ce23cc1bb88f68427248c4bb8a87131503ae5d680f10e561c84576814f02921b9c6838a1708921b3c2ce86e50d822c143cb879514e215b41878cef04ee0eac3de8beb053e30dc1e68213111a03ac83f84738cb619540c981e884272fac10984731af2269a109c213124111ce2398929125a22544924473909e332c23984c111762c944794473933e2674718890a81d7224423987ff000e05cc29280eb200e19520cac9b11892261a078ccef175a03c41e8819510da2e0e003852b167921b6576814f1ed60e4c1de421392fe41444be41959ada28a2087c14917e20d0c0ca823081e32eb43678449021e29c43cb86e71a0e2bb40a78a171ed61b943608a8504260c9c07844bd92863ebc49f40f191a20ef425e8edd0f2a15e407888351b22170c492899d1486242a25ed1db23d903c61de837922c62b140038d6d10da12f462280f10a6e126451e873690db22b48318d7115761f3c4368b830506250c40489388427418c36784490f2a1b9c6838aed029e285c7b5859d0dca15a42ba82af1bde2fbc68988ad077a458c5628379000e12dc10987369af326ac4cc889512f535c646888ad19963452592c20b0c2235c46ea410f950a043a14ec285129e0ab447342138dde1f3a074c961050a24ca019c0e90065043e53887970f2a2eb4576814f02921b9c6838a1708921b3c7b5859d0d82043c1de8379042615a41e8829d0dde1c1c1c38beb1a420a7c6bc89ab121a25a44d38b2512f535e661b83cd1af236dc4bc4d799af21304492899b11de34cc4854d799ae220d43e74d719ae224b447f8b25123d35c66b888bb11c135c645d88f7164a23a261bd0e7130d0f363c088d0853f246c4a089011cce2b5c49c429da3da01ec2128b210cb618040f442138af2084c39b84431b96196c300877884270de437787030e0e37bc68f83871a421f3c5f7410f8f2a14e43cb856d1cba043c109875b0eba0a7c800829d1e6601c421091ed0dde1c0c3838def1a3e17740b98379108e22b43e742138426004c2ff875f079a3cca109c2131ae21d643008c3700e135c63af8c771e650a7e3ad829f0426385c32a82670b2534867ec895b0f62267a393c727130d345610587569a27332c105909321f134161be90c099e337c43e74bad8f7e1f0454a879707624712224c6890dbe11243cb83b10f8113ee27d87be88931b7c34487390f2a1efc3e091c502aa414c0308449048e2eb2607c26704b21cc2570cf3f15c2303c6514ce18fae303e1c9800687a7) (ReplayFast.packedGroup 6 0x4fa294c00f027503ce00780f287430a342948a2b01ce01b41d0839f0c8a1ddc80685e103d62fd403845298eba14a41c782e48a53039c2948b388fd3268c4d785c1132907562c781d512f51f966f5852e8bb733f43d28ba10bb603323dec20b09d11e9667e87d30fae1c4c1c980cc8f371e4c07187d68f17282c07a4751921a2184478474f9292245c3a0c99511f621844b9472d9f8e44c48928517188e035c47447259a5e26c238ecec31d7601c238acf7901760afa36ec7a51b4e257a14dcb0b04870a6c121469180fe19bc54643e38bfa22841f145e586da17943e0448b90662bd2149c75b05ce064c7c04003800600da0c1c0c30b56141a07cc0c5064215cc0228a8f18f635840b0848b18c203e40c1829307f23cbc62b82c089173584190857318f60584245878b01f11876062821e8c0f15cc3cd4541898e3c0229ac1cd05de1994643452d8bda032a292c52506ca286468387be8a4b1f0c2d98a108a470e241dd40e181c2401a0fbc013084630aa03ac31501ce01d43ae8b1f09b901d618a856d1c7a278421282d902e201d43ad81f685b329ec16c40758ada27842128e3d02e207dc51e8297053201d228fc2fb03f50b6616c852d18d90ac60b882b089c326a474489b0842b1a5c1928cb104fe15bc10a807b23d90ca6383865a837f21040df805f20a504ce49f8ccd1275032626981330b364314064402186520082099c4e1002201e409944cf956a068a266d11b11cd0f0603d8adc875b0f041dc8163104900de1d6801521261e8400a8037025e30243e185731f52207460244bd865231021d6c3ad053911263eb8adf1ace0f7e1ce8006853b36f414e89c6875b0eb45a78d2087a33e9468386eb1ed10eb645689c90f5a2692156c90d055a269a0f6c1ed11f50a763d689a283db26bc45d898483b31c4c38a8006839707b42128bfa81d703ac077c5db0bb233fc00340eb8fae0e4c1c88a29000d000e00183ac813f0764537405590da254a00ecaaf053a03bc04f8055003a2ddc075867d0892082c4be897912fe24842f6894f0f620a140e58e7b12ee1e0c3ab41cb80aa0a744a780ef089225f407586971baa248433e897f120e1a544b188b91076082c04f8a7f0cbe23ac46d82fb007617b40ff81cb20ee397c5d9826f07be1faa14ec09f01e30e0c3de40cb8ee2333a04fc0cb013e015407586950d2e11247248e0d12fa258c4838939182625da065c09f00aa03ac33e8e0d12fd027e04f80eb0cfa032c02a8fd112fd027e0658fd10196002c02a80eb0d2a1a5c224897d12c6241c49c88eb129e35142f6878505ea431c565897707a2027a065c05501d61a5433e86970cbe032c0788f9f12c6241c4bf88eb124237546a282fb190103c602a80eb0cfa03c4557897e81e32fac0658055003a2ddc2f68aaf041625e449c8d01129d032e02a80eb0d2a19f434b8449121e25ac4d9897d128223cc29a88611319015607780f101d619f406584e5041600745bb8695099a0a7472483271bde389426787bf0b3a12f402a87e4853b133407780cb09ca03ac34a867d0d2e11243038d13053a2fac1418d3918ce247a14ec44901d61a5c33e869501de181c26685ed0539133607780cb01e22ddc224883515750a7622480eb0d2a007407780f10d2e139446880cb16ee31243d4867d20c63452077c0eb0d2e112452740e385ca0b8c6d1800f03d5032e075830f099e1efc53f84e516ee19f434b80e31cf60f4c3f48a330912032c6fe852301de1494003882509561c941df40cb889203ac34a801d01c639ec078869709ca0c3c33e861d019623445bb84cf1a7237c4841820b06f20e3426686ef0e02332c67888350eae22548b085c312ce0a7449244cf8dca1ca454a82c995a20f02071cb7709ca0b2c1878a7f01e203ac34a85dd0af20b24267810b021a038c8188a89000e147c26686e50e522a541e0451f861e2a24075867d01e229fc29c84e5041600745bb86950d2e11243de83bb077e2a54396872914661efc7fa84ab0b3a332c69088470856004c0f58819107a13a47fc8a9c899f0b2418784e516ee03ac33e8697099e1efc3f484cd09123d846fe44cf94fe03ac34a84e50af22bb40be80eb0e520c3c27286950d2e01148cc8c5f078113362728b770f821efc3f483a719c90b2653f80eb0d2a13942bc8b7701e237bc33e8d1b0a720c3c34b84490dde1c743928d390f7e167426784cd0dfe348442382c9172a37f2164c10d0591133e13482671512043417444cd800e038c1c68dfc81e303ac33e869707a233fc078826d967227ac5eb8709022503c607586970892133c193887d01d62d3c5bb8cff04da001c38487d509ca0b2c51484a114d2348426683d10d2a16fc33e801d08922fac07880551879133e0758697169e2ddc67f826d000e1c243ea84e5059628a42508a69099a16fc24d83d10cfa3f1c00e86950cbe15e43cc8ad3074a3a6c5f58abb0f861b042ce8b251af109b61e880eb0cfa1a5c5a784e5041600745bb869508923fc41c9871d0e4a1bf43eb8e25099a29843df8d210b7e05945f5859d15760efc07884e9064e30d45f7826c899b2ddc075867d089217ac66588550d9e1bf471686b686ff147c3af417789ca082c2cf8c4a803b2ddc55782af1c9205dc260801d01d62ddc55782af07a219f434b84491892002c622417781d62ddc55784490b7a)))) (q (q (ReplayFast.packedGroup 6 0x1ecc671844d034616f44d987990a7215b42ba8e030146311c42749e387264062400c31113f503864f185330a5e0394070880093c71d644f184dc9433122425d4a118e0e1cca4fdc0e713be3fac4e8c423017d042e08589a683e73fa41d39088809b07cc026886999c621366ed87e302171b0c4d540a393221b0c4c6404d909a07cc02682ed006e47ac5e38e491996028c5ae80f91f8e25440d18b450b462f1c0d18e2502160a2c01e83571429042e1578d14814739245e38a7f1c1e068c0518c7710d2042c8a54869851a0a4c3af40a3851a45ec051484d83e62b8c1768a0b05fa338c5e381f3009a2b8c50582fd19c60bb4226895123d6213c7248f8d03462d1415785a310d2263429e884c90d31b0c1f08869132125464c086c312f9213e4b786c312d5213627483e1131a380c62389b283e701341768c0b1372245c0f9893114720bf467191eb12e611343388a57130907ce48b804d05da21345ae82f719c647ac07c8bc7109e26146308fc703e5253e1c5838d000d24d6146910a91af40ac26b484d909a013417688d720792136176804d11ae338c03f8015071e2bac5a284d701a226544d78ead193d07ce4e08973109a07cc4e848d7a3d62f1c4b98e0f1382068c4c28c61132a1fa4444404d926a2d744a8894d15c60bec505828d0602338c17686c1150a29fc5e386950a7227ec7d98abd01a2009446b8fb1009a0f4c1ab804f0d8615944de8991129e25ba012c05f06d200944ec404d92a22b8c4a6830119c60bec49a8b5d150a1a544b582ed178e26cc50586c113f62af40688fb314fe14e414688d71f620f4c1ab804f0aca038c026898c94172edc49449fb87160e340038bc714fe0a344fd4951926a2d7417686c1122e23ec17d83011262338c1468bc715aa2544815838d13f727641bf8bdd1b3e411402783a7096a13fc280905f09250dfe14681bb1f620634531837f01e52766146836904fa05fc5ea495191f6245c17d893105da25441b48f4c92a324d45ae891711f60c0467182fb12622af40688fb31b6a1a544b98ad50a720bb45e389c1051a235c7d883d306ae3d642b28995129f038c026c40d009a3cac2638b44926b24d448b82f511f524d657182f51299235e49a8ae3129a0bd41808ddf11ae338a4a6c8f70d8623ca49ac91711f60c0417a8ce316ba235e7d98fb117b90a7e360838f235a2d7414f881f8e061cbc24d8a98853f1b04381829f12e626e4340867d122e338c275855b135d13ae17b8690853f19fc25b872e82cf1c0c50441158e0619d472685c7181e207a04ec09d02ce14a204ec09d02ce004202acb7f05c500f614f803d0cfa04544a7805509d615d42b4895511ce410453888d689d700f408a894d09d615b44a889351b82255a49ac955003a257c08a8bdf129d13ae473894d0a7204544a7803d0cfa29c448e80b100aa13ac62a83d712ae3a745a989fb12691c762fe871c82db0c2414682e314c605b464a495982da03ca481cdab00e1015602a894f022b00f4503895913b20a7c2b28114853f2b6401e4115803a257c01e867d0ae615bc677829f12b6045454d429f807a0a7c08a8822853f240c48e89570d8617bc14f49d9923a00744af803d0bd617d42fe8957156a256c36189031c120a7e14f883a92b300f446dc67d150923462b98c5c822b070c08a44cd830e06e202ac4e5003a44f201ec95911a2068c4aa803d0636015201ec4cd007a236a23ccdd108f1236e26688d10346254c4a7801d12be168c4a684c1041625542a788db11ce30444ec49fb83362f0a468c4cd1d3a23424acc4cd11b62552468c93511a2240c26689590d123f6c3ca8e45129a15cc4a8886111cd23461928d3109991ef65518e4f1ef214662fc8070899b256426687bd0a3227ec7ef894d0626255400a89530f32159446849fb926a14643de801512a61334706832511ce1e642b2895512c312cc4a8451992b21ef400a8953099a146429c85650ade25544a88849129914664b08a7f126911e62a5840d098e1e0c28c85c901aa11e24b0c4cd1206255c4ac801d1fb6257c4a687691c1a2b4c4738be310c23a8c4a883d701291ef63de896093b32e6448e47bd92aa1f7c4ec44cd8f7a007456685750ad2253c34a8a7109991ef60d18953129e255c4a689fb0f7a167c4aa47bd8f7a253a4fdc94d0a9e25523dec3e109821ef24ecc01d12bd236e4ac8e0d129e068c4a98e491c3e2544555894c91a3478c4a8486d90da348236ec95f0dba00546c748ad84fe0e3c57588a11612058480748a1871e0c2c1dc48959bae06bc09d487d8bde360a436c015212502b614480ad0551211e0398f14907b04ec3af483b8ee232fa1d7c20b075d1cb6287872c8fff07c43ff48358b8a324a419c20b17cd20963d38d04903b004c5ff4819803a4572408c3fb13b11f9600a903c89b7136c3f243e38e1a0f8a3f5c6691c61116e2f8845a88230a5c20846438262190a3c7c4dd2211191626f90de8307134c0c14367851a0d9a0e8c78503a1178614a881089af0a3451542998e1a309a09fc78f017d04ee26a813e817f0a5c09d4071817e01c2096c12d00e104c6098807081db03b403840b9817201c205bc0b700e104de09b8070814b0294038409b813601c209fc4d700e1025e04b807082770a6403840a1814201c2048c09100e10046008813a81eb004407a400f801e) (q (ReplayFast.packedGroup 6 0x23f401d89b1000a265c2a1879d084e36cc44e83d7086e19ac4e1826f8df61ae2128c0af0bee246427488fd05f60a8400289750d9a109c6d9819b113a0fc41fc8a5d007a1ae41cb86fb09a6270c355882a815f246427488fd05f625d401d88dd10b626ec5ab81a51bfe273c0ff81fb015e070c1288a43138619f454d425184a21b2436587fd102609ba3cec405081a04e44e1455d95b229fc41589c289d313a44a5879d000a26c44ba89970a862e3c2ae8dc11386068c6f78c468abb00745dc44e9800a383c00e8e9d1771111e4cb89c30346111a264c0c506e5065608485de800b392400e8a81130e23f44e784c9129600144f1812f03290016264893306362f1c00244c9950213a474e84c889d32a04392898712ea23f44d8855d21c624cc5408725130e082c4d8897511fa157454e872709d12a7650381a295032a042688565153a2aec55585091b26025428c8689170d2aee54e856514f12aae54e83f907e215948148794953b13442b28aab153a3294299816f1c2634f223ac56515b211d2555ca9d129b13442b28ca50a6605bc4a64a9d880a24645ab856515b22f3a547c0b90a0d2a361f8829a9057252c4cb882b132e3ca44a5423d847a1aea251c1690a510e5e35c86bd094611ba1cac341072e0e540034a8987ae36c253dc99b11e612cc4a04a6f8fa60ac43ea4a63931624fc8808926948346f43cb4a138c5e061c71b4a0b91e6355c47142038406195a391c4d10aca33a4391850893e329044f849e393c600f2225c29510ea134c3558ebb142604dc2f085991e4e001c6c2844a83ef19dc0fb49ed8c121e246ee8661159e270a4dec30122a90dce1b981b71582142415f83f107f50dce16083730589152e206854b11610166146805886e71d6c68e83fa835b341c1b981ac857718c415d87c68a3317ec28c41ad8b66341c55b81b7035a0b0c3ad83fb0dd30fc431841ad9a0e06dc2d98ab70a0618c40d68518811b017c374808c92a339cc2b580e5168e14ba4a6ce1319060ff428448c782a20d12434c4c71b7d213e8af88e305ea246a40fc8ff120e237c47041e390461edc03d807703c62c8c13283c51c6d1ede71488228f37260447b892d225a244a1bfc5ff01d905b60d48e0d150a29fc7ed8cef0cbe19f42b28ccb04da31940b68911122624144848a87123105b670681a9150a33bc53f856504da05b48cb426d8cfa0c3c1e9826c842b12a4089416d83522a1433e8a7f0aca197c7ed821502da2264499416d83522a1433e8e0d1fb633bc18783d314fe14e42b28215138625d44cb840d199603641c689d906fe430c79181c314c605b4079807081b30a344cb89c3061e3ecc55e80e303d6061c0688d7f1e56469406c421583c240847e486f1197506a60128941128a06a433e8ab51c1229c44808937123619c444c41a9928608543318665126e06a44804215928617bc3cd89010d2e32c410a8e450ade1bbc4f6479b928624fc7ed89371f96005449e91e312760a7c521891a87bf0f7c3eb4479807611e23bbc7df127d047e05b9105023d1c8e2468ba88d870c1c797464d8eaa311a2ecc0d7118d16f67078d550d2e03e223acad301290a7e2b28ad284b3176464c40258f66009443440a38a724552012c64d0b7a096436087b302161f7c5ac8015168a33bc571804d053e0c3c542838f14fe0f4c2b280a3004a207c01e82950f35009653f856519de2f5c1c78a85061e005414680251f662be407181eb00c21f640098b7b0e121c8c23a84ff0a02124a14fc10b0f662d742de87df16b233bc5718fdb109e00545a2864d129a09644fd80a310c226f414f464d9c1a16f63db82590f6625440d18b45098219348f585bd109e1b0c1f0810b0a9e2d7a326c94d0c9a282c3bb86950f66042c3ef8b5914432b4c2bc89fb99fe340c65e80cc8c9b1ddc34a884f12a2155c3d98259034619345a2477792a21ecc12c81a3168a13043db810b14e227ea12cc7b30eee1ecc12c8a2093c70bc446f42598f66278c671867d0d821cbc0858a6f04b200f2537c4490936363212cc7b313c6338c33e825914e2282a534c13513e9295e3408f3b04fe196c2ff8d10893f129424f8590947b1dfc6af42e197f603b417085ff0cb9196e34081df0cb5278e3d9884c8eef1c0c510471b8e6235ac38d425984b2278c4a8425984b238344a642598f6609645a280151441096607d87b319de013414282590d2a213c571867d05421ddc0518565012a29fc2ef8b5d01a2355c4d981cd0f0a0b324f1c2590cfa1ecc677804d15c60d441428c4f11be16f44a642598f6633bc0268ae30542475c4a68a3d002a09645a2881f014639144f14a3d8f6628824dec6c31379278e46f8950903f042c2d08a0b0eee213c8f58fdb129a30944a847779aae0a7e8f189b284b31ecc50586c10cfa0a7c381872f0e62195432b82590932070c00387770146352c5428b5c8eef1ddc4f1429f803a013440f89b91472295c14f857315b10a7e40f801d126228f433e8a69053e2ac2534c01d132a23ec0268b59150a0d345ae4a57803a24c41428985149e014447d4a4f864e2f1a51ec285003a19f45158f43196928ae33e8e44903f2b8c40f8a0b01460a141a8867d15b239142b68951116e253240fc50f0d8217d433e801d14421c0c40f8ff11705288608587df16b127ee45d8a0a8b7b1e243d98ce3064e) (ReplayFast.packedGroup 6 0x12c0438ea11195042604081f882070a3416e40858a6604243cc40838416131445c40818452018c032804900ce011c02580871196020c08188ab0102021445a866b1df246541eb8e4908ea228c45c80b11691021603180650092019c023804b010e232c34a91eb160a2a14451915f117a3f1c2ec88ae810322ac03180650092019c023804b010e232c29c8a7f115e0bbc3c281cd010247ac58288a3163a22f2040c06300ca012403380470096021c465853914fe22bc0e688ab05de021404088b50cd607f2081c8950702304403180650092019c023804b010e232c20f85ed0cca22d48ad829f1172040c2ed802515f9040e46e87df1189021e12e88ab02060124033804b00ca011c03181c108ce07c404388d50372107c46188d904de062c0de41b9810e23540dc86df13c506e633a825d010e2354081875b03e239340c581b900be276458d88d884bb097431488d506422f1a314c25d03e2276460088d88bd30fa4282425d940e23542f4825d03f223647e8820b0ab245522f4c10303e2197c33980af1169097608181e70bd223520f3c2fd05ee22ac14688ae82070124025806300ca019c023825d083e040c46a866f0c8e18a446c80490096018c0328067008e097420f810311aa19bc0f3819b1cde2d441b682ed06022cdc45180c5018213c2314c0490096018c0328067008e097420f810311aa19bc0f3819b0382305c23341038092012c031806500ce011c12e841f03ce066c04080830bd239bc33888b515b239747048539114622e408180b1140e22aa2f4c2ed178d097612e808711a9097612e88b50ce6079c0cd8e6f0cea079c2fa82fd05ee0c0445588af114606dc5b6906b0e0e2dbc370872e84bb09742f485f51b961c0c46e885b11a917a600e8e15118a28c446c425d882e19e40f385f503e217a446a801d140e231446c8e091462195c50981870c52097472981b894631c0c3ef88dc8bd317d42f481ef13c517a620b85f503ce2b6c33c81f113b2236436f862b04ba17a4518806104821ce2518c05b0372061c59788dd10b71f8446245e98dbe391c3e041e7810e23544f181e71156021c46a826f85fa0124033804b00ca011c0318ec1083e06943378e6e810f021c114c01d11b1021e33e8083010e23143ef88dd11821c0c2d087950a7217a42df87d283cf079c50388d483cf278c0f380a904520204041826f06da0af418c8103114509be176836d057908a613788c483cf27647a988d88383216c0f38229038109be2a8855b0abe151445c88b51462228a114c8d914e207e64ec88d483eb34b404e41c1838222ac033806500c6012c02380491c96107c0f381f503862a6a0fac1a5010a02040fa81f905fa0bec33888d5114647ac45a41c18bfa07c444e822903820924137422983e222740f382290c5217f41374a3d89061af242dc1e7105717f437d86cf0d6e1cbc23f8649952a35ca323c8ab05fa3ba20f3c85b147a20ac17686750bfa07c418082f705fa228c45788ab06da40c4740828d057a27e45b68b6903ce19243238e56947b278c42d4a318f1a22f24f1c8d913b31f8c46248958a722b4a415c82b10b719f446a482b8092012c031806500ce011c33a841f0ec6197c8aa867f105622d2427c3e90a1119262fe865d203e0b9a0f3c5fd0c9207940f380b7000e11a435b482b8ab6231234bc9a3147a265223dc5fd14610c9618b8b02837f0c9413f869708f633d410b8187037d204e1dc8e7d04951ff62fb8a50897709fc3468f871ad612ec3858f0d12f63aac513479d8d1a3e1a393c4a1108a18c225dc68d04fe18cc6b5873907f20fdc25d472593421f8c4cc470f9e8a1e94158cb7d05611b5603d807717891b2e150884f12020bc447046c99d3a24f2355c6811f0d191626e8e768c3f0a340368e991c6515761418b5a800b33bc00245119b4a01c2281c789207913b6002891905fa2732274c50309fa0dca223c4df0c8a32142cc42bb912a0fdc0d6850b0a32031c55b82ba8257137c0aa8151025611b40534439a2b24514172443781721422128c0130c0a0e5a02cc5f70c5a016431540d987ea116202cc89d07ea0fac1cb4005800a016406c8b0d1265036600e8005159a47ac58285390ade23f44cb89870e4a307a02cc0051fb6036402c8933000a26c44c381a30e4e00744e791eb237d03ce121875e81b30014735800523d601644998005136223f400e8fdb139e261c5c791b880b3001402c868314e102be1468a9107f5016600280590ad22b4a02cc00523d6001448c89c311fa01644a582f5039a187c4cb80d71362151c4e18b8f03463cac6f7851080b3265c4d888fd0a8e346c0028059157a034473c80051fb6068a02cc31b071a02bc64a8058815f0a3418d82e71f02187c159405981e62042002c0af126624644ba800509d209445ab88fd140e270c415828d13620c6c2238af9058e265c206803b0a8610e421b84ad07ae00742ae8a85139e0f4c06c816d129e0e3467686ff03e6276402c806109fe117c2494447888e25d2128c8fd12ea281c4e18e9d105502be4ba84e911fa26c400289970a8602bc1058987171e02c4276801d0e4902be48c80af139200744e7825113762d5c44c42518d123a7448c84e911fa0bec1508005132e25d44a58d1f10c2035c14189c3059a17d438740af854202bc12889cf0daa17dc48c897509d2))) (q (ReplayFast.packedGroup 6 0x221c2a882070d22222a103c41d0bea3abc33c87170cb2406c52d4175805e21fc014886701c221ac101817510f5080e0108897071e083a0bac02114da225a070c02910ce008444b807f005a223c17e8f4b0fa101d63f18886805729b443b4029805e21fc43d8021112e00b44478029005601d443588870aa2038443b852700de218c88a8ef281c30384017887f005a223c01088970e0619b44458c9d04b21f4a070c20b110e038443d8021112e154403a886b005e21fc016888f173e218c4008f6510dd03860168681111d01d6443802d111e008444b85e50c8d01be343841d0ad60382017c87b0042225c03f841e804300b4447802f10ee1a0c4438021002a29c4441886b1c1221ec4168e5d10c50086010887f110e227c2e2877f05b900be010887f005600bc443854300de227c00a8883098e0ed428a406f804221fc4438543005600bc41a4021805a223c55a802d111e39ac43b806f111600a401788670ce2008429c85651d1a21ea010c02d111e39ac43b806f111619c4010886315a621ac17d8eea804300b44478e6b10ee01bc44580750ada3184437886b0042219c17786711dd501be037830f10de01bc176817510d6080c44f87810fa1080e0ba806f005a223c33b85f50e0639141014175863601be0168f9b111d00b60ba806f1cb605d40168785061e21ba037c175005a1e14437888b040e219c332806f05da0c24775886a80df05d4016877d113e221c00a888300de21fc556879910f615a42cf8d9910ed081e0ba802d0f0a3e14437402d82ea01bc43f802d040e222c331866510ee1fe4433420780de21fc0ba802d0cbe391443d80290056365c3cb879510ee0bb429c856d0cd6218c433831f1de621aa016c06f10fe05d4016802f0c7617ac2f885ed1126222c366863d0dde1a2421387310f2e0824608820685771f543e9906704b1081e6cb8e450c5618b47b6889d0d75013e6308309155a013a0bac89700fe05d439f820b0ec21d9c3b1889b10d6222c15d88770cce18ea0bac89700fe01bc43f826f113e05d44318481112617c4103853f0b96219c191886f00de21fc016802b0fa20b34435828b082221ca2e5c07f0cd218ea29fcb3915060962103c06f10fe081c43382f705fa21bc5b1886a840f01bc43f8481112617c403f86350a7e21bc179886b006a0444103863a8a7f039c29f8b3882eb225c037887f04de227c24088930be2172c443855f1d42219c0ba886f0c5203bc31f46478fc6226a31fc26f113e01fc016802f0fb21bbc31f462980fe00b40158f7689031bf4240417584de227c1c788870abe172c014802b061609fc0ba83be8b9703ec17c82ff060221bc43588ad10cd14fe168825889032e8443887d488230d5c1478ca104ae09621fac311082109be3f08886841f0c0417b8480822306d418b827f0d1a3de410b820f06d6379c89c826f1a6a010c088880486d70c5c34681b504fe085c7bc8fe906d61b8452486330bf22b1c1fa80b7008514762fc8c308903218c26b886e883f143c20f406f80de220c2638783005600bc28e83b58b82221a037c783005600bc00a889f076a225c443854500dd107e29f89dc876b005444f88870b8a1e0c16ec02b005e146c2a1854710ee47ac43142cb8eb20aae2fd85f9086d07e66c787b1134504762408926810708b411281310252118c03040818d9e0074530892f023a020c04087c0823b1b3c530801d136e1efc53b85b9152a1a342224083803a25c400e8b5100ce37fc4c184c107c2082c4d68f511899020654a86cf003a12e408e89b7010226fc04189150d323cd208ec5f7198d020e00e8a950972047404189cc823b0dbc54a835d0d9e1bf48468a331fe9020e0d28083003a37fc1ae895d050a0d2c10581f913260a9459f8a95097200741ae895d050a0d2c6ff898304161b3c45b82ab11f202a42b583b5023907e600e895d0f5618d414289830416143c82c41c18d323e1a041c01d0bda17bc4df89c5010319fc4154067803a2682032c5cb1329018e71289950fd225244c287871c4d012e34280498bfa1c3432a900b14dd011e02388d5010233bc45340478102229c033806500c6012c0238049010607e420f81c10cbe1984466885b11ba1c0c54c8ab104fe3fc46b683dc83830124025806300ca019c02381f9083e020c04088a704fe216c46e8015118a1f8c16e88d911720b2c0f381c1115622d45cf869911463eac37a45d986ba35ca262c4dd083a25420fcc8c50102229c34687e311b207e413f86df238a119e54a87c0810702044538083116a131423388b90382232446287e311b207e413f86df238a414a262c083116a0204453806700ca018c025804700921a3420f81c11172119e46282dd8fc62abc46c41c18ec615540e04083918a216c4608081114e1f8c46c81e7155e097404188aa84bb09fc12e426f8d2606d415e875b16560fea12ec323163108a609680608107020c45141f98fc629f446c41c1902a231404088a704fe070445582ff05e6228c45787e111ba2ce41c78cff0faa3aac12c82748383231404088a70382079e1b68ad1160d07063f188d8837b1c142c241b9910a069c09d4109852a3e5a043c28d06da410a040c10911b2020446a808705da079c17e83011156228c57a836d1fda1f02043c10911b22abc45c88c5010223542a8820b00c601940248067008e) (q (ReplayFast.packedGroup 6 0x20e46928a751c3e365c347820b12f20abc477898914e22a14492893d0506211c2dc8003133e27fc67585bf133a2b7c3eb8b6707260992423c97903ba309241cc789134200144cc87df00ce268a028cd250cee29c45428f9b064e23bc49e89250bea014472289891017352441140519a4a19dc5388a851f360bb41938925127a0a0c47785f512f237040fb8a470336014232cc5f50cee208c32c825916cd2016209824290070a3c5f4480180f601dc29547f7802a3fc429584a5152631dc55347ed95be3fda1f1cc431e8a0e248d884a1094a0f8a3f2cc771b550dd62418d170fa907be0a98375057d05d62fa81ef0dbe05d23e8c8ef0b8223c23dece19000917562ea85de8f3f26bc3b489a68f2725043b48948852f478c49d420f852e083a076c0bf01da3e0222ac3f708aa116424c8ed91d9a33121b0c48d1de2253202bc28f148a0d8402b43218ae60c84264423d847a345a388c9670b8225a21acc20b06b21c4455b4495892a04ea3c6c4d118610a4e2fc910505251d7602f8cb68e7f0a3436144c9818a1324804813a8e6326bc3b689268e2b268c3b689248e2316cc41c41b98eba06e2375caed0f8e341c13e83ac8dc717d442346dd8fbe0012350c6a112d11a9e4b2866b131d1a8633589a88483016c371824114911a1626880c5060e159c1b944e392e626bc2ad8581132a1fa46798caf0e0610146bb43058d1a0c143de427384e641121cfc39f09c5190e06390da88db1d647e6813a88cb17dc4058630888f1f84499435984161efc3e085b1152908fe4dd81a78fc2269a09ac3fb14a504ae2fc85fb016d022e5c8808a822f069c19240c98256004c09a8015070e29a4232811716f242a42d485a706b22f9411f8239088e05ec064846d077111c64e2892d05e62512236d03d0ade1e4c8294447870e04d408b8b790b4e2f9423690a8822f11941c38a690256004c09a84d302ca11c475b844708c2142c28286851f722f9402d823918ba045c1db447182ca0e1c09a8f210b4e2f94236c239158911961c3812b026a134c2368eb71ba63c841128be4825704d409590a904860e1c78c412b88ca090c269817102de31fc0958eb688cb134c121807908e205c409a8349185e190a095c13506863c64232821d02560182342c01300ee134c79082311d6e3d3c2308fb88c8f137c09b85988c7f26b44c990230b8200544d0463d9be6245450d89468c7706bc78446358ae618b63ef88f080b31b3402c45238a4611fa314c923098e24922e5c5b11a0e2a5437587c088f311e44914237846e149a2e2c5ed0881155e0e4840d0aae218465985f111ed155e66a891288f3247c79488e2808f36e448b40218042011c23c43db8042011c1ed452780422f2a261c0210985000601080008a4700843f644f18042011c4f4447f8042011c4014069808e00840344451808e1fda213c04714b1073e02381ce882b1b847f442dd99863904487418d831a062416e43e7982e0d564dc898518162c9c30a42dd947a0942138c85f09060942135c6111375083e173895905c508264d189b912e623ec4c284c1164e155c5df420782d609d20fcc94112022bf449b4075a2462572007c20f0412081c01a82dd001e0d5c03a410783f21b7203ac78900ea19fc184875910b240f203ac07f0f1240f41bf86511b92073467f8acb04b20d52007c20f063201d4007841507cd003e18c8075058a003c138820f0ad614cc083826b07cf0fec15e426b87ce114423f871080eb09c402f8035063201d40dd80ef0bf22b6a077c3fb084d01d610782dd0312061c03a8789207a09ac12c4075801e083c2b585270a45003e13884f105ba083c18c87890eba137415e80ef001e05ec03a903c801f062402e850300ea0e4c07286a7001e05ca03acd0300e903be077850284e3083c18c82710eba137415e81ab20d509c610785230632171412c83910b9605f403082710771172e12c839106320eea2e2c56b0a4f14bc428841900e9148e16e85028a2b027429944f185ba1e243f243098ad61a8420e888d0a6618048c042dd96a200d4107878d061109be0c680b70bf206ea107c207006a09bc00a820f05ba0c261b68308876b005418c8357051e2a941c483b51a5a05ec0088529084f02dc15f441f92f217044bd43b586ae148a16ec20704de083c10580350f120b744ea91550d1600ac328866906ff0b0448b42dd84161e244ea8ddb22aa1a447be82c18fc62432107c03506321e242b880c51d4a080c160820f166e066c7f483f30a1214343ac813b1ed6120c804818710162d846ed8b2f1efe332c8aa8611109a3ab2137c26f16a2140a137c78904de0b7481e803506110c7e27589a6861330a474084f085bb1e245fb426f86321e242b880c50406390a107c2031a7508363cf88d2840f081c17b8209806a30043ba4207806a1f6a101c3fb0eba03144274075967a001a014c3fb0e290086014889b004201d444b4175917e19d454a90530f8e09f46834029955e00a2070c41d0d0e0c2c10689df17f20dfa017cdcd0cb100b65b687071ffd00ae2fa80af15b63c1483540298052227c010826f112d00a643d8021112e00a443380e110de0bdc0158887005e21fc016888f02ea222c2fa885882eb21ec01088970aa200a443380e109d621ba070c0e110d600a4433802f10fe21ec0108897005a223c101817510ee) (ReplayFast.packedGroup 6 0x289c5fe421f8f4a26ac04c821599de24320c6c5bf07220e4c56f800681f71ecc2df863f1c7640f400087610fc600544cc8f0f01f61f4454c85bf16721dd400a8999098e2cf4000807f0ca2063417982f7124e1f6c088827f1c06080c2f680070e121f641c489e71b9106362df8b3d031a4552101c3931d5506363288669031a0dfc4388007039309fc755418d8ca2197c3f88669167609fc1bf40fb898e1f8c50287610f6606343ba838f194240646e4865101f6249c8b082ff06a23a8415389f306fe329c0cd827f0616269c40984ba81f703ec456837f0cd226f20c6c0fb05f2063414582831b92249c552816706ae34dc3288b071d420dfa0c6c2f921ca453c80c8c9b19a2194209fc319065904f64b4849713510246870910c80370c2c09f81df027900060d58789031a361c0e485450a72276c4ea8d89012205044d381a50cde006c1e18767108610c44eb82030ea60004308847d20ed080e4ed81c90a8a1e240c68d870356006c29c89d51b1202440a089a709aa0fa428480a9034a0bf454f40018ea60a1c144907700020f92048c78913aa006c26a89db07d214e46c981ab0f1206346c381c90a8a2bdc6768aed134e26ac4618eac803706ac3c4818d1b0e07242a28d8913b6275c4ea85390406024410f8ead042a006c57b8ced134e230c4d5401b9e1e087c2488f6b0d8216743b3805b0186052400d8c8d12a9006e0f882430446269c3768bab0035088e1fb868b0a121d64317889d068d08563c489d50406024410f818d1b0e07242a28d890506458410a893e843f16cc57640918f1206346c381c90a8a2754048828322c224fc5578789042a36220a0c3f705963992048c1ab0f1206346c381c90a8a276c4ea8539043e02444d58aaf1d5a230c4d383f716663992048c20303561e240c68d870ece07242a28d8913aa276c29c80910b62341c2d48223027610dc1eb83f7134e19bc0d28b3520b60e5a048c20303561e240c68d87039215146c489d713aa276c29c8ead04a204ec00d89a707ee0aac41b401b812203ec21881a50cde0bf43b382a913e605041a9801b100e1fec3fa8019069d094617e86051cca269c0d289f31aae0d2c4aa8bab044e217c0a4858b0945087e3c4818d1b0e06ac17e81c90a8a36244ea89db0152030c05c821f134e069454f42238b62341c2d4822304a1080e3c4818d1b0e06ac17e81c90a8a36244ea89db040602a406180b9043e269c0d28a9f0506458449f8a37042b40f4186838f16722b0c10a87d4843f17ec6cd42038f1206ac0f881c90a8a27544ed85390a1a091c1fb89a7040617b42f789a9135619fc37d882b207a02d400a8b2f090a2ed467e8cdc840706ac3c4818d1b0e07242a289d513b614e428683f7134e069433783d70ece18520d5c1c90a8a14e44ed878913aa362448681ab07e6080c10f42478eb2141a0d5c1c90a8a14e44ed878913aa24340d58d89007e080c28680c300c21a6425c8458843f0184061817d0646350a101c1c90a8a2434101853913b61e246c48411048e00fc10f42478f1226a413d903d06461bd459d824710e20ee2208c6991219080e8b381ab8f12362419187891b12276c01f89d50a7206ac101806107e6122464842038f1236244ed803f0a721a64101821f88220372101c1c90a8a276c3c48d890d3246444d3803f0406066c12e81c313aa06346c3876700fe26a42f686611a7e26a44d386191b5d080e34c8b288357030c0a78d42831b07242a287891b12276c0c68035121906363c489d51b12031429c89db040607242a281f10f6e3c44361821f0356132468c834b09a6269c4cc8763140a115c286859d1ed612540c68bd11d59115e0e485450f1227544ed8d8903e21edc0d584d30a723c4426489a70cde13543ac80c5043e2da40cd82030d860f5c1f98e711d5a115c30947b78f12362400789da88af1b041cb810a8823106c25b8456840f335c48441c98f123f144ea41ab8a723e2478884c904060314797821f1a3214240aa81ab07e60182033c31b154a328420882071411000e0e4892510721edc47787f31312000c4cf8cf70dfa43ec3ea400383922494677890b0006266c00e89a300ce22623f9c9fb10711ede7248003133647ac4b38e0d12f20f8400e81dd133244a44c447158cfa29020e4c01d134620e4001899b140e2674538869512ce07244778e0d18c225e44c48809111200942df87a4839320e4538869512ce281c4ce8cef01f61c544c4826d03923ca449e4715907229c434a8967140e2674001899b003a268c3b48067053e12044bc899f168a206a033c65f00ce29c44924067800633bc485899b0ce2259c332899d23d623bc7ed8e6b055e1e2403381dd12f222ec4cc46c9a06224f232cc1a50ed20a0c17782a483eb017c13e822504a2429207ec30f15860e0c0fa80fc84cb001413287df134511fe3f9847e8bab3dbc2ea8ce88a431b045304293880a20d2028c5fb0bea0a4a001c6c90006148460889248007000c02845938cee17d415884f58cee2a145388a790bea349479f8ca30cb21edc0f48593142613d451645218006259c41c89991a4a242c4ce87850a421e942ed85bf1312150c430840d11de383471389788a43099414e899d0f0a0a8438a8283058e000c4b388391a4a1484706855701d62622290c00310721a243ca89fb0a4109963c480668007))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c474410b802a000c26088e518a2238a025c67d03aa042c55a8a4f09ca072c0df8139002a000c0f6804b178e059c176803d0f36207c50584c10ed6237c48d8923079a334a0f6c67d0396293c27291ba83ab072c52784e514e22b4c3418578821719dc53885f50cee2ad40e5813909ca29e46e087031b96042c2e341cb95c204e20dfc1bf052206fc09c81d503ee07b40e587d883ef0b4c12c41ed8e2e1c6416a839f000e31b480d84dd0546274429b41cb873e072c21284dd05c214da0eac1bf09ca0c3c53f8fd70af106fe0df81d509ca29fc03e857883ab29fc09c831503aa0d2c1c783b9077609fc13b810d17ad075609c801500061e8c04785a50ed607543dd8cd90049075618a8e5a837f14fc09cc6dd011d042e21f8a1281ab248c4ff891a80b3005434780588097012c165408f811e2c142728bbd01f6262c04791eb1fba1a548f588f1143e2a1449f408f81aa392409c800509ca042c4b48e25131603ec047877f0cfa3e2c7134139821625a427285db0e2a023a085c0d5064e396c085408f811e26a2085c1391356269c2f7810b09ca1ebc71289690ed606fc2678c21121906fe272876b17822e2209cce4901ab0354493831b09ca30445e381a300062f04260883281ab13944788139000604bc01e835108ee24fc74e80d4827323c405884e503aa20fa080ca09061e09840848ac309522e8a06ac04311e225a40df82ac811f262c07d888880cb249c48f892102ee24a2031c1d511d223ac479840719b623c2027c2a701aa018c5038931009e2614105808f137247ac47d8e6b016226544d7902d19de245c51c82fb13fe252418782a9050a2d2c4af4063809e1a540318a711261018e06a898503460a9c0ee88390982013c8f581ec809f018c0fb8e7b009e040406a898512e60a9c4e7899500ca1dfc29e88891c4e2704202813883ef040406a808f0411013e4b980d5130a013c4ca853d054e04040fb404f809e245c080808f01aa2bfc104404f80c6023c4dc81f104ca066c51c82a5132a013c61c8062854b03544c282a7020220e4260806312e6273c29e8fa318722702132c08f137225cc33889c701aa082c1f3410181aa068c047806304ca04046458291862a2f1a132c1a306263102080c06301aa30e40d1406381aa018c0d18a4f0549018e08082a5054e15b481680d5132a023c4dc89730522245c338898500c6222420289c1140e19f451c8b5504c90a9604789b901aa26144a48291122e23ec6998931153a26bc04789b912e603544c282a7107207746cc4291811e0a4402181be852304044b980d5130a0a9c2b68995205a2ad444489c084cb082c1aa410184ca04041938ee284cb03544c2897304ca153c4d7426581aa261415381a303ef20e4260808f137225cc0ee8c7c8203252447d80d5130a023c4dc8cb115a6245c699893081ab3f6c047897303ee383406a810103ff17542b2847506c21e520fbc0d51292023c4dc8101138217b44ca8cef219103564d780d50a7229fa092cced044a04dc35d85e108d6001a06ac10113820a9c70688fb011e26e47c28a7f150a3f6c48b85650cbe25cc84d8995205a00ec5e984af054e273c42b8917132a383447d81011382433404789b90a261a5c28d84cb01aa109c1488fb5044642b2080c08f137233bc48b81010ce238244b941018cfa04045428948820319f45388931011e26e40d287711c1a23ec33e8ad91fb6391429c8973007623ec4ca80d705060a8417a82c7020207fc1528b972171023e092808f03ee27043448e9d19de252448b8797064e1d020fbceef129219dc15381f7107204944ca808f135e37046aa8a3483ef09944e085f503ee1a246aa88fb024a26540478e9d19de29c44a4880b126109960fb86891aaa04940478e9d19de1d3a0fbc1a3024a023c6e04125811e1a2467782650bea281c1a78e9d15b207dc2b28a47033604921a7c2650ada2b62132c6891e860a9c34489af11f629c47228931130a068c0ee88cf04c9023e6cb868f150a387c4a48995054e23ec06b89af159a15bc047432d9c9e3e02165c0150bfa1c3432b86550836105c242825f84be3372153c2cb054e005419689491b6a1e5470085690ade23ec0ee8ed6865b005400182cb054e26bc3ca85690aea26d2165c695054d0aae0c381ea854f26bc4b989fb132a150c00a8003098e1fa467982a719ea24c44fd899515620de47c284bd1cc50a9e15382ab15322ac45e391ad075635b2155c9fb13821e5c54283270e9d0a9e4d7897313f626542a180150006131c3f4867d19e508260ee82088523245c4988a390a3d0a2603b839d157d0a1e1488f9284f71fbc2784251828e0272111c1a309a618320c6c4491bdd03ee07d8cef0f6603ec0c68def000a1f7c1118a71209e0944023827b1c1247ac0978f0711e200f48b091c1116d09ee07d822304f62a14099427b81f6063400287df0f66011c6f7822314e2413c12882ef04f604bc6e08e93007909ee07d818d000a088c538904f0fbe262c3e68d55220109464c589a9034635547ed8cef150a23c44b4804710c204ca111c0fb031a00143ef87cb0cfa1a54344813c831b16fc0c68a99131e087e3eb87d30e1221c20c6c5bf0fae03ec00a80030b821ecc0c6879f18221cc20c6c0fb0b7e0e3c0998015000617040c689a9043e1c448f58fdb0d2a107c5e08fdd14e2) (q (ReplayFast.packedGroup 6 0x124c280824d8f1e1772078ca4b1fb612d4899409b851e36941ab825b1756026c48140bb89a628fc2698239162a11ac2d38f210b363ee41128229068e1d6c1264057852a03c402b84d305c6369438e80ba85c70c3c72d801d009e03c4163816c85a704ec2b98a8e80af0b4c1878e5b11b603c414a82c719de015c0b64101880a3572078c10101e20b8602782d580963c1a169c0f1009d0b2e28288d10a150aee01e895c856700144e642b1851a0b9c1598f80855b18145984297860e0a3473883670dad0a4e2b18ed2825717ec2fa812b220a0c1c196421f8832001a0f6c5f90dd106fe37e81ed0fa9000e0df899d1332000c4d087e1043e26940008f4b15322ac4381893d072614ac25282911aee0a5c485429184fe1a046b641c981a20a4a0dfc21f000626844cc81bf1346072414882a986ba0e243eb87d504ea39543908d3885470d741c48ca10faa288c13a41c9839206fc55789a283930aa44cd800313420a8c492899912f215443f0821f1a52329c4d2893d05fa0bfc1c7890b11de07240f142a9854624944a98285037e268c00189a10ece266403f82a90fc2269453e86df01d61f041578a9514661234232899f10da3352154c1bf13460a9e2e58a7c854b0d5c14782c31b860afa151c0030e4a0a8c4d18c2913350a8e00189a1043e000439289a306da2bd47e881e7091616dc485815309d61b2210fc999000626843f082a3134a096410f42a39332000c4d087e119fe269210fca99043e267214bc4eb13350a463f089a48513089c10e816b04cb051c294425582d60a22128c38f0b1205bc0f1420d827617a4106423d852a0e541288348845309a40b884a9000d020e11582250106001c22f8cab045108e61c2869c82ff09fc18b83b882c30c0c146894f076e05fc0b08934840b187c07388d709ae060426e8dc70a6d06fe001872483171a4c0da81bf1546188a057c00122a900c633c85f515e602bc11c8cc50ade0fdc36f8b530062110c0c587032079062e2e382010e6d00c6057867907ee2d4c2fa8af31aee00c438f8204815f19e42fa8239031602bc3af418b8cf217d41fb8b531c6e062c2fa875f04732e441fb84030cf22d4c11c84cd0bea2bcc36f8e09165e40f211cc3f7027606bc5a941cb862e072a106c13b0a0a141c1f980bd00c1071e06481c7048604dc1a48f270456001a104c27f07722c1c7c381630e0d07e63818d4e83ef1d848aa41f381b6251c5578774835317dc36686fd0575036e0fb894303e608244a58015127a24fc06d85650ade24ec8f1893681b700744a4820d03f21e4c104894b002a07dc4a189410bda07cc56981a9090229ac7e380db21f107e60fc894b041300743bb894883f307cc0fc8fdb126d07e649f8015127a07cc0fb89430d12391414b41f7927e007433e894900961f7c0fc8939129606a438181f683f317f449f87df0e1e252a0fbc01d1292012c49c893f0cfa33bc5038ad90bea382470a85c71426207483f87df1532252a0f9c939009600744a441418ae205020f1cac9167104fe0f189c507c626fc8d88713010204fc2f585ed136e1b3435b84a1043d04fe00a89a12362078c4e28ba11326131c1c78f910e2607cc1c4895d00ea26b454b813f0415078e0f9838f236226b43848d0313263e440fb81e3155e04fe00a89a1098e0e244ae87b1071e01d44a391b10eae12cc5b0907b11f204fc18c87d3035e03bc25084a510b9078e00a89a11326131c1c78f91071225743d881e283ef1a7c2f581f883e707cc2f581f7138a07e675f85f1137e1fb433a82b083ef07cc1d3838923620f8c38989bf0bda26dc3668735047a12dc62941f3a362340c00a89a11326131c1c78f91074e0e2403a895d23621c240f98a950dca42220f9c9a10f621d5c5b0907b082a07ca0f6c39d0736001c38486cf1452128435d832f0f81078e105869a83ab0c0472841cb836a3b3c31783fb07d6010c64b41bf82562b1a092c28304a903f61918d6e81ab158c74b40bb852a03242698a3f0e02112c6d28bd9024a3c8205bcf291365027649680b111ed022630085ff016e2dd202cc5f50cee078a02bc30f070603f417282e306b6027410e85e103d5006623f8018809701641c0805909ca035402580530d120222025c0d5037e012c7e3813900b233d400a800300ae332c01281f9039602ec01e41cb8f4613043b589e6817704e4033805880af035407d813900b233d4025801509ca1ecc58b86fd0faa05c45c184a103961b4c67686d101761f94459805701520eba05dc75b0c0a180c57380bb1b3d072e58b84a10dfa1f5435b86bb056e181411c80671a15035609c85db00b204e4047803d19ea012c0df801500061e8c260876b01aa332c01281f9051633ec4d9891115fa25b206acc1100b304e44fd8058811f28bc681825907bd016606a805902720054001808f0b4a072c4c691eb1b3225920e5c05901aa06fc02580fb0272005400187a3011e072c0ea91e30b4a36644d941d583aa47ac4b641d5a3d6005400184c112d63c0449b41cb925647ac60c40d580b21a248eb4059837e03ec02c80d500b204e400a8003105a023a085ca7b131901660df804b1f8e04e400a80030f4613043b588e511ea238c1418059186623ca02ccd2511c623b402588f5037e23947e380fb0272005400187a30982023c3b58f0111e6042c2f888f700b2) (ReplayFast.packedGroup 6 0x142c282814511a102e61f680b900c2091406180bb0a0d030e6d2805d066a026c2b98ab88173029c02e81290e010176053809b01e23694147805d0d520d147b580b907da2f9205cc50b0a0a0544468405d8136029c0788da5147e017406180b90a12142c29280f281730fb405c806081e715bc04b800d1b4a029c27e85bb08c6201425386fb0859030e04d80a701e2017405dcda5051e383462e4097826e280a042c7df009d017604d80a701e2180c51f800d00ae01740a980c30296071c3c5808480bb026c05380f100ba0f1c3598bf10a15017604d80a701e23694301800d0d7a0ccc02e856f012e0a640ec8713085a104c27e815702ca1f5a04bc00d00ae026c05380f10c0601742b9878b147e1af409b8da50666445c2ee809702ae05e4380409789fa053c4028173094e033202eca3f0136029c07886030d7a04dc0068507029e0174042c6fd0bba05cc380405d801a015c6fd80f4801b029c04d805709a228fc006808500ba04b4078405d89a215946c9805d0c060fa41f883c7078a253488b85330a5e060c26d80e50952178a042c00d09a228fc053809b010a01841718097017603c61218c6301e502ee268808500c20b8c6d2828f1c92317204bc0971b4a180c2318a72810b00342688a3f0aca026c11280850a0a33a40fa80b98eb6090c1e390b4810b026c2688565001a02141b2822500be02e478c8243140616ea05cc09b09a21594006808506ca089402f8a3f066a03dc2dd4085844a0d041a2875b048642d450183cb0a2900362688565014e026c35282070d523f9c65680f3068a003403089f9010a02e42848e491d6502e62b284d1078a14bc2c3875c810b1594268850519d20f140428eb2801b016c5f8800c814f026c02b8a0f027602ec11280a70eb6090c05c856501e2081c0308d9307d20fc41e28e491299081e24882de81e31adc4f284631b26018205cc0bb014e0cfc1998243051e1d6c04d8a0f026e000c11582250276015c06d8dff1412013c07d85dd017214e42b785730f1603c4054850118ba052c0b9800708d21adc40284210d9a42ec67782391246081c4c640f180ae029c3ad809b141e04ec05d8225026e090c19980b90ae61e2c50485dd067e08ac078850b041a1adc231846900c24744066420d8136283c09d80f10a16015c053875b0176089409b824306660a3c05c85730f1615bc29c8a090bba37fc02780fb067e000c11586c10d5e12444028061029e05cc00384210d9a33bc11c8923131e42fc4c640f18136283c09d80bb044a04dc053875b04860ccc05c85730ade14e45048dff009e03ec02b8005000608ac1e28cef03d2197411c8fc8817337fc07883ed13ca02e40308507029e1e5439483bc81e314146ca849109061ada05cc3ed13ca018441787290f29029e04d8a0f017604dc11582250276015c6d2883d161617f435a8247068602e416980a70a0a141c1068ba9090e447c2ea842b141209342ee84ab02e60332053cdff0aca013c04d8a0f017604dc41e85fd00ae36941238343069604ec58580db04b6029c4818a09000a09c414d8923131a33bc078429b81ae18d2138c56504e1096e2b2809b141e02ec09b883d0bfa14e41238343069604ec58580d104b502e604d824706860d2c507883d0bfa04ec5858da5017604dc11281551a0e018424680b9014e0b8c28480d104e314e412dc04f01f6015c7e380030136036c4fa8cef04b6248c314851684b72e9c4c680f18cb2242205cc0bb045603c4066809b141e04dc112824706860554030848d107a17f409d8da51206447c05c84ff141209340b985dd1fb60252126c3b30f3103c604d8a0f017604dc112824706860554030883d0d6a17f46d2805700f2096c88f84ff141203c4252824c84b704ec18780a6848f02ec04d8a0f107a17f435a813b1b4a04dc1158225025a025c0988061000e0b8c123848d091214242b7825a848f026c507883d0bfa04ec6d2809701760894096806105c608ac09880070d6a04dc123850b0ade121c12dc42b09561f542ee4239898e1cb209bc22b044a03247f18f21000e12847938647067e21d205dc09b141e02ec07b875b173a090a07bcda5026e0d2205dc09b141e02ec07b81f59b4a025c1a440f781ee02ec04d8a0f02761d6c14782430d7e0f1c282857318ba3acc46340f781362fc40fa80f713f216ea07bcfb9160102ee07b80bb03eb124424186ba8177026c07b8bf1017503de04d8a0f0276141c285856f151a188205dc0610802026c0308a0f02761d6c2fb8d650b76091c285856f0c41026e04d833b0176369409b813b161604b404b833d066208e412d86ff1fb633bc676862103ea1aec2f3850a817728fc26880570712134c6ff8005009e026c251833b15f20de406d87df209e383467788f113160a0c3658f3081370de402b80bb0006026c51f822d09a203dc1568da90dde41bc0028d1f0f52189207bc09b17560d6c67640bd845a3dac138409b81360de402b8dff0712013c00280f7017a0e942268aad0fbe298a07bc2391b4a180c23483390dfe1afa05ec057071202ec6ff8387047204ec121829b01e60d1c2fe82250d5a1ad435880bd014e0c3c030831301ee3f6c3914313864e15cc303817d1b2a048c22783fc861f04ec17180f70ae6360416942e38aca34f205ec0bd223e0184078849b094a0b8c27f824c85c7))) (q (ReplayFast.packedGroup 6 0x36c001807d00d2002c01e835101b6000c03e843101721ffc085406b804219f454280db003a013c706805900fa00143ef8069814e23c202ec3ad0f8d0166515802080a7008433b807d0862391454280531a3e164c54c405380fa10c401086771aaa39147cd82ed150a036c0058d250bea208c0e1803d0f120b5c16782b306f213d2010c07d0042005400e81a3000a013c6778e0d00a6016474e80db0fbe26a43a8898a80b300840d18cef003a0054706804f000a002c01e904f0fbe011c47890bd134d014e0d18e0d00fa10c42b28475155a391453f90ab06c20162010c05d0042014c29c807d086237ec2c7405d812e014c49080690416030c005803d00ba007402781dd06a201ac2ed80ba80d7025c029806a80bb025c010805300d225fc02e892100fa002c01e8f070bb63924692879b11d6241c335803b05f612bc74e80db1a8a1e140e8805703fa07ec0d0852680d325fc03e84310155014e3c480850566383402980210006022406d8069131e12cc47a406980a600843c480850566383404480db000601f4218806881132a147c2826c810b0074042802080a7159403e84311c1a29fc72280950baa014c1b04021812e01f421887890042143c4bd89a90aca0224159800d14fe036a044c5651c1a29fc005803d01b60df44d4877d0aca4584493807d086223c404a82f11d7a177a010c0030112025c4bd89a9131626ac70688f101e21e0c03e8cef00422432078c07d08621a8410a4089812e000c03e897b1352262c6ff8e0d098e013c47880fb1ee501f6044807d012e258a03ec0f100fa036a078c0f301121a548a68aa90f922e3c02e8fdd009603ec07840f3803a013c04482d481e331644bb40d3803a0b82044cfdb011225942b280d314fe036c56c800d12d9034e00289690fbe0172044c0891fb625a2044c01d1c1a33bc287804f01122a1413686dc811338347ed80db19de1e1c482808911d2035c17a80d3001600f400a87bc81a7327c00140cd801a263a061c00b007a1e243d887ab018503262f785cc8187000c00a82b28113150c04440bb804a1eea055ce25055e25dc6fa8c468133005400140898a8e23a2034d1e30019019e15a851080c71d6c044403785da0d3406d400d806e003202cc56509a2141c7b781950ba900360068cef1211003600681f100160b1c70685db11da0bd437e87d506f22e02006c05d001a00de2b282c700a6018a006c015000607340f8800b007a1ec43c282c713222594353800d124603e447682f500763044012845b00ae374401b40578516034c166403780d220340e68ee0801b17c40e68785001600f414582ef14ca2d6c8f281d102b63834205806911da203401d8ee080171e2402b80db001a01640058fc719de0074027804b006e25dc4c7899112123f6c0e686a704260acc50486ef19f100de005801d009e03ec0258cef00ae036c02c80371222241c7ed8e0d120a152c47040378176002c00e804f01f6012c033805900ae3f1c06d82ef006e212c4bf8fdb1c1a25b447a85430076035c04c8015000a03fc4588ed101561024177828314ca2f3409281c50a4502662598002806f019c02b80db05de0074027804b050601640058fc7001a073401b89810132258c8f5845c806f019c00e804f0eda33bc02b80db050601640058fc7001a00dc7ed8e0d018623dc47485f10cd6155c00a8a870009030e02b80db039a352c03340bb803a013c0258cef00ae036c0058059001a262c4d489ab12f624342f88fdb218e25a2033c00b003a013c02c800d0176019c53880050cbe1a543ef898b135213844fb40bb803a013c025805900ae002c06d904f1256248400a8e0d1fb618a423c409b831208ea032c27b0435002e00e804f0096002c04d805900ca25fc483897d0cca0074027808f000a012c0058059001a015c06d80c300cb2c1404d805900ae018e72481fe8017002c2b28cb08017203c025804f1542002c09780030136015c06d87f915fe1f0c1a58065000611dc031409b9a4a026c02c800d00ae00740478b050175030e4c0897f1c62241a05dc04f000a04e46bd409b8136004c2fc83f101760c8453386891c6d02ee2b2809b09a20fc42848d930bf232b462e409b89a2046c268809b223e15942848243208e391204dc56509a201645258533094a29d4214405980b2015c06d801d0cfa013c0b380050f021f7c6aa8ad90176391404d88f1131614e400180bd81ae2e9a05dc05901921c1c26990010cfa2ad402b8fdb01761cdc8f68499078102ee02c8bc70192134c33e8ab500ae09dc13e83ab07623e3c0668f21093e0ca205cc8e109662422053c0fb10d2262a04dc5bf0319016602c80978096017202cc05919820074035cf07009d0166097805701b60abc4bb805923d637d48894059940e258c02b880f120e00344c0892100b225f42f786711076009402ec01d009d00365358005003a013c0258a0d0a4a026c02e813b043a134c11381470a5201e405e8289001a029c02780970f4a33b442f80b91c1a01aa05cc0050dde2114286856f0fbe1bec6d9813c812f017404d813b045a200a02ec0a7147e017404b81310e01025e02e809b1b4a180c19f80b90d7a0f1c04b8bf11d61025e02e8da5067e180c05c86bd078e118c51f8097051e0b2c29285ba817301746d2833f013602e45f88cec81733694147805d0172) (q (ReplayFast.packedGroup 6 0x1fdc60d8928823b249c04c80850fc624c455780eb008e09dc5f587c9171e0054496811300fe047466385eb0b99047604289270fc624c4075811d0002248c3e48aaf171e011c48d892909d6287c47f88e304fe097434c8b3b0406316c5898bc48237249c04281d90aa2156c0a04047924e044c042838f0fc624c45578b3901d62ac404a804712560bb41858ea111fd044e08d83590121011e400838f052614ac089816505d20b941df819104fe011a149c38f0e121f52144c0890416025c061859f1a11018e2fa806280ab18040f28054840b004c10241e38d02078a13dc67b0dc5043e73b810e805719e401540df80b6037a095c5f9025509de07582a884eb16042dd42718b0216da136c5810a5100462c0801084cb16042da42638b0231da130c58108dd000e2cc800284b7164400142558b4e000a126c5ab0005091e2d78002848b118400142438b5a000a11ec5d3000508ee2e780028473137c001422d89b2000a104c4d300050816183820483c70c5c104418b80f620820aac38f03c5043e03783088057062c015402d8cfe00b206fc155021d02fe05f80de83671a340d941d58ce60752115c7851049037634380dc803f007c1ed422987162daa095c3fb0255035628780d480371a1c00d422789f213a2056c7730159049e1888126844b27f4055422389a20a4a0c5c31d0315087638185c6843727b4159409f8c02027a0adc01502b508562fa843484273ab405542118fe2030a106cc07012d07fe6ed805883fb1dd405a41f59b920aea0f0c65100f907767df809683b345f404241c7a1e6029a0dfd0b700b106ae87880888353432c15d41a3a1660aca0d0cddd056506565c980cc83131c1c0c4412781ce0fd426e81268327005401b418f8b2e000a093c1df1fd60ba43ad80bf0846049c1148536831b166c00141419242050448f41898d02077c32d877b15ca0f3c3ad80de800b0014654413f800a04fa0c1c00508e105e6002863c812300140484173800a18fa03ac00500e905b6002848e82d7001475f415b800a2b3a0abc0050ab10546002832a829f00142e8414b800a338a0a3c00520b1051600291b0827b001481a4139800a41ca09bc00516c104c60029090825f0014847412d800a40f2094c0052205049600290948237001483d410b800a3e42083c005209503fe0028ea681f3001481b40f7800a40ea07ac00520b903ce00284f681e300146d040db800a3622069c0050aed03360028914818700144d640bb800a214a05cc0050af502de00289c4816b00144a340ab800a272a053c00512e10296002857c812f00144c94095800a2752049c0050afd02260028982810b00144974083800a23e203ec005137d016600289b680a70844191804280932e9c26380930ead00565358005009201f402c89b700a626fc2f68015000603ac4c984c70dfa27ac7c88b61003a1a6a03ec6fd037e1b3c42a87c106de0dd454a405994d60162035c0010ca21dd46948dda80d301fc65c40599b92001402980eb0dfa27ac0248b61003a0054001805903e63efc3288ddb098e171202cc7c901d62e3c02986fd13d601240028b61003a3efc32887750b8a376a029c0eb0dfa2a6405a8ff10a55013e00289470b2a264a025c005132624bc2a089b6809301240254021804226ba024c0490dfa1b3415685f70d6e020c00a83890f3a2a9464d85830e4d012e58b81a90bee1bf436686b7009200542508801108a468a024c6cd0ff900f600289cb00fe005400185bf04b200045d38994806f00dc03b807b07320a5400a8e591df6098c11e4037807a362c01b4047956207aa01bc29507320bac01b875f032607ac3278e58806f0a541cc82eb002a011c0f5818f006e0d240b58260808f0a541cc801518da2afc052804904620d040a3804680930e646368295002a016c023c01104aa098201ec26102de096413a8e58806f0d041328348803b007414e80150f41007600e810714d6373a010c005139626540d58c9e803b00141e4400d8e16001a005c57108a90016010801d19ea003400a8005006e002c0234037801a005401b807d0862001400e804f004216f4316400b8092012c0e6800d002a008401b800b053e001401e837d06362f1c68d8d2a809701240068015006e01f4218800500420c6c5e385bd19ea0a7c005803d11ea2444512898e8093003400e804f00420c6c5e38cf5182200dc06d822302d90036010831b178e0034002801d009e078401b8021053e0034002801d009e3f240068005000600845698539170a01f2006c00300420c6c5e3803700fa10c42de8cf514e2304414f826d01b60124263800d016e23ca024c03700fa10c401085bd053e29c467a826d01b60c6c5e380cc801b0074027803700fa10c401085bd053e29c467a826d06362f1c569853901f644c400e804f0ed200dc03e8431004216f414f8a7119ea09b406d831b178e030c005803d0b8a003201bc021063601f42188037003a2f1c0278c610346012c07d82af225500de04b801d009e3c1c03e843114420086010803700fa10c45e38ad9064e15e44fd80d3006f0084005803d00b238340248015003a001402787df0cfa2f1c542898b006e23c2024c0530092007485d40498006008455a8e0d00b2014c005803d003a19f45e38a85009e0bb406d806b0092009403489230c520f34669892c80d3) (ReplayFast.packedGroup 6 0x12dc508849c844f05ec3834187816a31e40bc803f05da09fc34c825d04062cec10b8b131a9e0f740c38f8704961b7c420422184fe3cd4104c6e515da2a5407e420585420bf40ca42018fbe030a005c693006200fc00541ed855618c20d6cc47014d05662608c50828f0bc40414005827203ac085400382b20acc00280b7000606b404c80eb028d073e56d8f0517e5051e044820b00fa17c43d68146800b001402c82a701561ed40e741d98132030c8f18096839f056415980b7035a01f42f880990f5a000c0758107036d00ce3ad85f90bf603ac0aa8a8303d600ca0dbca1d012d06b600280590bea056415986c1036e19d4726821d0e0618ac6bb81cf093206b20e7c2410e660804266403380660baa0dbc00500b2056415986c11e9608542fa86751c9a0874381862b035e1de40f48d7703b21bdc39981ad887a38d20cfc5f50cea2074315419d8112030c0ab854f012a00bc0534159800a01640ac85f50f921b0409686750ac1014e13f80530ca506060c2812c82b302dc00181590416022403e87c902620604360818501ed06062f8825e82b32abc07b414b8bf6339a032c25300c9043e09c812f061a31ac71f818105b103be2fa867b1ac503b62688e388143091c0ac402f8bea19e42628eaf083a00ba015c283057600dc05a40038e96001402c80c30d820284076810f057601d414280850256000c588819f005603bc04b8c9f01a22bac09640ef8a7e04b2015c30d0112030c2a78095014e135c036868b00563de474c400380ea0aec142808502560c34044828101860db48188087052e28ec05481af01de0fbc1028097012a052c11c82450486000a0a5c7430b3e2ff2087c14b016a0a0c042800500b2028478481b706320d5c14082bf1a4e09bc360863b01de3b2c1f7862b019a02dc1da810f0565052e3608d39047503b605087550502001402c86c101da0aec03a8285061a02146f284c902561a1429c8571171a025c0b980a70cea311c03e40ed81423a940428283016a001402c83d104750286360800500b2028403a80b505060214076814b035a07b404180c3033a073a0f6c255049a01840db833704420ae40f680708297028403a80b5050602143608afb033e028405a80830186052c07581cf8966025a0a5c00500b2028405a80750506021412b86c115f6030c04187550566170c50f819d012d043e32f8675021d03b604480a1016a0a0c04280750d82052c57d808301da0676075812c8297028405a8283010a1b040a58a610155052e3d981ce81db025c0b989fe81430a0400280590d82052c11e80a1039e0c0c1828de5044e09cc24488bf08da31c40768c31014b11b41828041060617e428c861b06e61cbc0528453094e10ba050c30301560a04360825704121d640508de502763f3c13940a1833a13740b980b901423d2c09640a1833a137404b86c10eb22c44020807d0562193405080a707d61a2c76642098d820a041048257060631a403e811100820984044819d01da09947f48a1481db31a428e80ec84cb025c0b980b90c9a029c34580d989720362130c30304c1082618180c30b421694044820904c3379413983f90a16141428c8e650f1a029211ec14b0479095e29c815701e23b9c06d423d810a0a1415d823b806e04b20e7c265033f0264096414b800a01643608d3905760a14042830306da1f142ce81ad0112055c50a40058d8218240a580051a720aea084c3830682042412b83b91aa621920acc24300c104966dd8d7d0135043e718807c81670d743558ff30f8e1c1450c40498cfe043a002c6090092052c360800501860acc2e18184800b1b0405b8609029601240ac81cf024a13942f780050166067c042805f04c1078e11e823b000d017e1b68087206206140f187c702a609c402f81bb1f6201b4637426185661e9c04b812f1805067e059819f01861b040c282198982167c0a081c5905a020a0cfc609024a025c0978dec830b1f043df8243152905066c880a7017719fc0a040b385661b1c36286c1027214840c28085016a0df430481250f4e17bc05d87cf0dde1aac06681a5016611442618756830b021405a87a70bde08640cf837d0f9e061437781c50d560332002c609029602dc2f780490566056436081cf0262001403e87a714c2021406580bb0bde1b1c304812504be1e9c36286c10532130c228829b04c2033214dc1a501650a6614c80cd0cca17ca14cc7a704c31f3c40c82430f7d097e3d38a4c839f0a14530808482b318240ac814a8007096c8768002809318240a5804902b32abc04440498132182409284c1016e1eb42f7825f0e06012404b853f011e04f407cc0750ead012606180990a76182409280b70f5a17bc287817301761bbc38587030e1201f407c800702b2073c6ae80490b9203342078665084e18e20e7c609018602642cf853b024a02dc0a581cf0c1630520e7c70300fa0264061853b0a1e05cc07c8d5d081e131c28b85c90e161c2400386ef0b3e17bc05d85210c7202140e181cf016a0f6445d808284bf04fc3ea41d98e2e35dc252901880c718042ff828d060e44147f5806282cb097c0f486b90d7e004c36d84a104c1050620e8bf90c89047603f8b8a808f011c48d89270226021404c87c9002a24b43d687e312622abc13b80eb12422e3c48e89230002167c08e891f1d2a24ac3818a991e7e)))) (q (q (ReplayFast.packedGroup 6 0x3bc71a81050139012e55780eb00a606ac06e804b13620acc4dd8975130e0ffc69181848097042466f805303560374084804b0126053c013886d014206120a7c7e707fe08aa084c04b0126014c0d5814f01bb0374104409380a603ac049816d021226c44dd897502ee261a084c04b00a605b404980810212337a0b6c1ab030904261ff87a90306009c050c7e1134e01be260892702da26a2029c04b01d6055c02982b3126626ec47e81091385014e075804b00de024c0c086e704fe1a645788a9500a602843e1418184fe1a645788a9503821c6c3e38a1704d239d2029c06f0126055c0298cdf0f52012c66584c1030209543f08187924e45846c1418189821ea46658091045606040a189a7105a23ca0a1c66118a2250a049c27f0d322bc4324406f809603ac049806f0565024e0498157009602440c38143029e1f9c11e822d061609541e981e30a6214bc414825b031a091c5e441838fce08aa0a7c09100b2029c0a78003016e01f43318db08287061c0258221028609540c142219996016405380890006280403e41878d9e061402580810d9e09fc0a1830b00ba0d740c1ccdf030e13043d487e704a2094c3f0816d8a5a25520a1c7e702ae08aa084c2ff194d027e1ae810880df24cc4ba88fd17c2270a025caaf0d0209fc025806f013e107457884dd152a02743838737028612dc003409d968239540b64053810a02240e280c280972b840298d4700a609fc34082570072154c5708091013a06ac11080b30d56314c377870700963aac1bc825f10da069c3e78183114902761ff827f0d02095c2a98ae104ba027412fc933137625d40d8894a813b069c260809d030e1ea407684c10bad014e13f868104ae00e42a98ae10122016404282b3029e000c0b580b504be06ac059805284bf030c0448083105a09760c286e715da02845a6409d812217bc4b783e10139095e185812700862dc2029c2bb06fa1a0456581c30c2e066c029425586160d741c18881052a21e452a8f571a6e4624118425392fa2e7c479425192fe2e7c47a424d8aa247220b2ca991e7e026438685fd1fe205942c6800684930c2c59c8ae103be0942091cba119fa096467040c1863205f40608122848b253c21c421f87063d5a06ec0e7048a0374168821e848b0fd42b584dd13c1090e49f88f109e6262a0cac4b1032909062738a8a847b00e48aa423b898235a202ac05515cd08ae01c809122a906e63488918809301243ac885882930b748aa412595ea0d8c14781b915da43640a48124844f24e42a8893e841f30fc36c4201930215444d541f98cd224320ebcaf5161e02820dcc3630f81068e7bf9154831f0a146c141838aaa20520c0cc89125105ee5cf88fc82f302a4890417192c2239a0b4c5c10b86265a0aec4d1027606e40eb820e828f05747d0409d813a13ba09cc0890982224207ec0b50f9204e460e82ba81cb17d433c841d1e6501c61fd8fd300e1012e0bd827f0e72414c3a3848902e205a40c7403981fa00e404c8180807305e407e8147041207e40728179028e03f410080ab0102060c11387ad021600e40428283034601f40db83590095068e0fc80e502e605e407e8201015602040c187ad021600e435580b30dde1c0c15d8c1d0345089e055808104fe05ac2f8868d0f3a01f436c82211ad608ec853420183f203940bc814701fa00e4042828302161db43d182170402068a10bc27f002a080c006868d02d606da072c0eb01c908362d080c281cb07e40728081025903960bc80fd01ca083410b80b30259085e0bc814701fa083435582270072068c0fc82bb06fa05e40a380fd041a030c34081830f4e04e4072827f0d561ce482987470dde1c1c629848902e205a46db818e841b068c10b820d03f20aec0fc80c30156060c03e81a3007203f40c285c3045508e61d48edd07461f1c50c9074842f07e40bc827f05da085c68680aa842f068c106c7b301ed03960bc80fd0412051a06ec17b01c901e606e80790471082611d81c083f300e417981c7808e06fe49981878fc2249a07ec0fd02f200e417980471266051c0d58c7281fb05e40a380fd0072021414181bf030e02220dfc0fd028e071c0618179035602ac04c85a1037e0bb413f803f014e02442a78eda838f030c0bc8147035602ac3ef81a2837f03f41768179028e09fc01f814f007202141418186835709fc104418784fe061c104812c830f024404c8015155e05ac00e80eb030d00fe01f86991f5a092410b4147807231e40a38084830f025c0858a1c81cb03942b58d588267323415d40fd807205e413f86df0dc203f407b81a281fb0bb402382f3027e092a01cc179016a31e401c827f0d1a04cc4a58203001a1b7c0fe400d84fe3e1c6b5800c807300e405a8c7902f20bb413f81331296080c07e83b90722001c38481fd013245c45768aaf0e6a12241384133816a03b63f0893e807305e401c8681127e250c0c381c7016a09043f0894b155e03ac0d5820d0266222201cc1bf03f2250c2f68187038e02d43368c7900fe05e4176827f03fa088454a836f095a121c2448d4f1f5a24fc37780390ab618dc206820d01da08f2120c9490fc602d20fcc0b502f224fc13f81fd0fc22a540fc894a847b06ac1f0843a820b0dc40824187816a24fc0c387e1034508ee12e869904fe099c24e870501b908e634c827f00f6) (q (ReplayFast.packedGroup 6 0x2502028c0231852005c01180510026017c48687e11231017e02f89bb09d6252a02fc0ed05ee1a4411f405182ae003c1ff402f9ab60492011caaf0046020401780510046021400b80b505061b7c12e819d009501460118081004600bc044820b010a005c05a828301861b7c12e859f0982083c025c04b016d00be0118089041602140098017016a01640178099098201440b28123054601f404b8ba5057501460118059010a005c05a8283016e09dc1bb82ba805f008c0408023056602241058085002e02d405b816b04ba1e9c0ac4023955e008c36f8065002e004c02f8157012a0ffc113811b040203ac0178e2f00a224343f589a880bf082c01186df002e00e40098a7d15de2a541b7848d1d0618ac39d863280331bcc1bd801880472abc04880170072004c02f80010046021c79f8a9915621c0c1c9852b094a3a0c23940879efe1e42011c023002e00e400980870fc2008e02f8001002e00e4009802280bf017c07580170072004c04680878342021a046c7e100bd021e499824d130d017e0758091002e00e400989a7121a24fc493897b0506017c4d586cf1a72024a02fc1a50cde17bc12091c8802f005c146830300aa075c57a8a6103de1244138405586da34ec6f286ea803f0c0c043828d0026017c3078054802f2abc00f801704ba021436f8d3905760a1403280b7004e012e03e85f10271007e00b804b013a007c0238446803f005c153801700961b7c00f809d04ba004c028838f14fa2bbc0198a95091a02341319056813b000436f8013121a249c17e87671d42007c4d4404b8a7e012c223804b002e2abc29f8013004e0142025c04b124d01960098a7710aa111454a4051840a1d9c3f08919138638bc750404b802e2abc009890d040a1d9c01389a91d42055c1ff830d00a2331a013c6df003f19d42fa84fb0db1005e0098091002e019404e801f06ba0e0c4408295043e009c12e8aaf1a6e209c0ab81951aea0ef413e8231032e354c0e9819904da037c40b87291642068a00fc0650a7e005c0df80650a7e005c0098205003e26c40d0824d155e261a00fc0170026081404e80650a7e1f844d3890d1356255433781a50bde2abc4bd8c0d1ece012c363896902ae02ec27089a9151622a405685f3003d02762ec8aaf00ca14fc00b8013037e024e10280931376246471786908127081404887e1134e24348b0897b034a012c1ff847b1352139c751404b840a012a032c0170002004c032838f008e2ac41028f7f23910196000801300ca26ec49984ed037101963f0892700260814000804b8fc2008e4d386911219005e00980cd0102021402c800302d6008c159838f1562005a011c0c304ba012c011405d905a0222025c0810006004c0668017155e0864044402384ba0204061802305760a545578089013e0c340e2402384ba025c2638081016e1e9c0654017948601f2009c04b0026042c0978249020d004e00986df0d1a3cd413f809315e2119a009c0130096005c0f38023012e265c4c5898d1276248c04c8aaf12ee20b40d888ed013a2592011c017009600e402e800100ca011c01180a115322ac4148873c81431f9c52f40238026005c12e802300ca09dc4368047155e012c02e800100720244263827f0d322bc459d8a95013a02c40508f3f1532395400340a199960282058c9a712fa250437c88f28143050c8aa409d83560822032c0170122004c12e8023098e26ec4a589c912660a0c064405d8122004c00b825d0046131c02582b302e602dc04280b5155e1eb41418095009e06ac10b402380962abc6ad801502b61b3c4c389331362270c2cf8169177622241048974802f004c13f804b0616008c4cb8013009609fc1858023056626ec05989c30cc2097409480ff098e005c665805d06da2f54557817f1062261c4a78aed01ae35ac34c897480bb028443684c701d21d5a011cb39071e35340aa401784fe02045578d5b002a02c44c3893313761c0410d838d1d5605ea009c0130096008c009825d034e1ea403284c7002e17bc3f0809d127e1f2402e89270506360c009405d84fe0db418b8b0702fe20c4686816315da017411c4065802603842a9806481c302746ad80130096000401c8ca7034d017613f869915e2082454a805c81af0db408c409d8166004c04e806481670c2c13f868101650276009804b0002097406b809d0fc22e144c540d7861609fc059c2c9152a1b948e287be81631b3c050827f0e6a07046298f411eb61d6c3028d7304520dbc11740a186160d741c18b2c813b1a643f0896880cb1f844d440238fc2262a00bc7e11355004e040805902d62abc009802300fa02d40258097011205cc00b86ef0d5606ac029c9ff0105005e0258173004601f404080b70f4e000c07e8125002e06ac03c80b28047012c04080b70f4e000c378817301fa34e409281ab002d004e02c827f03e20c2c011807d01e6194c2f280bf0312004c1c68f130771008e185804b012e020405b87a704fe1bc465d80a702e61a645788a95172a2cb200bc0b5010a00e43d380970106035c14180891fba02c425f8f310d46051c1be8023002e448411a80648097012c13f800501d604c434080e104ad012e13f80eb03ce012c36f868d0b723cd404980dd00a60602049c6df20a6122453e405383ce012c34686df0296137479a827f1ad61e740ba85f50e0e) (ReplayFast.packedGroup 6 0x2e2d0897a800b1a2c2b1822307ee03540a9845909720012004c03f008e004c089808b0012025c04c817300161c0c6bb84051aba025401880f48017026400a80b7005601f42f880ca8013022c010803f008e005404c801302260004005823b001a012403280790102017414185c10012017c381815f1aed00360458001007e0264009800d0e0635dc202809d01f63572006c08b00160084006800102260372006c113002600fc04c80152146003406f880f0b461f8c8d9400b811600fc04c80130016012426380cf00be00c405f40cf807e011c0108079050602640458049098e005404081130011002e0458001007e004c089800b0062013c8aa87e3121a19cc4b4400b8226022c067808b001600fc04c808b004200043f1809d015603ec05e88f081bf027c04e80a1015617c44e9400b80260004089800b01bb4554047c7e303f2027a006c68d04fe0c8c101800d15ee05f463a849d07fe023a056c18b028a096480c408b81d600fa010c03f008e005404c8113006e022c010806f00060aec04483510b46007a010c03f071e2ac401f8099011603741c78015006e011c009811301be017c0568ea1003a09fc18583b9077e0084048814d01a238440d940df871e005401b8001019e1a2c8aa87e3013e0284334897b121a237c13f88f11d562cec2958b3881bb14fc01f408b807e005401b80470132044c045801780de000c00b40d7841a007a045c113007e011c07580d7002a00dc0458019050a026402484c700be0054004808081af004c01f838f0e0617d433a821d203200c44f78d7716fa0794090408b8226004c01f804701d60e3c00a80370132000406791550fc6027c050866906a22434616827f061602a41dc83bf011602440a68004819f0004047d1550fc60842042c06f002f030c15d85a1191d004e00b8085007e033c061806f0132168402c8093011e041c085816700260aec6ab80cc819f0054015816b018601bc04c85a10126032c047c015000601bc0478c8f057500260048cd4819700240db4005800a09d2064c005044901a60048068807b001401e4021800a008205fc00509c50136002804c8177002422040b3800a092a058c00902a102b60028bae815700140fe40a1800a07d204fc00503c1027600281dc8127001409b4091800a39f2046c00501ed020600289c680f300144a4406f800a02aa035c00511f50196002898480bf00144e0405d800a26ba02ac005139d01460028972809300144ca402f800a26e200fc0090f7500760028916803300144af40178096001400e81e1000a17b4330803f008e007400a801f03ea005c4d789c7194e0894000855b0abe14fc4b981fd03a200bc48b85350f7200642ae402f805e037200bc005003a00fc023801f03ea00543308017026e1f8c01289ab22c20d4465385390002134454481790a11007e00280eb032601aa00ec00503fe001400b803f01321c0c00f804f002600744f881fd03ba000401180438fc603ec1214023800a131c4d780cf11f5007e002803f02ce07d4023801f0fc62fb200fc005007e245c075800504261a4200dc7030d55004e00d8012802f001400b80ab0112030c2d28059003e029c2a7803f16860262009c30b0025007e00b8089000a02ac06185a5010a016409b801f00fa00fc04c80150982000c01188bb0106290c066802f0411008e0028009002a000c05581930265007e00280090156030c2d28085026e00fc00a81670045007600d802f00f1006e185801a802f001400e800503fe002400f803905da005c03f8049040a0154009803f0132005401b87e300dd004e009805100850156002801707fe25cc4d7803f1a460262028c1df03120e3416d401f802e0ffc03f81c7007e007c050804f8d021c0c13f91ed0e6e126c3e94017800a005c00e404b800a07fa00bc0050012005c01c82ed0092081417f869904fe006c01f8099002a064c1c784c11996228452a8f130dea23ec3f181868037006c2ff80be80930014023812c802f001400b801d9566261200bc0051bb6005c00e809501d60014281401d800a329c0f04017800a005c0ab80950aa201244d787dd1361005e33f81c7007e026400a870302ce13040258017003a1a443f1890d11e200bc7c3404b800a0a140fa403f800a04b2015c285005500be13f8323007d009e002813722a9008e0018132803f001409b8148803b002426088df12ae21f44ad4017800a0024605818f12bd004e13f868116e5002600e8005802630a4004800500260c0c146802f002e04bc02a801e80270024017801700fe004c08780270112008c02c402f801204c4075810680470024002801300fe030c3a48017025e05042cf825c802f00247a5800480272abc004807f01060974042805d018500265578051010209740288017001201d4025802f00460db400986df1d821f1c36c819f035e0f5c5b280e5051100260178009004500be028808100a202240118017002600bc04c8a6101d613045768173012a3a04027402f80a205ac05b82b30f4e014404480170416008c12e802f098203e2028c02306da005c009825d00a21f2453080eb15de2bb40008b8f1d02378402f8065121a242406788e080cb004c00b802304ba00bc02880eb06da2bbc5308aed1d02378402f800104160c7c0b8828b010e2ac41bc84eb2115017e00089010d22))) (q (q (ReplayFast.packedGroup 6 0x152004c03f0012059c00040098126002401f8001002e005401b8de101224552004c009007e000400b8033005e009c04091cd006900260008033005e009c05c80a3009a019c0048063004a02640408389002202cc03b809a804b018c66580010146066c01280930fba09aa033c069017d009601280638002018c05c80a300ce02fa027c07b0156013c09381e503750026038800880cf019c00440c182fe002205fc2a5001102e608b80088167200c00440af850e0022055c685001102a60818008814b044400440a3864a0022050c3b50011027e28c8008813b1cfc0044081954a002203dc61d001101e6456800880db2e34004406986be0022032c8110011018e8a1800880bb3504004405b9d4a002202bd09f001101467f48008809f01b4004404d9bca0022025cd27001101265758008808b0c0c0044043818e002201ec0c5001100ee146800880730b0c0044035857e0022019c28f001100be1ab800880570da40044027862e0022011c3190011005e0048001076a00fa007c001007e002e004827f06ae2a941c49126800f168c00f834b001218440cd8c23058900160048103071e0a346f2827315ee22fc1fc803303d900060028007000201a43f1800e80030024003803f01320014005800100f22bac05280d1004d00060028007004600fc00580a50002005c03f803900562ce42df87e3013a027c4bd8c3b12d1005e00487610016001c01f8099000a0bb40628041002e402401781a903e60bdc48484c7002a018c4898e23122100be004813b002e01040628aeb020604ac02d803d220a0fe402b848307aa192c0f5807b0859002e0048007007e0264002800b00f22bac06880e7004f017408e80488017001c0028023001200fc57580e70002040c01380070132001400a8b39009a200400581e5213e02a43f1883f12f5002e004803f0132040c146800b000e001417682ab057a0d2c0224027800e00fc00d800500471f8c013401b80760022003c0050036001c011401b801200d400d803f0132013c08883ff008600bc03280511a460172021c3ff007e026400587e3009625ec5a189688037002400d827b0221006e01f801b0085008e03987e30045010e01f80eb0126001c04c809f0156028402580430139001e004803f115a00fc004828d03b62db4149800680b70024146827300b641aa03cc01d05ee01e2039c07905f201aa030c00903be16147b1806080d30074180806a80c300240398060808b1d8400f4043851601a2013c90d05ee24fa011c93f05f223c2007c90d060223c2002c03f0086022c0248005001e01442a48051009e00743398027043a01140f28062801f00247a58079001e01ac2a680230131018e0048675043a028c02281150eca06bc0c88af70dc2190a030c68104fe095c03140578012142c283862707e204d2021c009000a010c040867500ae1d940434057801200140218081117e3fa433a805700c2031c1438087807e011605186750bea08747a5808680570024181828d0146011433a85f50056091459080d28147002433a85f5042a072c0da836b0ede2bda043c18b03d10206040803f0086001402782dd0181020601f80430ec2001400d82dd0165006e00480730035018e00481bd14ad002e2d1800a80af00242fa8f048087002402b803f0132003c075804280af0014023cf4b007d00b6004828d00c600b2020c00907ee03142b88ed30a1a04ec2368f6b050d00f600483191ef204ec146812b0ebd00ee0818aeb001203145bd909e803301242a68086800b0024051805f007e0054040801900fe01740028051007a044400e804100d6011c03c81cd00ae00ec2ad866700fe07ec0ea84af1ba208da023c05d0ab6017c33380990a7e02e402485c104650106028855b0132011c00b8849009100f602e855b0cce009a002c00900ba017c04c803d00d603240578111003a01040148079008e00142598048808f082c75040298012044429f8047005102be02f803d0192329c01740ad80120c0c08183d303d60aac0568432807b00240078aeb0a7e2ce406888010079029600483070741028e05180a50cd2027a052c009014a044416040a381461d8406780bf015d033e3b080a301e2455205fc009014a04440208761007e0264002815722a9028e0048319014a1d8401f80bf001e030405184c881831d841ff9154817f1d8405cc53f015d0296052809e81674554048803e815b00241468303071e040c30e81c307a633e437786410a7e038a052c7e3014a19844d340a5807e07dc048c0eb000100360048aeb071e0c0c14688ad1612003413c815d021a081a042c7e100b9011e004828d0606379413983f915ee00e473284b9014900ae00483031ef204ac0608af704e618ac1f7811e80531a2c01c80b900820364004803900821a2c1818fe904e600a42fc83eb08b21d14015862a80730024181868b051a04ac0e7402b8e56058200bc0090632159c2644013812a0402004c009007200fc00a8037008e02640898017007e002401c838f002a00dc02382ed05fe081413f88a1012202cc00688f10fc601aa006c27f0a7e2ce410182b70a550026089803f01320054023800900fe000c006810b006e0212006c00d0026002401f867500fe17d4010cb2110b202b2006c00900fe044c01f804700de005409e803705760d4400180d70131) (ReplayFast.packedGroup 4 0x1f42f880bb0575000e000808b000a025401f8099012e131c0b9800300fa00a40d64005800200fc0458019020e000c05280cd002a01f400280b5000e01d405080810712004405940078002025c0ec80a700821d340414005808a0012001c0010116025c0838059012601f401f8015016e17c40b9800b0112025400780cd0cca000c01b80a100a602d2001c0010012025c0018099001a0114003400b800200fc04c808b02e6025c2638107012601f400a80b70be2002c05a800d0142020c06d8a1e801b000400e80988017000403e805900160334332808b020e00fc00a80b7003602b2005c001011600fc04c8107012601f400a80b70be2002c006801d80ea032a007c0930002002401f80990186168400a8003027e007c1a580c0801301bc000c0090002059c01f40098012009402f8669001e0072012c009001e023a00cc8011679003e007804b0001005e021809f15ee01b2007c009001e3dfa004c001007e0e240598081005e002400b8033002a03ac00c91cd015e00e402e8d0f0daa026a00cc03f002a00041c480b30102002400b80119a6e00bc01983bd1aea09f46a8809b0072010c6e24009801200040b3802480130024008801700d6024c000807f005e009401b838901d601cc0608018804b002402a8009010900460048015011a)) (q (ReplayFast.packedGroup 3 0x3d2c0108d770216025c0b98012800f0004004808b000a022400384c10416000c01f801502ce05ac05882ba8013011c0014007813200fa002c003000a00c433a8017117e01440578086800b00fc0028099000e03ac00080b50106025c085817301b602f2003c03f000a000c38180790c8214fc02480a9008a05bc0f28c9500c90016000809300b6001401f801501d605ac085800c800b00040618023007a000c01d809d00f60184016805716da00ac7d8801b009e093c17382b3012e03d40e44003800200fc00a80b70132022c00c80050006001c01980a1005e02041c480b3239a026c01c4007800202d41058097098e) (ReplayFast.packedGroup 0 0x2000c00386750bea001401f80990e06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457822 : (runProg 6 (evenMask 217) (s2457822,get4 s2457822 0) p2457822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h64 h96 h112 h120 h122 h123 h125 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2457822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3384,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z978,Z1744,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3960,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1216,(R u70 Z1938 70),(R u120 Z2680 120)⟩,⟨⟨(R Z552 u140 140),Z4033,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1395,Z2158,(R u120 Z2836 120)⟩,⟨⟨Z792,Z4118,Z792,Z792⟩,Z1553,Z2276,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,Z1784,Z2573⟩,⟨⟨(R u65 Z409 65),Z3978,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1269,(R u71 Z1999 71),(R Z2721 u181 181)⟩,⟨⟨Z578,Z4052,Z578,Z578⟩,Z1417,Z2201,(R u120 Z2889 120)⟩,⟨⟨Z856,Z4137,Z856,Z856⟩,Z1579,Z2332,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z188,Z3922,Z188,Z188⟩,(R u70 Z1095 70),Z1828,Z2621⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,(R Z1319 u122 122),(R u57 Z2070 57),Z2753⟩,⟨⟨(R u6 Z650 6),Z4070,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2227,(R u57 Z2917 57)⟩,⟨⟨Z897,Z4156,Z897,Z897⟩,(R (R u96 Z1639 96) u128 128),Z2383,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3942,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),Z1883,Z2649⟩,⟨⟨Z504,Z4015,Z504,Z504⟩,Z1365,(R u121 Z2109 121),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z717 71),Z4089,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2243,(R u57 Z2947 57)⟩,⟨Z935,Z1707,(R Z2431 u112 112),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,Z1751,Z2541⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3964 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1226 57),(R u70 Z1946 70),(R u120 Z2684 120)⟩,⟨⟨Z556,Z4038,Z556,Z556⟩,Z1405,(R Z2167 u122 122),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z4123,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1564 96),Z2307,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1795,Z2586⟩,⟨⟨Z421,Z3982,Z421,Z421⟩,(R Z1293 u154 154),(R u71 Z2004 71),Z2730⟩,⟨⟨Z609,Z4056,Z609,Z609⟩,Z1421,Z2209,(R u120 Z2898 120)⟩,⟨⟨Z875,(R Z4141 u112 112),Z875,Z875⟩,(R u96 Z1616 96),Z2361,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3926,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1836,Z2627⟩,⟨⟨Z468,Z4001,Z468,Z468⟩,(R Z1344 u155 155),(R u57 Z2078 57),Z2770⟩,⟨⟨(R u70 Z668 70),Z4075,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1480 u125 125),Z2231,(R u57 Z2921 57)⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,(R u65 Z1676 65),Z2393,Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3946,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),Z1890,Z2656⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,(R Z1373 u123 123),(R Z2138 u170 170),Z2796⟩,⟨⟨(R u71 Z726 71),(R Z4105 u112 112),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1518 96),Z2257,(R u57 Z2951 57)⟩,⟨Z945,Z1721,(R Z2457 u176 176),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z1763,(R Z2563 u178 178)⟩,⟨⟨Z368,Z3968,Z368,Z368⟩,(R u121 Z1251 121),(R u70 Z1951 70),Z2688⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,Z1409,Z2185,Z2845⟩,⟨⟨(R u65 Z832 65),Z4127,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1569 96),(R Z2323 u125 125),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),Z1799,(R Z2592 u122 122)⟩,⟨⟨Z437,Z3986,Z437,Z437⟩,Z1297,(R Z2035 u56 56),Z2739⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1457,(R Z2219 u123 123),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z882,(R Z4146 u112 112),Z882,Z882⟩,(R u96 Z1624 96),Z2372,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3930,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),Z1847,Z2636⟩,⟨⟨Z474,Z4005,Z474,Z474⟩,Z1349,(R u121 Z2093 121),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2235,(R u57 Z2926 57)⟩,⟨Z916,(R u65 Z1684 65),Z2420,Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3950,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1191 96),(R Z1901 u69 69),Z2663⟩,⟨⟨Z521,(R Z4024 u112 112),Z521,Z521⟩,Z1378,(R Z2143 u170 170),Z2817⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1523 96),Z2264,(R u57 Z2955 57)⟩,⟨Z951,Z1727,(R u57 Z2499 57),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3696,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1022,Z1777,(R Z2567 u178 178)⟩,⟨⟨(R u65 Z402 65),Z3974,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1258 121),(R u71 Z1991 71),(R u120 Z2692 120)⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,(R u96 Z1413 96),(R Z2194 u171 171),Z2850⟩,⟨⟨Z840,(R Z4132 u112 112),Z840,Z840⟩,Z1573,(R Z2327 u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,(R u70 Z1086 70),(R Z1824 u164 164),(R Z2616 u179 179)⟩,⟨⟨Z451,Z3993,Z451,Z451⟩,Z1309,(R u120 Z2049 120),(R Z2748 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4066,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2223,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z892,Z4151,Z892,Z892⟩,(R (R u96 Z1635 96) u128 128),(R Z2378 u112 112),Z3178⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3936,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),Z1851,(R Z2644 u123 123)⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,Z1356,(R u121 Z2102 121),Z2786⟩,⟨⟨Z686,Z4084,Z686,Z686⟩,(R u96 Z1509 96),Z2239,(R u121 Z2942 121)⟩,⟨Z928,Z1696,Z2425,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3956,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1200 96),(R u6 Z1918 6),Z2676⟩,⟨⟨Z526,Z4029,Z526,Z526⟩,Z1385,Z2148,Z2824⟩,⟨⟨(R u96 Z768 96),Z4114,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1534,(R Z2271 u112 112),(R u57 Z3002 57)⟩,⟨(R Z974 u148 148),Z1736,(R u121 Z2522 121),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z1745,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3961,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1220 57),(R u70 Z1940 70),Z2681⟩,⟨⟨(R Z553 u140 140),Z4034,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u96 Z1402 96),Z2161,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z795 1),Z4120,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1561 96),Z2303,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,Z1786,Z2579⟩,⟨⟨(R u65 Z411 65),Z3979,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1290 u154 154),(R u71 Z2000 71),(R Z2722 u181 181)⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,(R u96 Z1418 96),Z2203,(R u120 Z2891 120)⟩,⟨⟨Z858,Z4138,Z858,Z858⟩,Z1586,Z2335,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z189,(R Z3923 u112 112),Z189,Z189⟩,(R u70 Z1097 70),Z1830,Z2623⟩,⟨⟨Z460,Z3998,Z460,Z460⟩,(R Z1320 u122 122),(R u57 Z2072 57),Z2758⟩,⟨⟨(R u70 Z661 70),Z4071,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1477 u125 125),Z2228,(R u57 Z2918 57)⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,Z1640,Z2385,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3943,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),Z1884,Z2650⟩,⟨⟨Z506,Z4016,Z506,Z506⟩,(R Z1370 u123 123),Z2112,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2251,(R u57 Z2948 57)⟩,⟨Z937,Z1710,(R Z2432 u112 112),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,Z1752,Z2553⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3965,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1229 57),(R u70 Z1947 70),(R u120 Z2685 120)⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,(R u96 Z1406 96),(R Z2168 u122 122),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z826 65),(R Z4124 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1565 96),Z2311,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1796,(R Z2588 u122 122)⟩,⟨⟨Z424,Z3983,Z424,Z424⟩,(R Z1294 u154 154),Z2005,Z2732⟩,⟨⟨Z610,Z4057,Z610,Z610⟩,(R Z1451 u157 157),Z2211,(R u120 Z2901 120)⟩,⟨⟨Z876,(R Z4142 u112 112),Z876,Z876⟩,(R u96 Z1618 96),Z2362,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3927,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1837,Z2630⟩,⟨⟨Z469,Z4002,Z469,Z469⟩,(R Z1345 u155 155),(R u57 Z2080 57),Z2771⟩,⟨⟨(R u70 Z670 70),Z4076,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2232,(R u57 Z2922 57)⟩,⟨⟨Z905,Z4165,Z905,Z905⟩,(R u65 Z1679 65),Z2394,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3947,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,Z1892,Z2657⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,(R Z1374 u123 123),(R Z2139 u170 170),Z2797⟩,⟨⟨(R u71 Z727 71),Z4106,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1519 96),Z2258,(R u57 Z2952 57)⟩,⟨Z947,Z1722,Z2488,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,Z1773,(R Z2564 u178 178)⟩,⟨⟨(R u1 Z382 1),Z3969,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1252 121),Z1952,Z2689⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,Z1410,(R Z2191 u171 171),Z2846⟩,⟨⟨(R u65 Z834 65),Z4129,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1570 96),Z2324,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1056 u69 69),Z1802,(R Z2593 u122 122)⟩,⟨⟨Z440,Z3988,Z440,Z440⟩,Z1301,Z2038,Z2742⟩,⟨⟨Z619,Z4062,Z619,Z619⟩,Z1459,(R Z2220 u123 123),(R u120 Z2908 120)⟩,⟨⟨Z884,Z4147,Z884,Z884⟩,(R u96 Z1625 96),Z2374,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3933,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),Z1848,Z2639⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,Z1350,(R u121 Z2096 121),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2236,(R u57 Z2927 57)⟩,⟨Z924,(R u65 Z1685 65),Z2421,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3951,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1194 96),(R Z1903 u69 69),Z2667⟩,⟨⟨Z522,Z4025,Z522,Z522⟩,Z1379,Z2144,Z2818⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1525,Z2265,(R u57 Z2956 57)⟩,⟨Z953,Z1730,(R u57 Z2503 57),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1778,Z2568⟩,⟨⟨(R u65 Z403 65),Z3975,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1260 121),(R u71 Z1993 71),Z2693⟩,⟨⟨Z575,Z4048,Z575,Z575⟩,(R u96 Z1414 96),(R Z2195 u171 171),Z2858⟩,⟨⟨Z845,Z4133,Z845,Z845⟩,Z1575,(R Z2328 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3917,Z161,Z161⟩,(R u70 Z1089 70),(R Z1825 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z453,Z3994,Z453,Z453⟩,Z1312,(R Z2059 u112 112),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z4067,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,Z2224,(R u57 Z2914 57)⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,(R (R u96 Z1636 96) u128 128),(R Z2379 u112 112),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3937,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),Z1866,(R Z2645 u123 123)⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,Z1359,(R u121 Z2104 121),Z2787⟩,⟨⟨(R u7 Z703 7),Z4085,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1510 96),Z2240,(R u121 Z2943 121)⟩,⟨Z929,Z1701,Z2427,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3957,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u120 Z1202 120),(R u6 Z1921 6),Z2677⟩,⟨⟨Z527,Z4030,Z527,Z527⟩,Z1389,Z2150,(R u120 Z2833 120)⟩,⟨⟨(R u96 Z771 96),(R Z4115 u112 112),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1546,(R Z2272 u112 112),(R u57 Z3003 57)⟩,⟨(R Z975 u148 148),Z1741,(R u121 Z2523 121),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z1746,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3962,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2682⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,Z1403,(R Z2164 u122 122),(R u120 Z2838 120)⟩,⟨⟨(R Z814 u145 145),Z4121,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1562 96),Z2304,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3897,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,Z1789,Z2580⟩,⟨⟨(R u65 Z412 65),Z3980,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1291 u154 154),(R u71 Z2002 71),Z2727⟩,⟨⟨Z580,Z4054,Z580,Z580⟩,(R u96 Z1419 96),Z2205,(R u120 Z2892 120)⟩,⟨⟨Z860,Z4139,Z860,Z860⟩,(R u96 Z1614 96),Z2341,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z190,(R Z3924 u112 112),Z190,Z190⟩,(R u70 Z1099 70),Z1832,Z2624⟩,⟨⟨Z463,(R Z3999 u112 112),Z463,Z463⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2759⟩,⟨⟨(R u70 Z664 70),Z4072,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),Z2229,(R u57 Z2919 57)⟩,⟨⟨Z900,Z4159,Z900,Z900⟩,(R u65 Z1670 65),Z2388,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3944,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),Z1886,Z2651⟩,⟨⟨Z507,Z4017,Z507,Z507⟩,(R Z1371 u123 123),Z2117,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2252,(R u57 Z2949 57)⟩,⟨Z939,Z1715,(R Z2433 u112 112),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,Z1754,Z2560⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3966,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1246 121),(R u70 Z1949 70),(R u120 Z2686 120)⟩,⟨⟨Z560,(R Z4040 u112 112),Z560,Z560⟩,(R u96 Z1407 96),(R Z2169 u122 122),Z2843⟩,⟨⟨(R u65 Z828 65),Z4125,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1566 96),Z2315,(R u64 Z3058 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,Z1797,(R Z2589 u122 122)⟩,⟨⟨Z431,Z3984,Z431,Z431⟩,(R Z1295 u154 154),Z2011,Z2733⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,Z1455,Z2214,(R u120 Z2904 120)⟩,⟨⟨Z878,(R Z4144 u112 112),Z878,Z878⟩,(R u96 Z1619 96),Z2363,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3928,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,Z1839,Z2632⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,(R Z1346 u155 155),(R u57 Z2081 57),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z673 70),Z4078,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,Z2233,(R u57 Z2923 57)⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,(R u65 Z1681 65),Z2399,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3948,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,Z1895,Z2661⟩,⟨⟨Z516,Z4022,Z516,Z516⟩,Z1375,(R Z2140 u170 170),Z2804⟩,⟨⟨(R u71 Z729 71),Z4107,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1520 96),Z2259,(R u57 Z2953 57)⟩,⟨Z949,Z1724,(R u57 Z2490 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1774,(R Z2565 u178 178)⟩,⟨⟨(R u65 Z396 65),Z3970,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1255 121),(R u7 Z1976 7),(R u120 Z2690 120)⟩,⟨⟨Z566,Z4045,Z566,Z566⟩,Z1411,(R Z2192 u171 171),Z2847⟩,⟨⟨(R u65 Z835 65),Z4130,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1571,(R Z2325 u125 125),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1065 6),(R Z1820 u164 164),Z2594⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,Z1303,(R u120 Z2040 120),Z2745⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,Z1460,(R Z2221 u123 123),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z886,Z4148,Z886,Z886⟩,(R u96 Z1627 96),(R Z2376 u112 112),(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3934,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),Z1849,(R Z2641 u123 123)⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,Z1353,(R u121 Z2098 121),Z2784⟩,⟨⟨(R u70 Z679 70),(R Z4082 u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2237,(R u57 Z2928 57)⟩,⟨Z925,Z1687,Z2422,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3952,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1196 120),(R Z1904 u69 69),(R u120 Z2674 120)⟩,⟨⟨Z524,Z4026,Z524,Z524⟩,Z1383,Z2145,Z2819⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,Z1526,Z2269,(R u57 Z3000 57)⟩,⟨(R Z972 u148 148),Z1731,(R u121 Z2516 121),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,Z1780,Z2570⟩,⟨⟨(R u65 Z405 65),Z3976,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),(R u71 Z1994 71),Z2697⟩,⟨⟨Z576,Z4049,Z576,Z576⟩,Z1415,(R Z2196 u171 171),(R u120 Z2886 120)⟩,⟨⟨Z847,Z4134,Z847,Z847⟩,Z1576,Z2329,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨Z163,Z3918,Z163,Z163⟩,(R u70 Z1091 70),Z1826,(R Z2619 u179 179)⟩,⟨⟨Z454,Z3995,Z454,Z454⟩,(R Z1317 u122 122),Z2064,(R Z2751 u125 125)⟩,⟨⟨(R Z630 u69 69),Z4068,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1468,Z2225,(R u57 Z2915 57)⟩,⟨⟨Z895,Z4153,Z895,Z895⟩,(R (R u96 Z1637 96) u128 128),(R Z2381 u112 112),Z3204⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3938,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1880,(R Z2646 u123 123)⟩,⟨⟨Z501,Z4013,Z501,Z501⟩,Z1360,(R u121 Z2106 121),Z2788⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1511 96),Z2241,(R u121 Z2944 121)⟩,⟨Z931,Z1704,(R Z2429 u112 112),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3958,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1924 6),(R u120 Z2678 120)⟩,⟨⟨(R Z550 u140 140),Z4031,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1390,Z2154,(R u120 Z2834 120)⟩,⟨⟨(R u96 Z777 96),Z4116,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1547,(R Z2274 u112 112),(R u57 Z3010 57)⟩,⟨(R Z976 u148 148),Z1742,(R u121 Z2525 121),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,Z1748,Z2537⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3963 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2683⟩,⟨⟨Z555,Z4037,Z555,Z555⟩,Z1404,(R Z2166 u122 122),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),Z4122,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1563 96),Z2306,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3898,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,Z1794,Z2583⟩,⟨⟨Z417,Z3981,Z417,Z417⟩,(R Z1292 u154 154),(R u71 Z2003 71),Z2729⟩,⟨⟨Z607,(R Z4055 u112 112),Z607,Z607⟩,(R u96 Z1420 96),Z2207,(R u120 Z2897 120)⟩,⟨⟨Z873,(R Z4140 u112 112),Z873,Z873⟩,(R u96 Z1615 96),Z2360,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3925,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1833,Z2626⟩,⟨⟨Z466,(R Z4000 u112 112),Z466,Z466⟩,Z1322,(R u57 Z2076 57),Z2760⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),Z2230,(R u57 Z2920 57)⟩,⟨⟨Z902,Z4160,Z902,Z902⟩,(R u65 Z1673 65),Z2389,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3945,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),Z1889,Z2655⟩,⟨⟨Z510,Z4018,Z510,Z510⟩,(R Z1372 u123 123),Z2132,(R u120 Z2794 120)⟩,⟨⟨(R u71 Z723 71),Z4104,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2253,(R u57 Z2950 57)⟩,⟨Z942,Z1720,(R u64 Z2455 64),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z1760,(R Z2562 u178 178)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3967,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1249 121),(R u70 Z1950 70),Z2687⟩,⟨⟨Z563,Z4041,Z563,Z563⟩,(R u96 Z1408 96),Z2170,Z2844⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1567 96),Z2317,(R u64 Z3059 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),Z1798,(R Z2591 u122 122)⟩,⟨⟨Z433,Z3985,Z433,Z433⟩,Z1296,Z2016,Z2736⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1456,(R Z2217 u123 123),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z880,(R Z4145 u112 112),Z880,Z880⟩,(R u96 Z1621 96),Z2365,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3929,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1110,Z1841,Z2633⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R Z1347 u155 155),(R u57 Z2083 57),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z674 70),Z4079,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,Z2234,(R u57 Z2924 57)⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,(R u65 Z1682 65),Z2419,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3949,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1187 u32 32) u56 56),(R Z1900 u69 69),Z2662⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,Z1377,(R Z2141 u170 170),Z2806⟩,⟨⟨(R u71 Z730 71),Z4108,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1522 96),Z2263,(R u57 Z2954 57)⟩,⟨Z950,Z1725,(R u57 Z2493 57),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,Z1003,Z1775,(R Z2566 u178 178)⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1257 121),(R u71 Z1988 71),(R u120 Z2691 120)⟩,⟨⟨Z569,Z4046,Z569,Z569⟩,(R u96 Z1412 96),(R Z2193 u171 171),Z2849⟩,⟨⟨(R u65 Z837 65),Z4131,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1572,(R Z2326 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R Z1823 u164 164),(R Z2615 u179 179)⟩,⟨⟨Z450,Z3992,Z450,Z450⟩,Z1307,(R u120 Z2043 120),(R Z2747 u125 125)⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,Z1462,(R Z2222 u123 123),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z889,Z4150,Z889,Z889⟩,(R u96 Z1634 96),(R Z2377 u112 112),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3935,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),Z1850,(R Z2642 u123 123)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,Z1354,(R u121 Z2100 121),Z2785⟩,⟨⟨Z682,Z4083,Z682,Z682⟩,(R u96 Z1508 96),Z2238,(R (R u57 Z2929 57) u185 185)⟩,⟨Z926,Z1693,Z2424,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3955,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1912 6),Z2675⟩,⟨⟨Z525,Z4027,Z525,Z525⟩,Z1384,Z2147,Z2823⟩,⟨⟨Z746,Z4113,Z746,Z746⟩,Z1532,(R Z2270 u112 112),(R u57 Z3001 57)⟩,⟨(R Z973 u148 148),Z1733,(R u121 Z2519 121),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3854,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,Z1783,Z2571⟩,⟨⟨(R u65 Z408 65),Z3977,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1263,(R u71 Z1997 71),Z2700⟩,⟨⟨Z577,Z4051,Z577,Z577⟩,Z1416,Z2200,(R u120 Z2888 120)⟩,⟨⟨Z854,Z4135,Z854,Z854⟩,Z1578,Z2330,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z187,Z3920,Z187,Z187⟩,(R u70 Z1093 70),Z1827,(R Z2620 u179 179)⟩,⟨⟨Z457,Z3996,Z457,Z457⟩,(R Z1318 u122 122),(R u57 Z2067 57),(R Z2752 u125 125)⟩,⟨⟨(R Z631 u69 69),(R Z4069 u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1471,Z2226,(R u57 Z2916 57)⟩,⟨⟨Z896,Z4155,Z896,Z896⟩,(R (R u96 Z1638 96) u128 128),Z2382,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3940,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1881,Z2647⟩,⟨⟨Z503,Z4014,Z503,Z503⟩,Z1362,(R u121 Z2107 121),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z714 71),Z4088,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2242,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z933,Z1705,(R Z2430 u112 112),(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z315,Z3959,Z315,Z315⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1935 70),(R u120 Z2679 120)⟩,⟨⟨(R Z551 u140 140),Z4032,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1391,Z2156,(R u120 Z2835 120)⟩,⟨⟨(R Z787 u112 112),Z4117,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1550,(R Z2275 u112 112),(R u57 Z3011 57)⟩,⟨(R Z977 u148 148),Z1743,(R u121 Z2528 121),Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457822 ok2457822)
