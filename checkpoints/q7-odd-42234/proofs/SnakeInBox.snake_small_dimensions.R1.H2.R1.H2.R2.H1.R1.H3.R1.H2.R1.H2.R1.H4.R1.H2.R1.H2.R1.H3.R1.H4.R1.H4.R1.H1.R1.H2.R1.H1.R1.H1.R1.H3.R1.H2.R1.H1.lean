import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2457890 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153052362330144944) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 3391851) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187757) (lf 16912449622) (lf 106115557187757) (lf 106115557187757)) (lf 52233044189211)) (node (node (lf 9961593105864873607174) (lf 140754603065566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 1089620) (lf 129204227498147) (lf 129204227498147)) (lf 96718788228421268019740704) (lf 140202699612367)) (node (node (lf 13745439023113) (lf 3195157) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 12483436602) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 1071984270166769830)) (node (node (lf 86441664369572614550798358) (lf 3178813) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 68726792478797))) (node (node (node (lf 1597603) (lf 2072757) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 3539315) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298023808194401697948) (lf 128658162139236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122060556427418)) (node (node (lf 1319057) (lf 14167680481138641207360) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 17046683653) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 141302345474209)) (node (node (lf 32437539397651) (lf 3178789) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834789) (lf 16643981329) (lf 33538661834789) (lf 33538661834789)) (lf 12175256455500821782594) (lf 15638257893)) (node (node (lf 87045020344130017658339344) (lf 3195205) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 5704933443) (lf 15906676909))) (node (node (node (lf 1122439) (lf 8523833435) (lf 1122439) (lf 1122439)) (node (lf 57728185999399) (lf 3506557) (lf 57728185999399) (lf 57728185999399)) (lf 69823216705583) (lf 68725718556701)) (node (node (lf 84672462880915) (lf 17248821441) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 12886007872) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 106993846205060452603936802)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 125354526933016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497035) (lf 15638012073)) (node (node (lf 2885984291) (lf 3473751) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550600218) (lf 123158187999296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12544200348022960848916) (lf 16040943791))) (node (node (node (lf 1286289) (lf 17249050845) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 1187973) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866551) (lf 69825498701911)) (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 15704580202) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 15906676901)) (node (node (lf 12684894365) (lf 3473717) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023607) (lf 126455112319016) (lf 66524816023607) (lf 66524816023607)) (lf 5436465227) (lf 109411845445267746617638954)) (node (node (lf 29140078338083) (lf 3514795) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723839311931) (lf 139651399532616) (lf 68723839311931) (lf 68723839311931)) (lf 5839069209) (lf 16040960209)))) (node (node (node (node (lf 286739) (lf 1153051262549885104) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 3178861) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665309) (lf 126458467762266) (lf 103916399665309) (lf 103916399665309)) (lf 52232909905995)) (node (node (lf 1302663) (lf 140203706269886) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 14630821978) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389105) (lf 1144036915530023070)) (node (node (lf 88520954929301) (lf 3227927) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 13422960712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595131529) (lf 66527500755045)) (node (node (lf 14966595743) (lf 3309887) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (lf 12396576851988690042896) (lf 13429720636300764741676))) (node (node (node (lf 172037) (lf 70926621024313) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 3424633) (lf 127005875298467) (lf 127005875298467)) (node (lf 1564735) (lf 128658296356966) (lf 1564735) (lf 1564735)) (lf 1810525)) (node (node (lf 1543675923) (lf 141304358969569) (lf 1543675923) (lf 1543675923)) (node (lf 90673421238059478307651620) (lf 1187975) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4765294659) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3309861) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 17046683665) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509478091) (lf 15638257865)) (node (node (lf 106113677910169) (lf 3162443) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433594008) (lf 119859250413626) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 5839151123) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 8255135803) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 3408255) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 96111964126363120197550110) (lf 139103322218715)) (node (node (lf 29139004497941) (lf 3195139) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 1106004) (lf 7449485359) (lf 7449485359)) (lf 55531042086981) (lf 59930430971941)) (node (node (lf 4093878299) (lf 3457325) (lf 4093878299) (lf 4093878299)) (node (lf 104465954168998) (lf 138548666662936) (lf 104465954168998) (lf 104465954168998)) (lf 14027432139) (lf 61030211084387)) (node (node (lf 3422871587) (lf 3359067) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559963) (lf 136352327729216) (lf 105016045559963) (lf 105016045559963)) (lf 52232641470487) (lf 17114718415))) (node (node (node (lf 1417349) (lf 1153060608667254972) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 11275378728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 69825364451415)) (node (node (lf 47832446984211) (lf 3244301) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 16912539772) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 61029808365639)) (node (node (lf 14832607389) (lf 3408183) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542185) (lf 139649252048936) (lf 35737953542185) (lf 35737953542185)) (lf 6375989323) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 3424613) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860077) (lf 15301640276) (lf 68723570860077) (lf 68723570860077)) (lf 6510256153) (lf 16040927409)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 3285391) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138589) (lf 139652607492186) (lf 106115557138589) (lf 106115557138589)) (lf 104576584825608357357895706)) (node (node (lf 1695903) (lf 70927023841345) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 15301910628) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 123710025212113)) (node (node (lf 101715631349897) (lf 3195163) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 1187926) (lf 3557187603) (lf 3557187603)) (lf 1044945627757707400) (lf 66527500754985)) (node (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 119858981978166) (lf 136901614297241) (lf 136901614297241)) (lf 15101206735) (lf 15906726093))) (node (node (node (lf 1220741) (lf 17249018041) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 3539321) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 35738356211759) (lf 136355146301546) (lf 35738356211759) (lf 35738356211759)) (lf 68725718605909)) (node (node (lf 1812127763) (lf 141304358772929) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 11275395112) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 7181475939)) (node (node (lf 120407194837147) (lf 3309863) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 123705863938201) (lf 3211601) (lf 123705863938201) (lf 123705863938201)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (lf 5704933397) (lf 69826438324303))) (node (node (node (lf 7379382255801213173892) (lf 70926889492541) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 3539327) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117051) (lf 139103322218701)) (node (node (lf 83418980732527781374738436) (lf 3293443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 14630838362) (lf 4228243495) (lf 4228243495)) (lf 125907571876035) (lf 13134550210374361710628)) (node (node (lf 4093878293) (lf 3260721) (lf 4093878293) (lf 4093878293)) (node (lf 104465886920854) (lf 102265856147496) (lf 104465886920854) (lf 104465886920854)) (lf 14027432133) (lf 59930565173291)) (node (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466222637210) (lf 13422477384) (lf 104466222637210) (lf 104466222637210)) (lf 6510272597) (lf 131407411994799))) (node (node (node (lf 918828892453732484) (lf 69826438225983) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 12214902838) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751483038) (lf 69825364418639)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 10201735192) (lf 35737416605737) (lf 35737416605737)) (lf 127007083520195) (lf 13208337187768711561254)) (node (node (lf 4228128799) (lf 3522871) (lf 4228128799) (lf 4228128799)) (node (lf 66524279119913) (lf 109963242962996) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 130857723322538)) (node (node (lf 99517145063587) (lf 3359079) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311925) (lf 16912449620) (lf 68723839311925) (lf 68723839311925)) (lf 8120967241) (lf 15906709681)))) (node (node (node (node (lf 1335431) (lf 2072825) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 3391859) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971885) (lf 136354475212896) (lf 139100905971885) (lf 139100905971885)) (lf 122610379350171)) (node (node (lf 270353) (lf 70926889590881) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 15704563818) (lf 4094009387) (lf 4094009387)) (lf 106115288670369) (lf 123710025113761)) (node (node (lf 828746454143238280) (lf 3178785) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840803) (lf 15301640209) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 1318945) (lf 3391811) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 128655075131446) (lf 101716973658265) (lf 101716973658265)) (lf 15101206729) (lf 139104127639757))) (node (node (node (lf 73735) (lf 8389615723) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 3391869) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (lf 68725987057749)) (node (node (lf 82814444134824463330082835) (lf 141304224555201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 12214919222) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3457321) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 10201235480) (lf 30239992635415) (lf 30239992635415)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 8264866511433774596240) (lf 3424597) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638576115739) (lf 109964048269376) (lf 34638576115739) (lf 34638576115739)) (lf 6241820741) (lf 13503516619794991923246))) (node (node (node (lf 630801) (lf 14020102025499227422780) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 1105925) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117039) (lf 1135030266232406172)) (node (node (lf 702645114753925252) (lf 3449251) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879702695) (lf 15301927012) (lf 11879702695) (lf 11879702695)) (lf 8412634141899923931268) (lf 15638241477)) (node (node (lf 10537361557) (lf 3227955) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813337) (lf 11274993704) (lf 31339772813337) (lf 31339772813337)) (lf 15906480325) (lf 61030076604459)) (node (node (lf 93469629776035) (lf 3277151) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 126457259802696) (lf 1548349) (lf 1548349)) (lf 6510272585) (lf 140203773452463))) (node (node (node (lf 253959) (lf 14093889002892771967038) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 12885991488) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260913) (lf 140202833862875)) (node (node (lf 711652314142883974) (lf 3293455) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 12080783412) (lf 11879702701) (lf 11879702701)) (lf 1035941177416278150) (lf 128108608413863)) (node (node (lf 6375596059) (lf 3359035) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023577) (lf 123157382692916) (lf 66524816023577) (lf 66524816023577)) (lf 16040730831) (lf 1941613)) (node (node (lf 6641602578041397330052) (lf 3539303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810909) (lf 15301640278) (lf 68723570810909) (lf 68723570810909)) (lf 12691792315561036808216) (lf 17248886961))))) (node (node (node (node (node (lf 155655) (lf 1071986469257216176) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 3441003) (lf 1368103) (lf 1368103)) (node (lf 106115557187741) (lf 17046683734) (lf 106115557187741) (lf 106115557187741)) (lf 51133398278219)) (node (node (lf 1302673) (lf 140754603065534) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 704517) (lf 129205167038635) (lf 129205167038635)) (lf 96718788228420168508112928) (lf 140202699612319)) (node (node (lf 2214797333) (lf 3227925) (lf 2214797333) (lf 2214797333)) (node (lf 11879686313) (lf 12885426193) (lf 11879686313) (lf 11879686313)) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 10805829787) (lf 3277117) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 68726792478765))) (node (node (node (lf 873787397950718084) (lf 1876149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 3252619) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808194401632412) (lf 136354743648356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999920078253801626)) (node (node (lf 1450129) (lf 17249067261) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 17046741118) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 1153045214564942032)) (node (node (lf 50029725442067) (lf 3195173) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661834773) (lf 16644186232) (lf 33538661834773) (lf 33538661834773)) (lf 12175328513094859710530) (lf 128108608659657)) (node (node (lf 87046200935750735069642768) (lf 3342661) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614182553) (lf 109963645616186) (lf 136901614182553) (lf 136901614182553)) (lf 5704933395) (lf 16980484301))) (node (node (node (lf 1237127) (lf 8523833403) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 3539325) (lf 57727649128485) (lf 57727649128485)) (lf 69823216705567) (lf 105180088500219139439820828)) (node (node (lf 1220629) (lf 9482770506747171569856) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 13422362631) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 1876069)) (node (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 126454038577176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241755205) (lf 136904835670185)) (node (node (lf 3422855203) (lf 3490135) (lf 3422855203) (lf 3422855203)) (node (lf 94905178115550791936065562) (lf 125357211287616) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6376054855) (lf 17114718439))) (node (node (node (lf 1417361) (lf 16980484317) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 10200743941) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 69825498701903)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 16643981319) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3506485) (lf 14832378013) (lf 14832378013)) (node (lf 31339772715033) (lf 128654135607336) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 109412288176133265261412394)) (node (node (lf 55528894275619) (lf 3195235) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504365) (lf 704596) (lf 33539064504365) (lf 33539064504365)) (lf 8120885273) (lf 16040960177)))) (node (node (node (node (lf 548883) (lf 1007715) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 3195245) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021037) (lf 128657491050586) (lf 139100906021037) (lf 139100906021037)) (lf 52232909905947)) (node (node (lf 1433735) (lf 2105473) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 15033171973) (lf 129205167022243) (lf 129205167022243)) (lf 106115691389089) (lf 1843297)) (node (node (lf 88520954929289) (lf 3277079) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 688145) (lf 3691421747) (lf 3691421747)) (lf 1044949476249747652) (lf 57731273498697)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (lf 114912858317001) (lf 13429788191944845393964))) (node (node (node (lf 303109) (lf 8658034745) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 3449251) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (lf 53332555817045)) (node (node (lf 1812111379) (lf 141304358969537) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 10200743943) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 1153045214564843680)) (node (node (lf 10404224882845128286226) (lf 3162407) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 17046839422) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410282221763) (lf 15638257833)) (node (node (lf 123705863954585) (lf 3195211) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150418326558640242840) (lf 123157785346106) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 6107586627) (lf 69826438324327))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405495) (lf 123709890977949)) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 704519) (lf 3154468903) (lf 3154468903)) (lf 97926090784102505085681668) (lf 59930162274341)) (node (node (lf 6241361947) (lf 3178801) (lf 6241361947) (lf 6241361947)) (node (lf 104465954168982) (lf 139648178307096) (lf 104465954168982) (lf 104465954168982)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 6644097059) (lf 3391835) (lf 6644097059) (lf 6644097059)) (node (lf 103916399583387) (lf 138551351017536) (lf 103916399583387) (lf 103916399583387)) (lf 47834326425623) (lf 17114718383))) (node (node (node (lf 1417373) (lf 2089087) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 12080021509) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 52232909938719)) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 17046683655) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98530627489893313900199942) (lf 61029808365607)) (node (node (lf 1302559) (lf 3424567) (lf 1302559) (lf 1302559)) (node (lf 35737953542169) (lf 100067638165556) (lf 35737953542169) (lf 35737953542169)) (lf 7449731147) (lf 130307900137643)) (node (node (lf 55528894341157) (lf 3457381) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860061) (lf 15435874388) (lf 68723570860061) (lf 68723570860061)) (lf 8120868937) (lf 16040730801)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 3309935) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472885) (lf 125359358771296) (lf 139101174472885) (lf 139101174472885)) (lf 104576584816600607743361050)) (node (node (lf 1695919) (lf 70927023808609) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 15435874309) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 141302345490653)) (node (node (lf 6789122479188201341064) (lf 3244315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 14630469649) (lf 3959873587) (lf 3959873587)) (lf 1044949476249747592) (lf 57731273269289)) (node (node (lf 14966579351) (lf 3473729) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 123157516910646) (lf 106115288703145) (lf 106115288703145)) (lf 123709085556937) (lf 15906726061))) (node (node (node (lf 1351813) (lf 16712016057) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 3187075) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 138554169589866) (lf 35738356211743) (lf 35738356211743)) (lf 51133398294557)) (node (node (lf 3422740499) (lf 17249050873) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 12080021511) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3375401) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 102264782405656) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 16712016101)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399027) (lf 136351925076026) (lf 34638710399027) (lf 34638710399027)) (lf 51132995625029) (lf 69826438324271))) (node (node (node (lf 7379454313395251101828) (lf 68726792364093) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 3178881) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 139103322218653)) (node (node (lf 86321931657363) (lf 3326211) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 15033171975) (lf 7449468967) (lf 7449468967)) (lf 125907840311491) (lf 13134568224772871192612)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 59930564976683)) (node (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 119860189937736) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839167561) (lf 140203773485263))) (node (node (node (lf 253969) (lf 14093889002893577404510) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 12482723845) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588483047582) (lf 69825364418591)) (node (node (lf 100615582834835) (lf 3211535) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 11274616849) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127007486189767) (lf 13208364209916567142438)) (node (node (lf 6375612447) (lf 3178809) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119897) (lf 12080283700) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 125905424130211) (lf 3408231) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311917) (lf 17046683732) (lf 68723839311917) (lf 68723839311917)) (lf 6510157849) (lf 17248919761)))) (node (node (node (node (lf 1597575) (lf 2040037) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 3424627) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905971869) (lf 138553498501216) (lf 139100905971869) (lf 139100905971869)) (lf 121510733373595)) (node (node (lf 401425) (lf 70926889590849) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 16643981317) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 141302345490593)) (node (node (lf 828750302635278472) (lf 3211553) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840787) (lf 15435874321) (lf 3959840787) (lf 3959840787)) (lf 58829174300739) (lf 66527500509225)) (node (node (lf 35736342749209) (lf 3424579) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280857) (lf 136351656640566) (lf 136901614280857) (lf 136901614280857)) (lf 8265082710607389065360) (lf 139104127639725))) (node (node (node (lf 188423) (lf 8389615707) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 3416479) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148527) (lf 139654889193596) (lf 34638576148527) (lf 34638576148527)) (lf 68725987057741)) (node (node (lf 10134659219) (lf 17249018081) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 12482723847) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 10201251864) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 8265006124671624773776) (lf 3490133) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638576050203) (lf 12885590080) (lf 34638576050203) (lf 34638576050203)) (lf 6241820693) (lf 16040943847))) (node (node (node (lf 368669) (lf 14020088513050138345532) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 1089543) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117023) (lf 1826911)) (node (node (lf 810733704834072708) (lf 3482023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819243183) (lf 15435874311) (lf 12819243183) (lf 12819243183)) (lf 1026930679425286276) (lf 15638241445)) (node (node (lf 12684861595) (lf 3375413) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136309) (lf 119858042454056) (lf 66524279136309) (lf 66524279136309)) (lf 15906611405) (lf 58830516477995)) (node (node (lf 1351717) (lf 3318163) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 128656283091016) (lf 35738222026805) (lf 35738222026805)) (lf 8120967255) (lf 9372022478413690945710))) (node (node (node (lf 647175) (lf 14093884496544365527102) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 13422362629) (lf 102816082665643) (lf 102816082665643)) (lf 96716463925156082222497824) (lf 123710025195679)) (node (node (lf 819742003734659206) (lf 3326223) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783081) (lf 12214255633) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177349128326) (lf 131407143297191)) (node (node (lf 4228112407) (lf 3391803) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 125356405981236) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 8412490009117514285188) (lf 3228009) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95507501207548606221221916) (lf 15435874390) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1794139) (lf 15638077617))))) (node (node (node (node (node (lf 286727) (lf 1153052362329948336) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 3457387) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472891) (lf 123159932829786) (lf 139101174472891) (lf 139101174472891)) (lf 51133398278171)) (node (node (lf 1433745) (lf 140754602934462) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 1089622) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421873) (lf 1008928926708908190)) (node (node (lf 3825410069) (lf 3277077) (lf 3825410069) (lf 3825410069)) (node (lf 12953460909) (lf 12886089792) (lf 12953460909) (lf 12953460909)) (lf 114912455614601) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3162431) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 138555109966004) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 3375481) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298010295745849426076) (lf 138553766936676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 120960977551514)) (node (node (lf 1712273) (lf 141304359002337) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 139271) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 1013431976714698912)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 16912449553) (lf 29140480991253) (lf 29140480991253)) (lf 12175328519692063703115) (lf 128108608659625)) (node (node (lf 88521357631641) (lf 3211591) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084382990303170461848) (lf 12482936890) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6107619411) (lf 16980484269))) (node (node (node (lf 1368199) (lf 8255266907) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672815) (lf 105181121531399715726917660)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 13422878792) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 59930162520133)) (node (node (lf 2214830107) (lf 3309867) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091751) (lf 128653061865496) (lf 105015777091751) (lf 105015777091751)) (lf 7315497029) (lf 9150634525732254580904)) (node (node (lf 6644080675) (lf 3227993) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124557991190806554) (lf 126456722931776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6376054807) (lf 16040911055))) (node (node (node (lf 1679505) (lf 16980484285) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 10201636888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866527) (lf 69825498701855)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 16644104312) (lf 12819226791) (lf 12819226791)) (lf 56630151012419) (lf 1892455)) (node (node (lf 12684861589) (lf 3522869) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 136350717116456) (lf 66524279136297) (lf 66524279136297)) (lf 7449747535) (lf 109412288167125515646877738)) (node (node (lf 29140078370853) (lf 3375461) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504349) (lf 14630469716) (lf 33539064504349) (lf 33539064504349)) (lf 6510256201) (lf 17248936169)))) (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 3309933) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021021) (lf 136354072559706) (lf 139100906021021) (lf 139100906021021)) (lf 104576584825608357357961290)) (node (node (lf 1695879) (lf 70927023841401) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 15033475168) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744825) (lf 6510338141)) (node (node (lf 101715631349911) (lf 3490073) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 1187924) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 12214501430) (lf 101717107875993) (lf 101717107875993)) (lf 123709085573321) (lf 15906726117))) (node (node (node (lf 565253) (lf 1693423836756508728) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 3473785) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356244511) (lf 138553901154406) (lf 35738356244511) (lf 35738356244511)) (lf 68725987057755)) (node (node (lf 3422724115) (lf 17249067233) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 10201653272) (lf 11611234469) (lf 11611234469)) (lf 5033746499) (lf 1153045214430625952)) (node (node (lf 10404368998033204142098) (lf 3211559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 92369177608216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 123708011454623) (lf 3342667) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433495704) (lf 125356808634426) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6107586579) (lf 61030076833871))) (node (node (node (lf 110512261243017) (lf 70926889607277) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 3473791) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405487) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3227907) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 1106006) (lf 4228243499) (lf 4228243499)) (lf 97926681079912863791333380) (lf 13134568226422340206660)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (node (lf 101167352037526) (lf 98967321215016) (lf 101167352037526) (lf 101167352037526)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 3422904355) (lf 3440987) (lf 3422904355) (lf 3422904355)) (node (lf 105015911211163) (lf 139650862661696) (lf 105015911211163) (lf 105015911211163)) (lf 52232641372183) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 70927023726655) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 12080685108) (lf 1400875) (lf 1400875)) (lf 9371810785588751548590) (lf 69825364451407)) (node (node (lf 84022336846697872777953286) (lf 3293453) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 17046757502) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 13208364209916567371846)) (node (node (lf 2214846491) (lf 3473719) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023605) (lf 102266661453876) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 131407411765419)) (node (node (lf 88253503491431971867082756) (lf 3506533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221977645) (lf 15704342612) (lf 35738221977645) (lf 35738221977645)) (lf 5704851481) (lf 17248919785)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 3482023) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472877) (lf 126458870415456) (lf 139101174472877) (lf 139101174472877)) (lf 104576584825607806998102042)) (node (node (lf 927837191354318982) (lf 70927023808577) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 15436128358) (lf 3288703019) (lf 3288703019)) (lf 106115557105825) (lf 123710025212065)) (node (node (lf 720660063086346376) (lf 3277083) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405347) (lf 15033171985) (lf 3691405347) (lf 3691405347)) (lf 1044949476249731208) (lf 66527500738633)) (node (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 125356540198966) (lf 106115288703129) (lf 106115288703129)) (lf 14027432137) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 140754200363192) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (node (lf 69823350956087) (lf 139653681234026) (lf 69823350956087) (lf 69823350956087)) (lf 68725718605901)) (node (node (lf 3422773267) (lf 17249050849) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 12080701492) (lf 12685025453) (lf 12685025453)) (lf 97322144410151951708749891) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3408169) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 15638241481)) (node (node (lf 123708011454617) (lf 3375445) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064487979) (lf 138550948364346) (lf 33539064487979) (lf 33539064487979)) (lf 51132995624981) (lf 69826438291535))) (node (node (node (lf 237585) (lf 14020102025499227553884) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 3211649) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 1008927827197264028)) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 15033491552) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 13134568226422339960868)) (node (node (lf 6241624093) (lf 3162419) (lf 6241624093) (lf 6241624093)) (node (lf 35737953558581) (lf 109962437656616) (lf 35737953558581) (lf 35737953558581)) (lf 15906513101) (lf 61030076801099)) (node (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (node (lf 103366643761306) (lf 123158724870216) (lf 103366643761306) (lf 103366643761306)) (lf 8120885333) (lf 140203773485231))) (node (node (node (lf 385041) (lf 14093889002893577404478) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 12483338298) (lf 58827831861283) (lf 58827831861283)) (lf 9371806279240076607646) (lf 105784551419033653416149022)) (node (node (lf 100615985504407) (lf 3244303) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 11275477032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 2080595991) (lf 3211577) (lf 2080595991) (lf 2080595991)) (node (lf 35737953443865) (lf 12080300084) (lf 35737953443865) (lf 35737953443865)) (lf 14027448519) (lf 129758144315562)) (node (node (lf 99517413531813) (lf 3424615) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311901) (lf 14630469718) (lf 68723839311901) (lf 68723839311901)) (lf 8120967193) (lf 15906513073)))) (node (node (node (node (lf 1335443) (lf 2039989) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 3473779) (lf 127004935774371) (lf 127004935774371)) (node (lf 7084401006900703232156) (lf 139653010145376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610245001371)) (node (node (lf 663569) (lf 70926889394241) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 16644087928) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 141302345474257)) (node (node (lf 828750302635262088) (lf 3277089) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 92484965266054652776169490) (lf 15436226662) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979639883) (lf 13282196222757368004680)) (node (node (lf 53330676293663) (lf 3457347) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 138550679928886) (lf 106115288604825) (lf 106115288604825)) (lf 5839167571) (lf 16980484325))) (node (node (node (lf 319495) (lf 8389615675) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 3441021) (lf 26940786663433) (lf 26940786663433)) (lf 34638576148511) (lf 68725987057693)) (node (node (lf 10403094675) (lf 17249018049) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 12483354682) (lf 15906349229) (lf 15906349229)) (lf 111063963566275) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947542) (lf 119856968712216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436448843) (lf 16712016073)) (node (node (lf 1335331) (lf 3408215) (lf 1335331) (lf 1335331)) (node (lf 94905178124558541550665770) (lf 12885606464) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704818709) (lf 17114718443))) (node (node (node (lf 630829) (lf 14020102025498287898684) (lf 630829) (lf 630829)) (node (lf 101716705222793) (lf 1106053) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309487) (lf 53332690034775)) (node (node (lf 810733705035423876) (lf 3514795) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040468655) (lf 15436144742) (lf 16040468655) (lf 16040468655)) (lf 1026932878448541828) (lf 128108474179749)) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (lf 8707854109071898132676) (lf 109412288176133265261609034)) (node (node (lf 29139809902627) (lf 3342687) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026797) (lf 136352864600136) (lf 35738222026797) (lf 35738222026797)) (lf 6510272537) (lf 16040960233))) (node (node (node (lf 385055) (lf 141304358756543) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 13422862408) (lf 129204361732267) (lf 129204361732267)) (lf 96718788228421268288241712) (lf 140202833862863)) (node (node (lf 1253401) (lf 3490067) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 12215001142) (lf 11879702697) (lf 11879702697)) (lf 1646665) (lf 130857454854342)) (node (node (lf 6375596055) (lf 3440955) (lf 6375596055) (lf 6375596055)) (node (lf 94300641436780481776779288) (lf 126455917625396) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 8412526037914533249156) (lf 3309929) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95509714830349899919622172) (lf 15704342614) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 52233044189267) (lf 17248690353))))) (node (node (node (node (node (lf 548871) (lf 1153052362061512880) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 3506539) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (lf 51133398212635)) (node (node (lf 1695889) (lf 1153061708313116862) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 14630469637) (lf 129204361715875) (lf 129204361715875)) (lf 106115691421857) (lf 1144037465621381278)) (node (node (lf 84626873552489231146975240) (lf 3162391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953460905) (lf 13422362641) (lf 12953460905) (lf 12953460905)) (lf 128107132035269) (lf 1908841)) (node (node (lf 12819112095) (lf 3277119) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 102266795671606) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 68726792429613))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 3408249) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298023808193998979228) (lf 139653278580836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122060489179290)) (node (node (lf 1204243) (lf 17249067257) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 1105937) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 1153045214564941984)) (node (node (lf 50031738740763) (lf 3260709) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 16912621692) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416455883) (lf 16712016103)) (node (node (lf 123705863954589) (lf 3227975) (lf 123705863954589) (lf 123705863954589)) (node (lf 9150449853405433594024) (lf 12482953274) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5839151171) (lf 9298226494919463764140))) (node (node (node (lf 1630343) (lf 8255266875) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216672799) (lf 123709890977997)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 688135) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 59930162520101)) (node (node (lf 1946378261) (lf 3326251) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 136349643374616) (lf 105015642742935) (lf 105015642742935)) (lf 7315628109) (lf 1925227)) (node (node (lf 2886000675) (lf 3277145) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559979) (lf 128655746220096) (lf 105016045559979) (lf 105016045559979)) (lf 52232641470535) (lf 16040911023))) (node (node (node (lf 1286277) (lf 16980353213) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 11274616837) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 52232909938767)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 16912449543) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 61029942616163)) (node (node (lf 14832345237) (lf 3359031) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 138549740404776) (lf 66524279136281) (lf 66524279136281)) (lf 5302214727) (lf 109412288176132714901618730)) (node (node (lf 55528357437477) (lf 3391845) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860085) (lf 15033172052) (lf 68723570860085) (lf 68723570860085)) (lf 8120967253) (lf 16040927441)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 3342701) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138605) (lf 138553095848026) (lf 106115557138605) (lf 106115557138605)) (lf 104576584825608357357961242)) (node (node (lf 1433759) (lf 70927023841377) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 15301640197) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691323553) (lf 106390194929471084095471648)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 704529) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 66527500755017)) (node (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 12214517814) (lf 136901614297257) (lf 136901614297257)) (lf 14027448521) (lf 16980484331))) (node (node (node (lf 1122437) (lf 17249018089) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 3506553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956091) (lf 139653412798566) (lf 69823350956091) (lf 69823350956091)) (lf 51133398294605)) (node (node (lf 5570207763) (lf 17249067201) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 11274616839) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 98966247473176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 106113677893785) (lf 3178833) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405299277976) (lf 126456320278586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5704933445) (lf 61030076833839))) (node (node (node (lf 6198790635083801870468) (lf 70926889492573) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405471) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3260675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 14630469639) (lf 7449468971) (lf 7449468971)) (lf 112713432342723) (lf 13134568226422340206628)) (node (node (lf 6241394717) (lf 3244337) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 100066832859176) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480331) (lf 59930565173323)) (node (node (lf 6644129827) (lf 3473755) (lf 6644129827) (lf 6644129827)) (node (lf 104466222637226) (lf 13422461000) (lf 104466222637226) (lf 104466222637226)) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 1679533) (lf 70927023595583) (lf 1679533) (lf 1679533)) (node (lf 32438747504683) (lf 12214255621) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751548574) (lf 69825364451359)) (node (node (lf 84023517438318590189256710) (lf 3326221) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 10200743953) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 13208364209916567371814)) (node (node (lf 2214846487) (lf 3506487) (lf 2214846487) (lf 2214846487)) (node (lf 31339638497305) (lf 105565196386356) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 130857723322570)) (node (node (lf 88255274378863047984037892) (lf 3539301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977629) (lf 16643981396) (lf 35738221977629) (lf 35738221977629)) (lf 8120868889) (lf 15906709713)))) (node (node (node (node (lf 1204359) (lf 1666398938913718322) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 3359091) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139101174472861) (lf 128657893703776) (lf 139101174472861) (lf 139101174472861)) (lf 122610379350219)) (node (node (lf 139273) (lf 70927023611969) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15704342533) (lf 3020251173) (lf 3020251173)) (lf 141300197728433) (lf 141302345490641)) (node (node (lf 828750302635278484) (lf 3522847) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3691405331) (lf 15033573472) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 66527500738601)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 126456051843126) (lf 136902151184565) (lf 136902151184565)) (lf 15101206733) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 8523849851) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956079) (lf 138555109113976) (lf 69823350956079) (lf 69823350956079)) (lf 68725718605853)) (node (node (lf 5570256915) (lf 17249050817) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 12214255623) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3424553) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680279) (lf 109961363914776) (lf 34638307680279) (lf 34638307680279)) (lf 129207314768067) (lf 15638241449)) (node (node (lf 7084274890716363292816) (lf 3391829) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576115755) (lf 139650460008506) (lf 34638576115755) (lf 34638576115755)) (lf 46734814781461) (lf 69826438291503))) (node (node (node (lf 368657) (lf 14020102025499227553852) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 57349) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117047) (lf 1135028616763637916)) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 15301640199) (lf 11879702699) (lf 11879702699)) (lf 918844288368394372) (lf 15906709733)) (node (node (lf 10805813403) (lf 3195187) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813353) (lf 11274977320) (lf 31339772813353) (lf 31339772813353)) (lf 14832738501) (lf 61030076801067)) (node (node (lf 11476983971) (lf 3342685) (lf 11476983971) (lf 11476983971)) (node (lf 104466155389082) (lf 125357748158536) (lf 104466155389082) (lf 104466155389082)) (lf 5839167513) (lf 140203773452495))) (node (node (node (lf 647185) (lf 14093889002893577273406) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 12885426181) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3260687) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 12080021521) (lf 106114751783085) (lf 106114751783085)) (lf 927851487757353094) (lf 131407277777063)) (node (node (lf 4228112411) (lf 3277113) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023593) (lf 119858847760436) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 130857655943338)) (node (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 15033172054) (lf 68723570810925) (lf 68723570810925)) (lf 8120770585) (lf 17248886993)))) (node (node (node (node (lf 1597587) (lf 2072805) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 3506547) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808194401697964) (lf 126459138850916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122060556427466)) (node (node (lf 1187977) (lf 70926620958785) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 16912523388) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 123709890896033)) (node (node (lf 1269787) (lf 3522851) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 15704342545) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 13282196222757233557544)) (node (node (lf 53330676293657) (lf 3178821) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 139650191573046) (lf 136902151184553) (lf 136902151184553)) (lf 6107603027) (lf 15906676941))) (node (node (node (lf 581639) (lf 8523833451) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 3473789) (lf 57727649128487) (lf 57727649128487)) (lf 69823216705591) (lf 68725718556749)) (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12885426183) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437233557518980268054) (lf 123155503644696) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5167996997) (lf 16712016041)) (node (node (lf 2617548835) (lf 3424599) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665754) (lf 119859653066816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51132995510293) (lf 16040943823))) (node (node (node (lf 9887797121271134814212) (lf 17249050861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 1089553) (lf 128105521225897) (lf 128105521225897)) (lf 105015911309471) (lf 69825498701915)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 15704342535) (lf 11745452199) (lf 11745452199)) (lf 1026932878649892996) (lf 15906676933)) (node (node (lf 10805813397) (lf 3424565) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558553) (lf 125355600674856) (lf 35737953558553) (lf 35737953558553)) (lf 1695823) (lf 109412288176133265261609002)) (node (node (lf 55528088969251) (lf 3490145) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026781) (lf 138551887888456) (lf 35738222026781) (lf 35738222026781)) (lf 8120885321) (lf 17248936173))) (node (node (node (lf 647215) (lf 140203773386943) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 688133) (lf 102815948431523) (lf 102815948431523)) (lf 96718788228421268288241696) (lf 140202833862815)) (node (node (lf 18143619768341) (lf 3178773) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460911) (lf 12482723857) (lf 12953460911) (lf 12953460911)) (lf 4899512329) (lf 130857454854310)) (node (node (lf 6375858207) (lf 3522875) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719541) (lf 128654940913716) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 8412526040113556504708) (lf 3359083) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187765) (lf 16643981398) (lf 106115557187765) (lf 106115557187765)) (lf 52233044189259) (lf 1153052362330144976))))))
set_option maxRecDepth 524288 in
private def p2457890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20446a88fa9a9b0f9c1df4d4b9a8221ca6a4c7b510e5351e185832a9a8b04f41eb4d438f3e01c249dc8df127524de51589369a8333944f24d3f9a6e216269ec9e50da1336e016802b19b534ee3d188089a731e7c404479b8f461e6a69bcc5912bd34d635786f09a67112c1a54d3184461bfa697c66110ed34b63eb88809a570b9404a4d298cda1ec443d4d2792ba263a2b2c56510e526064c083fc92bb28ec4ae4d2599ca21d2691ca3b13cd34866358932921b27844864d1f8f561bd268ec967148e263246cc8d91451243e519890e9a3728a451589909a3321dc2b888749a2f020409688f3122328d44884d15880a0f42689cce710ed29164708a4510ed34463e48d0f8b222012654c67d195134361f088589273258412588db91b624e2685c81712b6291c50b4d09873e340a683c7c311053416183849a9a070c1c2514d0190b233fe5138cfd947628e267dcce512b533e6635895a91af235c4f94cf78b321aaa67ac307094933ce1ed83bc99e314dc3134cef91be2592676c7c3110133ae20a8070937723744dd49b7947626da674c9eb12c1339e5128ce5948e2912671c30704c533864f88a2499bf18b442c4cdd860e09a266dc6af0da124be511892e99b30ef44bcc8e112f1335e01580290655269e51189a699ab1adc40b4ca199422572669c59f14fd334648a89439422250a667c30d07ce0c9a666c88d1059332e1858357041a0cac378895b13e3291c4f84cc9898e1b42663c6af0d9d3316422859f102d330e1858a451496238446c895b131a25ac194847f01fe0cf2658c583196133061458776997f1f1404a4cbd8f761dda65dc88d10e932e6358877b0eb932de358877b195a1d7465aca371967291c4ff4cb185d20252657c8a7110132b61f8889110ad3266358876690c3153c158807090bf217c60b8839107e306c60e88611946217c60b8845180a20fc60e8ad5162e326423188611072327c60d486190be305c41f8c1d10c22b5458b8845180a1f2c64c486190c2217c60b883f183a21146028b1715aa32bc656857f0c3d32be42f8c17107e307441c8cab183532b62328463012932ae451888490c3217c60b883918362114602864d162e2a34327807108162b5465583cf07a209ec09d8861012932ae42f8c17108a301458b883f183a2b542328463012a326441c8c1b107e3074654c8a3194f1f244404ca593ce328651d8a26993b2cfc0658b7899370cec3778c8192da27de50a89f698f3083c1088c5d98ba003a42fc85f1942307242fcc9b1836217c63c828905160a0c58b8ad5151a21046408c050a6e14d42978023012a01c409e864f1939328664d8c1b18f2217c3b68289162e2b546508465012a15f4651c8a31101328663c885f1936306c3b68c9f9146220a64dc85f18f20a241458283162e2b5454688371076307460285370a6a14bc011809500e2326c09e846502d20f4264ec3d1032a188264dc85f18f20a241458b1715aa2a3441b883b183a301429b8c990046325e09e86209917113c1e849eb91b627aa643c0e7067931fe106833a90bf31e41448283162e2b54546885f18fe307441b88411836301409d8135012a1e64038876f0c9a161430f4c7f90be31e41448283162e2b545468c87183620ec602813b026a326463f80710c3e156c3b74c8790be31e41e68c9290bf322c58b8ad5190e189c60288411076307460d83d108ca31fc440885f0edd321e6458c7905120a0c6438c05108220ec60e8c1b192e1e3c3b74c9790fe0f42643cb1715aa2a343128c99183a20dc60d8c870c9e01c2645cc7905122c5c56a83cb1916307464b8c1b107630143138c998d061a0404a4c979916307463c83c71925325646b895d0651324e4518c918f7a220a647c8c9001d322e63c83cb05062c5c54688371082306c602840d00e2321e3268624990b19340384c7998f20f5456a8b17190a30746458c7f0eee1dc463c8a8d190e306c41d8c050a6a0254646c46307ad322e6428c1d18f211941eb4c87881a1e62642cc79162e2a3441b8c1b190a0f54640c837183610346404c858eea1e6420683d498f32c5c56a8a8d190a056c63c813b190631fc60e88371902306c3cc877499071dc43bb82bd0a9e01c263ccc8502b62c5c5468c05190620ec63c4c85962e2b545468c8b027604d41e78c850ee21ddc3cc85351836025441b8c869917301441d8c1b079e32143c7877099130b940ec4c8788c63072642c18d162e2b5454682e9012a1f4c2bf8c1d0eea20dc4208c1b180a04d43cc4c83980a210460e87bd0ee1320658b8a8d106e210460d8c05081614bc0384c7f8faa1f4c04a4c7d91e631ee02f88cb11cd31e63cc8c1a98ef23140074c758a6e1dd2639c0cd18e3003c02f88c514662392637c33b18db2894635ca4712cd1e6e3d280708f331e6c3cc807098d31a0430f4c67887e21d2632c3f110ad318e2638bd498c313bc29884bc90c320fc4228c1d180a1a04630857f0c4e187c1e6886111093186440888910c2317e1e6862098bb02044648a3511e5316e479808098b3236451e4c5789721dba62ac2230e05314e026826698a30db45c44c4f86ee2d3a626cc4d17ee17c45e84c4d8bb6177c5ea4c4b9716177c5c74c49988e2e241b68b6a988f0d6c1b08b6e988b30fc621cc4117c6176c5f34c418bce17545fb4c3f97de30f65ff85d11831) (q (ReplayFast.packedGroup 6 0x35ce7398e6b1502127425183ff080206a46b98d830e863a026b9c04d15922a0407d801d03fe35ca747c0bd02b2036a746c1d503fd3a2e27085129d13075c1e74e87809a046a742c83b0c5a2152741c0e7167139a605d8e689d0301341358269103a3a02737ca811cde207459c804d04d609a4740c1d303fe0ae415683ce9ce722f47394e7f8f5621ca73ec28b079d39ee1ec849c9cf317d45f34e778306055c0dc4e75835a04ec0cb4d8397de2f8c62285e3167201346c14e7391823112735c3871cd62fbc45e8e718e7e20d2737c5dd0bc22f9c5e788bf1cdb1d0c41a4e6b870e0d2410d821f1a662b245868a81104e2f8c62285df0bc62f3c59c80f3009a39240da8023023a0254277858d0a26095424d8e6987fe100c06d4e678b4a2f92732c8c11cc716644034e6187ae0f3c0ad8c829a871e846a14e5f86da0d6c5dd844b1719397611183489cb70c4c21f83be9cb3319c43a8e57885e2e22237c22906a111b6237808f08d939562238e538ce621da706c80f1026383443a4e5189ee15d42c188029c9f117c6584e4d99420c9a725c6510ca601c220ec06d00de1072238c19508e1392622a80f50695391e5d883e1178d39162aa859a9c8722746fd4e4186ba0c4c71fc42b067538f650c881699371adc64d4d2b808a34aa71dc7cb08c6220a71cc2fd0f96201a71bc469110938d6186830b170d33162638cc50d9a27ac50e4e2f83d238bc5844e3395ca0252718c6af0d6230a2478ca3311e138be67483269c5b12e429d4e2b8dda35643664e29861a0c9a713c46106a13896640833a9c4728f442d4e2190721dec42a4e1f906e373270ec83710a9386e05280a10d5538663dd86fc937328ac4dc4e178f9a22024f4ca2b13d138367068a4c9c2b10d4707c30b1bf60d547074e138d5e1c345804e118d6e1eac4fa4e0f947a238419e4971932e25c2706c9f70dd9382e41f88749c131ea43b84e07901e21d2702c8a319d9380e67388729bf337e443b4e018e7221ca6ffccff105937f645686aa9bf70fc442c4df999ce20b26fbc8b50d5537d621788749be71cd44044df18d621b3a47ac8f50101277e4f089de9bdf007c09e89949bdb32d43af4deb8716128a6f4c3d910b1379e41e83e710b1343641e8d0c9bcb075c1474db78d5e36da6f1c85903d2290c67783269bc3359442c4ddf90aa37766b288729abb1adc3764b2b86160c9a58ec7a911052c260f48cc6960b35744b34b0183d21b4257ac7790d992aa6065832a93eb083437749c38616235e10688170dde235c50c496f8676292c470ca2b12d51ce65258087945627d2042c1e9064e33a466440658f761dba031c817142e23844ad89e5065616f43684061961a2c446ee8b11161a027c03180a100c2046c6ef406180c62c4458680a1013e018453080850bae2bc408a80db003e021c58680a5013e0194530881b09ba14546f04087961a2c44052809f010e2aa40328a610e7213742e98b090e5a13ec28647398e72378246ec1e9065d02161cd8dde80c72c4458680630107174458b4063961a2c446ee8b0d0cb61a4c6f18b111bbe2be4050809f00c2298403180f30722036c08e406381be2c34588859d014a028404f8083155201945308afd01f60c2c00e801f017602fc08e835307460e8457a8b0500c625bc46e89c30b9e174c2708b090a261ce426e850c80c70214031833f067a0834214843508562c745958b0111060f5c3e6828e9bc72c4440e8ddc9bc3174c5844ddf8bae2bc26eec5d51645376e3d488029abf225c6af4dd9871e0d326ebcca50d9d37561148702932b14ec31348df91be26526e9c53b0c4937462718dcf8f561bb26e6c66110e5372e189833c98b331644f44dc989c61bc26e3c7ab0ddd37161bf84a49b7320e46dc4dc3898a1b326e0c77b10b536fe0738dbd88560cf26dcc89b1b7136ee41c8db98ef6215a6dbc20d0de1323e358877d09921b3263ec00f125a232651a88c89197232c2618c8e928f31f404048d5928e148446a89ac9b6b039c19f4db386160cf26d8c77b18c935ae41f87ab1ad536be06483289b5b0f6c23f4dab86da0c341ed832691cb239402f4da98e0e20226d3c65b10f5369638a84c70d9931de18888c7918e31da6d1c3f1113621626d0c0cb0651367e04087b911f2276c5094d9d84e209d4307860d024a04a428f851918e126a651989a8884312e42a584dc883f1084035841e9b371abc3588c2b0f7630c269cc5971a713666111826899d7105c6754d978f8e089c37f4d95870e0d226c9c55b00e2194c3d34d918aae135a6c7c55709b936363e388069b1736245ec871916c13626385870d16a9361e0c28191094132163278c8493ff15fc2b988068c13216c51b88e113fe285c3ae8609102d361622b88849b070e740da811a9b0313cc37e4d518b321ab265fc7c7197d25964b28d51105935fe183849c9afb16642894d7b8b321a8a6bcc8411ab535de40482dd0ffd35d62ea8a7e9ae71d041354d718e561bfa6b7c43f1a5d35b654b877b151d35ae21a88749ad30d4c41a4d6790aa35966728a369ac71ef46574d6199f621ca6afc6611ab5357652389e49ab710d443b49bf945626fa6acc9f113c9355e38387270e6635565498cdb151d354e040844911ee28444c3456589c61bb22b1c5630ac933d61c98cf49aa3237c5184d05872634126a7c9dd11f7) (ReplayFast.packedGroup 6 0x10e021802280bf262c02f400f9316003a040c9db010123464ed88d091d7284447548d39422234a467ca11119d25465088950924f284449348ef944623ba466ca231199271651189fa9357288c4e2492594462492484ca231211240e511890291c7288c47146c1946a1b0218eca350639267651a8a0a933728d44d5493f946a24fa491ca351245240651a890091ef28cc47b49859466261249eca33127924ae519892a920f28cc48349499456252247cca2b11f1266651d8e3c91fb28ec47e49979476272a4bdca3b12f5247e523891e92ff291c4e441d1932e07420c0c997030125664cb897e8173278405c495793c2274225aca1509690aa650a82a8902f288440b4955943e205a4a4ca1b102d247e50b8816922f287440b46c193c61b0225ac99d096923f64cc84b491f3266c25a431d92ae0c7247bc955063923be4ac831c8553252415441d1923e07420c0c917030102e647e80b8810323e404048eb91ee020202fc8ef00bd23a6474805e91a723ac02f400f91a6003a468c8d1001d233e467800e919b23340074609907218226cec8471b3933163588cc499870d6466140858e320212715c6af1c5531e601e8c789c8b011c7284cb7907232da462c02b118935ae44a8d6a9adf210c6b74d1f8d6e347a716c3a31cd9369e0238e4e98cf0e8c7434b09871239222c4c70d161103be01d80ee85eb026c17a42f381360bca0d0c0990341068e04c81a281a300a406844ed9086319a0f6c02b03d907be01581ee81db00ec0764215807a0852109c03d0425085e01e821689d700fc27544cd807e13b2265c02d0999012e01684ca804f009c025409d813a1622067c029019d32b641b8cac997720dc65d4cb9907232e26c8c2ad1d19363e0528e449ae700d46c8459b806a363a27dc04709f513de02384f689f3011c27c44db806a136a029c04100a50c26052859a81b300c406c40db8062036a051c0a3061106de05081b6809f01040274051808201420dcc0a1037132c60238cb081f3010c07c4231808a08c2116c045045903ee02180fa89af00d426b40dd80620372100c033040106ee05081ba84670114119422f808a08ba26ec03509b9136601a84d889bf00d426f41ff806607fa0fdc03303f507f601981fc83f300cc0fc4cd5814239da65fc0311d1d28e62a58e2c884300d421048c58d5e1ae435d800f03de231451989209453067c1b5847e93cf05a432c896780de109a245cd7315922c34226844f012a39cc2458307197e1cac40385750df923ce0da86ac891739cc6b9844b171a11445f98ac9161a1134227809508522fac18388f313ce0d4c1cf839d09160e4c5f78b3916e6224c1858be70b2228a45158966945322345f88a2911262f9c5868a81149628e43cd878f0ca62fb4354883f1b4d28e640487411d4d286651d8a1919a928a63d487ab100a1e3c5f649e791e60c1c7398d7308a22fcc5648b0d089a113c04a8a8113ce2f9c2c88e971d762fbc4468bf1080a1e6c2528809036a1d047538b3893cf224c4478bef12d720645f848f397d639cc6b9844b171a11445f98ac9161a113422780950abe10a451c8be70b223a5c5f78e5f1d9e0e741c98b3916e60c2c4798ecd12cf25ac19e80e717c523ce185830717d62c2c53f8ac70f5223cc3d58e6f100e20144168bed179e1cdc3bc8a27145228943c78be9147628ac5238bf10d5e279c5258967106e1b3443b833b067a13040be80e118f13b3e72f8ac9161a35cc226844f012a1644183845117e610a475d8ecf1daa20b45148ecd9456292c76688749dab2c3454087070e123b446a18be89cbf35cc2258b8d1cbe0d9c5b98b3907fe06d467a4ecf961a2a043d487ab100a3acc5f64ebb880606cc2524a3994720e7c1ce8ebb17dd28e651c8bf110323b3a51cca391d9f1a2c6224a399ae611445f98837060e39cc5648b0d089a113c04a842910361cfc4ff881d1d9e21d45248a3b14723b443bc88550c5218b45f2861f1da716142bb88069da320042bc88089d9f0c1c5648b0d1ae61134227809513fe2fac2288bf308962a043d487ab10022fb43c98cc103fe08cc1314ecd906e2fc443a88791c16210432d8bed17ca14d4324861e9d9714d43e7876e9d9301342894ec786b2321a502ca1514093b16026811c9d870c9c4afca2b12bd3b063348be4940328ec5004ebf82ae127a753c5f7179d23ce3d4870717d61eac384880117da1e345f448e7906e3aa43d8808111e628d44738ea70f061e0402f4ebd84f60baa75dc5f516713ae60c783d09d6f16945f14eb58b2e1aa2759c7910f2601c2758c283079d23c647880809d5f14a43b74d739d322fbc6b98ead979e177c5f14eab85620a3a6aec4e31ab93aa631e83f910b13a9e42b885507f20fdc31d805e9d4b0b54169833a9d47199443b4ea181920fe41944e9f82a60ca2476c05f13b623b274ec1670d493a6e3168be49d3322f474bc73f073e20d22aac8010aaa201a74ac189094535ce6b9839f073a2fbc749ce6b16713a460d984a09d0320dc42b4e798d5e2fa2737c7a9060e1d047328e78919323240074e6b8bc62f8a6c1c289079d35ce6b98d8316722f8c2f1881b17dd360e7398d731036360a734c0c30651268651a89a09b0701345408c451cd2360a6b9c30717c635cc59c8e6b0bc62fba735c7431cdd35ce1838d729cd306d408e8e69093d))) (q (q (ReplayFast.packedGroup 6 0x3eb61868a3d146e257c4bc8fa9077d3e8e18683e70c72379c51b897919ca0efc1de887510ee34bc3328c4516b20b3c51e85fb07ce3eb41a98fa29f5b0b3c4af830d1c523d141948fa903ba16c448a894912861d5c13c4fab819a0cb27d4c30d1ee60ca4063812c9df30ec477b8ad1087e10bc6228ef917262f041c58bf71f4a3ce27d3c9f7122d3e8635780849df33be47d083530c72379c22084430ba23e8a7d2c73d10693e8e51e895f13d228dc18683e71f3e07a441a832d0e0e355c06680c70b6216f47d1891f0daa01dc03d86b50d661e1c3c28c709f4728f44f48acb161e316c7cd883512921c1c2db4fa18c72379c51e895f151217447cfc81b17f13e763588b7e91973e6c48f86d10632232a7cdc6b50d6623227ccc7ab182d27761b483db085e210c186895b12ba25e4672898f077e0ef443a887708fe05e41678571028a23c447d891913ba068c2eb86749f2f16842d188c89f2b075c1464f938b3a30027bbc3db1eed3e462ce8c029f1f17446014f8d979a10ac5cf4f8b923e27943674f89812e026c1274f87877e3e1608f86209f070b2416982469f0321a43108f7f87b2047c1df4efb867a3a9477d80ee99a304b466882789efb1ac45fe4f7b8ba22ef27bcc5a10d7a25227bbc0cb14523dd6693832885030a043b84951815604b448a895105e53dce18683e51ee303341944f6f831212827b6c01b002e01127b5c75f0a821d9a7a8c1e90d5e16243db8f509e3b1ac43d98f1c92cb07a438b89651c513da60f486d49e5f294446f8a4912f6292c4af830d085e0f6c7974f678cc22f8a68bc2cf1a2d3d962be8a38935f26bc04e4f638bd22d2a7b0c3711e8b0c347a24f5f865616de40885b70da13d7667c8a689eb712cc67d86b10d6a2324007891b135a0684347853d0ac2148a7acc5a10b46231a7abc71919913d560658b2c9ea716b44664df9885e0ddc6fc4f518da2316c2a28c7a9e9f2c6c56d89469e9b1af47a5c5ab13313d26105820718b93d1e3d58e039c0620b27a2c3e31e8707941934f419352239279fcc1d180617445f94f3d92fa27346ce83bc9e7717445bc4f399e6e2f9c2e98bd49e6f174479ac5d9179d3cce46f8a509e6310fc63f4f2f86520efc514847f028a02ac0b6812d01a2240c4894f2d887e0cf2795c6b70f562664794ca4910e53c9e2c184f69e4b1ea43ff4f2398723c8660e85db18053c7e39086fc9e3b1b3c62d877d18f53c6e2218441128d0aa60f383dd05e209c41544f19825231c278bc90311d13c5650987b89e27304c5fc865d180d3c464ad8a689e1f25c419d4f0d861a266277bcef718893c2e5f88c1b1e1317446004f0792fe32cc6ce875e9e0b2eac5d28f038ba22e9a774cee902550aa63bf82a89e032de42e88b749dff210c4248c109def3bdc4b54efd982617445fc4efb921223d277cc5d116b13bde77b881918013bde2e8881918353bd65708ef393322922778cc051ddf17445fa4eed8d5e2662775cb770cba2dd267dc42f14d233ec43b4ee99222316a773cee706ee0db45a64ee796a60dc45b74ee59dca0d941b88b6a9dcb2d341ad8b4e94d30f6c5344ee39dc63b94602866917ed3b9632f866117e93b8e60e8c030cba3042770c31306753b7e60c862d18193b762bb85810a253b6e21583e108f93b661458e609daf3b5c5a7837b16613b5e1b3836516593b565cc877b17293b3e0c781409d9b309c38b8b689d7706240dc4e9785c60b9c0ec4e8f844e1c12746cc231b7630c273bc28b1d661dc2739ceb30edd2986049857d0eee29841464e6f8e521bf272fc83d10722ec272bc19f0d1d39462c084fa9c9f20ec41c8c0a9b8f1adc6e34e2f982e18b46054ae99c5e2ba271ec42f087e2e22717c87715c2395a6c8cd911c3f30d43bd8c269b6f063c09f4d91986a2b946134d159c622bb63bd86cc95d32e846ad8b8695cb1ac43664ae1887e21da56ecc2716d230bc6db8b9e95b3023c3434ad58fca1fb43b74ad1907a20dc5db4acd832603e2564c19301f5027e04f8052958b2b145a7835f16592b161ba835d16612b065ca8a8916d52af641d883d17512ae61558770956b28742ed802295632de45ba85db17012ab6036813e954f011c02287048b97172c19f4a5d83aa297254fcb2f15330e445b54a8983d2333a53acb9507222d02534c30d06d207a41934a618ede0ac43bb4a5d855a07e252ccd1d08f9291e0f38cc694771c347174a35911e387a011ca85004528ae5408a2a944729e45114a2194e2288250fca9f143d28765468a1c94372a7450d4a179546285a50aca991429284653e8a10941729b450549fb94ca27ea4f1ca9513c5278654889e093b729a44ed49d194ea27424e5ca89139528ce2258d14812b298404a49c994be2722020c02f008100de52d8036931700944c5403380663642029c02f00a5013e017804e80a300bc0284027812e00e4013409594ba025200dc01b0129006600c8094802f005c04a4023959a008a515cac90045288e560802294432ae40114a1f95d2008a50ecad50045286e5728022942f2bb40114a1595c2008a508cac50045282e55a802293f72ab401149e395ba008a4f0cad90045276e558802293a32af401149cb95a2008a4e4caa70045022e0458022811302240114047808e008a022c045004501060208022806f00dc011498b94b2008a046c08d0045) (ReplayFast.packedGroup 6 0xf9c1868a4b149229444af8cfd12f6237c7b98de7077e11fc318863f02da3be27d6c3e7061a0dbc7f8895b19de25e452183bf1bce05e43188fac9f63073c7da4faf92be0ca2797c1e91f5e3e6a266cc45108606842668f2f16ae18e46f38a3719ca3f9421788bd16a53cbe26683e7188a210c18681a11fe63f4c45e8f2f0c72379c51b897919ca0efc43b8d2f1a3221d40bc8acb161e3ec2797c8431fa62eec1b48f2f1f893ec61868a3712f20ef416783bf147a257c7f6808111d6316c4a289151f62168c7cb812d03ba3eaa7facd371bcd3fce21788bd1ef62eea7f8c36f1b413fbe69b83289fdb00a4015832c9fd726fc2e74f7786d63dda266cc45034222cc7848bf0896312c42664fe9885e21da7f3c57b0a753f7e7ef861e9fcb34bc5ac4fe398621ac46114fe1885e0f6c5144fdf831e18927eec8eb12393f6e11587049fb31c44106882d18da3b8274fc30d1d3d345e1868329077e0ef406381791a2d3a7e1f28e9e9faf151c63d4fd583ba0caa6d7c30d07ca36ba7bbc30d1eed3f4613687709f730fa442b829b07793d6e221844118b506860d08f019e022dca79bc787148d3cb61898f2c9def17945b84d578a920c2257cc3e1033e11fa374caf9002e006c00c8a0a8d832de4137c66116e9068679f826f07623bdc56886c103422d745798aaf16b618b47e98de7088610fc220842f146e25fc6728b570cbe21cc2cf85e90c1a15ac2f388f112e60df20d0c26f07623bdc56881a11aae30147718be710ee18c43744d5787622b447718e9b1fa11ba66b28de683431b041b8826f061a0ec477b8ad1088611040d08ad315162c546028c191dc62f9c318859f1bce28f451b894912fe3394306860f10e615ac0948c5b1f363eca0d0c6c106de0da41b8835706a609bc77b8429061a0ec456881a11d36379c51e8a37148226fc4bf8ce513be3ea432f88731aae2e3441a834b01be2f8c2d28f370b9e252439686e917d5355e32f89e908860c342cf89490c1a183c09281290ba2179440d88351aae2fe43578f5b15b61cb45614fa99dde2f9274dc6391d3506862208443061a2fbc6068edf15c62c842cf865f1bce28f451b8a41129225fc67289df0c1a183c439856b0eaa12cc09288fb11d626b448e8523034214f434746c184de0c3477b83e707622b447d48b5d15e6299c5578b5b0c5a197c7e98de70886110451e8a3712be25fc6728e29065221cc5ab859f018e252430681c50d813ea61378ef71f523ee2300ca27144a25ec67283bf0c0221da7dccc05188a2f9c3188de71f7228f27d4c26f07623bdc568830d07ce3ea47e98a87159e2c4c5f286391bce28dc4bc8ce5077a21d443b8d19059e19947d64fd38c5a197c7e8cde71f9f359443b4fa9988a3f3c5f2862d1bce3ea451e4fcf885e1104221830d07ce18e46f38a3d146e29044af897f19ca277c66b8e291ee63d141948a8903ba031c0658fcd0cbe167c439860d129215ac3aa84b31f9e2a9629189ad00be2a940074fcf80b214f434785d10342246456588f09f9b206c60346c18ad612cc62e426f84de1b045f94fcb82ea02c40964fc98d5e1c3436846c184de1b045f34fc18c86234c4ea46c184de3bdc3608fc116ad3f1e00c89da9f830ec45688fc09f87006450d4fc1988a3f0c7e08fc59a5e2f8a7e0cfa914953c5e78b80d08d8309bc5ab826f07623bdc5688fc10d823f0e1a98be31f4a3cda7e0cef707622b4413786c106e22fba7dfc30510113ef63d58c2a9f6f21cc6a487a918561ca440086ff0ee20b64182822905191b065858c450d823ea64af8a891f47206c5f446c18bf625f451e8a4b1f46379c4b0895b0d1a236c53f843f085e2b1c43985fb1f521b027dac75104f13ea65c68bbb07163ea2360c441088623ac62d89150d813ea66a48beb11cf1c9c41a46c19bce18ec1f388571d521104221830d18f6239c0f2829b0f0e0a841e1812d016e0024005891f0d821b9c37582469f4728f46f3863b07ce215c7548a4b12fa1104221830d19ae38a47a28fa31df2077447283c3127a09e4565874d14693e8e525897d1bce18ec754844108860c341f38e291e8a3be40ee8c7b11da0f0c62d89450cc609e447388729f1f07746384ef9861a3d1419488d301562454096426f84de3e3c60e426f861a3bdc1f383b115a23be47d18a8b162a09bc03e8bf70b3a19cc7db887684df31145ae8b17162a2a2c2fd830d07ce3ed41608fa906ae0da41b78b9317822cfc5fb859d1f7a21d45258a49129233f44bd8de710ae0efc1de863f0c821de43a8826d04de234c60b8c75122a1dc40968775014e15fc50e8b0900313ef61608b17151a0c341f387a90f6e0b3c60a83bd0e4e1bf437f89590452290c42b8b090ef23db42ba87fe9f532c54545830d07ce3eec7d488749f770c341f382cf077a25f47dcc95f15123eca7dacc4516ba2c5454585fb061a0f9c5fb859d1f6a3ede5258a49129233f44bd8de710ae0ef431f86410ea2073c14d88ed128a09e27dacad315162c541f388751a3223ac04088f1122a25147d88de710ae18fc32088e50f0e3ece40d8c129f630c3451e8a3712be25244bc83bf077a073c3ab827900b607940968faf818e0cb27d4ca4b1492257c67e897b1ee63d146f383bf0c7e3ea448788e49f5b0c341f388eb11e224547d68de710ae18fc32088e51e8a0a6c66cccd912b5)) (q (ReplayFast.packedGroup 6 0x1e1c42b4fd38d6a0c3c4cc4fb7807e31ec792c56d02fe316a746c223071e099a4b2c0c506220ca2127c3f106d6257c4f4832f064e03240628813061e1b3c36887850f0e130463840a58e2e20b2050c65b0d45014e00c801b008500e60d083b10072212c050841f11820f9c21f842900c202944b2871b1736014c01c83e712ca1c6c05281a1049e2fba4b2c0a503420ec401c884b0142107c460806107ce10fc2148b951d1a014e02989649d1b029401c81a1049e2fa2052c1a1076200e442580a1083e2304030843f085202947468b9b00a62d1a746c0a503420ec401c884b0142107c460843f08523a34792809f0bd62e2c7db8b369e4b06841d8884b083e230442185990e6a40d451b8ce50baa2cec0da86ad0d5605a432d842510e61e847924e8d814a06841d880391096028420f88c1087e10a4746809f1fa540760da811c9fa7107c5c68b391f6f0e240da84a3023a0ad4753c16508493a360d083b11096107c4608599171a2ce41c481b509461ab415a8e6b82d21092052c1a1076200e442580a1083e230403080fd009e39ac2f78a9d014a3a9a735ce6b17dd09be3368d48814b09bc0d040a1814a00e41f3842f087e10a40d080a1049e3a3438d902c9d1b2f0c460901c849f0f9c2178441087e210c18683b10bde3fc454d8ae316422e6c5e48c2312b633bc12788c119ca290c2cc8de710ae3a34314863f0c821de43c386a31e36196c7db40a1814a10bc21f842903423f4c050902d9792230481740a1885e10fc21481a1014217ac5dc88c120590286217892d007210fc21481a11182175481980a1171d40ce4608061206540d60d088c100c216646f386290d5a06d4819ca65009e09ba7e9c0a5007210bc0d080fd0bde2a745918bc9009e09bc753c5ed17b925965a38b410e370dc44b246df8f761bfa052c42f177600e442581a1104a2304030843f08522a045c680a50142013c753826f9182018442185990e6a145436f84d50ffe20243d4830500e206cc35686ab0c52196c6ee8de6849f0dbc1f38843061a25844ad8cef11b625e45218a311bce215c2a3871b15362c845ee8c23009207a46dd87190f0e092c1278fd31296253449e8c7b029609bc1e1471b87ce259438d8bd6a063178c5fc502f973602845a3471b8e363332816cb8b01422cda052c0a5171940ae2c886a2a04b17dc2f08bfea02f178c5e84ea79d4e2fba01cc42f087e210c18681a1007220645ce8bcb11762fc41c5883510361c9c39e8c25185a2f7c0f484c70d5e3f244f28f93123d35866748fc8842f19b44394039885e10fc2148843061a068480b8039153a2c8c61b8bc9116a085c1ec8ceb0ca2165c3d186a30d5a196c24a81b5100a2d1c3d48d611fe1085e45a8b9b16462a740508b4706de032c40f8217184619244318e4b03d23034182832b0b3e12844ad869f123e366c4024b278bda2d1a01cc42f087e10a41d880390bde40945938b9d17962d244608053836a0e2425182b5084a05a40b286ad023a1664029502586e20f642f78965085e10fc40f88b500c22f0c5488b41082a40940da8e4b2053165c356502599d600bc0188a7114ca40860da8389023900e61b8842f087e10a401c89650bde408445a881f203b2f0c5ca80a1168124b62ea8bbc919717ac2ea8bd0807310bc21f8429007217bc81045b7896e135a01cc843087e110421783e3007210a445a8061103e2f0c5488b95042e392c182849d0712409210bc8b500c221a43cd81b3203900e61b8830d0d8607a438b882d144e28b45128d2312ba236c66b832b0072031c2db88cb133224b44a686b50d5e085a813cc070cd22fe2812c5ef1681408e2cf860ea02f405c5f75019944e20b280bc371034240644b29016a0432e745e58b491182028280fc30510094076250901b8fea1ab280cc3d9085e10fc2148e6b17e22ce45c68bbb116a028280bcbf1103e2fa210bc21705ea091a80ad013077932866508328a027070414b8278a02307140f74d259a4a28da797cf2f18b5403e0a58fc0a01b031c4665007908625f45259006a0171ae44a450098ce22ffa803c3bd0e9a21d2802ca3712fe1832801c959148540060da86a69b430dac6d04fff8b3a2d5a7fec503096e13626a7cd4f0ce93fee35880849ff312ec2bd84f69fef27ac48b4039807200f456b8ff383d2092a7c4cbdb0bd62fb270dcf8903d22c62052cb39014306d41c4849e80c3386c05080a500c21ab27f6c6b1123d02e62cf830d018e04a405c4fab849e092c16282f49e4318543068129024a18bc6384ef9861a0f947d548b386e20da45e4426f838e09e20d0c1a11df22e145bc88b31e4209bc45e8b6f085e210c5bc8877117a2dbc5248cfd1a1a18e45b94fe58c7a0fac42c4fdd854a215a7e9c2f505420fa442b48b39df206845c188b31e413f161068ee09f771aec10386ee9f5b12e42a584d89e432ac477cc1a1099a2da477c8f2118723eec1b48fac9f772da460e8fbb184e2a246778a431bce18e45f94fbb9e42206c61c4fad917a2f3277cc4cd034230ec4598ef89e471af44664ef9899a3c8a4eec0a901dd133618681a1108631142668ad315162c545ae88b318360f9c45e8bc1085e0da45f38ef910ee346443a8fbb1f5a277451e8a371486257c4bc88df1ee60efc23f81791f6b3f740d149dd962a2b4c6f3863113ba29a47d94ef986d2) (ReplayFast.packedGroup 6 0x1c2641c01119051e660088798a1af21043348872a1ab056c09f50d38d6e2522868c2ad0519427e0af84a0a117058c0dc4e4d86b60c2c726882c90bb0fc442e50658d5e418c5468f8320c941c62cc87290a1d2a366638a47151941967a48c5b048e0a8463d4f8384163e0c377506383ce2a360ef8c70806b0044022804306160c345108e2713a100960f1830f065500561c78e70802717545154011802a004c008909f20e2427c8458a8d213e00540098011004a22ec41a906520c5009684f8025002a004c0088391006a27ea7facff5199d41ee3e8907aa19f1f344414df9909219a46fc50cd831603e2865c7e10d5143263958d3087db0fb40f5832e8303049c2168180a18f0c3451d50c18cde21da85fc3f901920cba85ec6711a91426e0d684a2a133127c3fc849aa11f1eac705508185da200a260c4c10d661b42835c7fd04d5413e2c887fe9e8710e44a34f2f908219a443b4e8d8e5e3a320b9c61f0b0a1dba0b8c17102e621da787c8890fca2212767c8571cab33f44c74c8d871206d424d4aa3907a215a54ec31113312a561178350952320e442c4a81915e2a02542c17f1aa52a0622b888294fb0b4453e41c9839206fc1934a7d858a11f253cc3170b462662054c0a918e129c630e877294db20e450c4a658c6220ec42c4025804a29b4835909a94bf0fb47a14a5b87da0c9c14ec29d08f900960088015002628ac54280250ba22a32509c89d0c72379a4e5c30b06aa10ac424904e8f730a241eb44318ada1bb2012c015002600440128022812b205c1068f0e80d324bc10a406785d211ca012d0c110320092018c289191900968608025154622a418f8a9d00d2019c00a80130022287c2138431006220f441c883b13a228544e58679110222143e987d508ca0252218ca9d14f229c4033801500260044214842b13a222141e886791d9d00c654e8a7907e243040128aa3002a004c008909914ca42f41d189db15021674538830b06aa29f440d8a9103d20c9c4ad8c6b123e0cec357908104061bfc54a402f8c521a9a012c431002a004c008909914ca430485e83a313b62a042ce8a7106162a7453c8355063e01a40338435211e287c21388371122431443a8d191caa0094017833a804b297c52d8c5b133a224441b83f1004a25a467e895d133232b442c83270e923cbc152863f0f1100be00a80130022426453290bd0746276c538820d040a297c52d8a9d14f2224441b8435218a346472a80811426316c43a83f106160d54018802f004a0cf485f80e9022a23240cc847f13223de43dc50c587e210d418583551496294484ec95f11c2237c193833b046e430a564c891106e18c43348fcf20ed10c600a80130022426453290c1217a0e8c4ed8a7106162a7453c835508620bbc104833b11c226445648aa3213a430e1f8889108f92b265388a9d14f210c41aa830b002a004c008909914ca430485e83a313b6082419d88e113220bbc018802f1152430c08a80fb1592064444250c3802a004c008819908f60fc484e50c19502005400980110baa286a219c30b06aa10cc075833c9f1f07947c74f7187de3dc26d6c355085636b285fca7106162a7453c8355002a004c00880df01f6062c19e819108560f444e850bd806200bc0088119023a061407d50bb90ee34646a750b9884e0f4284cca850bae2a0201ac015002600442f6803514212a760098011002a28ac8358a9d002a00440099099142242dc4fd85e9151a00d639e8034a13317942f68a8d2132299285bc3a1216b22f47d250b39fde215a858c7c7215f0b7c37f50ad845a1bfa855c7b111e142a6223833d02fa21da853c7851ed2150c42a50a5815604aa839c3cf05be0a3a01ac035005e41ca851c65f108221dc30784291307047c1e843fd87fa234c4c14d7f916e35fa850c0df0229427e0088015002628aa84ec819143d42661d09098a137207454e4d179a2e3f0284cc031005e4072711c9491c45425e4578882a12b15ac849c4ab0a4137a66f483d0a1230bfc250508f802a004c00888191436175454043fb91a6260c1fd508d8276189c3b683d6a11717445425089905a247c5125087880a0f3a842c3ff079d3a8e42184431d45420e4528880a103005400980110d621abc50a87cd15293aee1ce8ebaa0ff19e4442507d843e114c1a74ea5888a3a9443a507b85121dc283cc435067537d64218df48b631c5c2d85077906e37ea2d8c37103d21ac436789e513de247c67785b1065541d63e286fea0e7166428a4dd78e2e07a46eb882ca0e3286c837c5d5004541b647589d90baa19d2835ca810baa2a12834c6fd0e061f1c11650678d661ad44634a7d8e6629f454850658ba62a12831c73d1421418622888ab110929f600a801300221c9c39f873d13c6276c7d08a7ca0bf132482ec4c318e1416e48f8a36a0b31e1c1f9885c9be307ac6f850578f2e1e54038505580da01ac3d350538e7a1452828c4e709d2317220dc419083601c2827c33d209b25c440b504b8bae2d2a824c4b709f5411e3d48800a08b05741ea4c95992a25a2821c3d1055e0f5a820c2cb038e09da755c3d107aa0b84755503f87e20da40f4903d93d2257c367903b90260c9a81cc189036d40de263859f1fef3fdc3665035907a217e42f8baa962f2c5c00c8017143940ce310862702d21534038502f8d6a0c3c4a4502d87ee)))) (q (q (ReplayFast.packedGroup 6 0x39941d0839f05fe013c76e86e8a3cf20748f1c5d316e52bb63588aec9a13222c33f8b85032a06244488d0916dd472e40e881b16e620645c191cb170a222c44891e316dd479640d881d16e6478e8ec91e18ba62dc28efc7bb16fd47763d487c50f7e2df45bf84e30e16476e3bd8e2aa3b3018439e8599216a1a8c1d0839f23af013c8ead0530a26474e25b859aa3a3131c27191cf8e1638aa8e6c73d0a15472e445881d16e6167444288810c0f0ba43d48429103a20645c1881b16f6358c3e187c91c622dfc37488390ef6116c232818d08d22dbc5b68b6b06260f8448b891f1292281451b897d1972216c1df85170c0e189c5bb51c996da0c4c5b551c78a9a14ea6dec3551b7947162ce91c3a0b621528e0cbad03d22d42560cac1169d46fe313861f02ba04fa8dec06b0cb146ee05f813ea373018400b80529d373a6c5f38631180946de21086270c3e05742ab8658a36b087c1a451b380c20a2473051b182ca109a4e5c81913963c2a8d7c38f07ae075c11751ad8326464a8d5c467234146a622d846517960f6c5da51a78fa622028d0c7d51105272e40c8c2d115246844e5888105d2469c3e4919ea34f22a44e5881918022fc40c391a6992b325464351a78d5616648d149cb90322fc4600859d1152206c61286af103a2e0c413867d032a19e48cf8c0f08b2119c2318bcb230a2ed471a88491396205c0738cef169246965348b671c5a468e2e98bdea34320644548883110a19f433f87cb233f018400c801b002e287a8cec4fb23371444289855109b946660c88cb0a32f01341355195809a09a28c9c2e71ed946462f48b3a9edb01847b64f2190923c824c2c3f1130900e618f8038899b0c7c266512f86be44ba68ac7471a2937c63bf8df09e43167c79050df9026437a4c2c3f9130900e611a80388c03210c3004cfb908633ea831c02b20c537e644a8df8a0a300fc8284fb9907a3ee2266c86b09993cae41f8f2a9e9300f47a44dd786e2375a57cc89d15f13d3e5498f4e9cb3210c72c4fe990863fa252fc36914bd3f9641e8fe49fc3225c7f04a478e1a291a7a6c8451e9929862c28a609b9f1adc6e7516d907a45b279bc70d1e6d43de3e390f684df21041374f25807e3c9283bc89120ed2b864218ae09cb7210c72d518f8f9a1c1283ec38720f93ec614d8fb09f2b0b7c7ca50d183aa43428c6c0610032005c00d89e2a317018400c80170036288a6c0cd81231139be2798e6ea19b02fc866518980c2005c00d8019154d461e0c98350a30b2e7440c8b9aa3072d941118c2a9a5701846954f6d80323db28c0c313067d45fe21f8ee0a2fb0fc4595c355165545ee193832f0622034249cc04912722aa28bcc01f027d45de41b8d5ea2eb20f41f390b2a2e7032c1ac8328a2e3330c6ad516f8cc635228b6c3e710ad45ae21a90daa2d31c8437f516783aa07ea8b2c28b0ee1458e10d8348a2c3007406d4dcb8856372a8afc65b1ac545760cf83f1058f11fc24182c705e5456e3de88af22b31144441515786160cfa8aac6b5037e1b3a8a9c02109ed454639386fe98fb31f41094ec7880a3b1a8a7c7b719760b448a3514d8f0a251a763c8b710d1348619f8d2104952c361858ec680c30184586514b9bc221d28a4c6391c39412682990490a252c4615082a7090501860308b10a28f1abc377514586ee0292703c35d086a1abc386820d0dde27e44fb8971149a381c83c4d7984d609a40e981fe8107225c32f8d7880c301840415143829e11fa885c3f51647190442c406180c2442c5915141897e170289fc3610681428606190a0a27b0d7c06583f106163254897513b81960cba89cc3871cb944de525887280c322ec0305135907a0f8442b513387e611f2898c1db198d44be21a8c86a25b14dc30f4c558e4a3152895cce71c1544a6150847ca24f04f41ea51258ef61b3a891c60d0e9621ca885d10b1621448672a847ea23f04f4312511d8e7221d288dc3571475446639a8c4ca22f0c4c7d35115933225a464351138b4a3bcc79751119d1208b27eac30f1fa9443e08e811b017603ea886c7791005442e2ea8b0ca213144c8248514a20f0f845c35105860e20022e5c8150b95440e5c38bb71c222ec2880c8df08f943fe14587748813101c204807099131da415d8c891cc143f623187d5111143ee2ad816900e13d4e2d58f529dd31854306817702963ba287cc9e912be40ec36850f78e5643d611086fe9b871e146e1498587ce0fdc224898511c943ce51b897f147a183c30683b90eaa2522878c45b110943be22c88829e0f21147834afd95fa006400b801b144143b645b8307101143ae43a8d1902e20b2462d50e9a1ce2f2c44a8c3aa1cf223444d8bcc9c7f2f2c5da8e3f173943962cc88c10d591b56016802b0da9438e5318aef11d9438637f86fd09e208a402350df94f20c5446650dd80be283c3c44af18d8e40ea4fdcaf10032006c00b89faa1b70c2c1aa833aa1b32fec7e28ba6a06721244cc4011802240ca20dc0110835014e0088052a0af004482b4f6d80223db273bc0111ced3b660088ed8811700440454e73802239ca044c0110111010e0088042811b0044046404580220112023c011008d2a9e0088aa69a8700446a14e4b8022392a730c0111cc13ace0088eb29b2700446c9479b80221e6a675c01119d532160088c8490c3004443040718022) (q (ReplayFast.packedGroup 6 0x2e0c40d8b7b1c4228fc5028a3d13d21ac441c877b16e616748e18e6311022e143d58b7d0e4e1bfc37e87b314d62acc491893f153e2db40e18335062e0c54464827709861d9436985170a3e07b42e98b77046a2dc4313822d09e604ec00c41c380c2207440d8b7b16e6398c4408b850f562df4393881917061ac468488390ef616748e18e21147a2a7c4f48b6b1a622d34870831d03861b3c3698719097e2dc42cc9053106a1aac088804ea1c320745b980a721c2478254fc3130bae2a7a19bc0611cc6342440e8883170a20645c1881b16f61dec358883916e6167457b8ab305820cdc33886690ce62ddc62d861f127e18a432586471c42470c0388a3f146e0a4c5028ce505f2479c3d58b7d0e4e1bfc40082df04560af41e791c8a3cf1d7c43a81cd076e09da879c81d16f2218640e88191706206c5bd8b7f0ef6398c4408b8516e62184383873d0e4e2dc45be84c71f37138c3d58e2a90c3018428b881d10322e0c40d8b7b16fe1dec35882c11cc622045c283370ce22acc57b867318b619a45bb88371a122dcc2ce8a6b1f361bfc5be87ab211e32e45018a0513d2252451f8e1d1b7618a431f864107b20ecc3108c7b16da291c1f983cf026a2d345b7886122093e6e40e91ef16e50cde049881d10322e0c7318881170a20dc6848b730b3a3e6c5bb83370c52187c28b90af16fe43cc8f388730f562df439386fd0dfe12ec16c85550a75479e40e88191706206c5bd877b0d62292c524894919fa28046dd876507b209b48f350f3903a20645c1883710362dec2148d2b10ee29245008cb90f5645445be50af903a20645c18e6311022e1441b8d0921e621dc21490aea1e71d1c40e8b730b3a34247318881170a3e6c5bb83370c52188408f861f10322e0c320863f058220dc57b8a6b10362dec5248cfd12f643cc21482e10ee21de442b8c8916da44d41f48b6f11da114c4a28b6b062626641e286b504f1322603085370a5e04d409e80711912022a879ca4912f633f440e8b730b3a34247318881170a3e6c5bb83370c52188430f852f21e6047c40c8b83106e46cc5b691e916de44d421783e10ef23f441e051e980c247ac24f849d03660bdc03850f380c2056c641827d00e10cde40e8819170620dc8f4833716fe46cc5b690af149233f470e88591a1a1de41ec8b6f05fe47b440050af80c220748d98b6d15c23fa45b58b6f07160d2416f82d9093a128c0b08c82866f207440c8b83106e2dcc2ce881b16f61ac43bd8e21238628f451b89bf19ca21dc43987ab16fa1c9c37f86fd045613845b583370b9d3e6e160881d10322e0c41b8af716e62acc31891e923e228dc672897f10ee21cc306860f0ad6145c08f817718b63e6c5bf87ab21e62df45b68727215e0f5a7cdc81d16e620645c1863114d6206c5bd8ab323661dbc5b68779077204a47cd91c2a3e320745b98819170618c440d8b7b1c3a3884532877916fe0f648d9877116da0b5c686880116de47b6419849ca3d3207440c8b83106e206c5bd842905c221dc5248cfd1c3a38843bc877116fd398e684881d16e6167440c8b8310362dec32d8e6323d22e14454867d0cfe19e444186e916ee118c170846708b220ec3188b6d16d62dbc6868313147a28dc4a4897f0d6218345bf85170eed47a640e8b7323e2342432d8e63103a47a45be88191706206c5bd88bb16e647b48f991f70ffe1de490086e9032a47ea900d1ed11761abc2c0867716ee18c42e98e1d16e228f48e6851313d220d425f825d0d9a1c345a651fb80c2207440d8b7b16e6196c73191e916fa20645c188bb23da47cc15b87790d5e20dc684859d031219ec0c78b770c6238748e18a3719ca25fc35688770c1e43ec1dc83d116d947de40e881917060bfc16d82d705f22dbc8fb87ff0ef247ec8d98b6d23ff44d48fecd651fd147ee3bc881d16de20645c1883710362dfc82a87ab084e21cc1e78a4916da47e667e9134a3ef207440d8b7b05fa2d3417f8b6f05b20b5c16d88330fe20d243b88b6b16fe47d63d58e06a3e7201c8f8c73d23c147a67318d09103a2dcc37288bb0e4e1bfc37e84e10b0247a433d86e923df0b6440391ed8b3247828f4c81d10322e0c41b886b0cb62dcc2ce8af710362dec5598b770d1218c40b58195031e47a45bf86b10ef638848e18a3d146e26fc67285cf10ee175c19b8a9f953e20d28f4c631106e1d1c8ef8a371c3a29943bc83d910021dc41e882ab1f29477e672897f10ee21cc30682d50ad6367a8ebc5d7019d398e32d8d09103a2dcc40c8b8310362dec3d485851cc6475c5c2883710e6292467e91df0c622ddc33d87c70dd1479e1e783b516d9477e71091dea3af161433f87d90dd1398e32d881d16e6206c5bd8b7d23ae479c7318b84a3cf20745be881b16f61abc3d48d0910322e0c5b9883710e622ec52589e9010e1bb427084e316e21cf42cc88350a16144c8f584bf08421b3468a877916fe20243e087750556097405151d78e161c345b88b4d117638b48f44e638b0a19fc3e586e89a13207440c8b831036472c8f38b711a12398c2c286e90f8e475c3e58b84a3d70e848f4c5d7165d475e030889116de1cf42cc90b507420e7c02790489a13018433f81891a122e144488b6f21ca1cf42cc90b50742475a731c88b103a20645c191e9170a19f444186e905b61cf473151e980c222445b7873d216a) (ReplayFast.packedGroup 6 0x48fe441919306a148f64f88c6b2456204c19f523b9726083460a440980c2102291cce5522694666480891aa19718e47104fc780c21e643b84eb980c201c4642852b0c3d1f7e3ef90ca9303223c8a4456f80c2006c7e3447980c20d3438191990dfd0a7e0ca8eb882f70d5c106870d0d5e07a436889e513de27c4635893b19de451c378833b067e3e0c1238327065615bc0bd829f08f205444788980a1bf203c86f5237a46e30ec41d8c10a46f20dc4208c0ea46b30344208c38a4671dd43b782e3051927460308019002e006c4e8523185c20a32917cbc7112a30c2874d0e9186d48b65d08895176548ae10687130de148a62bd84bb0a71489e030852f00e2192c0988620a44b1cbc37f51bb831646ea911c6a70fe61a9290ec195243948863188e1ca43f3cbc5ba521d831a188290dc1570d51486609a83d4a42f0b6c40152158e82144a780cf0116e1484e3d58b7ea32b1d048ca521186ce2daa907c8c1220948364958920a41706d43555209927a2392852c6130c1a05e485252078d822dca902c7411011478e4428695094142be5b981c30d822e0280dc061215e478c90288690f3606cc80d84a4a40b0184725869523d30c1425251e3a15e478c030879b10c606cc35487f50949478e03090af03862e045b988691c960c148f184a4a15f070c5c08b73215e478e0da85ef165d42be0308ceb0b2e219c3564f018bd62dca360c5d516e90cde03088010ffe0c142cb8e4b19d621a20e1c81d03862dfc85791e91ac62e1419b88bb0d810cde40e91e30e4e070c5bf87bb0dfe38645b98337100e0b6478086e909e647868f08b749e03018440e81c316fe478c3dd8727066e1ffc75990af23d2358c5c28f0116ee04c4310864b0d813c0632f8b79034e1aaa19bc061215e20748f1872703862dfc3dd86ff1c3247a46b18b850aea0cdc3c98eb31e0232f416f8f950dd204bc3138b770cd22dd2780c061103a070c5bf87911d66478c3938e190aea47a425d85391e02188409881330dd2365c5054f0180c220740e18b7f1d66192c780433780c220748f1872703862dfc70c85750f761bfc8f4876f0ee2200425d854905be075c1558f950a721ba40448071066e1884008816707a2480e0c880c0a15f20745ba881d23c61c9c0e18b7f1c321eec8f48b730bae17442e98b2f16f22dc445d90af09e6166437481ab0d55478e40e8b7316ea1744030881d23d2070c5bf8b791176478c5b8873d0b3220d435186ab02c63acc3ff88090f821efc37481ab20934124900c06104ba013a8f1c81d23c62dd28fdc3a31d89355e2b98d56a3ef292427651f1887e0c4c1a151ed81e202228f2c82f0d4547760d686a69bbf20dc6ef51cb906e38746b28d5a9e77064c0ca834a9def0aac0514d9580c21a640d98eb31009342610f8d94996b02d40954a9f891220d254cc7271245181e136875e838720745ba881d03862a7c5bc85d116e5070e40e81c3114e2dcc65788850c0e16745ba41c3903a2dcc5ba8f3b103a2e145ba8d090e7a47a440c8b8310722dcc40d8b7b117616648ec91cb038620d435186ab16de1ea4314816323e238845bb8a37196a33940c18875036e10d454c4d09903a2dc477b8b7923ba34245ba51dd903a22ec40d8b7b16e6131c8f691e9170a20645c1877b16ea070c8f291dd0f522dbc37491f116ee32d409d8b6d23e737d46b29134996b189c31085170c5232e465a8e20a3e318c43348ddc9def207477b8b72a3df087413351ed903a3c0440e88191706206c5bd877b16e647b43d482dd05c60ba43e38b7d23de2dc48e784e316e947be030881d117647a45c2874710322e0c40d8b7b0e7a16648ec86a310122dbc3148d9311220af471083cf146e2db46728df4a3db207445d81c316e9473e26391cea3d717b459751e9903a2a7c78051e784561bfa8ebc43f21e72664731ca4910f5377641c8ddd1c41322628b8cb8953f20747318b749247065437f86fd10c31604695433780c204f409a813b0a6a14bc29b86e900e2282c1438c890ee20ba474b82b9079d0a660e682788387207440c8b831cc622045c288371a122dcc2ce8af714d6206c5bd86b10ef6070c5258a49129233f45008e1d1b7618a431f86310c822ddc30f85170eca32e416781cd076a0a64472893d04ed070e030881d10322e0c40d8b7b0ef61ac47318881170a20dc6848b730b3a2bdc55989231c42470c51f8a05038621cc43a8cb90ebe19c433486730a2e0b345bb8c5b0c3e24fc325864723ce0a4c03841c392461d1c40e8e6311022e143d581c316fa023c39386ff05ca218419b49238e8e20747318881170a1a2c40c8b8316e618a43188b770c3e2a7c3d5892316fa024c047872721e634ac37f4a9f80c218a4731881d16e620645c1863116ee187c28b862110362dec358874711022e1441b8d090d16167443a8cb90852280c5028949147e36ec1ec83b316da04ec09a813d079e43cc37485310a4e023413f8070924720747318881170a2dfc40c8b8316e61eac5be87270dfa070c314863116ee187c2bd84bb0a7613dc2ca86a2838720747318881170a1eac5be87270dfa13843d887b31a1220645c1881b16f61dec358883916e6167457b8a6b156638848e18a3d137226fc54f8c5b1202070c4918317062a016c46484c321c3475c2e04a9f8ce621dc0bd85ce92470184684881d1032))) (q (q (ReplayFast.packedGroup 6 0x31bc5cf535d80421374210806d26b94dde5689375891a30ea9b9c68726e32304402536f887a2fca9b6c74104014dae9988c38a6d34c4432d8707100a222c9b386d113ca27ac6728a2d10ee2da45e6914518714d9e5f48bf9184e4d962ea9330a6c727944f58ce5145a21dc4168c38a6c3008426b806d0a964d769ae935f832a0634311535d803a04fc312535b88d2119c00c5359899a2ed45a88bad26662ec29abc159027d4d56626935397ba4d465ff85d918314d169908c39268a30ea9a7c1a1176537266018c2f1b922f829a6cc3b186638046164d4d861a35329a5c6b70ddd4d265f686b717d548ee91d8b5ca68f2e9c2ce8ba4a68b226460e53438e6a135a983d30717d148f65f08b69186a30ec6138c03185e2e7c5a584e31a2a08340738363247a27929a0c9e9010e4cfc99e4dd1949627a4043933d267e2f7c6008c331ba230b299fd31126754cf66108bf9183e2f5c2718dcea6771b4468a8b7f03d22d8a99ccee510594cde6188c2315da30da246c837107e30ca244c48d09122012990d337264230da99bc88d1126306a99acc3916d230d461d8c27170a4cce3bd8dd6a1d34b6487453319862308c6158c37211e350468a532f994a36427decfbd18614cb661087ab183d4cae45686a2a5ff008497f93298e7a1ccc26d52ffa646008497f53278842187a992cc010bb6306a98dd31b18754c8e33b8c44a643223c60c531f98623454611531d8146230c402531b983a30e45b48c271c3e2e1444c8dd6a63330945738b25185a2d9c5ce8b8302f70c2c0bd5317987630043308c1aa6134c245fc5315982a19845fd5313907e3802988ce3118421adc60f530f906e20e461a530d97fe198460c530b9a821b32984c66118254c1e31c8c12a6034c049828b390bba2f9a982c5d12607175c59f530197ee46445f152ff8c3e149c97c52fd861631ba97dcc6510aa2eec31c8bc0a5f31b6426e52f7881a01c297ac55109ad4bce63c833aa5e301c42978e72a5df0b9423952ed831602fc07d52eb985a18c460452e980da01bc21252e79182482a670c709228e3384416443d8baa300a21dc43b087a316a972c20b0f5e1bba95ac019256940a64609028a5c715442ab86aca5c30bec96fc453094506e664284150c9e1924519844b02761274250838903714b7640287ff05ae0aac39b80a2a5b70f64207885925b3439c5e48891187147be0f891eea5af0c6c48f52d583ea0cca969c7250dfd3c660928f18a5a303cc1d752cf88d219fc44452cd87ce45b480183be993f1f2c64f52cb80a20982964c46708d2006a963c2fb04c149263eb9248a58b03d41a74d718f8635c2961c3f108fd4b0604f8114a57f464c38152bd88960f4295cc223070e1cac95c52bb99d621a295cc47922714ade16d8804a56b005c00d8a16a56716140ca82e900314ac622a8d2b06fe114c8dc834ca55f201c3ff82b701454ab649288e8a557350c40152998f864a62954c5372465181e30383cea203440452152a787023972952c161036d4a8e00d80170032008a950c89b18593e1668683bf0c523e1293ec3e115f249f44c7529f97ae2f7c5ed8db917714a7637f822b1b0115d62ba84f69c8b028c722529b99fe343294cc8af110d489e33d9226a52f1f0494ac2fd10051bae0df82cb052e1baa949c39d036a045a855c7b321554a461c48d32a51f224c266528d9c76220c3e491b8a517088c1a652898baa2fe2943c6310c2548363fc87ed057d103e208840f00e143ae310861f026a14bc0384fd787e229f423e832714b608dc375c215241a07ba054c891106e10d437586b901510a861f88891106e264451e8a4b218611fc6568dfb054243ac0a78fd69a4f11f46938326a50b0e441c7804e9d63102c7585283a5062cd41b08b30a5070de41b38b88a0731ab481c86a2a503211c4228ba881530fc41aa830b10ea292c5248a5112be238467e88df06760cf46fd8c6514b60ca40e481530a8e02a293fcce915110a4615782909c031eac7008dc6a4fb33f466f527b94d21abc6854f278dfe3c9c38152798b3249de0d686aaa4eb23644164287850e0062939c48710fe1aa2938c7d9110549be35287f70d4d49b6201840100e149ae3918d80a4d310342058070a4cf14644a34ded8d6236ec3bd8deca4cb2d6438b8bf8a4c7112c1a4526196b2497e1bb8bbc9b3f21d468c8d9ea2530a9c894429d85460a7292ec35d062a081483c525b8f7e1f0400b52598ede1dd417187bf0add337e2fd8abd19bd43ee87d8b5f0e22307a87dc7090e2e2d82030c06121f5004603080108837018420d405380c2014a82bc06120ad39de0308e769db3018476c4e7380c239ca00cc0610031005e03080168037018400d4d4380c2350a6d3c0611b4d392e0308e4a9cc301847304eb380c23aca6c9c0611b251e6e030879a99d701846754c8580c23212027c061009d0146030805099630184658407180c201c2641c06119051e660308798a4af495461288191845495640f881b186d494e0e18b811046308a637c711041a31bc416525180c20f3c1e88283026a01c2927c32706561b440a8854511d1493638481eb198e0a9c193524b8e521f14924c4f30e01491e0308f6d002e006c00c80470e01491635787090d9944963589124a4870ae40ff4fc380c2006c7e14e3380c21a043418e32a483232463d830f14bd) (ReplayFast.packedGroup 6 0x1a4c34892b7003550ae325807090fb1b6443e4f939f262fc2a0fcbed283e2fcaa14c5d317b9509e5d294259746174c5d3542397e250865ef85d31801507e8478beaa8070244a01541d8e6a35caa0dc5ef0baa2cea905c8b1241550665f78bff282f175c5a354158b0a006aa09c191031a03040445411a0060ef2a07c3e707c22dba7eccbb5173a30b461b8fd916cd50365d68d0d17853f1647088d9105a2ecc5b28c2b1f8a2e6a95bc2e9256d502ea058c1b112e2f2aa05c891111e2f02a01c09308e95006719801b003250029d6c091031a28e4313487f860a4e8a43ec46d0aae137c2cd9395084221f443f819526be4eb400d535f85b60ba404981950d0e1a4c402534397da4ace2ea8bfc94c32fc460085d5186d21fe210846d0b36007c530862690fb007c5308627032a21f443f8681256e006a530c15d031a04fa236d35f0e6a4d0c0ca8a6108da4d7c9bd93f725664f843b785850036500a9a1d34326bd502660194078bc62d2aa02c36110594d7e530846d256610849af911f0c3e50143b785850036136c39e906ea80b0ba462b808a94c31b64530540394221ccc9fdc01727f5298623692b314c12ad633c8ab4a803005c55a53ff93d22364368882d172a0d9c5a04a6188424d7c9fe8aad14c2187a556c421155a18929fec2e90edd4fee0468a1b0bbe4a8a9fcc739211d4fde00b857d223d4f969f28022a787325c9e1861ea0df286c8378a2aa7eb07247eb446d8db211b29f9cc39277220b29f8d08f175e0c341f3900722d94fbe6198b9d185a38445b352cd861a4b329f6d3a127d74ef49f4cbef27cf2f742e98bfea2072ebc8818b50a75f4d1433b92b50036005c9d7919e8027311433b801b002e004c95153e58bbe2842756c8cb1d594f8e2ef85d5179d4f862a584b909ad4f7e80f8070a687187c2a584b9268543665c790d916b14f76773882ca7b72ecc5c0830d077d4f6661c8c3117ba2ffc615908f09c64f5e39c8dcea7ab19e462253d3861a0f6c1df53d197de2ecc6188bff18562e04186859d0d6e3bcc84753cf97e64f3660193cb8baa30e29e4cbc7211e2f129e3c09308d54f163d5887aa78728e425c808ca38347045b65213a4262df29e0d3bd277f308c6188c3717ba2ffc6158f9b8ef63e6a9dec88d27114eee5ee9025168d4ee65cf835b17094ede6018be10bbe30e29dacc271876300c5f08e1f185e138c71553b38f562f129d8cbbd0bbe2ee29d5c4b709ed4e0605f80f8a63f223498f536998664d063d58c2c8913141c2a8830888db10842368489268220bc236842109124d049b1c8b518894d069c08868a47b17945fb4489a56611b49b193ab26d24d9c1d8842126be4e5421484bf0e0e1cf439f872709b6137c04f801b00de189430f86770b0a196c41788050146123c225881d09124bb465f9319022648f49a08a4b10ee4e9e44793a717cd4eae9b4842126be10a49d584bf0e0e4c9c32d9323256a006c00b919f1f862bf426d888d266e1d041b2856ea75f223450d53aba6d210849af8429089643a425f8707264e196c991801b002e462c7e184db0e824cdc1bb856ea6d310849af8c690036005c26d8a2b2546175439e8fc2a6c711b4210935f256610a404982e9089a118c17082db08ba189430f813d079204d40459363274a21a2628cc5117360d545e44c51988e31429b1d395097e29142678071057e076c9b3873d0e521d049b44a458cb61c1c402888b105e230c34d9337148a1cac9b588cb17760d845c64ac58bd62f42522c353013e443c5628a4517914cde9b39363273221dc52588d9105a4cda236c46d08424d7c9d59397155a187c9d6c73d26454eae2108624955b006c00b8aad09b94e9e4478bd50ba62fda9d1c8b7100911b604784210c4a11b430f93a305b60ba40499395274d4ea69d48843107e2ec29d4cbb7108e30d29d3c805274b22d434353a3811e116443e917990d2208420e815b22f21372236c4210c4a11b430f5357817a4d5a9bbc959102d4dce72f8bb5108e30ca236c08f272e142416d82e505d2024c9ca84bf100a21f439487410e7a4dcc383842910fa222c9b593770cb611b499788c310ee1a6c52588d9105a0d4c1a680bf01f24d5c08e53a197e62f842e98c02a73f17a4599539d97e24e6e2ea8c00a733364461d539789b6137c00f8aaca72b141c2a884dea727179c60953918aa220129c7c5d517e14e369448be8884701b403784228a07140c25b84daa7072f0c1f88b7a9a27309c5c28b9f16d230bc5e68e1f06160d5c1f88a3a948b43a49b38a451a2630ea522d28327064d8c5128a451b214e2e61b938997be177c6004d139a264e0a9c3c5f516954d760da910ea5ff2f842ef8c02a5674bfc010935d25661b749c38019027606543118a390a5e4d0a9c3c2e5270b0a140ec536d88c6119400c52b3a6ba4bfc01084bf09ba108426d806f0aa2187c394873d032a006416d8463089a0a1469592b310424db40ec5383a50620b29c0c3c90c494ace3a0842921fe4d9c959936903b60762997cc3b184e4cbc9b0537596be307c6108b95211e1ce47085367a61e4dd29b2d0e926d64c449b386d113ca27ac67289f1145a4d8443b937f26ca170c5f68dcf17d54dfe5ac914517794d865b4914517994d769b0873526b94df6568884317694dee17482e10ee14de65b48c39170a0dc45b48c2f1872)) (q (ReplayFast.packedGroup 6 0x4fec50852dda5ba1dc26e6cdcd1bea2ed4a1a8baa82e714d40b9549185ee0afa993c31306ca4c9aa47cb8506da2f32a46d18b13a23fa495a548b8c4218943408a38a91305dc096541b80a20ea41305419a8323a4ea0d8e9284f30f0c1df82cd04f14d5e41e9356a90f2e9ca3d8de6a90b0fc45d054838f7a221aa40ccd714d549069208c5a9d7f056c75f547f89c628b44fb922aa8fb2e9c5c78bbd0856436279acbe31e6a2f9a84fc165213d04ce035813301160a32a3dcbf70c722f8a66ac49d09420e7466a41eda55a07b2a3bd477171951e61898b9a9d1f46247478aa69943328441640bb8176010aa3bc42b177551d631c8c14a8e71dbc1718774a8e30d6c1b98b30a8cb4df4701405380a6518e10f834906a20e349c0543b911250ec30f544d8bbe2f82a24c59d1fed50ee2bf8a38a63f1d0426d531b974210d45c34fc59f8a292a211c59b2636108a8bcc1ad21c92ab69cc931e8847108c8bc87c10f7e2ab28bcd17908454e669a281a0a63f2ecc5d68b5123822ed45b68baf176e0dc498f535787ce0f0a993c43f18dd0a1e1438770a63f3294666531b88423f7a80dcfdf0a5e023c98d8621032619ec060901b26394c6e0988139203601c2968ce0715f947261a8834925a2010a6e6cbcd177a2f049be8dcc994b32947e445098c3e1424312517988421dba80dc281011139ee71a91c89c572ff460b94591a5d172e1a58349008608948dc4423a87611b425f87070846166c993865b09b6141c394874109ba108403686252376047c0c78c45116a1ab44349179036a125441083d909264e8c1a587a9279e406ca0c93a91dca172c4f98a49220621eca0d843f1719172e691895d12f6518c7148e5b172a07a45a74509831e4d5a211d43b08da12fc38394650cb64c6c2cd867b09b6142428387290e82108c2e58e2b184630c45b28c37173630aca268d149c57172c715888b21d21ab40da94489c57172c9d48aed28e20d4c88781b515d23f6452589e928e64e322e5d3112752309c5db8c39180630ec9cc8e1f185e2da45cf831313ca08341b28ff713e231ac2e586f088474c4433b867b0b36196c9d484bf1cf6108c44590e90d5a06d4a248a9b15c62c845d98c2318622d9461b8c2b17fe4c7c3bd87ab13ca38ac67289f11966139c274887b1f761d7c7ad83b7119216a47fb4d4b8bc62d22211c4bf0b3619ec33b8e7b0cb64ea42118c23186230dc6158d150f56352a211c4bf0b3619ec33b8e7b147213742118624a4eb06d4872442380de01b432d93a91b6e46ec9ab9451003a07ec21188c105fe20143d4919310e649d41a744238846501ea03835306663b9a93aca4b06a649d2a03d3a9266e20b4a2c9461144e28946918ce51a2a4d044394e7ba62230e460192b51cf6222c87486ad036a501a73dd39913d628fc61d8c351872309c99a932f1b760dfc46082ff1cf551be59d85df166d51b63e382ff26e1515e5d98c23186230dc5cd877b15c235045724aeda66e20b4a368a271a462bb2029c01700a63db41a8531ba8ca50ec236870726aa142428387290e824c6c25f865b270e4d149d4859b09ba10849e7806d0c4a515ca378db7237620b405e835302314c6e988859b09ba1084312806d00de36dc8dd818f003a1a1c0498585045e4c741a7837f263551ce9ac8d1506ca2d8a9c3d34528e230e49c38c1ca8e34ea4a2b946f1dae20b2623cc4718a22daaa37ca27144a348c672946715da21da2f8d34503422ecc5d185f1175551b65da843f17392bb69ac843f15d951ae6138c3518764e6462c8e20a6374c6c558d345156151a628386a2a8cf2ed46168c33173a1eac276544397c2510c61c4aed95da2eb29acd35917292bb65768bb0a6b32e6476a8ae495632ac40d09359176551962cd9326a8c72eb45d891c10d621b42a30cbad085e2f0a26ccfad09b2155c30f545f9a5e423c60b545d976a10bc5e5545ba1d22ecc5e4842f26d551665d8842f178d515e5d98b9b087e4daaa2ac1e9170550eea1d8507289e3112a29c2ff1009500634086832801514600b813ea89f19e445694478b361a8a7eccbb5186e2d9c5ce8bcb06ca10ac7ec543b9f5a13642ab861f285b19e49aa4e4788562f0a43ed40d10b23884723446d90fa1ccc43e846d282b155c9d6c73d09bd4d7e33b858690fb4d7c36e887d287650549d684b7097211b42ab944f0c9601c4a168627079a0f2415f87fb288d513e9af943b09a24d52a0ac4b90eea4dec62b83cd0c4e0654a0a544b972a0d6c5bd54438be230729ffc2830ee94d7e9af846d26cb1924622535f88da155c26f872910fa50ec25c84b7272a510c3a08429097e1c1c9af91b70c4e192c09d83cd079201c463a93672622511c0ed936508964b9c9ff944b184630e46188b6518562e6c368944d9ab23842a25d40928932234a0d8bf0a7ff4c449b593ff1496506ca0f5447a41a0afc95b87e9288b161c00d535f90fa50ec25c84b7272a510c236819526464d7c00d544388c6119400d86810f92161aa20c7370e8213629d6c19527593df67be8bf8a87f30a45b192fd17314de65cf8b8506164de2a1ed43d183630dc44f8bcaa87b50f45e4889d183150f644c889b178150ee236941da83a166aa1cc3cd0c4d50de0c891b8a86b28d45d35411907a503ca088de6a8670d94637543196d22e147f88b4aa85f06845db542d8cee) (ReplayFast.packedGroup 6 0x22242a592690eda1ef4018877109b60a0c20180708edb222430e83d705060a243b680710806059426d901b27ed288e36c8285084611b473e931f29f60a14211849908da1c1c511886925f2152c56a4a2394461ef4652876e9ecb06cc8724a238cb6288c652c61d07a1288e88f8fdf0ede496450d8a0b142e287c3d494f8911318941e5877480631a0c09e803127ed136e50d8a0b13c2278c4ed93dd03d2329226cc7bd11110a1621184990db2288c26c888b29f63d947ef828510d2102c20284db272a1d041008e97012616140518804850b108ca7d8f650c4a04d47ef84d9111653d47d68a230db211b425f8707268a43a433b8019050a0bfc1e7840100e2154440287a926c61d049e0d3c127694d8e87493450e8a4cd68729137836a506226cc6d9263e4cd421184d929ea3eb436c84990e0e44dc9b18868a26f196c25f83d9080a4f3c5808b8118622d94611913718552c0698893dd144e348ca45883f18422dfc5808b62a9174f745138d2326225404a6592130da207a45b087ab16c54cd621184d91eca3f7c511846d266a1d04a4583cf050a53cc00c548ba66a51042a8806f0db21d047d68499084613647b28625026a196ca7a846d097e1c1c1ec8427060e2ad49c2936726aa4f0e46093710f52380c1a984a3036a405a9c2cc27186a536461d53359f5a1b6424c842309b23d947ef94f5144611b43839335079e3a2452e932327094cd6988933526ce196c25f83d927865006a65944f1862536461b53c39eca189409a8fdf076212fc2008071003a31141ec86772052124c2e5931929e25364a6944d9a9ea3eb42118a230db24c4424c846d097e1c1c26c861f2a0a1d0428b827f079e102c15c840126ce4cd4a0093dd289e4f0c10194eca89f4f745138d232622532c99d94550da150065c08c31186e2f246118c2b0f5632da9e1d311266a289c5168d2313ee4f0c6e386f10b862ff29e1cc2d267e307a12dc21b0692096c0ec4fad94461b64211846d291604ec9e187411f5a31a400c87cb050a086417e82eaa787108ca45813b14461b64a7a849908da1d1428393c30d02500464f8018a803513ca45813528020a141e7943b084e01bc26e543b8f9622bca2953c388da50ea55acc31186e53646114a23a9ea108c24c846d0e0e4f0c32d8f65223e3f7c50d8a0b0116278c50a94ff156a285c3d5883f1c06222c9d7889510d210145114ab588464f0c7b2911f1569541630f86210a9604d40385503973210d45e355019dce380a55acab5143553fe021804506a60d6c1a78a20a9fb04ec1eb54fb8c3e152c97c54f9906e53de1b88e02a9eb1c8439484daa9e719dc9aa54f1986230845bf8b63173207a472654ef86ae01240738d20a9db09fc0ec513783d222cc3d5883f21f244daa2ad45516cd53ae46086a29ad735746b554e9978a10d45cb4d6b97b22ee46b58b8aa9cf28043af54e585160f5a9bacb95178610d49ba54e397861dec5e354e18f52380a24cd41d0db2136c39e8498a9b718e45f644998db2136c3948498a9b3345462c8dbaa99b30dc5b38c2d17961eaca6654cb98462d7c5e1932d29993a5e00c93851d2e0b64402506f803208949c24499988a1b6426e806f084620849ca84db08da532c88f84bf0e0e1d0499594db09324d9c98881db03f607541e783d907fe43a4a69932f0da227944f58ce5145a28fc30f865b10e641bc3d58dbb185941be6188bc7228a2d8a24cc4bf084611b4a658821223e1b6426e84db0e824e5499594db00da41bc87288c107fe06d4a3483cf01b219dc199849926e20b8c3ed506fa656536488f870721d2534c997861f0cee41bc00c9385044a4cc4a6fd4dd0baa47d65fd8b59177a2ff48fa8b8ea9bb2fac5ab8bbb17da47d45c6533197924cc421a8b9aa65f43a49978c38a9b743fc83754d9827619ec31154d797d653562ea8bfaa9a74e346115385a70a0062a68cbd90bbe2feaa67cb9b179210d49ec54cd86ee380a995c6792655532e36c8420a86b50d407c4ad981262b62a64c22b0691531e1f38ff0a98b307c5b08bc514d22df26b0c1e91ac229a291ecbc508562e5a211c423247a1cf426d523d8e66108a79ccf3917a248f45f15475a8ea2faaa3dd47b180151d6a3a8c2ca0ff22a483f51fda3fa3432a61cad110b153066868d651be952fe5688859281e2edc5b6907717414a6e94d94b8a97b2e94a5dc5d5174d52e64168377295939061068e40a96f2164a078bab16da390c5d054b5a81e52145b654b381ea46e2a58ca3d11b220b4a57d4ad06ca0ddc5c454ad96b217545ab54ab97622e8c5d78a2d0f561adc4fb8565174d519e9f7873928cd52a60738f2ca8df1ce4276532797622d8c9938b98a04b2ecc6188b6518562fbc5cd8bff0626384435b859d1f4d37265db8c35185e2da45cf8f910626083435b8dc9122d27663fd84a2930f196c35346758f561adc6e78dc710e600fc168856d02fe23ac4ec89870cea11242b28b5500722dc280bd46f204a405aa53c14f090552965d98b6527b2528601c8b80a7cb005c9f2545990ee5284a2c54a39eda46e41a754a18f56524aa4fce03293b0db4a4dcbbd293317545dd40bf817e010a7c6cf8d176d525e46091dc9b9327dc6e45495976a2eac31c8ba4a9272ebc2178bc4a86b064ca1a530da61a30e2a1ac18b0c453e467c88bf288471b6421153fb802e))))) (q (q (q (ReplayFast.packedGroup 6 0xc433d86770036004c45d84b90c4a04d450f846d20fe51cc39387330e7e1cf432d84bf0e0e36d434c84df00de36dc40e8427079d36de9b3931111760bfc40e880527421ea46e888729b6b22ec39993950d59122643987ab09b5004e01884b90026187a0b9d4b92761004e01884b9003e12fc00984890c4a3f7c0b990d510d21b6441093971116196c38388a3116e22d4394874127524f3ca45934e8a1313449f644898a12004c01884b9003e11b43128fdf1b6e43542448157268a288c8744ca586ca2e32623cce509b24e82576c8c129e619ec00d82ff0cb6288c251840f06a64e8455694651f121eaca684aad97664f44a508b64913f2e346da8b388a134f5428445f19c8e2eb2284c46d0062004c25c81730db2189400f8db702ae01ac7ef90d50a12196c01084bf0e0e17c455687290e82227c0fd940728b52ab601880130972189400f8db70db201b426f489f976e30ec9c283e1179917c632d8707144642642f887290e822ab41bf8395270d17c684c83530e0e227c39594430be22ecc61b8c3118462d94a2b877b06fe2b9493f8b808be3510c1a98aed06fe17c2511c8c10cee128417f801a913f1c1c3a283070942126c4608353070e510c576945689b351644394013806212e423686251fbe04d400984d9111621a4205840500e2133c5118c46912f227c61c8bc9112e306244fc89f112a224c5e0489f983a227c5e64c47a7d24bfc44a93b089b300c425c80131fbe11b426c8a238d02327c00d44d98062311c03784b900261b649ca81731fbe12dc010846d09b21cac6528405144631126a0cb7303d22d5a511c8b51445329643487e520e61c12623c6d909be1ca426cc0310972189400986d9104205cc7ef846d0e0e13642678745194a1014991801b0cb6518c62394cf1871311e6238f8916024bfa652c03109b201bc25c817300263f7c010846d10d20f3c147809327492c064168a2519ca20fc70188770f5653a226cc0310972189409a80130db220840b9865b097e1c1c038840b10d222dc26f8741279e2c046188c2b18462d945c0883f0f5607a44398d411f91004e01884b902e6189409a8fdf004211b4009888b09124d1487493af05fe1364a3685510d3249b425044d9994a122401093af21d20bfc44584bf0e0e4e5440287a909b2133c9e044d9a75e222c87482ff09b211b493683ce994b122401086dd09a6291403844898d0219e400d943d091250ea522d0e9275e49b40854013a7aa004a3fcc3f101090a1616c82be821709eca484013806212e40b98fdf0c4a196c23684bf0e0e042c3fb87e50ff2004c39087290e560a141ec83cb1f5a0ffc461932f0cee006c175822b148a32942834fad897218943948721026a137c037842711824d52142c0130e521f9409a84b7004211b41e7828500de0a3c16f87048a0f2e6c21a8bc8869f2f0c6ad8b94850b01c413d94f30035004e3fc87e5026a196c23684bf0e0e004c1ec83cb0db22ad41a78409099e53cc00d8f8905d6406c10194d905090d3e38384bf07b24e143fc87e508da0d3c93684cf29e63eb21a7d385156a4d9c32d88c3289e141c33b801b043e0baa009c46d279e0f3c136834f26224d9c25f8707002630dc6188c2b184634543bd87ab13ca32cc3af4013879e0d3c25f87070026133c7c4901b11963e6e5f88be3179e3e6c5f5501b97ae177c5fc4013804201c413d80129f5b4d9c32d901b277e3e247d6911f241a21cca4f8a4b170627a468a520da4261eac61683f11789447e5bd932d293d3eb67d6949f265a53649a0501b91821a1a7d6cb7b170653645bf4a1783d22d921a7c6dd09a2134ca798071003609ec906410b806212e40b98625026a3f7c25b846d02161cac50b834f0812101c1ff85511447288c3e3880505b21c12652d32f295e4d9c99b882d144e289467e8ce5253e32945e58d5b173932964168a271a464d6421a85df1779288e00d80a30ed90d3e1e7834f143f0b5c26c434f80420d3c1474a178db220921a7ca170035042e01884b90c4a3f7c0b986d9026a11b4085834f099e01c420483cf04f60aac3b6801a869f4d9c32d846d097e1c1c3a294f300360bf426c83cf07b210241ff8ab5270a154440287a910e6292467e929f1f1217ac5f494d917e1042e01884b90c4a3f7c0b986d926ce04d432d846d097e1c1c08584cf0e8201c49e7834f004207f450b801b04f60be415f4a178eda0aac1e7410b82164d523b6c5770b0a2012085c031097218947ef81730db24d9c09a865b004212fc38386770036042c267874100e207f49e7827b05f20afc1a7c3d924da5002085c031097205cc9b38625026a008400f846d097e1c1c3a282fd09b20f3c1ec9243156a4e14085850727861544936410b85fa1c1c10f82eb0f521f9c7018353069e0984a1a810b0d59141e9c28ab526ce311c41693371c062894a7487ab19ca136e5e38d5b1731136613d82e3272201c224cd50110e630c45ee8c2b17fe292c35b80870ac905ce7ef817328e6006a211c8a71c750a169b3934c80634ca42368423050a00c424c86d90842222224cc88b1cfa21a424c8c971436287c44684d9142d126673e8ca5223e3f7c50d8a1f011622649d78679143900c62118285144600c4a20854b111100c6511846d08460a14a7d84db0db253d424c87070e8a141c01844dba1fe1874a724031897e) (q (ReplayFast.packedGroup 6 0x3ff44ed92b526a6208c6fe8ffd256a04ec96d908d0c420f44821816925e14b6e214845f089e43a49bc49db850a3ff46fe873525b6276c5ee932f0cf64d424edd2db050a1cd439b87071046276c9a9c67b26a9276e6fe8ffd13b60a2c00d93fa93b731d43b887750f5218744ed819507ad276e32d8019233e005c37493af106e53dc4ed52db8e6a4b6c9f453318ba62fba997c0171f854b6e4118735277a0a147fe8dfd0e6a1cdc3838c4d1ad64a6c09d862123660a0c821877108521ea4906529b8032006c9f2520d944a339451689f710ea32ec40592daa37b4dec6c151b38c8e50aa7fed37b1c271f048d94dfd8a6a1efc3b74285850a35d639a93b6850b208c142494b889a4242142c2850cb64d9c39a87370e0e4fac9f48d6b144a252ca684d6ba95a20b4465837116e5252e67288730f563e2217ac8f112960bd2142c2850e6a4d4c1429118988f14c40464a238a62006a26dc06f2379126677393dd144a23646728a22850b1cd49f6849926ce1cd439b870709b653ac2cb8621026a0a1403846758cea423a49cc3570616083449c44db89321cd439b88230e0e311c21484da988f4d9c62344dba6ce4edc9f4870727ba28b44fb84db1ad6080ca688dc71f1135ae1a48351075e043493744dba7ba28946728ee711b2288c51689f727de136ca74887126964d646ba8d6b007a2c7c5ed8b99178e2dfc0548564988f4f64773882d144a23646728a2327412b563c1894694474f2443a92131446423c58d8adb15260a846164a23963e2b7c54b82a11865282e6168b67186e2f2c5ce8b8306ee4bf24f1c2b9084d126639a93ed0c8e192c03893670e6a1cdc3838499050b208c460828508521134227844b27b24de4772882d144a339443a87a92426407ca1f8591211e4632142c305118249b49b184a1191a06b482183cf270209fc156828506a126165058a2113c6286c4ed836525f9126639a938b0e0e1cdc39a86290d86208c9af8ad5147a4d34623833514964d9c24c93cb17e5126642a878110b2288c90684990ce626149c29252930b4f742ea8d75145a2d5c585934917d62dcc4fb92e51309311e56a8a3d269a4d9c42c8a4b276e4e1ca67920d144635aca744ad591b22b549ee8c2b09c62f7256ac08711b24f743fb8c389447483470547f79856373c61846d9803604ec313434fa6120d3a009c6d90026155c018872909bd1b6639080319446004c9b2803082172b8c5908c2b16ca042c611446d98562d946118e13170100c60098557188e1b64009855709ba007c9ca8421006246dc313864b15aa11b409f81831bf911b623680130aae1b6426e8031236e3ff456a84210c4e04ec3fb88ad00363af63e5888695ab004c2ab86d909ba00c48db864b0842189c00f84df272a18a425f8ebd027e060c3558ad50e0e222ca35874111824a6ca2d4ebd8db200c48db93951d7a4b9ca0c4ebd8026155c36c84df0e82108426e8031236e192c03893ff0c4e04ec01093951ffa18a423684bf0e0e43a49978ab508120f3c15682851d7a1f9435581b726620e0c1a45331a6624ed6a6f9374956b29849da8ab5277f2f241f88b80a76b526c9ee8a271a4633f499f907716f5288e5118012850b0a1411753ad9c7a3e329d2c5eb17bd4d2e5ac8bfb17fa2e3c106934aa72f2164530529b94c252f494d949aa7231a7c250538793e627dc67e8a2d27ba4fcc5c09385a0ee2f229a7cb57041a2e329a6cc3516fe41dc5e34ebd8c4e04ec9a6934f1d7a006a9b1c8c1060a49b4250849d036a0eaa9afcbff158b2b145f15359a6961bcc2718bdaa69f16449af534d8ff60be4a225341a26e128299bc6af0ac94b6e6008bdf0aca30b23fbc7c9110e1fdc2c34ebb8ef62f0a26dcb0109b507f693682831cfa07f4182926d057d311e39993ac95db49b41e94a4583d243e2018c0130062288e39994148dbb2e8c5aa8bd9171639045dc450998362eac8fe8bc0897333ac2508ebb09390a1616f828482f717945ee403180264d94018410b82f62e6a018cc450cf2004c2ab864b00e21a54348869300624ca433d84b90c5211b425f870705f220143d4810b0a121b748748a23081e209236ec67926ce19ec32d8a6128d621cc5248cfd10fa530c1ec8a228a13004c2ab864b00e218642369042821700c499480130d261a442ab864b00e20be440287c705c612e433c93670d2a196c314846d0e0e1b742688737057e042c2848aed14c2107c6238a3725b5042e00985570c9601c4018932905f21a4c348880505c61b7415f873709a21f1c3d484b90cf24d9c33d80210cb61c1c522810b080e12649db503fa07e28f225cc0310026185ca399329188900c6a0e80138062004c25c861ea53f4c4494f53298cee19ec00d532385be0d2298fc72d013d4be6a6d8c16a53f27a404386cd267949fe1e782d70939134e5fe925917d9042e36e84d324da042c0384f9b83422ed250fd40b1876307444e8bcc8027287c0098db58e7a3ce250fc013103200c40098a1f0cf61cf439984b9272e189250fc031097219ec33b801b28e611b4009907f0e4e1cf439984bf0e0e287c6da8f9b2742391ca114f9b8d3222ec17f81b5100a1ea49da8fad1f3641ce83992598ba6447e2eb8b36a13317845a0507397a2406e2f68b3a9f373e6c5f64fad97ae2fa42f68b409c8f22446e8cbbb1b6f2ef42e98bb8943f) (ReplayFast.packedGroup 6 0x2d845be8c1f1bae0dc43bc877f105a004c5128ce517d62ad445b93510bce21dc2148039175e10144348f1d07a1179e3d488b70cb6179c60a86490b324dc443484950d514d461b8882d144a339441f8e031c16196c2148039175e101484688691e3b0f3c09d813d190a09ec13f89db23192ad65be8b6106e2307c0f48bc5105a28946728a2712ba348c5498adb163620fc9a887b1156a21dc21c8f1d019a0fbc1974ab58f621ecc4168a3111be2894672883f0bf621c49af85d515694d7e0b8866508fe30541ec8649116a21a29a8c83f1c06196c65d9314a677060c0ab81b69977192445a8d7a956b2b6c58d8f5089330a149888707240e4e342fd94ad0f5620fc1b8882d1c0633845138a2d144a348c50088db13ee33946e78499211d0c7618e800b0a421d743b3877f208112666f882d10ada20fc70d80391bae07a455a4321850a1c1c9b3849908ee0c845738b25185a30946198b6726d22e0c1b8882d1c0633845168a25041608344fb8ce52676373a190c499050a1d143838320895333345128ce5145a27dc70186ed19763c9425489a100954cee847856d02fe00e46a9432186424d0a999d1b30d453d462f38d4e96031ed47a84321a6220c845b08b7d2666307a190c7ab16024d9c988938d064229244398c452832196c99cc59925cd0c863bd8d2319fa280499d91251c4236ec6a083d90ebe16cc136899906420ed45b6844b079d2c069b39339144e348c5808b6116fa307c6dcc1e922492c0699c8a2d13ee289c77293110f56380c32d8ab111ab2d7c4fa8b9489334d9c14293110e0e17ec24c93dd144e28b46918a0113ee23545928c2d184a30cca2e8bcb16ce53349b48b831b8e373ca2a83b1086e37c46eb856d156b3c94368877d127e266c25490410a423262558ca0119fa38849af8cb891ab1c1c1428ee727ba289c6918cfd12ba36e458093670f565404500849908524c4446a8ab1261236ec3bd935091ab0a1438393dd144e33f47738d2312ba36e458085fb26ce235451689f7093210a43a28599156a043e6e38dcf040613841a48351075e043c2864db9a62230845e38b7f16c62fb49a6933b07e207a42df832e96032df45e28c1f07e236e255ad367050a1d1438384bf00622ad4a4587ed0c52196ca3448d5a7ba28946728a2d13ee289c5008cfd1a4612649889375160238f4a8194e927de4cec8a7912510e21dec6e38dcf1c4236ec2548543054606fc65c875f0ada235413b53c1a56212729ded2b106954ede2cb8070a75f2ebc3d58bb098f32e946fa8bba81630c4c9e98dbd02ea02c463c538b8cf61882142c81f05094e164628998a64f03cc0215103961e2b2c6a74f9b8d721bb2704c7791a2d35d65b9835b17190a166ba8823050935ae2f58b54850b1cd414293e89a2f25f452583bd10ea19d61368e08850b0a1433a878d0e6a1cdc38393bd26fa3a5c68b8d6b144e25ec88187a90ee209b47cd9207271248361f3830d0779440e9068f9b80723c0274bcba30bbe2e9a650c37106f62cba33ac8230ce931a65b18b550f5635745ac46758e0e0a1439b87350cea4edc74b938a8ceb17ec33a8b29154230bc61c8bb7285e30ec61a8b69170a0c341f3868b06e232844168a2719fa25745368de722da3d842da8e9f0a8e3f0233ad3730bf631a45928c2d186e2ed46198b6717063e6ca3387ab06e21a2c19a8675105931a6a528c691e0119d65168a2513ee339433a4c6998d233341b88d1796aa177c5ac4c69a2060cd49b985fb144e28b451288d919fa25744bd89f719ca52ac9cc8de722da1a2c2a38c691a2e2bcc5b187ab0ceb37d433a4d1787ce0c3401c8f6106e2423c65d88771a32335c74f8b1f15be345a881d339144e28b451288d919fa27dc6729103264e2dfc5be8b6b1c222d32993d32718d32d846348c28a64f4c9c3d593f109da00e45a74e97911a30ac6188bdd17022ecc5f787ab061a3a5c4f992fd9aba2ffa74bca6d1c4b16745ff4c6980724fc262fce7b185630c45b28b8117362ecc1ab8e11041a10fc7124c47a4da4af2505d26d0ed718943b583d48daf0ac41e742858dae0a12283c50718711b6e41c8e0e84631cd439b82850e0e282c36d882325fa10a4231846108a211941188c691d2e311c3408c5f03b14bf6a168f0e98d34fdc64b4c47988e006c8cf8afd231a3f0c2b7918b142a284435b889b280a51fc0114c47988e31a274bcafd231a3f0c2b786e9233e462c1b2830b2709282e39b82850e0e18a436d88231d2e46cc9e0888b115e279c9d7842908c242bc5058c5125fa30ac6188b6517922e6c41c8dfb041a28f447090daa5fb50fc4168839144e33f46d18bc516a64bf45c453c1a36638ec9e193c113ce114478786190d060f5c00c828ea7834f0c8d993af08521184228846526da50f49e053c38d02329a9e0ce3b051e449c1ea89850c32329c00d53af87a218647874e9780de136c33c88ad1e1e220471d842908c2114423287e70f923a5c6f7919f1f86006c8c5889b13094e1e3e48804a70b226c63753818a2e1d9a142c81f05092c067738b012a0650fc5bf5379a6f606549974d679ace21d29b1c6210c3e04d42958070a6bf18a428b861ea6ab0d4c1a45353827a325c82183d10c4e46cc0b4854d0cb14d461ec8606a11b410c84652dba3661a9a846c01107a1276e630808c850b1cdc39a82851bfa))) (q (q (ReplayFast.packedGroup 6 0x336c2cc88710e8e310479b8b230b8d3106383882d0b3221c455a883727352ad623b8a2d13ee24343578f43144e348c66d8a2519ca1d1c6a48877156a2c8e3468f1d17052ad667e8f51141100c614287450062196c517ccbb1889217e421885e806300c4a6b48718f22004c43849a18b9a31ea018c03129591e2e2ea8b58895f1e1c1f98e80806300c46208f6717cd00c63c5865b050a0c843a287070b3200c48a2882d06f612a446081070c8e1a8a254cbbb0baa4dfa083c599118208f497386ab0f7e1f040d689fa80630a143a285990f161abc32d8321144e28b45188d2311b6237c01884a9063e21c425781072739262638388c1081e08f43d487e90f7e1f044fa919f173a06b46e2490d84161edc8a3468d88525174303c40924a1171e51888df144e348c34642398a8e1b32083c59910e21c1c0838238895f16640be837706f62c0c9738aee82fb026c04b8707049a083457d817d160623041bf840f047a1fa43df93c082fb026c04c85c70901041e5138f51144a33943838a2d13ee453c41b86af1e861a2c32d85fb156a21d468c87a90baa41b40b8823d24be196c11e817d144e1c1c3578a2d13ee3d0c51888df145e24345128c6b0bf612bc0838bbc847b166446082370f26407a11bc07103664b6a083cd231e6e1c1c3578f4319b633f427e910b090211fc63d88e507c226943038f59133223dc05680a7001613ac3788237047a1b3c0838779174e2cec4c491b300e206c4937498985060a0463a802290e31e4429786470ab9171e04d8099085210bc2418aff07b20f3c73e83d1050604f48d9912d139108e65138f51144a339451689f7229e348c79b8cdb0b321a2c357865b09fa17ec11c85c706ee0dec5dd92e71671171e41b8a2519ca21d43d48d19161628b44fb8f430b322f8c3398c5b18f6050c75984491776230480f91b31645112651888df144e33f41fa914310b108e658588370d5e28b44fb8f43144e348c66d887102fe451c4fa8fbb0dda15b47928d4f0102268427390510b8e262402589991f920c6c11c8f4108913d4667e8d230f0a49142a18e1c9e832c2c5138d231e6e336c51888df19fa3edc02583f51f924e5c11b94a689531c1c3578a2d13ee3d0c5138d2319b6236c4ae874719c212a45c18bf128aa0dc42f38dd71f061b443da8545098641943398c0089531c1c3578a2d13ee3d0c7a084a89e8700fc01e86f09e8320dc5128ce50bf61a2c55a8d1909fa17545ba8a9d8d5e289c69185cd1e6e336c51689f719fa07a453386d118f6239447484c3134a181c7ac8a9d11992ad63578a2519ca28b44fb914f10e205fc8a386ed007a2ad2670caf706e2386a254ca2519ca1c1c51689f7229e20dc5138d2319b6257467e88d90b321abc32d84fd16e62b1c6a08b0b06e2375c54490a70da21de45d284a90f5221c41508bbb1182407c63bd1b321d52c8e038852f0ab92bd61789132956b15b48364a6787f22c8a190c321268500c638384bf15ea00c2523c2ad22cd28268858f428d1b44a45234607801a081c27586f08b9b13243c286cc895f083437883410b9a05f47a843218642535a1d9c56921250c8641f8321050a1d1438385fb0f561e2c1d98a6715e612bc4398a4b010e373c290882116cd148641f88731492280467e8a4b13d237748928d151b7632e42a182a302aa159c7a09092895f208432d87ab16ce2ac44f98dcf0b862d621d9d31109fa0ecc41087ab0a42196c2578b25156227cc6e785c3161d14863d5883f10e63804525823913d244949ce44af86ca0ddc3d5883f262213f42fd852113e629246e7908f0c0e27944f58cb3095d14862fd8d2319fa336c9ce8d151e6e38846dd85430d1a16e40aa8fc0895f15b42e184af059a32647b584ad09d614844cd89a4895f15b401f817f010223d44c489a7089212bc2758917095a0edc3b346079b8e373c11c85c3224a30021d9c821105a28946728a2d13ee373c5138a3111be1eac670820b107e380c1d98a08895f15b42e384af09d50ece847817f085215b46918cdb040e083410582030f5620fc64783b308ee181c57d837f0691181e0bf856d1402081c106820b007a3c940408f9713122664224831b076e3d242568c98876710a4500803d107e0c7c2fd83b318b6026404d8b03164a120c6fa877b07b2181c57f43b3940233f401e883f1f2e266418e83b1076636eca2e431d933624fc18e4a09905a289c67e8d230f5620fc5f88b0b1a2a38842a184a88f170a149c64499836a33da190c28526221c1c190884b09322c7c56f8a97184230a45bf8b631bae07a41b88779105a289c691895d0da215145f684c31e3a2f1c45b878b05263d846428bb1080a21a23c5c3710f16282450688ed019a3f5463b832a8bcf07a41b8882d144e348c36884c3145a27dc46d8f8312ba375c7dd85e7101e493455a4f1d83d20dc44168a271a461b442618dd70a8a28b44fb88db1f0628c446f8a2519ca257478e87b520ca10e4894900d0f16203c5068f7111d941961b888f114121e2c02d924d06224192806d1290f16282450688f111da05c41f7847e9e3b07a41b8882d144e348c36884c3145a27dc46d8f8312ba375c7dd85e7101e297c55ad24f201a0caa2f3c371105a28b44fb8fbb0dda1bbc5128ce5144e380c43a856d02fe3c947a48f9715391266142832126221d14383883f0932) (ReplayFast.packedGroup 6 0x2a6c5718b2118562d946188bef063a1eac35783b1156230c46158b2115c627cc52487f725ca423c2b68a84863b1dec41b86af1c2227cc6918cfd14f234542e68e210986190454641cd850a308c61b8c310ef630ac3d591f3176607342c48c591959073614287070bf60ec45ff8c2b184630c43d58e07186e282c41b86af16422b8c54d86710ce6167418e843718b624fc4d082771f7607344d9ca6d13e526863bd875f1bda280c1fa89e913410c766158c310f5630dc41b8c230d5e2c84571936b211e13245258a49010e25245008dc725ca3eec18e8c5a88db117c22e932f0a6a1efca1c8772820f041c622417d98b602740b8868e820f05f41428745006230ac4d98a0917de2e0461b883718461abc5b2870717fe16740838a4b13d23cdc2e6846c820f21dc0838039176511b65c08c2318561abc5908ae31536292c52489e9205e252467e846d0622299c82e41078b3221c4936810710ed2826142803116ca308c5c081e9186e30ac38388f997924efc4598a0b17de30dc41b86af16422b8c54d8bff0b3a282441b86af149e292c6a488f8949f257c87c902f12920cbc261831118e526ce986865b16ca308c2cc88711366230411e87bf0f8249dc99741fd853207f24d9cbef170230dc41b86af16422b8c54d870717924efc4598bff0ce219cc2ce89b3141318fc2e68c59272d26ce50581e9106e1abc47c895f010e43e44a4832f121a130c18880cd248123e641b8a3d0542230e21b8a088c0f257c15042378f6a13a4376417d80620a146118c2b0d5e2d943a28bef02fa08dc61e45c79e6e1e1c5384299889a113c99742378b32171c4608bb3046e19ec33b932f0f82514a11bc59910e2103c4608707046e08f418287a90f7e1f0499781ad1b8a2e6ca3789f482fb2fbc3a38c37106e1abc5b28b2115c62a6c38385fb1792282c14c817d176647fc7f491fd0f0a292c5248641010e017c47489ad17fe181c29285670f6a1bb2303c6af0b3a266418d8319119a130c27388f882fb2d9461b8bc9141620dc35784fd0e0e171c60c8639153a26cc303806f0a5e16540be87a90f7e1f04439932f149204ec67e8de882fb230c0be49b38c7220dc5908ae3153610a443b8a4b1492293c0438cfd13be2434885805f18f626cc0ce855f0f6a381c5cd8c4188be2c8e22e932e833b316c04e819d0d1d171e2cc88710c0e171c33b937885330a642ca887126190a6661b8bef05324c3254ec7850b9a29c662c91488533196c5058747106e2c845718a9b0e0e171c5d9842f07c22624320863f18f628845258a49010e24348048298944310bc41b8b2115c6346443a87b718b619cc5ff4a0b9e6e316425742999a4625ec79b88ed18f6251462d817907820a641df498997660f843a388370d5e2c845718a9b0e0e17eca6194c1147a28dc2b887b713d217345ff86730b3a316c48f899b06360c6429288c920a2130c47c45c78812171c64b912d0c3e286c29a828b1ffa0f5409d8fc28b8f46cc1418c75224e0f5450d861b21fd0c8609a8a0a850349b4928410788524942018d4d700620a141908745020e171c5f493930f1e004c4968649116a166465d88690cf619dc67582810f82496c994801913c115be00b856e8b8f171c622492d8f1e14bc2ca864d0ab921e69288eb125ed171e3c787070c9222d42cc8821197621a4438867b0cee33ac9ee8a2d144a27dc67282810f521f0492d919310f2451c99480190ade10a410691c914410a06402877105ae0ad40514107850a4e34a568107188905f698e880505ae1dca083c031050a0c843a2859910e205f41a9837706ca0dc41bd85c7020e19ec33b82808b8f2eec5b98b391182103c0da90e5094a0c148d94281925a23042ea9419171e2dd495181b508a6103c24f41078b3221c43578107145a28944fb8ce50b8e20dc43982810f5208f45dd45c78b3221c45e5898917050a062cc88710b8e21ca083c59910e2041c254417d86420a143a2859910e21abc01884fd0e0e20b45138a2d144a348c4fb8ce519b63d0c486817d0cf619dc3468281153a380c6a4887714e21ea45f88bbb1ea23cdc4608ab502863c6c63d8ba518b604d42238c4717192ad675993de953b4df441b8bcb233e230493687c105fe11346ca84a094e320b451689f70d5e3d0c5128ce51c06352443b87a9085217545de92a311820bfc6ca84a118022a742078b748d1b2c2c2f3c5d5161d0a064168a2519ca3fa451689f7121a1abc7a18a271a46336c1408bf117c62e9441b8f511e6e42f470188770f5210a421c8c5b18f6050c7598071050629c4821428188ee1abc4168a2d13ee3d0c5138d2319b61d1c140880f26fa20dc78e919f17060a24204868d079e31bc22e8b9c850311dc3578a2d13ee3d0c5138d2319b62894672874710ee2ad479b8b2282fb0a14383882d1462237c51688db06421d142cc8871006205f414085e717e22eec41b94e10479179e38386af105a28b44fb8f43144e348c66d859910e2310441b8bcb131208f45c187a90bcd3106383859910e2380c2e3c7a9047a24b20bec59910e21c1c0be8ce085031c1c4168a2519ca3fa451689f7121a1abc7a18a271a46336c2cc88710b8e2fc45d288371ea23cdc7018d4910ee1ea4214843918b631ec0a18eb300e20a048218283027a31d451545c788ee1c1c357882d145a27dc7a18a271a46)) (q (ReplayFast.packedGroup 6 0x21a45c087ef0f1e1e6c917883f0f5618ec32d86770cf62ffc997859d143a2ecc217830d21e5287690c813511270b841e8463b8c92486c3104095850a16bc611803111164d148748c37012a224c5ff863b26622f7231dc67b0cee4cbc5ff883718561abc3a0859916ca18ec618877b143a2ecc99a83d90c52191c42d8bef081e28dc2ce8b8114e30c3448f4a1d8f560bfc3578707080249b41ff829923662e042c489e513e232cc6e3875d0ebe080c28b826d05d61f74009855c8c77166433d8677265e18ec3e085b1156a192c8724893806243a444585af268a4fa442fd13719ed16c617f87c11b2902562d78c37106e00c48749345050a308c615888b0e0e0254618877b0b6219dc33d93eb265e1d0417f8b6510be2ecc8128453093a0d4c1bf889290bf19dc14c93408b6316bc1428bef006243a49a2888b0b6216bc01890e9268a222c42f489397020f9c863485f97de2ffc67b81b5282d08f613d83ce812b16bc5f78c37106e00c48749345050a308c61586af111618ec11e86770cf62ffc99785d30b3a0bfc3e08bdd1b2a1d0425284a1149e2d941a9842908a62ecc5cd8313012919964b4833a847b00c49a285af17de43a4142888b047a16c63a28bdd060e0c74593423d8c7608f43df87c124f24cba2d7c0311126222c1428707151a287432d8a7118de225c6098c1517ce217c41086af215e222460b87ab0b620f6420288f90b5e19945ae45af83d20dc4193896112b627ac48f85af0da116c64448c171042217c43487790fe216c45ae874117aa369459189e50a2e3394312887b085233522d8c7790b622c5c47c830b257a2e4a444c78f1bfa2a7443486251fbe2224a39841728a131be5388a8d18de31cc6758ce1a83206d48144c738062222c5468a7118de21a43f7879b03661ab2637c031188f2254a4d4a1d943a3112591cda50eba32cc4f24b178ef21e6c2d8813511f12a763c7852f2575287654e8a8d0062222c5918c3d162e21a450e8cea987b1e9420a886896472a340188895111635ec9d84b178fde4cca556c63b0f1e01c4434815b0c410c863d28869055e0c843b84a9d8062223454e874127112a760188285268a2a344458d7b0e892a369b28a70950b006c58b4a71806222349ce4a4fa4da11342504a2f9a4625747af89989443007406c4261872607d41304a1d8b2e53aa504c83f1cfd26c67128948934349a44344879885210bc21f8bc910f22e6a4c4c3db06da11f2496cba7061a2dd247ccbab061a2de243ccceb070e35fa290ca7b160e2f6c3d588730a424f5a438cb6d1fd22dba3b5c30707262304207849c8c77165c43841078c761e1470e4031820e2fbc018874127cd0fa63c383e91d011a3e81688e48ccb1d0462642879bfa0a1c00c466380424aa2143c7c1050d171e4608cf489932eac6f38b7886431f9c351431d873a06d425241fd975e34345e241cd82c21aa20dcca2b0c7228720bed3532406005a087c5371bfa3ff436c410b826a189a083c031013b1d047564031850a00c46158c2316ca041c3bc809d0f1e30c441f87ab021621cc52589e90b121322085c09d020e1e94642879b0f1e00c414287450cb606e409a8620813b00c41428c230e0e17ec61b81cd0062042c5d98c37050a041c3ee87f10fda1de45b28c2318562c8454d874509fa1c1c3c98eb30f22050c08791ff179207f460c81a102fa06645f788370d5e452431c8a9d0b8e28dc5208c7b19ca277c4d8868f1a9202720fecbb323fe2f248d98f6482fb2ecc2088dc5094a12845cd835308523f14570410f82862d9461b8bef261a196c5d98b21153608f45e48a0b226a262451b863f19ca31ec510410b806230dc1428c230e0e17ec0e68031020e1e4c7598791050a1d146158c2316ca30dc0858143106e1de43578b2115c62a6c27e870717de043c60c91490c722a742e38a3d146e290463d808719ca277c4d8890d1a9205f2087c2851856308c5b28c37021604d438391b3021e0c845c081e911f230da087c4090ed5042e0a187790d5e2c845718a9b0e0e196c5f78c771832198c3329149153a171c51e8c7b010e243462d41078062041c085810f186220fc4108aac8373196c5d98b65184606e45e488b7104206843248d7a837330ac61887ab1bea292c4af8a690991043e0188c2b021630c43d5883f020e004c5b282850e8a1c1c0fe8e0110e608345258b9b010e043c45b840510d2321418281b8821f30ac0878c44833b26c40ce410f8b32208465d867b0cee2c8c08741fd8cb60a140838a2f0e89042e1428745020e004c4968031021622dc675882110d237f45c08c850c9213340fe410b80620a143a28107063a2d946118bc902162ecc67d84c990422e02236c5e9168d042e14287450062041c009892d10960ec44108b8108da042c43c819508ba37f4997446d8062041c1428745002624b44108b810762212c085846d10f1042e5b288b3184607a45e48bef18562e6c283810b041a0c2c86d896912ba16f4195431d8cb632ec98641fd83fa2eca083c031050a308c38385fb186e041c0e6c1cd185630c43d5883716422a6c29088730e721fda0e6cbef050a308c61b8b650e0e073418e8bb30cb62a6c5718b21185630c43bd87ab106e1abc2fd8ab113e629243fb92e51f76423c7928f9702fe266c5ff905106363fdc4a484c90766280c65c431d8cb6) (ReplayFast.packedGroup 6 0x1c1c61b817b17fe138c2ce93c31bd22e6c189820d14e22f24794932f112e1ea43de9359136630c2538cb9b062630ac3ee8f2508561adc4b48c310f7a29c2792cf25185505ee0b9809d00222fbc4568c190e6a05ea794c7cb08b2221a787c4e30fb937a66f48f0f08d24cba6f4c4671e1d1f767208c81245505ce04e87350022207c0b98679189905ce04e817300221cd46f48e21046308c43ee88809c431fb41184de98f7a1e3487e810f0ee237f4145929b1a2311949a9808882e700440b986791ed5288e3e594a2932b128c24f8305084905ce0088f0f002202746f48a1b1ed605cc22d8459132a1a8c30f85970b22288a4cad1b30c96191c3d083051a2226520b9ca1b08521cd439b870702e628b451289f718d6388436e85df1e51388623484671c413dae88c809c9ecb15343134f29a1b22d641b28b8e9c434f0c44092a3002e463400c801b0f5228546ae8a109bd3027439a8011115a3132670c83d2419186630c9042813b00449ea8011013a3c3a62fcd2319fa28046f4409d813a0044670846308ca4cbc62f93c299c302740088f291146338471093c31c664cbc22d8f0e99c3004479493d50022228c7b2936519c13d964518a1a9e5302740088f29115e3d947878e331ecf1f2c4414f6580223ca4457809d1e1b116c22c8f0c9ebf0c4c1f3911a9e833acc6fe4f29813a30dc5d98c2b18461abc0088bc9188a19e44568bff17de167478783e1107a10a478e8b9b062625244be8a3d1f093c967208b9a9e3b11a42338f0da7864cba538c3e1107a33f44bd9135077a1de47e84847908e29c204ac679115e02543248ceb21063c3c2cb9272813b004404e8c450cf23ab42cc920b28313ae618989989c43116464f4ded8bbe2f5a4c2c429110d191645787cb21dd12a61b88a88813b4e3432280110952311433c8ded130a2084383809d0e8a3354314939d29623882322c645268539fe230928d247d38960759050930b00449ea89849c03006400d89e0930b317c2548ead0e8226126f6c4611e1d26160088f0f0852118c23084652786005c00c801b130937a641c8e211a2a36ec3bd9125005a150c1ec815505460f3c472826d13521d7c84a876486731bc419c891e9b8b4be461944a98c8a004462f84a9188a19e46d2c64919c136565348b569a2f2f3c5e88b710b3a29c267dcbeb17c64cdc5e74ce98122024c3e4846b110d2656a28801b132933869e188811e1e1f743e588691042107430f921d1447288c29d44a998be1914008870726e6311433c8ead0e82335431484a91fb231ce9e18c72895321f451e88d9297212a45e14cd58b324caa65dc467110531ce4408f0f0f9611a48cf4c5f802222b462245bf8b7e1b42593d37310fa525498392f90ef644d45dd90cb17812c8e5af8bc31c822e5258bc1b30d512ab61ce84a29547503c5514a8d915e43ba50dc7bd1101275e44193c326b5225e22d8683110d21e6232936d0036218e00b8a2a8c8b191462247f7978234345d5464580221ef433c863b915a22020b7c16f034516be2ce85ae8c3b2db41b98b328b5f210c25c8f288a4f04f404644b990863c32243cbc506da2df2216c843085e0f6c1868d1687970e6406b81b11d89086610c92c68793017c4eb864486430db45974299815e0342142cf5925ae231a0e6c5f717c1025645a863a802300449e7403180120c640e083bd078610b4096401389ce23f2008c285006216bc6158c23012a0a6400881cd19d6219c4328013064215f42bb855c864316bc0188c2b050a308c04a801105320734675886719c230645f7817b006216bc6158285184602540088299039a33ac43384050826222c4448ce110ca1c1c3a0859518be2b6434387db1e7612449d141cd8cb60f64357888b0e0e225c5e488210cee19ec5c08bff265e07345d98843085e0c3412d922f0f5621ec525895f010e29a46ae8b650e822f7212dc78f0f821dc45f7826d0b3a4ddc1de41cd8c9249a4432859700264adc2ae861d07ae0b8c16b880480230a6404a82850b5e00c444581cd082610146758415082e219c43280110c3e22248dd85270a92311438386a9036a06b42498487092a4354997834b26e2007462f82e724861d0496541cd853202542d78c2b0062222c14288971792192412d8bb3108610bc0e68321245e1eac1e441cd8fde07343cd43c990422e045d9830d0c9230ac3838f811af625f45ee808725f90c861908aac84b7308c4108b810c922f241ec8c2b0d5e1c1c2059269081a325c75c80110c3e2fbc65d8a1b07960f2409d85270e8a2f7400c821904b607642638b9b03b61b446748b2a8533025414285af184630ac357803111161c1c5f78a8d104242bc58b865b097221a444487790f461e6c618883f0f560a645d987f716ca1d0443c8bdd10f6131c98547f7861a30ac61887ab107e1abc5908a9b0b12279467289f11966247c43d87f71b8e1d742d185a10886159c7a446178cb606cc5ff84a10b3a10a48794299826a18942be829889732084383864d190a193c32486170c32218c182876d05322c8c637932f164e317c3a084b906124ada637c1951edd2c9e9978453094212741c4908a964751cc9bc8f6f265d0a6614c83d0962f0254018888b0c76311255ac30b107e1abc0f483571c222a7651789f28c77192443487ef0c761e6a546c88b17de225c5e486491042)))) (q (q (q (ReplayFast.packedGroup 6 0x27647ff8e0d0d5e138c2e98b57171a4d3c59c831324560d8c640889e8b7f025439e87330b7e2f5c5f490ff8ba62fe27ead01b13b116fe04a873d04623c3c6b1937d0b7e3f54a1386af0e7e1cf487f8b551772345c7888b70a1ff1cfc86c940f0d5e174c87ecb59177a2dd41b4830d0109436653f8b0b158e2d5c5b98bbb14d20da421786069fab207404a45bf812a1cf4a1386af012a1cf439f8707103a3f545aa8bcf1a2e2dc44f28a3712b60c341f381e91bce16fc1964fd5a1b227647ea50f196ae2e349a78b731a8253bc59c49d991761cf439f809f074206d408d86ab221e06444ec50d98d5e1cfc80d90d59b922d645f18b3b16ea0c341f3836f0109424e48f89e51991406e1c5873d0e7e027c0da811b023a49bc079864b01b53ffe59b8b55179e2f445c580e70b3a0c4c106904d23e13f566e48e0da0362f8a6e4c5d30bc22ce26dac5d3174520be7ff8b58846302544178230876b38ac3d58dcc846302546da83b504620254399873d0e0e37245d78c1f185e30a45f58bd9185a2f14263889107c253626e4c0950e660ed4118873d0e0e3724a108e0d17b62f845dc8ba31faa2f5a706cdc926224dcc8498c2717f22f0c832933d28c21674271889113e638344cc50939b92424c853c5d317f9425651e8e80a1271dec2e98bbd18062e9c8778c889b932fc45dd8ba517da2fa45f9905d1b913f568368dc98ef6322644891f293f322445e145c9898e4cfa2c3cba517da2e345f48b5716e61dec7af43b58462025439f87330e7a1c1c1da858718062fec5e88c0117fa2f8c5fc90ef098e34544f289f12696371c1c582030691161e86a937313f24c442c38b5517b62f3c5d18bd70b3a322418685c899131dec48f89e50b12172640e8b708b0f4c442c3856513e6348c2e98bed17d2449440e8d408b0f174c82e43b58462025439e868b26e61cfc39987070bf610a42e4855f0b0e1ea41da8c03174e2d645fd8bd118022ff45f18bf90ef6131c68a929f13ca25f452589f110f6243488181791a9a20745ba43b5812a1cf486a8707012a1cf4399873f046217242c387a90b224dcc1da89f9a3462fc21dac0950e7a1ccc988873f0e0e43644fc8b5517b62f3c5d1877b0b3a1a8c314909513ca27ac659891f147e1d7c1da885a93f34c4485345c9a62217245fd8bd118022ff45f18bf921de1dec26386cd13ca27c49a5845308aa4a8a2e4c429262227e42e48da493f34dcc2298455256227448cf8019002e006c3748a2b1422278450a830d0b3a131c3bd8ff68b934c449b98dc9191217245aa8bdb179e2e8c5c5859d222e38422e4c56513f227dc4b88a4d10f6174c5d28b8d269e0c4c1a185c9122d322682e906d275e1eac2ce84e316c63f545cc458784620254399873d0e0e16448498c0317a230045fe8be317f21dec263929f14062fec5fe877b21de473c2708c890b0d43be60187ab17f9424e04a873d212643565f585d317b1424e11880950e664c4439e870721262ed461d8c3317e22f7c9b48d5d0b3a27cc25c81c2a1270254a0185910e664c4439f873d0e0e424c86a90d89b234c442b289f313ee348c5268875283e131c6c850d997ae174c5f450d58716429c5e786a323660c1480f82bd094a06d488f50a78aca174c4f98bed16ae348c84ac77b0b12070a849c0950e7a41742e9906ca117484c5c2506d97b61eac5f05065a65a309a82ecbed0f562fca7ecc89d177108c61188f0f9b6a0252639d2a30032005c00d8a110ba628aa118c095114e22043e587a927862214399873d0e0e08c47878c7308d24d6c964918d2546005c50889e1142a28ac27184c723b53c3e3f387cb114e11ac0c386aa9b4b4c449b98baf18523f64616489797762f3c5c68f0f16ad08c622d8231231a4a8c00c8017003628444f08a151456138c3bd91ce813b0acc15c84a0812b025404e888b1436004204ac09d1116225c0088c45012a3692812cc0111322fda806cb9d11322e4a44bc09d112e40349ce889b11163114812885f17794096a0c8499293140367568896a013305444c8c2c9fb3307c5f58bfb17b22e5c3bd84c7062651227e2c597081d225e9b98897186137a61ab8b80912f3f145b28011013a222c5ff8c2b0d6e30dc5d9870717de16747ec8c23112e1ea43e48de917360c4c46b48978ef61adc5908a9b112e221c5cd842906260834536891712d227cc4f5834325ca34d466380eb01d2077c8284fd9802202744458bff18562ecc39a8bdd09c64f0c6f48b9b1fab0c4c7d3922a9f8b004404e888b17fe30ac35b8c3717661c1c3a0873717ba308c3bd8bef09c6167426391cf1fee1ea4189889717350cfe0738363067d3f0e4be83be9f07116422d932e9f0318e48e24f6f96c22d8c35b8b5716b22d8c5a6859d108d3dae2bf853a9c4302449e34cd188fa11fc161816d19a134462f48b308473150c11c4a718b0615fc25e808c936722c487847eda366489c30f47e5830e064408d423188b2116c8cf417b8602126a0b9c83d2599043e5f885d718010276008809d0e6a50b4008809d02f6207c0b987e50fda08c440f87bd0f1a043a3f6c09d02e600440bd93c30fcb004440f87ed0fca26cc710810fa1fa043c3b8932f051634424d9c7ed103e37f4710417b813a1cd4008942d02f5225e78e888282f7027440f817317de2ecc04e873517ba1cdc5b28c2b0022) (ReplayFast.packedGroup 6 0x3647b587f306a602543ee8c1f178a2e5c5fd842b062616744b68c8716860e6c1d18f870c0e362c6178d631b4925b61f0883d12d2238467e89991c62358c61788911c123a023eec0d91ed61fcc1a9809512da2a3c56b8b1917862e545fc842b1f5e0e6c1d18f8716f62d7c5eb8e4109c623843ee82a12622358c6134fafa1aa2fe24b6c0d91ed61fcc04a86af12da2ef41f08faf07360e8c7c3900fa1fa2f427d7c09516763ebc2f68bd09f5f22ec2cc8d890d5641fc65793c3030e1f2c951496d8d5e20f43f980950b3a25b41cd83a31cf626644b48f870ba61b727c3c8bb0b3233dc351811123a925b604a896d24b2362645d85990d561a8c0b191b3036e024404790491012201c3c987da92db22ec83f8caf0f9611ac0c386ab0b3249623f9c8bb17d62fa43f9838b23b20e5c1cf83a11cf62f3c6c490f117c51fce5d28be90fe60e141c790d9027e2fca3f9cbeb17c62e945dd83e1107a0d4c45d868b171a51dc1898f870fe6166435586a302c618a44b64f8797d22e941cd83a321b2161c6b18bf292db2eec59c81b7190e061c4b4907f19fa2fcc44888588fe72fac5f485fb12da1fca7b5c0d91176459a7b1cbcf1b922f8a72ac8bb106925b65dd8b3928ee2e345e78be311220d7c189870b17e6321c6b18caf12da2fb43d489f71ab904fe45d907f1ac632bc9e1846708d204fa65cc35506b22cd23f9c83d17d629fc5858be917762ce4a3b8b8d179e2f8c35783e106260d7c3858c8712d2348c67e897b1b8634342d7cfb9201e0efa284c313209a39021dad373164e22745dd86390a11036606c8caf0f961ea46b1931126e6229c9e18885103a070c4e5813f031a116c23486270c4239ec28b8629076a2c9c284889d07e2304c6e08c168a132e845e18bc7281e37021daca3d147e252450283b50b3a2fe465c8bfc876b2fa465c8bec827f005c00d91bf1ed601b42a6813f0c4107f661d8c01262e16ba06cc3b506a603640fe87f30a12306c5458ad3162a304c5f38bab183a40d45e08bf70d5e10bc2ce8e5516f223e4784c949054139561c2839b17261fdc59f4509943e14245da8bf1184a30ec600931717961abc9be859d1fd2292c524894909720c4c5c183851739142650f8e550a1218e48f84e5587364c02706c36b0196353e7d782a0895f1c2ca6c43b5876a305460e8c130d5e03645e08c1b206a2eac5f38b1515a62a2c50f8bf70b3a20745bc88f9097225245248a3d1b9a42f47f492fb221612bc3db8673229933e69bb8e5a8fef0c4c4cc8969225d0ed606c83b50fe751d48e243b5903a036450f83b5176a2fc46128c3b18024c5c5e58b830d5e15c62ce8fe9097229221dac81d01b2287c0fe809515a20ed441a85090c7252dc79c8a3719ca25e40e18dcd02b218848db861f1c1a1ea4896811f0a6a0c349ab84fb04da142c3f987708a130ed45688ba517c62eec5b9830d07c210bc6978a49099325ec7c343b595a22edc5f98bcd184e3e445c2830d0c72390c357905a82b3287c1da40d981b205641a9839f07160e8489b8c1b18262eac60e8b7916ba2e4c91d8a89087e33e47704159917a459a06cc8bd226502f605e815901b107f60fe88bd111618a42fd8e550992306c5698b1518262f9c5d58c1d206a2f0428487f70d5e0f8421794c10ae228f451b87b712f2353c40e88f89a9f0efc4a481790b3a353a72ac62923891ff63869124899307f445e888b09b618a404a91db103a20c48db8e0d0ffa1322706cf0323b51ff644581a11e72013482985110b1e1ff427d826b004207fa264c2310d5e3d8c9be84c9061a450c78444c996ea2e0c8e78b6e83fb395440e8629012a20d41a984c91c1a0e8c0fe44c9812a20d43148a1f0992287c8f8d1db23e2068478151dba3b62e928c8cbb90bda2cd2264cc1b18262f9c81a8bf711f21324357859d20b5450ea5b8a3d129216748c84e55903a025441a839f2285332e357870d199507f650f8baf185a30bc60a8bc529262d0c0fe8e5515f147c61d19300a3c317445c751db97e22fcc5f18bbb239f19848fe51c5943e2ebc6168c2f262a47f45e24897974a2fa45f186af112d46ee3868ab4a293156c8a45167812a20d28a4c553101102161f38084a2870e8489b8f7717cd44de89b8f09273e0684447904a9c1b2ebc7068c2ca26f2fc45d28dd117e544ce04a83971069449e3898b5ea23f47845b94f77a6062fda118cbc3175a2dec6138be918262d042178f76812b08c440c8094a2372fb45fe85d1182d44661ab836f1661296652c90da9f4f3e9c2b240b1885602c27afcba516e62d5c7af8b8ca22f005c4f0509985ca08ca849cbb517e230ec60d8b4917962e0ca2e8f76821f043c5a44ccb83d2032c665504b97e6406e8258c029e1f14bc323861e9c03005c700460796fa2c6c56d8a9316c22ebc5e29493298a0da43034e0d985e30546e8c88f034108c604a82310e7a16fe5ec8beb0ba62fea118c0950462358c2df873d274116fe2df8bf1012a1ccc61286af0e7a2f7c5da82311ac64df439f87071802167440e8b8328aa0c3484945bf812a08c46b1937d0e7a3c3c2df88911ba202543998e0d17d22fe484c881d203643562eb8b40a1331cf43998bd717f2276484c4e0d812a1cf4a1386af0e7e1cf4706881d20363ffc5aa8bcf1a2e2dc459b895b061a531a7ffc6af21a93836357873f0e7a)) (q (ReplayFast.packedGroup 6 0x2394312890f0afa04b40b58686816302c418f830d0f7a1a0434188a7110610a409f815910be174c2eb83b50cea1cf4716883506a60e4440d883d0b3a205c4b8891f12b62b0419d85d1247519d67ec8bd482b30c7c09f88a70f7a220c40d81590cea1674a438bf7177a2fe451e85e512be2f445348e2d105d19d641e830d123e475451b895b17822a1460992fb14d20b6c3bc8b5d09931cfc4004159907a0c34425831f02b21674a3d914317ed056618f940f107a0c3448f91d512b6132209fc8a70f7a220c0ac813f08d60b6c40d8be90cea1cfc39e88968ceb200440387791b1e38b47af41598f7a46ac4eb92c910c502c6058884b107a0c340ac8a1f10362c9a058c6810d06206c05843b5967e227459a40b1914e20f4186884b063e02c4169885f0b3a247c51b895b0cea0ed42e98bc118262f545348e2d16b9217e5fb889d177919d618f940f061a212c51b895b076a132659f8da117810b4e5dd889d17cd02c6453883d061a212c18f8b27147a28dc52189e912be2384043894911be02c42ce947b17ee2ef45fc914314d217947b78e2d17a102c64bc88a7063e503c41e8bbb16162f8c5f38a7f158e2fb45f48a690b4e16a47b784c91c5a345c271870b249a34d489287ad05a602c40df8c7c89932eec453916716720e3c51484291446220a018c03124b603642644663940a245a264cbef17fe23042e9885f17b904ce5248df48063496c01880d917fe04cc5f7442d83561a9a099c649116a174c6bd8bdc8063496c06c8c2b00621adc6188133124e43a2143c4d500e104ce06c8c2b00621adc61886af18461aec35c8c3717662f241ed925b061a2fbc5718b2115361e344938133187210b44af82870c7e190466a4287885e47fc33a922e82671e3406c8bb324b6249c61c842f107a0c3414991b30cc6132478786210fda1ea4038828702661dc26dec5991d91335647288e9118e24940638329065a0da40f74927915a286a018c0d9176630dc41e8bc907b6496c1868bff17de16746158b21153602542fd891f102e245c51b895b12b227dc6d08b47124e215c686910b0a8e16ec2e98329065a2f741a9836903b60a945b288d311d2013448a892504ce00c410181ef0d921bc42cc8e8a924f2fbc1868c37107a167440b895912e2247c4ad8bc907b630ac2fd888b21d2335478e8b9b18a23c942158b2b1b7a436c1078ce11a9a0a5c0f789271ee624547e54f1d9e3a221266acbef061a0f6c6d08b470d8629a42e98b6517ba01342cc8cd50a26474c28a525b81b2311269dc5951a752c063868b009c1b0fc470648c39122230a8aec89d22b91fde42187f69b9b502c6e6523f876248fa917c31f245d49463c692dca22721048894c95861632527a8c88d1ea1493e345928ea49b1c2c99b52038b3e480a8c4c7cd1152220433c867d11060654695870523120b843bb937b0a9e48a2920c33d01d603a497951df9082477a461c837118545761b5915c9e7b211479e50f18e1643c2823c837208d05f609e817c9b9b21ac6e640a9807a02a291fc89d24f929661aa8a58a45f0c34a08487d9cbe21f201cc86b007127664ec8e0885eb026c17a4a0b9122282a90dc44d24fd47fe44894c0a3fb22448fe51e39162478a8e5c89123fd453e44891ca8d371c248a745b18d3616c2486c70d1219483635b92e4a40720ec943433791820cda8bac30d22e936f61858dbc911322dc44449b38cfe26ca130c30104c104ce09a813290ff1e9443f51f3861a4d5a6a6c83d1a9947c61c392e0a39b16648e651db87624eb27c3c4771f0d30f645b8c3c9e5322bc79450838cf2420a1d9c53f0765314618f8c50a02f209c80b51d990d64df2030c2bd00c147561868639107a416c6f35197873a465a8e7c0990136120a8e2c78d1bf946fe0558278a347416ca5b516797c62eec59c87f317193f867f08bbca29b25b45d251378652211c4ad40d990320362741ce8317c544ce5f3888f17e544b645f8834992b032c1ac8c94a1fb1eac5368a491c1543665f885d11835435600d92a30032005c4fd85d7145513261f084c8a1a709ac13382fd0465411e217889107c2264451e8a4b08fa44d443a82ed0ef2411a824c39b106913266fa94c1149218a4264500f874620d27f0c5d7166936962178da49f0f32e41af8b2e9e072fac60a85d117f539067818baa82b328f451b8ce502b23e448698c3495f32f9c5f18bbb17e62dcc59c842f1fc23ccc697413fa8ee2e345dd8b3906be04fa06cc81b01b104fe5f38be317762e3459c8af91a3a1fca06cc13f17e203646008e4123463dae45f91d89c8304fc5f880d9012a390460091a31b1322ec41a8f871b11390609f89ca9c1322fc6dfc3a1106936961f0830d1c191fce189835f1b7d04fe06c88bb1ed60d4c3f9813f071647641cb839f07423ebc73d8607010a1fe692c8ba68c0f49645fd40858d5e49645e88b75010a2d6209fc0d91ed61fcc303839112da3dac303839101b21fcc09f8bfb070b175c5a1413f9ed6181c1c2940f107a0e3c19a80d90fe604fc5478ad716322f0c53a8bf916f62d7c2ce830d1fe2256c48f93111ac6309ca308e0c827f3dac3038385281e0e441c780d90fe60254357813f1b124964807460781b23dac3f98353012a181c5d78bad17421abc4b6839b07463e1c5b68e7b16a21fe45d1496d974e1f762eb8b328c0f) (ReplayFast.packedGroup 6 0x43bc21a8d24869f16741a7830b0ba22e4a661cffd0f263acc87589e714390d3e41b8a1f2622247c4cc8a3714924bec1a7877b1b8a4d324f0ca1f17c62f9c5dd8b8d13c245dc21a83f1218a18a46618b570c422ce465f91fa9447288c2d44f6f806a3cfa7b3c1bb02c228727afcbcd173e0d5418583f1184e30bc5b48d1314761de47fe417d811e04ec31086270a9a279c26d865907aa059c0be8f0d9e1a14ec010828e9e1b14dc145808893c32f8c5f38bbb17e22e345f991770373359483b40358386209c0588423114e272c9e180350d06005c2d4801b00324a8c0208e510ba6218c39e919a806b229c21188851ac64db42329311002e16a400d918b150a4a8c01a89e1142a06e444e859d0ef620e48e14ef5907a210c61d40b181623112736c84306263bd2719c8af1cda4f0c7198f831ecd39b64578f0d110924c645e88348c2f27cc91545af8ba22f022c3cbeb070b174460a425b8ef22002058c1c3006300c40428bef18562ecc058867b0cee19e4997801104b60e1435786b7184630c446082ff0f1a1f0440043858cf230e44218011061a2ffc61589b1140628f42e98bdd070a22e433c8c390cf619dc99782ff0b32399440487a90f36219430b43858cf230e433d8677265e196c61b83e70b3a12e42e98bdd061a210c48f895b149227cc1608ae316422a6c46082ff0b32399440487a90f821de443d8c3110b61d7c21f863f0c8209c413a88ed1e3624c427482370b761bd4196823b0425096e0428031016219e433d8677265e2ecc5f78bff0b3a30ac32d825b0d5e1ae435d8c23103e30e45e4842f07b60c345718b21153630dc87491cb23fa3fa42a38641149629244af8cfd12f63ee466a425b98722f2421783db10860c3425c8a491fd221ec87487ab04b630c2058cc45010b00c4058867b0cee02141c28baf13a21abc35b8bad17622e947b78ffe870b19dc33d85af070a206418f86af0b0e3d7c7ff4a75873e39b22d7c8191026202c33c86770cf61a2c32d85fb0b5e29d45498b1b231a30bc5e28c2d0582524c8fe91cb112221dc31f8641149233f44bd8fb919c223b44a28fb094eb17ec32d868b0cf216bc3578a751fff206c7cf4fd98ba62f6a7cfcbf90ba62f5a53ac5fb0cb61a2c33c85af0cee19ec35b86af11761cf441a8f9f10360d4c3578813184a2f0c58c8ad7151e36948238a7511c202a605490789f3f4ad46138c351edf1e346bb4085806202c433c86770cf6196c0428beb17f62ebc617859d097229247b7838597d62fec18f8efd07093dbe5e28fe91122206461645718e7e403a042c031016219e433b867b010a2e9c9a389d10ae22e945d38db51ebf0c7c78e4571976e2e9440c8db517422ed48ec831f117635dc39e8779106a32b451e89491cf60e443ee4085903200c405886790cee19ec32d831f0ae2161c0428c010ba62f7c78ecefd0e7a3c72042c67b0cee19e432d831f0ae2161c77e80850e661cfc39e8f5f1ec749645fc4f5f907a0f9c186831f1ebe3ffc5e84f5f8b3a174c48f8b3716aa256c7f840859e3a021492c8f9e810b22fc186831f1d3220d41a980849e3b166474c8f03809e442277ec8bf1c1206d41d090b70e7e027c887811d023603cc8dc80db05fe114c84f45878b522fc47d182ff117e1b0c2c38f631c1206d41d0873f0946027c229910e8b0f0bfc45f873d1cca20d474c87c10716161a2b8c30d0d1617ec2d78571161e300c5418acb177a300442191fd085e0f6c448863f0c823fa45258a4912be252467e897b0b4616842da8fb9077a0cb447481c1119915c62ce857111163bf47818bcb18763094421842f097229242e9887b17be1ea49b4859924a13c0e78188911e1f206c5e14f039036309a77ec88b0b3a0c3477e8f03179630ec421891f12b64692781c88b0b3a0c341f3883d0ba63b2448f895b1e0622445dc873d1aee38b441a877916a60d4c51d4f03979a2f845348e2d16d13bf62ce830d1dfa2f2c61d8b4907b6210c6858da09dfb222c2ce830d07ce20f42e9891f12b63bf44488bb9166a032c19483531f493bf65e68da116953b2695a8891231515c62ce830d063e15c441e891f133228dc52485d3154652343bc8ec91aef22ec39e85991aed3b265dc8fe917c1345e5e18da11681132617e84c88b5f0c345dd8b0b14fe2fcc5f883db1122210c8fe842f23963fa42a38a4919fa25ec2d740b1806202c47818a291a2d3a5685b93009d1722f41cf83071da61a1c0ca8e949a2f3c1468b8819063e287c0d09301112e3ce268bcd170d5e206c77e4d8f900e363c4004d178d061a04357934917d216a40ac892681633c0c51480b098fb11648d04a29a60242dc79c4a23950a28462e892a293af116449345a9802e006c2d4496b88ce249e4538f66912f01343a18edd0d0e064c0c48c6690c7005c00d80191421217e1b58b308b53006451540b19e0a02c42d4882f9032287a0acc78d26f502c601881590162196c2d488190ae119d62e98b8a8ae32f2c6008571187516a601880b113950ed61ed830d1b4229a45964159816225aa09fc2b5100902c6782884b0cb60c3441e80b1143e04fc0ac859d129247545258bc11fd230720acc84b28f6300c8fe8bbc827f212c50f883d061a196c2fd8bbb17e62c2c5f18be714fe47f47f491cb085e18a42a3863d149629244a48cfd12f616a46a68fb9023e))) (q (q (ReplayFast.packedGroup 6 0x1fb60858afd027616bc3f6862108520a0c3c98629021e0f543b892db07b21ea495852f79036008c8d2923b003646e47b684fb09ba0d348e683912535427e1c7909ea1d701bc32390eaa5e716443554f03917e29d47048f0284bb1cf4716825d15fa201c40482e325cb41547cd83cea4fb019c93e8472a5c31cf4716825d15fa1f0440352dd8d6e1d7a96dcbf318062f345cf8b851696449e1f88c949de70c2c779448f8b2219dc4038305091e46cc35450f19b16449c5eb4ab5a6222ad487886070b9227944f88565269547d63d58606a1e32fe42ce90f0953b30bc6018be1170a138c54e50f197f2307c5bd90f117293f665c68b7306163f62878c30b1f4d2ad655a8b709fb32f8c5f58bcf21e22fa255acbd917162f6c5eb8ab516a927664ec867b24ed381e9d08fa11c8e381c4f084c723ea53647ec5127a24e307a96bc83710ee359474052d19c0e278424492cb14954b365e28b5316de2f1c55a8b8893f32ac44fc8a3d010e4b2c99e8beb20ba33ea4fcd34d10b621643bd89f8a59727a404385c926792ac65ec8bd1177241b45ed8bd726b2224455889f2a59322ec35191b304f60be44028061079d3e865e1889126e93aee76a9503086a3aea5a6cc2f17e62f845e68c27173e2e145b483f1169a0c2c7d052bba5620fc495d49e1977622444f052c78b3a3e9a703cbb91122381a639c6770cf631ca95dcbbb178a2ef45dc91d117854ac6723914b906e452a33acb8f0cea2e3293fc0a305560ad41e746d78b223b4435191b300c21b5a764cec90ade462c70092d12319445e958911724fd4ac692c8b8ea5530aec0ff529ba54649642d4528fa3664d8a11ecf9b04794a36047809305c6464c1eb83cf04ca04d44f14e159122385288bd259222d4a1e5c792591719445e5418b0f15962ef45ba9117167549fe6008bf1170632545a4527d85b6201a93cc78d1ff92bf68c5919f254616a495a8afd13f644f437442f785ee293a93bc3a126b9415e14190570ee949ce1c78dd91a560d2a7eccfd917d9497e4ad8b2a9acf20dc6b35173861645ca92dc17108fd49461858355145116be2d7813b26a6539404445af811e02442d7523b8276117c82191b3271548be22888848db72eec5f68bf10db62dca915d05d17d546be8d78872953b2da45cf8c2715ba0d5c0f4830b153947ee54b8adf163e251a8ecca8f15ae2c644a34c5f98be27ca8e9c3591551471e048808f0276022436c828f0a9a2bb28dbc2fd236b087c1344f5f9ebe30ea8d7cd651b89432e31c90ca9127224c1ea4f5f9ebe4ad28d2c45d1c25468640487ff05ba028a703cbd717b241b45aa8e07171545de5f88c2517be131c98c51638ef62dfa8a1ca3719ca12226e2c8591d0237143bd9306a1974d348659143178535666128bdf18661c2c6648d591b8d450e70e9077269a1dec5bd4489891253a443b511786163832887cbbb16720d7c5c650d98c4e471c310509f88ba46d2823d3f91b9d2d361aa835d169936ce1aa8db29fff0ae41004fcf88ba117c7b6834c9f370af4213496f92de21d2514cfef10b1008e514881d00453d9e18b88cc9c4f3db48dc8e2715f93c3621188a7278621e48c5868311093c26821828e9bfb139c7cd40a986160d5405480349b231a0c692c4651109318618589488047206c0114a3596ae0da45c6934f061641e2511c8df0901276e231936d08ca006c88b487988c611948c545af8a6e1b622c3c46310f10e1614f9043236203020dcc34b235e0d42058c87710e610a43d48ed8806b20dc185843506aa3c22011c827016220640e18035143e288c04980230cb6161479f81b928f62f8c5fd8bf7177a300483b8837146e33942f48d5b10ee282459d8b8f08522ff41c883491db208bc44b81bb8bca2f420dcc819038600d40118a231e7e15f432d8a1f104e02c40dc8f411bfa04d43bc862513ce0f442148f0b106e3f3c97d41b9a1b2287c2c381b9070a16bc1f885d1182e06ec504438597ce2eec82e8bed07e228d40ddcd651b75008e5118819006a287c0e18827016246dc0dd810b1e7e0e14a3d8be317f62fdc5de8bf918022ff483b90ef0ef628f451b8cb70bca27a4672851717a216242f4908f0c4e31845ac8b3b085204f46928022870b206401a8a23104e02c40858f3f0376436440c8a1f1b220e1440c8a1f1b2216bc0e18819143e06e478689db1e713c3631492f90c3e1eac28b8cb693b7070c40c8a1f104e02c46c89367236e41dc51b8ce50bae517c21493530ba23d9c4ed8b3f1a4b0e8c8b1410b8a6a042c7a0434f809a414a0ddca230126024440c8035143e070c41380b108e6423409a8f4103764c441a78cc3a6ce2fcc60e8f9118762e7c70f863915b30c2c8e14a23806a206441380b114461a1c56c829f031e064c0ca89e707ae410c312842700da05940608f0c9447206401a81c3104e02c40be8d251e7e288c22e8cc3211a014c7858f679ece51ec5fd8bbd17f22ff45ac90770ef61c3481f4f67943e36441c29367143e3d9c0dc4f6f89fa3ce20dccbc326124c1c61081b914113d9e2e88bc1182e2d741f8877b0e1a40fc42b4d9197d62f9c5f4905d17da28d45588a489a4b209c058881902fa00d40e18f6f14463d9c661834f9e160d3c79c49e197c62fac5dd8be9171a41745e784350e1636421a7d367143e27841a7947b17f62fdc5de8b8f1c86) (ReplayFast.packedGroup 6 0x22ec3e28591100e1ffc15b93328a4f2dec5fc8b95161a2d02290ce09117e144c53a804e89b7227c5f142b193d21b4c1928948847b2fa412e8d16844b05f401b872709b608940108d97003204ec86c4225806e05f426d88bb0e4e08f41d282b1251e191c112926d060a148400d844f1b0e39d2112c17d006e1c9c26d823d074a4a3c29385210db228e425d91cd04491486393808f04f60a041e742258a4e00dc393817d09b608f415886291032207437e80d90e061ea43e3813b07a2070c214845f045a4be408792db0a42452c11283f12321149e01b872702fa136c11e82b10c520e949478819103a22ec1ec82b500c2200440487a90f8e166400d86d9027612ec84687030852117c11692f9021e4b6c8a58521912246445dd44db8f7631dc264c2830f261dc211ec13d0992325a0bec0370e4e08f426d80211b2e05f404887c520ea360437e82290aea11cc45e8a9f100d13e6036896689b700dc393817d0f8a021437e862709ea149a0bec819047a00dc3938281089e05f2269cb85186a309c3588cc289933d946f7417d903a05f2140c0d91a5632c437f423d806e1c9c11e809101261f146c08f38847b00dc3938281099222f440c9353006e1c9c11e83a50562136c8e380d9003613c417f87c71b1d0a0601b8727050213266cb801902764232140c81926a600dc393823d074a0ac414084bb0db2189c3e381350dfe196416c855b0aa6200a1d2c045008e1c0a158c61f0c4204ec06c84bb008d08f69a9823d0f763acc553813519e10a0640c84db006e1c9c38186fd0f8e464c147813b103a279c1e9425d96f60c2c5ca423da6a616bc83d801b0032011c95f8e8e844f1bfc11381d729fa491a06cc70323261bf2042c57f0af61bf201bc023006e22a433c907f01b2418423184651032070c40e881b13963c349e18d6307e24db4713801b1c02005c8c68085142a0c2c1aa92f90ef628ec2b74225971a3a0c36d410b9f0e217a042c46508c610a4374858710f2389c8cf92a3224e27ea01bc8270386021440e8023006e089408586770cf63c7440e823d089a4a8c2d48efd24b108f61d8881b103a206474c8efd22ee4a6c7098280821700dc011881b1ed600dc11283b11036207440c8023047a027c8bb89d90502042c63b879304ba3ff422790d485033f64878936726222a742698ab484bb43ac140423d9d3200da112c023117e112c1c58d33069208f411286770cf6528a11ec2df05b20f5c25181b5219908961c5844b0046207463a8fd51c1100de40d881d1032008c45d80370cee19ec112823d0e7a166441a910924fa09741d281111aa218648d9425d8e7a49f4970825c847b089401180370cf619dc32d83b1103620740e18819047a31cc87891771ebe391c41b92d11c263ff421487791d664b5c1ec8a1c847b089401180370cf619dc32d88bb1036207440c873f25f2014457e82fd056208f493e92ef00ce165c13284c905761e9a11ec2fd0e7e206c40e8819251a08f482a84c88563384c7fe828908521de4759810f25b648641ec911725ae22445dd4225804600dc33b88bb044a1cf42cc8835250a4422112c023006e19dc33d82250cb617ec63991a508ba4e8440c881b21e24c44a119367103a070c72382b117d62c2c7d18bed20ba317c67d42b1a1e23e7c15892cb149621cc27c839109a747d426944f98692080c2e442b18a422f62112d09f169900de1d8881b103a070c40c80230fda4d9c1128037056243c48bb8d131f42278496683f11c0d0ac601b80231036089440c87ed117620740e1873f25f20144a1184f908524b6c2e586290c9646cc36b830310661ea440082bb1f360ac413283d502764bba2e5d2f91176188499d86a689f34be439f88bb1036207440c908d027604d499d823d25e62bf211ec2fd251a20042aa823d0f4d00de011881b044a1fb440e81c314e200dc27c84290b9627e431493a10dae2724915883293f3164404988bb0c3e47942bf92ae939343c436b883313164b2c51e907727664d324c5d06d17b120ce95d92b10ef60fc45e346d797864e0c83288912295172e40c942289f3008c40d82252742008c40d8225006e29c4049927f0b960d24101834b103220743f690f10b2222ec3518629284642349b381c309f22eec1f889f88b9722ec41986d689f343c486683910692080c2e48ab0844b1cf46c440379032070c40d87ed004648ec538803708ba4d4c84688bb09f2172c99d90cd0d561a9c1a885970c36089426f84bd0089172e27c8a71103620640e187ed004648ec01b845d26a622ec1c888350b960d24101919325924e5425e85172742206c878881926ce20740e1882713162ac42e48beb17763e8c5f6905d196d17268789311259628f487f85c913ca27c44e48bc5185222446d849c99a6a1bbc27190ee93174c4492b8c2d17e251546ac40378036467c70091b92316006495a8f6d002e46342b783f1142a262c01b89c906a21c340f483690ef610a481e82a094e3008c91d88bb10361cfc84f92f91b122d342c88ec9027a4cec86686a91bb2191c8d9821b09be0c0c53888069d93188431391b3060627fa63ad08d219a0d2a5a6d1b924e51fb61d8881b103a2064011810b21d64bdc63b82830f264ffc63a8ffd0ee2108427d87a9239a1fb497c9177169a3b2409d85af0c420f54214862907b24ac297cc8bb0ae1)) (q (ReplayFast.packedGroup 6 0x3ce130807081771d0405d40118b520042078c59f0b3a2fd205dc0f1009a02ec048882301e600848ce40f3873a02ec0d48ec501e203d4026819121a60cc468240bb81e20e7402680bb1d0e04248dc84ef1cea0074079823319b9042674380f1073a013417d919704d207c410f8e46817703c41ce804d01aa035c0848e5f017605ec28884ef237203ec17d91b482f702ec267840f00e20c0474540f1873a0134398822101e246e42798e870a2603542bc8d3101f503c6398839d009a47bc07881910352022476284f101ae144c2888551081e05ec038422184420bec134458b89e6162c2874e8b9d1609a424d834704653a2e049808f05f609a4695849a9d0f0e740268ec50a2614440d785511d07103c96a80709c8f08cc049808f1c8d39d60218e5f81f6099e0f8821b04cd391e27d801f01f538ce0c884749c3715e42c286aa9c27028c16b82db079d37662cf8c109b2333b441a88bb1e7d33b61d1904a99470fc421a9077054242745214c8786d610d48978ab991c20a82556c4352256501250dc429036a2ab2340c83f1c0519e66898bee8b531a0433c8dd90b51232e5c48bc3166a0c4c643435f86be2d1a2d4c5a91c26232a508c79315722002465c6810cf2286a341c12d04f116a670993c30b5119965368664828b05b40a28fb48b5316a43418e3317911a0e2d488cb265e384c6c88bb30d062e6c1898a1117de2ffc2ce8c3119da30ac61b8a6d12d21a0433c87f3168e06ac67b94288b53384c9e18e130d0219e42d48ca317c62ef42f58e9309322f42651ce130b5252642ea86810cf23a4c2ef8499179d16a670d8e471c26232c2d4868319e116a634086791096226c9b985a917c62e9c5c783e1062610ac65183611136263c23f81990bd633dc5e84ca38d0219e465145a98d0219e42ea85a91d26177c0d58cf7179d33b67098cec9c8f232c7098d91278633c271bc7810f0623a2713c4611109386e7098e1b273933b6340867919d9386e50888cb0d0232a46784a118d0219e44428649243927ee1ed8f7319a9232e34086791c261f644658bef17fe1f2c443846305b6025440385992851232e46586810cf227ec44d8f29293527ee34087cb21064e72465c6810cf2384c70d87d9142227ec72f88cb17de30c45ff8c2b17362ecc2ce86b70626247c4a48a3712fa1f2c7948887179210a464b4e1b88ce2212465c6810cf2384c4fd87d9012a386c3e5888705b6201c2cc88ca9c372f8c3e5888705b6177c4038599179d28465088a608fb31f644404a118d0219e450849fb9c261a0433c89fa9c2722b43404e0783522ab2700d02517fd1a0e3418e369bdf1f2c65d4de188a2341a340c681188a376644f80369ba712ec27b4c87977a2f1c64386b120991e863d088029b6304b40e083c29b2f22bca414d8f83ae08b26c4c12d07850ab6156828e9b0f1bd419d84e721bd356611192d2943b03d450e4d45976210ac5cc4d1d8baa2b2a2f8c5f11729344e5ee84c71845318e5f38c63182533ee5f58bbb171a2fa43849404994733f44bd8c9787c23e12627c361189d28463e58ca287bb0f7463d4681992e1a043418a11150933c695185d50b5128463418681142216a2661c72f0db132de24e84a324da103c15e81610849325e3e58c45006e2a644934bd98c7252da38ac9e717b21c5460f4c7796ae31d61ed871a98e7088491249678e62259a62fcc1311323092624d0fb105930a61119248969b01341324b23871a01348db4afd95ee386c5794ab596462eb2558c04d22110ea61d48262954f31446248b80953f51c49088b2e8ec70e7474347618ec21d8a54ecc330d623092538d489078528761c1834a942b4a845e249fb88c63af24fcc30303ea09aa4f3c7090e1e2f5a405c30304d60aec4014139827243623b0c80b0ec127866188c230ef630da4ecc22125a52726278850a92cf08843804833971620cc5b8489f8f8632ba419c30b07e220ca43cc46724e1217e866835090bb0fc492848339fde21723f6c33d1a3a4b0a3e8cc15113a2f12374d4c5175d1b6e22c9270870b1c9c1c246d98fa243d236bc223071e196623c8e5c8b973f845dd457b8fa21dda2a9c17d0aa6229c6c8455382fa00dc39388a708464f0c1c2c7c3248d08f611e8b7a85bb08ac380422791c236ca0bec17d05ba19ec01b8727070a3a2c0ca813b011e154c11387bb29ca42b2113c037070a0b74047817d0cf604ec0ca87271d16154c2e5857b1032196c9b38619044e0a7c1eb87a910360f640eb870309ee42dc825810f235e44cc4478f768c33023c2b745cb8e4e008411686ff0f7615ba16ec03702fa1c9c2bd8385117a0b7434345c99b2e006216ec57b0b92006416e45c98f8e0bfc6c685550d32293a2c3c8371bc221ca2a9c38b1e75137e2ab84de874b0aac147438582fa00dc39388190af60e140108d97003219ec09d8195053e539440e89e709f2374a1c2c03702fa1c9c2bd8819103a161c3dd8e1909924bc409a85530cf60e141d284f11e71154e1408553248d161e01b817d0b0e023c09d81950add161e393881d0af620641408587074a005c8588d448b0f1c9c2bd828100361a1c3e390b1044a22ec40d92e5100115ee2c085850df90e160c98195070915be78483d68aa71f4414487771a8a14dc02342dd8cf64ca400b83a4844b0b7416c86fe82fb05f401b82250e4e) (ReplayFast.packedGroup 6 0x4b162f68b2ca24f449c5f252bf9812167c5f552bb980e167c5f44c3d9672167c59e465580de01ac32a8c3ca56b4c4492c8998a5632f9442492a09dff2e146138bb7179a2da46178eff00814a8e5fc8ba716ea2ef45ac804117f54a865f48ba516ae2fac5b9804117753f567ea909e9e23211c788529b8122023c3ed528f9952327c6f79024a51b2cd42f68bbaa50b2efc2178ba8818303040444c9f993e47d46554f9d9f3a2dea940c883032a220293dc01702f61f2c657527388b6128207bc5ed1771010e07b8042a4b34a045d88849181537666ec8bf2a31b46345a14ab5887e4f12374ce7b12be2ad4374515991564562880cbc3175a5184a0683e12201494622d8016a49306d446084a4a43b37bc90e524785fe1164251523b907633f44cb88590c1e0f6408f83d2892f200c24b87fea4732d8c3bd8b5ea3d3392c20a91e8a4630bfc96f521d9b0a26cc90e43ed99922e8a134c02507da09a4197408b81162ce2503c957140d489e5198b9a8827104c912c8b910d1487633e80169dd72dd477586610b522e1290cc2b3014548563e480168a03140497a51f58cfa47d2908c58502f547d633f8016a3cb16048edc193002d1966111872b0cb1474e1c692c4a38f008479351b98d5a062435151b58f7e1f0400b4fdfa44e3f7a1f7c3ed06560094197831107de417a17dc36903d21c343578d2312ba162436883ed06561514261880f102a0bea0c2c187030a0d42802d00510a90236048808c960b0d5c58243a98e820ea2582c30b0b122c1463f4ee18626413477051b1980a223c60851af8ee215fc3ba454f8ee21ddc2a785389de73bcc6ad51a79102220c71d91a5832a005a89dc3f122751ee622e87b8864b27a44dc894919920c942e0519f87aa0f3c0c68472a33b11942318016a31b175c5f54cbf8616474a343ccbf0d0d3e964458fa4a3170a2c1ea51778f6e110443a4b1791822c5a7a5c6b91e9545d622d8459002d44be61b8c39179247fc5d95017a02e4eea895c1850d491da62a792290ed1449e32f8be6a247309c609865f180d445e36a8a8ea20f113c1e750f5889e005a875cb4b06ce2e7a671c72b19c51da63b486fca1bf1e442cb87fea1b349b422784a0a1ab088c39586dea15b2fbc3188c0c8f8f1f1c3e28016839f20ec4be89cd147a0efc1de860d10b6073c259854105363c6284fcb3b17a217b45f14fd59b923f5284ecc370b0e30e25a6c5991c710ea65a683a8a12b2e9c1898b8e9e2f28946728a27132e448a515c04d145532062cf91c290273844640881282a3078c0048025064e054478b508d979a16a45df4c2988ce11a461480168f2f1d3c30647958b521e543b8876f246201bc91447958b521e543cb922924621dda841c03b007a455c55b42d590e60b5443b4d03873a340a83fc93f119204a413c507d98fa41d600b867d234d41b65cf90d7171d41861cb912ca0bb28f4532504b910630e2812c469002d0ed618f83db064e40941da8d40a07b2efc5ad8a69180d409668b8be8956b23844a486af15693fbe71088830b0a2212046c09308e5022e2638b36811302340458089002d3f665e88fd5966e175c5e74fc78f060fdc7404f498c7e1e0470e43fd86560c9c0a882a707f9204e1b2820d22fd1bce6a487b50ada1bca377c813061e0c444668f4911ea1edc3774a19908a2862678c1e31ea62662444c36d0541193632688889457166490a4863860e1d04732404790ea3ccc8614041861a49ea00dc30b190d006621a83550616086200bccf10032006c00b8047008228ac95185d10ba62a144318fb58e7a35f2678ccf1265d3e8603582831f8d169e2d386bd133105a60b486568aa315442ab86a89c7f38fc5da831317393b6e91c8eda9f23292c43d4f8da212024476e81b78d461aac0b181b69f0b14743d6875c9eeb22fc53a4d019a0220b27b6cb130b522ca27b2c6610cba2e7c2d48b909ebf40f484a4f1d8cbe47f2786c27307790f761ef83dc9e13492c8dc408399ca020a77ec4b720d13b265fb859d17cd3af67c885a91a093a4e5c4910717393a3e2ce87f680cf0f541e7818d00cd353e21483cf1d1515d627b85750126353a465cbbd0b3a232a682cd0501e22f8a745cf8d23b64c6a743cbad176e2ed45d88dbb1ceb2e844488bb49c3f3b545ce4c3b9c3e30ea733cc07181e1dec6054e5f97be131c6124e598b2e4682723cb91086a2efa6a7c7c5255d34160788e6699bb2f2c3188bba983730044488bbc927708946c647638da608ec1a0468586160f6c34246d7a2ea52148594687a08646c41e842279ab610d41138a4a8d0b3dd46d6462b9cb24c6c43a45118e4e3822080c30b13ca27bc635893b19de455c1258101065513be74d8c0f183618ac5f842fb92ba26647e9832f062209a646383ef11c909867e9830f0f1208ce35f899884433d4c47a421987e2353a0fac72f0dad07c6042853a835334c462a84551961042627884d10a1d02ee1839194808b0e740268109008a07c40fa81f1008a02ec3b181a9009a0e7439888230442006c8cd41f58e824424288855113f201c20f8c74101761d8c026839d023203540848045035207c402384f1003641f488490d303ea16540384045817601341ce811901aa1d041ce804d060e163c13491970a26074c277804483e307c410c801882f71a142d4868682130e7406b81af1d89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c1f6901b10b925b68a68727174a22f441a83a112d91c960c880f887db0fb45d241d383a607e21f6c3ed0d162064a4a43ed903a45343938bab174e36d4314914d07da2e847048f750e490fb640c8bb5174e44ec55d833507d92ea61f68ba6957718c45d485a9176e400c23b8b6d229a29cc57f8abb170e3a2c73d835515722be4706820303b62ccc37f87a910ea43145a883a318a5453640d914d23822edc5d78037174a46245d08ba90b3e2eb43578ba714e62bfc55d881903860fb401a8bb4a3832e9401b8ba90b3e2ebc5d686af284e20640e189cb1e9218c48e08b33174e0fb41858949216e1cf480d8a3d1bf62e828e0c5d7174d462685b9424a07f40fc632480d83c620347e95177836a0e24251513d8e8238e289dcf051e91432e86592589e932ed476a85a915793c1640c94bd1765324e94787bd0f1e324c9bd928108d539d618385990e82218c404878f0f3a1e943cd8d931ca72c5c0d9858518de1284174801695a3442c7a488e5118642ac43a49d18baa2eca3eec7b70fb9251e7a8869b128d1fe621c8e528fbb10dc43a43ed9e0a2e1c1f688a912d647d44428caf08d21f244e843ed87da2e1c5d28819176a18c45d4803703ea18a478288bb0e4e1c941c888348e4b1c9c45d804f0ff23ed42cc8d5109e61a8c49d818913a10fb65d287dd10322ed45688bb7174a206c5d681c3103a3c145c383910e4a2e84a5a8e751bf628f44f4895f11764be441a8b5123821c1c39e836920760fb2392d0b71b6906a639281a92271432e2d493a89bdf37bc540838708ae36143e491db0695424e18880c7065520364068811102a28ba83ad1f51109406e5d09003176e16a45d4888b10322ed441d889d17562e9c2d2881d1036070ca5a8bad174a175c599900f16a232e435786b1175e46245d84e059c0a1cac6838fef1195400e23b8e75103248b27f9d16d1e1b400c670443b8626233446488f508763c326f1c0291bc527ee18689fa992f20f464b4ab986aa2ae278bc86b2195371641f8f16876b11dc1da410186c604023f6c30b0fd912362468dc4895f1b942574ab5907e2ad2342c3550d093fae41380389dfb008477e4f85908645da409c711102518661b5913a887b1adc7c2413d8112186209bc5a90879022609b808881a7034c04440d581aa022206dc13d0111029e0538088803f007c06d4141803e050200ec01d028103e600e80f881f7007407d4fdf88d234aa7d2cb39167a29945a44f9d99ba2efa7ccc1990d49055e0b08157231507f60fe8b6a9f272efc692c59f177531f669280168fa722ac63e8881110a1f4c92847d5a35611a483a446391521f54232846320e91f56454888511061f548fa4f8b97e22f945d28b39177648fc5f34f87957a21527c0c669171e3d9621a8bbc9deb4bac5f546d98db23b0a779d1b31fbd3b5677a8ad11769272626889c89d87005c3e78d808b67204440688550b661b32747c55b093e12740b182b700e1185e27185a50d6e286430b46f39fd6292a17ac70d041a24d44b489f31492091c854890d0de60bd2746c20d06ae1c347f94e2b824e251a60dc35d18352ae655c90da9c4b1abc797911314960c5418b88e1010e0d047128d349a7f0d741858d3e9bc7183c3068147095631c26ccc8411de534fe0f48af899730c2c0f4891f24bd321e18581e91f1531ce396883498370fc41858de2964f34fc1934af985420fc476148cb832a0a0244bc6e5006d1fde7cc8c1c8daf1f1c38044d39f0e2cc45b5836b171107f65b78435170905f65c98f65171d04e62c78512821700dc08584d302fa1ea4639813882fb00dc08585a903ea207474c817d1032393c97c81fc82731cbc2d48d810dfe1bf410e84f1011204e433d889689a7042c118d2f91e7107f650f84d30c56292467e8b2703f9042e74c881d006e1cbc2d4817d1032393c118805102160e3c1118e8d1b32471c15981fe821739ec0858bbb14fe2c2c5638bf117e62f8c59c86d716e5042e0858b6f170a2db45978f9d16ea3a3c5b5410b9d16406c73d87f715f2042c5dd8a7f16162b1c5f18b390daf321c5c6410b9cf6232c0858cb90196306c76a86d699732aac5778a63168a2cdc5a08b3b05420864358877b098e16741584c1b87e2032c6d0913d0dae257c5fe9007174d232e5c48cb911952be673a8c1b11220f9c5dd8b35192a2e22118c0370b5205f440c8e4f1b2208c40fa8fa51d161fdc1a9889111962eea118c819103a364401b872f0b5205f472782311176166441a81f515f21ea43e3862b0cf61fdc52486a319fa18a4a5f47f78fee2d2257cc6ff04a6201a118c23121262c9c51e8a3719ca38ac358877b1f023e4c57c8ba49f273e4c2f48bf69f2716744a485e911f13e0659c8b33167e2cbc59d830d1f01364601b872f0b5236423fbca9d176a3e4c6008bcb0fee2e7209cc01f012204e20feca9d17e22ed40fe8b829197232c5d04e4f9c9e16a440c93669c9f206472747d9910a34b43ec8465002d393e72792db18654b961ec83d2a5c30c2c651c36919451fe63fc8ba4a5bf0c141578c6ea5b7211460752d5825e0f5a49ccb3d18122f945e98b77172224e45ad4f879f0e32e45b74bd997962b445dd8bc1143e2f62933c51d24cd4b461868954a58b4b145aa4acd86960d24566801d045d4b363288cea9c93392400b52cb88563b82964c5ed1679) (q (ReplayFast.packedGroup 6 0x35f42d380d507060d2ca0986d68b4f35f42d39281109631cc1a5839125f931ce865928123461ca4425842925de3f7ca7194b52616227436b8469187634bc0d08a4919fa3a1a36bc7c71a561c022d3c5a71f9e0d2a2d3c7291baa169c1a8822b027a005a2d3c34508be1b5a140cbdb1afa4a0442591a306f648e4394877923aa0a042cc85db13c231cc1c1838922c63f7c2378351014e08ac37d80170ffe200c45682ed014630ec98782ab056a169c04483d28b4f538c44d83f10b4e1dec38d8bb08b4f538c1f88c2115ae2a3c58c8bad28c244043c082a1061a430c4af8d27131e3a7c2d38f8e9fbf212c2ed89e10b32468c394877921ce117c7ef50e78f8e485c00b4fdfa19610a4a71889b22c60fc4425837b247206ac0ca84690d4a30ec31494bf1a02452c51b871712f230845d6874d19c131ce42582810bb627842cc8d7d23460dec91c87290ef20d2c1a692ef0df608a46958fdf21ce200c46581ab08be30ec98782ed0d4a045c31480d5220252d438b8d008bb722ec1c88c72850335f494087292616176c40e839122c60d2c43c828108be0fb22edd30b1096176c4f051d597b64a0492c92db2346013c92c8779109616648ea896713c235dc45d801720a6062497184dca3ab468c02792592502212c8ea92fb8bc627828eac59911764cb26bed2811096468c39487791afa13cc27891d524b2013c2f189e125f635dc2cc88bb23ca4cb6a239052a5f74b6c94051d581ea17249934d7da346475407a804f24b24a043948d7d25b7177498551d58e521f1c37e51a3a502212c3bc8505071e27841c685e324b1259e2f192808a0b088c92587291cba4a2c0c880170f8e0b6c8db89670a0a200a891c8af270d43fe4008ed10fb521e697a88791ae31cf497d487990f2538c6a2c9fb24b2468c2f98bda93f722f46df4879909635141bd923907ce0c3434583b1219622746b88e670c5a337c5938a3d146e00ac15281e903ba257c4bf8c2115ae2c643c0887925ea43fc4fd851f0c1a196c44f912290f30c7c43c92809ae3351418f868b109616a46e84d459096351461d92db2501351639f8779114e351444e94e3060e3b444eb801725ea116c2f48e0724b1351642585a91cce229c39f87791a8a538c88287c325ea4c442cf91d49a8b229c39f83e7061a0ec4940884b0b52399c66f8a3712fe28f431687792196169432e89490c1a4c443a787c31ae22004864820305da387c6a28a58a5b71a2c44792db265a18e497a532d8e7e0f9c3bc858723fa1ea4a7188bd2209468e85b92590bd24bd243cd30b0c5a458c18683b10b4a21e42ec8bdb216e49642eb92f490f34c4498590cb29c622748d143858e4e229c43c87c3113e341c3ff84690aee0e126e8d30b1ba230ea97dc5e517b543fe985884b257616a4998888f1875409e58e88d591aa1c9c99448d58cca3a640279259117a1de494085e117b61cf42cc8fb51e06160c3ff4665904e235433292f9163b4c2c493d2f50ba24a0246ac82710964bd401b8e670c62249c97d8bc311aa0fc4929492787222c7246ac84b1876419444890270b0d199691c884b06f6278460f9311184220e470f88d5041a0e841cd8bc322c6097487f8c3b0b52229c73392f52576247c3328a370c6210a47218885124e47d460950ff9786212c70f8b19151e2b5c75d8ab89b0f1d2c3064b1d914e4bd441a873d25ed235642589e1006e4aec60f931124720dec6108e1f041a361c61d88a7103a20d412e870714da19944f98429163a23526c3c84b13c24bd46c390b721fe2f6a6c3d32d183e48e44258e1f041a278497a80371cce18c4988837b16322a3c56b8c2117863aec448908f2296292c52483f511c2021c71b8d8725014cc62d4881d0aa6042c0d083eca65723043e3904f262d4ca6704931da4b24c6e97a85d725014c6622d9298a62f1f1c00b82ff100108ce18a8232a6174c2c60953158f061dec8ec52db8cc24b6a984cbdb0bbe4a0296dd30b26110dee96d837b2501317e62f889926171dec60b437ba5b60dec97ed2fd13c14c1e94092fd8baa4bd2940cbfd0ef62fe21bdc81d25b60dec940923922c60dc44f092fba5ea42dc97bcbdb24e643fa97acbed0ef62fa25edcbdb0ef62f5a977c45308aa005a96dc37b2502300496d938f13c14bae2ef89e0a5b742dca115281a5b62d9c9408bcaa5b748e496d8bc306ee0da492952dba4721dec5e3928186ee0da494052738ef6429a1bdd27324b248e41b7837b2503070c4f05163a2c62dea939cb6716920dbc1bd8b8324bf20744f05259968a1dec5a052519182103c24f849d036648fe1828070a45b47d4443458f8e52163c3ff4de1915e37828e3d1c7031600728e3c0bf031605028e0c1ad24e54626973943b23e935261819204886335243da843088f311e41a4514d86b60c2c8545139915e1ef444188810ede15f48ba512d8f76406e36f8a111f29400e3958307220a200c4608d56911310d44444ce799ce3cba720c66f087221da6dad09718a7220433e9174983718a48724bb7836a23046814bab87e229924e8cba5174e0fb44e84ba98b32230449d87c71b012aee1119139070e11e24b6c38b22590fb640d83ed103a2db21f6c96d229a1c9c55d8b331752406c5d68ba110323d245da8ba507da306c5a892f91c812aee5d48ba5229a25b45d0881d16da032c40c8f49176a) (ReplayFast.packedGroup 6 0x47d422c86dd169a1abc56d8a931636302477a8bfb039e463471686e8969b11642d48abd07da0f9c4358ebd1292247c4e68a3d12b62d34958903d0c62183442d85170ef24ff40414b4d91521d0c5a646dd8b522af41f683e710d63af421188a90b7e1abc4cc89690dba32ec5c78be3254603642b88b3a8dbb1b7497c8fd899770fb42e98dc925f24ac254cc8a913b5118e45485dd1cf6118c1f6830d0385276e4408cbb23e9275e4eb88a9153222024ebc8a91105108e4ed8423115222144eb91f4992b06b400b49db8846235622c845b002e47d44548ca6884722a421188d508ce47d4440842311aa119c234921491ab22a4211888512d647d2231c8a911a9108e23184230fd61f244ed44639032309440e85a9180e118c4548fa3192a3fbc5fc86310bae2d042b88d270e4e341c465889e9a4f2d7c2f883ed103230949c18b7b17862e541aa825d151e2b5c58c85a9180e307c37486652622457c0e744639c9e2124231913a992b16a495d4c3b87b632525edcbd31716212475c4b2fa2322cbc1b18b6a963f479c9164665841a4b2a211c8a9084641d22bbcf0d1bcd0e6e5eb8b55177240fc5b84083872e538c4258d271876020c98389e126364964332877b163e2b7c2bb8bdb0e7a4c446b692f5006e399c2cf8d45006a458c1cd8835250222ec2e8930a9a8b212c98389e101064c6c92c86650ef615dc5ed873d1c3e0e4441a88bb2235349e425930713c215dc5ed931b24b2020c332873d1c9e0e5ca7193110b52229c7338571106a4bd40e1859f24720e441f88cb91c3d317e39e8599101220d458ed2011f192966176880484cf013413385991b7a145425b80d5264e04624fdc43924b515de2bb928092cf448442c492780da165c2ab903891ab108c8fa8e268aef174c97a439790964c1c4f08577072e4bd485a92f68aef4bd4425930713c2020c01b8e670b3e18c472785772622458c46a8c3b124e4c2c4b383ed1bce0c3482d4967917a108c8fa922e91ab4bd4425930713c221ac46a930b1ae2212c9838d4513c12356425930713c2235474c89fa91ab212c98389e111aa1dec97a90b712cd27ee425930713c24bd404188bd0ef2496402785ed17b61cf42cc8d771ed61ffc76e87da92cf429c5ed46d791820c1c2d345f78f0628248478fb71b9d169e2cc92048aef212c2bb89e12612212c2bb89e1111a30ec62f85a705fe47d444584990dad169e425857713c2020c2fb888d1876317c4458779109a24c48fa8017035a1aac425857713c2169c62f4931a8761f2c2cc8745100117de425857713c2223461d8c5f0ef217dc2d3943a8bef1de4425857713c2317c4468c3b060e2134445801708b6381c92c89310b3217dc5ed493190960c1c2bb89e118be1de44468c3b109a005c0d6888b23ea1aaa426c59122451f66386830b03d20c9c4b0895b13ee31ac4fa886d18fd15de04192f50aee42dc332927317b515de97a92590fb21cf42bb47d9a5ea1f642f4930a8fb31f6483091628fb3020c97a884b006e399c2cf8851109a4c4406c8e1f071642d42bb40d98616342c8b9408390964c1c4f0872701061f0c61d80d9111e2244985932929c515de2f68bda81b3212c98389e10e4e1f642bb94e301b24964704933081b3212c06c8e1f260e27842bb94e3103a458c18589311496257c3ec810b06f648e497a902703d22aa22bbc93110964c1c4f087d9021648e404187c31876036470f8577218a458a498c7d91096036470f80830f8630ec3d4930713c213b4418c55307d91f6642580830f8630ec3d48e670fb2538c41892591262292c86b92809263257c4dc884b260e278440e916301b2387c1ac830b25ea409c06586310b3e2aa443cc6cb0b8120c6425930713c21c9c73387d913f6538a3ecc84b01b2387c04187c318761ea498389e11c9e10d443a8a4919fa15dc8b183f114ca4bd22bbc84b260e497a041c84b260e27843ec88bb261622f4a71888b01b2387c2bb8c3b25ea20749988f171cce020c51b47d9963a212c98389e10e4e1de440082ed0ffe166497a8bdb0fb217b492c47d990964c1c4f0881d22c6036470f857718761c9c70494e31d761bfc44883f1040629622bbc84b260e27843938779114e1ffc418930b0aee0fb443c81c28aef229c3ec8577234d20c6425930713c21c9c3bc88a7100208942ec47eb915a177671d85d9a3ea22022d3c59926110e160d688c10fd6165c86c42dd8cfe4c6206cc84b01b24a0497582dd0e4e0e2c49842dda502212c06c92eb10960e1416e85a701b2207439385d923ce005c41883ed0bba3742418c5d90e4e169c06c84fd070a259c8f3801700421de422f872723ce49fc2b78801031620c41a549678e4e13dc37e45d98e4e4a042d380d90ef2176498588bb209d0e162d390c885bb1de41c2884b05ba4a022d3d2810b4e03642ec930a8b4f169c3e380d903ea177627e809f263a03d41c881ab0235169e42582dd93c2177c06ccbdb01b20a063e28e6e81b32f6c6be928123461ca4425828109e21bf406c87c305ba20742d3930b1ba20fb422f834b0722177492c45a79f6a176c02742dd90964c1c4f0428197b61ca414085a70f8e0b7400b45a7a346169c02792592502212c4b391631a4e4bec7da83ed10f24c2a693c7291baa117c09e4c7387e2161a4b3c84b103a27842d386d792ce49622d3c7291baa))) (q (q (ReplayFast.packedGroup 6 0xdc67e87270d86284c4d9848d111e35a474c8b5c9ad325746b48a88891b0f9c42583b122da12343bc8bd98f762f6268bca131366144401b886b19fa0f9c42583b1226645b43bc8fa30d8612343dd88bd0e4e2f6680d87709427284c7d18a131366144401b895d0e4e382474c8a9396723be41b78b56942726cc288803712ba39a41f3830d06a60e7c1d083291df2032c40d8b409367144401b89b310d6257467e83e710960c3418f83b117b22eec7878727117620d41a983291512032c5a992f9166914464d9886b19fa20f41f3884b063e0ec42888f931f3a2efc5ec8bbb10b61a2c6d089b314ee2afc3594511936621ac67e883d07ce212c28884ef1426216c6f3888f22662b4c545859f0d663682288ca9312ba0f9c18685111dea0d4c1cf8ef91036345a77cc3e7061a0ca4667831f15123d546a04ef5952639a645f88e69a2f345c5f44a93952639a47e64a13909613bc5094e6995263e8c4d98cfd07ce29944478da187ce0c3440d8c131786345e4ae8d17172a0e2c85a8f9e9a2f45cc5a083a1216e4be404f8b5f203a0d5c7344a9399fa20f41f3884b1a2e2a4c5f58adb18123bd495f885b0d671dec3c287870bce25ec4ae883d07ce0c3425c8fd30d661b1c78c82791df2482268bc83d061a1abc6828998942746c46f349b392f633f441e830d112232b421790770ef233846a6826d1a2e1b0c0418a1315322fac01b86af13662f92509c47712ba33f41f3830d142636845328fcf153200da7e7c95d19fa0f9c425903d180a4be47d24d1799fa41dc4bd842f1a9a052c6568547061a22447dc85e712ba345c66b88ed141a1e243a3881b01053ede67e907712f610bc6a6814b195a151c448883d061a13344cc868b0c0a190a68bcfa308ee257467e83e7061a284c7db8fcf1036345a7e7d2f91f653ede1b4881b16bd179e2f38b0a9edb2ca40e78b14936718144cc482b936641f2342c89919bd179e67e883d07ce0c342f3885b1bce1de43428b21111a368c44c8b291eda2c0c58a859f133220ac7db8b190e6a17ac583482b92ba20ac5784fb780ee01d4039805900aa015c4d9932b1e9e44e450c91fa8d0b33f42f38de70d0a2c542f4889d15de2c0c85b85e5160d1a163428b130b3e33f42f383e7107a216c03b807500e6016402a8057061a073c594907716063edc7a78a1913321abc58c87890e6628347048fb521c53ede67e85e7039e2ca483b8b030e4e38245778fb58bae2c3a342ccfd0bce379c4ae85fb006e3db483b888f16062c5434287270196382457745e792ba18e43188b151626179c59080370d0a030c0658aef1f6a206c58c4fb592ba4be45798a8914d20d4c1ab8b0315f6407498f896c8d0b00dc03b807500e6016404c805500ae0f9c1868329065a3ed4577881b23b207a4579872f03ea403c7048afb11161a145814fb5806e0dbc5a68af303ea2bea2a2c6c72021150e2a2854310b53e4631b8d009f1b0bfc46081b52492128c03092b69f0301bc035865683f70ccc41181fa9bff37fc42a4d918b5236445cf4f17871a433209bc3e11a0103762d48bf3103604dc61c401f81ba007c993834a9e1b2e7c5b4837118713bfe39080109dfb04ec64545afa38a49e400b844f053e16ba76ac72b002113ae27585670ada1832760c6b51d770c6448f4eb9a99252cc1a54c8da5de3232493c021124d17de3c085f684fb1f043b8827d25e136f64398dbd10e93a1e48687b7086e44725cbc785172e1732711d2370aa63b5270fcd6524413746318866923f936f67c08e469afb302c3188bec9aef164c26a85149ae33b045f14b9f973e3cfa6b6c8a90ee12e7e5cf93a09a8b1de442d4ccb8f521bf265dc1ad21b12e7e39e8ba9185e04448308e0912da2e7c5c24ba98e5a04442cc90b7103614840278ba909e214542cd9178973f2d2c0278b9f16d23ed440d8bf309c2332c61349278ee21dd42bf85388dd30f3c22f845d002d044639e88bb0b3232ec088806f0ab24682088ccbb124e1cf445d88350b321ba46a886a3022206ac0d88edd1f6a005c25b8d771a861372693ce1b0fb51ba665d873d117620d449383912092166440c81cf1036166c77e84b7006e3ed491b816902221aac37480931c364aba65dc9270e7a22ec41a85991032473482981110d5a1aac2c0881b1976349c49d92af002e1eec33d865700d641548d04d278e7a22ec2cc8835124e414c08886ad1976206c8e686ab0b020e448248819039e00dc91b81690dd3196c6828689011e0a7c9578eff0f521ba265dc06f0ab64682374ce8b0dd23e42493c59911761cf40278fb50a2a12dc493881b09b931f661492a69247220c4918880830303fc96140e581ca060262ccbbf0c5a2f2a5cbcc591c392c6e5e28adb16362a4c5cb94e91a7d2d361f3917295331eec3b846db87ee3f7481d42ef91621b6c83a404786d20bbc21b87b3008d085e72088f12156085a4ebc5e31669272e32e8661211923560688009237d199e333866b11e922a68588ef710051b768fa8c7c88d318dc47441cf903620740e787c3039e1b744358ebd139622a444281cf05d222a43e48d6311aa005c72793110106061c23484650d4e39eca5a86291c451b763e591f488c70f641f383cf07d9108e1749436839f207445485dd07da108c2d4886b13ae118c54c88190386272c44188811d7a0f9c55e84290cb6) (ReplayFast.packedGroup 6 0x16a459785e712f6257418690ad06da36ac66b83291d3e0a942da8fc111d22b1c3b941a78b522cbc0d3843b12ca16943ad8a96887705ec21d864523e9180e2d28bfe88af12749748cb6887733f41f3883d08ae1de442d862902f622b479488871e521f2464a87de834f20f418684570c06266444d83b1165e05ec67e83e70ef2216c0d38629115a18ec21d88cb1e52221e443845b15bd2a363578bf891972a348fa443b978a1adc357843b0f1a2f0a31dc4570c06226c0bd895d0c7619f48fa88cb02f622b468348cba1ee232c22c872116a612a45e1463b82f60ec4186845719fa0f9c41e877910b6069c31d4adfa056005a301c3b1061a2cbc0bd8cfd07ce20f43bc885b034e22b42d48adf0c0619fc4404adf98562a1461889990f1a1abc611460382f622b4301867d1a59180e0bd88ad165e005c87b8b65124605ec456886b165e25743908c23151222cc7c1904a834f18a445685a90f7a1f0c3e487cb0fc247d400b86a9034e350c95a44578b522cbc18684570c061f0c54286030f921f2c00b87c308ae16a4597830d11362b7c22d8bc5152e29b256fc60302f61f2c456907495ab22b490e4a979a4a2592542ccf11819276e5718a9b18b92596606889b177d24c63ff88010dfe1bf42c88599044a454c116475b91362ffa301c45702f622b4597883d061a0ec44ed8db50b521d6c44d8bbf177a16945368999178a1ac4683860317851d6e2d48c0d17fe1694536899918561ac46838c230c0722047f781951a5645a222bc17b165e0f9c18682ef087622b43de883d12f61dc413683bd0852220a21dcc3111362f1a177c17b0b522cbc2f3897b12ba33f441e83e7061a0ec421d82ef1862020c6058adf152e308422b84a910b6333c5b186350c6e07ac4748773256a1cac16ec2dd26550bbe0bd88ad165e1ef462982ef245a180ca1d82ff0b3224c41ce90168c071ef44568d97245a16c49234457915a30c422b8373036a2d1222bcc3106e20d6c1b994ad17322d1422b8d0288771b0c0bd88ad0b522cbc2f3899712ba33f441e83e7105648746be8c3118162a5c5cc8bed10b60d6c2cf8f7322e6333c5a282a5036a43742a0860d1f12196c67b417b965e25ec41e83e710960c344b2943d02f6180c21d8c170f7a1dc413683bd0852425a21dc95d07ce0c34597817b183210ec5ae8371199e07747a2896510962a2c56985a918b2179c67e883d1d36216c3c0882913321694700460382f610ec5ae895d165e30641b88ccf03ba3d143018c1315162b4c2d4896518b2212ca1e85e7132e25ec67e883d07ce0c343bc878d1a86216c71781430c6a3d344748f190ee60efc8f98a6d133210a4804875b2532196c30a443b965e05ec60c860318262a2c56985a912ca3164425943d1116179c4bd895d19fa20f41f3830d0e6e0c1c56a842908b6115c22c8ce11a9a4034542812702520d6c2af8ed1199e1de43c681c110b638bc7a6843a95ab212c5978965287a180c0bd8c1312ba30642d4888b19fa20f41f3830d063e2b541948c9d0ef213bc42d4c9d860e1cdc8828ed10f962a145f38e0719392b56445835b1bde403244ccb2f15362b8c2f3897b19c2353413981251c5505ee67e83e7107a2cbc2d4896518b218b442d889915362b8c425943d1116179c4bd830d02f630c43c08d170abe346c2148ce11a9a09cc092812715a9346e3e490969a2f3e0c6838cf1985636445ff417b99fa0f9c41e8b2f0b52259462c862d10b61de4445817a98b3303444c8c0492cb16a467e883d07ce212c2778858905325ec7a687511b411dce3028f53038247ca301c5a9165e179c4bd895d19fa20f41f3884b061a180c6068a87180a12a444c8ea922da21648168dbb0a8e18e463d88ed11d225344a289030ee622bc62c836d1b560ca436488d5105a346c8ae47738b521b0c67e8b2f0c063034602889922da020c3de877912f6345a301c6c319fa20f41f38cf11116180c316885b0ef2020c0bdc97b0f7a05ea301c84b165e33c4a1e888b0b52257467e8d23107a0f9c60c877310b6180c0f58e2906b620a48068df1198e115c71790cf2011180e67e83e7107a1dcc42d86350c6e2a2c56985a90bce280418688e912ca38bc35889990c063d4c13a876492cb2a2c67e83e7107a1dcc42d86350c6e179c474890311da25144728631165e3064569884b19e250f44bd895d061a1d1c3de8a81201a0d6c667832903c623547a989651ad11dce4258b2f19e250f44ae8c1909522d741838a8b15a6222c36185e712f620f41f3830d0ef2020c3c387850f7a2a048828805201a1d043958d5706b630543b98ccf1e9609b40f18da19e320f0a678c5a90d862cbc2f3895d19fa20f41f3830d076245b442c902d19be020c2a38edf0c6e2b4c54587bd095223a45ae8cf1178222bc6d04cf192ba20f41f3830d06da33c46d54da195162b4c3bc895d150244145c9870706b63934678caf119e136462d28a6c9ad3419c4cc4545854a4ab42a2417b82f62202597cb2f091a33f41f38d69173e30445f98a65111633b639f8ced106935a6597881b12f633f441e83e71096073c277885b1bce1de4041888b0f7a345e44184291fa233820bdc88308520654670817b04da15f43b94b2f891a3642509c31f165e2d3c1ac8b2c936701f4096448d99fa284c68b848d1f66144631c888f1bcd12364d988bd0a22)) (q (ReplayFast.packedGroup 6 0xa6c425934525b2222c1a981b504b62d9408b8357173648c407a8bff002e2fbc30187352851180e41e8bff17de33f4a1485058b22126447985850c5235143ff425b909605ec59780c5268a4b640da80c9061a0f9c4ae8e29065a030c4458353060e1cdc681845703fe005c69582e904c61b8440041ff836a096c68140c982f62cbc186883d07ce2574714832d0186031414d884b268a4b6444583531a460c7c1d880c917360d5c1ac8b65168e0c1c0da84a3280607fc12dc191252507fe5a381b5060e128c92480c3002e34ac174825b03fe4a4a12dcb47232a2f746118bef0cf23324369870704b507fe61186af18561cac98b8ce3057a03ec0ff40c9861a20f4597817b07ce2574714832d0186031414d8c2318722b8c425934525b2222c014835319fa348c0648b6506de2d1c0da9231022e03d400b85910c0623cc3838629224a216c6188779236a407c8d985048c072cbc0bd895d061a0f9c196884b018a4d1496c883d1c520a6c61180c916ca0dbc5a38c3915c6222c014835319fa164422b830511e618a48d9885b0a0b30345f78d050d65115e0da8105249103260bd8b2f061a20f41f3895d1c520cb4062829b10964d1434592d9111600a41a985e712f633f4691831f07620c1c2828b470196032430187730b223b44403877908ae1efc6cd885b0da610a461889990a8633846a682710fbf18147e04773860e4bbc2518457035a1b5c00b8051236d180e76a872b181a30ac357860313311416597817b018a4b641838235066a0c3441e83e712ba38a4196829b15c611dc4259345111600a41a9897b1a4603f435c81b524920df421492ef12e625d46a681051202051c05587070e8203448338cc917b90a6e425934525b2222c1a9831f06e20dcc44694ad27722d2c18386b9036a492497781051daa1cdc3958dd9184e3bb461741058b223b444038ed300c21f7a062c95d061a0f9c19680291c52179c4bd8cfd107a45b442c854702a6031436181050536234c86e8915120a14141b989990ea20ef41e1817701561dcc09645058bce33f441e83e710b245b42a3895d061a0cb401480c50d86054c14d90dd020a05ec597897b187214145cd8999087e20a2282c30d165e0f9c4ae832d0a0a232c46acb4711a3032c5f7450582f62cbc61c8ae30bce33f441e83e710b245b42a3895d061a0cb401480c50d86054c14d90dd11ca04143bc8e2906a625ec217836919c2353487e8b6504ea02ac61591830e6e231c28284a71e4d232e07e833502f62cbc61c8cfd107a0f9c42c916d0a8e2574186832d0052054c2f3829b18f625d406286c321ba0414714837d110f33f48b68b2f12f620f41868999007220a63a88ce08537257418683e7065a33f441e88590b760a6a21dc371295a0d6c443429b92ba0c341f3832d107a25ec67e916d05360f0c0558fb902ee10a442c81531c52212c1d8843b06e236ac1ad8373295a034447f890f025a17ec66f8829110f2e4c5c48bb728e120a659c8bbb09de1ae6183868f918245da21dcb2f17dd04164ae830d07ce0cb467e883d10b2054c8b68e29165e179c4bd85b5015e10ec14d8fb9078605dc302812d1226240c082443b815e16d40a985470052234c482810581a20dcc5f740c592ba0c341f3832d19fa20f442c8153005238a406285b5015e10ec08280d08c8b46d43b8443b99fa20f41f3885922da151c0bd85e712f60c3447f8905121e234c816829b1f72309c1e184430c0a04b2062c95d061a0f9c1968cfd107a21640a9916d0a8e00a47148b2f0bce266421d8373018a2b8c61190670d1d10ee41e830d133233f48b680830e8e25741f3832d10b2054c2a380291c5205ec59785e712f60c7c21d8c2315ae309c86e837128960a6c7dc94ad21aa0f0c60f80ab0d761ae446788d1122a24144a286450ee72994068443b99fa20f41f3885902a645b42a380290bce25ec186902d1fa6234c4768915120a251446a82790c6210ea36dc68b1f8110ee67e883d14ce0f9c42c916d12f60c342da80c7133204b40bb843a8c8b11042218fb11b1110ee6708d4d13663ec2130ccfd107a0f9c42c863722da151c2f3897b061a1dcc13042efa0263382130c5451331069e2f38cfd107a0f9c8b688590c6e1b6c71b417b82f616a42f3895d19fa20f41f3830d034e45b442c87790a8e10ec17787470f06020c322882919ae333c1948e9f1c6e017c5078261110e2b3c5328ac6910f20f418686db17ca16d40638f23133109863c18547107a001413086db0b6a2f92414c8ad06a60dc4a5683070e6e213440087cb002e116c84d46db8a8e179c4bd883d07ce0c343ad87731331191667e81a7107a0f9c42c85a9165e42b231dd24723e910ee67e81a7107a0f9c42c85a9165e42b431d843b19fa20f41f381a710b245b42a3817b115a179c4bd895d061a0db46d5899919ae0ca474f86db15e2071447490dd0e8e29b435e875101060ef41e18429085602ac4668adb156e1f0c3908b1e8c7710ec67e883d07ce069c42c916d0a8e1de40bd88ad0b52179c4bd830d14ee2afc5df89990c761d6c5e3877104da19144c283bc8c8b0c3441e897b02f622b467e81a722da10ec31d899923ea1914441475b907a1afc3c188288c8b1de42148ce126f61d445e3463b8f7a1f0c5e38a6d178910ee2d48f9319fa20f41f381a710b245b42a3817b0d16) (ReplayFast.packedGroup 6 0xc1c57185e719fa348c41e83e7061a46541318ce317ba1c1c3598c2b181a231409382211b8616ac42d4279818606d4681839d060e1cdc0ff84571a56098a130c3e719fa265c2f38b2f018a00ac00880790192222c425817b268a07a40f2895d061a09841a9832912f60e245cd8e5b028e10fc67093e9184606d4571883d0b32126439a90e50cb618a442d877910120c148d98c0d1a0a18346ce854121b90986597817b018a004403c884b01924d140f48c23036a222c4ae8cfd107a0f9c186826117360d5c19480c3022e09e42cc84990e6a14148728f8d23b509e611a809f02390986597817b018a004403c884b01924d1411a81e9184607740f2888b15c600ac2f3899712f633f441e83e7061a0c7c1d88bff04c21acc39a8721181a027c6158a850b4a19a413c8f4b20fe157c7ad84411a9a216c30685411e3109861f3883d19fa004459780790192222c425817b268a08d418f83b104c2027c3018279836a48c497780170d1e127c07a83051d4e044a130c1b51096141487292ef0d1e127c1828e6a81932cbc03c8ae30022031401585e712f633f441e83e722da21641528547019209e467081c104c208d40f490dd0ea20a6e062802b19fa45b441e83e710b2151c15285e711ca05ec597884b061a0c7c0d3899927323d6436d426199fa45b441e83e710b2151c06282a50056179c4748b2f15c60c342a2826100fa266213cc0c5005633f48b6883d07ce21642a382a50bce004403c80c911a625dc4828b2f01fa11dc4ae830d087e00e42a2837d065226642da829881932cbc4bd895d107a0f9c425830d063e0ec40a1863d02963a7c60c83bf06a623040da8429132901e60088477018a076c597897b12ba33f441e83e7061a223442c80790c7a18dc0a58e9f0c020efca568429060e10ec3478c051daa465c626407999fa22348b6883d07ce21642a380c5054a00ac2f3897b061a234c47488ed122a24944a280c9099a08d42a2899900f211a403e800903820ef41e18443025901f60628cfd22da0a9441e83e710b2151c2f3802b11da2514474892511a624544bd830d03de36ec13c80b7025a01f40bb82ee80f320f41d8800300f2001456981ef0d0a36ec34140c9818a00ac67e888d22da20f41f388590a8e0a942f388d3122a2394008897b061a1a2c46081b50c0215144cc94ad1a0610a46708d4d038202dc3028fc1025a01e47ac4011965e33f41f3884b0762004499080c9099a08d414d85f519be2b4c23445f5967a17d4602429b8bf6032467e883d07ce2cbc42580112642216414d86390bde2cfa14dcb3919fa45b441e83e710b2151c06282a50056179c4ae830d06e63a842fa8fc0819333f45978011183214445f74011965e1f7c5a380c9165e1f7c5a3829b0022212c18f83b116ca1dcc5cd835910dd1dce46083870ee521be3ef8b2f168e25741f3830d11a20ca22d5c02b11a623a42a28915119a26642d5812c8fbf0a6c008868b12ba33f441e83e710960ec444688590c021f7c414ce9f0dc11f7e460831f06a651c43b994ac8dc320f418685e7018a00ac67e83e710b245b42a3854513320a94345895d065216d47e08ac708d118060628cfd111a45b4152883d07ce21642a3802b0bce25ec4ae830d09523fac1b88d4d06523a7c86e88870b6a1f7a14dc68b018a00ac2f3895d19fa20f41f3830d0e0e0a6c446916d10b2151c152860109523fac1b88e9f199a437446c90068c032234597860115562cb42348ed5167911a60628cfd22da0a9441e83e710b2151c01585e704c211a2300c0c519fa22348b682a5107a0f9c42c85470056179c4ae830d06e617bc75086011f8223a403d826085371c1c062802b165e179c4bd8cfd1a4620f41f3830d15c62d1c3598c0d01922d9439b87410e56308c5ee8c2b03d6078c7a586af1332370c7a98f19128223a413c86371b810326597895d061a0f9c7f88bee802303145978cfd107a0f9c2af80c90536004442d8441181a1ace77f8ed5142e308a220cb2f15c6031401585e712f620f41f3830d0c6e18d411083bf23e60a5c78d42218c6a18dc5978ae3018a179c41e830d0c0a04a41108b650e6e1cac6118c2b03d64e12110cae3005607a47c78c230e423d2c615401191821644064829b0dc22cbc571855f0122213c0088c0d04420494359878518461cd480b4221818a00ac2f3899712f620f41f3830d077e47cc437844308820704110860e8d6703141528779165e2b8c01585e70d651b865978ae30abe0244062802b0bce33f441e83e722da21643bc8547054a004460686370d673c6c44c8c3121ba46d40f48805060e2d9214dc7070abe2cbc67e888d22da004414d4601818a33f4446916d054a20f41f388590a8e1c1c0158b2f0bce257418683731d4233347e08a2d0c0227dc22180391e3611042a28f43155e1cac7a7429b818a33f4446916d054a20f41f388590a8e00ac2f3895d10960c347d283730bde3a846668ac717ca3c6c30040118ef23bfc0088ecb010503262c888c119fa20f41f380c9111a45b442c87790c521ffc12dc5850d4503262c888c1018a076c597895d19fa20f41f3830d07622d1c5f780cb1fe22d341948b6517360d4c18382631012088c3bc885b006242b2062c17b165e257441e83e7061a38a419680c505362354064817b165e0c3441e83e712ba38a419680c3018a)))) (q (q (ReplayFast.packedGroup 6 0x1e3437191691c3242c43b78c5703ae152c2809229100622a42d783050519025e11081ff15ee1eec0e08b25024208d436f90b10406075c116809704022c0c1f880988403070459281210dbe080c04b89350bce2bfc46d8a2d1bc2112c95e8b2904022c842a9838b117a34cc04dcebf238d026646d8993013602641b491cf08f6222c448842911062ca2110c1ff03d62bdc090823500ee01d4039805900aa015c122822123b109163dd878d0dc6386462b8501092e22a2110c2af07b2048404d80990dbe080c7ca8097078e236c4c982211652456c6838b0311160da424142218242070459283d90dbe080c04b88db145a24d467e87bb04022c842a98b130442222c4478891162a2c0c86f926c84432994585420186e2223405241ff8f762bdc0e08b25024201dc03a807300b2015402b81cd23b207fc10081a7012d08061ec809b013224d446d85e713262bfc7308c830852100c581836908f507fe02b805900e601d403b8055024207348ec87bb15ee070459281ff0406025c49a85e715fe0f5465e87711d6604d43b4409783d2026c04b824504920da41b8836f0e322c0c5908aef216e2c1a0ffc1210dbd07ae11a8a5d03d6080415d8a9883d708d452e81cd8f1a2a620e0c1c1103e2c620e0c121046a2064590871702f6222c45b8b0306ee048404d8097105a28b446d824d034f080c36f417b8f761e3c3b8876f10021ffc50882d70ae61524051801719d601c4434815d191644b2090c1210e4e2c82090cb0f0bbe1ca458340dd835a1a7c8da937081930e5492440c5851211343e08e6080fb2fcc9e680799e7e2e7c45d8cec805f25740bd8011005e3c3403c8f7317e501e603c895d07ce0c340bd8011005e2cbc61c8b69095203140ee8f61063e212c9cc8aeb0056179c4cb8cfd107a01f406488e91ea6266406e885b0c622fca06ec75b21b903262fd88c1063e18d442d854117e63764a18860d0cb617ac24c8be080fb25740bd8011005e2cbc61c8b690952309c06e8c1080f32cbc18f884b02f6004461c802f27321a2c4ae83e7061a3c3419480c516d207747b084a915d600ac2f38cfd107a4b645e6916d10b2151c0a988d321ba27540d3829b0c861af466a402f82f62cbc0088c39063e08d4017807901924b64a4786e080f300bc11a817b165e004461c80c50056179c4bd8cfd107a0f9c425830d076230749a2868522da2164152854711a6151448a899900f201f400481c114e103260bd8011060e00bc5978c39018a179c4bd883d061a0c7c460812106a60dcc9dc8b4b0d724bbc214845719c2353476a81c1052e304409480c8824305ec008895d07ce0c34194812102f600440e68c270e6e0f9c06281db12ba0c3419480c311820c1c11041cd82f600441f3883d018a076c597895d061a0ca40ff80ab01862304183802f0bce07ac0f180c9039a2d2c110c1b5073a2edc22b82631a56064408b41cd861a2cbc0bd80c5002225741f3832903b630e40e683070e82465c09041ff92ba0f9c186832902f600444bd883d077e10a45db81219696032c5f940c9846a2bac0158d230e0e3b5439b87410e5630446138be1185e23147a58dc318e100be0bd8011165e25ec4ae883d07ce212c186802f11164b649a2830701920ca46d781471696286c1df40c982f60044597802f25b20c1c4259345111630e44bd831f06a60dcc9dc8b4b0d7210a49778d4d08ae049476a8c10805f05ec0088b2f187225ec4ae8cfd107a0f9c186831f10b23f940a58e9f183a0efc1b9948f277210a435c8b4a802305ec5978cfd107a004496c802f046a048453380c8805f00bc67e883d07ce2cbc0bd801125b221644ae831f249e3b9c2668601105104860178cfd107a0f9c597817b00224b6442c895d046a032474f836d1775032667e8b2f02f6004496c916d107a0f9c42c8547018a0a9401585e712f60c344698545122a266403c8443085e2afc234807d001236c203cccfd107a0f9c42c80c512f633846a681c10c0a01f2017ccfd165e05ec00892d922da20f41f388590a8e0314152802b0bce25ec1868ae3179210bc6708d4d0382052c47688d311ca28344ea802f133218147ac807d046a3eda017c2a50d8e1d443c44011818a00ac0ed817b165e179c4bd8cfd136e20f41f3884b063e0ec400880790192222c9a281b504c22d94183839d1a06492421492e919c235340e0829704f200bc61181ef0e6e24844949197024223b42a181ff016e2fbc31f85c083ff06d46818307073a1cdc13184571a5606540b5890f2492212c0ff812d02ca17ec32b86a682432b8c0a181211a86231c37184a709ad00be4bd8b2f036a2d9468184291a9a0e741839249018a076c67e883d07ce212c18f83b10d860884017814302960494212885b181a0af44f086b308ae098c40092ef08461eec9499161213108864bd842919c209b46a68b2f018a076c183883d061a02dc0948999181a1ac46cd86b31862123c3b882631a560af4779402f818a25ec59781b516ca340c2148ce1052e07046a6817b15c6179c67e883d07ce0c341d8822104b205ac0ca82ef005e216a177c7850b5509660da8b651a060b941ce83071a5611d422b834704b2046a13cc0c512f62cbc0da8b651a0610a46708297038235340bd81db0762030c0a380ab04f2308c11082e525260d1c7194221965e2d941ce80c503b6) (q (ReplayFast.packedGroup 6 0x6d4355865b11e615342ad8227246e00f41ff849f089e005c2c2858f0ffe1c1c3b782d785b617545f88bf317d60b5c5f642db980630045fd8bfd05af22347a342af881e089c0da8045072a1664872803f0cae208c06b82ae844f089c99c42af8666045c52392ed07a9089e1ca86770cf6005c100c1b50b323e34872407b836a306a01ec03d06ca0a3202cc8b1036a18ec24c403f836a230487292e71f1a127c8fa9403032a1a2201ec045295900ee0da839511720162003cb09000b1f1c94e4003958e000c68e8ae280072b2c01f8acb039e2bac0018adb000a2b0c396800718d600f456385d7155620747048ab3157e45ac2ed8ab6800f000c56d800515861cb4565803b157e001c7048ac70bae2aaa01dcacb007600fe56985d1158d00ee01f8ab70d16073c40c8aeb15ce00ec40e8ab2807701544488435106e2b2c4ad898d146e00ec52b822720ee32b4185835507e20804334814f2252151c19485bb1f8100fe23b800315b60014561800703ea0442003cac715961744569400585ae2b2a001cacb00062bac17788a705de000c57581cf15a60abc0028ad70e161c345618aaf1c5a2b1c2f48aaa800b206c177400385de00fc01e8309159e169401d86690b9e27044fb8d1f137a265c67e884100f6001c002800314ae0b6c569881915ce223c316860d0c1e0d1c74288590f0e1e140a48aa4868f0c2456785a5007600fc33485cf138227dc16d8ad310322b9c01e8d1f137a265c67e8a57069d0b6e01f803d06122b3c2d2803b0cd2173c4e089f705b60d1c37a42db855e0b6c37287a91176206c56b870b0e1a2b0c557859925f229d441a8b1d100d0d1e357837c855f0c2456785a5007a00ec01f82af15c60d1c2e789c113ee34d41bec81b15ad0d3e02a883b111e18b474288590c1a183c1538541029243721a3c6690cba01e40e78ad28613225c177c2af15c50b6e1578ae30e7a2b0c16bc5d3158d0abe2ea8ac685370c547b342978e52363416d8d06851b2e3413ec5d5171d09e655e8849181d09867758b788493023c04886e9233d00c63c78819116e20845c0827904c221a40188651188900c63c7881910422e04124827904c209f43b791b5006222dc3c7881910422e04146824904f2098413e876f236a1ea43ba8c2b227230e443486af17de091491a8297060a195496f80dd19ed0a5e2cf8e4b00e230640ae865f052e2e6c18590f3085210fc1e88bb2852f2c24236427d84922064615878f116e20845c0828d04f2098489c8c3910d218a43578bef0a2e09f412292350b3e0a5c72580711832057432f860d139a255c4a492d10616489c5d94297916e1e3c40c8821170209e41308869060a195406e859926e212848da819519ed09f645b878f103220845c0824904f20984434864f1e8209f400b80319dfa00c2124c8b70f1e09243dd876f052e21a42a6829b1d9632143248309203d0a6e3c787bb0ede22dc14b88690a9a206412490030ee22f745f792290e0a17b40eb82df168e08b4584932f0a6615cc993901f25223e5214bc2490f761e3c3b78771080a33ac20a8f950a5a14a427b8704851b212c92b427990324fa2130cceb0f1e20642ca881f18460924615826116ca1d0487642498f760922130c81919d60a3461c840517661934122884917de167c186826103d21c3413c891f1a790a363c7913884f3098440c840507b22ffc40c8bb3108607a41868bef0b3a247c4ad85bd0659092645b824884c322dc40c8d9b0d5e1ac46158c3104931ca43c7910502f5091640c8c0c84633a64118423d89da05f443942318e5e386440c82451c4607d440e81c3103601e4397823109a61b7c10182490aa6043c68282610b960c2c269889107e245ac4b48cfd12ba26647408af1047909865c78b310bae2e32124c3ed1d1638d41248bcb173a2d245f88c3b1801092602a8b2f12d2459c8bf9083171229bc7068b308463092411842599b7a154c315424989e21eec02683a30e5e330c76187e51c5a207440c881b0dfe08748f68c67023206943438e731d6610843b8834f21a241aa122c72f0f9a229c49142219116073c0f5c885110211943e4927a80ab2c2c7da868d164201545798aef03d64be458a420186aa1fb20ffc7c3124504863a085991c7247d443186d7060e1f2400b81ad2382018435440bb915a1fac71d87c90db9026636b8e750f4633aa04bc39d017501de1a48f1706a101d641f887680e71cdc69c4059a3d2439202bc7111059015604c812100e601d402b807700aa016404b8f4f046a07fc581881b038620748ec8b0b006e07a43868b130b3e18c41008b07216e2bbc1b78afd126a257485a8cbf07162bea100c07300ea015c03b805500b2025c7a786af0e1a07a411a84fd098e17b4664809f15de27b42f283a113762c542e080c3203907fe0e1820100e601d402b807700aa016404b8f4f046a0c7c1b483f1239e264449b881b23b21c3457e409d813a07e204bc099012e048640c8b24812f048457b8097162a07ae1228b0e812f015c03b805900ea0154039809723f607ac72781ff160608d411042458ba22c2a110c7271c122ea45778b070bda2c2a0ffc3f106d207fc100c89d11223db20ffcecf239d07ae03b807500e6016402a881b262907063e18db4812f025c090c81d01331a34590409783d6070409082350f7607fc11080971632) (ReplayFast.packedGroup 6 0x1e1c0888bd303d22a1c0a1815b29ca1ee4117834907222cf41278a3d20ee17b42b24791856a49fc213815b0f711216123840324da3ea460288bf08ee0f6440e8b77130a24dc607896b00f2251c5ad881b180e12143c884910fd2437c73b872718121f6417f822f24c62e423ecc6af03d20c2c1ab832714761f644ae878705e91fa645f87e910691e463c8859712e622fc4a38b5b1036301c5bb81e926e2265440491b50e7a06b46f584a3074224e2242d26d0f22113c2268485236a26ca123c81d16ee24dc6078fa9180a01e44a38b5b1036301c4d78b910dc227043bc824708522c144ba8c08848f01e449b8c0f103a2ddc4d786e11f52301445d898513823acc0d9894b128e444425082ed0fe2091c36f8c08938301e449b8c0f103a2ddc4d786e1130a272c4e0844d1b05272e03c8937181e20745bb89af0dc23ea460288bb130a46d43dd844f035a302425082ed048d27064a3881d00f224dc6078b77135e1b847d48c05117626cc176824718121c9c4984247903a2ddc4a38b5b135e2e441ab830b1f5230144b9881b180e07a44b586af041a091c49a8a2f17c926ce9b885910b2e32ec00b49af9f5230144b988bb128e2d6c40d8c07103a2ddc4c28937181e25ac03c809b177e224481f8779135e117c22e91b5002e164426482ee935f22ec73e83cf07a20a0c1448e13132a08bc1a8818b236a343c00b49958e4e1eec400409b871634cc225809b2579264e40e8b76930b070c49b881b1cce302c6078fa9180a01e44a38b5b180e25cc6dc89eb147e26146568bbe930b206c6038937181e251c5ad8fa9180a25cc6dc89e513e201e44bb8c091c22371c5c882030716498a4bbc94712eb2ea43938bd317ca38249644973928e2d6c40d8c070e321c345e98ba9181125ae40c9236820f223c08346e1977e206c603894716b62a1c5c88e470dc1251e4a38be492cb33946af49479de2251c97c8b3c928f175c5fa41b988c2220c2c2896b1cfe064c0c781b8926f209c12249298a1224bc10948fb835647b408a48f599d64892478d231002d23b63d1886891d709cc138872491d3017c4d14861832a21822b0ca470eed14f628289ae833b395c29e85610be6123c0ce48e597a21c4c5fd48db9206125a233c467204923563888b5490e321c45c248cb9196005a469cb430bc62fea468d0311681233e2048892919b05542b248cb88be15ba464cc3116fe0d6c5cc43a78106215212bc117022a095c1d348c784f2247a462c7830f0211b2461cc1917fe4c3432e85a9181922667728b651bd22e6a44bc45b296a46a2444c5330a11151625985451229221e73c8bea90df2a345fd484986aa0a8447080a8905322ec21d8c5e8fdb14b423641ed898e332436682a503d91fae282846c869f0d3c60f47df9506300400c8b748fab46f48cf429ba4da1272001c0030535015602a89da8ee7015486e47698006015444446678006015433345f780aa17da3adc00300aa42ea10bc00300aa085a392c0550006499a17ac00305e91c1600180551aa51bd602a8003128d1bbe00180551bc51b8602a80031a7d1b76001805515711b6e02a800315f11b66001805525c11b1e02a8e248d73000c02a8ad087bb01541ee415180aa0542134c055000609a2359c05500063e3a17dc00300aa0bea1f7c05500060fba346c05500061bba342c00300aa417a00cc00300aa006210cc00300aa08621fec05507f9006e02a8003003505160018055028907b602a81ec8d07015471b465580aa4902327c00300aa335201ac055000600d2054c00300aa02a2326c00300aa3692142c00305090f2602a83c887f701541fd419d800601540ce464380060154461463d80aa000c6cf463b8006015478c42a180aa000c150462d8006419a302c00300aa42aa301c00300aa477a300c00300aa3ba22fac00300aa3c1a2f3c0031ea5176e001805520c5093e0018055049d16f600180551e4116d602a90508b5f000c7cb45ab80063d622cac05500062c022b9c05500063c6a2b2c0551f81152600180551df5003e001800e8a8b000c4674543800623222a0c05500063cf2299c003119914b600188c68a53000c02a8c5a8a13000c02a88f48a0b015400188f089ef000c02a88fa89af000c02a88ea8103000c02a808089a7015446944a980aa23b202fc05500bd125e02a88e8891f015463d446d80aa2392234c00300aa3672220cbc113962ef221dd2f9216e044220ac7130ac90f1e02a800315062dd45ac8bbd18024b845c7437d80aa000c5b88bdf14f62d545dc92e11715097602a800316f62e5412e8a8f17862d7c6518c24869f2df45b08b1b18590d1e2f58bd6866344946128bf1153a397c3684309989e04da177c805256e028a16dc89b29350a461488c2a85af0d343928348855f1ef48d587d524590a465d98bc916ca14245cd4279a8f22eca113c7410a15080661c8bb31856308c5cd86af1cd907ee39886d880b309e47a4403f915e491a01ec07101ae07ea01dc03b072a0164621403b988623041ca822700760abc2c982db007e0804479854d0ab606d497186ab00de00f424b850b1c364794344811705221eec728802124650a461988291253613c437d81d901a900f61ca822700760abc2c988f3036a1aac32d854d0ab648dc01e87070e520b5c3b791b50fd2065425142db872a080401d82af0b26))) (q (q (ReplayFast.packedGroup 6 0x207498087e9011a14445de90b70375023640d81eb095602342d4813f1076167c3f486390ba22e3c5ba886f0616416c721453d91d2132a288c5d10fd113ee4538d068957088404641eb811a229c79c873d106a0e4498041b9914e06e4713408d811a1fa403c888f1096388c31c881d038607ac1f68553027e197c27d84ab1ef512ce672897f10ee12cc43944ab8cbe167c4478639109641dc1f88a3d146e161c4dc8ce512fe21dc16a8e410c1a183c85184290ad6047c27c85050a52410c4cf8911133601c408c81430b8204ac2f284ab0a7e0c442658fed0a4513ee1f68553027e167c19a8477117a026c1ec8a650b0e28dc672897f10ee12ce16a860d0c1e05dc2b5870483d7070c04687e900f2223c31c884b165e14445248a3703d625fc0e1830d10362074711807903423a8c48f81f50a7a4c4409f87470cbe1834307860305aa12cc094916f0d5e1aec2848a8f0a6507ae40d881d0b3e068429e8eee83072dc40658b36823302ac0a3812a811b023408c87e8825b04b44888528823317942e88bd081631abc1f883f717122d4c185835703d2266417a408d9d2a02343f48079109618e440e85d1078d02363f48079111e212c71186390e86206c0e1831f03d6154c09f859f011a3a642f483a3009a08c487b83a7027228dc00b8ce512fe060c3f290a3208615bc3438119084d023674c87e900f207ac2a9813f0cbe070c18f881b0e86223c4258e230c7217a41d1804d011a450c1d3408d8b3e1f5401080b10516466c52484fb011a48ea3ead0d324864aa401987d483d70fb43f481c300f22cbc524888f03d62b848f045e99096388c03c87e90c723dec72185e91a2228dc4b28b3a8fd33ce439e90351d921fa460a87f7183a229c40d81c318261abc7bb90b71c5a20d45e08b5d07220fc465c8b928fef1fa401b8e9b03d63ce442581c3260242dc3fb8bc128161ea463947f78fd2305440d8c130d5e070c4358bf7006e3a6c09f8ec903d63ce481a8a8b109642dc5e0940b23fa0fc456490771b32161c1f68429087210dc51e8b930fee1ed4817894907223b64284831106964c9c25385328fd307ac5fb8f390e7a212c3f4813f1d364c1440e90b716f22f041f887f100f2287c5648587085210d43d48b93072239bc75c47f1914e07fa3f4c1eb1e72212c2d4855300f220741f68b79165e292474a8bc1143e3fa23e9d15911560e2c71392631a6616148d647d19032043a1dbc84306360edc2a1887b0cde14a2399c51f0a3209c43f646618a66250232ecf751751043e78594230876043a044c08907a1158e72082d50a5114f601b90d50215110622081a2895f181423644598ac614f2220c4d71239098616f8d8e8443229c3f841eb804608840f5886b0cc23b8a0f5c0790b52025432d82210046116445e81eb0cb9008e32d80950fa63b8c11080230aa60fb440e8231034105f649f8528812b05f404a88a71dc508f606380cd0fd905f622082210b5201e441b855307da12bc0be87330e7e00dc40e8261165e25a4524916b047a080c3d486df25a6042a257c4af0e6716a403c855307da088440e84cd04c112be0fa8022812b196c25784591ac63b8c41884af08b2196c6b18ee300f21104110884b076210bc399817d012a0c4c3d48dcd149233f44bd8c968e67196c6b18ee3044220740d090d5006d0256220865b095e11646b180791dc602540be881d04c20d5401b83b104421b7c50882031f2a45fc54c89690ef247e2370c505118919761f681c3061a1972257c4af0e8e0884330c81b266112be32d8ee3095e07ac1f644af8cb63b8c257881d04420ec473d865d90721d1c40d889f1a0a3a6c0419311238512be653846788ce221222ccc1717fa198432e80790b5204fa04ac7e9012a16a409f865d0e7a2f442f28be2812b196c04a81eb0aa63b8a04ac65b08b23b8c393809488b311041f68727182a16a41f082210cb6358c39e8733182e2f547898c63095d0886425865b11161b8422c8441143e22746b18221182e0fb41f089270fa21adc60b85a9180a196c40e881b11023a6c47c80830f521822493c84b143e222c3f8c7c30e4e248a22cc6e108b201e44478bf70fe242dc98191328fe31b8422c93a700f11fa67718727006d1166445865b110a1b8432d845908b6005c3e48cae8f231cb46c046e19886230a32aca27144a3d2c6358654834b2ee444a8be0823301347628119034a03ea09cc4f30271060e0c1818b023512163848bf888bb0e3476242678baa2fd2123c74104cd091639487c3052e4aba09fc13f17ca073c778413f9f5230144b9813f07da01e44a38b5b1036301c4138a87048a303c1238bbf250a20745bb81e9061a0da436d424793263ea4602824712ee3022123c13f07da209c1228c0f07ce0c344a38b5b1036301c0f48be508ee25ac03c86af0fb22e441c590b517a633244f28d05123d04fe7d48c0512d601e44a38b5b1036301c49b8c0f130a20745bb8247090a2efc3708891117625cc81f87790f22117c22e91b5002e164409f82ee8f2312145df8fa9180a25ac49b8c0f1036301c03c8891103a2ddc4a38b5b12e640fc3bc88bb0dc2091c27c89850f2226543f480710506410c6418927238e1f0454a47e9926e303c03c8485177e22444c2894716b6206c6038fa9180a25ac40e8b77117625cc81f8779048e1b843c889950f0a) (ReplayFast.packedGroup 6 0x234525895f049e45ea046ce4104de1412032c1cf00f200945f5803717ca2eec1f8889114fe20dc18f9077147a28dc4f4808719ca390413780650ef2022c45d8829179e1c2c046801516ae35041b48b2709821a32046c1cf00f241dc52188df147a2384448802514fe20dc5c68a350152385442e843506aa4be40c08c3c811700947d14065839e01e483b80251f4628f447089e9039e01e40128beb006e29fc2c48b5711761cfc41a838f171a34140544025909602340e780791c4605a403288910116206c041802517722f0c5e386b1098e08b45a9881d0b961c645b789ed13d626ec51f8259006e03c212cc025011a073c03c80651122206c116881d16de2f0c0458bc702d22ee40418b530b9627b44dd89eb147e27bc6778719098e1ac4445884b1c461c9c41a835315120fb42a980f1827e3e4c7ce90370b820c8c42d40259d32022c40d8083011a073c032888b02d2212c711881d05be04fc012931121e2447c07b825d0c0e07ac12c830d07d9009616f813f0c62212c04681cf00f205a440d808b0106388c39381c31c1225b484f8669004a273451e8a4b2046216c08f83d907ce03c41f683d107aa113c65882610dfd03c6425808d039e388c03c86fd20d21c0c3d481d710f610a4231402581e200947d742df811a05a401b87271c1241ca12ecfad0b3e4a1c1858c87206e2d5212cc59f123e27947d685892589022e40d881d045a02340e7807900ca22440b4808b1b6e03de04f80f6811705a421d808d039e01e40b4822d1096019404586071122222c7118fad006e04fc2cf86af04ba2cdc5dc8b5506de07a412c8d0b1551096601b825884bb1abc01b813f0b3e131c2f68b35165a07a47e489e5123e0966186830b07da08bc943408b8116019444588e6846302146e9408b84620e840454231845a02340e7807900ca22444458169177208c41c8928c84631c9c3dd86fd0dbe098465e84bb0ae908b604681cf00f201944488169045a0e8c1cf9190845b01944458e70823b387c79740b180de3962045c16920e5019640e8169109602340e78e231036070c032808b013e22ec07b80b10e4e20d41a98391045a24c437f86fd023a1de410182e505be15d423184bb10ae1ddc51e905512be23847cd83cf1a9e0fb473d833b158108b604681cf00ca22ec0588727106a0e440b4881b0116027c07b81c31096388c03c87a90f7609640418a4919fa2cbc91083ed0aa604fa08ec6ff0dfa08b40108574816302340b4881b00ca022c04f80f71176070c42581cf1c4601e401b813f0c6202c41c888350306097411891b5012616441588eb3036204740b386ac85631dc477b88048463060c3448017046206c43e08eb326f64c8c3b8425da1e2020c1d3839b147a021c94f84c7267908c608e926f0d563e040b393b6830706ac07a811a81ef22ec70481b50742046c07b81830fca064c25187fb25cd060e1d081b5117623c493b40f7836a0e8408d901d117602442c8927725ce1ab42be858109be059c25e9161264d02c6318859f21e2212c1a7837d04ba1abc26380b1064a4172045c08d25f2019640d81691f5a01940c1808b01ee206c085813f011a17b431881c302d222ec74c873f177220d41b5838f106503de40d810b027e18c42cf81c302d203dc51e89b912be17b42e086cb1d3218645dc40f79036042c09f81c302d22eac74c80f68117060c40d8065021604fc318859f038605a404585c1137228f45d58e991669060e40d8065021604fc2cf81c302d2212c04681cf1c4601e40c180cb098e14849108a3d05621ac43578b4504622d0a290c1690306131c0e180c701960334014881b00ca042c09f86310b3e212c04681cf1c46020c3c38785046211b45a18e990c5a1c2c59a83250a7d01960e1881b02d2212c04681cf1c4601e431c865f027e167c3188025139a28f4533902d1bce48841d387790f0a22ec2f48a13250e0c2c35a8a63165a11b40f4890f0376031c852862d0a2e019429041bb83760caa35ac0cb03762aa40f4872c8377256c4b1891f13761b142e0402593d226e44af81bb258a07a435a80cb06de1704012832f212642fc1fb86848d6b07a40dd8b3701161c647b485c11992130435a465f8c72070c0b4855307da0c341f3865f147a27a44af874314c62cdc596808b0e3207a47b48cc909820cb435ac7870f0a1ad411e47438cbe28f44af81c30aa60fb41f3830d02d23fc4396c5ed16a9197e2a983ed006e070c40d808d22da1de404188bb0e4e2f6231cc81b02d23d8a2f4c13f0c6205a404681cf00f2379c83b8a6507da0f6404d91908b97131c38c8ae48a7f28f45d5452194ce3d8c943830b1292247c48b8817149627944fb897121524b14878860719b616544fa443ba3d62dc20b4c81b011a073c03c816907da10ec45d873d106a070c2558111071e38f4085813f0b962b242888b3a821700dc118810a8a2319342eb8a8282d302344258168836f3dd445f896d03d61cb411741698aa610ec2cc88bb103a12ac0b486a30d5606dc7c0933b02c6061c85c4169887622ec39e88350a2220742a981cf0d120a7c0c484f902d23542288c599012206dc76992011db912ae39e85990cba3dac29085811e0508be1c5844b01360d2c1a48403238e53943dc822e83d70e2c225809b06960d242008403238e0f5c16f8de4837700b401485c0811b)) (q (ReplayFast.packedGroup 6 0x73c03c87d1004a012c2458bbb086a29fc397881d16e6069c36e404b80461f440128553003e012c5f587bb11761c9c86f86fd02161bfa025c0230fa200945ab8be914fe007c26f81cf00f2154c4b5813f269e1c340258bbb112210d4743835d0d8e2f8a025c0230fa200940e7807917d22d5c386801f269e29fc26f855312d611dc40e84ab16e603dc6a08bcf06160d5c3ec8b3907f20fdc02481011d1a348449980e313e216548a340238aa604fc00f84df1032043c012883b14fe2f9c011847709162d5c04d881b17d220743578b731a820c2c1ab915b00f244cc3ec83f907ee0bd46918cfd12ba3d2c4cc8fc9020e16b4236805f0a5a268c0a885f30095026e40d809a8217098491487768137007c26f8553027e2064087802517d6008c0858be90f7613bc41d881d16e60c2c2458b5706ae35048998b270136118c130915082171f348ac409b8046113422d844f0f9e1e4479c40239032043c01282d3177629fc2a9813f107613bc00f84df076234140118be3103a2dcc1858dfb07e20d5442e8a3d146e2c9c470894912fe10cc0e2860f0c1a02ac2a2811880bb1f7c5de401f8aa6017440c881d021e00940dc810b17760e2c225926304522f8c08881b7117e027c5e7809b0806007c80e8dc88223154c40c810f004a042c5dd87d300f235c4682813f10760cd41d884ef226612cc51b885907b222f404d410b8372207402e8819021e00947d18d4116ae154c0e1881b076206040ee8b39021e01e444880250aa62d5c1b483f108ee1b9453f83b11a0a35c408588bb02222f3c38c824f1ebe0a843bc8083085241ec93f899483bb01e408780250e4e1b941c88d051ae23954085c89114fe04fc41d84ef17ce390c0858a3719ca390430141b9903a017440c810f004a3e8c6a08b570aa604fc41d81c317d61c340ee8bbb00ca0fc42778be705a6390c81f8a3d146e1e143c3895f12fe0da459381b921f2237440a8311061e3b8c37741dd80ba154c45e822f03d5060623084fb0371042e41d907707e20da451b858719ca25fc3d881810c1e183408585630246147c0ee85428eeb024404788ca871f3abc038405d90320e3c32c805c85cb09bc2b1405d8aa6043c012848b03ea06e403c912717ce0b4c2778bbb027e20ec1c7881d03860fc46fd805d0b0e28dc3d4922b19ca25fc6828f35099221dc8518429084e05843438ec483eb20745b981f505c91d0e01287d08e7f0c3409389491f851cb6068832c8e0b0fb45d946cb80f230e228cc51f0a321fb2362d1bd0eea1dc48cf857f0dd11ad6188853288a322dc20284511956220c14f92108d2f181427642458b3222b4122468d90021a5c401465f87e21b7418593f48c730e2475c462f8fc21f8c46087a30f3633ac3298e528c5b065423a461991823ad447a4073860e01ca303c30b1d4917f62cc87350ffd05fe388920d0d6e22342188e11211e28240bf870488cb23042328ceb0ca2165c3d186a9092a2012232c8c108ca17f43cd87f51d2117f62cb88c1066e23d43fd939088cb23040f08869162e1e6a22dc44d21e90b0e18383930939099e3c2848e838322c40e042578d5e10c437a425388522eda09fcbe5027e099c6064251860e49220fdc0e90b6905b68aa8315067504b61ed830d1322263c4af897b06520ef49e982cf02f202ac0a3812c829b0f6c186836d14962924528895f11b225ec46f8dab065220b41de93d308fe296c23e8243029a0b0c0b68950831b1cd437140c18f86208c4ec926b08b6061c0c887230dfa13c4969821d0bfa206c02680c109aa140412b87e501a6094c3d0807081834b4c39186fd13b249ac0c8818708b607ec23290cb0bfa207c40d8aa7009a063427882030182030c30382510235181e2328e7b08b61b8c85789230ef2225c194888b2166256c6358e3e8183087406045fda602073ca0c41fb8e461f340fd92d30dfa119410e87948bd31f1c8b445758f76200a2b5c193225514fe14480168a7b1c3c6ae4521a4e247d226fc827230a00945c6410b908237ec69b810a898f183c30680ab0a3e1464359410b87e22c9c7fa832f102a0c3c307860d0b0e051c2b5810a88b3211422c44bd9a86407a22cc9490a8110ee7ae8f2487472fbc2cf8a188737215c42d92d90b5242b2000c00b000214f21beccd30bcd03ce2c8859711821dac2078cf5030e06cc69580f2869f07343dd88a8864f0ddc388820d105a31b489f4325836a0e0c1ff844b1182127a172c0650fa10b7e18290d884bb1464317860c84b30dfc2cb859125de4942116c59921ca078643f8e4a833f0c1c18e419d96c228245b14181906e158c480891120ee29044ef8a3712fe28f44af887708720b541f8810b00120c3c0958329064e184406881e10339042e83b8a3712fe20dc43b843905aa0fc42b185091222179c307811914520c44095405d846a20dc1f880251036042c5f38beb16723a6c893819f06d641dc2c38967146e290452187b70f6a10e42f98ce513be237c0408e570906254c22c805d05e505a60128bba80cb206c03240f1886a1b72032c065039e01e40128beb006e2f945dd83f1112229fc41b8be90d5e03c497c8b3902d22e3401a84350bfa45c20b4c8bb002903c601281cf17d200dc5f280650c6a18dc03c8beb17760fc44488a7f106e0c7c5ab8d410222362c1b48e8714162f3c269846d120a) (ReplayFast.packedGroup 6 0x2a0a0a8c60d0c2605e465a4111a1f64f72085c2310df903fe3868c8680471ef445680ff0046220a07fc119115a02ec64940238176008c3de88ad023203fc710810b022247d400b8187002a30ac67b94d082231ef445681110cb62202088c7bd115a046407f8e210216005417085a9027e008c3de8bfb0b4a04646158a15185a01649bd87770ef2145c80288d329a218a40d3410b8b52385c0ca91f51a560b848c7857b0976153a011c0150852046445680ff021616a409f86e502a24674649805902c616640118b9b04f22ffc5e48bb3184616943578999052225a43f98181168d008e3de810b01fe22b408c842902a2467464981630b32008c38387090ffe201c6128bad172a2f0c3bc82ed11360d8476d40238f7a042c07f88ad023210a40a8919d1926058c2cc80590b5204fc0118a73176a2e9c5c38ba1175a226c2d283610d5e50142248a27145a289467e899913ee0c5418b81111f0e41643bc878508da1ffc296874109ce2d4419c8326822310a40a8919d0232008c5d088ad174e324c08580ff02c618a40884023821603fc4568119085205448ce8c9302c616640118c01177a2e3c84a889b02fa50cc3148b591af644f48fa4023821603fc4568119085205448ce8c9302c616a409f85a5034218a40118111834e00540ac85a9027e16942cc8429115a1ab4351903903124a948fa815f227a4adc1d6877911a201640db8a270222348c8988332836f1b94624889b1a95069e2cc88ad0d5a1a8c0d891f51d664ada011c629021603fc4568119085205448ce8c9302c616646bd86ad23ea4adc01181b11d6506862cc80590dca068418981a717861abc4cc896900460604a578c7f16a5069e189859900b21b941b08137184a1abc332911516ce06045a44137913604da0d0c59900b22e745c48e9311363404184815903031d0455841638e8e058a0bec05918022ef444d8361026d05a6092846c82c700542d4813f1faa03f402c868b10d6058c33a8169153609e45ff8bdd17922ecc61b8c230b4a1c2c1f086af1dc2007c4cc891f1292084410780eb01d2263c4f2897d1b860ef41df812502fa246423681a3052a11ea0bec93d0a5a404c2604169a762279c0be8ebd02d105f6372886f0d5e37b20b4c1690bbe2f7c5d1889b17b640620b4c0591802425444d908882c700540b18c4b1735058e0b183612761058e00a8c510b5204fc02c8a9b04f22ffc5ee8bc9176630dc61185a509c61c2c1f0835d0d5e266448f894913e627944be8d351b860efc107812503da2fba0acc01525062e6c1af8bc882a31ef4456867d1101046e51386e5061619544378998823322b44154111944a31ac5138e7b1dda149a087c01527d1042e03c88ad0f7a042c0ac85d8821701e44568c9081ff22b415740e38176310a04ac5930a1d022e05d8079802a311202cc01500f204fc41d8c3700b248dc05d932480f300542d48a61106e01f2024c01514c100de4208614804b01343a085a90b3247d435586a30a2a058c2ab8656804700544eb8bc8803f0c4c8268dca802b207401b8015117a1c9c00f81ff0045007e40d8819021e009400a80370e4e382459c809500f22d5c0248b7306de007c1f6802f126a13f45f48d4115261c641258961040627ac36f833117d901e674c8014804720640878025006e005445e8b7300f22f9c4738015003e0fb41cf8022806f00dc045868b1ede0252045c08b03861d0c5f5813f039e01e43a18be30cd2169400f83ed0fa200bc4de809509fa005427185cf01be37240da83a102363a6404f4095812a1d0c5e74095812a1cf400a88ab01c636fc00a40e3839e4c0204ac81b002a007c1f688191d322074255810f034200948994023911e133200ac0150e4e1fc4011882f00f220640878025003e0fb440e8b73177600bc52480951fd1005640c810f004a20740718023003e0fb44138b73006e13bc1698bbb1a1a0c3409f8a3d12be3c7436588a7021603fc59c836b103600541da410b914e20640878025003e0fb440d85711b2a2fa2083c5a9027d03fe08780ff004a443a080c75f11d61d7207fc10f004a008c00f83ed28ee3e2a045c8190115038e40c80230117043c0128be68097049c1e040238fa2009401180e31775008e0e187d1003e0fb40e78079091a263c4b48023004a29fc5dd81f525f2137c8878b391e5a006407f8dac8047007c1f681cf00f21f440128bbb085e29fc5ab881d16e60c341b48fa31a821b6a00fc819021e00945f18819021e00940458b571032043c012804b17d6070c00f84df06ae2064087802502020c2c02580231c9e08342a98d05027e2fb49a489990c2e25a45e790b709b5022e04581070e86122a083c1690fa1040640c810f004a022c5dd40f783aa0ab2045c08b08ee038c40c810f004a0b4a071c1cf0fa2224403c408b8e862064011808b0d86043c041804b17d629fc2a98d051c62007c26f80e300f210d442481c281c7043c2a98d05003e008c72784df039e20742778ad916e5026e0be82768117022c3e8406591ca2d62025c7430fa2088400f84df00962eec03c84351122008c2a9881d10362dcc04183f11ae24b5a025c04b0cba3a52025c81d179e007c26f85531a0a122c5ab802317da393c5b9881b17d21ac438c8c87072e1f42011c81b00461f44012804b0916026c032881d16e5026e00f84df0046))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c3bc874d08561b2c41081c1034206dc0be924d161a06e40c48599231110ae3a6894921e6292c337866d0e9a09cc276850514a6228219cc6bf04790a964be8a4b0fd5083e3f683ad0342073c38281eb0856069c0ee82a506ae070c361802f131e292427281070b3e00bc4b487830d860f6c0e7842b03da436c101854302fa0ce435b820f108e1a144ad80cd0fc245f2272c1c303d6073c0f686cb04960a84847895f0cbd0a9638281eb0fda06841ed83ad039e10ac13c90cb034e077442582a5103e495c1cf877d0efe1b2427281e304ea336459546c983421c140d387310d09139638281a107b610ac0f680cd047a11b47bc85a1121e25f400f8fcb05a50a96425870503d61fb40d083db075a073c21582792196069c0ee81ed0b3e1bac0be86b707460e8439f868512923b844f9895b019a25f4108820f16560ef4152874d24ae1df4364823d08da1bb427285048dd71fc411a81a70b3e1c140f587ed03420f6c1d681cf085609e4865807903ba07b4372819b0d961fcc25c884712923b84524895b12fa2cac1de82a50dd61df43f547f3903e0e7a3f8c7ed0342207c11081a70b3e1c140f583db2196073c0b1839f19711fb6411882106ad1fae1df83bd024e04943a6827308da21ec33685048fd33dfc31047e58ba606da3f1c5d7036d1f860f789250d051f760db87d98bc206e23eac429094212740da81d485bb1c8416e47958cd206da370c125024e1b820f8c43b0c4215340f845c9802e172485887948fa71cdc87f880105d21f4617183ce8f9f0c0c3d047cd844205f40e7820d0866077441f896f0f83208c1d5433f841a0cfa04dc2cd01351ef6321908e8f2b036c1eb479181161c123a9c7070e421d4a3bbc97f1b0d0e9622583cf24c6486c24e8e8907491d4e708817c8e8b023c07b824882ef46ec0e740ab8b3e20fc4a489cd14961834811874b015604ac0bb887a83a31ac413a81e3041e07423a1c36f03111cf62f281b88e6316740db43c387860ef409285728e5f20fc1e18753006d1c9e13c91d685eb068417a82312192088236fc3bd078a0f7436f472387b20f02308c83f0f621ecc3a586110ddf049c09287ea8dbf049c294404b907e1d3402586048dbb21144cb86dd0a3e183236ec9971332408c18c863a8db722b49164521914a14844424317932e21141198a19062e14640a846c7953e2edc1d544df863e0dcc26f802f16911ace2cf905b14c90d7662781cf06ba0882344c39d094a059408b45e99a5617a2342c30d226d11e639484788cf708a423c46398362192c35244c7908a131a0a8c81502a10d3e390834e8337141c31c40e583360392130c261297d0976422825c8caf01ac82b45fb8bf61a22312c5fb0cad00762fd801c828317ec0a045398bf614e209fc625027d187e30f813e8c43188409f40db81b604fa298c531027d186e30d813e826304c409f4135826a04fa09dc13b027d14ae295813e8cf319ec09f46778cee04fa325c64b027d1926324813e8c8f191c09f45358a6a04fa29bc537027d14be297813e8cd70fc4332c84b00b2216232ec84b00b2368a263c029098d040642281008cab10d44244151901e0542303c35b0c0d0d3e3c6834e842f20fc10b4639915a38121f7c83b200900b601683ee89b3432c26c42e590820b92046c841011907ee07581fa81cb19ac07244579182115a003c729000d189e1c48e488c4733ec0d3461d912a2ab230ac4b315b905660ac81ec826f20f409b425d8b3e097211ec0290479092688382488c2721047204603912a1f72123c383048d00ae01586b28be722e48f445d9805a1a122d6d37f036d16a69b086ca8a9f114c68440c18a9e0302228c0bb08a11656977863882731ca409c45938e6231f22c7c731157515ee4578d84824322bc090457186fe4ef22b1c7c50b1d155e0308e8e8aa71c8c4e44099917202622a7c731185110f6422843c8a8b0e4c74141098e46042217bc06f05ed150e3e191688a4f23440b141a5834a06e2287c8d302f90a3614681ce8a0f228c9474501804601f227dd49b03d513be50a817c890f121c0be44df8c3a1c1226dcd75034d13369dc86ca89833e240ee44b39d9a1b2a255c4b70a011236a568220889b17540f64183809a060c22644638f8e4322226c223009a1132230c623027d1136398928b236e3c2221dc627027d00963a08b23115a00921b6cb8303860db45e5439b908621da008cae10022292200ac015073510ce00a8fbc87db005461f43b5802a10ea1d1c01507450ebe00a88c8875b005455343ab802a22621d4c01511850e8600a88c684f3005413c4055802a0152100c01504010e7e00a8fe2872f00548974391802a42721c5c01507510da600a867886bf00546894357802a27821aac01518810ce600a8f24866300544d84327802a3e0a18ac0150a0d0c2600a93be85eb005462842e1802a4d12169c01527b50abe00a9418855b0054a0d4295802a4722148c0152641098600a92d8849f00548c1424b802a43a2118c015116500e600a8038845f00541d74221802a2d920fac015183107b600a8a9a83d700545e441dd802a30c20eac0150755073e00a8b9a838b005441241c3802a30da0dcc01517b906de00a8bfe834f00545f741a1802a2e020c4c015168d05f600a8c2a82c70054611415f802a1d12011c015004631120acca7f0baa) (q (ReplayFast.packedGroup 6 0x70c3c08783020e1b2c41f8779012a45cc1948189036a06ec398830b130e43ca0ddc6bd0671025608386cb107e0ec40f6896112b628146728c6b10f60cec19e865b01be025448f86b702fa1c84995813b035a02ae2278196812b20442d185a10c3e145c3b39041038e1982033c0190066052403c877906ae1924763401983ba00cc08386cb107e069c0e780790ef207ac18a87ed03420eb4185801906ae058c1cf86490efa1dfc45a886907b2019c04a8f7080cf0c2c34581ed08da123c48d894d015616ac4a48999123e26444b4895b0676019c19e40ab8616078c595809592b61cc448f4019839e1fb41d68033020e0c540ee86cb034e1b0c92a81a1061607ac41f81ed0f061e0418482a101e200644af8f7903920334327403384a607ac0a480950386069c2cf81dd108a073c03c868b03da207c05d882102c60e7c365831503420eb43be877f0616266448f8969131e256c8b58db31ee2123c48d894d00660f64033d17302de0a1a019c0bb062a073c41081a103d621140d3859f061626644b48db312aa255c48f895b13ca0eb4365881f02c622d41d881ed0ef221a43148e4b058a06ec11080ab0b4e076c01981b91992019c3838800815707b40e781a703d6058c0d083ad108a167c185899912d2247c4ad895512ae06ec110877d0efe3dc42368907121e45ac10189b5071606e41b482ad0b8203f42e980c7015619bc07741bb8efa1dfc1858f7108da243c2cf884503d249740dd90930d910b1615582f9233d0a1e65c847b058a0bca129c149012a070c0d3859f03ba21140e780790ef2101445c881f104221a40b1839f034218a4725845106160c14365891f136a256c12981b50312032c43c8cbe84a70c2c4a584a1136610a43d4879521e5093645c840510d2392c182833710123b441c2869f0413252c00b4095834e167c0a483b1039e01e40ee81ed0ef2020c3c18631078a1b2c12982210db2230404a88c5121e0b7c10481b3035a4cac0be820d062e27cc6e38d1f0e2613840dc85991012142c1828286841307740e781490762069c2cf80830f0618c41e286cb04a6088404a81ed118a243c16f86d9108a01e43bc8551265605ac1048997036e19a4307860d02561d3c53c4209834e24d43cb86d900f207740e781490762069c2cf80830f0618c41e286cb04a6088404a81ed118a243c16f87790dc21544995816b0dca1a0c4e288e311821dec42284fd0b321f0438e880905da1bac0c4802710464ce412681b70342196c104830b0e4a0cb430646eb8fc6069a2a8c1dd039e0ec42cf86310d96088416f88c103da05f42a8820d062e49b44f9894b1b8e1c4c0dc8d270bf90b7e0f687210ea605f418b89f2812b0f1436c807904a6069c041884b02921de40a182df0dd601c404a85510e6a1e5e3f281b88aa3165c46088090ffe0bfc94d80170b0a160c2a8850b03724b9c2f6c5ed031102562cb88c1035a06d40278fd50e6a13542fe8809012a0bfc2c180168dd7050c460806f060a189437581b51faa1d462cc8df28dd7230452790d921fe26cc00b87e70eda1aa216fc14300f21b64460808302921de4390932b035a1bac16f80708dd71b6403c80830e421de499581ad1182094c0d3863103ba1dec2cf8845039e165c411925307560c2c1fc80cd0652256c355897f123e196c3cb46e180f2230404181dd03da1de43d484330e424cac40087ff02d60c142cb860500e2050c46246d984a608841e286cb034e18c40ee877b039e07b40f586d924a51b2628c90a484a7094c0db46978e6e230418381ad1a724362129c083078a1b2c0d381dd0ef621140e780790cd21a5c364817d0d6e494c334859f03da0c2c32a85d721e607ac12981888d931b2c33481a70c62167c42281cf1046068418585d703120cb4306874f21e610a45db8314865b069c31887810f06167c4228779139a265c4dc895f1ef2252452486bf21ae08f4428832c8d2f069c31880830b3e077442281cf0e921d2c411860d034231844e6442b8bfa0b721e2c08b02910b762e981b8841f175c0c44149834e073c03c81dd03da1de4865870504f2083c21583570386052408382dd0b3e05f435b891f12aa256c4ab83c50d2e0c1c411884d03420c9c5a68bb703111a5e0d381070b3e088446b871303721664a1d91f526720aba1e2c7ad0f5e1d2c370920282931b2c21581c306ae083c13c87052196073c03c81dd0ef21b24375872126560f1435e86bf0e921d443bc8721265605ac3c087830d86069c0f68697029213b44be8851109e26e44af832d047a494a196c7210d86069c2e084bf0dc6494c0ed832c8d2f1b0c24cca49005e494a1e2c16b087e07b440b894912b2292c0a4874d0931052621f83c5077a0524428869711891bae3648705039e1b2c21f81dd041e09e4865807902fa10cc35b8499a1e6196c46081a7036e174c157849903711b2639881a68cbf1d4c110454386b2062225dc4bb1fcd10ae1078079118209e438290cb034e073c0ee8779103e058c1cf85430856041c32486cb10d20f64398881712b20ef472d874d023e43cc32d86208857150c2cf842a8a8710a421f8c9f0d9510ae4a48a4b102e25643bf877d109611dc34581ed0ef210ac1e283bd0292049c1ec846d091e295445085430d2e1b2a2a1c8c110d2392c182884d064e478a215c81712e2245c4fb884b08ee) (ReplayFast.packedGroup 6 0x23142c180cd2282142a134c629034e1b2c41f855f0b3e252441181c30d9607ac8ff824b107e0684184907706220c3c1c8914b147e19bc21b8a050136015428f87668457070c12586cb0b22024c31481eb0ef2069c1cb81b70ba606e439a8ed104d208ac14342698c52094c6a4927f0852452c115c8230611062e51e8a4b0f7905a603c804b0b22024c03380190ef2041c45685070f920d5c91687ff0e6e01ac177404b8096006403c826902d2141c8fa87c306ae08ac8b4416983ba01e400c806703d6012c32d8169034e06dc2ce86290d9617ec0ca80cf1c96207c0b1839f051e062c382830d0342287415740cf83ba21140d3806703d6006406781c282d318a40b4426980f2012c34886930cb618a403381eb003209a40b4c1070c92094c0b486ca84d307740be86b7034e06dc2ce865b00ce07ac0f68779108a085c36585fb0866023c94d88050ffe174c0dc87350e820d5c0b180a3051e1df43bf818b0e0a10bc36e8e62842f069c00c80790ef2141c8fa83570f9610aa025c01900f2012c36588ad08cd063675d828480d701bc03586248097012c40f81c300b21b0c0db81a70c52019c0f5801900f20774067864704a6063483b9252831b006403381eb03ba01640e180cf02d219c4339886b0b3a28f451b89b9031a1c141cb8749108e208c0d0418d8b3a07b43bc8355208604ec00b82c104f6141437488c5057210240d080cd0b82174c25f818d037105a60e1889110d647f43828355208604ec00b827b05f21ba41ec83910f5210cc11582ea819f22442ce81ed0cd247f43828355019e0f641fa88c501ca29244cb89830c1d039616a8216819f19a4448828715221ddc51b404b834e06dc2ce862900ce07ac00c807903ba07b41ab8163073e141c3248e4b0efa1dfc36588450cd20a3c0c58705085e1b74186831b0632292443d874d0f661ec430889cd13a626e44ac80cf0782012c0b440cf8b3a0f7c1ee84970bb214a448185c101ca033a0c5c1dd108a1dfc3be806703d600640f683550816208482183cf0342047c13f827b06220c3c8118017139a04f40c589b912be129c1a5823d06a621e4134428f908a25244e6860f0c1a047c3a590f3085210bc8218704850f19a4448858680cf019c0d3425ba5e64bba129c6470c9601c20ebc5130b0644220d4c6d700a246dc87f40f9835a1f1a033c1b700ce01e415788c1036a33dc16e406780f200640ee81ed0ef2019c1ab8163073e141c3be877f0d9620fc41081a7034206dc2ce814907b21014382830d25a2205c4a4895712b203e40d4801716123cec0c4835301961a120d4c83f0cb6157c33b83c3054a0eec3974149918221a472586950d220784182858525de128207cc8210342069c22982ff0d1e062406588c107b2101467587050b2e05249aa868480cf207c0338735021d02fe2e981a6812b23cc7ea406780f2230400c81dd0ef202540be80e125de019c3d487ab0d1a1b2c17f86da80cf00643bc80791182038497781dd038602540be86b7017e005c17f868f1012166412c86910d3206e40d0806723e21c14110802f13e610540db40e18b2216143ff40bf91820244047867f253617f43138fd4812b4cac58482ae80cf01e446080190ef2112c763835700ce02fc07092bd079e04d407c8071060a09ec4d980170b0a025207cc44b017e0f3c07088c10b2e094c00b86770d4502fe045844b24da03e41eb90cd0b2e23041a583510922124c0a481d70d5101ce460807280cf1de4763801906ae01e405f808b1182019c0d48737060e153c87f414985fe0b9c4024067a4da23040c481b700ce0bfc0a48d3880cf49b42cb808b1182096c35481ad092a019a12dd26d089623040eb84911a662b340c987212655075e2cb8d39100a1db439087da81f349b42cb840108962304129828f03ae0b5c1a8849301f2064c354425385fe0b8c40240bf80f200643bc8ec706ae112c0c492bd079e02fc18282ff051e3a2442f40bf8896230425081b3035a007405f41498e6a1f6205fc44b118212840d681b300ce02fc40087350fb902fe049919305c60d441e98141017d019e46089b3002e15e412d401980ce208c00c40ab8c8e192c91f80aa812b15fc30f4033837e005a00cc01900f205240198067103e070c46081070d961b840e781dd0ef206841858287012a191c325926d00e20c1405587070e421cdc0be8221041a1f5464d40ab91823b44404845b272102560e781a10066041c365801900f2052403381dd107e069c3bc8095085202ac129818922e625844fb82ad05be4cac0be86b70e62036216fc7370cbd0ab6460867923b9094e46081b5037e094c00b867901c21aa42cb926c84a706d446082ff2052293a0dfc5910cee1aa2055c033020e1b2c0e78095088e111421481a1003201e40a48067103e070c46081dd03da1de41ec83f9118a14142af80ab036a252c00b80e182760f42055c8c10156005c34b81ad03aa127a055c10705fe12740ea90f70fa502563bc8079029200640338033103e070c14381cf03420c2c08386cb0dc207743c1883f034e07b404a825307b221441fc8e0b12de231452588e1010e3de419e80df0156062465f80e1037e14b2055c8c1020e1b2c0e781dd036a067c11087cd0ea64cac09d867901550a1e0d088c1039e0eac1ac8737060e0624768845b176d094e18588c1103e))) (q (q (ReplayFast.packedGroup 6 0x2b48478a4919fa442c3418903001214cc1889252801316740de8009061e043431890e0815b1c1436581c30f021e0c0f684370872190c2828a37118a339405690d7037a0432005c1ed02fa01640e187830f0206dc36581f30b3a1adc68f820b040e074c0c5833102d210e400581d883a71b2c0f6805903861e0c3c081f31a3e081c2ce867103a63cac05981d902d107ce4fb8087149a42f40c541d98d9610e421b859d03861e0c02c86b703da02b446288f70a0a14b41f890bd0ce2146c52485870b7223f2056c6cb0872070c02c864107ea442c1438391147e19c4502861f01364e02005c59d0f021e0c00580b3015a074c0c585051372267c46284cb0c8217020e9d0bd0ce21bca0b4c7810f06423c8238a4b149229444dc808719fa237c68f910b047e090410388c5218611f447b8853015a000600085c082c306dc0be86b703da0f842178df514962924528808719fa237c0d3833122160c6c18c88c50a5a37f42738d1f047e090423e40538d96070c0f581a700a605843824053836e07ac41183090266188409d861f02d20434298835500a505a610d81f303b20f3403b41618d8605820afc079008e057a0b0c4991be9057e0db8d7b017d04ce3188286821b036c31040cf808e019c03c877906ae22d443480cf0126069c086858501461e5a086c591116a1a8a067c357104201bc3bc807900ce0d5c45a804710d2033c00c85070fb60434051c599100a1ffc15a874101450436037801900f20d5c28380cf0fb6005c36584330ef2011c45a81dd02c621a40be806703720da4385810d02be04cc2cb841d0ffe117c12f82550691057e3bc807900de0d5c02388b510d2058c0be81b90e16006428380cf0fb61b2c21981dd100a165c099d2690265033e037801900f20d5c28386cb08661de402388b510d2058c0be806703ba03dc1b4810d1042087c3bc80f7037222d406785070d9621a40999269081a0d542cb8349071a40e2099c1a1034e20fc35b8705061a4b1c0db410d916a058c0be81eb0442057c058926908361c146b081a081ef22d42cc92b7021a169c40282e701ed043645a8599256e0bf416c80f78b3222d44108351069208bc08686ac819f1c34385822103720bf42d3406f80ce05841ab80cf03a607dc11087211046068411882b300de1de403c801902d2023c07b809103b6089c0e1804704ca12ec09986e90c3e069c38286311fea222c0ff824a8267023c39081c303d647d4099868c84cb05841ab80cf0e421de403c801900ce05a404780f7044e070c0f582651e3d074e067877900f20064033816106ae1c840b4808f01ee089c0e181eb03a609963e1813384961f0c36587a901221b0c92986e9026505a63e390c923ce005c2c892191005033e0b083570e42019c00c87790dc6033c132806f02d1033e0b083570ef2070c03388230612068439086e3003207ac03c8091147209a49678f1f05ea1b2c12584ab019e200c38282ed085e00bc4c7847c84d3058403387c304961b2c3d4877906ae1c8437180911472208c0d081c303d6033c099c705005e04ca067c09102c2069c11381c3008e0a7c30f80cf036d089e0b083570e42070c0238067003201e43bc81a7044e208c371841f09f2022c36582650122023c22f826904fe37542b781b7019e04ea13fc4ab0df615ac1a842698e42432478f927f0956200a132c7210f8e3c7c8f38d810b6d089e0b0835700320ae411387c703a743248b4882303a5089e00c806702c20d5c15c808f01ee208c11340cf8c62033a113c091083e109c1aa92d482d31c843e390c91e3e479c6c093ab09ea39120b2c0170f8e3f6a0b0c1a70e62011c3bc8079116a21a400c86e500ce07740b0840b0572106415a8705103e06840b1839f02ca088412785a70e56098c132838d00a1059678881ea82c31de40238079116a019c434804b03ba00641ec884b02d216642cb81b900e249a420d816102ca1c140d0830d044e09a411082311ff6495a134c2851cba108c86442278b3206e4134827f069a089c142c38d1fa909fe1a281170bd909a61a8834b0446089e960822e82d31de40238079116a00640b4880510121f1c37b81850d5206548c341698ef201e403388b5008e21a4025816905fa46e400b41698ef201e403388b523421ca43cb404b812616443e288050ffe0ad439580a2808f01e43bc804b008e22d40d381690ac61e5a0b4c079008e19240d386511c9607740b486cb009618a403381eb02fa10cc3ca86b70b3e0a4c45a884b107e16442af81ed0ef20a3c13d8705103e49a4410925703421df4188830f044e21ec214843708720f4402a809b023e147c64c8a072045089e35b859f052607b45258a491372265c134860d0556147c402823d0b06170417d84bf06be089c110427b8b3e20fc217887b1492265c12e86dc84d3167c0f689970dba408c382811f07a9011e03c804b0b22019c00c877906ae08ac02340bf817e06e2115c09301221f14390926b1e3e356440184f501460acc6b986e2808f01e4033804b02d20d5c365843304561a8408781dd02fa1adc0b486cb0866070c3c0878300ce092c1ab8079009616442af862903d6006434581ed0e6a069c1cb818b137209a441181a106120e448a5842908721a1c0238437220611741074047907e157c04981eb03da1de4110804724fe440c28288030b3a) (ReplayFast.packedGroup 6 0x29c400824d0589029e383872b190e088200ec83f10d61d1c004875d0ebe147428f826d04920f541e7811f02820074214860f014e0cec33781c70596015210bce4b0f4a22d4328926902fa043c39485990ac6202415586e88427392c3d28293034e192431488b50dca1adc3d58019021e16646a48221042e084c40f821b02c5084e0f582930425086e38687ab0d6e20fc3a3800903da0ec441081a1061e0c442c489e513e232cc4868dcf0eba4b7413b84ad0cc1085e0878e4b0f4a22d42cc8d4904421adc32481a70b3e20fc3a38009123e279440f882102c616240d042158e163312109c1ed0e0a082e3ca827a803305f400c881f0372058c3d587470012069c0edd1d1036d05de0dc81630e1620fc3d586b71f4e06da00cc17d02ee06243a3800903b600643cd862f036608b200cc099044222d420988691d8e207c00c81a107b21c14863816283b705f40bb8099009e08842cc88b5107e1eac435874700121adc0f686491c964b340f08653034e0c143d2929b0b3e202440f870702c6082c3ed82c105d20b8c15f81db198e279467289f11966247c6e78fbb0eba4b7421e84ad076e421c382420b82c6069c2cf883f0f561d1c00486b703da157c2c1850d097e166c5728ff7094e05044f28ce513e232cc4868e111f764b740e783b714661c120bbc8b5107e1eac35b820b19d6067c1108177037249d42cc8e4b04260c143d28da882ef22d435b883f041633ac0cf8221034e06d43d58713042621a4356879d0fea16440b18821191a05dc0d04213834e06d432485f30b3e0e241ca81cf13860682105c1b50ca240a2103c92d077e2e9a0fbc5350c3d055e2c88e7719820a2c0ab84030afa411435441f3804239dc660806d0a7107be3238253081e0c143c980dd0949050e3188c8081b704d40ec8e7701b501fe03c8143075a0eac03f86d7021d076629b876e812f025c5db41d3805e47da0dec28327fe116c30d8aec835f179c805853282f319e430f40ed8a6a195c0764169a0f645943b785350a6e14bc22d801702bf49b404440fb8ede13242978070816f22e4324886880ff0eb41d5807f01f60d4c05b815e81f70eb41d5807f06a602dc183924900c223040de8bb7036a40a491186ad00e206542c887ef0d1234ac13180fb2485057e1838f39009a1d046bc82bb04d501fe03f8a9f0a860682074c0eb01d201520adc9a70962173a05bc0b7028701fc1ad90ae816f057c361807f07560eb41a981a106160d640c481d3099a0c1c3ce8d430f3e1e3402c81c3035e05a41d780b711160a440cf806102f21de43ce81c303a613341a983ad07561b0c0af81a100fe0c2c1ac8d430f3e1e3402c8307031206bc0b483af016e0a44445819f07b2076442d8d0308b61c140178a4912d2018493a815b02861cdc0f6823510f62ad43d484330f621ecc0f784db0c6207cc670897d12923de435f81f70e023fe409f41f79a06080c695834302d6015407481b683e71ecc13882750eae33e4318863f08da243c4958fcb042a0d0a0ecc79d038606840af83ad075601fc1ac81891a8606bc1a986c30616074c266879f0f1a01641838169075e02dc4458d0308b61c140178a49052228f451b897919c2076443d8757129207be39884da83b306841d6807f06b206241d5888b033e01840bcc65b244502de0a1818903da1de411a81d908b61c1401783e722da05cc7f98a4925ae28f40bc827104ea09cc7058d1912be1414294875711fe24844a481ef0b5e02dc39641d9835e0c1c3bc849b176e0f641d492d683a71e741d6815f064e0eac1a983070f3e22bc65b41bd86020af418e4161809a1cec2c68ec51dba3a720afc77900fe0eac1d68353060e1cdc3ce8d430f3e057c0b081bd034207d41ac8457031106f61d583ad060e01fc1a98a9f06b6115c5bc4161899a01641d583ad060e01fc345829102c22a7c1ad8b83075a06bc266807f06a62dd40de8a4919fa260426d41bd9a5e35bc2148b6d24da126a0b4c429087e126c936870482c306dc2e881a682bf42bc45787c906b6201c2c883ec81db094c059c535015b19dc30f407f80fe19d204bc8c119d6105c202879b259a165ca0192b7234a186203fc07f1886073a03fc1cf153e0eac1d686c7267228ac430809680df04d409f405386e21232023c1b5055d00ae324861e80330dd41b781eb08260682005c07f0d6e15b42b48dcf1a3e1d9c82081c707c210bc1098375047e11f2004c1a700ce033c40f80090d96092c0054009801206dc03c88ad042d002e0db80790032019c03780cf103e070c004865b03ba1e043c180590d8605f40f581ed086607cc5048a4919fa174c8858683001627140dc82210e3e373c2708a2b055d002e0db817d0ba606e439a85990d8607ac19a81ed02c200ac27085d7001500ae11a8a091496174c0dc81eb149233f4885895f0b3a3cac3c087830d860cd40f68513009e03f400584e7104606841848231061e08f4188802b065d002e5048a4919fa442c4628907149626fc2e9859d1e56173c0b480b3087203b2004c06f03ba01e400c8067008e033c40f81eb066a057c44588ad0d9610cc02981a704421b2c0db81c30f021e0c02c817d0d6e07b40f98009082a06e2004c05903861b2c11081610e0a06dc3c087830d8605f435b81ed09fa166439a800b09c2139c274850b031612fc26889b90662)) (q (ReplayFast.packedGroup 6 0x2946eb8a270efe1df4691895d101a1b44261823d005901de45a872b2192088c87b87c70e060d4403b818523ca410c72586a681b30364072c35304823b9c94580f508c5036644a88410baa2a0c5fc8bfd16ea3df406c8b5905961c5c0f48a27144a348c4ae880d19ca1b44849861310ea346413f40d9a192088c3e3845f01b100de025882107621a2c4258bed17d22eec5b9949d016210dc21488950d6229fc4208be30b4a19a40778b570e2e02946eb8681144e28943bf877d1b8a1d2c3d8899719ca03943008123006d03be86482230f8e03668e982ae816322545f48be31e5e292c46c9145057e2d5a025c821116a192415c87c7219201a4434840b24d2012c7ff8597016241bc0b282ef0df2140c14a852b0ab901a615c86490f36219409a8893050a1882015c02b0d960c54034881f039e20840d0830b00fe1e3c3a381a703d622d40b180a702fa1abc0e4870504d60f6c1da82210416167c4a488172596007c06c873f12fa292c677821105a60ef40bb8e29025203bc80989431215082e38281cf10420684185878f066225f41de82b104da080e33c86448393058c357882103420c2c3c788b5049a21042cf8949102e292c4b88c7f044206dc0bbc8410cd2174c43d81b90f5216643a087fe814f058c41081a10f1e069c0f588b50f76081c3b8870504d609b489683db077a1c1c394872b12fa0d7c522822080d3207c01581dd034e1b2c1cf806902fa10cc05381b704f220fc00e88b50b3a084c1058176814f00ac0be81b70056073c3658163034e20840d091bb04420c2c41f83150b3a05dc8798669057901a60158163073e1b2c0ee8315034e07ac37280a7036e09e4382883f039e16744cc891f102e25544b4895b12b2255c1018821034201fc1ed8db322d63dcc53493d3077a07247e5827300d2244a101c59d04f21c1441f81ed0cd2084c12e87b10f661b7c138875908d200dc3198127095d029e01586cb039e0c540d381eb104201fc0db882103420c2c0b1839f03ba20fc004859d014e26644b4907904061bfc3d487c721e619a415c41fd912a1e3c45a8a251462339446f88750f521324725828e82371ea42fe898a81431074476402b903e07f4050882100fe1e3c45a8265055600ac9b78821144e257403f8e7b29023a2c5128ce512f609ac68c88770cb60ac41248f2f17c62e3c5fd859f02350ac63c788b50c9221a43f489d080574dbc050824d108200aa126c78f116a192412689a0805702843c78ffd116a208403f826505562894672802b08523ac4725886924d2093415880a30f5241b486b8f64856319d421a93b08557312441682af1d5a1c1c2cc804d03ae1ffa015c0a10f1e3ff445a887710ea196c3d484c91c9600ac4348f2f01462b12132c0a1104201fc3c787470dca1eec3b8826d040e3a2c155850104d60992155c8b5105a3ab415d870702f509965138a25146225ec6728c6b11be18ac68c949b1cf601fc155826504aa0b24752847d16d60f6c5c342ab974a33cc5b942078f761e3c45a907b0992392c43492690b2e437c39582b08143207c05081fd988e4dba050d36f1d5a166445a882100fe526c10382ab144a07f467286490582028426c42c19042526c103807f055607f475682bd21f64ed20fec84100fe2894672848903fa19a43368a8317c62e3c5fd859f086a046a15ec7410b3222d432482b924fa1a8c33b801705fa34ec40392690fa10aae1558622840f208475682bd04d63a2c73d82bf0582081c16585d522260b565f686b117d10b2e2d68bf885831ca42cc88b50c920a0449d80170cf210b4354933b0c410afe75682bb8e52166445a82af0576013451587c70a2a13c43ff87a309b9081e5138a2512f633941038ae8857b3ab43948599116a0a0449d8017053f22d415781ab1bee1ab4433829e85771ca42cc82af009a28ac0d5851509e2166c35642b98c920ace09d86790c410aae41682a58baa1214a6a429187960aba103cce5040e07f2147c86907b249a423e859714b10a2e420882d1c06289c5168a250cda19bc50c89f719ca0c3c6e3860312510a1e420866d0ace18320b7c16f09010a1633b801684ff130c3d9888881cb20fc23683c90cd2039213dc7b9002d09d633c801684d7210c89d42698d16440c3ad8fe922750996134836104c909a65c78b8710861fe2132c5d5174e425442190a880571924015852f0a6e49a4038810d026a462a001c0030a1102f651080bd1d55098e8ce87d70bb9097e18786b484ab020478a424d8a5e04fc06dc0db027646d2103d0cb0cd22ef45fe8ba71efa0f6c21788470c16081a124cb750cd221c2120c4fb06f20c820cbc45f032d08fe06f81ab022907f60fe921e815b14c4056422f86ba52bc0f5422784520b5a10fc5071869086e40a83b90c1d085e4228747001207b43ae87330ebd04060d3859f108a1d1c00481ed122e25248798a05139a110c3af81010c6611a2109c1cf0e4e1c12105c65b1af5071e217883f10f609ec524827114024b7200ec21302fa0074394810e803b069c00e85990f2d00763a3881f073e00743828e4b0f4a0a4c0d386490c5222d440487ff060a1ea40f581ed0415050641081a0803b084c0be8649034e167c72587a50ca6194431488b5107e21ac3a3800924d2207c4108163073e068410b807f039e0c2c4a48999139a280c4b4801d0f52) (ReplayFast.packedGroup 6 0x1e400e81b5020202c45c683890be6050693a8eac816302c40314101803a06d45b58b73071217ac2f9927516e1026604c81dc80c7167c0f487170d62018a04cc17d08661adc0804097903e007403c80991042025c75681b6812f05c400e8079013205040bc809702ee11440e08e7b1d5a058c03381dd0372069c10a817c812f00740188119012e50220bcc01d00f202640a0810702ef51343654171803a01e404c81410a0e4e82034c01d080a01a405b41318cf204c204bc01d116e025a0a0c141003a05c404c8eac82e3310c0a0c86b003a22dc0db81a7028201e42eb8189012f06d404b819e8283069c00e8031073e058c1c381410cb205f20a0c01d070e06dc2ce803103ba20fc0338307116e1b943d591d1003206e41d487411a7633ac6bf8429089643cc382830d028105960b181a706d25122096c12d16fd006600e801903b905360d684550945051e22d84a0826300740d686490c421864098879a825f06f429a8656825b0dcc5a2412983ee188409d8016815f007445c845b1d62421c72580ae82471d543ab85bd07c60ef2057c0af0a7d03be2cf8eb6815f0074202844f10d20f440978798814f19a45e8401d903e0072049c54b0a71007e331875e803b01e400e8507003a008c00e8821215e024c0e7830b020e069c2cf8163001207741cf8845003e05f410a891f037227942c48221055e02bc025c5990301007e410807f034e07ac00e90af020e148402584290e0a0f6c42281cf0616167c0f681b7003e1a142e285bb08b1024e00e8507003a008c04980a72196208473d9311003a42bca4e886b1d5a3af41578599133225a4057818125421754a3e40af99520072053c0bb0039028e44390331749024e00e804b1d5a066c122404b914a098c29040418d621dfc0f386ce803b007403c402d889a2a0a015c3151c15007601681eb0d96069c00e881f02c600ac025882103421c141ed830d085e09ac0be86af0f1e22d40db83310b3a25f45258041077a0884136817704060ac2025c02d003a1e3c0d388b51ffa012c43492690b2e06dc2e9829f025a06e2025c01d0f1e051a015c8210342207c0f587bb040e0bd4382842f061a029a00ec02d034e1b2c0f5802b024605f4219804b003a1c143ca80ee803b00ac01686cb0246012c0ee801d034e22d40db82af0ba606e42cc86a30d5a0a7c0d885fb0f36024c2c280a310d1012e2198009034e07ac057804b0e09048e01686cb03ba03de00e81a7116a06dc15785d30372166439486ad035606c43e3879b0ffd03be2cf81dd0d6e10bc41f800903da071c879887b0c660c6418d8a491402085a057c1dd08660074004882103420c340be86b7085e20fc0db83310b3a25f450190f327a61d7432d811f0a2e1182025c17d1096495c0d3804b03b606e2016d36f09f600ac01680af0bd604a42ea881f10421e3c45a8895029a00ac01680af0baa17ac09480f701de225413588210e8e289c5128a3112ba25ec67288df0c260444301826f0a5224fc0b294bb085e048a0b2c895049103be44a881f10421e3c45a80ef029b2dd4a4e82aa81df289c512897b19ca03ba07bc02d0f1e03dc0a3ce4b10ce0a0c36240f78f1e3ff445a80f6825b46d40514129805a207c410802b116a081c86a817b0e5227445b88bd71772069463a8b5482470c341ed90151b55044644a9493175e2df431e887505922622077c26b0f1e22d44e8842f1fd237d432d87a91fa219243108869023e1c8a057c81f10421d1c5dd8b73112a52745f480ef17d6221c384882d144e2894518895d12f6339446f811104d62e94217830d07b636ac25c8fe927a60a740574111977622544108b73293a207c5f480ef17d61c24416878f116a09347fe884103fa10a47588e4b01ef21a4934840d0b2e40e435681ab236a028c75640ef903e2fa44108b731776081c86a8c77174902be1de832903c602bc305814719a1036626185d90a6618ec3198667204500b69b7881f0059015e1bb80568163175449640a1848e0aba01bc2471d5900b627d88951042028401b80b1005a5274360402d806e0284410889501620a94050803710422254058859f00560cd44168a2519ca036407785d517fa2fec01690ef046a0a2a077cbf920ca435a06ccb752116435a058cbed17d22fac5b9922b17c61c24a4e86690d01028627d80a1104200dc44a80b101b204441578ead0baa28ac5fc8bfd174e2fec270842f0e12411a06cc6491042289c512897b19ca136432d90cb0c42274408f842f1bea4f4c84540b1912a432c5d28b73245610bc0a68c78814300ac756804b8c9222d4034886924d2165c15c86a30cee03dc00b40378056208427d804b006e1a2c05880a11dce0364a30842f01de2db2050c68b0246028406c412386a60904a4e81831e0103662cf8895219617545ba8f7d125a2e9c1ed84b90bde25244c78a4912fa262423f8df51a324f4c164814481632e9421780b0814310bca5d407797d22e945f18b570e2e37e2025c4fb104222d401b8649014201dc77390cb0d16225402589d1085e1b041ed814d073637d468c812d131211fc16481710baa1d6a03bc6490e56088c86487030f8e12ec0bc404b912a20845f48ba516e610bc1ed814d0e3631e45ab87a9219100de27d8821009600dc06c842901ca01dc360928901df4acc016c89510821ac43c5871703d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2d420b4c70f16a9019641680650b7e177c46a4041860e01cc460926d0fa6350c0d981bf008104c63c6813081270cac17786050a0a19b410c402182761dd401081f0810b1c843dd81cd0f1a05a43b78a5d010a1b8c62b809282e307ec0178ba481f702bca7287710ede03ec0ec82890a6a100c0b8433b945a28944fb8ce502fd0ce651b81c684f713241c74165856602bc059827a803b00740b2421b803a34a2091c01d0245007e00e801e8223007408840d9803a0362109c01d0435050e00e8142831b00740c641af803a084a035c01d035d006600c806a80170074005433780321392012c01900490cd600e86b286630064312432f8032137a196c01906d9017600c805c865700743034015803a0052119c01d04650c9e00e88d682ff00740bf4321803a0e8218ec0190fbd0c5e00e83a68603007476042fd803a37fa17dc019078d0bce00e84ea85e3007475242ef803a4532175c01906f50b9e00e843085c7007474342e1803a180a16fc01d0ff10b6600e86b885af00641cb42d3803a3b82168c01d1a010b2600c8cdc8583007431542bf803232da15ec01d14510aee00c84ee8573007496e42b1803a0cc2155c01913c50a8e00e8448853f0074533429d80320b8214cc01d1c050a5600c945c84970064125428f803a470a145c01d22150a1600e8a7884ff00748544273803a42f2138c01d206d09ae00e902284cf0074632426580324152131c01d1ef1096e00e8d1884af00744aa424d803a2522120c01d102d08f600e891e846b00744cc422d803a383a10fc01d1ab5086600e8872842f007443a4215803a1d92108c01d0c19082e00c8c32840f007443d4205803a21da101c0191739070e00c81c283ff00645e541fd80322d220fdc01917e107de00c8c2c83d3006421241e5803a0ef20f1c019084d078600c87a683b7007442a41d5803a1d7a0e8c01d0eb9072600e8856838f007442d41c580322ed20dec01d14124c4c524904129cd06963c3826680b7007467e865d195a151c4468a251462339446f90bd0ff2180c2948505133a24643c4805b1622178c0d141038432040c961419b836a0e745db803f22ea47d42c8920a830b00743c3885705461b3a0c1c01d0e1233345128ce5145a27dc513888d03060fac7c84183803a33f444683e90e121abc2188f510dea15cc8604131918246d43ff88010b2204c2046c01d199a2894672888d011a11b41fa8f9082f722b40ff406f821601ba0bcc019271105de395877901061eec90741718112005a068c05b03ca0bc452f832f09060c440d1919901a105262148e90828f1eec2cc87291ad905060aa86cf04720a8c2b2413185fe005a08cc5990e521ffa08ac01d13f5040600e825681ff00649cd40f78f521dba06ed275055d036e1868790819b18fc5cb40b7803a0fe432080cd145102c66e78dc7211e0b442da40af826a3acc06d404980320122051c5b90d99025e00c93a480d322b43e180230e52166414b88070ffe47d415b8d930d45018e00c81c480b30e340c140418806051a019c8c1060e0e1c0a68462806304ec156904304a5007602c8019903e208400c801d006201e4020878f023222e404b8032808300743c78ec7015e392c3df8fa0806700cc9668e4b060a037425284a126f6010423a81d518de4ce47564041803a22e40a4825a80671e3c00e88b910d223d42cb90290d4606b42d884950eda005a00cc01d00f222e404b8041044206840d38163073e02c4083864902621b2c00c806300fe0dbc051818919d621940da859728da00ca031c07900d21c1432480970442077400e873100c502c60ee8009034e068403c859f108a02c436580f7003102c604b822100f2007428381c1039e03fc0be406383d20c3442389e512b63d5c55481b924ea0622020c0790082018a051c649003a22e405b862f0f3606cc0df92ef0942119417f827480c7192400e8141055d011e02386ac8083025c9c694ad008242bc058934306161c5c04b805300f2007442286b100c62fcc53f845103823af45f18f0517d6028c40b820d03a2235c4b489f322ae1bc43d781fa8163025c857805300f20404058821f1731040600e8bf315aa2e32058c84500f217bc2ea8101016202ec60141019662141c5a54041803a01e445c809710d601045ab85eb16aa16642f78b2d036a49d40b892cd0ca6392c0f0879b060a386c3ed92b709410106020938c81bf116c00b81ad093d0106080833500fe210402083b1240e03bc9a1830b03d21c5c00e847710961ac40318a7f190e247c3be895b07f9010603c801d02020abc0da8335108239ec0208bed1762167c21f84c1267208b40b8865b0f524c448794041866a39ec03c801d055e06d407e871700fe210404b84770d62481c0f4806314fe2e944098beb02e2027c5e7817702f224d44b4917f1e5a081406f837d022a253c0618d4712c227ac02086d109fe3eaa0bcc1e90d62348c4ae80410da238a419584c507ca236c14c41779332247c4b4895b1e5a42841954171803a06d445c92750b321ca41168e4b0c5e3efa080c079012e007415781b502022d3c5ab83890be649d46b5410180f2007415781b502022e545f483890be649d41a3410180f2007415788b90202101414683890749040603c801d055e06d40808b99071217cc93a84c0820301e41578841012e02c402981008163) (ReplayFast.packedGroup 6 0xc34a5a8beb178a524c0888631066a37d43ab8576805300bc524830d1f0a09bc26b89c70bf218c453282bd147a2904014803080734dbc903801b00f252f4024888d1d5a0f9c18681ad118216648bc86ab0c520abc32d8193057a0044061828d0712045a00dc01b00721c12035c24b03d6016e2178f2f036d00e603180790016068408781c307ce0c340be86cb0d161cd40d38631019604c40ee80090866026435b860880373ab4024920726de01e403187350b32006c314800b0d16223401c94bd0042016a01cc88d0e6a230409882af2672196c2fd934301c216143bc88631c3a28dc6728a0900ea067401c8bae806300bc524888d1f0a00c42844021911a03f42f78020806326ac48483e7061a27742fc80b9066a1aec035401b801601e400d8f0125fe05e44468e97005e16fc5138a49199a00c4032d3b11fd21c3c05340319faa230404a85910bf6400200dd2070062092c03c800b26de0abc07e80630e6a1664345805b0036071202dc063065652f4a5a84fb131e01ec21790c30f1a46d4840403181ba01e2010c02f131e0c345dd8a7f167210bc081401b861a1cd42cc81f703fe0a540fd83db0b3e006c4c4847f05da0664352865b1e56082c3c691b50d19006e4c8898d11b20934672882d0dce37d2005c07900c6002c3908081038607b40d086cb00ca00c4076806f036e07ac0c486790036073c02d802080cb0204031807900160684055810f03861c14017898f0d961c842cc81b7034e025c31482530bae062403281eb05ae10bc86187a905da1e8204bc1a70cf21b2c0e1809703121444a4b81ea815702040d08063001601e40558081021d02ae3e381c30e0a00bc524898f12d20f9c36587210dca1b0c0db929d039e10fca548f2d22fe06240758065049607ac160833704b629f412a40978b32070c0178a49131e1b2c032824b03d610bc7f492c30cb63e62040c063001601e404080ed055d01be07687210f8e025c037864b04a6350c09a8145002d01be04b87c700de1c8433b810a812f1f1c01887210b32025c12987a105f20c0c93f82810bd1025e2cc80ab009e042404b40ab8156492c33b80ad043a0432076c0310e4203b433c813b02520acc21d864b1ff24f846a186e3055638643a24129835604ec33c80910e4216642a986390d4a350c32382532086117c09485750a7610ea076c7210f8e03b409a801700de192c1298d43028b0be4400869d100501be3e38721002e042c03787211a860894346413580621c842c886770216192c1298d430f4208ac094c2b50589042e085861e81db16642a980978502025a058ca2b09e602ae87b8016806302ac22780308157230439087c7015606cc05840ab91821c843e380ab0163350c3ff88010b2e48fa055c8c10c96100c0df820881372304039926d033d025e39085e90b910206177936e80f752f4017898f149213ec9a1842f131211fc6fa87b304b60bb40a287a9221a05ca032c59911824ce493a86790c96094c3e384bc80832304390912d0399002e03c806300f60ec400581c303da0684365817d034e010412581eb036e167432a81cf00b6077400484330d6e099c51e8a3f146e0ac45028ce5061e0ae416f8273042e026c136842905260f3c1eb813503c5016e3c680af01da3ff41aa80172086094c15940418016069c03d8079036e0a2416e402d86160cfa005d36f240e01e403180410496016ca6b80490d16019427d800b02d20abc0408eac80170fc45138a2d144a28c446c8cfd140227dc67288df005a0a7c133866b05c204543b4854726861eac7e38a090bee1a0c462818b0952134c388892f127a254c48e800b03460b1a032c68b14fe2eec5f18bed00ca015c1578b5727c602062cc8735009628ac02686770b0635dc31c87cf00e101961f88a27145a28945188cfd12ba27dc67288df04ce19ac7e3827305c20b7c2a380810aca254c0a9814f06520b1c18783110e2202c202dd4d700f2018c03d80410496012475686c30e8e1e34076805b1ffa02bc04b81690156019202dc68b17762f8c02d8057055e4f8c0258b5680cb03b400b867900c902ae0b480ab025105a666685d50e222d62094c8d9005a13ec3b4827c81571ee400b8679035603d40cb409781da012c1574065944e33f47f0866b0c5204a202dc05b144d0106a6b806300f201ec055804108ee0ec407d82f7012e0ec423b888d00ca28b451289f719ca05a40bf8f8882d305a463442f780f601e4144c2af025f230499c81b524ea19dc33c825305ee005a07dc1fb16ae2fb4388833b199902ae3c680ed08b603ec8da82b30c8e04bc129404180e61cdc020926d0c96350c055407b80fa01e4345806305de06840be81a70e0a032c03d8796829b230439b8307029a04c2065c1c3005e29244c783e7061a07b412581eb016e19342178df5022a11fc12d87b7088101ee0e183e7061a05f414481b703ba019c2ce86b705621a1451e80cb038e01ec0c442ef9d5a01e403185990e6a0bbc125834301ff03fc0fd4343a40e52d403194bd005e263c52482af09f610bc7f48df508fa196c3d482ed0c724aaa177c2ef00910a2646087350b321e340988751035a19e4182828885df018c44682ef240e0cae01794bc85df23042cc8a49055e4ce493a865b0c96094c10c8d430f52407a144c2530d5107c6894908f0ee507665d08baf00ae)) (q (ReplayFast.packedGroup 6 0x240ee90af01b6041c0be86b7036e169411e8015946e005200dc00b1886006c00080631d5a00b63e188ad048a166406082972459006e02482af1d5a000462180bb188616640168001115a002c8578023020e006c0c0867d19d100b6621800b000242bc011810700c6022c00d80391d59006e16d94b509f6006c51381d9061a4d0ca6b86b700ae0cd45ab401b99fa2994037400b800242bc031800b005e06dc0e780790382041c2d2802303ba036c0be8a1912d2006c0c485e1005a06e40908220803705f401181dd020e009c0dc861704421cdc00d402f98860004014c2af1d5a009e0da88af0b3249d499c918900c219f48fa91752121006e1838bb7073a115c8ba400b8002006c0db81a70bae0624005807880370004008cad51885002e2bd8389036a00fc8fa400180fa000402c800b0022070c0d081eb034e06dc18a8ac88023000412580590036002c03c80ff055e1b9403186c3002218c427d8ead051a175421a831d16ea0bec11680c30162013411f401181de2dcc5f18bbb14fe2e34014830b0cd203c401a843512be087c0e58f331fad000603e82af0022016400580ef00361b9403c80630d86026c042802f0342069c0db81cf00ce08840ee85d303860c2c0db8669008218c40f680fd08ee06e499c8001126a25a44de8a49004e1af435f805b040e0cf410d87b301d1016e35f86bd036e19a40e1842910da111c222805b0abe14742fd8211031e273c4ab8a0514821d840e3826d25c9016e074815b0a11009e0e1863103da093412b89cd147a26ec12e8211038e147c1fc83f70952017c24b895313fa268c471871d0996009c2e084c71f550006318830b136e33f44cb8233046a071c12e821107f20fdc0dd80010a31010631883ef02861d546ef402f809222340da88c101de3ab4146934321ca4ce4314865b008217545418b75061600bc05b89691492086404988c507de1d540a1404181de2dcc5f1830b005e292486b87a902321de41f78755051d00be67e8997046a38743a782108023016400582af01fa00bc1258e8b00fa00440e181a103d6069c56481b6802303fc73d80110cd219bc33684fb051a2a0c5d38b7517c6017415081d3018e23842a4402f80c601e400d804100b2002c03e80751cf603bc99c92750cb618a402d81c303da068438281a7039e019c0ee83e7005e10fc0e385411492116451b8263040e1afc4bc897f0245016e0248011911a0a3402d85d5174e00445ba405b96e600445d24059855e0164035801b00c601e402d80759d5a043a02dc72100b616641a78553000a03d422f846f0279016e6988c55071a369c72e4059855e01ac125807d0016016403a8ead03d6016c382405981fa01ac03e801b001601e4031859900b20d3c03a89d10496018c00d8721001601e43458249009252d403d81eb034e06dc2178ac880eb292467e806f009218c4130406f82e22dca035c07900c6006c1578065918206d41c4923100ca02442ca40658e421f1c00b86ff1e3e164411484f50ffe4c9c6a180d3022d008683690d709da2e9a00dc00b00c600840e181a10d96006c12581eb061201943c681b70cd216940d3863102662eac3d48a370ede25fc28b821080cb05f40f681c303ba002421986b704ce28fc51b8a0519ca0ae421e81d10c26282484782cd0a3e17fc284825f0c11006e010801b001601e403181b7034e0b7400fc2af0e6a16640db85a5118205f436581a124ea4ce40da809b00ca113c0c7806b03ba0024219929b0d6e1ffc030801e80d7113c39a878d29ca027437184d509a2057a032d33924ea1cd42cc81b70b4a1b2c33488c102fa04c42fd81dd001210cc07085810d6e350c030850b02ba12fc0328a49040e10a400fc55707a60e2413681cf0616007a032c1c3034e18c44db8cfd0746170419181c68063387c10c40219d5a0084005807900c6481c125936f0092535c27d868b00ca00c45d58cff02d100c65f185e3006101960778065175628f415785d511c200e454180a9171d01960778a7f0caa2e3415780398e6a16640258a2b009a0e342c18d77101601c40d8816080632eec53f8b5707e21c4402b82d1144e2894518863512ba339446f82e10c2603440464029977629fc3b48b8c80434dbc756804900f2018c00d800b0042535c03c844f00c61a5c0d6888d0e6a23041d8802902d2289c67e8a6524420f643bc84a10bfa0c1494d8e7d011207e426886e28053230423b8be301f62d5c334878d0e2217f43d482988043535c39a8131111a13f4460847707620084318802902d2289c5168a2519fa27dc67292210ef2046c86b8bfd02fe2d62014c8c100e61b5c183886324da1de46a187a90292359a010c4770762122c07d401b801600840e181a10d961c140178a4900d60084365801b001601e408781ad11821c140e181a1005e25a4186817d0122069c0db85d7031249d499c804b0032064c0ca82211e62073c1c48117093e059c0f44021a6de03fca5e80390496002c03c80630d8652d40108a6b16fa2dbc217802916e21c3c6668137144e289451882a30c6a33f467288df03e22a8a014c42f00c6166439a8b730c6229948ff8a430f52484c46f878d210211f2010d4bd0072092c00d816b001601e40178a271492333401080650b7d00860178a49296a1a2c27e8021006200a43348fe909f500c60178a49131e) (ReplayFast.packedGroup 6 0x5dc03286d710c60f64207855b0f521f1c0e480210559022e00088c1060e1cac5db8251081e165c2aa91490f8e0654a754089800203548f6811680433594010406784060d9c0fe4039801600e41a980370cb201fa01cc039055d010e000805b00ce024422a857124a2010c26784f120e100e601b80071d5900de01c803700160216146836109f500de01c800b006e01fa040c65b0c7101fe93085d500fb13ec1bb8b56806f0abc0008037188501d68da8eb3100900e60248001001600e402382af1d5a01d4621803926de49d43148015036a230467b865b00160d4c077888d00fe38741f794bd147a28dc28b8ce512fe08142148213093e155c126807d262101fe31488c106a606d43bc82eb00ee153403e849f08aa46d43b7407d87b203dc2c340778002103c928833125de035c8d78a47066501d60008039001601d4023c0471dad005e00082ff060a018c12980171f8a53aa03ac00b06a6310c039c2af00d7000412c88c1036a48c403186a90c8e094c20783050191018e33b827480af0004207876b0b8e500c1748c9480730abc00080451d59002e00580fe805b18dc02b4017800223041ca80c9036a0bfc18281bf093e005c0c88679022653ac06b93b680173ab4000800b0e52310c2cc803900c6008c3e188ad048a00b414b8119100e164c8fa86db056e11ac0c38d930d4d018e000803900c601d403587791046092c27d828d297a01cc89a8a3d11c223646e585c5059501ce12584fb297a44d48e5807280d70abc0058c43007201d40a380631d16092c2cc8729002a020c0358e8b0496020c27d828d00ee52f431481371db612cc1768ddb1acd01ae035887d05fa28f451b84b311b2339479782ca80ef002c27d828d00ee1a940d587c710060bb476d94bc80ef19e43e3880305da3b6c4e840759886002c394807500ee0abc03dc0010b32208c1cc804d13f214542ac81e080ef000403a8c4305223aca03acc4300160abc037c0010b321ca41cc804d145647bc09c84f100de035447d4073947a309c46c85a880df1f1c94a801680c7018c157406b859218c403b8bf280c70004005803900c6092c62185990e520e0c002867b011e06ac50e80f5085211c408b86a501aa18a427885531c321bf404187a905fa359c25940638002088c1c0847880730004031803880cf1ca43e3932b1cca099417f830500e2005c2ac858a80cb000443180f90b8d018e005805d800e0aba02dc0010e520dfc33d8e190502001427880430ae101660008ad5007500a645685990e8228ac026913d0a2a12dc8fa94468017012400a80010016008c041802900f222b402c870721f61c542cc8e3923ea016c38482bb175e2f1489a83e11486237c355819908fe48f4123850e80b700042cc88ad0046020c5d68bc3113644d41f08a4311be1aac0cc847f0be2091c29340598052016451382db105901660058023005233f4041810713a20b6c17e9135059100a600580291885015e1f581c680a70284000403f8b86373a01cc03b055d002e0008823001500564118000801701249b7938d29ae00e412586af0e1233345138a2d144a28c46918cfd13ee339446f8d55030a1a6c17394bd0306002c01f80150202016c5dd842f054500fe5de8bf707c210bc08a82688073012401c888d26dd00e6000803f00722fe42f18b41008f00ec7564039a6de00fc02c8039007e1c244168a271a4635540c18056807300fc02c803f0d5e1c244168a27145a28946918cfd12f627dc6728d55030a0b9c03c868b00ae011c00a86f507d6016c33280391719011e0298b8e807f4e34a6b936f0e1220b45138d231aaa27440008709105a289c67e8d230d5e061451689f7144a339400580791ea2060c01f808306fe230412c81ef008d016e32083eb0cc9014e21f831319ca31ac0298ae080b300045f594d10bde00ec5a1405385e2096c029405780022e94a1385ef00762cca029c27f220501063bc8083236a201201fc709105a289c69186af19fa061451282fd039249141f588cd098611b42d9818c8073052c72d4035863e0002019c01f005f0a0c129401f856602cc00b40158ce6110c1cd4001800201fc00a86e5003e0cb401781a103d60bd4118836b0f521eec3e187c70442093c0c480090d96474c22f8c890e0900be000801f00fe039400a401f80f20054000807f0066123400f8ca10e86068200fc00100fe005403c806500c5006e3e18a80802b000400d8107004642bc045801f065a5274243830903ba002438286b7036e16944238014803f01e400d800115aa01fa00dc00100fe0d4c03c801b0342007c0c4836f06d608840f583071182018c0a680730e6e06a44608d43057e06cc97781050949007e00d81b7034201e4000807f003e08c41108063007202fa00fc01b036e02fc000807f06a601e4031801b036e05f40d081c324ea069c314859d003e1c141f3802f03ba002435b8847067100be39a93391e7604c200fc07900c6006c00f812e8037481c03c800106e6014ca4e801b16862d2c000837300a6527400d81fd16762304183807f06a62234031814d00e604b43d5802f065e27cc524853d211e2cdc21482bf0dad00be225829a80372304183800100fe2edc0cf81b525de164470d86ad00c24dc2005ccfd1fca3a8c08040018002018c005872102f601e2005c01b0386002c18480010046))) (q (q (ReplayFast.packedGroup 6 0x6dc0b181a70d9610cc8e881b900f2012c33b802c807b007c03c402584de1ed45258a49010e265c14386ec8027002c024803d04421c1400081eb02c61b2c0db81a71ba201240ac800b036e16740be870d0d5e092c36580cd03d60b8c38280250e8e004c16b91fd1a1a1ed43398a3d147e28dc27b82b1060226b418d85b500aa149426184b48027002c024815902fa1c3435786cb019a06dc1718a0b0c82123c00980458ce619c4294401382b20124005817d0e1a1abc36580cd1416190423689a9036e167401287471fd2292c52485b913d2021c1588fc9046e0c6c2ed8525002500f6157800b009205640d380790d9600040f58705085e0f84125817d02c61abc0db859d007a09e41908201056228dc339867112fa292c89a828b03ca0b040d282cf0a5100f6005807d05b900b62cc87411456013428a84b70842166c30f402580160124365800908663222000c00b02c61b2c0be800100f22304012802d04421c340d381b70cd200f40ee8433041e002c110802f002206d4046849f039e10a40228e10807b002c0db81a70ba606e4157803b818a166401788c1002223cc99c80df003216142be80911ce601b401e402d801600bc460819f0dd60622012c00b0092056403c800102fa058c35786cb0e0a069c318859f004a088438681b70cd2174c0dc802d055e00ec13c8321035e0ac44f287b50f6e273479b85cd0dde09aa022c739040d00ee2cc88c111e600ec99c402d80160564024817d02c61c340d3859f0c621abc36581dd0012026421985f506360c644f28a371e6e345401685d8807700ec58491b480770194460803b1d66155c030805725de011c2be85608077019403b854d0edd00960058001034e01e40be86cb036e19a42e9802500a606e2012c00b009205642cf81630d5e09e412689cd0c621c140d7826b0f521ed43db8125024e218c29481b9034a1c2c138400f8016012436581dd08663772000c00b009205640be81630d5e1b2c03c81a70002007c0ee8009086600ec0e7802504421c3470889f313ee348c5008285149a1ff468a81d103aa077c261826d001e02144d684290766081a012c00b003e10cc004802f034e23040b1817d004a0c1c037819f011e486c0d9845b00c606dc8e881b90e821b5c4ff80bd0c3e191c03d403b803e00bc46080650749000600581a700f223040be81630d5e1b2c382803b039e09e421f804504421c3410681b70b3a08d419382d313e610cc1a983630de200040c484e324ea06e2022c00b034e06dc157800b008a0b7201dc07900ca01ca019c2df0c09007e00f803b006502460ab81f28017002c157400183de0002047c2c3000102361928000810b4214000403d807a0002041c0c9000101fe928800080fb091c0004045808a000203dc545000101c61e5800080df171c0004067881e000201ac03511dd01961bf800080b31044000405781ae0002023c333000100ee2038000805f0ffc000402587260002010c383000100461ca800080170044071800a803f094c00f4011802a01247568c4300420044125800b076213f40128047295e00bc5508c27096616a45e68bf3144e28b42cf86310baa33f44cb89f720b20bf414580510f0a0694617861509a62694357891505e608d42568150805f0044a57802f00ae014401d82fc80af52bc31882c916ae2fa45c68be3014a10d46734047804a0084008824b001600e49b7802f802200bc87d807f09f6535c0ac8c4905fa0b441fa8a27145a289415389f719ca184c080938c805f43ec31882c90c6a29fc5ab8be900fa2fac50582e30119007e00f8000804b310c0108011049600bc9b78011295e011c394828d0076009417e80518ef2051c041403b80761754932403b96ae1c5c5f440258c52004427d84350b321a2c6668a27144a28c46918cfd1402339463588df043e085c32d87a90d4a18e40cc847f0902214c17688031d664d0c012803b2511011ea57800b21f631245138d2319fa011c332831707b200ce057889300660f52023c0010c52011c00fc0af003d011e9ba80832622028ca6e402f8016310c0108011049601fc27d8039005e4dba01cc039000100be00590fb1892289c5168a251a4633f44fb8ce5008e199418b83d9015e059401783d4808f3554a6b868b001618a40b2808326224d0c0e482e7211e00941f9843905b100e63948038807700d435881db02aa002c1d886d515ca08e40c2805f09520fec4d68945086a087c30e83b302da1ecc13b82148073001422f8a1c804303fc7568c430022092c010936f0e8216640268515145612dc2cd80010e820e6402689f9079601c42cc85150ab228ac25b8037048e004404284fb1ca20a340eb8ccd0d4a10d44018a3103320bb45114025a22e2fa416a8140803f04fc00f852f119d008601b82a5007100467568001001600ec1928c4280170abc005801100fe002c0108011010900867568c43004a008201ccbeb0e122fa2008c02100a2002c01c80111dad00e600580510042310c56a803900b217ac0234051804201440908eac80a34c0400080450042066c626404796aa0d945c54039994a2d5a010c00b004200e4042403780021cac1e5806f1d6601ea010c0010072002c0238001007200dc00583530e560c1c62188c1011643ac033888d00420144079880710121f1c02b855b035a40a2010c001002a) (ReplayFast.packedGroup 5 0x4ae4110400f80ba0002006c0490016069c00186310b3e000486a805b013e06e41b485e50b8207d415780c3204100260058001019e016c0874003855e002c0d381b705ba0124005810701fa01e4345800903d61b2c000803704420144002822f001a002c0248159073e077418a81cf034e06dc2ce824b03d61b2c0b1800f098616e46b3914f051e1ecc3d886730005003e0058049073e077418a81cf036e092c0f586cb02c6003c18b914f147a17144f488e10ec61b32007c00b0092056418a81cf036e092c0f581a70c7e190400786cd0da608ec0f38243008e11b448d80131496294447088df02de0d02009c00b049607ac36580330055003e0058049062a06dc12581eb0d9627944f78ce511be00ac12d82df15ea1ecc0238528801b002c0248001006e16640f581070d96007c0a387051d6602048e54005801601240008729004200e433d80050e0a06ac0448c8909e2332a004c2af0092002c0db8079118200240b180010022022c110800d0372027c38c8017010600bc02c806704f2165c32394eb0cf2010403a839f003900360088599267249d47c680628013002c0008065001201ac0db92b9044e013c02180be8013002c0d381f50e7a00040039300800300540058001036e01e4006802302c6043c0048029055d00260058107034e07ac0be81dd001208843c8804902b21c3431885a50d6e0f840e38a3d147e28dc4f48087049a0aa44bf830115ca323c906831b01b10036005817d0002008c0ee86b7020e06dc2d2807915aa073c08780270242062411080e7041a0d8c05d800b039e1c1413c918112e20902000c015001601240ac86cb02fa058c357800103d6092c00983b1036e00b42d28669034e18c40078747006208843868a0b05c60334012800d149629244df8cfd132e4884145826b0422069402f8529135a05d429184e70b9d00360248159001618c40db86690b4a05f410f82df1e5e0b942848643133628f451b82b112fe09ac10880b50a46003401a403180920564005800103d6058c12581b70d9600b433481a70c62003c03c817d0ba606e42cc801307621abc3a0803d0266435c01883d907e60fd45258a490ef21e1426982b1132e4a5c48a826b023e02d41e8812b02d60abc03e8472807b1ea41578049001606dc365802d0cd2058c0d386310ba606e4000824b001e01e4009804b00e23acc13d402d801601240db80130762000412581eb02fa058c35786cb034e00f40ee8009086600b4110870d14160b8c0668045001e0c5c51e8087007d011602481590c82011c2548945008a06f2016c02d055d011e02481590c7e1904247402d801605f4009803d0012)) (q (ReplayFast.packedGroup 3 0xc540db85d3023a06e401b8050800f002c03c88c1036e00140d380030b3e000415785d3002206d40dc90e50e524ce403480190cb61b2c003839f1b264cac08c81950f52127c01781ae800f002c00082af002201e40db81a70ba606e42cc81b521ca3e3403493390e52022c460800500061eec01d90df0c5a01fa002c00b034e1e5c0058009000e07ac00082af00f201a400286ca801301240058007034e000406790d500f201443cb40078016069c3cb800900ca00043948007003619ec14e80430b1e013a004c049001600240d380030c62076c51e800d001e06e2006c00b137200340ee89e90012058c0d380010b96) (ReplayFast.packedGroup 1 0x540058079034e000400180690f2d000e005804900020abc03c8007000a000c0d386cb0496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457890 : (runProg 6 (evenMask 217) (s2457890,get4 s2457890 0) p2457890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  intro h44 h58 h59 h106 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457890 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2907 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z3803,Z897,Z897⟩,⟨Z1509,(R Z4130 u107 107),Z1509,Z1509⟩,Z2280⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,(R Z3918 u106 106),Z1037,Z1037⟩,Z1612,Z2422⟩,⟨⟨Z529,Z3413,Z529,Z529⟩,⟨Z1200,Z3988,Z1200,Z1200⟩,Z1826,(R Z2643 u113 113)⟩,⟨⟨Z709,Z3598,Z709,Z709⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,(R u71 Z2002 71),Z2761⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2979 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3841,Z931,Z931⟩,⟨Z1530,Z4148,Z1530,Z1530⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3290 u56 56),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3937,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2477⟩,⟨⟨Z586,Z3488,Z586,Z586⟩,⟨Z1274,Z4009,Z1274,Z1274⟩,(R Z1874 u5 5),(R u120 Z2674 120)⟩,⟨⟨Z760,Z3633,Z760,Z760⟩,⟨Z1420,Z4077,Z1420,Z1420⟩,(R u57 Z2072 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z960,Z3878,Z960,Z960⟩,Z1549,Z2348⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u120 Z3310 120),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z3954,Z1110,Z1110⟩,Z1696,Z2511⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),Z4025,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1915 6),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z798 1),Z3721,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1452,Z4094,Z1452,Z1452⟩,(R Z2142 u58 58),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 Z3196 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3902,Z998,Z998⟩,Z1573,Z2388⟩,⟨⟨Z477,Z3341,Z477,Z477⟩,⟨(R u71 Z1150 71),Z3970,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,(R u122 Z2585 122)⟩,⟨⟨(R u70 Z673 70),Z3568,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1382,Z4042,Z1382,Z1382⟩,(R u7 Z1962 7),Z2723⟩,⟨⟨Z850,Z3763,Z850,Z850⟩,⟨Z1485,Z4112,Z1485,Z1485⟩,(R u44 Z2232 44),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2911 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3810,Z903,Z903⟩,⟨Z1513,Z4134,Z1513,Z1513⟩,Z2287⟩,⟨⟨(R u71 Z308 71),(R (R Z3263 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3922,Z1045,Z1045⟩,Z1618,(R Z2434 u107 107)⟩,⟨⟨Z554,Z3425,Z554,Z554⟩,⟨Z1210,Z3992,Z1210,Z1210⟩,Z1841,Z2649⟩,⟨⟨(R u71 Z721 71),Z3611,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z4064,Z1407,Z1407⟩,(R Z2034 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3070,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3860,Z939,Z939⟩,⟨Z1534,Z4153,Z1534,Z1534⟩,Z2329⟩,⟨⟨(R u1 Z370 1),Z3296,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1079,Z3942,Z1079,Z1079⟩,(R u1 Z1644 1),Z2485⟩,⟨⟨Z599,Z3495,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4013,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1881,(R u120 Z2679 120)⟩,⟨⟨Z771,Z3661,Z771,Z771⟩,⟨Z1424,Z4081,Z1424,Z1424⟩,(R u57 Z2080 57),Z2806⟩⟩,⟨⟨⟨Z161,(R u57 Z3124 57),Z161,Z161⟩,⟨Z974,Z3882,Z974,Z974⟩,Z1555,Z2358⟩,⟨⟨Z433,Z3319,Z433,Z433⟩,⟨(R u7 Z1120 7),(R Z3958 u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1710,Z2554⟩,⟨⟨(R u6 Z641 6),Z3531,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4030,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2701⟩,⟨⟨(R u1 Z806 1),Z3733,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1457,Z4099,Z1457,Z1457⟩,Z2183,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3208 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z3906,Z1002,Z1002⟩,Z1579,Z2394⟩,⟨⟨Z490,Z3375,Z490,Z490⟩,⟨(R u71 Z1156 71),Z3976,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,Z2606⟩,⟨⟨(R u70 Z679 70),Z3574,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1386,Z4047,Z1386,Z1386⟩,(R u7 Z1973 7),Z2729⟩,⟨⟨Z860,Z3778,Z860,Z860⟩,⟨Z1490,(R Z4116 u106 106),Z1490,Z1490⟩,(R u44 Z2236 44),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3823,Z916,Z916⟩,⟨Z1519,Z4139,Z1519,Z1519⟩,Z2300⟩,⟨⟨(R u71 Z312 71),Z3268,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3926,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,Z2463⟩,⟨⟨Z570,Z3443,Z570,Z570⟩,⟨(R u57 Z1226 57),(R Z3996 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1849 u108 108),Z2656⟩,⟨⟨(R u71 Z729 71),Z3616,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4068,Z1411,Z1411⟩,(R u120 Z2045 120),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3091 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z3864,Z949,Z949⟩,⟨Z1539,Z4159,Z1539,Z1539⟩,Z2335⟩,⟨⟨(R u1 Z379 1),Z3300,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3946,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),(R u57 Z2493 57)⟩,⟨⟨Z610,Z3505,Z610,Z610⟩,⟨Z1312,Z4017,Z1312,Z1312⟩,Z1889,Z2683⟩,⟨⟨Z778,Z3690,Z778,Z778⟩,⟨Z1428,Z4085,Z1428,Z1428⟩,(R u44 Z2121 44),Z2820⟩⟩,⟨⟨⟨Z189,Z3173,Z189,Z189⟩,⟨Z979,Z3886,Z979,Z979⟩,Z1564,Z2369⟩,⟨⟨Z443,Z3325,Z443,Z443⟩,⟨(R u7 Z1127 7),Z3962,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1722,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3548,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4034,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2707⟩,⟨⟨Z814,Z3739,Z814,Z814⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4103 u107 107),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u44 Z2224 44),Z2845⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3231,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3910,Z1013,Z1013⟩,Z1584,Z2399⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,⟨Z1174,Z3980,Z1174,Z1174⟩,Z1775,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3579,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1390,Z4051,Z1390,Z1390⟩,(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z873,Z3784,Z873,Z873⟩,⟨Z1494,(R Z4121 u106 106),Z1494,Z1494⟩,(R u44 Z2240 44),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3835,Z925,Z925⟩,⟨Z1525,Z4144,Z1525,Z1525⟩,Z2306⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3276,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z3930,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1630,Z2470⟩,⟨⟨(R Z577 u108 108),Z3469,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1234 57),Z4001,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,Z2663⟩,⟨⟨Z739,Z3623,Z739,Z739⟩,⟨Z1415,Z4072,Z1415,Z1415⟩,(R u120 Z2054 120),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3110 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z3874,Z953,Z953⟩,⟨Z1544,Z4166,Z1544,Z1544⟩,Z2341⟩,⟨⟨Z391,Z3306,Z391,Z391⟩,⟨(R u70 Z1100 70),Z3950,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨Z619,Z3512,Z619,Z619⟩,⟨Z1336,(R Z4021 u106 106),Z1336,Z1336⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨Z787,Z3710,Z787,Z787⟩,⟨Z1440,Z4090,Z1440,Z1440⟩,(R u44 Z2128 44),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3181 u58 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,Z3896,Z987,Z987⟩,Z1569,(R Z2381 u106 106)⟩,⟨⟨(R Z469 u106 106),Z3333,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1142 71),Z3966,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1742,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z664 70),Z3557,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1378,(R Z4038 u107 107),Z1378,Z1378⟩,(R u70 Z1950 70),Z2716⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3754,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4107,Z1481,Z1481⟩,(R u44 Z2228 44),Z2850⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3236 u59 59),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z3914,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1589,Z2411⟩,⟨⟨(R Z522 u107 107),Z3388,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u120 Z1193 120),Z3984,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1797 u107 107),Z2630⟩,⟨⟨(R u7 Z701 7),Z3589,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1394,Z4055,Z1394,Z1394⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨Z892,Z3792,Z892,Z892⟩,⟨Z1500,(R Z4125 u107 107),Z1500,Z1500⟩,(R u44 Z2245 44),(R u120 Z2903 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2908 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3805,Z898,Z898⟩,⟨Z1510,(R Z4131 u107 107),Z1510,Z1510⟩,Z2281⟩,⟨⟨(R u71 Z301 71),(R (R Z3259 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,(R Z3919 u107 107),Z1039,Z1039⟩,Z1613,Z2424⟩,⟨⟨(R u44 Z540 44),Z3415,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u120 Z1202 120),Z3989,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3602,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4061,Z1404,Z1404⟩,(R u71 Z2003 71),Z2762⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2981 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3854,Z933,Z933⟩,⟨Z1531,Z4150,Z1531,Z1531⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z3292 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3938,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,(R Z2482 u108 108)⟩,⟨⟨Z587,Z3489,Z587,Z587⟩,⟨Z1275,Z4010,Z1275,Z1275⟩,(R Z1875 u5 5),Z2676⟩,⟨⟨Z761,Z3641,Z761,Z761⟩,⟨Z1421,Z4078,Z1421,Z1421⟩,(R u57 Z2074 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z3879,Z964,Z964⟩,Z1550,Z2351⟩,⟨⟨Z421,Z3313,Z421,Z421⟩,⟨(R u7 Z1113 7),Z3955,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,Z2541⟩,⟨⟨Z633,Z3522,Z633,Z633⟩,⟨(R Z1348 u59 59),Z4026,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1923 6),Z2693⟩,⟨⟨(R u1 Z800 1),Z3722,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1453,Z4095,Z1453,Z1453⟩,(R u44 Z2175 44),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 Z3201 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z3903,Z999,Z999⟩,Z1575,Z2390⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u71 Z1152 71),Z3973,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3569,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1383,Z4043,Z1383,Z1383⟩,(R u7 Z1967 7),Z2724⟩,⟨⟨Z854,Z3767,Z854,Z854⟩,⟨Z1486,(R (R Z4113 u106 106) u107 107),Z1486,Z1486⟩,(R u44 Z2233 44),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2923 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3811,Z905,Z905⟩,⟨Z1516,Z4135,Z1516,Z1516⟩,Z2289⟩,⟨⟨(R u71 Z309 71),Z3264,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3923,Z1048,Z1048⟩,Z1619,Z2435⟩,⟨⟨Z558,Z3427,Z558,Z558⟩,⟨(R u57 Z1220 57),(R Z3993 u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1846 u108 108),Z2650⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,Z4065,Z1408,Z1408⟩,Z2038,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u44 Z3071 44),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3861,Z942,Z942⟩,⟨Z1535,Z4155,Z1535,Z1535⟩,Z2330⟩,⟨⟨(R u1 Z373 1),Z3297,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3943,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R Z2486 u108 108)⟩,⟨⟨(R Z601 u5 5),Z3498,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4014,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1883,(R u120 Z2680 120)⟩,⟨⟨Z772,Z3663,Z772,Z772⟩,⟨Z1425,Z4082,Z1425,Z1425⟩,(R u57 Z2081 57),Z2817⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨Z975,Z3883,Z975,Z975⟩,Z1561,Z2359⟩,⟨⟨Z437,Z3320,Z437,Z437⟩,⟨(R u7 Z1122 7),(R Z3959 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1715,Z2560⟩,⟨⟨(R u6 Z642 6),Z3545,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4031,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨(R u1 Z808 1),Z3735,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1462,Z4100,Z1462,Z1462⟩,Z2185,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3211,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3907,Z1003,Z1003⟩,Z1581,Z2395⟩,⟨⟨Z493,Z3376,Z493,Z493⟩,⟨Z1158,Z3977,Z1158,Z1158⟩,Z1768,Z2607⟩,⟨⟨Z686,Z3575,Z686,Z686⟩,⟨Z1387,Z4048,Z1387,Z1387⟩,(R u7 Z1974 7),Z2736⟩,⟨⟨Z863,Z3780,Z863,Z863⟩,⟨Z1491,(R Z4117 u106 106),Z1491,Z1491⟩,(R u44 Z2237 44),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z3824,Z919,Z919⟩,⟨Z1520,Z4140,Z1520,Z1520⟩,Z2301⟩,⟨⟨(R u71 Z313 71),Z3270,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3927,Z1057,Z1057⟩,Z1625,Z2464⟩,⟨⟨Z574,Z3445,Z574,Z574⟩,⟨(R u57 Z1229 57),Z3997,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1850 u108 108),Z2657⟩,⟨⟨(R u71 Z730 71),Z3617,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4069,Z1412,Z1412⟩,Z2048,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3093 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3866,Z950,Z950⟩,⟨Z1540,Z4160,Z1540,Z1540⟩,Z2336⟩,⟨⟨(R u1 Z382 1),(R u120 Z3301 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z3947,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨Z613,Z3508,Z613,Z613⟩,⟨(R Z1316 u89 89),Z4018,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1890,(R u120 Z2684 120)⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,⟨Z1429,Z4087,Z1429,Z1429⟩,Z2122,Z2821⟩⟩,⟨⟨⟨Z190,Z3178,Z190,Z190⟩,⟨Z982,Z3887,Z982,Z982⟩,Z1565,Z2371⟩,⟨⟨Z448,Z3327,Z448,Z448⟩,⟨(R u7 Z1129 7),Z3963,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1725,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,(R u70 Z1946 70),Z2710⟩,⟨⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),Z4104,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2225 44),Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3232 u59 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3911,Z1019,Z1019⟩,Z1585,Z2401⟩,⟨⟨Z503,Z3384,Z503,Z503⟩,⟨(R Z1186 u56 56),Z3981,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1778,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3581,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1391,(R Z4052 u106 106),Z1391,Z1391⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨Z875,Z3786,Z875,Z875⟩,⟨Z1496,(R Z4122 u106 106),Z1496,Z1496⟩,(R u44 Z2241 44),(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3837,Z926,Z926⟩,⟨Z1526,Z4145,Z1526,Z1526⟩,Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3277,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z3933,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2471⟩,⟨⟨(R Z578 u108 108),Z3470,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1235 57),Z4003,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1864,Z2667⟩,⟨⟨Z745,Z3625,Z745,Z745⟩,⟨Z1417,Z4074,Z1417,Z1417⟩,Z2059,Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z955,Z3875,Z955,Z955⟩,⟨Z1545,Z4167,Z1545,Z1545⟩,Z2343⟩,⟨⟨(R u65 Z396 65),(R u120 Z3307 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3951,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z622,Z3515,Z622,Z622⟩,⟨(R Z1344 u59 59),(R Z4022 u107 107),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨Z789,Z3713,Z789,Z789⟩,⟨Z1442,(R Z4091 u106 106),Z1442,Z1442⟩,(R u44 Z2130 44),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3183 u58 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3897,Z992,Z992⟩,Z1570,Z2382⟩,⟨⟨(R Z472 u106 106),Z3335,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1144 71),Z3967,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1743 u106 106),(R u122 Z2582 122)⟩,⟨⟨(R u70 Z667 70),Z3563,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1379,Z4039,Z1379,Z1379⟩,(R u70 Z1951 70),Z2719⟩,⟨⟨Z845,Z3756,Z845,Z845⟩,⟨Z1482,Z4108,Z1482,Z1482⟩,(R u44 Z2229 44),Z2858⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3237 u59 59),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z3915,Z1032,Z1032⟩,Z1608,Z2412⟩,⟨⟨(R Z526 u107 107),Z3390,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1194,Z3985,Z1194,Z1194⟩,(R Z1798 u107 107),Z2639⟩,⟨⟨(R u7 Z703 7),Z3591,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4056,Z1395,Z1395⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨Z894,Z3795,Z894,Z894⟩,⟨Z1502,(R Z4126 u107 107),Z1502,Z1502⟩,Z2276,(R u120 Z2904 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2909 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z900,Z3806,Z900,Z900⟩,⟨Z1511,Z4132,Z1511,Z1511⟩,Z2283⟩,⟨⟨(R u71 Z302 71),(R (R Z3260 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,(R Z3920 u107 107),Z1041,Z1041⟩,Z1615,(R Z2430 u107 107)⟩,⟨⟨(R u44 Z543 44),Z3417,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u120 Z1204 120),Z3990,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1832,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3606,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,(R u71 Z2004 71),Z2770⟩⟩,⟨⟨⟨Z35,(R u122 (R Z2998 u106 106) 122),Z35,Z35⟩,⟨Z935,Z3858,Z935,Z935⟩,⟨Z1532,Z4151,Z1532,Z1532⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3293,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z3939,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R Z2483 u108 108)⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1277,Z4011,Z1277,Z1277⟩,(R Z1876 u5 5),Z2677⟩,⟨⟨Z766,Z3644,Z766,Z766⟩,⟨Z1422,(R Z4079 u106 106),Z1422,Z1422⟩,(R u57 Z2076 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3880,Z972,Z972⟩,Z1552,Z2353⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u7 Z1116 7),Z3956,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,Z2547⟩,⟨⟨(R u6 Z635 6),Z3524,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1353,Z4027,Z1353,Z1353⟩,(R u6 Z1924 6),Z2697⟩,⟨⟨(R u1 Z802 1),Z3727,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1454,Z4096,Z1454,Z1454⟩,(R u44 Z2177 44),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 Z3202 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3904,Z1000,Z1000⟩,Z1576,Z2392⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,⟨(R u71 Z1153 71),Z3974,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1758,Z2594⟩,⟨⟨(R u70 Z676 70),Z3570,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1384,Z4045,Z1384,Z1384⟩,(R u7 Z1968 7),Z2725⟩,⟨⟨Z856,Z3775,Z856,Z856⟩,⟨Z1487,(R Z4114 u106 106),Z1487,Z1487⟩,(R u44 Z2234 44),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z3816,Z907,Z907⟩,⟨Z1517,Z4137,Z1517,Z1517⟩,Z2297⟩,⟨⟨(R u71 Z310 71),Z3265,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3924,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1620,(R u44 Z2436 44)⟩,⟨⟨Z559,Z3437,Z559,Z559⟩,⟨(R u57 Z1223 57),(R Z3994 u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1847 u108 108),Z2651⟩,⟨⟨(R u71 Z726 71),Z3614,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,(R Z4066 u106 106),Z1409,Z1409⟩,Z2042,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3074 u58 58) u59 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3862,Z945,Z945⟩,⟨Z1537,Z4156,Z1537,Z1537⟩,Z2332⟩,⟨⟨(R u1 Z376 1),(R u120 Z3298 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3944,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1653 1),(R Z2487 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3500,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4015,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1884,Z2681⟩,⟨⟨Z775,Z3670,Z775,Z775⟩,⟨Z1426,Z4083,Z1426,Z1426⟩,(R u57 Z2083 57),Z2818⟩⟩,⟨⟨⟨Z187,Z3160,Z187,Z187⟩,⟨Z976,Z3884,Z976,Z976⟩,Z1562,Z2363⟩,⟨⟨Z440,Z3321,Z440,Z440⟩,⟨(R u7 Z1124 7),(R Z3960 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1716,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4032,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨(R u1 Z809 1),Z3737,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1468,Z4101,Z1468,Z1468⟩,Z2188,Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3220,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3908,Z1004,Z1004⟩,Z1582,Z2396⟩,⟨⟨Z495,Z3378,Z495,Z495⟩,⟨Z1163,Z3978,Z1163,Z1163⟩,Z1769,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3577,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1388,Z4049,Z1388,Z1388⟩,(R u7 Z1976 7),Z2742⟩,⟨⟨Z866,Z3782,Z866,Z866⟩,⟨Z1492,(R Z4118 u106 106),Z1492,Z1492⟩,(R u44 Z2238 44),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z3830,Z921,Z921⟩,⟨Z1522,Z4141,Z1522,Z1522⟩,Z2302⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3271,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3928,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1627,Z2465⟩,⟨⟨(R Z575 u108 108),Z3446,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1231 57),Z3999,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1851 u108 108),Z2661⟩,⟨⟨(R u71 Z732 71),Z3619,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,Z4070,Z1413,Z1413⟩,(R u120 Z2049 120),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3103 u108 108) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3868,Z951,Z951⟩,⟨Z1541,Z4161,Z1541,Z1541⟩,Z2337⟩,⟨⟨(R u1 Z385 1),(R u120 Z3304 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3948,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1661,(R u57 Z2497 57)⟩,⟨⟨Z616,Z3509,Z616,Z616⟩,⟨Z1322,Z4019,Z1322,Z1322⟩,Z1892,(R u120 Z2685 120)⟩,⟨⟨Z784,Z3707,Z784,Z784⟩,⟨Z1433,Z4088,Z1433,Z1433⟩,Z2124,Z2823⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3179 u58 58),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3888,Z984,Z984⟩,Z1566,(R Z2377 u106 106)⟩,⟨⟨Z450,Z3328,Z450,Z450⟩,⟨(R u7 Z1130 7),Z3964,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z653 6),Z3553,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1376,Z4036,Z1376,Z1376⟩,(R u70 Z1947 70),Z2712⟩,⟨⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4105,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u44 Z2226 44),Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3233 u59 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3912,Z1022,Z1022⟩,Z1586,Z2404⟩,⟨⟨Z506,Z3385,Z506,Z506⟩,⟨(R Z1187 u56 56),Z3982,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3582,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1392,(R Z4053 u107 107),Z1392,Z1392⟩,(R u71 Z1991 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z882,Z3787,Z882,Z882⟩,⟨Z1497,(R Z4123 u107 107),Z1497,Z1497⟩,(R u44 Z2242 44),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3839,Z928,Z928⟩,⟨Z1528,Z4146,Z1528,Z1528⟩,Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3280,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3934,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2475⟩,⟨⟨(R Z579 u108 108),Z3472,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1237,Z4004,Z1237,Z1237⟩,Z1866,(R Z2668 u56 56)⟩,⟨⟨Z749,Z3627,Z749,Z749⟩,⟨Z1418,Z4075,Z1418,Z1418⟩,(R u57 Z2067 57),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z3876,Z957,Z957⟩,Z1546,Z2345⟩,⟨⟨(R u65 Z399 65),(R u120 Z3308 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3952,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57)⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨(R Z1345 u59 59),Z4023,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1909 6),(R u120 Z2690 120)⟩,⟨⟨Z792,Z3718,Z792,Z792⟩,⟨Z1450,(R Z4092 u107 107),Z1450,Z1450⟩,(R u44 Z2132 44),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3184 u58 58),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z994,Z3898,Z994,Z994⟩,Z1571,Z2383⟩,⟨⟨(R Z473 u106 106),Z3337,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1146 71),Z3968,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1744 u106 106),Z2583⟩,⟨⟨(R u70 Z668 70),Z3564,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1380,Z4040,Z1380,Z1380⟩,Z1952,Z2721⟩,⟨⟨Z847,Z3757,Z847,Z847⟩,⟨Z1483,Z4110,Z1483,Z1483⟩,(R u44 Z2230 44),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3247,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z3916,Z1034,Z1034⟩,Z1609,Z2416⟩,⟨⟨Z527,Z3408,Z527,Z527⟩,⟨(R u120 Z1196 120),Z3986,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3593,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1400,Z4057,Z1400,Z1400⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨Z895,Z3799,Z895,Z895⟩,⟨Z1505,(R Z4127 u107 107),Z1505,Z1505⟩,Z2277,(R u120 Z2905 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2910 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,Z3808,Z902,Z902⟩,⟨Z1512,Z4133,Z1512,Z1512⟩,Z2285⟩,⟨⟨(R u71 Z303 71),(R Z3261 u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3921,Z1043,Z1043⟩,Z1616,(R Z2433 u107 107)⟩,⟨⟨Z548,Z3422,Z548,Z548⟩,⟨(R u120 Z1207 120),Z3991,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1837,Z2647⟩,⟨⟨(R u71 Z720 71),Z3610,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4063,Z1406,Z1406⟩,Z2005,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3859,Z937,Z937⟩,⟨Z1533,Z4152,Z1533,Z1533⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z368,(R u120 Z3295 120),Z368,Z368⟩,⟨(R u6 Z1077 6),Z3941,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,(R Z2484 u108 108)⟩,⟨⟨Z596,Z3493,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4012,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1880,(R u120 Z2678 120)⟩,⟨⟨Z769,Z3645,Z769,Z769⟩,⟨Z1423,(R Z4080 u107 107),Z1423,Z1423⟩,(R u57 Z2078 57),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3123 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3881,Z973,Z973⟩,Z1553,Z2357⟩,⟨⟨Z431,Z3318,Z431,Z431⟩,⟨(R u7 Z1118 7),(R Z3957 u106 106),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2548⟩,⟨⟨(R u6 Z638 6),Z3525,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z4029,Z1365,Z1365⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨(R u1 Z804 1),Z3729,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1456,Z4097,Z1456,Z1456⟩,Z2181,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3203 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3905,Z1001,Z1001⟩,Z1578,Z2393⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨(R u71 Z1155 71),Z3975,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,Z2595⟩,⟨⟨(R u70 Z677 70),Z3572,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1385,Z4046,Z1385,Z1385⟩,(R u7 Z1971 7),Z2726⟩,⟨⟨Z858,Z3776,Z858,Z858⟩,⟨Z1488,(R Z4115 u106 106),Z1488,Z1488⟩,(R u44 Z2235 44),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2925 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3817,Z913,Z913⟩,⟨Z1518,Z4138,Z1518,Z1518⟩,Z2299⟩,⟨⟨(R u71 Z311 71),Z3267,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3925,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1621,Z2459⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨(R u57 Z1225 57),(R Z3995 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2655⟩,⟨⟨(R u71 Z727 71),Z3615,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,(R Z4067 u107 107),Z1410,Z1410⟩,(R u120 Z2043 120),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3089 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3863,Z947,Z947⟩,⟨Z1538,Z4157,Z1538,Z1538⟩,Z2334⟩,⟨⟨(R u1 Z377 1),(R u120 Z3299 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3945,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4016,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,Z2682⟩,⟨⟨Z777,Z3689,Z777,Z777⟩,⟨Z1427,Z4084,Z1427,Z1427⟩,(R u44 Z2119 44),Z2819⟩⟩,⟨⟨⟨Z188,Z3172,Z188,Z188⟩,⟨Z977,Z3885,Z977,Z977⟩,Z1563,Z2365⟩,⟨⟨Z442,Z3323,Z442,Z442⟩,⟨(R u7 Z1126 7),Z3961,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1720,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3547,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),Z4033,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1941 70),Z2706⟩,⟨⟨(R u1 Z811 1),Z3738,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4102 u106 106),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2196 u59 59),Z2844⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3221,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1006,Z3909,Z1006,Z1006⟩,Z1583,Z2398⟩,⟨⟨Z496,Z3380,Z496,Z496⟩,⟨Z1168,Z3979,Z1168,Z1168⟩,Z1773,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3578,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1389,Z4050,Z1389,Z1389⟩,(R u7 Z1977 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z868,Z3783,Z868,Z868⟩,⟨Z1493,(R Z4120 u106 106),Z1493,Z1493⟩,(R u44 Z2239 44),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z3833,Z924,Z924⟩,⟨Z1523,Z4142,Z1523,Z1523⟩,Z2304⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3274,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z3929,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1628,Z2469⟩,⟨⟨(R Z576 u108 108),Z3467,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1232 57),Z4000,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2662⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,⟨Z1414,Z4071,Z1414,Z1414⟩,(R u120 Z2051 120),Z2786⟩⟩,⟨⟨⟨Z88,(R u57 Z3106 57),Z88,Z88⟩,⟨Z952,Z3873,Z952,Z952⟩,⟨Z1543,Z4165,Z1543,Z1543⟩,Z2339⟩,⟨⟨(R u1 Z386 1),(R u120 Z3305 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z3949,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨Z618,Z3510,Z618,Z618⟩,⟨Z1334,Z4020,Z1334,Z1334⟩,Z1895,(R u120 Z2686 120)⟩,⟨⟨Z786,Z3708,Z786,Z786⟩,⟨Z1439,Z4089,Z1439,Z1439⟩,Z2126,Z2824⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3180 u58 58),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z3895,Z985,Z985⟩,Z1567,(R Z2380 u106 106)⟩,⟨⟨Z459,Z3331,Z459,Z459⟩,⟨(R u71 Z1139 71),Z3965,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1741 u106 106),(R u122 Z2578 122)⟩,⟨⟨(R u70 Z661 70),Z3555,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1377,(R Z4037 u106 106),Z1377,Z1377⟩,(R u70 Z1949 70),Z2713⟩,⟨⟨(R u65 Z830 65),Z3749,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4106,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u44 Z2227 44),Z2849⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3234 u59 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3913,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2410⟩,⟨⟨Z512,Z3386,Z512,Z512⟩,⟨Z1191,Z3983,Z1191,Z1191⟩,(R Z1794 u107 107),Z2627⟩,⟨⟨(R u7 Z700 7),Z3585,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1393,Z4054,Z1393,Z1393⟩,(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z884,Z3789,Z884,Z884⟩,⟨Z1499,(R Z4124 u107 107),Z1499,Z1499⟩,(R u44 Z2243 44),(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3840,Z929,Z929⟩,⟨Z1529,Z4147,Z1529,Z1529⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3283,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z3936,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2476⟩,⟨⟨Z580,Z3486,Z580,Z580⟩,⟨Z1269,Z4005,Z1269,Z1269⟩,Z1869,(R Z2673 u56 56)⟩,⟨⟨Z758,Z3632,Z758,Z758⟩,⟨Z1419,Z4076,Z1419,Z1419⟩,(R u57 Z2070 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3116 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z3877,Z958,Z958⟩,Z1547,Z2346⟩,⟨⟨(R u65 Z405 65),Z3309,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3953,Z1105,Z1105⟩,Z1693,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1346 u59 59),Z4024,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1912 6),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z795 1),Z3719,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1451,Z4093,Z1451,Z1451⟩,Z2135,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 Z3195 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z3901,Z995,Z995⟩,Z1572,Z2385⟩,⟨⟨Z474,Z3339,Z474,Z474⟩,⟨(R u71 Z1148 71),Z3969,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1745 u106 106),(R u122 Z2584 122)⟩,⟨⟨(R u70 Z670 70),Z3566,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1381,Z4041,Z1381,Z1381⟩,Z1958,Z2722⟩,⟨⟨Z849,Z3762,Z849,Z849⟩,⟨Z1484,Z4111,Z1484,Z1484⟩,(R u44 Z2231 44),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3257,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,(R Z3917 u106 106),Z1035,Z1035⟩,Z1610,Z2418⟩,⟨⟨Z528,Z3412,Z528,Z528⟩,⟨(R u120 Z1198 120),Z3987,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u44 Z1814 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3596,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1402,Z4058,Z1402,Z1402⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨Z896,Z3801,Z896,Z896⟩,⟨Z1508,(R Z4129 u107 107),Z1508,Z1508⟩,Z2278,(R u120 Z2906 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457890 ok2457890)
