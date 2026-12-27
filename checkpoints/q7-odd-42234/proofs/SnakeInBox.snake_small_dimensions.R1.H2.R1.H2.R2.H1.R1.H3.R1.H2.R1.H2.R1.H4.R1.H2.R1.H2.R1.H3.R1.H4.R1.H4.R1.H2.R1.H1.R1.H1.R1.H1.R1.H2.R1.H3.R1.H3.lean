import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 2072757) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 16107315312) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 999920078253801626)) (node (node (lf 9961593105864873607174) (lf 9482770506747171700960) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11745468587) (lf 117660227125306) (lf 11745468587) (lf 11745468587)) (lf 7822338331541218279556) (lf 8265145767599913156766)) (node (node (lf 118209782210711) (lf 3227973) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 136354877866086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 1302559) (lf 1187847) (lf 1302559) (lf 1302559)) (lf 9150449853405299277976) (lf 14832836821) (lf 132507057823917))) (node (node (node (lf 172037) (lf 1040475) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 139103053766869)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 436899747296051232)) (node (node (lf 88520954929289) (lf 3211631) (lf 88520954929289) (lf 88520954929289)) (lf 30790016876566) (lf 14027432133) (lf 136905372803303)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 122609976533143) (lf 16175194319))) (node (node (node (lf 1122313) (lf 1153060608667254972) (lf 1122313) (lf 1122313)) (node (lf 2066251531580122365960) (lf 136350717116456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744801) (lf 53332690034775)) (node (node (lf 10182728842672787832836) (lf 3277079) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449485359) (lf 15302557796) (lf 7449485359) (lf 7449485359)) (lf 44535120437257) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 11274616837) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023607) (lf 14027448519) (lf 9150666052578913616040)) (node (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 66526963769369) (lf 62129856946257))) (node (node (node (lf 1286289) (lf 141304359002353) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 139650057355316) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 47830836387863) (lf 3309867) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 495453140528185382)) (node (node (lf 4093911069) (lf 14630469637) (lf 4093911069) (lf 4093911069)) (lf 136901614297269) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 93469629776035) (lf 12886089792) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 136903761928345) (lf 132507057660081)))) (node (node (node (node (lf 1204357) (lf 1135043460841767092) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 16912621692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 53332555817037)) (node (node (lf 1302663) (lf 9482761497348356702400) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 7896026205551489900678) (lf 3227975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661720085) (lf 138554572243056) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 6375612447) (lf 10201653272) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 121510330671253) (lf 69826572574823))) (node (node (node (lf 1220741) (lf 8389501021) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 139648178307096) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260897) (lf 123709890928845)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 14228717640) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 141302345490649)) (node (node (lf 88520954912905) (lf 3252619) (lf 88520954912905) (lf 88520954912905)) (lf 104465954168998) (lf 15906480325) (lf 136904835915945)) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 118761685827734) (lf 132507192058031))) (node (node (node (lf 79791760605864921497911300) (lf 69826371108926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325256) (lf 102266661453876) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197695665) (lf 53332690001999)) (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 16913170556) (lf 11879702699) (lf 11879702699)) (lf 3837319128084159954952) (lf 59380608049220)) (node (node (lf 102814874558611) (lf 12214255621) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 14966972619) (lf 16040681643)) (node (node (lf 123708011454621) (lf 17046757502) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 119311441764505) (lf 508967238281003088))) (node (node (node (lf 1417349) (lf 141304358969569) (lf 1417349) (lf 1417349)) (node (lf 128104984289417) (lf 117659958689846) (lf 128104984289417) (lf 128104984289417)) (lf 55530236715075) (lf 140202833862871)) (node (node (lf 47832447049751) (lf 3260721) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 125359358771296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560226109437932765320) (lf 130857454854342)) (node (node (lf 6241624093) (lf 15301640197) (lf 6241624093) (lf 6241624093)) (lf 101717107875993) (lf 114912858317001) (lf 13429788191944442740780)) (node (node (lf 29140078370853) (lf 1736849) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 9150593986187843141784) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335431) (lf 17249018073) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 68725987057693)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 53332689952801)) (node (node (lf 18143619768329) (lf 3342673) (lf 18143619768329) (lf 18143619768329)) (node (lf 270246767524872212) (lf 139654889193596) (lf 270246767524872212) (lf 270246767524872212)) (lf 7315529805) (lf 66527500738601)) (node (node (lf 3468267126628559306774) (lf 12080701492) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 104466222637210) (lf 1761367) (lf 69826572574767))) (node (node (node (lf 73735) (lf 17249050861) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 105564391079976) (lf 127005875298467) (lf 127005875298467)) (lf 292768064666533920) (lf 139103322218653)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 126457259802696) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 141302345490593)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465886920854) (lf 5436465223) (lf 128108474212521)) (node (node (lf 53328528777241) (lf 15033491552) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899919622172) (lf 53332287348809) (lf 16040911055))) (node (node (node (lf 7379454313395251101828) (lf 140203773386943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3309861) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 119311039013063) (lf 15638241477)) (node (node (lf 120407194820755) (lf 12885426181) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 16040845519) (lf 130857723052202)) (node (node (lf 8265006124671624773776) (lf 11275477032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 136903762043081) (lf 508966138500743216))) (node (node (node (lf 1679533) (lf 141304358772929) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 126456051843126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 100615582834835) (lf 3211583) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 16107044869) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 123709085556937) (lf 16175177901)) (node (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 6241869899) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 14228324376) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 123709890977997)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 119859653066816) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 436900847076180048)) (node (node (lf 3246879176145877762056) (lf 3277151) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1499191) (lf 14027432139) (lf 66527500509225)) (node (node (lf 14966595743) (lf 12483354682) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 48384350666774) (lf 13503584177088541343790))) (node (node (node (lf 1122439) (lf 141304224522429) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 123156577386536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 9298167940976811278492)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813337) (lf 7449731143) (lf 136904835670185)) (node (node (lf 87046201075363972919820304) (lf 15436144742) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187741) (lf 48934106505241) (lf 140203773452495))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 69825364418591)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 1736709) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 62127843434569) (lf 68727060930661)) (node (node (lf 23092294615075) (lf 12215001142) (lf 23092294615075) (lf 23092294615075)) (lf 9298010295745849426076) (lf 123709622493337) (lf 141303419363537))) (node (node (node (lf 647185) (lf 141304224555201) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 118209782161559) (lf 3326271) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 136354743648356) (lf 132503030833321) (lf 132503030833321)) (lf 13893214411) (lf 66527500755045)) (node (node (lf 12684861589) (lf 16912449541) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 8265082710607389065360) (lf 16980484301)) (node (node (lf 125905424130211) (lf 15302008932) (lf 125905424130211) (lf 125905424130211)) (lf 96114251527134608856825886) (lf 121510733373595) (lf 2040021))))) (node (node (node (node (node (lf 286739) (lf 1876181) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 16643981329) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 120960977551514)) (node (node (lf 1302673) (lf 9482770506747171700928) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 9371954918371161194654)) (node (node (lf 6715326495144419672198) (lf 3342661) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 138553901154406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13893198019) (lf 66527500755017)) (node (node (lf 2214846491) (lf 1105937) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 14564368581) (lf 139104396091565))) (node (node (node (lf 303109) (lf 1040443) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 126454038577176) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 136352327729216) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 123710025212121)) (node (node (lf 101715631349911) (lf 3285391) (lf 101715631349911) (lf 101715631349911)) (lf 279253966913847318) (lf 14832771277) (lf 132506789404873)) (node (node (lf 14966579351) (lf 1736711) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 122060287959238) (lf 16175194287))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325284) (lf 138549740404776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728441) (lf 53332690034767)) (node (node (lf 86321931657363) (lf 3162395) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 15436775526) (lf 4228243495) (lf 4228243495)) (lf 3837319128084159971396) (lf 9445746396616225063072)) (node (node (lf 87421711769747) (lf 11275378728) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 14966989007) (lf 16040960203)) (node (node (lf 123708011454623) (lf 16912449543) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 66526426767385) (lf 62129856946225))) (node (node (node (lf 1417361) (lf 141304359002337) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 102266795671606) (lf 128105521160357) (lf 128105521160357)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 136354072559706) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035209) (lf 131407277777063)) (node (node (lf 6241394717) (lf 14630821978) (lf 6241394717) (lf 6241394717)) (lf 106115288719529) (lf 62128917192777) (lf 68726792429645)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 9150593986187843240136) (lf 141303419314385)))) (node (node (node (node (lf 1335429) (lf 2039929) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 17046683665) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 68725987057755)) (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 11745452195) (lf 131953878499386) (lf 11745452195) (lf 11745452195)) (lf 47833655337027) (lf 1843297)) (node (node (lf 7896026205551422750854) (lf 3162443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 32989107363876) (lf 139654083887216) (lf 32989107363876) (lf 32989107363876)) (lf 1679437) (lf 62129454227529)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 14832803989) (lf 62129856897103))) (node (node (node (lf 1351813) (lf 8389500989) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 98967321215016) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 139103322218709)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (lf 104465954168982) (lf 15906611405) (lf 128108608430249)) (node (node (lf 53328528793625) (lf 14630469639) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 999917878962077846) (lf 140203907735759))) (node (node (node (lf 110512261243017) (lf 141304358887647) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750308872) (lf 105565196386356) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197630113) (lf 69825498701911)) (node (node (lf 117108525670547) (lf 3178789) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 17047388286) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 59380608049188)) (node (node (lf 120407060603027) (lf 12214902838) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 16040714443) (lf 15973843146)) (node (node (lf 123708011454617) (lf 10200743953) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 123709622509769) (lf 508967238281003056))) (node (node (node (lf 1679493) (lf 141304358969537) (lf 1679493) (lf 1679493)) (node (lf 128105521160329) (lf 119858981978166) (lf 128105521160329) (lf 128105521160329)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 8560262138234951729288) (lf 130857454854310)) (node (node (lf 10805813403) (lf 15301910628) (lf 10805813403) (lf 10805813403)) (lf 136901614297257) (lf 123709085573321) (lf 16175177957)) (node (node (lf 55528357437477) (lf 14362001425) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 9150593986187708924056) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597575) (lf 17249018041) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 100065759117336) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 12839366271999406604316)) (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 53332555800657)) (node (node (lf 3246879176145877778452) (lf 3195229) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12685090997) (lf 6241755205) (lf 57731139051561)) (node (node (lf 10805829787) (lf 12214255623) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 52232641372183) (lf 69826438291535))) (node (node (node (lf 188423) (lf 17249050845) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 14228455464) (lf 127005875364007) (lf 127005875364007)) (lf 292768064666468384) (lf 9298167940976811344076)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 131954818023496) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 6376005711) (lf 136905372803273)) (node (node (lf 53330676293661) (lf 15301640199) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 66526963769431) (lf 16040911023))) (node (node (node (lf 237585) (lf 140754603065566) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 119858847760436) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 12885991488) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 8781650092566125297862) (lf 15839346858)) (node (node (lf 8265006124671624741008) (lf 12080021521) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401697964) (lf 119311441666201) (lf 132507192107241))) (node (node (node (lf 918828892453732484) (lf 141304224751809) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 131953610063926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3244351) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 139653010145376) (lf 132503030849705) (lf 132503030849705)) (lf 1486237360290627659) (lf 130857387475110)) (node (node (lf 10805813397) (lf 16107217008) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 132505178579145) (lf 16980484325)) (node (node (lf 88255274378863047984037892) (lf 15033171985) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 6241869851) (lf 9445818463007429755056)))) (node (node (node (node (lf 873787397950718084) (lf 1040509) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 117657945423896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 139103322218715)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 123158187999296) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 436900847076180000)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 34638307581975) (lf 13758980293) (lf 132506789404901)) (node (node (lf 10671579287) (lf 12885426183) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 423386749323493398) (lf 13503584176538181550126))) (node (node (node (lf 1237127) (lf 16980484317) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 9298154428528259072156)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 14363033686) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136309) (lf 7449862223) (lf 9150666052579048063176)) (node (node (lf 106113677910173) (lf 16107044871) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 66526426882073) (lf 140203773452463))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 131953475846196) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 105785658228184424664121374)) (node (node (lf 30238247673875) (lf 3326247) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 60480119693382)) (node (node (lf 981886983952629915) (lf 1736837) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 62128917192783) (lf 62129722662989)) (node (node (lf 11208532131) (lf 12482723857) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 119311307448473) (lf 141303419347177))) (node (node (node (lf 253959) (lf 141303956250817) (lf 253959) (lf 253959)) (node (lf 25841543503907) (lf 105565599039546) (lf 25841543503907) (lf 25841543503907)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 138553766936676) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 14832345237) (lf 16912523388) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433594024) (lf 8855378520966094717072) (lf 16980484269)) (node (node (lf 99517413499043) (lf 15435874321) (lf 99517413499043) (lf 99517413499043)) (lf 96114251522628260181950494) (lf 122610245001371) (lf 2039989))))) (node (node (node (node (node (lf 548883) (lf 1876149) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 16644186232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 122060489179290)) (node (node (lf 1433745) (lf 9482770506747171569856) (lf 1433745) (lf 1433745)) (node (lf 11611234467) (lf 123157785346106) (lf 11611234467) (lf 11611234467)) (lf 8412670170696942895236) (lf 9371954918371161129118)) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 14698537163) (lf 66527500754985)) (node (node (lf 2214846487) (lf 1187975) (lf 2214846487) (lf 2214846487)) (lf 279256166205571098) (lf 14564368533) (lf 9298240007367613317292))) (node (node (node (lf 565253) (lf 745531) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 136349643374616) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 139103053766861)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 141302345490653)) (node (node (lf 119307817394327) (lf 3309935) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 15906513101) (lf 132506789404841)) (node (node (lf 14966841503) (lf 1736839) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 79790579942186610048679940) (lf 8523604031) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3837138962656239321096) (lf 139649252048936) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 16107864176) (lf 7449468967) (lf 7449468967)) (lf 3837319124235667931144) (lf 1876069)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 16040730831) (lf 16040960171)) (node (node (lf 106113677893785) (lf 16912539772) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 123709622509781) (lf 62129856716849))) (node (node (node (lf 1679505) (lf 141304359002305) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 105565330604086) (lf 128104447385737) (lf 128104447385737)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 47830836371475) (lf 3211569) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 138553095848026) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 4093878293) (lf 15033171973) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 13422960712) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 9150593986187843240088) (lf 141303419314353)))) (node (node (node (node (lf 1597573) (lf 66527500640313) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 17046839422) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 53332555816989)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 12550791339) (lf 136351925076026) (lf 12550791339) (lf 12550791339)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 1253401) (lf 3178833) (lf 1253401) (lf 1253401)) (node (lf 32989107363860) (lf 138555109113976) (lf 32989107363860) (lf 32989107363860)) (lf 5436448837) (lf 62129454227497)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 14295802005) (lf 62129856897071))) (node (node (node (lf 1613957) (lf 8389369917) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 100066832859176) (lf 100617059360931) (lf 100617059360931)) (lf 35738221944865) (lf 123709890928797)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 141302345490641)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (lf 101167352037526) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 53330676293663) (lf 14630838362) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 122060220711062) (lf 140203907735727))) (node (node (node (lf 6198790635083801870468) (lf 141304358887615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 109963242962996) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 53332690001951)) (node (node (lf 99516339658901) (lf 3195173) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 57181383196708)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 14966972615) (lf 15973843114)) (node (node (lf 7084274890716363292816) (lf 10201735192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 136904298930391) (lf 4169459615997977296944))) (node (node (node (lf 1417373) (lf 141304358904033) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 123157516910646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 84023517438318590189256710) (lf 3326257) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443769480) (lf 1071984270166769830)) (node (node (lf 10537361557) (lf 15435874309) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 132505178595529) (lf 16980517101)) (node (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 1794139) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335443) (lf 16711884985) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 102264782405656) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 12839492372788972978204)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 14228652096) (lf 3020251173) (lf 3020251173)) (lf 56630151012419) (lf 53332555800609)) (node (node (lf 3246879172297385738248) (lf 3277149) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12148056213) (lf 7315497029) (lf 66528037642313)) (node (node (lf 10805829783) (lf 12214919222) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 51682952798278) (lf 69826438291503))) (node (node (node (lf 319495) (lf 17249050813) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292768064398032928) (lf 8265136760400524181660)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 136352864600136) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 1106053) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558581) (lf 7449747535) (lf 136905372803241)) (node (node (lf 53330676293657) (lf 15301927012) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 53332287348761) (lf 17114718415))) (node (node (node (lf 368657) (lf 140754603065534) (lf 368657) (lf 368657)) (node (lf 97318121824393) (lf 123157382692916) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933327044768) (lf 52232909938719)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 136353804124246) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 1892455)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 1712209) (lf 15973564586)) (node (node (lf 2617548835) (lf 12080783412) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 136903762043033) (lf 141303419363561))) (node (node (node (lf 253969) (lf 141304224686305) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 136351656640566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 1908841)) (node (node (lf 12684894365) (lf 16643981317) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 132506252353741) (lf 15906676941)) (node (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 122610379350219) (lf 2072825)))) (node (node (node (node (lf 1089541) (lf 1024091) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 119856968712216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 123709890977949)) (node (node (lf 401425) (lf 3260681) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 125357211287616) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 436900847076114464)) (node (node (lf 84122774184073) (lf 3342687) (lf 84122774184073) (lf 84122774184073)) (lf 34088619008038) (lf 14832738507) (lf 136904835916005)) (node (node (lf 12819095707) (lf 12886007872) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 122610110881943) (lf 16175194343))) (node (node (node (lf 1368199) (lf 16980484285) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 9298167940976408625308)) (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 14631469146) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 4058707078566841499718) (lf 9150666052579048063144)) (node (node (lf 123705863954589) (lf 16107233392) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 66526963769417) (lf 9372026984762097385646))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 136351522422836) (lf 128104447402121) (lf 128104447402121)) (lf 40686628405315) (lf 105785658223678075989245982)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 60480119693350)) (node (node (lf 1286173) (lf 14362001413) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 11476967587) (lf 12483436602) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 136904298930377) (lf 141303419347153))) (node (node (node (lf 647199) (lf 141303956119745) (lf 647199) (lf 647199)) (node (lf 1342097980676988962) (lf 109963645616186) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125907840344261) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3178821) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 139653278580836) (lf 132504104607913) (lf 132504104607913)) (lf 13758980291) (lf 57731273498665)) (node (node (lf 14832607389) (lf 17046683653) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433594008) (lf 8855446076609906966672) (lf 139104396091621)) (node (node (lf 125906229436579) (lf 15436226662) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 122060556427466) (lf 2072805))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1745077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 16912449553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 1810525)) (node (node (lf 1695889) (lf 9482770504547611443392) (lf 1695889) (lf 1695889)) (node (lf 12550774955) (lf 125356808634426) (lf 12550774955) (lf 12550774955)) (lf 8412670172895966150788) (lf 9371954918370892693662)) (node (node (lf 7896026202252887867526) (lf 3211591) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538930286629) (lf 136355548954736) (lf 33538930286629) (lf 33538930286629)) (lf 14698504387) (lf 57731273269289)) (node (node (lf 4228128799) (lf 10200743943) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 14832804037) (lf 1957999))) (node (node (node (lf 1122437) (lf 2072701) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 138548666662936) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260913) (lf 139103053766813)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 139650862661696) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 123710025212065)) (node (node (lf 101715094462601) (lf 3342703) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 14832738501) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 14362001415) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 122060287959190) (lf 132507192058063))) (node (node (node (lf 79791760533807327459983364) (lf 69826438225983) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174991453258285064) (lf 100067638165556) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 117108257235091) (lf 3277083) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 16644735096) (lf 7449600047) (lf 7449600047)) (lf 3837319128084159971336) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 13893198023) (lf 15906463915)) (node (node (lf 123705863938201) (lf 17046683655) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 119311441764553) (lf 62129722499121))) (node (node (node (lf 1286277) (lf 141304358969585) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 14228570166) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 123710025162959)) (node (node (lf 47832446984211) (lf 3244337) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 139652607492186) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 6241361941) (lf 15033475168) (lf 6241361941) (lf 6241361941)) (lf 136902151184567) (lf 101553901283135817486237712) (lf 13429788193594314162220)) (node (node (lf 55528894275619) (lf 1736721) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 9150562459341049888920) (lf 141303419117745)))) (node (node (node (node (lf 1204359) (lf 17249018089) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 92369177608216) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 68725987057741)) (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 12550758563) (lf 138550948364346) (lf 12550758563) (lf 12550758563)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3211601) (lf 18143619768341) (lf 18143619768341)) (node (lf 30789882642452) (lf 139654620758136) (lf 30789882642452) (lf 30789882642452)) (lf 6241787981) (lf 66527500738633)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 990910679573102740) (lf 69826572574799))) (node (node (node (lf 1105927) (lf 68726725247036) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666533936) (lf 139103322218701)) (node (node (lf 14295127719955) (lf 3244303) (lf 14295127719955) (lf 14295127719955)) (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 123710025113761)) (node (node (lf 119309428007061) (lf 57349) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 1695823) (lf 132506789388457)) (node (node (lf 35736342732825) (lf 15033171975) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 1777753) (lf 17114718439))) (node (node (node (lf 7379382255801213173892) (lf 141304358756543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 14228553780) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 3227941) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 486445941139210276)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 16040714439) (lf 130857723052202)) (node (node (lf 8264866511433774596240) (lf 11274616849) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 123709622509721) (lf 508967238012370992))) (node (node (node (lf 1679517) (lf 141304358904001) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 125356540198966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953832472922519257092) (lf 140202833862815)) (node (node (lf 87421443301523) (lf 3277117) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 136354475212896) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443753096) (lf 127558852591782)) (node (node (lf 12684861595) (lf 15436128358) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 132506252353743) (lf 16175177933)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956063) (lf 6376104027) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597587) (lf 141303956185305) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 105563317338136) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 123709890978005)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 117660629778496) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 3246879176145877778440) (lf 3211615) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 846777897163456660) (lf 7315628109) (lf 66528037642281)) (node (node (lf 12819112095) (lf 12482723847) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 51682952798230) (lf 13503584177088541540398))) (node (node (node (lf 581639) (lf 141304224653533) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292766964886405152) (lf 9298167940976811344028)) (node (node (lf 84672462880915) (lf 3178773) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 138551887888456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 141302345441441)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813353) (lf 6375989319) (lf 132506789159081)) (node (node (lf 87045020344130017658339344) (lf 15435874311) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187757) (lf 66526426882121) (lf 17114718383))) (node (node (node (lf 630801) (lf 140754602934462) (lf 630801) (lf 630801)) (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 7822230220957885309060) (lf 3227943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 128106595147913) (lf 57731273252903)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 53331750412361) (lf 1941613)) (node (node (lf 2885984291) (lf 12214255633) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 123709622493385) (lf 132507192074449))) (node (node (node (lf 385041) (lf 141304224686273) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 138550679928886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 131956697071716) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 14832378013) (lf 16644087928) (lf 14832378013) (lf 14832378013)) (lf 136902151184537) (lf 132506252353737) (lf 15906676909)) (node (node (lf 99517145063587) (lf 15301640209) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 122610379350171) (lf 2040037)))) (node (node (node (node (lf 73733) (lf 1024059) (lf 73733) (lf 73733)) (node (lf 88859811120685952419553286) (lf 123155503644696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 9371810785588751483038) (lf 121510733455565)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 126456722931776) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 436900846807679008)) (node (node (lf 119307280507029) (lf 3342701) (lf 119307280507029) (lf 119307280507029)) (lf 34088619008022) (lf 15906480331) (lf 128108608659625)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 119311441649815) (lf 17114734831))) (node (node (node (lf 1630343) (lf 16980353213) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 131952670539816) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 1826911)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 15034122336) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 9445746397716005126304)) (node (node (lf 32437539397651) (lf 10201636888) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558553) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 53332287234073) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 141304359002361) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 138550545711156) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 30238650343447) (lf 3244331) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 57181517430822)) (node (node (lf 2214830101) (lf 14362386518) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 11476983971) (lf 12885426193) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 123709622395033) (lf 141303419347121))) (node (node (node (lf 647215) (lf 141303419248833) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 14228602938) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 9371954918371161194702)) (node (node (lf 118209782145171) (lf 3195205) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 131956831289446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14698520779) (lf 66528037642343)) (node (node (lf 8117414157133615939732) (lf 17046741118) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150418326558640242840) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 16107044881) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 122060556427418) (lf 2072789))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306625486e8982f1be45d94c1585ae0252609c4890db5304632f85a6981f2eac4ba4c0d8cd2215a605c8071289302647188c39256230a603c1a50841301633985fe980719ec04a4c0190aa215c33e8b4e97ff1d6437b86ca97fb141c3014bfb8656110c1c84bf985fa11525fbc81f10362534209897c97e32fc404a4bf590022ef21e0c3c107212fce3368bee97e319b44318bef8f6a214a5f6c85710aa19bc5a74beb8ce22fa6282860497cf24dc4988403081610344a68095103e19ec4bc8865169e214a5f2c3bb07212f8e3d2885497c32d3c42e4bdf92da2f76115832c97b7100c59d4bd986b60caa5ebc5c50cd2169a5eac023003e091a5e9c6750b592f464a28bcf900e25625e6c2fd08ad2f2e3cf88529793141c3024bc78c2e17fa5dccbb912c90f361e68072978b0d741964bc3976225a25e0c4890b512ee65dc8958977f2e944a24bbd861e25125ddc82312f92ee62e285a70cd2197c5dbc97d104225825dacbb1176720144b44bb1804a008c3664baf8ce616b25d6c48f0db52eae3fc895891af24a446b4ba98f3a1baa5d3c0810a5e02525d2c02300420c3a5d1c4a9172d2e8623f84ee973f12642ca853b0db52e7625486ee973722bc484c92912112e6624884c4972f171c2d44b958f4a1fc25c9c8710b9619a43604b9187420c2a5c7c75f0ec2017a5c2c54f17092e363dd854f01292e2e147875497131e9c04a4b878f3a1d525c2c2db01292e0e433885289f705340aa815309f6006c141828900e613dc04a44fb829a054c27d850100e609fc04a4b818a0e0a3c00d4b7f8a3e180a5bec2130db92dee20b841501292de63d58b7790c2214a5bac0e901ce2cca5b9c14507210e261c48abe96df105c33e885c87130e243ff8af0955f02e41874389955e0e24146828f050e27d44d88967103620745798adb0a0e141427f801b012a01cc5b78155082e05f41c84b71872206942ff4b6f955e0e24146828f13ea26c44b3881b103a2bcc56d850716ca006c5b6c1550bfd2da6200839096b7038c18f4aed84260c72557c389051a0a1c4fa89b112ce2bb45578af3103620845788adb02a6053404a8b4100e61d2c31285510bf92abe5768389051a0a1c4fa89b112ce2abc578881d15b6054c0a68b65169e01cc2fe8b578a561d2a557c38915da0e345578b5710a92abe1c48aed051e0a1c4fa89b112ce1e1c5a7879f0f5e05140a7819f03362bac3fe87f500e6006c58b86db091211942d68471159e12445574aed936227d45ad8aed0c0a2b6c4108af3103a2da45784b6b8b5e168c5894b698722105c5a7885316af20c43a54aed96b60e24146828f050e27d44d8896716ae2b6c410881d15e62bc45b3874b0eae1dcc3b68ae915da2da41ee81a50826100c04a8a6d1536153433d88010fea2b3c52a8aef066a1c2418f86c901b2038c2338a1f08ca006c5a080c3016d2da65ad839096cf21441c84b5793ea26c44b3860316ca2bcc40d8af116ae189c0394b5b87120a344fa89b107162d6c5798b6315e2207456d860516cb19e433b809496c71ffc55f4b6190c22d763cf885496b70e241c5828713ea259c40d882115e22b6c1e2807316af18943014b518c4a01ca1c4c389072a26c44fa8b5115e62d5c5a787550e9a0e244b38b5515e2207456d8505012a2d6620a839696af2d445798389082e0e5a5aac3c516812d461c489f512ce206c5788b55072a206c57883c516a12d563a98b41078a0e521c4c9f51362259c5aa816f0712054c5a48b4f15e6206c5a88af116821d4a5a4c74d0eaa0ad428f807287132d540b789f512ce2b6c1c4881d16912d564fa896716ae05540a48adb071e20745aa8af116821d325abc9f51362259c5ab8153029a0e3c5aa874d0eaa2d042828af1012a206c5ac4b5796ba2bbc4b389b115b6208440e8af315e22d6c00d838f07ba2d5420984030e9a29b454d87570eda1dcc1a08aed15d21c2418e8b570d952d6e5b0838f16aa2d6c3aa4b6195b620845798417071d2d764b389b113ea0e3c0ce8b550e9a1d5428f8b5b00362d740a6850500e602541598b5f85ae07825aecadb103a1fd45784b5b93ea26c4283850315b602544108b59882a2bca5aac19d13ea26c44b382db012a1ed42a58af30ea6206c4108af115b605345a0438995b62074578882115e61d4c4fa89b112ce0e641c4816f07760f0c1e08a9b00e6295427e84f916aa053c0cf801b0e9a1e1c3cf87af15da2bac5ac8aef10be215a5acc34b0dfe1b741858b57841a078c0f04b5595b6208457989f5136202545a9c7b70e992d464fa8967103620845788adb078613fc0394b4f8f6e1ed404a4b4d915a2d2e02f8891912222825a4cb4115e1222e4458006968f141c3a94b45800e017c445892b113d2d0e38486ca96831dec3bc8072967f141459ec6770bf92cee1da8390967312a42d14b378a02119259ac83310ad2cce10b82191663001c040888f125a22b2597c8ad01012cb606c80b9016d2cae230874a965313b427585210af92c9e11380950142028c4e68b2586d204e2591c0f90b512c8611586ee963f296437f8a5a94cb0d2c5324b1d95861bfc5624aab963a2b3c2de8aaa963b16cc2db8aae96372c64532834b148d2c6619d834114952c5e58b8af916021bdc5834b17962e2bd437f8af6962f1be43848afe962b2b442d98ae896272b1c55d85b3157d) (ReplayFast.packedGroup 6 0x2841998351139a323e07c8138991b12242ca40d781ae02da645c7f10fe61e943be89fd0df227e2644c1ed061d321e1728248990b06d434d4c838fea2812640c7af10a931fe3fd8a0498fb038c2cb4c7b81b2165a63cc0a7014a1e7c3b687ee98ef0b943e54c758f0e1b6a1b5c0a501420dac1e74bf7814a0284199834517ed31ce2b187d098e3124436f4c6f814a0284115826c98db1e1c36e4c6b88da1b22634c46909161312633c0e318cb0f7c18f4c6384261b7a630c1af017e044a447c92d111d317e0d98b4d969a020262ec0e30b31316e14e8297086d3166071832098af158c3e44c55835a0fa421a4be7814a028c1a5833b17ce2782629c0bf061931360da869e98970e6c2184c49841a1b72623c34b18870e6c1854b95814e02944308b9498831cac3744c3f913e017a61ec40308a52fde13a822b13b12236395835913a1222e446888a97eb12442ca4be797aa27625efc70914012f562048454921724ac48543d588c2146c24343d387aa01b41e94bd186c60f3e1158274879b0f3c1e64bcf845e1baa5dec36306512ede2588bd49767149c2434bab8f521fc25a8c62716a12e962a5853f0fe1216e20587ad10b525c63d5856d0fe12546204885692830dcc0e58138888303644b88951181e11044a08bd1069e25141a18949185625f41998c25104625325c4c4a70dd12c9e2e485a892e311044a08c0f179e25141aa802300422f9c4ac49658f3a1ba24aec7a91711255639186ea888303645e88333181e2f3c4a2833b129211044aa896512ba16dc61e4965862224f44b285c912b12596607831101b224dc4988965179e25144b88bd106960cec4a889490b52169c2a6866b17ea02524b2cc0f164e25144b2844112aa16f44b880d90b5212245d2833b17562f7a593c965181e11044aa85bd01b22eca4b8c311127a0ccc1b88bbe88830c4449e8c4912b20c4449e804b01b2310c4a28c4b0272008c01084411882072c5f38950888325c461f80d9188625146258311127a012c09b80c7181e2e9419d8949164e11cc22084ea964f24c400e8b268883310c4a28c0f176e25742208c4b12e225942d98311127a012c06c813917ee25440d48c4717621a7c4b48555174125c6188893d01b2012c6218945189604dc0638c0f1262007437a8c53067625244b884eb08e62c9e5f8801a92e3310c4a28c0f18a60cec4a48311127a012c06c8c4b02722fdc4a881bf0dea24c4626896d0dfe2ef44b8854105fa2c9c13a4c5398862efa626c9371262129c04a822904ea0b3c3754bf7981e0d2c5d24bb798862514188893d0096303c06c89371262174c62681390b52169c2528199012a2edc4a88bf718a30cec5d24bb7926e0364188893d0ba6012c6268139026e05cc2d38199084a07446088669176d313e16c8274989b310c4a28c4b80460084199830e98870c4449e8c431893176c4ac4c43862224f41b8804b01b2310a623c63f126e24c40df81cb12ca192c4be8853170a215a621c13701a2256261fc7311785302e1108272888311044ac4bf184460cb25d9c5a912aa122462189550e1e2eca5d5c703188511065e88c0f187e2fc45e88333181e0c4449e80d91816257422085db12aa201c4a2833b17562f7e5ef8948988b1bd43774c43804a007c2624441981e302c4ae8bf117a20ccc06c8807128a0cec4a4844112aa30f65d58bde88832f44607880708822512605cc0b01b20c4449e85c90b5212245f88c0f004a007c6218955098a1c3c61e4c4397a2303c220c33b12920d2c4a88333062224f406c804b027211041954bf192b216bc5e88c0f062224f45f8895d0b6616dc4b289551882012c61f4c418666303c188893d01b204e409b81cb01a225441a5894497e32f446078bf1187f25041a78c0a97e303642d785a90b4e15345e88333181e0c4449e893712622fc4358866b026a0254068894506960cec4a88bf792922fd62028b27065d2fc606c85af0b52169c2a68bd10666303c188893d126e24c400e89650b7a2554250804b027204dc0b9819901a2031c0e88095128a006c220822106760cbc4a44bd58f4e1ba25dec6f50df213bc23f8968977708343794bb989121bca5dac20d06392eae012801f0e062e624bac79f17050c4606c8bab12ea2eec071894906220d641a88941128a2ed45e243119776038c4a48bab12ea2ee406c802300422ef45fa897d021a24dc4988021003e0c444a8811912b206d44b28bd517ee106c20c8bf112f12fd6011802110362fd44bc4c179162248c47a431188122f644a280230042007c1888119073206a4195833106c608344a08241048e0b7c38b8c1708a530f640189689877124436d4be786220e9c3ff897897ab24dc498801d06560cc41ae820d128201345ea87170e321c4437a897112aa25a42eb857717412eee5d5897501b225745e8833306a20d141ab8945129225446128bd9129a2f9c5dd4bd1804600841878bd0982f21bc4b84bb5845625b460b8bb4979b0db45fc48b586da2f3244ac081112a22d261cc4350f8a1a7a61bc5630d3d30d61ee832a986705543024c1f8c7e1a7a5dccc1f01b225745d589750b822ee2618c155072d1dfe3bf8072985f0e9c2184c2d8c9e2122615c40917b130a63c486da984f1e2437b86dc984b0ff41954c2384561baa610c4130721307e2dd8c0e983b19ec60dc7b910a5)) (q (ReplayFast.packedGroup 6 0x83461280d91aae2aa438184911a5618fc42e87870dc1355e6388acb06c60ca41158227184a26944f48d570dea2c7443782fd08aa25c40ca80949aaf31c45658363065208ac5618223041a309406c89a513d2256c6a3819b034603ec610885d00360ee41db878700e61b8427e84711aab12242324d47934a27a45f0863f0b2d31c61b1832904562b0c63887031a8e2aa2638c363065208ac561820d1a8e31c45544d4786c630941948d470f0e08ac5618789158a0bf406c87371aa6354455f4d5390fe15dc3f84d518c96165a6a5c3b5167611341c7819b02d60a1c04a8d4900e61dbc3a54d4786c60ca41158ac3184a03646a586f5163a1be438182fd15822aa42cb89e912b6192c6a38abf039221fc2bb8d4f8efe1fca6a6c47509d5352e62483289a9313e4281807300360ee40a483909a8f27a44ad863f0c96194c55f8abd10fe11441dc83b700e615d430c86be9a030e5c1c7816f1691227e199833b149e0ed42264781946608a456182d105b21e0456587891a8d1e06519822915860b4416c820d1a8e1e046388aba8f030b6416b885d0cd22afc2de87150ac61e1c4d289e90cfa19ec04a82d710aa0b4415c8673157a18fc4f389591346329c34f860d0c1618245648865152a06b40da878100be227c450892b125a22ac44c80810a72131c0228d010e991e0617187810fa1351e3e487818eae1d323bfc7810efd35163fa8ac89a8726944f4882f103a207c3038abd14fe17fc0a98b4e9a830b9c69fc08119e6238a69eca9510ca2b244378ac50f0e2aa44f389a30dea34f4519872b0e622b0c56087590d961b2436d87c90f96116c298829705ce126c47189059256241269ec2131a771ebc5614d398f121b7269bc87310d634d65648d3390362b2a698c22b065134be3868c769a5b08c41984d2b8922166a694c0e30b35349e25985410a9e1fb2692c411170918be317863100e5348e324869f1a4314c42ca4d1f888610e41944d1d834a107a68dc6f90dbd346620380f50655345e29285789a2b0f7c18e4c15807a3052689c7ad082a2152687c2f30f5a1fc25bdc09516f619f442b4d0b93820252679c92b11553386320859499bb1e945004cd393fa342c5068cd319ba33ec3518ce119e6343a688c341063d343e504881f0f5e2774686c85d10a6100c4444ce193fa342c5068cdd141233ec50286a30146028403080650f4a217442983dd10da21bc31e89e1103e277420989d9100e162c2c0834113aa0e9c1868431063e043c6704d0b99ba206c50440eb810203ac45889231181342606c85989a0f104c1984d0590be214a681c20d0dbd34063ab8cff85ca1f4267ec6f70d9133ee3fc89e899f3217c6664cf78dfa327259cc5c7167133d66698cf38c2e27a2678c33b063d33be06c85ac99db21b45e54ceb93aa33a640389e899cf02d41c84cdd99a618844f44cd587ba10d2669c6a3014e028c030806513e2334c66e86350c7633544108a0c99cb21843d2885299bb1ffc66e4ce38dee30a264bc5b1192d338606c81331399337e05380a50eae1e743f64cdd93e2336e40e8a089967010c1234c91996632444ec4cd98dea1c544f28ba1814e02845d04cd78b6212442b184c299ab218c3604cd38b0227a2668c31f16ea0c72457c8af0101333e2488598999b1ebc4294cbf90c22f2a645c0a7014a1bd46454bf786b22fdc4e84cbd90ca254265cc0d9063d32be1478396995b1d643644cab8c0a1d241cb4c2b8f3e2222351c9e90d4632e2352c0d90b351a8e65f8a09195e32ac0418985199a278435286a3195a27646158105016a32f2656c9e9195627b466689e10d4a32b435189cd198b18fc63e4cbd88122cec66446a38d4a33344f08cc5140227a431f860701460284068836f02761a8c2ed8cbc995b028c05085af0b762734068836f02751a9665589ed195a27d42d986a4995b32fc50489e90c2e20744f846a5999a27846578607197e1a9465589ed198a280431f8087010627d43408ca70d3617dc4f28ccf13b232ac4f689e90c7e029c05180a10b2e165463e80d9091227342ed8cad0265333e50489d5103e27746678365139a30841cc8597021e0c32667c409014a028c031806108aa333c22646a593aa33344f08cbf195627b4657863f014a028c043808300c60184199833b17ce2764352884f13ea1a0422685b30bee333e1ec8c7b17f533363038cbf1412331450089e9199e33344174ccf8eb232ea662ccbf195e32ac4f4808701063314352884f10de1a042fb8a0900c6018440383db07223322660c0a7014a3302663c41310a9331630389e9195e32fc66389e114123314666c3a71997201c4ea4cc79412331c2018cc9903e2772663ca09014a028c2298399198b029c052882f19871d5c3cf87ee99831e7c3f84cbf995627a404380830c4218ac3404cbd93ea329c4f24cbb900627e265cc7f9140932de3de874a996b0f741cc844c9967028c050833306760d144ea89cd0b92034409d4cab995632be6578a091963206c5064caf93d2021c04186210c561a12656c58909cd32ae4f4866900c2019433987ff0c7132a61ee831c994f158c2de8698994b122463a4ca38f9632863c3885498f3218463c4c858b82321264fc1ed0d9532760f686cc99371c843f84c998eae1b225cdcb9b0101325e2b18698992b07b41854c9381f20d9409c4c918146) (q (ReplayFast.packedGroup 6 0x300c4258b4f0b5a169c0d3814f0942133400d81f90da52e063988805149e31b453387f7158e0cec5c08dad1b631ff469a4daf8ae21aea6d6ca190e621fdc5638c6d14ce2014527833b084a0e0c4f389a313d2210c4378871158a35345f0820d06420c7406f8dab8dba36a63c5878d182f020460b83f89703174c0258137027202e4225830f03c609da473cabb134a27a44738b811b362b2c6d08da7958a0bf46d2c44f1b470eec6b64da193d2256c3c4881b15920eec227845105be0bdc3e58757108218bc6cfcd690721366e42a88570aa219f43348b7b05e2113c22a83b9039d365e39c85d110312e06473874f157634dc5c08d9b1596360c69c8c29041a12246cb8ac113d209bc0f186cb0eb22b246cec3bb10f235326cdcac1134a27a44378865158a2b243ac8d851b330b7c17887cb0f0e300e5b78c0310b92e064f48737158a2e045658c29091216a42e58881077635346cbc2f11b2b16b46c8c9a513d2364441080950cea2af26c9c28f071d364633888211579361e2a8809497031cdc5628ac110ca2b245c08d8590ca21c44f48d4d1aef0ed44044d4d872235a42264b818eb20b7c3e587871aed239e560874f1576256c2e9804b027206fc4738d851592361c55d8b811aea2b2a473c5d3009604e463686d5134a112c22388e70e6e09d413b81db04722ca6168838e91cf174c0258139089631b4533842513ce25645628b2915961e2425e823b1ae21d6c3ae8d391852083410c848904da078c366846708b611bc27389010aaa24a43e788e705cd2ca609c81bf10ca35d45644aaf81660e423a7cc6d14ce2aec4d289e912b603643a78805149e2ca456587f7158e2abc19d8321041a35346c54d8f914223345c781f3017e0c3a6c6c3991b13078c1854d4d8e6203dc2e9804b01e609d413982f103f2025400d84a51a992abe3988c6d14ce201452780d9155e286419c8321041a2f844d28d7e955f201452787310ba6012c3fb8ac706760c84106827504e6112c0f18aaf02752ca639889a513d22ca442a88570cfa19a433d8b7b05e20b64227845504ea0ee409081ce965331b45338805149e1cc406c89a510d621c44378ac706760c841068b2917c235fe67381031af7066c1c84be1873211146bf4b29934a27a407b85d300962f8433d85a116511d3e63689a5158235ec565874f1b12362e6b683bb08a2339c0ca81029b131d3c5608d7b15962aec4ad80f7009636145648b811b0f2b1417e8737089e09dc13a83b5076e076c1044d858096174c4d289e912b60eec227845105e20bdc0e2809500e612942b484e708e22ecc294884097031e243ac8d708e9f2b046bd8abb0e9e2e026c1cac51b0321dc6b64d7f861635f60f1826e97032b2c6b683bb18da339c4108abd134a040c33a819b17020e4a3a7cc6d0daa2aec4d2895b0ba6012c0798d7d158a0bf439b827704ea076c00d823909420b4416c84eb09da0f543ee874e970326944f4895b10422af41438b51170217f26becac11af62b2c55d85d301ee26944f4895b1a662b241dd8831071e30a4147828d050e122404a85a30aa235243a54d7b957626944f48c0118da299c55d84bd084a21bc4328ac515921d6436581e31af21e1c3e586dd05be0af41068d3d04dd35e64328ac91aef2dbc6ba4d718d961f2c36e81e31ae135d64d289e9103a2af45a78d738ce621726b8c2df1adf08341364d6d90362b226b5c5770392353a6b4c19302d6073a6b2c04b0396177c09c4d61958e2aec2d78b130b76286402589409ab31b243e4846718e315542734c6d86c627a4194822b158631b45638d6518e21bd46b087f710322b0437d86f715522b142ee85e105fa35626b0cc7106c60ca41158ac318da359c5634c719aca0d8c6128c6d158e27a44d283290446256c69b8d610fee31c4562873505fa206422781250ff605d41db81cf04121774027827698e30d8c6128329041a08ac5618c6d158e27a44d2822718e234e45654d6586c630946368ac7065208ac56181951ac2359c22a82fd1ac9359e43d8d65958a358e37b8d5a9ac30d8c6128c6d158e27a44d28329044e31c4565822b158634dc22a845105be0bf456283bb0f122b243fb8ac10eb21f2a6adc7f71581356622a844f02ea073a2dcc5af0b6a16e455f8aa910fa1ce440c4c7190d6355a636c3630652088c1138c25134a27a44ad880b18da16bc6388abb162616dc2dd8aa9143203c40258d190396006c09d8095093e15ac2768257089a352e1da83b901a931c62d789a513d2256c07c810101fe286404a801b0b8212ac55f86670b4531b66388abb06c60ca41158ac3041a356c554870318da0d8c194820d04562b0c6128101134a27a411380951ab22b2c40586dd134a256c1b183290446309407f801b13d2089c080809504562b0c3c48ac505fa140c6a5874b0ed61db44044d5b98e22aec4d289e906c60ca41138c25020202544ad822301fe006c255822b1586356c37a8b1d0df20bf4560847508ca2e94280886f157a357e4108aca9ab70d8c194822b158626946388abb13d2089c6128101012a202c1068d5915961b743c38d5a9abb140c2324d5b934a27a41b18329044e3094080809512b6088c1158ac30f122b1417e87370ada352c3f887ed10ee1dac4044d59934a27a433d8be09aaf215442b855103460252638cc7115960d8c194822b1586) (ReplayFast.packedGroup 6 0x16ec18583211ae2078c6b745b998da299c50c844f076a293c19c845503520e6407187390b722f846d6c041022d36661008c6d14ce13342c88d9905be0bf41788ac51b56355c6b28d611a722b0c3958db308a20ed41dd88089a732afc4f38959134636b45658d391852126424b8b75170136b64f389591346215442b87870c7e1f3c36e86db0ab6125c5ba85969aaf08046d5804b099a26944f4895b01b2355c5658b811a97177c0e5813b1a9611426d5c7390bc220626ccc04b040231b453384cd084a0e0c4f389a312b6113c1cc83b5149e3664563833b0616078c13b826d0e561cdc1068ac3158a0c8469c831d01d236aa6ccc7391b592abe0ee82088e9f012c098426983521132100c74f18da299c266820105fa0bc4225844504d22b043fb8d9915962abc50c80e3170236a643c8d34955f20145278c6d14ce2b1c19d8d65155d36666368a67099a1d3c100826915820bc422287f7158e16446b08805149e0cec17e8ac508960b7c212838313ce25644d1884310ca21c45648abf155e28642f280e306420c7c1618d7b1ae206c40d583f911e223dc496891b114222cc5c780810f9614d43e84d7b841a210c398838313ce268c6bd8d859586360e3d786ea9af735443e786db0aaa12242764d519b521b640c7859a955f293c39889a513d2256c025813101720c3c0f1827318ba08e4557801708ea128c06a84e90dd201bc2a2857c98bb077c1c7426984020bf456282f105be31b453384cd1a6e09a450c80e318ba2ff66a88aca84d313343a7820104d234dc2c88d6105fa2b14222844b05ee0bc416f89a513d2256c0258d6502622afc62e8acb110235ec1068d391586089455784a30dd21ec44108095157a2d440a98bfc955f2abc00d4d7b98ba2b2c3258d7b15863234377426984020bf456282f105be1d3c6368a67099a1cac39c8269158635ec55f88711aca2b2c50c80e31b0935ee6368a6718ba2b2c3258d850f1234e418d884898bb26944f4886515921d643e5878710ba2ca65b2889f903a2af2100cc6d14ce13345948731100a293c1008399088e1fdc44f4be19b1209da100cc6d14ce2ca44028a4f0e621d3c266859113ce25644f4895b089a06a43fb8ac71ac20cec6b8827704ea078c100820d06160c3c190816501c6039c50c80c1038a22ec03989290a16228c02f83ad1b311bc63788ac2965331b453384cd15822ca462e8399076a0eec2238a4f159235ec44fcac7113e0c2c5f081e3041a09dc190804b01c628626bdc86b1a6531765608b290e9e31b453384cd0b2211340d48c5d158e35846b8827704ea078c6bd8acb1b06083469c8ac3045236cc50c8d9581c636526d9c9a513d206fc04a84a70f621ba26bdc86f10ca2b145648d4d8eb21b2a62ecac1165227a44ad887d1b5a3532594c74f18da299c2668591097a279c4ac89e912b61cac39c873715862b1c6b08ac516520e641da83bb0772111c1db8a4f1592227c0398759061a0c2c28586c9105e07bc0b3805f114a228c4918929117a24042378005092e31740604b2998da299c2668739158e16443a78d610e6e2b143958ac313ce25644d1844d035235c45948acb185234e424c849716ea3612594c44d035221944388ac916522afa6b8c041009628640718345022d2ca63ac86cb03c626944f4826d1ae21e1c42e863f0d36182c55e8b2916c91d3e63684cd0b2226943a784451af51d3e6368a670e9e2014527873101b213342c889a50fee2b1c19d8321041a09d45f0804b089a0654084474f8e9e11144d284cd0b2231b46bdcce71af6042a3a7c74f1596269463684cd0b2236cc6b64d4b8162352a6d9c3bb089a339c0ca810a9b5b012c13b82750ff636b22dcc95b0b721fec50c804b04ee09d46d6c1db04120ac4152838e8e9f2b043a780d918da299c435886f10ca2b1c5628ac90eb21b2c0f1826f04ee08340258a191b2b0d141904d8b8f5e21726c2c789170221e46b8875915911d3e6c2874f1595361639c80d9099a35465c08d4790f235b25c0c591157e2c4c6a8474f8e721cdc562872b158631b42668591134a21944388ac916261d643a7804b020e042467381a30732350c42e474f81b235c43c3885d0346351a266cc6d14ce26944f48abb099a2b0c254872b0e9e20143fb86ef149e2b1c10682290676239c5c08acb064203646ca48e7934a27a419080d91b651d3e4d28abb099a2b0c254872b13d21d3c5c08acb11ce16a42d685d30b9636141788d909b0b113c22a83b90332073a473cabb0e9e27a44d284cd15861cac5c08acb18da12a44ad88e705e236146c548e789521cac227845511ce0ed41dc83b7032a040c0e780150b9608242d1826f0cce08a404a474f934a2aec2668ac3095227a43a782f11b5a36ce2d68db31b222b2a6d9c84b180536b63a7844505e22aec2668ac30e5612a463689a51b0a35fa6cec20d064136164d289e90ba6012c07b84ed012a150c2d1474f9576133456189a513d21d3c56588e71ada27a46ce48e78e5612a42e9804b04ea13b411485a90b4603dc2a180948e9f2aec2668ac3134a27a44358d850e5612a42e9804b04ea08a4601884b0b45133655d89a513d21d3c4738731099a2e046d84d9b903636663fe8ac8989f085c36e4b8190aa215c6cd867b00962dec1788c4e899b2e046d882fd158a112c1788731134a27a44ad8d990eae)))) (q (q (ReplayFast.packedGroup 6 0x113416f82f704ae1f443ab838f0e960a3c6a486f31ab3118c2594c758f122b0c3c380d7158e080455485bd0ac626944f4895b09f606a463a844c9aa32d941c844fb934a27a44ad869f0d4218fc3228607157a17f42ff84fb1a01229e02f891b114d34ee3c08d329947194c2ca4c7585e2095c37984b1095e02546808391051e2d960a7801a8f030804554886510e22b2455f88d115761e043c387af169f30ec561478181ae2b1c1008aa90ac608ec4d289e910ba18fc653860b157a2d941788781174d23466368a6701ae2b1c1008aa9157e16f42b1823b134a279c4ac89e9180221743c387c90f9e1d643b0875f05be2b043d78b4f100a2b0c5278c4f067631d41cc830b061a07cc468891b114e017c308815f0d4131d622681bf032a17ac2d34c018c7e19cc65388ad8c162af2455c7eb0a4a1fc206bc7f5159234cc69b80d7157608044398aa890fb066422a487390aa34ec2488c7510a9167e0278397155e09da06bc0d707eb2b2c3fa8d6c81af035c4d289e91801035e06b8201155221ec439887d158a2b2455f856307e90fde10680d906410fd66ad825f8eb21f2206bc37513d2256c3c38d3701ae2b1439a82fd0fd6113c3f883b9076e149403940d78f0e21545658375134a27a44ad878915861ca440c87fb0dd21bac2e685d50b3e340425782251ac20e2c00d83b901ad08061008375158e0dcc50c836d149e31b4533825f0476109425e8333115a2b2c65180e30b760c7c4d1895913ce0fd41fb88ab0b76165a455c64b0cae020445888ab124624ac46488970092045408b80bf0371350e4f48b72994731b4533820106ea2b1c1b98a1904be22b45658da3143222b46518aca998b366c5604ca39576206c5f08ac897fb197c2d148ad915a16ec473488f911e001a5b9cd9f08a5239e6628856915b26944f48c011575097e6368a6704020dd41b98a19115a038c5fe8201066631b45338375158e0db45278373143222b4071831f064216ec12f8ac1084a0e0c437886510e22b145648abf11ce038c190820d15821cc46c280e3063e0c8416185bb0476313c63e884313ce256431f864d10ba0fe465188f1125a350a473c86f158a210c1068731084a279c4d187871aa235ba456c20106e628646368a6706da293c22484430666097c560873115762dcc11d88e7158622b46d88ac09807350c173892d11c91b8619086e101b212242d548ad884a21bc4328871158a2b244568abe91cf1cc425486ef041a08a447348ad934a279c4ac89a313d2313c36e820d0432300c4258ca30ec22d3c0c08d43125a22b4472808105ce156c3e74d438ec2363a651c9e712b2350a601c9a513d2300c5d3c28d05b92dce3788acb174e2b143c389a513d2256c3b5874d050e1fb414685730ada01cc5b980948de31e1c6bc425f84020ccc1ba8ac718da299c1b68a4f06e6286411d825f194616ec0718321063e0b0c3788bfd084a279c4ac886f10ca21c46ac8ac515922afc42587591a871f2c3e48d430ac20ebc1d68d6585ce224602f889111c91bc610680e30f0e356456588470b36122436c86f09ab3331442e4ca39946355e5628d3d90de21dc69a4d3980be11bc451890192522402651cabb0402110c2dc8acb1a6a2f864108abd134a27a44ad838f051a0a1c6c88b510bfa13ec2ff4ba78f0e1e2460c8ac28b730ccc6368a6706da293c212823b13ce2564432887115922afc3ac8d790f0e212c6a187cb0f920ebc1d6856100be228449688e505ce09ae15f82bd0639097e100833306ea2b1c6368a6706e628641c1872b0e6e09ac5618ac504be16ec0718321063e16e456588450b2d16e650c8ac70b76164421289e71346210c43288711aa22b242f286db0eb212246ac425f8e6e2b143958ac3040231b42218373134a2aec12f8acb185212242668d911afe16b2266c28d071d097e55d872b158631b453384bd084a26944f4825f18061e1c36e82191a79097e4328ac91576023c6ba420197c20bf456282f705be31b453385b91a7228643988201099a27a44ad87f7158e2e9c12f8d57035211441dc807308fa368c3698acb0eae328a5d3c4bd0476279c4d189591a72286426685b904021fdc56385bb18da299c4028a4f0672038c3988321041a09cc0f1830b073211440d481170092225c49588ab063e0b0c5f082fd158a0bc416f8425134a27a46b28acb17020fdc0e18ba69acb28643fb8ac70b76164442b8d7b0d5617925f0cc6d14ce16e44028a4f1a72286419c84cd0e6208042278455073206a45f08d570fee2b1a6abc5bb1ae1352e1cc838e9a73256c1008d4b157e012c6368a670b7220145278731099a16444d289e90fee2b1c69c833b1aca0bc417b8d571b0e07140df8073012a11f42b484e90912153c42a8acb0c9616526c3c4510e9e0e6405c830c9acb113c6c6827691ff24b447f4d619b3e11426a5c04b1a96359269cc04b12b62c4c6a58d608b732b041008c6d14ce13344f4895b1b32286407185b905be0bf417882f7158a36cc56383451a722b0c3958c8115962e046c38da190361f2c5648757077618bc4204d878f0e36743754d3994322b1c2dd8c6d14ce26944f48d391b422b2c42a88570cde361a6d9c2fd158a0b7c10087f515921d6440d8ca3159535be3758ac28b7331b453384cd1b3228640718201089e11541cc83b50352293c19c85b9158e) (ReplayFast.packedGroup 6 0x7e455486b5158618c406b877d0dc207e455486b5158618c406b86f5134a27a44ad8375089e11543fb87fb076e2b043858ac512ba064c0df859e8dc307e455486b5158618c406b86e10efb2b1c38a877c8dc307e455480d71ab61c3c3858ac710f62b1235ac0d70e061bec5c041f98f022b2c6d189e901ae1bd431886b50dc22ca458e8ac705fa2b143848ac105e207e2594c9e9134a18c435a86e108a62ca456580d70dea2c74563879d158a1c246624b298f762ca20fcc9a513d2256c0fc4b298f7202540cc8856963b0dd422888191b5617746cf477d8f3a2b12370c6b50c621e743be88711b5107e60fc8391071e1d143d8828f0da6025423a8b6483f307e412686e10ddd1df669b8ac701ae2b143848ac10efa1e0635a87af0c611df63fe88808e03012c09d46b581ae1bd44f4895b15861ad438083b9076e01cc3be8ac7163a1be417e85731a9e2b023bec6f51ac62b1417e85730ede1fca380c6b51586035c37a89e912b61c045638b1d0df20bf456084531ad6113c1b98b728e030dd4601844e8d6b035c35a8ac71a7a2c7235acac31ace035a318c0d70dea18c43c08aa90e022b0c42a8acb0d6a2b1c38a870f158a2b0417e87eb0efa35b235acaa90dea27a41ba87f710322b04374870b158a0bf43f587f108aa1ad42a08d168e03035c37a89e912b61c0438186fb158a2b1c56082fd0fd60dd43bf83b9089d1e063c083bb159218c45bd478181ae1bd44d289e912b61e0417e8bed18011e0631880d70dea26944f4895b089e0dd456387811651300e17e8c01958a035c5618b1d0dee2e02439c7470c0518c606b8d37158e18c455487151aad18c63188acb1b4621ca3c0c6eb04521e02439c0d71802256c4d286f513d221ca600c631159634dc56380d71b022c72318c86f10ca2b143188ac897db0bc43c04be182d611425c7c7150e162e066ad8ac696f721546994b298dea2b0c58e86f90fd61dac5604873871e0a343c0c38f051e1ba4370c4a709463542318c7bf01ae1bd44d289e910d62b1c58e885d0dd608a459442698ffa2b02100c19f0721035e13489e912b6035c1b98201158a0bf43c08ac90776114c5b981c916f5099e3b7877100e508061008aa901ae0dcc1b68a4f18da299c19986e104d208ec4f4895b04ce206c56483bb10e62afc5bd81c90c62114c42082df0eae1f2a5bdcb41108218bc27dc287071d099e06b83730dc209a43c3878915861e0456484fb04ce094c37544fb877627a44ad84531a8607245a0874d10820a1c31740d78dc209a46d384fb157e1b8413489e912b6035c5bd82df05ee36825bdc6e104d2369206bcb7b149e13ec55f826913d2256c06b82f70f022b241dd862f08a221040e48b408f03206c37040d78dc21e245618c6d14ce035c563833b04d20804227878107762aec6b0871f1aed2dee3708b4f9036200456444fb8dc209a427d8da691cf33cc04044fb84022aa437082690ac613ec3e782df1b4913ee06b8ac704022aa42de85630d161b8413489e912b61e1c27d82df05ee1f443ab874b10362b241dd884108a205dc28e8b510c6913ee22a81a909f5228627c874a8dc32b2c1348c6d14ce035c563820115521b841b98a190b86228455f8c0d11ce2aea468c66310ad22861008aa915961b841b98a1906da293c6368a67066609a465089a513d2256c027823b0d1621cc56282fd11422aec0718321041a2dcc1cc830b03c609c43928b4e9143215c689867b16f521ce3458a19084a279c4ac89e90ac61f243e782df053609ac17388e5125a22844398ac907762dca439c6f1171d1b8613486e1157e26944f48bec8f0326944f4895b089e11541cc81cb0616286402781e301c6367413646e181ae2b1c1348201155216f43c087570dc22b1417e845503521e7c42c87ef0c7e155434f46e184022aa406b8ac704d21b841dd8ac90d1623444398aba8dc3113c22882df05fa06a43708ac48f03080455480d7158e16f4134878116ba2b123c0c56318e61f2416f878708aa21640d48c1e8dc316f42b187cf0d3e1e1c31f88588db31b6418e426984d2355a2dcc2c7058a0c72134cc6d14ce035c1348373143216e43708abb1a8e038c5c046e18b72035c13484431a8e1b82378c0bf075e0c32370c8430f7e2f8444045b981ae2b1c1008aa904d20dcc50c85c318da299c19984250706279c4d18acb10e22afc2b185b91576038c18f832105861b843268649182d1b8634f859b0356123460b45b984022aa44388abf0ac609a41b980d70bd621945648ac7143231b4533836d149e0ccc212823b13ce25642dc86f118021f3c3e4885d05361ebc56186e1189e0864601426981ae08045548781159634ec55d8c751a8e2b1c2db8acb0f7e2afc44085630c960eec3e7869f05be09a263ac7811596351c3c08acb0f122b0c3c380d7158e08045548d3b157616dc63a87bf134a27a44ad8abf1102158c32583bb0d3e06a422682df05ee1f443ab838f0e960a3c3748d491ab134ee3c08acb1a762b241dd8be09aa3354404a4d61934a27a44ad87870f122b0c37486eb096212bc1148225012a006c33581c3029e03f40d34c7581ae2b1c1008aa90f022b2c69d8ac9077621e455f85bd0ac631d43e782df089a06a434f864b17c22aea63ac0d7158e080455485bd0ac60eec4d289e912b61e1c3c48ac318ea2aec325869f0352)) (q (ReplayFast.packedGroup 6 0x369e2ae86989b4b0b942174da381f20caa0f4c1e9061536861728347085d367e45b80c09b3b1bd43654d9b9176228a6ccc563098d364604f809b0d3d27c64f88013001e00444894d8f904620945734d87917e22ba6c2cd8506aa0d2c5154d8594620d3c5254d819b020d0c1a78a469b0328ac19d8a2c93630e6c4d84d7f9046208454146459afe191456d8653159d1916322864b159935fe5798ad90c822b9a6bdc2810ea135e633d867d002535de2a1854d09d935d61ef839d085d35c61478d00942715842ad8b4c941f283c51683591425283e1a28343141d35be57e8711148935ae0cc81ce9ad30b5416c81e09acf08bc3794d63851e099c3a64d6184ce1d2a6adc0930a921d544d082909ab31c8c3744d578a9a15242324d51807e00ec2d44109834604226a7c54d097535260cf815698c7010c2634683948a2c146318a788cff1a0c048867e9a8f023404486869a8b1f543ed874a9a87207c40d8a909a7b068c0824d3b88f6139a5c0ca1b170134de0d1810a9a571c3438b8af880a30284028433d867a28b419f8a0e867b0d4c19e8a129a4f0054168829100c6003a50fca6f1372291a50dca1b159e16ec50f49b58d46187c4da4d25903a346640f8a829a2f0a8c3a64a1b8b66170450d4cf3931216cc4cc4cc59226182c4c44be58dd61bcc26a874097032bbc56a85b514492abe014802d0b1d272652a8a510b6629724e2c06f02ad270601f803d0de526f63a589a10f09080e0ee8202937307b45c849b58bea188c4d0807293630d1c64a49ad87be0cf421749a98a0e11924d0c74b05521d52101c2a5040526761ef833d15d907ae0f586ca803725cc00d499992be26824cac95b133926464a98998931b252c4ca497b92f626424c4c967131926164bb8988930725fc4c2496392ae260a498c947126124b649f892c925725bc495492992d624a2491c9431245246e4a7891a9227258c489493b87fa2f9204ac93b012923ee49d88fa91f324e447c4039804e00e2017c933005d23b600e88ec934b00ac557493585922e02028c02700a10136013804c809f009c02740478132011a022c0990089012604c8048808f00c4023404580620112024c0310091025649a80948027004c04a401180220252007c00f0129006e4de801a934326a400d499d934a006a4ccc99d003526564ca801a9323271400d498d9362006a4c4c9c1003526164e4801a9307268400d49319322006a496c989003524ae4dc801a925326d400d4923931a006a48dc9990035244e4d6801a91f7261400d48f99306006a045c08b00350226044801a807f00fc00d403d807a006a01cc039003500be017801a91db24c400d408d811a006a01dc03b0035017e47d805e91d323ec47c48dd91f623b246dc8fb11b5020648d8080914b248c45248939246224a469c92311d12276491889c800f24a400348cf9252233a45fc929117d22ee49488ba913724a444d48cd925a244a45cc92d119922ce49688b8916324ac46e48a99256234a040c8b301012296458808080bf22a402f48a39146017a449c8a500bd001e4498006994316dc6954b7580662dd2599c0351665322e01f8d2698c30d246304bfb88262fea63ac3791b5531b601f8d2498530d9468c4c1f8dfa327a60bc8611915216e437885a97cf0ccc5f34b8d807e2e32076c03301d90ba604e82e8836f026c0db41b9813606e2060c02101810b9e04e82e683e3008c0f841f3804607ca10ec0350439086e01a821a843f00d410f449b806e126a24ec037093911be012846e8acb027c2b24047803e011a022c01f0089159e04f85668093007c0244aaf854a2aba5c0c0a51701300e0538d1686d71ca41b54bb3805a2eca25dc03f097512ce01f84b2896f00fc25b44b9807e12e225ac03f09691216016848480a300e4028457f814e15fa2bcc0a70af115f6053857c8af7029c2bd40d38052034a06ac02901a90c06052830085ff029417f41cd814607320e9c0a303a5013601c804c809f00e402741cf8146073a5c2c03f1709040e01d8102820b00ec082410980760422083c03b020d08d601e8234821700ec0854481805a1202181c0a50605082e015820a83a3028c0e84239807a08e211bc03d046d121e0168486890700b4241420980560822102c02b0409081e0158206840700ac1014c01814635a21eac02d07a92fb62e685a2971f16ec63e4b8185460c0a5bdc1b5069210c25b9c17d0c7a2d9603883da8d6b012c09c46318ad2139a2cfc4b10de5035e31880d708062b2c4d289e907fe100404a859f159227a44ad8821157a1ec4282874b0eaa2d041c686270c0518c635a8ac301ae0ff4533840315960f742cf8ac90ffa1fd44008ac1158e293c37c833b063e03645b286db109212242c9863f0c612d9606b8403159626944f483ff080202543c388210eda2af4594c5050e952c762a885430fe11ad635a8abf1586035c2018acb158a1e244d289e907fe100404a83dd0b3e2b2442488210c7e2af4282861b0bf91ad65618ac5163a2b1c06b840315960ff453383dd0b3e2b2459486b515812ca606b84031b612c762cf8d4492bb2ed437547818a0a17f23bec5050f621d2a370c5050aa51ad63c486f91002293c19d8c2910920c7c244863f0c960364318c5ad1575167e06b84031a6507e619c8b5a81af035c0fc8aa90b3e0bf45c78ac48b3f) (q (ReplayFast.packedGroup 6 0xcd41828939126601a4033801d104e0e9c37883db06162dec62d83dd07be0f9c1f4891b071e0e4470d860f198a2d2c0a98f1b165d386e0da85c1127224cc00e8c85105e1a842998e1a9bef19246fb4f1f8eb220ba6f5c87b1bd518d631a897f1e3b206c7894f1b8a5e3c22287c46d0a1e130a78cc3731d1d3c360168029001a002c0048f0c9e2b3c544bd43b1876223be44988ee9e2f176c4ad4f158ffe2652789c00d001600244bd8f118ffe256a786c58f13293c1e3fc89949d1f00a40138e8e9e0725fc77bc823129d18d631a8f031dee100c205840d012a002c6ad4ef79e0e3c0c31a8f0d0cf219dc04a8ef7051a0e5c2fd87549def0024005800d1ded3c3e40f894e9e1b0024005800d1e173c044bd4f09851a0252783c6351e06219400588550806102c2068d5b01293c0e31a8f029e0b03a42cb4f0380160024006885d10a6100c4328ef7929e207c4bd46358c6a251e4a3880712b518d6006800b00123bdc2068635133219f442b886512f63c04006800b0012207c48d8cab82a632aa31ac94b0c6a3bda77fc6790bf93bf60a985fe8c6b003400580091df6261419d840d00ce00a4013806b1dfa24fc0df8eff10ae19bc33c81a302620dcc4918f0312f61ff43ff896b0c6a1c440f686cb06161d5c1cc88409e070024006800b1e013bfe0df8591081a210c006800b001221c4432884b12ce33cc4bd8eff0b2e03640d3881f1236054c780c81d12253bfe0df833b030210940148027001a002c00486410c92244c77f80d90262069c1b981531246253c4dc896b1006265277fc93912663a6477f831e9dfb003400580091df6261419d840d0302210c2128939126616ec0718e99063e3bf442b887110ca259c4bd8c7d0c923bfe45288f5103e0fe277ec63f171d3bee3fc895a9df3200c4ad4ef78f6e3b2277ac3bb071d3bce16783009b9b0f8c6e64c2d8f1e30b20b0c43502c210ba778c86310a53bbe2e985a69ddb1f3c21586a09dd70b842dc87ca9dd31eec04a4ee78ac61a82772c227080a0cba771c28d0e993b861f5831c9dbf06c43504ed5804e00ac76a4edd8e22327a76dc1a5033e0e4a76cc66d16f13aee75c8ebb03a13b5e0d484309dab0bf413b4ed38f5a1eac04a4ed180d2009c015827304ee0b2c1814ecf925633dc4914df18052009c6f849ad85ca26b2766c13b026e06540e84ecb8eda1d2a71bc02d004e01ac2758e3709dd3b263da80949d8f100c43588569d8b1d6400d4ec38a92180a760c029004e06fc07a81309d7f067420e4ebd8f6e215275dc19710ad3ae60cc81d09d6f1d941d4882e8eef1ddc3ba80729d6b125c24c8b309d6705343014eb188be12ea757c0e314513ab61c882a7072d3aae17287170f9d3aa618f8e9907d2239a753c413071d3a9640f838915093a8e4fa8011001e2622750c5ff0c0a05f428e80729d3f0e841864e9d8cf61ee442e4e9b8336040a74cc31f05860c82245c48b0b313a5e05d830c9d2b11a45a24e93809613aa748c011002600ea747c1cb02753a361a78c949d17027c04c84c913c53a262ba86c29d0f281c742c7ff13cd3a0e17d87ee9d031ffc4d14e258ffe389273fc709147539f63868e7b8eb21f4273cc9f71cef200c4f34e758e2e0922739c4cf08be120a738c4630a8e12ca737c491155139b633586671b8d39ae0188035136607b41234e69813e02743e74e659ba607b44fb46a39cca028c05386a30d85399e0e585cf1925399605180a70d81398e3ff8ac09cc300dc01985989cbf186c32f86bc9cbb159472dc05f122139663ff8ac69caf1ffc56248c98b9e36aa0dcc8c9037139561a783471545394e4d88adc9ca31ffc54a4e4f90062b22726ca571006293a725c4610a36120a0f5c1eb1695392644d88a29c8f1a640c486a09c8b04f43024e438ac214543e44e418916165271fc1b302ce1a6a71ec0ab01d938ee6d889ea9427027c5094e398e9620dc2fe4da18736368271bc5410af938c671885fc9c6b22ec0604e338b62158c64b81630d3d38c60cf8602836f06dc45288c89c5f1a7c287869a9c5b08cc3794e2b845a0ca2714c16d0166034a713c5c70b4d38964018afa9c4700dc0188d99133d314e1cf8c529c43027c04d86a09b930e0c6a18dc89c3f155c24684c69c3b032c0bf4e1b8a222d3270cc5190af1385e1ce8e15836a10c2709c9d5001e004c00889309c23200c5654e0f8b662b62706c80315b9382e5618789158938263fc8aca9c0f062c0c381169c0b063c3248b2e9c071bf43664e0190062bf26ffc613112624526fec011124537ee0088984929331444a44d9b9b3603026d3c60f1b4d0a560eb829504f937e605585969bef155c34f4df58ff2279a188c021003e0c4408a4df38ff2268a6f8c0f9026d37be40189f69bdb08346134deb8e6620626f4c5390b29379e52f8de58ffe293a6f1c7231831378625486f29bbf0f946ec4ddd83be0a426edc0e71115011e02382469bb30e6c5bd4dd7891225926eac2310962371a6e9c099013a092a6e8c7fd13ed361e18f85b91b0e03b26e7c2850e9937361cd8dcb835a10c26e4c8231b8a2c426e3c013001e00f26e2c7ff1595370e3ad85610f9137060f686ce9b7f1fd46dec7f9159136ee254872312c936e63fe8adc9b6f122467147678ece017c48f4db58ffe2b926d9c9fb136e2d326d8c5c91b5703e42d34da98c12) (ReplayFast.packedGroup 6 0x1b7c2448ef712ce00740168029027637c455781a912be181c24886a118e2258a78cc029004e0bf42258f1902753cde199800d001600244ca87f9130a201c498834f128600747748d309a0700340058009132a1fe44c28333100e24c41a8893f069e250c77c896b004e00ac37c8f370bb6172478c895712be0bf42488d0304d93cde004800d001626543fc89850666201c498834f12860d4449f8ef712ce00740148027027637c455781a912be181c34d863f0c9625444bf4f19801a002c00489851df225ac37c86d5004e00ac2ed85c912ae1cec4af84911a0609ca77bc5d91e313ba6204897f003a0ff477b494b80163ba44a54ed3803a3b04204832b10d601a440c812510aa11547698ef29da314143d0874a9273219c49c4635804e00ac139820d1df225ac00e800d0016002400d8ed1184e18d22e7c0f90b9e16a2799c5fd1e6315443a54f2d8f6a19dc42e4f1b8f5e1bca78bc2cd06053aee11b82d91e65386e42e87d510ad37de07c8c249a7f03e42e78c10998b104c42e494b85b208da49cc86b1da124ce06c8c24913b21bc31cc40910a918d6204897e8a1f0b0c28745e383aa0c2a287c2bd085d08fe3e3843680b31e7c42e401d928e00744a5863512a601644bf83eb1265007611f85e30c6a254c4a5805912fe0fac287801d127e0cd40338029004e0c7c06c8131035233140e845e38c72065c00e893f004e00a40d085e28c7318d42878639003a24fc0338029004e00240e8810b0bc704cc098823f8bc620544ab863512a6252c02c897f07d618e4287823e8bc7007478b893e847f08fc2f140598c6a0c142878009001a002c44e891b00b224e400e893f0052009c69f8133102a04c269fc059001218e44af83050c6a01a4033810b1a6e068470d8f3710ad24e6034806703a2065c0c98f391d750166004800d0016227448d850f003a24fc31a830500d2019c014802700b224cc1ee899512723d1c099493980b20024006800b132a2abc31a863912be0c1403480671c3620fc1ed49339296143c00e893f0c6a254c19a80670052009c18f80d91e5a04ca02cc05912b507a61d181e891670e8c1858429852e10ba02cc94b0c6a254c31c895f0a1e259c006800b001226142d983351e56007449f89391266176c4ab823f07ce3d1402c800301ce0c842cb85990c92124479888ae80b316cc49c893300b238147928b2e80b324e449988b3085237dc69f8058885306cc21480c106190166459800d0016002402c80c11dcf3c6c186405980b20e94186843702ce3b9c1744f45860a18d411d837b00120034005889d123608fc1ee850f003a24fc03480670052009c7a280d902623d1e0e8819307221ffc1ed4f4580120034005823f07ba252c31c895f0a1e259c4c285b30c6a254c19a8321042625bc2cb863f10ae21743d28f438ffe222211fc94b0a1e259c006800b0012261431a8953066a007449f830500ce00a4013831f01b222dc11f823b06f604c4796c1a903a2065c662c193198922de1d281b3086108fe31a8953001a002c0048f1b0c72257c4a5863512a60cd428789670b660c7c073831d1e56007449c8933061a08fc217489d929618e44af850f12ce007449f863512a60cd449c8933001a002c00483df0736265479685af0bb6255c21881b3035a0c2c186831d063e10bc055823d047f08fc13580c1116e22f4473889d008a387a796c635060a01a4033838307a2254c1cd894b07be18e44af801d1e5a24fa31cc01d127e18d4287863901ee3d044ad4cc58c6a254c4a58335001a002c004843118960e646624f4180ce00a401385c902663ae42d34639801a002c004863912fe3cfe4ca8f3d8ffe3cee40d897a99731c943754639803a24fc2878cb90ce6256c033802d005201ac2e487ff0c72163a79cc3911e6f217c1ed4f0d866a3192764ce49008932e679c86350a1e019c0e8801d127e32e41ee8ec910ae20e479b8f0c9973007465c893e9e7318d4287806703a2007449f830500d20f6c7648cb999723cde2e4895a997318d44a9801d127e252c19a8029004e32e40994f35866a0c7a774c7b91dd13b2631a895312960034005800907ba0f7c48d838f1d922172799c2d10e993cc646b821c9e5f0b6c2104b59851a2d62796c3350052009c70d8ed70265143e287895a9e570cd41f48f2981d20c7a793c86d10a508fe16f820d004e00ac37a823f04e2250a32bc6571e4b12342ca4c4b866a0f7c6254ec985aa3b2270dc94b0b2218d44a98335001a002c00480d90216066c18f81a107be33161c8891a8a1f007449f800d001600242ec8f1112f62abc245c6171e010076006800b00123bec4c28cc512ce386c30389951e46257c2dd894b198a259c70d860700120034005863512a60cd477d89851e2225ec4ca8f2312be038c1d38e9706161bc418f8e9906420fa40ea86071e46257c49c8933005a00a400e858f1006175c4b5895703de1c3c245888f000e2cbc451848d0a1d3c8e01680290b8a163a70dc95b198a259c006800b0012252c31a8953066a24e4499802d0052007470d89130ffe185c4bd858f074e16bc2eb85c51006255c4af896b01c620bc75b830b1d2e1bc4190848b0ec607545a24f21851a0e5a78dc3a71e2b1ffc4bd4e1b801a002c00487ff103a25ea662c0090016003478a800d0016002477d8985129618d44a981b50d16))))) (q (q (q (ReplayFast.packedGroup 6 0x2abe0048b4092ff00245aa49778bb604ca4b9c51b0a1125be156830292d70d5c70a496782de055a4afc2a70ea5256e3c386f292af0a94148493f86760c2a32cc65907de212231ac3a7105d06262cc85370b2d044e07085970312044a245c36307fa34c2013c1e7061d00761b1832e801b038c089400b8eda1fa2004c0090016003401389950ffe25ec2d78aaf09160074006800b0012259c3fc898519e6170449f863501f20d947a049538f663b8a4a3c86110a9009e01389469297218c42a4067875a0c2a013c02700120034005899500ce3c5249cc79d0e9501a60cd810480cf01a40338305084a209c1ed801d001a002c004881b103a207c4bf89131236104c6108ea71e5a054c78448198e4a308a013c009001a002c77c896b003a009c638899106c6248c0f6830b001a002c0048995001a002c00489911e2a00340058009004e00741b389851df225ac1b189230e2207b441586ca8dc71244670459d8cea025625a85ac80d707b4016c3a7061500ae3318f2680530404198402780520074006800b001200ac78e897f08120cac194893910322614371802710aa215c0d1894a804f083400e84091df225ac0168027001a002c035800910de21c404a892b046e346c04984890b39025671b8967003a00b4013806b0466025442e86e70f7216762be84e8812b0364006800b0012068c2ce895701291b8e014801d1e3a25fc204800d00160024015893910320cac06c83291df2254c43788710e7a259c11986e310ba068c04a8e9d12af19dc4af8f111225254e014801d1e3a25fc204800b005624e440c832912ae25cc391895292af007420483291df21efc39e86e310a92066005801d08120ca443588190e4e254e11b82d910a92066435801d08120cac0048ed3103217444a94939803a00a478e897f08120cac015800912ae25dc39c893918ea365c4a949579df225ac0068009001600a400e8f1d12fe1024698892b0056256c00d86f7065208341958f13104e346c24489570db9256e39b8ed492af1e1c77c801d044e01a40168027001a002c03580090f7e1e144ca885d0346025461a867b09ce176c69e4943920611ba015c02b12b512fe148874c805700ac77d8029128612fa4a7c5810bfd250e0058009001a3be400e87ff12f6207c48d83fd0652207440d891312fe19cc4a746359be2007225fc029003a12fc06c8634897f00a425f896f12ce0074760800d0016002477d895f0056250c4bf840906523c444ab891292df17647474957801a002c004898512ae322c00e863f0cee328404a823312dd322e00e84091df2253a4a1c00d0016002479e44bf801a002c0048efb00563be4014801d097e322c0828d3d064e066c0ca8943127625ec77b894f90ae217443786e30e75250e0058009001a201c498802918e23be44b5801d00d2019c4a7882312fe32f44bd83d91372113412b8942991700a400e8635984a3c0419544bf803a0024194832d080e0412015c02b1df625da015c95700523be44b5801d004e0034005800900561c3c25f894304e6089c1158ed5041a24ac00d8c271a3618d44bf84910dba0cac4cc87870202025433d885c897f251c4ab8d0318e23be44b5870f005207b468486cb1df225ac0f68757001200340058ef912d6255c4ca870f003a322c4958ee90652083468d84bf048d3ba6774801c9e0310247814c8b92ae0074006879d12ca1bac1068243048e0b7c0218c8b127e37c62e48df09a133be44b581ed1b82380c3ab896f0f3a25943758489041a130c121855505be1fb2681cef912d6003400580090036265468187591e29340e006800b00123be44b5870f132a201c64f8930805300a44ad4c35803a01a400580930a8614fc42e875108260a42329c6530b2d254e69e885680531fe40058009001a254c0148f230c563422014c953001a0024005898500521ffc4bd8c351dee00742098f0e986b003400580091df2007440d897f06560ca469e820d10ae217443687870f5e2c5c36e892a92a70034004800b130a00a449688071262254c4b381b51a063c54638801d074e30d42184d0392ce0034004800b005224b4403893112a6340c1ee87ff12f60e9c5bd4d03803a0024006800b100e00a4681899902023c0478a4f0b90c2215a780c00b001200340348067104e0f6c780800d0016002440f891b071e0a3404a8f2d1def206c4bf4d0380160024006806900ce164408281a103361ffc4bd83db07223c3a014cef912d6002c004800d100e24c44a98c71003a00a40138d0312de3bdc2ec8f0b02621ffc4bd83a71e6e34c478c4f379df225ac638801d004e0034005800900560f74193842f05be09b478ccc9512453c4632085969e170074033812503a2065c1954ef78016002400680670052009c77b4d038016002400680670052009c6818ef7827604dc557819503a23c44684c6171e15340e77c896b0052009c2ec85db0b92255c4af84911a3608346818d090261340e00e8067024a07440cb832e98e300340058009132a1fe44c28807126231c41a5895298e300340058009132a1fe44c28333100e24c41a8893f069e250c77c896b004e00ac79b892b0df2340c78c826d041a1b7c63885db0b92255c248895e98e33be44b5800d001600244ca87f9130a3cdc49586f90666201c498834f1286009c0158351127e340c78c826d041a) (ReplayFast.packedGroup 6 0x1bcc37584890e423664500421f843e021c0428083084e27841068f0f141a1024194835b1c2607b411d8bc513aa2794387880b021a23cc4ee8c7f08860eec5f18a091e261b2a63fcf0f141a102419886c50daa334c0418061172a3a9c1c88ce710de056408287410ce617f43a486ea91e726e47b1442793aa279410f804304763c3c5068bc5101627e44fa85bf041a043421281b5022e0364198832d07ba104c1c08431084e277210fc9d1041a3c3c506821f13c214ce2048bbc843f021c042808313a231fc7098f0f141a2f144ea89e50e1e0c644fc89f50b7e083436a8981012e24dc0da8d290662036408b8c6113d2360c161821f11aa236445488d711c623cc784818f07f602041cd8c470a7614dc299843718b6130c1748e4316953c2638789f913ea025c49b869f1c5e130445181ef0d99360e4fc89f5036a10c41d38f089a5327e44fa83dd082637644ee4c7f9e1e28345e289f913ea08341ae832907ba104c20489dd13c2385c7914bc586660d641ab89d113c2102469849d5841a31fc4ec888d9b06281444689f913ea3c3c50689551402360c50285c11ee634a406c833107ba104c20489dd13c237640da843513aa0b945e289d09ee73c3c78d8a0c9a531b1436a8cd31e1e28344fc89f5010a020c031808700ca122425484a313da166c788863f13e227a42ff87ff0f0a1ebc7ae874c98ff31fc7878a0d041a038c7b94c7f9a520ce619c834518fe2752694c20d1a513dce4f684a91e3534a618f83dd1a51360e7878d83141934a67878a0d1a5228146c1c7271b0534a67878a0d13f227d42e087af10ba1bcc31f8489095234a44f649558f4a25527b8c0d901c62e8c4f64f6f8a2a0ec265ac0a50146028409c813b01b232c465a831e9edb145c28886a09ed7163c4f44f6985320ba27b3c16916953d962ed89e89e831bd43888f409ebf3d7c1044f639e8e28227b0c75d187d3d7e05280a104ee076c13a4f5d810601847ae8015051e055a7aec08500c623ec0aa829099eb118c25a4bf783aa1b2a446c88d17ed27e64fc8f0f141927e67a38a09014633d405389e913f227942eb86bb010a020c04386631eb720744f84cdb82c610c2658c0b9061a03444ea489191220ba24fccf0f141a336c4348a0510da28047a38a090e2a32c44f4868b012e02140418937010e201c4018e1313f20d2c1d38f1f00ce2074747830d1eb3059c6ff4cb199b63d1c50489e110e232c266dccf51e8e282405380a30d7e336c3318cb0990f010c6434cdb8106021404389f11e8e336a7abc18b0b2d351e1708d468ec31d8417187ca9eab18fc4294c9b814e02943d28c9a9e970cfc7a54f5386c634c26f4c53b1bd13d46402873c9e9f1d5c3a54f4d8a6614ec3e44f4b87d62d6a7a4c5070bf92c8638f8b209e8f1ffc4f44f458de61ba412d874098ef1c5c63b4f419846274279ec0df0356045a79cc29b085d3cde198825b06553cae0aa83949e271d645004e5b875e0c2a661ce5b0acd243e487856698bb16dc5fa4c3d8c7e19047894bdf82aa180a5d0c0a7014a330a5cac0a5014630f24aec45508060f62351cc5d04690fde405859106323cdc1fb842519d20dea213c39d1e450fde2c883191e6e0ccc7878a0d010a020c043837106e6384c4f083f7074e282421389f510c61a8a213cf0f141a021c04280830b220c6479b83711c260dcc4f0833317420fdc1d38a09172a28041d283a31e561ff44ae8757084d257605380a1010e1ffc3d786e90e960f5423184ef0965109e4c089371dd6284c3e487d10f0e109c4ae43f7814a028c050893f061a078c05c827107ee04ca5d0c087010a020c2c883191e6e0dc4709837313c20ccc7878a0d014602845d080d9026602e44f48bdf141233661d3830c97bf2e545ef8a0119b227e279bc0a30142020c78e4ba19e1e283479b8a010e121c544fc8ba113c93cde05380a50f4a1fc443689f50b66375e6eb85989e4f0294050822b06d209d2791c80114113c7609d81390162042a644c34f19113c660f68cca97432e844f44f138bfa27c2787c9e910363c263ff8a089e0713b475884ee8eeb12ec231874a88f31dd423c874b0a9e1192780c3fd1e0205b459d4f01900a01b41fe835b062e0ca41c7839103be05ac102824d0899371e17e87ea83cb1c7c6e340478642039c071831d03161b7424885b91d6a239c0f28897008d3bee14787529df30ef41df80729def22544934b5f8e860acc5af8b509dd3105476ac7b710b93b4e33a81510bfd3b0e295817d00e53b060b581589d4315dc2eb86b89d3b1c94748c2290dd53a3e3b18c6a9cdb103442b4e378f76385620588549be323ac1734dd593b2004400780131319371e39287849b2f13f43a94d718aee21fc3614025804a008c3674d638dd61ba42518231007d358676185fe925b27340088013001e24b26a8c3350639305e5768ad297bf305c5ef4d4785c62d32033c1ef00cd34f622d8594801300247504d09801239b2681c0091d211dde00487769a0300246ea4ce18012371a645c0091ac531d60048d70811700240454c718012351a61ac0091ac126d600489b481130024044403b801200ea046c009011900f6004803c96ab00246a8403f801200fa4e0c00913811dfe004877e8c5f00243174b5180123402133c00904cd0f3600483cc969300245a84073801201ca5a0c0091691)) (q (ReplayFast.packedGroup 6 0x260405280a1012e02140418937010e0d041a9882f0d96181c307861103c61b244f484671962163c40385c90bb6384c4f689e51dba019c0f3846913a230fc138888b041a039c19043539e1e2834088886f13c20e9c675421f8222281403289cd1e1e283437a86f90e1e1c2438889fd13ca28044e88f2712ca21bc4ec84a913c227b47b283f68223281410f86f50e12044210fca051e8e33a44fc89f51412087c03289cd1e1e28344c08097010a020c49b80871c262f9c1a989e1074e327c4e886cb0c6a078c0f786070c1e184461f805f11261b2418689e9120622f423380b90182163c00280ab0b5e172423789ed03121664754849113b227f41b48c6e86a73c3c5068087010a020c7098a0900ca27341b5837306a627421b5c0a50146018c030895d08ad0d4e10f8c9e8693088c194424786e2176c068870082230444500421f9e1e28343ac8ba1140106ae3ac8c1e80cb3c3c5068065140227a40d5821f048e219c4378a05199627841ab802d14110ce62fd8390848f3c3c5068ba11b3a044210fc1ab141227a40328a011e1e28344fc89f5012e02140418937010e1fe44038a051c260d440f681ef0de2087c3b18ba1169621bc47289e1036a0e9c2188437057e0ba210fc35113f227d45008097126e207c4ee821113c206d431a83a70c1e10c421b8b4b057e239417442118f3e21bc107c40310a906ae0328a011e1e31e450641119e1e3304506406593d201944fe8f4714121d6437b86c91a9a27e44fa87bf1302025c0428083010e1fe44038a051c2617040888351183e07bc44484250de2083c1088e430ac2144c3c6878b0d421f440d58d40822301944fe89f913ea3d1c50486f70eb21b246a680850106021c709835100ce079c10f86350c1e08442348110843f021c04280831c263d1c504806513fa1bdc1a886f10eb2307c03386c91e1e28344f0820f0422144c40f882f13ba0e645ca42119e8e282403289fd0dee0d4437880670eb21b2404b893700be240c10886db08b611ba108cf4714121d6403289fd183e27e44fa85c10dee0d443788937012e019c5a588990092017c4818c3f115235340f386c913021e343c588e7035611bc08b845b01be086c36f420f8eb227e44fa86f7012e24dc747856318e62d2c3e488e503d71e3417341119302025c49b8349074e3a5c3788b44821b12244fc89f5010a020c04389ed097616542318c3c81b70064243406593d21fe4502806513ca036c7878a0d010a020c04387af100e384c1a8810d08ce04440f589d8822301944f2888d1e8208ac64e89d0821b1fe45028087010a020c4038e1306a227e44fa87ff14123c3c50687af0b8201944f280db014e02840868489095227b40f589d9111a1b9411584ef13a216144dc811113ba1a0466241eb9ee20c82088c6eb0daa334c1158d6313a226e44ee8b6d02aa18fc35280b6821b1ffc5048f0f141a1ebc3748d590dea1cac50089d10eb23c64365406581b61b1436a8cd31e1e28340318065097a083c0868a010222281410889e1043e274439481eb0f0a0214031808700ca1ebc3a6874b0dd61ba423182251bba12cc47d850902aa301210fc353190d08460888a0504223c3c506886b190108467878a0d080627740f5881f141107ae64181119e8e27e44fa810d1402202c2b1820f0b7e3c3c5068a090eb204444f08889036a1f2434f87871ea90446362880b097a04340f58741140228243ac89f913ea158c1078f0f141a08444ec87c90fa20b04088421188123d4a088c10d14021d644fc89f50ac6083c06d86d51e1e0ce408889f913ea16fc26385391e7a2482088c33913f227d42b185bf0daa044419041eb821a280450487590d8a018c032878513f227d42b1820f097a1b546698f0f141a021c3e487870e421ba2086c20f1e1e283408680a501421e940f5821f10de08444e887251846337c36581e304ee33a41be4211841e087c7878a0d03d6281443789e106ae036c108421f9e1e28340f58a050f4a083c06d80a7014a1fc439289d106b2084602182471e3227a2107cf0f141a1c3c3858a05140207ae4338c9a81b73c3c506820d13aa279406d86f50e16337437540db9e1e283410f89d9067227e44fa89d513ca16fc10680a7014a0dac37986eb0912109c39289d1041e084402184c7098a155c2ae846901b6045c0da81eb13c21d5c43787ee81b7260404b893701be036c59841eb93f227d44c08097126e06ac0d881eb165d109e4ea820d1e1e28341b586f30daa334c0438065084e1d5c390c74b0e9a118c25985090ce63d742ff442793aa27944fc89f50b7e28042b1820d06d61bcc244821f13b20ce421384c313d211b423486c50dd61d0411d86d51302025c49b87c90fa20b1439081b117ee087446a8b4b111e0a6474b8cca9243260404b88f28e433c3c4fc89f513aa27942df821f13b228042b18427041a28341b586f309120ce43e482c5098611b439089e10d8a1bac3a080a501421a7c31f885310ba10ec13681e30d9504464fc89f51302025c06f81110d3e3d34479cef70f351c863e88a0d0daa27e44fa8097126e06d4171869f0d4218fc7a6885d0f360f744908f670861109e50089f913ea27544f28563041a0dac37984890dd616fc3948c6313a10dae78787af1419087e7878a0d0f5e27544f2821f140a0dac4e880430e2627e44fa85bf041a) (q (ReplayFast.packedGroup 6 0x14943a54b95818e03cc09a4a4d93fa04e24e4c1a5075306742ff432398fe29741d48cdb0cf6294433b8a530cda272452a85490a9a14bc04988510c7e0f744e98945131e1d543a589a10eae2e5464386f30dea08340ef86e50826100c523823514962c64392872b0646296c52680e918e638cc6d482e319f52e5666e8a4708262e5266ec3a919b619ec528867714a631fc52e866d139214bc31f83dd19ba2c6420188251491337652c89d3128a263c2ca849719a1336e1d481a51c2610545caca491bca33aa5c4c55b0f910ea66f283a908262c7e6758a488753337452d8a5f07ba31fc52e89d3128a291c5c48ce914b22c7c66f8ceb1492343420b84150806384c52583a9149e200c52b875917fe1b2466d8b950a26228c467831d19eb084c10b81f0972b200c5ca8617167d33ae40f8a5e99bf291c63f8a5d14be337c58c4ce994be33a466fc40319bd33a65238b8918fe297466e8a5b14be0f745258b19103e292420b84151c2614bc6748cf519d61224258854714a216dc1d48d5b1a823d3c66d4d5b9a5239326a0c9d3128a263c72687591a810ea61d482e3085d336e1d58cdb105d35067948cfa9a53157c23684c299f730fc77588e699eb29342538ceb976a1bca674cc7f14ba1bd438a86e9094e2932670c1cb0d812e2652f82db103e292420b8b8899bb1e7c52f8cdd082e337a66eca5f19c233747094ce1882a337a66ece4d14be31fc3628cdd1011337e40f8a4899bb018440e8a530a0a2cfc3118c3499a71eac4294ccb8e6e1fca664c0fd011133060d080b6997714fc70c4cb585460bfa357c0610d5e072413387ee996308941394c9b81fa054405b4c9184661baa643c1a50dd61ba42a6821e990701840aa814d02a6141427f85071c2601cc498828b16be1d3416d8d6905620e3a5afc0610a0e13fc0a6815500e62d7c0454c7f8ff21fec5274c5f845e0782602c50709652f1624886fb0db52e263da8e1296632a2c5438a2f03562a22516ca8703da28ba50fca1f14592cb60d0841c902b18142fe817102ad204e3fc87f70fea1fec2d185a7182a203c6028a05165a2cc42a386a508c613bc62f885d0342087c40a8ba105a60b3440980f300962d540f0820b05662f12409c0610b46118c2a385a7182a204c40787f90fee1fd43fd8b89009a157400a826f0bfe082428e8c6380da18f262fc5a30b4e30546028b310a8e21ac6df87fb109a317c0cd85ff0e92181c1cb8c630fee31e640f8c6f95161d645434c63903e292431a8a7a98bf1edc5d04c3d816a055a60ac06110ae26044294c058ff236fc45687f70ff621ac5ca4be79496291c5088a49067e0f7c70b4bc590ba1d340d082d317412e565ca8bc50eb2207456e4bc5903a2b825d0c061001e340a5cac81d14a618d454c48ad915a2afa5c4c0611a062d5408188151c552cc62d387f90fea18142fe819b016a05c4303863d02ae14ac030886b1b7e1fe43fb87fb16621d2c77d8ee90a9e004c4944b31958a1d64527863515292cb650486050bfa05c4506c5230c79282629f85190af928161ea86050bfa05c4293863c9403089c19449fd83a2074c0b9804b026d27e6030828d16a127d60bc83da93db106475e49e98cf62fba4f2c67b13c312942d149dd80c20044009800f12f5276625d89d589d613b42908486939b21a44e68c0c93a3376451349cd80c2173433485a710a6168c4c0c1a117092056030841b0832087c0088013001e2d546818815065925b6025827692bb012c13a42d985b204424abc1010b4d04460308110926f018433e8d790022003c6ea803d00760cc231bc06102da01ca319c63300de18da490c70516f923ee01b8eb489eb210c6e4447989ea11e20dbc09b036d23be4b68db283d30d1c0f448bd8b62387a446c5511ab51ea63d48e9c8e430d8c77246e585a23772352c54719e91a8e0ee89568abb02d474d442789d6150427743f780c20044007801312550fce0308011001e004c4c843b397120d4a034c0b500d10d4e030800f002600444e04299818e02da10fc061182904460088ce0821b0fcc18e40a7874e029619a830a8147084c6a840a1835a317a016c34b0059025e2098328810f03e41af832c80c301844f44085853a0a641214061997633ec03040838b663c42032c8ef0765018603089e880c7304c27340618ffe087c0888065139a3c3c50686c513f202140418087141201843df8759111233a47098063066610ec1b98365088627440f689b913ba307c35189fd19a61ebc6e0830f17ca119c05c8f6a80c7021c042808319d2384c08889f900c21efc4448a090eb2087c5028065139a3c3c50686c513ea029c05280a30142025c49b8063080611341cc882f0d96181c307861103c607b40f786c913d2224c4e88467117a09dc136820d06a627b42d983f713b231bc39d810d0bb6139a1fbc33b06420c3405580c086a701944e68da30b9227646488cb480c73324504406199d204445008a0906a61f547878a0d0fb61d346a2886f13c22814042808300c601840438e1307b60d2c1d3881d103e0c344f889dd0a0e0a3c7ae88fb184227641c883dd165a0c7a1b5c28f0e990d4e1a98f0f141a029c05287570f3e1fb21a9c21f06a627641b589d1193e33aa1b5c065139a1b1405280a100c633a41b48f5f04ed0d4e502821f1e1e2834088886f13c201944e689f913ea) (ReplayFast.packedGroup 6 0x1ffc428903b1392271481e8ceb205e3cc481a847320733cec4c150359c9640e2428d03b1392271481e8ceb205e3cc423388510cee2cac3a58e4b0ffe277481a8928a07b40ec4e489c51e623d245b689290ffe40f44c1808b011a206c4ee503d9e6227145b68f49011602344e487ff13ba3df414386f51e92119c3a6879f195a006a81dc9c507aa40e63a9838d0c05271636889c48f031e0400749c59e6227143ff8ceb1e62272481c903d20762234007503d8bfa141472684f51f4d40ee79889c5139240e481d84731a8625ea81dce4b0c06055c0368e9aa07333ac4e48b3f206f393440f89dca06b004c00786f50d9a1b243ac801b0e6e248c0f69033900e384a818cb0f2017206c58649c587aa402c80789c5111a17f24e2c3d5138a180a817c00f0a922f7a2eac5ad0b4617542ae502d802640ae0078994a0532a3427a8b0e982f16dc5544a35951e13d4588493d94d2305c51a4311862224f2813c0930839409644287ef0e75408e5168a48a04329e419d8a60a03f02d40824a6594ca29d419a8aa294cb2c6453249c58026003c4e28486a03b05bc61e501b83c609b2577c0b315dd3cc679889c919d6004280cc2d7202f0a240f05015882a105c00850139a8640464118a8ea01f0b6c3a5500d90fe1fba805c1a5033a1802798c5050e963e942fe4aef82da055a55ac5491e612aae5558ab515aa16c457740d5826e04e40b980d494db2bac5448a9f14b237645114a3994da28e2804c4dd099e168a803c2ff110a1fba802cb1115ae192c5784b15962a2be2707caf31c1e2c3a801c7ff0da2121a800c3c500e5120629084809fff0ccc19d832d1ba93ff6599831c9ff701cc27f8c349ff31d343b782671fef3be466f4ff58342066c1cb4ff3833602d40854ff190fe33827f7c6f90db93e9e0088fa69d1321fc7444b9b85e2101422a45b985fa1c9413a404784261b7429c804706420c742dc849b03162e6a7f6c7a10f462e827f5c7ef0fd20b24151872f05fd3fa623884e91fcf14642324cb183ee32c27f2c6410b6616527f1c6e90de61c7c11a4fe181fa16b27efc71505ca31ca7eec1ff062d3f6e2d185a7096203dc5d04ec9836606d47644fd991c60b9a47bc8f707f53f5e38f86ea9b4b0d546d24fd5900e299a7e8c67d1fa13f4e07980b69fa319ec0884fcf90de21526c1c2330662360c2d08d669f9b0c9c3794fcb81f20d9419749478f5a251a7e4c5c713c13f1e11383309f8b106420d80129f730da47dc4fc38cda3bc27e0c2f104d93efe00984ab1f0d3ef620d80fb06613d8e3dc8f629f7708ac5ce4fb988363ede07a832e99731e9465c4fb58a0e1d2a6c1c0290662360c7c58faf007500a620d80289f6712c4636840f08220d4a7d8c71f0ddd3ebe25786f29f5b0ff41c84fab84560d8c392898193023d4a7d4c2cd0fdd3e9e007801313053e962a881a505b600427d1c32d0de63e863d987b117413e7e46788a29f3b19f408086e70b593e6e2838e9a9f3312bc258800f007d3e5e0ba81cc9f2b004c007801113313e4e33d8f90860709d413982ab06053e463da885c86bb0d74500404386b2010c08a4cb386b232ca7c7c2331f1b10641944f8b8f721eec5d04f899112214a7c3cd790b5936663328d989f0b0b2c1804f8386ca30927c0c40d10a93dfe68988550f562e821e4c7e50fb60ada1e3c3c9078e01ca7bec5ff0bfa053427f807289f70f0c27d4f7b851600427bcc3b9076e01ca7bbc3c5078601ca7bac28f03c13ce61508f3888530a742144f7390aa215c16a8551001d3dc63d087a3001d3dae3a5875305aa1e846fe4ec38bda349251eca3d14761c1457a4a3d8df21c4451e406180c23b0a004c061001134260308d089a070184681477780c21dda680c0611a01322e0308c8a98eb018463a4c3580c230d2008c0610021003e030800e802701840094d7980c235e23bfc0610efd31b60308c6c8c5f01843174b5180c22d42133c06104cd0f3603083cc969301845a44b8d80c22e32026c0610099013e030804e970b01845c2407380c201ca5a0c06116812abe0308aae92ff01844bf4f6780c20e3c1c88287029a01ca7b2c6f903de1b2c150830a8f4f1c8c3d38f63894e1bb27afc0610222003c0098011007e1bb27aec6f90d91323e1b48c8e9eab0184311861f00e5333e2db8cce9e9f0ca409183309e8f0ac41044f1997ae19a42e280ff020221742d1854f17423c6416a839702de05627a0c3691b4537ee03080131bf5342e03086770cf2342a536ca6d04262baa2bdc6bd0d82148c2bd4c0d80c219a46068853082e2e142d14ef980c23be2661c6991c7e330a79ec061155e1d32081c5a30b5a174c0814dfd80c2004c6fe498180c20cb437789810dd53ca62a58f278c0a2ebc2fe8f2382e230f278cc415071e0b5442e4201834a0802316c0610c5218b40394f138b622fd2787c61f0c053c261f588489def192c63e4ee59d6a2c4440e8ae69d6b206c4108ae49d3b2c2440d8b0a9d371d4c3a582d5052139360308011001e004c48d4e1f87be33461a08cd09bbb0b4c148470784261c1c36f4db38a8e118c2844d9d8c3a17fa6ccc06109fe01cc30e81470bfd2e763958b9c9b0703fc1984d5b8f76217261ec19b187935066f2832314c2206c52f4ceb85b60b4c3a64ce98e361baa66fc14d07293376143874c92bb1cdc4ae4cdb8a32)))) (q (q (ReplayFast.packedGroup 6 0x32762338c9d17be1ffc1ea4c9d9262248c64e89289b8317f428d9002946b28d436884831b821cac72590e397be40e26e0ca350da2120c4a98cad08ce1bd46e0903902aa2f7c81783d50346163405b4dc196da24c400d8923125237044bd4a358efa214451a87af099e35cc25950778a9a1544379428385060782128c25105b9416e83b8a429b831d646e04cad900e32b249cc725127132b682d8caca1c32614045808d011242b2656c483195a2f7c77d89948c03054c3328600a02f405c00850df9306405c7d350dd8f3e3fea86dc74b09ba1ef265bc38b0ea532b636883d496fb1b943a64a2b94562df4523448589ba3ccc65b4483890a1fd4241448589061fe42424b3196622922399ca9f07be29c2242c48308ce1bd436884850e662b045648cad1589234643488d089071b4424150d99466267453350d79112320286acc3b1501434e32f85fc82c7058c21b50d182222e8419750cf816a00ea866c1a3033618027f5cfeb0e993cce2828f32a1973dec0f050c994c20d2c553501d8cbe17fc80e85aaa14b024485286750bfd431e8628665214a17fa862c5050cc217f2824c74d05b241243de50c39cc21b745cf821901014306027837d04d90a6e3e7829b0f9142fe0a3807297c3003c0a590b694d305bc5f0493d950229a454b83df127942f640f8a7ea1772b0c55d8abf1e262aa285cc74d2172427e036814b01160a4283acd9113e53006227845306e630027cfcf9f03e128c65188a668d9f0d4c6b389c08907120c3ff86cea08f02c401d46cfa0ea0f5436785fc94630f7c54a44dd8e960b543a944839462120c84f90470cc62cfc83d85fd0bfe137426c84ff0d76064c0b590b9a0e242de8508072a16b208c54550b190462a22241ca310906427e23386f52026419a82ec1f504d9410682e89dca00f0a04858808a8d9f2ecc24383d500de01c48034483a13e28c436784830e76136426784df09ba214423386e120be19e482090b50b1a201c85b90ad1a1542de85086790f6e424c3a5874d10aa022c10485fb0dca0b2444480b704da2ef41b98108a16b121c1ea806f0c061d2c3db9070a1671edc6bd50b184420782856c00f215942be849808aa15b27741fb8011125242ae00d87591eb9427e84f908aa15307d40f050a792ee04dc1b981d0a14b023c3de908ea13f28142c3909e98f331e441750a3903e2a2a850c7b705021d3284fc6cf090628c439d84cf09b21b84502847b10a21bd42fe85ff10ba1e1c3db8749206e051c0a88073011242760fa909b83c2083436e8b030dba421640f8a8898df207c72644838e561df48428e4b090641ec3a58f0f00de1ecc0cf9070946b31bc6c546cf94621d0439e84cf210a214423386f5146a31bc40386ce98df1df4640867910963c6c3a682d106a528d6518873d210a214423386f5100e362c367ca351b922a1c8118c6f0d9d42163be8bb3090e0f5403887531c623dec74d501fa10a089c194833106d2407a84cc7bb04521bca84bcd691acd42563ff8484946328c483a87ff090e0f5403785fd0c0638c43a58f711a91424e7bd874ca1230a143a950078c06352400a8e9a946328c48454f4f9c6213fc047908f0bfe068c33280b71e9e401a847c14702a23d3c039508b9b92350c54750899a062772837c5fd2112180a49cce4b12721cfa518ca312083161c5d94d03801e37f47268dfb1c2624a48208e8c94631e7c4288fcf1a062144845908f09ba133c82f84d920de1cdc26f879f08ce40f43a58e1b07aa19e42fd88070b1a0f4c1bd8a311e3a05fc0848ffb016e373c4989091132128c61bd81a903a604dc06c8a31151a29d45518c4b14b928c66c08a31150e28bc8118e03151128c650f831f07be2a7451889b914953d3e6e780889a072144845908f09ba13648378737167e1e7c44e8e1b10aa19e46a2874d07aa17ec403858d07a63d3c7fd8dcf05023aec0078d0306613d3e036817f0dca3d3c0e95091924624a448d839d1d1a2612847c79f1c961d2a846cad716062fd455b508b8e4632047258d44a113067c577508784660cc2842c00f1a060444198508396322994523508189ba136435c507f8b8a304283ec151001d41ee725848320f3149c2fe507783da297a83ac621176541ce17a87eea0e3003c0ab506f8cc621b435c90478c2e2eca81eca8f161a290c53b8aa506860f7c81e503f87be2a724e8ca8f15e22a944e88a5e97cf2f9c52a4851a07e411c428506d85a60b3415b504788c21d4c6758b2b071a18140d29046a0d7105433b8012a0d30a1c3a9506795fa2c2c6568b10a0872bcc5878aa7162229848218a28a0cb1cbc39b8482a0bb206c7d3485190a2161c82e50638ce6417c5c28852a0c32b5c52f8a7703f2289a370c6770f6a1b8282fc6730b454176428905b8da22eca82ccceb050e1d343a985050f79415e1c68604a0ab06845d0503f8da240fa829c81f151941465f4800ea09f0d0c57649c5802e141c4e2504d8c3a01ca81ac0912069412e6e48a7ea09307840454ce190e23382823c551002540fe428903f0bea403c0d28587176600644468012a07f21442c3903ea08b1b3457d5043874e25aa820c3a1073a292a81fc3d51766005c4e2433d9b0a0cf4551503d94ee2c0c5768a42a077207c5434fa985b63ea281ac09308453cc657885b315ad27163028171033a055a428c6d12076) (q (ReplayFast.packedGroup 6 0x5343028505132a33068858cc1001d441e88391750c79441e0a69106a2f7141c76890fb090545e60398ef902f60c5a8bbc14d0c0945d627f87529fef3fdc0395173966a3d245b68ac3050e26546e790a90f0e312282bc63f220207a482b8808a2e31e1c8b7c20d1fdd452e87d8010a0af1d9c87e4ecf8aea452a3b3c3bd05f20a1c0ff82b689eb05342ff41e983d213d43ab8a4122022be45808ac7100e307c52e44f5a2021cfc8b7833922b607a47678877079a20044208ed1169213d43b34ecf83d244048b78a4115f22a8c7678a8d1362200452e4ecfa2021cfc0f4916f0672456c4008a5d20ae3b3c80081a5081e3b44882505783d245bc880873f0672456c4008a5d1d9e415c8004ecf94822a8c5808a751d9e028a3b3c767151945be0f4900a9f6b31d47da8984a0af104420791050a0a1e8482b8750a1db05548858beb072e19d4146800e8ecf1d9c87651618f26126436d47d59a7a11ba3b3c3ff080244120f4c1e922021cfc3b3916522de18843ea9160a2df44040f4916d90362bea517cf551ef91456283910c83d31d9c3ff81e88763292476e8a2e83d3459c3b387bf03d21094411881b12f2281c521880714be416c1a78edd1c063d94187830b0a2a05941d8516b9ef23d9a8b4c5c1139507a640d8979140e290c552880714be416c0f4516790362c0a8b2c76f09fe15cc23d861f0a59458e04d809d086944c631f91312009451666e8f548ecf2b0c880873f1ada1d9c56047d59eee1db442087d51ece3b446a284cd228a27248498507205e24a28b0cdc9150d1d9e3b38a32a2bf003c6fe47678eda0ce48ad88270f7e208c4f3895914fe20045278f0703d20d3c54a83cd1ece0f741fe8aed14cd07a676e8355061607a470183a50a2a1d9a8aec5310db5456e3b684ff0ae61894296515989fe15cc29650019ece13ec800498d84ce2632357c7a305ea0ffc3578452a2af06d42e08f6d0d4214347ae515589f62d228a9c76f0672452a8a8cef91ecd453e28b86c8a29b0a1c039514b8ede13fc30c852ca29300dc01a86dea28f0d3c73251458eda450c14383c3168e3cac4948d931da243ec1ca819d0021450e5a48f7c839b1db430d88750aee210427086b902ea177c2ff85fd032613fc1e681cca28313fc2964c998dea119c64c8338a27f06cc350513d8776210289dc193227305ac0e651378c2e3a8289ac8ff08dd44ce1fe838ea263171c2d1512f894200fa896c82314fd44ae4118a488b4b172c2d2512981e200ea893c5ad09aa169a892c1710c09448e17387cea243052c2ff511f9d3a206c5818a77154a1e247844ecf9d9e2c3a88ecf550bfd37ee20b8413082a003c6fd511ba05e2db288cc7ad05ea0b726fdc3dd082a105c6ea83f71bf6413c6fe51178cee334a88acab709222b5a889c7ab0fdd44063fe9100a22310442078010a21f141c232874b0a9e436a886c4a108c9442e0aa8b6d1d5a0e443028f55209a05f4884c51d0c79138635f84e10d7944068808e10a20f05f41ca5105801e37ea881c0110026003c7ca85b712c544064018d6ca1ff004481650fda09a3df2266cceb0999413630c904ca1f733ac87450f78d4a16b2874c7a313f102560098ba10129318e7568f54966b01c4631498d9d0601ca428c2b107b51b464c6892b130a413c49144838026054c30243398672120c87b8851166a43a482590e90da20f5419c90f720d22d2287bd0e921ee43e685e8ac8a1ef0ce429390e90da2120c502861d00e60f5483450f5957e158c55450f380222652878ca330426299a877c03f007616aa876cf79050e364c10382fb1ef20ada875cf790725120e24183390bea2d1c55a84dd002619e4874904b0cf20a1c5a48d34a1d3161c19c44838672214424185f7072e1b441438f551765438e3388675002542663308665002541961c782c9089d40fe1c0832aa0072aa42de8abe86730ce42308cac98b3299c62c8a189e9f40fc5434f07949e07b45194741a1321d02767ca7507d62a8a6e0c22705b932de2a185510fdd32b67188f3309ba004a49cc8671a250ce619c8483196e1b4449c87f907a90ce649c848310a21fd419c90eb0bf90ce642884831b2624e419c90e51e0d0ce642884831b260ce487149399272120c4288dc10da232b47678467196e146c7bb8f4f21d243948704ecf92721b446568851090637047a784671e663b3c5ef90db0e96212c42090e09d9f214424183391b8132b62419003195a419428d8cb6995b400c42884831b823d3c3688939195a1cfc26c8ece9e9f3bec2fd8cae9d9f119c65b851b1eee3d3c8728ece9e9f32dc2fd8397050e0a343a48073077205e47678f4f205d400e24188511b263704241885121da2104801851b1a8943b6876879f06721d2a876d0e321d7146c7b350e9996e17ec6578397050e0a340398179207243a48174cb7996e180a874c1a3016d439633c815516b240ba6e0c9390906214423385fd0bfe3df46e0851b0a0a0a1c36890e520ca0e3c143815316da0ac482481531dd2439e8568dfaa1cb1b4465684831efa0a1c2ff81530bfa141449c885108ce0e3c5b682b11d9e31d46b480109d9f24c47678928a12b088416e507384460ca413181e0946b1eb443790729273120c428877d12a61b4449c8a35051e004464ec153072d24e63918938946b1b442418cad0dea28d464e872b2129) (ReplayFast.packedGroup 6 0x175c30b8c9919c6309c2c78489041a201c5e385a302da18dc71482f706e6072c025826d027226941588ff3226630f235cc2211f81138e2eb861708f615c42c786bb100e2f1c0e58e2882e708347ba412b83d24404818873b0e7a04ac6b6916d22ce12f411d86f510362c244bc89c3140e2a945788789100e297c1a58fef041a32646e18ce3202212247b29131223e21241ee83ef07da05cc2f385b30b2e458406c88e7065e225c61f8369009238fc0d98119144d05ce2e3851521da2d541479072825707a4441910120621cec39e8d6d025618fc32f86610cca206c4ee9013051a447c207901f072d04ae2eb86170dea420427087d70d72163c2aa856b09c6201c5e381730166034c0c9863702ae04ac8b3916d10362c244ee878905d63fbc3e4820d0eae09b47b8c2b109993a562e585a29cb7134c2d14d3990462852619ca15103e289a600cf49200e41023ebc6190ae21ae22f3c81b15ad0d6e600839083d33a542f3910103d22bf437a8b1106b61cdc3eb8c991866350c5828ab915e62b2c31f8d390ce219d47d383ff231a1e8c8768c75130530ce0f48b111a861bd40f4910115fa179c31f835b0e6e2ae43eb8b0f15e62c445828acb110a326430e8a61219246346198d399e262b62619cab900ce3a3c4e3897d141619c433a8fa705e61e8c1468c330eae099c3658f5d02ba078c0f38469187e222c87480a905ae437a619c7ef1c321d423ebc35b03d2179c39b8ab9160a197c56c8b0f0b6e18fc5fa435b83d20d6c3eb46ab900e2982341ca610c3b201c565435ba2021cfc25e81e9148a2c442f3863f15fa2c14587897d14161bd47b8835b1866201c53081ed069e3b748b287570ec61d947bc83390d9a463430e8ad91c1e34f472d8d388c3b19c433a861c86b73dc40f491010e7e179c330866510fe15dc7d382f50d06291457e8b0506b6307c530468385ea1d5c3d1900c86b719843328fa707fe2bf437a83b520ca1aac1ad84890d053dc688081e9148a2c4457e8b0f154e0d54565880700d6298277ec6070b1d073630d81cc8bcf07a42f387d79b922a422f3c1e90bce3bf45b687d71e923de44c1876f20ad3bf60f485e715963d541db8771050e45ec77e83948bcf179c74ac1e91b89179e0f4910115fa2c142f38e951866201c1e94e9587322c3c5658a2f0ee20ac415683bd22f629848648e95161e28bc3b8917b00e2185c442830d061602e40f68a450e6e3bf430285050af21fbc3c387a31fde3e9c660820d0506022277ec5f902aa42444c14e9596da260c77e91828bcf07a458885e71a8530ce0f48aca8bcf07a42f387d796da3d244c1828f1b260e540ce814d04ce460a2f3cb11103e2a442f38771145e2b2a2f3c5e722f61f5c8c1861d1306141461947d782a61f5c88e8d7b850e0e523ebc15307220e540d0828f130602dc302817b221118768c18fa713060a3479545e78c3a413413385e7050e1e843d18fa702a60e522f3c28722f6373c7958982839b07342f3478399be0534169839084ff09fc1c746ab88a61aac0e5804d1932139a2f3d1530eda01cc420816f0bfd07363c18841078601b42ff8c3d054e3d240e68ed10e9a12d43eb87a30b5a1afc35c90710382179a5fec0131d451f4e13387a31af510e61b681ff04d907a65fe843903d21f4c74a8ed38ffe2b0a74ac7ff0e6e44b437a8e950eda0ce476990bb0cea460c8058fb50f463dc48718994a01701bc27f917f17be26527dac74b0a0e2654817828d1eee3caa769c76d10ea454c759cf7710813a563b68b490c4217d4834912c8fa710e40f487ff0fa52ff621c8bfd03d1322e1cd834b085d2ff63ff863f0fa744b43b6917b22860f0c17c828722ea3cac4ca476798ea3ed44c2877104ce141c7aa8eb28873402c880916d20262ff48c48d6d0ece07a439b86f510362c0c57885bd19324634846843921da25ec63a8caf0fa6054c8c14439a3122ff440d8af10b7a1d9c37a81e90e6e35b48c28b03193246348468a5f07ba21243c38439191625ec5b68ed3205e103c1ff9083154a22147b28e9499170a3c5c58c8b0e9a14140368757145e1b2c33a81e3043e405a74ac3dd140e270c4bc80a902aa2db47698bdf17d640bc27f8579081e3ea453b875704ce35447ae8bf702ba11b474a443995e21cdc88086071eaa1a643b882f9050e373c2aa897b0fde409421c8f2aa31b141c8bf814d0c46180a8c2c8071ad92ff68c48d6d0ece07a439b90d310362ff484650d38c2e197c2e2918497fb185c2d785b715ae434c3528bfca317027c04c89eb0922131a8c4c1e90e6e206c55b518787fa45aa8a9c57522a51d9e3b3900a9fa7031c7e95185a1a61a942d151839da2460c0084f9b80323e6a4c8c99107e6460e3d19092a30340ec57d47678ece404a8bfc50708ca329461a517d903e2a128bac1f5050a0ada264c045099145ce28389a0a2e3207c53e510782a23b4483847678c7e1d9c3b88a2f1ad91d9e880876722d9415e27f8efa9e7713fc0bd80728ecf07a439b9057220e459c31f8a2f050e1d9c6e7917121511d9e31f8a2f0ece0be4143807122f63cec0aa910b1e5618141db82b10a0a22142bc87ef1f523dc46608411018e08e486051078c7e45ec30b8bc7218a2db40a9914b1e75415e37a81e90c7e415c8b98f7d0c7e45ec883828f051a45d431e84ff0c0a05544ca517582f6))) (q (ReplayFast.packedGroup 6 0x8c1b9804b07a21bd419c8775090a282403147758c4a2d2417b86dd0db60834244826d09ce2694504857d0a8a1d42130c26104c7176c56242618f0e008c1b9804b04c2098c1e8caaf038a24d409d42638dea0ce488784850e9a3ccc50484ff134a139c24487750dbe42941068f7b04da006c178800e84c31884562402386e6012c30d88790396177c4a084e11cbe19843328f1d17362e82004c01d220207a439d800904c2008c4bf83391eee189427f905722822f7c2698465130909860f48009003a098444383d1155e189c131802287a307a400e88410c3a008a130c01d0c360984557877b004605347be86610cca4414145c28d0729098600e861b03d2440439d833903d6443c86290c7220a1334011c8231519002600e8023107a07a413080e50046245c880873b0e7a012c161801d0ffe3ccc2428a0909fe3ddc561828b1bda1e0c1e8817502de05e400487010e9e068c2e986868f070ac4156826c85171e2402583690b26208c2e98a7b150a298c540864b1e110986011801d107a44040f4873b0bbe039401189170e7a012c161801d0dea0ce40f58f770ffe2b0c13083d1038e05e409d813306d203644118a7b14920a2c53142618f120ab41588bb11cd2309c671820d091209b480e8369104629ec5248a8114c6458424b83eb16ea33c2072c01d03d2395a011c917003a07a4130888710821ffc3ab8aaf02ba098c56290b1220207a439d84bd0e7a08ec37a87890d96008c7ae8e690f961f248a48c2719c60a5c15e850d17ee14c422d8c3f11462d2c45489051116239c46788e50436126c07281f105ce0a2e1f58cf084c705344398cde84c3245c161801d220207a439d873d04c2098c44b828b0eae1e0c858910103d21cec2ef873d009624763c486f50f9215542c94783838e01b42ef804b1efa198433287828b271bd43c48c9900c50a2e44b81c700de177c02586f50672210488790c5218e1e0c145833306d242c43c486db1046122453d8a6309ce0fac78486ad063e3a542c98a80851704e409d8ba10186411c14590488f0701bc3c18f6717422c942104897955e0ce488790c5090a13fc03990c7112e0adc143828110463932131d10103d21cf400e82c3122e1cec2ef804b0dea078c4d28263123a01b41048c010eae1b2a600c1c7027605b4036874d0ea636742a587bd1b32197c7d28e2b1e39247655787ff1e663cf43de84cd225909865508261123a42d40e3814d02fe24d60678ac4923b2abc242882309fe2a2c0398287112e0ada130ca5b0dea078c4d28261188e1b2c54587571e562d1c00d8cdf22ea415c039491783d20074310861d2259225e3bd893505d63cf43a9854b0f7918765a4877b0c4a416480042c3900200720f5c5712281044e2be84e6803b44040f4873b0e7a1bd4818801d160a2bf45858b110eb2044c57981eb0c3a2b2c1618a290b822d0c40f81e31522326431b88dd15b2225c4c18155122e3de427f8f0e922f0554795839105a60a1c2008f552235237628a898302aa43b45f5840107fe3e9a161c01d0dea44040f4903115fa2c2c5888b0502262bcc39e873b0c3a2b2c4be8a0b17fe326440f81e3152218dc1618ad91c1e2e7c44b89830152055406380b701b203c42cb8a790c9a40842cc849716660c8244bc50708ca12242ca86db0c7e1e1c32dc9a1145d0b0e1618515130518de14781e1041a088c36e8a7920421e1c18e83dd16a10b0e0aa8fd283d700740898af303d22c2c8808afd16221d6458289c712fa282c818873b097a1bd4553889714c243241d38b4303de419c64c86350c0e183c308830d1596228c5a580b91202163c23785af0bb6171c22d904315b2165436f82c31c09044e34581e9003a2c2c8808afd16221d64582897d141640c439e823b0e761bd42f6906717fe32640f1863715b2225c530881f03de2a4472d842511ba28a41a885bb0de22e7c0f58acb0c2e175c2c780b91c520c3408983990cb63eb45c78a7891bb0dcc0e585df009604ec09c80b11596185c86288dd0cca34dc7d383fd140123762ff8a2f02a6300231bd101003a2bf45828c99162207a45858bff0dea419c345875920621cec39e85ed0cbe172c44b8a61103e07bc5488e5b0a2a34fc56586170c6e2f1a0f5c917123a2d2c46e850d0f9207ac3e84d3f94c2172c1b981cb009634fc09d813914f2408405c80d9208e0c7c186828f1a970f746a54e5b94c225f45058aa721920e9c31a830d0a263d626c4ce5b0d75225e30e801da20200748b644e38102284c475912282572bac2d98ad2803b44040f4873d025640c427188971d3a206c5818af1200a2b5c3c48c270b66165c00e8848912f07a4271910120621cec7da91851d3a225c40d8b03144e297c3c48c2706a23264424820d202614541ee90ed12f6364c14783991b1207827dad10103d21cf439d84e31d3a1bd444b881b16061e2402585d31932338c424848920260f74273851521da155450490390f921d5c77d489790362c0c671848922622b22271d10109c645b231bce290b1d138e8b3812b03d24404818873b0e7a206c31b84e29107201c52f44e396121e246718c271092122410683dd0fae179c00e85970b5e16ec5648a2709c60dcc0e5804b0cca2ef478e401d87ba083406c831b003a29da3ebc65f1d2918de0f4881b161204ac880873b0e7a18fc6b684e389c6) (q (ReplayFast.packedGroup 6 0x30bc7f08ec917322a024bdced1128500b640f802c9287003c009861c80b300ac7aa86f510e60324004886107a624ac0f180590832420c4a18aa5151e310c52f4943a0761b2c40f882b149224fc531491780122184064887307a621b401583390f3e1cdc48b86770cf2460c10389b5116a42248b2808b125601cc49ac14b0196163c0bf85db03a524ae14083c8922f00ac8b2887300121e7c48b8f49167e17fc48ed08f230642e248dd09f02ad245e0048e1b00563d540048861019221cc1e987370f3e373c10383c90502271430e8ed1001e106c443903c90e70024436886100561e7c035873710e618fc33c86732306451487288b5112f258c4c4892b1e262662439c79f0eeb3374517406b805603240048d8510e63d547be90e5116a2cfc33c8991230624c4494892300d625ea0f5cbcb0cee15e20e6c06f00e24372015c1eb00561cdc004879f0eea225c0e6911710a6215433c9183122e21043a682a71bb9245e5a4862505f215e43f741cd8012198c0e6489780121e7c3ba86a903d600ac39b889715762aa45e5863f120e2b2244bc0090f3e1dd444b4907a2fa3c4c84248b58a0e32b23bac0090192218440441eb80121dd45b088610f3e105420b918303d5225e33188528057002439f802b07521e7c43784bf2306225c7cd889d222e21541ee840b1079225e3cf886f097e460c741856d113a21541ee840b002620f21d4c211001100ae06480090f3e00ac1d4877516922d843a689c923063772443c81f204600b6524802d14f51dd6064880887530324015873f067200241d4886122b62d2475943a9819200ac004879f110e43740a683a90cee225c00488b50752439433c86771b0a1e7c3ba83990e9a0a340098e131bfa325449448b5a306105c657477580120ea433b867921ca213c1c7828d0ee9221e004879f209a2dcc4439117112f37ec42a48878012221c03790dc910f0024039814d0752213c7b343a98012386c5f48dfa805700243cf806d1b9e21cc0158861222e214c42a8679075217d442082a716810ea68078e1300260fcc0078e4d1ed626c4494402b801221cc3cf8dcf040e0f4c015911710a6215433c906d205900ae004802b166a21cc1e9879f1b9e081c1e48281075219dc33c89dd0026340a1d4cf491c3626541d4878090e700243cf8cdc907b003c36840c9900e032230ec61d12f51dd6009899484c3102c88c40c98012200406487db0ede1dc4133826121f11aa63398852899b42f481e42618f3e05348a88ff716b20a3c0f5c41710a6445c0f4d06b205503260f480090f3e07ac064886f097e460c130873705fa1fbc266806f167e15e2266c2110d5112fe206867910b1098600481e901920ce40f5873f22b20f1c26684bf009a08440368f9b0f3e09843a644bf80da0dbc06681c5097d1336064833903d61cfc8ac800910de1e7c4c680730ada134c6e789a910de3e0442a840b205503260f581e900121e7c266877500de01b47cd874d107a1cdc8018873132a032484f89950bfe02dc31f867301b22aec2cd8e6f158520f6004879f0e9a13343ba806d1f3601bc0f5833903d220f4439804d0e7e01b4130cddd04c120f63ba806d00121e7c3a684cd1f3601bc0f5883d10e7460c33c908f0bfd20f6066806d0522427c04580b701e22b0c54a90d914fd09860048e1b10aa35cc6a787e304c11dd626681eb00121aa686e879f1b9e3b443a590a10a0e2654883800f0cf217fa30ec81f123513360f580090f3e1334037806d029a45447fb8b59082e1d2c147911b0a0e2652266c0090f3e43741438ff883d720040f544bf90de22d418b8451040a10348c143d1882e405481641eb959207a4004881f14fe07ac037817102fa3d9c5ac8ed107a2105c8164485a2e22ada161cacf15ae2a0470b8a96857b03cc01d42618bca139a0f5cb3521b907a6004802b8f3e00aa072c78d0dba0af43e5401d8f1a1f047238b2e801300246e2801c8013440400e8e63003a39640048ed30039002637a910103d21cec25e801d058600243ab8aaf02ba3794072878903d62ec43658f5d1cd2390c67181ef00be116c4a141eb8f122ec43658f5d1cd21f2467181ef0a1a14c472e40638b822afa004d10103d21cec39e801d0672187400480630ffe12fa031c06309fe09848a0406380c6221c42087ff0ee9018e3ff87750ffe443c79984bb2096443c8638f3310823d9c26690590022446c8a180390d521ab427340098c3a0b0c00e910103d21cec39e800900c613fc2424063867214543ff90a51e6644b41e688411ece133421d821f20b2004488d803900c5002688081e90e76007430e87ff001207ac4438841090a13fc3bacf77225907ae19c851503d6197c2e590c70bfe44e46c4461d80120b0c00e910103d21cf431084bf0c36188430e8d3922562afc54a8ddf14fd164e89a890680470b440ef823880130074769910103d21cf439d80090046176c25fc0d722590f461478cde80c7082413682f1087e1ef480084be8047018c88081e90e7a1cec02580230eae2472011c3d100c644040f4873d0e760074004802300960ce42428a091b6e139a1e8c063220207a439e873b003a0024011837300960b0c3128b490ef60bdc6138593041a28242be826d0a8a26943a8426382aa0232031d10103d21cf439d801d00120b0c03142618ad2436a031c26304c2) (ReplayFast.packedGroup 6 0xf5e86880f51e6d0a9e5a082a707ad26460cb81a10271263640f8a7b1a22298a0e6c1cd1592073485e49898bfe066c893497b801e43ca2c4c00f00223b1449444df86da07dc18b443f89fe2d5a0e6c1cd00561cec39e8009087e21c430b8bc70bfa13fc2c484df15f6138c64c892a8b13185c2fe8f49178e1d0c3a48339125636640a8880701120f4c12bc1f503c2095c8ba44df978e137c271c19d10b9137e2eb86171256201c19c84d909be21746a087850d760f7410f82af056606a41368333103e30bc53d443f839a00ac39d84bd0e7a08ec00486f5111210944bd843f16122c0c547858909c617fc2fe84ff10ba1e1c3db86dd13ba08340c08147177a01cc53b8293027d138e2c48b030dea25ec5478b09084a12f411d8f55052626243c387b70dba27741068181027e2ef453b413f95ae2bc457d86db092e12646e186dd140e270c4bc8c4f04322dd459984e311ce04fc46588fd015e11bc05e81f12089262642e8589881610344ee443f801200ac39e873b039a222437a843f0b1242124c2c2f7089916264bd86f510ba1e1c3db90370b123d242ff8eff02a2051c27f8749011201cc62490a88b1321743db90371eaa187c17b857d130a16bc50d8373009606fc09d844d0b120ad415384e7168e12ea4c2cf5505ee0a4c30381810f0e109411d86f518f20e644c289890eae207c36e8a8b13b62a0453182190f96430c6f849898c0e31e41cc8f5505ee1bd419c917513121d2415b81e321462ffc81d49898f0e18140a88089182611924c2c363089a0654195443f9112102c206843f0876004c0078111002224a401c801b203635324bdc5c7224e402482f851509ae25ec6b987870f6e2e8407e819b21de17fc302911d050a07d4303874305ee0adc1cc84430f06083463c8b031fde2bea4bdc40b005a2e82495c617178e175c41ecaef0b1d073601580090f6a14140e689bd03d714ac2fe41cd8a0a00243da874a805700ac00481cd0ffa07ac33b867910061dac495914b205907ae01581cd03d600243cf876b1dd245ec3a68ed1051e40ac3bac417221602220f5c0090f3e1dac3ba41cd80561cb4004883d0cee19e4331897b10c21e7c3b581cd03d61d348498feb1d0628d4148497b8056200c87c483d801232fc41e4935832605ac838483d8012386c004883d1795241e56190f118b120f6015872f00121f6c437883d1da233ac85e81e9207920f6401802b907a00ac00489071a1624ae87d8267029a2d623b3cd0b0f5a10543b386c721c9241e0048e1b0056002441e8415082e44144839116923b14144439125167d196e282865a920f0024015883d082a105c88287db1da120f60158009107a241c65f89471a15241e0158009107a241c68589178eda33aa483ccbf0011225e3d68854910f099c76848738c0e180a41ec02b0fdf2a3440f8b0c8fc727ec8c589e28e7f004400989288d8f17dc631461d954a2bc453b8ad70192289a266cac3157630ec55444bf883221520f4c41b13b900b633981a1033a00b430240c9836a0032016d12721ed00ae004879f00561f6c3b6802d0422002425f88530cee385481b405986e61152016c02b0ee2002401680590cc643f202cc00900561f6c0168267029a2d643cf876d0192016442986770cf207a4872801321e507a633c867716e617d41c88b8b082a07a202cc02b04ce00b40a680090f3e1f6c35487710eae032437a8623145e2cfc301863f0cf2439428383c91c26004402c89290e6e327c6fe43c9882a31d404540599d460fdc7ca80111e26258a016c02d005600243cf87db0d521db43ab80c9167e214c31f86790cc60ea439b83b1103e016481e43b187622a1a1d4caab211a01ae40f8a7d15122a147898a80805b00243cf802b0fb61aa43b882670eda0324311904d1576445c429863f0cf200b439b8887099a01664f689dc805b2b244838aa8805700b41d480090f3e00b443784bf230600ac3ff80c9039a016445a8b3f10a6198c0358737079209444ee43c990de3852128c00f1c9a384c6fe892907423a32035c00910de1e7c39f81eb05fa1fba02cc00910de07343cf84bf2306185c311898d03d61cdc2b689b5097e254442c83dd0816271441e402d805600243cf802d0d521ffc02c806b0e6e094445a88530c7e19e433190e52306225a128c79f0c2e3d5430f81eb05f21fba02cc009019200ac016805904a222d433c91830cc619dc0e6879f06720f2439b90892306081c1e988b50116187449a90dc8c3b0f4c3cf906d10a90f2639f85790fde0bcc81b42518f3e26d202cc009179600b60158339019200243cf886110da1f8c43983d3122e1cfc01686770cf219cc427918300b222d48a0903701160944039814b0196163c0bf85e9024a02da128c7e512560a0412840598cf219dc7aa85f52166250a016c8730fc60ce4004879f005a3d2459f85ff22822472016c6f510e6245c064800910da1cfc11d886107a600ac19c879f0f7e17b43118f550526373c02c897b005a2c0c5528a8f14be2bc41cd834b188e45fc0f1861d079202a413c8e1b03020f7420d842f08620e1453b826b0366050460482e8805b1bd400480c9067200ac430886d10e6245c39f823b0c0e1e7c7aa8dcf00b225ec0488293090a188c8be90852076207c2de8bb11d1e00b45248a7b22fe18d41a5861d096a1b1c70d89db07ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd443e817716e63df42ff807100da1dc41db815321f61fcc22b81110af225740e747079466299c19b870706ee241a383ca6715521244383436792ea202c66183fd06ce0ca4195916b00de01c43b790571ff63aec7f6873510fa32aa722c7f712ea202c66187f507ea21ac6ef83c91c8939be20983489be30f2400890151be139b621f807296ff1e144bd8b7e92eb1fec4ba47758cf21dd24c1cbdf1305398e0888ba11a0e375272fc3a3142539761f382e10869396e2b18d470f9d393624b86da9c8f105c42b49758fee25d2722c3d121fe19e442b41b183621a6a70dce1b0d3d38ae0d6869e9c37212421587ce9c2f44fc5a54dad836a36b270ac3eb066a34da4bac7f512e937f64ee8dfb882e37c2542ca851be21cfc1e4c3c902aa2d626f8c153195e37b2542c415202a105c0098a849bdb023c33c8de50ee937ae20a841707e53796283848287931edc14683c90a0e1d526efc6771e5a14143da8b3d0c0a2cd44bd8cc1871a1d421e8c41507a125d64ba8d349333372c7ca497592ea202c6618dcb19822cfc4cc8ddd966a25ea660ccc121fd372e20a87b713f1330633c817a92eb1fd44ba8d3496e714148bb888682f7023c0a985ff0c0a14745b9863d072a05ec6608dbf8a0e0a3c04449759016330c49cc93910ce445c4ba867921fd36de22b82cd08a1367613b8273059608e2010c53100412c760268f0290fb21ec1ba82fd163a1a1c0d2887c98071fc460187ea9b13003c00980110fee24a22f0c40b1d790dde1bb85e11bd5225e433889692c7003c009801112c5360e3b58cea8a4b14942be4d118bbe070435e4cc3959e2b1a37ec75d03de1b2a023c6fd008d00860108cc287af012c688435d86ba0f5a5f0c15117c1340e5d08d0299bf026c66f4b5f88322d7a021c5c3008532ce38c8cb29a730efc7804c1d8f5e1aa46408c1d10a619f469c4d3f8f5e21a442986630cda21540d28d39843e1bcc1a982d30eaa33ac28f8db29a6f0c7c07480e71ff933ee0128cfa998736446614d29802642b2660c155198134462ed90a692cf00e44b343d786e20f5a5f0c99917c1340e0888ffe81cb1bdc0724d0187fe419266fc01f1d912d7e3dd8d82939b1d1c5af4813939a204a49bc67b126d16260098588923b19dc48e44f58c4e13d266ec7091a9932b63858d28993f19cc7934c8b88263c62631c5b51ded1f4e03687d287931edc1e44a1b8cde286a21cc2f708712e6e8728b6c938b27147a446e386c62e6a2d8c5b10dc52e562e48b9498b308cc68045cd8cbe1732621c6631de129961828a649827064c760497388c225ca030c2b500c125b61b9896c98130f8c6e54c018136027421b4bed8f1a143c36e445d892e1172279c78b165d117622e85950c9213ca3cac3ed0f2a21225e5c76b1da12ef64298857222e1eb42e84bb1896a2eba5ccc7870f9d2d5e0a580b6966713b42778eb10a9e09e613c885c8b9b17342d38bed10d23052567d0bd1b7d17462e88095033a068487b860495172a946ec8a5e82ef2a2c0be817708ad2a2e133863d0a461fca13eca8b04fa2bfa016c02d0fea2b3a594c3dd03f12b3e01687f921f12a16007892894e70cdc4dc499d85ae08e24c4c789187525ee295878492cf00fc04681128e7f003c39f493583b600f2467c5a70b461a942fe8f230c0920fe206885c9077102c42e432390ca215a016c02d1cb20c8a280c2950709138621f89bc864700b43f7427d954229cc4ce8a3e81932a1453d8a631502032450a42798122409a12bc41910b9075e04880170a02055c302402d805a00ac0eb87fd0e79075e01687fd005a00ac004873b03ae218c30d84e11de21ed43db89350bfd075e0168009119e1ed43db81d710ca1ffc4bd885683af002446787b70f6a00ac39d823b005a1bd43ff880104f217fc7a485fd027a13fc3a187490646420c53f883b1626075c4e48257106a215a12bc14702a201cc12b808883af384c13e81d69077449c4c48ba086470c8c16c800f1742259c198884d10810c8e4e4819b1e6d09e601688010ffe00245a48833107620fc42b83dd064629fc13c8a948a6f156c29b869884f3322c1cd8c4705be078c15b82790e9239141c2491b90ca214a467c02d0012214c42e8833106238e42ff8f49167e27243a684ff17c2424c48d42bb8a26453a13ec3f307be37520ebca950736322c0eb82bb0709075e5df8acf149e10a48b18c8b073610c4186838502be075c13e88e111be22c445388cf11c607cc174875b0d9211ac56189a31576299c5cf8e1e959f311c5274a3586be041250dc8711cd926663da8b28925741346cc85fc9107071c35d43f18a9e3ca2016c02d10062b240168803217907368498be1011504fe28289a0805b00ac39d81cd027e0fc40168ac887e3185c5e3908109c2064c495413f805a2b240168a8f00562c240e6873d04761cec00489990f0e1ed40f48a7716062bec5788a07138625e425e86f51b861b7436d848914362b5c24c84971c3e2dd410c813f07e233c4441413f95f6281c4e1813f11ce1d7447e846f1eb907a642b82db03d1286e2e3905e933307344298008931b14144de497b881a43fa220cfc5083625ea016c00900561cec0e6885710a600b416d878707ba1bd43da9037081a106c4c68441210a1b7440f86db13b62a045318499092e2dd2016c2db005a449c5c28f291741) (ReplayFast.packedGroup 6 0x104027836918d222f470f8a768dc30ea42cec79f140228ba2bfc3c917d21ffc6fe44859ae6214c206888883af37b41d4833d1762075c46784850f6a02542c084b79e9217fc25a819b175d12160eb833d17620ea446784851bda35cc20680950b022cfa0ebcbb10ffe075c3c384b7107a45c440f878715022f144018a86896f0cf43ff81d70f0e2ac45758aff16061c542b1859d0f91075e5d881d7090a1ffc1d48ded107e40da0ebc3a9067a2cfc28281d70c3e12dc2bf86e08b3b1d644018af4890b2ec43ff83a9067a1fe44448e370f6a2ef42428857138a06842ce448597621ffc242833d17621ffc71b845f15661e1c725881f21a9392e19e8bb10ffe38dc22f8ab30f0e30ec56b4bbd867a37b45d887ff1c6e1ed422f8ba1002612d45d78bbc9c6f1ffc3fc88890752214a5d8c7ff1bda0cf47258ab31c6e1e1c3da8dfb1742004c5d8896318763e52725c7ff067a38dc3da8dfb07ed38de1d487ff0ff234326f6c3a90f6e20ec3fc83a90f6e356e3ff8f8897cf200c39f4b9585921d321d4c6770cc60cf43fc87ff0ce62aac33c863f172a0ea25efc75105461fb25dec7870f6e31bc41e445f88be2a225cac3c912c60fdc5fa8f9495671bfc3818ab296cb185c4018e4b0b1d2cde17c81ff04ed20f656b8ab7178a389232dc2f904ee0acc3f6445f903e2c0a19ec80308be307441e886f123a21b43398cbf1b16196c4e283dd0f5e1fe459b86231eaa187c13385790e9a373c67582a310f60d4c3f688070836065c392837b172a0cf45458af9161a290454689b914b92a2e6198a8b07622f9c40f882b145a0c2a545caf115162a3a59bc91d1b1627143d785fd0bfe356c27f819d0fb607341a9483d9006117c3398d8b0cb6271483d85e90c2e41fc5e385c5034220f232dc7af0ce62d9432d8b6f06a525d657d8a5f1dba290a22fc45f0c2e198c5e38b3f1e92362c0ce84b3043e3c6a22fc8030f5e37b422f8d8b10a627142f4891d09663c6c374821f05ae1c943ed819d08361d3488e8285046917a62f487418f5e214c6c587f91eaa188409f8b37111210341a945e99b161ebc59f85ff0bd206741a9445f8f5e37b43fc86770cf237ac4da87411c6e1ea44ba845f17bd25d63d789750a0e12cc78d821f05a232043ed874c92eb1fec6a282d319011d0633b8679177a1ebc4da8deb1bda1fe43a084b30ffe005c28389750c0601bc6a447418e820eca6adc5fd01aa356a722cb090e122bea127c2f7089a093c15b4d5b8bfe06744334b378f76356c429840b111117a63fc87bb1ab6214c2058f4288bf014400b8b370dd21bac837860308be08cc2c781571fe6201c1bd85e902d604c271bc86f1c6d0ec640f83b094e72be45868a41151a29d45398a5c9bdb1ebc1e48deb0cb6362c20b83529bd719dc33c83528d831b040094a1f943e298a5efc6770cf22f7a13cc7b904f12e0e3d28b829bcb1064843430384560c0a69fceb10e6934160348330993b19dc33c8012927324e41e48e1317d319dc3da865a9263003c00980388eeb0f243ba89311c2605545f44a159502298c5ad8a1485d70a0417582dc968b34f45a24c7f8cee306a5f4c67717d12fc63d98e90931b1ec44c64bdf89660eca59bc0d508c60eca567c50710291fee3d9875483af18142fe817103ad173605183f50b9a19e420b8d8a8b9b0fd40518acf0ce619dc2e68727177a2cdc3fd4bbd8032004425987bb1acd1fee1fa8acf014619dc1e48013022200fc78d45cd87ea2b3c33b80a30b9a1fec59bc3c9001d173600890150f7617323fdc3f5159e19dc05183c900261fea568c7bb0116128c3744acf87ea028c5b28bbd166e2b3c051871d15a22ef405183f516ca2f7c3d7835297bf0fd405187b9011a1b046828a04977b028c1fa8b6502aa41425b2c4151ab52cde59b801110d2028a59bc3f501461fec59b88671ab6004a59bc7b9095a1ba2568c3f51a7e028a567c8690021288655283eb14ed0b3e2a685510dd10b2e16782cb0dd50b5616882d50dd507e65688a6f03f22882500c2870ee21d324bac9c10a0e26f24b4c6e70fd923460378b6490d314143d88b8a90cf0ecc10f8b850dd51fee01e803f0ddd1b062568b368bbb004c008887a8b9b1bac11781df193a3d7a1d9c6ef05b21ba20bbc7b1076503562a585470dd1028e1fa87fb02ee198c56788d110d2214c76385cd10ce17743da8417082a2e8400780a301aa1b02433c3f50fee05dc331886910a61e1c56788d10b9a1ed420b841512c61cfc1fb8bc51f291b0620b841507ba384c7318f9503f224b2051c417082a0f747098deb1cc60fdc051915e86f3150436040d580960de406a48119e5e2044210481395b229e453081f91451204616687f08eef1dac87d46a9850e1ddc3a945d182f6054c8858caf011105ee04780911bc905de0bb83f50ce62b3c76387f50ff617440bd8867177a418c42b45d58806215a2e8c6730fea204c4b488110d52215c20a8413170a17542e84969812237ea0bdc09102f517562a585d4927302446f6490780de01b43c2487d92d226cc4fb8b4c90f700fc01d85ac90730bcc3f9c22704e917562ea86048e6b13b427585210af91c1e54a8f35149d0ede2078a0086eb0ad41ed436781f22fc20e7c8391eee13fc5ef4177957639144058cc3127225d4722880b19860d9c5618c7f0e0e1fd443d82fd0e6a)) (q (ReplayFast.packedGroup 6 0x2c43db84e305d61cf40268d3e890b1fe4034846700a211fc239833f0ffe0dfc2c685830cf219dc33984851a7e00e40088f7b0f6e1d343ab83d908be3d741cf448588f611cc23f83390e7a1e14159806d200e2e841eb42658cf219dc132801087b32c1c57c8cfd16010dfe33c8677079237c45428d0b07ee42ac4ee433f8cf219dc3d786cf1bd627042678bce83eb1b6c581406980d207d43a086210c3e3d54028837f0b02162c19f80170a4a00b41ec87b50afa003c2728c9b09750f663fc8d5b10ba04fc206800e867f1fe403481f50e82200c2c0837f0c42187c028833f005a0ea42be84e50912157428a90ef00220f64242455d83ea160403487410c3e18841bf833f005a01441d4857d09ca12243fc88031eaa12ec8b983d98f0e0f62292cbe91bf6003a1eccb170db6117a1d4c0910a0a205219fc05117d237c46fd833e86ff1fe4156433d86fa09ba0fac80703e9055e04783c902ad07d603485ff0ff20ab40fa81510f0107d602880690bfe0cf4714858f0b8e1fe415688030ffe17f450484ff1e922cfc1bf85e9005a2c5c25d84e9075200e40088147033a01cc42e81f5050a1e1c84d439fa07638921bfc05100d217fc19e8e290b1e171c2d787f9055a200c3ff85fd1e922cfc51781531a1a398c6f88c8313322a14149910513ba2ff449687870f5e31441a2802f00361c243ac883b07ee1f2432680e50de2284a19ec0510bfe1ffc2fe8a0909fe3d2459f85db067a163c4b380cf1be230f42f485a7005a12ec27240698ffe01a441e80b104cb1edc4da40bf94ca2c6c52e40b18cf219dc81b4069900e20f43ff86790cee40dc3fc80510ce620f4058880306fe1ffc33c86770f6e09942ae8015002e353c05f841913da0a7444483a900d2149475d40bf8ce604245ab80be853b089c4f68533111102fe6b580a90f6e1fe43398b81162e19e431f8109016e17ec4d084dd137a1d541ec87570a160b4c1648f731112113419987ef08be2efc83a8b1f18660a0414e80bf0afe2c244e18afb15ae1bf47ae86cb03ce2d1214ec30d18660a04187829d073e15fe40f8b8f15010e7e4e18afb151e2b5c7ae8027073e2d122aec4e31a920bac301873d009a282437084e889c701bc03689bd0f0a141c85742eb9a92180c28384ff011601cc0fa8221219509963db87f90ce6014441e80b110060dfc3ff86790cee1614837850709fe282437084e709ca0ea4132825d2196411c04580c9019601cc17583dd1a82102c4e884d594ca207c50a437f8bb6163c83785071412138a140ca7701a7207c53140c988323f1a058c80700a21ebc6f5855d107a1ffc33c86770ce61fe440186d1107e17ec27f84d50b1e02e406980cb016235ac03990a105020ad41578de50fde2e04006840b089a0b74114837e801b2c6c00680c91d3e1872069c0d3138201b45bf909289ab16142bf80b7021238b411984d4907f41bc3aa858f05a20b543958be48abb141c2ae46d18bb60cf42c786d1019e141c27f89c100e63dec84982b318bd20f63ff86790cee19cc31f87f9079237c46858c9d0222003c7ca8bfd19e600fc00d88ed005e3c6c41dcdf11076201c49c483b879227741fb8e6300a212f44018a851a522ffc0f385131a7a11bc47e8ddb0b2d003652a8a11148e29440068a4a8d6b0dcc35a427f882a09fa19fc01312cd00360da833f00191b862318d4e8a27144c286869880d301443fc83310a6601a41d48a090c051b46837858f0aba15fe04586cf045e135626a86ea8abb128c23244e39a9e1394273804b0e7907e65378f4f03f10ea639e804d09d10cf606385db0b1d025620587b710b101463fc80510ffe2c3404a9052855b1edc41d8d5a812b01443fc83c917d21ffc6fd910480a30ea40288ced10060ea40288617167e2f1c04a833d21a61ffc6fd819d10ba1e1c1569085103e29f45438bc515010ab641e8b02812b201c02887ff0c2e2cfc04a82ad0f6e40da156c7f9067a0ea402887ff0c2e17f45e3809515de2d942ec804f1e921cec27f8b3f10ba087c15681cd206d0ab63ab8785055e0acc13881d7876225d204ac7f9067a1cec02890d30752185c7a48b3f0ffe28bc1e4857f173637c43ba8a851cc60a1c08883f712c624c47ca858911f223b400d833b03562d0c8af81e304e234a45e282ad08d21e2c1c783dd1a6d014640381d70dc20cf43fc802b0f3e0ea40288d73138a138c25a809503422eba271c79f167e14143118f55193e099c2a08bde812b0ea43cf8d73138a0cf446785c9096a02545d784190aba253a028c1d70f3e0ea4028885c80d73d242fe85ff09fe051c133908e80a3075c3cf833d0ff200ac370880300d602441d48cbf07ba27142068197033a106c0d0911d117a2c6c3b88dcf00a21b441bd8a8b018e04c2035c1d7123a0ea40eb84e30dc21e7c19e885d10a635044378c6f07ba10646758b1b0eae207c8be806b14f618d43478c2e89c71fe455583a903ae32fc19e8b03156e2b5c248883f0752075c65f833d16062adc38187f900561e7c36f84e3041a02441d48cbf067a2c0c3cf8605223a22f428387711b9e290c04482131f7a29da45ec605223a38643b882f90fd920fe3fc83a903ae32fc19e8b030dc22a3c578802b1c4a32fc55b84910e061b7c106883f123a277241fcab70e06270c503897914be216c5528c4703c6416c179827104de) (q (ReplayFast.packedGroup 6 0x4b63fc8051009a00ac006802f025604143ff879f1eaa188c133812d1b9e250a096c56d0a0a2f7a095cb3f005e0034026879f00d61ffc4ee8c6f001a04162ce804c805f01440269165005e188c08240b1863e0a02017c8070792023c00685ff1e9201343cf82570ff2014401580b110b6024c3ff802f08ce11fc0968b1b0256171c6b985a707ba0b5c06c80b50116432c22f81e302ae207c18f8a6282af2bec37c86cc825b0f243ff87f90fdd04ae028802f08fe119c3fc804d001a17fc7a4879f04ae00ac058885b0792023c04991650b0604140e6885310ba01b40a587570fba0b5c0458b332196082c02581f88163023c04988671b1500be1e4808f001a17fc577804d0f3e095c42d80510ffe1fe4271858f0b8e04b442e400d8ff20144026802b0f3e19cc33b8679001a00bc6858c9d1ebe3e546a780b082470bec3f540b1809a00bc3cf9033009a22746ea87f900a200ac7af83f710de02c4233847f0e7e1be47ae86cd0eae07b46e3915e81630044498805109d6176c4968b2910a900be026886f0bc10036403804d005e00347aa85f50fa500be01787ff0161003602687ff005e0f4c028800d08fe119c3fc86730c7e00ac8b2879f0246055c0e980cf10aa0b341698ceb190e1fc43aa87570aaa17ec0bf81a90fde075c58a8f5d0255075e22f8f5d0d3e2ba20e9c04d0f3e01448b287f90056048c0ab89ed0ffe00bc1e9800d08e611fc33c81d306fa145419f808b23061d5c0eb8d0f05e6088426d827483af075c142415784ce01cc17787ea824701343ff802f07a6014400684730cf219dc8b2879f0b1a041409181d30a2a05fc04585fb1ef61d52091c7ff005e1fe43f7804d00a24594082806d0f3e0f64006858d0ffe00bc1e9847308fe1fe433c86770ce618fc015812323061fb40e6874d0672022c104855509b605fc14c8d270352036407882711636110c51c893d02a316cc34f4123809a01448b2810500da1e7c1ec800d0b1a213c3ff802f07a611fc3fc802b0eae054400a814b0a2a02dc104860301b2048409180f10e8e09dc58d82dd041a110a0a8c05108e611fc3fc804d0ffe19e433b879f067e022c7bd9095045a0ec2017c051001a11cc23f84670cf219dc339863f0ff20134015879f0ffe17b43b383c91be21494542877519e6398c7af8bfd13ba3e541fb83f311da00bc47c8b19074e3d74186893f0ec61d9471f8df903ce30fc485845d1115003633c86770ff20144026802b0f3e1ffc1cf800d0c463d5413288030bea099c8b987d30ea2342c08889dd12621a8c151827104a100361cf87ff0cf219dc81b800d009a1ffc1cf86730ff2138c4f68b5d025b0f744e884d51a8100361cf87ff0cf219dc81b804d00a24594006810584ce42da006c67909c6074c026879f00a20f6442787ff073e0f4c33987f90056200c28a8105025a055c13e837d17020f4c00680b902fe17ec3aa84dd05a21d5c0a883b1876240f228ac14b1c39138e02680510bb6163c0678267214243721ecc7df17290e7e33c86770ce618fc3fc8051009a00ac3ff8767079237c42928c9d17fa0fcc4988cf3007e13a427585550bb63134496437f822e272a175c04b12ed0ab61158f628553176c749429d809609c2015c72300550a1652e8af91602307c52041578832055a13eca5d151a2b545518a75144a2994633422d883208b416e422f826a25dc025837a83270da4025883882af032481f415184de269416e412d92aa1c8c1178ad08213274c73289ce80d30bcc6e0404d809a198c30b85fd09fe1fe402888030ffe2f1c59f85d700d2052c5cd80b302a2163c83884670f6e0a7442e875706fe0f64084845e80d3201c03441099eba4602034c04d0cc62f1c02888030ffe185c59f8f4900d21fe42eb810908ce04b46fd892b011227240c9819b050a362c35d86bd162e155426d88710b1a21744bb8787213a0e040ab412d8222004401f8f1b21c104260268663178e014440187ff0c2e2cfc7a480690ff2175c2c780b91c5204246fd81c1143606740cd86bb1b1621745eb8555162e00b43c384bb09d6012c0968157865640f413e825f207504267098ba1022244144ee80111a0600e401f8f1b09d6336439e894107e501a604787b709c6055a026c80700d21fe402681090b0e0ab459f907d0bfd0a765f090a122390426026805100d211ec23f87f90ce619dc33c857d001e0f243db87ff0b0616344de85fb016e0364154810901e20a7439e8b1c821311fc3ff858308f615f4084839f08ce145458b846708be3264175804b1e050aa61bf83390f0a0abc15482dd041a08a41198a731b02110a224c711147d110e1908a1f14ed0ce619c82d50e990dfe10f88671ce61bca175cf5d0d9a0bac82d81ed0eb2296a175ca430eb228fa026c05100d211ec239847f08ce1fe4175837f162e15743ff85870b06163415685fd0bfe439c6fd8089090a27240c9819b005a0a1442e88570b4e1e1c3a188891a7e110c84e804c888704d461486b50666110c22482b703c6117c2bf8b31172228aa2bfcafb1c06290a2aecbe9075114565838af9161a1d641ec4485a17e44720fcc1f91eba2b4c5118a5914e22a7c54480e31e1907e60fc8a5686ff014423d847308fe1d046c587af167e27244338e730d9d0bae028806908e611fc23387f90ce619dc33c833f0ffe161c2c1837f090a) (ReplayFast.packedGroup 6 0x1ed427c8c150aa50cfe193800d06e6201409285d30bb6177c2d780d907320f2c1da833f06720bf4437897112ba2f34206821e867f003439b833986722b5c5788f1115c90ce64568c78864f176c4008d3486470c8c13a844d064e08e2191c093011e0bc413a821f08990bbe1b9804b0e0213b427581c50a420a4e1e38fdd00e5098e11c8093011e098a140c80104fb201c69a42798076042c0fb822304e5098e25d80170215061e07781bf0e9d052e10e88d511b2223c040864909261652095cec31a8600345414123909621340d340b190ea3a82016c187030a0c7a006c02d0cc604ac5f7800c80b31dc468b87ea801b04ac0068123016200360168663001a016442b90ff005a186c4e4412b8296207c006812b14fe14143da802d0cc62e2c87e860522e6098a134c9f7100a274a0f5cd8b083209f20a5c02d10c60034564412b801a00b443180b11592003485e40b1801a0f246fd90fe81473d3469087c880b300b43318c4305b6215a026c1bf00b100be3d684be805b00b43fb802d005e003405187af10a621ac6c58b83009a1734058814b1d7e2cb409585ff0b4e07ac40b86ea8257003401685cd016200bc0518d8b0f5e214c435804d1706052c75f812b0e4e1bac2ff81eb966a37745be414b84fa14143be81eb131904ae006802d005e028c3d788530b9a362c4e2812b0966203c374412b801a17340518c7f10d609e2082c46309650136006802d014600bc67c402d805a0412014cf9d005100b6017812b005a09a41f8804d001a2fac59f83a902960a02134c04d025600bc13487b51796343213bc71b0dd109a6026812b005a00343da850517d63cb46ef8b8b029a05541c6808d04ce2d1a026c7fd025600b40178b79016200343da850517d62cfc79682771236327c3038b491d7e200424484a509620a4c8018b17157e09a454a8ac100562aa402686a1098e32b411d8cde85871c1c533429980c62862095c02f016200b419c812b1bf6048a095c7fd005e00b4058833905de04ac4e2829903422ebc25a837d0912106c2068cbf162e0b0c3c38360858700b401780b106720b0c095c7fd005a35cc3c3802f053232fc0588339001a2c5c0958101175e122419f412b805e0034016832301620bbc19c835317a603dc4008a7f146204aa1a9c299005e32fc58b802d1ae61e1c19180b105de0ce4244835306fa0d86400836086fb03dc777436186c21b6c3998a6c86c31b6c5444353853200b4017885701620ce441984b6867f1b6c5614299805e02c401683391b160a6460e4339801e1772177d1430ef60a1c1e18f2b168e0bbc6c9887a85df105c80a801310f500b6006802d158d04fe2828b87027e351437286ea84cb2174615885684af1e3412b402d801a00b413290f8805b00b43da802f0a0a38e4429412b957e2a545278dd9143100b60068abb0ffa0034589802f197e02c4095827d162e09941778787005a32f455f90ff15862a5420d86dd099a083436d848906720cc419480d901ea0ccc2f28a191b5a275219cc85710663d22177c02f01620034220885c84fb362c3d7841b06a504ae3fe827d0f5e00bc65f826501622c5c00687af0f0e25644f389a314fe299c87f8ac30db612640958a95081a0c8a168c213049109f613e802f123602c4132841d0587214c14cc83313910a1634887ce84fb00bc42e426584ca00bc13e87b5123a343213ec27d001a0f42140c43f0c7909f6132802f0ba200340588f2d21fd09de3da88530a0a2cf48a18837050e1d42132c0b1005e003413287b507a232ac87f4265805e02c4006826510ba214c87f8505167a181441b8cc08313228c61f80070312039c74c4269958a3c2c5bc844084cb105c42e425784321b72128cb21045608cc7dc8b8c846708ac7eb418991ce222c0738188845f08bc583844915ed08be6958e7f148108b62058ed48207005c08140b18792048c01783c90f6e214c058808f012620c484940b1845a1edc42e885305a602c4675422d811e2b3c04541038942040a0fcc80514bd075e492879883a7193478241cd917207c2096c329146a0cc2095ce4d1c3d03ae3db825681633cf441b9120805f19e433b802f001a43fa028c03301d500be028800d014604ac0588c8110be21ac3db83c914fe2a545648a33025a08cc01786eb149e1c741a389b9158104b60068051014602c4640886b152a225c562812b14660f2453f885f15920e744d68a6682571ca45f840b1801a028c3db86790cee19cc16b82d310ce3c6c3aa872718090146028800d016221942f0405180a204aa058c3c921f101461e48673001a02c46618b13157e2b0c006863f057219cc55d83c914fe2a54400805113ce2564527834b0736311c1868dcd1bf223ec0f3826882570f24091c00d21f102c60588105801a2b1a058c00d079229fc08284890161041654a87b71e3638b41068a671462034e1a0831c816300343398b13001a19cc028cabb0c7e1652026cac7152a29fc5608a4f14660e6c746402f86c23e3a015d0f515890036028804d001a198c4369136801b01343cf80510ff200ac09586231eaa099c006886f02450036403812b1eaa01343cf862304ce373c8b9802f001a1fe402887ff020a04b404487ef0162171c07e85a6816321741ee819708362cb458d81cd13a202c461982c301c6034a0e6c5db018e08ba0abc0ef0531)))) (q (q (ReplayFast.packedGroup 6 0x265488285af0022004c007803f17420fd42d483d887eb0fd488285af00260044007842316aa33ca211c5af0022004c007803f0072108c21c8b55220510e62bb84e6884716bc0088013001e108c49685bb16aa3e52211c3f708ce004c008800f100e384c21191030e5a1cdc4948cf722bd108e0088013001e00fc5d08b2687eb44140088013001e00fc5d083f512c6440c2e18995164e24b21fad1050b5e0044009800f007e00e45d084ed0aee33cc5cb899487e316bc0088013001e00fc01c86f507ea0fdc21191050df21c0c1f844238846258c2d780110026003c01f80390dea1fdc3fc89d488470fd41fb86fb1b110fd600781110022004c01f8c4487e31cfc4b184eb08fe26521ecc0110026003c01f8039220633cc2bb872309d90f5603682871e790f4e4ca80130022003c78a43d198aa397472f843687933b947aa879d14010a4e1498ad6878318a46d743b18b42068c1d943a980c205f4293846112be01ca1cfc8b513050e760068a6b15322b843cf889c871b27bc0068a0a86bb207453c800d14d50d4e4b2879d1b661d2a19fc7a717410a4e513829314ed0ce60ce841e85971524096429398c62c4213cc2cb175509b6113853284c73ab44fa8390849f2a9c5308cd91621091e07185b51e2108264d48ca522e507fe3ad8f60836318340d8418788b6126a096c1a301e1049613a827305ee0822085cc231642101c5c240f380960dcc09282fd0b7225b408881bf01e60acc15282b1049e26444b286e709a2196a079c04b01de0bf41b985b912da089407981bf17a204940398209021624d4251847509d204b40268457034205e4098412d8fb23f8a085c3730186061a079c06f00e215cc104847d0efe25a427440ef900203bc2ed8ac901ae42f2077c0ef06e6012c09b8941048e1ad406880c5037e2004079812d021607fc131827905de00341fa800904d909e6131812d01de1ad40df804b06e604dc068872b100a049400989d484db3c0c27587350a422cdc039426381de012c1b98137018a03cc35a81bf025a042c0ff880101a2091c4a0803f0946118c177800d07ea00242fe8a0d1e0507fe2d584a121dd04b613180f300960dcc077813701a2091c096800d07ea00240ff82f700e615a427b907909dd07fe13180ef00960dcc09b80d1001a0fd400480c5048e09d44b681db007a07fc24f8fe900e5098e123804b0e56129c276856900e607fc17b896c825b2004077804b06e604dc06882ee81e7200407786b50352012c1b9813701a2250431f80f31aee1cac39c80091a6a19ec58982630d36047e4568ac881e703bc35a81bf00960dcc09b80c5128203c4085912f009603bc35a81bf128203ca085c1f70d720042079c5a901e31a04006868681df2004096810b01ee03cc07780f10e72002408f824702b203e41b9804b04f20a4c17882d704da10e40fb8073007611c4193c4fd22190a4e5d08423094a0ed41ca8287051e01cc01d84710c6109e620589e51741091e1b980cd038a1c02096c10b01ee03cc08f83730096091c13c84a109ce3f9c08f8373025a1c040e28292825b0dcc066811b025909e601d81f70d722e8425284e70a862782123c10b01ee03cc07780f10e72002408f83730096091c08d81c504f22e841498471007607dc35c427993ca3b92123c10b100e03dc08f837300961c04066812d08e2411c0fb86b917423e4c69a410b86e6042c07a8279019a046c4008247064e15ac2b88ba1080a04b2193c11f01e2042c4038801048e34d467084090cda0d72123c80701de03c439c800901b2091a191c49f09cd09e640380ef01e21ce4004811f01b20dcc13c870085df227c564410b900e03bc07887390012047c06c83730096042c78e8279839609e2004c00d0011042e0788ff301de047c1b9804b0122023c0d081bf03461c04066812d00e2042c26784d30976118c177852b064618bc6708d348647006474d8483078218ca177c1a1025a3fcc2968aaf167643e2085c1a1025a1ce406c810b208e11c427385710a46146486682799002091e58982788217068409681a30e721cc439b80d9003220041238b130216139c5048523219a09e61318abb1e222af2085c801162600640d08ff301b20f545d990cd021620041c890f884c73a9457842478ae2139c5d986ba82170e641da833881e303bc08f804b01e2024407b81bf100a091c085801913b1042e078811f06e606fc380804b01de03d418a8d9c81e303bc08f83730096042c38082ef038a098c5d084a51aee127c2a7854104f213bc00a80f11002367411c81ff04ea01cc225843d08f6216469a4263823e0bbc077837300960bc44b6827503ee089c13180f30942168443d410b81de047c1b9804b01a20314066811b064e411c19184eb093e12845d0810b05e21fca193c01903ee2014605801104f212944ea4323a08e11c41e3807305ee0c8a077c11f06e6012c395812501de2e8425382ef09da03142a28c231832042a077c72b06e6012c658811f01de06840df80890e02128c06684ed09d61484096c3c7130a01ca092c22905e209d208fc1250ba6047c1b98327067e0c5c1a98403072211346738ff3033609340964353864e0dcc2ef811f0bb6174c092833f06a6219400683619a4a2b221a9c31703fe137c006845708a20bc4201840d08122e847f988010c6605fc0398569111a) (ReplayFast.packedGroup 6 0x50c1d38a6122a2055c210413f8eda2c443ab8af30ed61e7457e8b0f06822074573826702ba1efc505897d0e8e3fe4530863500ce09ac307889081ab01ac133876d16221d5c01e879d092629e45878aa706822074573814d0ede00fc39281bd0fe204fc3a38cbb01aa3fe4114828b14c2363414e413f96222bcc40e8ae7029a2a9c3aa828d02860e9c5309151084204fc0488c02837b01ac133876d16221d5c01e849314f22c3c5538341103a2b9c0a6876f007e1c9417987e101aa050c1d38a6122a220440abc1a50c09050e439882e81ab1e743b68b1104ce1dbc3ab874701aa1414283814d1ff2003c53083a70c6a10bc30383dd0bfe31d4618867518e103566d9896480d700fc2498a790e4a1e745878dc70fd21fac55382df06820354588815700d6050a0abcaa714f235d454841438f3a1c9401f87eb05f201cc06a8b11092629e45878dc7154e0d0417982df0fd200f4579874d0e9614fc65d800f028a04fc1c8839902f205f421b81b514522b2c2ed81570b1e36fc4b9413f87ba06840cb842f086a0e9c0da8a6114520dc4066874e81ab1e74392803f0fd60bcc17c87e90e9a1d2c28c853f00e6003c5d486e90dca36cc7bb820109e900fe2498a790e4a1e74587813f10ee1db4553874d0e961ea45d486e901aa08341128463007e003c0a180710dca053c41a834119520e420a1c725027e1db43ce874d0e962ea437482250f5203540078143041a124c53c8b0f10ee2a9c1a0807307aa3454548414388c600fc037806d028636cc3728627039e2dc209fcb11007a2214126877104ce1c9417e80fd09261e743d48ba90dd208940de881d15ce095422f8b73027d095640e8ae7001e095433a8485159509562598463028e093e7aa8aca837b1c943ce8ba9041a124c53c8b0f08c206f2126c72505fa03f401e849314f21e7458787ed0906083437485410af206f60798de31452365456c40fd8f3a1dbc3f6806b8a321d2a01ec7250f3a2c3c126803d00d61dbc2ba87ec80d72c3c1268875007a1c943d4806b0ee2133c43a8725007a1ea4035877104ce1e7437481bd01fa003a0dec4a71dca051e0a3860280d71e743f686b30d5a15bc007806b06a503f68628ee4807b124c53c87250fce1f7c17c82f3007a1ac435b80fd00e606f40e3800f14522edc56c85bb01c6375a07ec2f30e4a1e745d486e904aa1d2c28d84fd01aa13bc00784b3032a169a01ec2f305f21e741278073007a2284007403d8f3a1c94375809105f21e74127807305e6124c53c8725044a09543a5851d0a3613f4374803d0b5e1aec2778d09096500f601e80910976342407e85a70b8a2b2a25dc48915b212cc27785df1d5e1662127c2f90e4a1e74037824f099a1d2a127c2f3001e1df4037872506a509362498a790e4a1e7458784bb05be0bf417c82f3154e0d041278073049a003c210856f0fd21db45888d751522133c26882cf0d7d13460e38f9722760e42126c79d0e4a093437544cfa09a3b92127c76f0aea1fa2126c49309760bf417982f90e4a1e741128253049a0954127876d0c5e1d343a587e910821b9428c8f76849f2c3c16f8a79154e0d041068b111aea2a4426787570ede099c3f081bd09a22984127863515b2181c68486be89a306f41df917904021afa127ca79049e0c8405c80d901c604c451444cf8f3a1d2c3f48519099912ee392879d0fd622ac3f8856f0f52003c25d87710f3a1d54266c4a712c912ee392879d0fe215bc3f5876d0f52003c3b887470dd61b94565862d0c023b9225bc9a504e112d67bc840108a5129e6cc8db28947072c2ef86b4892708ac241c725175111d65f585050ce217f40b887b10efa26844438aaf12f511862538d5888bf024c83b82cf0e4a08d219ecac10e122b1214ec29d06791176151830088930d7c6d143d98bbe012c1ec402783ce000c013830b02ca366a221c823104a1106553800d15310ab620c841b055a003a21cc04b1b5603e4647819913f9108e01980350642264a1fbc37317f10fd62d9869a87e72fcc00743f18836003a1e9ca991ca628da197c84910421e24570430f9aee1cd2150c1b50b7e1a82008c30b0d961b34187816505423dba007c0110026003c1e9832f1f4e00347ad43d98aee1cdc276432f8022004c0078f3e81a30bf439b8d52807315c469d401b8022003c00985af16aa44141fa8011001e004c01c8ba11f2a440c67985bb132a24b44038e130036108c0e5915f12ee02e418781ed17cd006e00d8dd507e644147ca85bb125a0044009800f132a0fd42d780391742034409981a90ffe277461783eb103a3e9c006891281a302e4773401b87e644147ca85bb125a0044009800f132a440c1ec801b07e216bc01f803901a20da41af915f1c260b94401892903da0cbc27584ed08ce155470187cf07ee1e1c6b1432fa2be00440078013003624a419787870ffe34bc2c489dc865f00440078013007e0444379873c81a344147ca85bb125a0044009800f132a0fd42d780391742044409c8137065e06a406883dd1c2630bc78a43f58b5e0044009800f00722e8419983f507e60d2c1ab8e13125a04dc068899487eb16bc0088013001e00fc5d083f5124616a4211c5af00260044007803917423e5467985bb128224b21fac3330b5e0044009800f007e00e45d08359125a04e42d481cb19e50f660088013001e)) (q (ReplayFast.packedGroup 6 0x1b545ff800903c618dc09241378096171c40f8a91103a2b9c5878709174604dc582800917fe0aa40f18637018d1a0e1ff84dd0b2713fc8b540458402069a002cdc5000a2bf42c98b10800b2c2c6e280450ece1dd45888aa7161e1de400286350d0500162338aa715722c445798a0b12fa271c3038acb0c22183c4038a6121920e9c3b1863d1146336444d88bb120202e4024846f0b1e00142e380c115b206d45bd8d23086e381c6a347798ef22c3a3bacb11161e16bc565880315fa1dd423387798e121b223bacaa7100e29848648cd901723bf431a47679b8a2c2c5658b110eb23802022c0450e6b384457e4593900634ca022cb0f15e63714585871516222a9c3ac8c730e6a164c2338acb08d211b466e86ab05c61d647ef85630b7a1c54505897d138e0d2c1d3863519b2079c3038611017230fc451858f1116226c74b80ab145201142e484c715b214e42cb864d1a8d164e3ac87150d9112762c9849c8ecb1cac58247638eb23b720a3c17d02f2051c28380b68e8f185c0a986650bfd0e7e1cf90691ea906760ce80148e832d040e7454b8e9a1d4c2a585088e7f35a43de4739871e1044207800e8e6b2c2c62b8af28e671e743a644cf8d8a202c6b786f9099d161e2c3815316e11016202800f130a089c3c143cf8e560f3a376c0f90dda36c43908667001d1ca63e487d1052e0b046b244418c82192c22047278e56308a06accaf18ea21a40a980d48e3b1244549471b85aa32d43f647078e0e379a385c85310aa105414c4707903a294c006881b14c11bf626a85408af7083478d43798cd2168c1bc857a89e71e3427946fb85b6415232ac85510a6105426a44bf90a612fc26a44f79f8613dc25f800e8a83150442b40e18caa03842cb422185e6023c025895d04420af452646f785323f241be800e8ddb19ac4ab42c58dbe0b1436d46e7818e04da154c4a108e60aa20c9c5d30096064c64981bf1b5635dc00742998cf60a62370c87f05fa1b82372c62d1d411b862bb8cca8da321b468986cf89aa214a361c72504561bb235cc86f22251ade33a8671001d1ad61b48406827f16a42d180f7027d101e07c8bdc880b1014203800e8d670bec03946b189aa2162107c86f0f4a083a356c6ad03360052356d0cf0336005a351c87117a91a1e2e284b10b4503ee0e180fa81431a6434d8511014100763c587c11c2e0072340c79d1752016437243f7839621fc1fb44df8a92137a33cc20d175119de3288e2a8ce71c2c2b18d471cb61f443c888e703fd19b60e5836508a9145639b8d0e883b14543cf876d16c233ac27b841c814737a4051453b8a760b044734663817202da31ec75d03de2d0a319ca8d0c571fe453f412b825618aa085c71f02163d4a318c3690ba610e2181c72b17e20c0a1f9c86307e627b4317c4d510ad18ae54787ff14fd187636586c903ce12ca300caf10ac62c222fdc00d11b90e7e006839e87930f2484545f58b7a30da2f5c6f70df902c631580b084af1bdc12b45e9801a2b2a0acc00d191505263d7874a80d70524035414f829e01aa07fc0ff00d5030e061806a818f031c03540c5818a01aa0aac15500d502ce059806a815302a40354017802e0562083c017020d005600a81588837106c10f45e58f6e1ed400d45dd8126023c07880ea89c721c44f684e28b7f012c59245b995ca2bc43208ad68b6b206c573416b82ea05ac0e745ab94422c422cfcd790b4516765788aa5036a289a1f9c9ed08360fca2c6c7b709a905de5f881768b13078c49f45839006160c15145879ac21616145800e8b070034699457f995e3e945c542a38ee6393a0bbc177001d02d61fe8ef512760eec680844f08a229a422e82a300e630941a480b500d6304c3bc9155116915e6584881d1d3a003457041d1865604e409b8991019e07422aec40308a1154e0d9869e85270a4c5784545895e1ba22a0c417001d14ce40d8aa48a5b19ec66945258f6a1edc0074523844a2e72082c2d31c5a04143fd452183463dfa28aced90a2a00bc1f8451d95320f9454140b7816e01aa28ac94709aa3c2a27bc855034a214a07dc40d08a500ee07d803a89eb215c206800e89db072c43f845689d70bd42058454888b1fb422287e889c7254450d84e289d3072c2ef86c289c719b400744df834a03c2265c7bf00561f22240c4cb0901135633684d489b71544078430188a2115c166830089ab19bc00744d38346003a268c3691f6d133e01e8b04899b1e843d1800e89771bdc3c5915d0f9112ce447846b1695129e39b829c890b1ec42cf44838e9a1d5428f850888c30d8c612445f881e3c82121c2e50e1a090a1d9c0910126107a1a9c395071e067421042a1882e105400742998cfa003a12ac7b5001d093e2b182a08197032c035424d9e922db403541cf851e0e520dec1950d75055e14c8ac68287003c11a9076827f0b3c1d9408981122b7201fc51f1b6600fa079c82514fd03563d9800e811b1004007408b8b5a169c25485ea81131c24570406b81120234045800e807f1d0c374403d80d61db4588803d103e2a4201ec06b007e00f406a87250f3a0bf43f8876f1ef21db4588877104ce124c40e8ae7029a04fc5d28747197603cc7fc83931bc60f74409413f96222074573824f0c050356035876d1622099c3b78757007a124c53c879d04762a9c40e8ae7029a035409f8755051a) (q (ReplayFast.packedGroup 6 0x275c19d880713a50b4602c89cf05a2275c19d834513a603bc4e542d1807227ac02c89cf019e272c0258e66819f0d442eb4039901a16bc1998059139e16442dd85b71396279c4f180ef0096072c25189d302760cec06789d701ea0b4401c82f70c5a10142b5832285ef072c04e807900ee01d402b8053013e01543b289ff10060b5643e87ff098100e6168904704460b5403983c10ae200e4277872b1a9d0b5617b905c85a311ec2398073208e0bdc111905c8523192c34f41958f121f3a02ccdf5140601641a785d680b301640ca82459036281a0cac1950211080e71d89e6832b37d41688a0280b30164743401b9406170c2dd89e313d6279c2bb8bd70cd23f245c9885b032a006a02cc5d7040627fc505807500ee015403c805300ae01644778df514061c1404e8099069e207c122824913b6275c1068413066209044ef886f0a421752101ca0b00ea01dc02a807900a6015c02c88ef1bea280c382809d013e0a44503856d13a6080c40f820d0426276c4eb84130f9e1f4419887870eae1d343a58cc5051a152426942d180ea01dc02a807900a6015c02c88ef0e0a374c0f68dd08523282c03a807700aa01e4029805700b223bc6fa8a030e0a027404f829113be219440089d30f9e09143c3863913ad0a4641381091bea280c1aa807500ee015403c805300ae01644778705013a026c04f8dd303da33fc1228c01086a0e6c3b483fb11d2247a122c07500ee015403c805300ae0164477809d01320cdc1684241874e3002105c09d013e1e1c3ce87cf13fd01662b68058840f027404f8e7a81c7038c08b41df900a27da02cc059140e027403c807700ea015c029809f00aa077c4ff82071cfa21f2103c1df13fe274c2ac87f714061c5c101820d099e1baa101c09d01320d3c73a41df840601642ac823b0f3a0904103820b13ee1dac369880319d2259416a874b1656077c28d84811b661fb438d852305f60a42103c2410406274c2ac823b00f201dc03a805700a60154122820710f909163ce876b0da6200c4b28b2b0902111438d424180aa015c03a807700f2014c28c887d0417274c103c207041a07b404e8099048209141a3834f069a1c4c4ef8a0313960ddc4f142078ab22ea2101c23b00f201dc03a805700a6015410182ff10fa081c10581db056619e439989fe8cf301645038559013a027c3ac870d0dd61e1c3e642ff8476080c17f89ff0a331dac39942ff93a6078c17f87f714050bfe1a787171ba501666e880590fea280a02cc059069e042640089d280b301644ff870d0d8a08ec400810880b3156411d87f514061c4402c887713be0d542ac809d013219e412440598f3a1db43a6874b0fd61fa402c82c90a7e146417f800f079a01cc420817116d21a022acc5590baf274c2b6c80713cd156673b8df514061bd48a344cf8f0e39a2260ce7b140d10ee267870916150e7e1b784ec85e3141c45a9069209900f656588271dca350c704839f007a04941338623029a0ee42c3403d9a86209c77287470c2e431400783ff051a0ae4345843b148a00f455c8e09161e0e7c2c18afd0e1e1d5c212897d138e282c36586c91d1e119c4038a6105e228a42608b0b1d9e099c0a690ea85e30bc41ff86170bb20dcc0e5858f089a02e41cc877506191306387881d0b860d4437880671bfe2d2c394882f0ab213041848b2f022a061408c443b9c122c3c4138ee51a860e7c2c18afd0eae10ea01ecd43104e3b941cf87571c122c3c01e8a4510062bf421dcedd0d550e7e341839f09fe14147bc853b001d0e7e77d839e807b38044138ee51a86382458785d7024a1cdc26782fd22ca00f47bc91870ece10041ff84cd001e15b428287ed0fe22e2c3ab843b133a35f43654767a2ca3d9a2ebc8271dca350c7048b0f0c2e1d1c3b390c51f4e0a341ff82f10bae2c143958bf08baf175c30b86d50df200243658f5d03c6119c4b6858f100e38a41cb47759c122c3c19983b7100e40823b3c7570eb21b8458547658bae35c212ac8710bc2095204ac66910e202543b246cf90e21ebc367425590e21b3c50d82548ecb21c44f48a1b001d1d8e4368a1b099a1b3e2f086ce8cdb0d3c19d8351139e275c4e582fd081219b2085c9f7021627ea39ac9a3100626ca326c00d1355115617a887f039613b422a80611f5118ee038806d0c7518de18b8805040917ee0aa83948ba30034708453b82a62da2291cbcb0eee003c20082010ba10ec62ad86430d3104de395822b130104965658b0b000a1cd45888759161e1c242128af3141625f40928ab90ac6201c530847519ba3b747478728824b201c58580050e6a2c443ac8b0f15e6298409b8e0f024a3b74522413796222c2c3ac8a6108ea2c3c38486cb03da291409b83b115b111d61d78611105d0ec64be8a0b0e121d6425e86cb03de08ec40f8a91103a2b9c21289c70d920ec44178309060e11d42868dc30a261f44326853b05823f6223ac1e3047612f42128a0b12fa271c451872911362404024846f1a7a18fc3268691145e284c08c82f701ca28a43b2896c8763183c451872912021a343ea413796222c2c3ac8b0f0e121b2c5888759103e2a4440e8ae70e12078c36484670bf618dc2918b04824b2c4440f8a91103a2b9c58785c11452012c1b98df714f2408409b80d9064208343628125160a11d459c872b0761049658787090d8a) (ReplayFast.packedGroup 6 0x212208cc65f05b1013e00d80391d16119c4f1809f0132131c24480fb13d6070c4f9808713ae01644e7809b07ee0bf443f89cb009e046413882750172078c1b689d3127e0e644f384530b8a168c353858e83bf01d403b805500f2014c02b88ef012a27fc07d89eb038627cc4058059139e00244f7872f10fa042c33488211415025600d89e30e0600e407d89eb038627cc04e809b1cd2077c3c38a0b0cd2025442e8cd513bd03ee00d89e30b6e164402c89cf013201e403b807500ae014c04f8055044221f438787e3098e1224377872513fe256c07d42218036278c2db85910132027c16882690442131a134c059139e12242488fb113f5070e02681c284431c0c38a89fb175227fa0e1c01b13c616f46c8863f1cf2042e4f5801b13c600e404c809b013e1c3c26389e70912168c2e4810b0b5903464f5804d8b66013200dc0d113fe006c3c38e7901f71c24734401b80b2273c00d89fb0e561baa068c059139e006c4fd872b1751033e39b85771a1e135406886e105fa1eac00781c301f6018435f401b8036277c13489f305fe0e345058059139e033c39b8039013a026c21a83dd13ce200c17b85af0b8216cc4e589eb00960aa437b822105e61eb416e8371096d0bde4f9907505ee18fc7858a0685ff021c17f89d684d3277c04389d704d2282c17fc3eb048909a64ef80cf0406281c120c875083a081e43686d11a261eac37e4203810e275c01c809d013610d46ba83dd07d6276c505886d1a2618ba067c9df0072027404f89ff0dfe033c1018a070fa209043ac826884071bfc04389d7013a027c12283df07d6276c50588630f9e1e1c32a40cf9d0e27fc37f89df010e275c405809d013e209c444824507ba0fac5058b9910a9006e04e809b013e033c4ed801b13fe1bfc3e787870f12282c1c6840310aa2174432887101c718fc50389f30c161a7200dce8700b2273c10189cb019e276c01c880b0132026c07180d9022e081c00d89f281c701644e782031396026c04f82ff13e6081c34f80e30c7e27ac71389e685ff209c4e5880b10fe0bfc00dc01b06450bfe4e580e313d6172c6088c0d1dc9080e17e8202819f3a14067429193be091601c9162840f01644e782fd0b7a17044f189cb04070dcc4ae4193813a027c0c941df813a027c381819483271e2437f87ce82a301ac03940e3810e275c01c80990136038a043c08713be15b44e9803904823a1a043ce77010d042e06c837e810f015402b807500ee01e4029887d010e282c7428244810f021c4f98059139e21c413684d50baa32f4084c9db019f207c50340879d0e01644e783630072026404d808713fe033c4e585c1103e276c4998116819f026c04f8193066e282c1a2869e810f027404f810b1cf501366c886410c960e3201cc059139e0ccc01c89f3009a277c1ab83411396275c04385af0b6616f44f5843913c5021e02689df0682275c0a88a0b001a04244ff834b13a60d5c4e5803903be27ac22480870832106c7e88b791b62047c06741df82a20e3401c89f30136027c320869e82a300e44f9809b013e054414889ea82a301644e7804d13be0d044eb835713960d2c4e9808706660d9c1138449108600e44f9809b013e208434f8e2113de18fc303824d067217fa084c04d13be0d044eb8357139600e44f9809b013e1a7c31f8109071a19041014109807227cc02689df0136027c34f834113ae0d5c4e58059139e0bfc32586ff13d61ad44fd404d868e27fc0848a07009a219450581df02a2042c17f41df807227cc02c89cf0b5e17042d9856d0b7a272c4f589d313c60cec02589d7192603e46d58b23037e1c842a6800e82130d1c4ff803913e60ccc02c89cf0212274c1a8833b1396275c08581df0b5e16cc2de89eb13c6279c07c83671646012c25086e683bf0bdc17f838c82130d1c4ff81df0e12081a026c109009a00e44f98059139e0d4419d89cb13ae0ddc6c885af0b6616f44f589e301f23d0421e85be809b01340a8c9d706760422026c04d13960d44084404d807227cc04d809f06ee01340a889ea85ff0bfc734404d807227cc1bb834713fe026c0268dab0ba617d44f1404d80b2273c01c804d141601644e780f90e421adc16cc82113dd01362048cbd10aa01342a884db05b23f2a1a3c03913e615b44e9835113960cec4eb834d140e0d1c1bbc63f197a0d14505434d8ada274c19d89d706a2272c01c89f3066e282c1a68345868a279a1a6c03913e615b44e9835113960cec4eb83479b22064e02c89cf0b7a064c39b89e2832701644e785b30b7a27ac0c989e2868b18fc3258e3a866f210c40e838c85ef182c71040cf807238844f94039866601644e7803913ae0cec1a2834113a6272c4ef81cb019e0bf41fb839f078e0f2c50382f70647206c50542f78aea21fc275840d09aa003c35f852b0d71033e02c89cf01de278c4ff871500f201dc03a805700a601544008a07100a081c43e40398072033c4e54039807201644e7856d13a60d2c4ef81cb05ee27fc0858e690f0e0bfc505887108121b8c35842ff8f0e01644e78099013e1e244fd822b0de6308c244872b098e278a085c059139e1c2437f810a85ef15b44e9834b13be01644e7887f07ee19b41fe8a0b1046276a168c059139e1bd438f87e2807300e44ef834b0bad00e62d78059139e00e44f582d113c6170c4e589e70dda))))) (q (q (q (ReplayFast.packedGroup 6 0x12a47a8409f813e0c5a085c801002e174c1b7880b0216128425284d7020a04e409d80f7019a003c03982ed03f6113422b906d08161f6c440410b812a200400b85d301de168c1b7880b1dca0a642058451089a042442582ed1f0a1bcc7a8410988a21f94226409d801a005c845853b0139041606282bd026903f6411812a81c704842d4409f823616a204ec3b50942129400783ff05160e3c14481548137174c2d140959002003413e401790020254403800d01de0dbc04e809f06c221bc006836f076a2f6c201809b14d2113c0df82fb002e0054068c0c50c6d027e4058b13001a047c04f80d114fe0ed4201838f01c611340d4869b157d038e164845c81a32aec0068abd0c822afa04fc38306c10276006836f039621c403a809b876a157204ac807169e200401e8b10810f206c1ae407b8ae2186435d4037806e0d0c7ea40438c760c0201bc0ef100e28ca01ac1cb06de1af404d84e90cce15c400783c71b6d00ce2bb8ff108aa00c6333866b001d008e04f8033066600c4011899b1be626fc04a89b7131e0d3c19d898b026e264a019c9a3100600d407e898a8063268c0438037006226ec011899b0066262c04a89b71be626fc19d8fab132500de0198035131500ce6f989bf069e267c38c89a3100639aa018c99f013e263c01b898b006600c44c340379be626fc74089c30046266c04a89b7006a0cec4c9848b103e265a01ace811386008c4cd8095020a26da018cdf3137e3a044e1809d135e008c4cd81cb0e2a00d4018834f103e265c124842305be0d947c186a301a2271a019c00b1be626fc38a809d004600d4018807b006624bc01b85c306b2010c6598249098e045c14b855f02be038a082c81f132e122c21140fb90b6003a011cdf3137e008c4c983410845027e40389a28047268c6f989bf00460d2c0434023813e261c01189a701f6271c04a89b7134637cc4df8033006e16642db899f100603f44c5822b06d21cac1568328813f008c4d38df3137e16ec730402381f6271c6f989bf020a26bc011898706ae027a011c095136e268c2e48db116be008a082c0fb138e02544db89a30cd21a1c0f540fd934637cc4df89b30e2239ac04340fb93461ffc40d89c281a3268c6f989bf006200cc01b80f9134e16dc26284c701a2166c65184670aaa26bc31f89ab0bb2185c35d811b0b1d038e44981b8813b37cc4df87150139034601980370b363c44325864d138d033e42a885319d60a6204fc031006617040da8116813b12f42de8e22813719ac68840959be6025204ccb41051e0a9a04ac9bf22921be439a4087900e263a03cc72304f101de1d9841f05b6041203ac12b1a4a20945724059982e2aea02bc81d0db62b7a02ac28f050e053c0a284fd00e5014e04780910e720d4a027c33106560da475d404d8fea3962022c81f0c5500e63ac8adc80470a647ed401f8016007c72480488037002c00f80311699002e0058df51405002e4f3805500ae01d403b807900a639dc43e801b0e1e278c37c89fb001627cc02689eb09521bd459c85c70c7e04fc8b48d908017015402b807500ee01e40298e7710fa006c38489ff0e1e278c02c89cf0016281c01189df10fe033c19140238016281c02a805700ea01dc03c80531cee21f400d8709040627fa005c05500ae01d403b807900a639dc43e801b0e1e278c38489ff0aee1bd443a800b00aa015c03a807700f2014c73b887d00361c244ff86f90f3a27ea00dc09513fe00e402a805700ea01dc03c80531cee21f400d820d010e275c02288ef1fde1e1c01189df009e276c086831d14160f747e7404f8072006c106808713ae32a402a805700ea01dc03c80531cee21f400d820d008a23bc7f78787010e31d44fc8238804700e400d820d008a021c01189d71a2a30041228d4b13b5011604a89ff0072006c106808713ae026c04f879d008a277c68a82ff048a276c505838d07ba081c02780e310b9011600d820d010e275c01c804513b6043418e8a0b07ba21bc5f1404580b2273c39282fd01fa25943ce801b044a08a45008f7900e602644f9804d13d615147cc806b080206ec6648044813321fc0e487f1096a042204ac05500ae01d403b807900a639dc43e809d013e1f443ac8e86809f006c02c89cf0452083404389d7007232a400d885510ba218c7e880d113e5006e02c89cf013a01e403b807500ae014c04f8055009e279c00d86f50e4a1c7c16a89fe8037279c6f7804f0dd6006c4f1870f0416013e04a82910036278c02785c31396279c2d7807500ee015403c805300ae23bc07d89eb038627cc0e580990cd22f5c0858ce110b603dc084c56f001d026602c89cf06e6072c505819313fe0bf42768099079a3de408440998c523a2204ac01b13c6013c2e189cb13ce16bc03a807700aa01e4029805711de1c0c07d89eb038627cc04389d7013a027c04a89ff0132277c0e5810b032a282a085c87106f1026604389d707ba202c1f58a0b0cd22f5c42e80f70bc902561ee8059139e0fdc4ef83eb07be282c10389da809f006c4f1807500ee015403c805300ae23bc38181c313e6021c4eb809513fe077c0858a0b040e276c04c83dd07be013c4ef4099810e275c0e189f30216282c07d89eb0cd2006c4f18703013e026401c84c709120466677831e821703ec4f581c313e6046407d881b0216374450342218db2) (ReplayFast.packedGroup 6 0x2b3412c8c09188e0c3468a842f03c637e410681d5047a143c16f8a370296129c0ed417b90c22d740bd82ed9002294a0bdc17b07ba08b4571886115060d2c1cd842f05be1db417643019e162de40bd42498492349217fc82709c63b9217dcb05001a2b7a17bcadd001a2bf20dec1a303790bd604088f685e7042c34f42ed996e2de216ec21907ce0c7216cc6d50392038c3e4853100ad0b561f4802d086109264138ee510da1e7c12441638756058a168c341061a22cc6788b7b013602ac71a412181be04820cac697086e05a40ca42c98f6e0a62158c64107e90ab637c8f3908521b2a148c2910ea10aae1f58a66855302ac18f4139838203d409c42a79a2614b414c8540854b3ebc241429796be0a62014c029052e2172014c7b90f7600a4007429782f612c47e685ac8527053c1c842918a0a003a02fc1610aca017c4884289882631d2140c6dd0ec233d213fc17b10ad09f650e8a8306a2314a13bcd8f1afe2a42139c4ab1ab9096612c85b304ee09ca13ccf9108e6355a13bc80b0ffe2c4a139cea51e61098604e88ea84b30964566880b16261ffc40e8ad68447012c1b4826100e6109c2398269044644a4373426984e60aac13a426188f615a427742599016003456c8b130ffe179a125c3690e01092632a8ee4848b1e3c071422d8ff22af2114c85509be1d2a112cd2507220e64417408f8126023c078420b81b6235c10d4205882634146104203810223ac17441fd864a02da099c2bd0265065e55b8af10b7a17b456b85b9211a3f943d2848904ed05ee20c83f0828f06b409d405380a605ec2838e311eaa0a1c83482b51db504d60a98ead0722051c1ed405390061d1c0a9800d03fa17fc88e86211d5a0a1c0cb81a10822100402983bd00c20ac43fc858b0b021d3405b85a70f0e078410681350526206c00283c903fd04d609a813304b20dea0ffcb0f15fa3fbc58241fd834a068c3638e3102a60e4475684ff195e051c03941fb82aa180a0f5c2a5168e0ac439c85fb0a0a42420efcc4f023a1b6a0eecadf03b72fd455641cb81a201ea011c6d719ea1b32005c00b0e510076005802300390286011800b01410726011800b09e5070e011800b0ce506fe00580230c3906ee00581fe8373002c01184b2804f002c0134011801600420dbc00b004623ca0cac02307a1052e011800b0295064e0058f9e8313008c005818882ef002c69b4051801601420adc00b1ac904fe0058e148277008c0058d46826f008c0058cd0808f008c00580468253002c0118cfa80cb002c03241218016008c754411d801623ea08dc00b1bfd043601181b68217008c50941098046002c6c341058046002c70240fb8046223a003c023000d03be011888a81c7008c0058b2e81b7008c00588ae81a3002c01188e6819b008c0058894818b008c00588a48103008c0058080813f002c449409d8016229a02fc00b00bd026e00588a2812b002c5a5407b801630fa038c00b16e901be2668c3480872a6c2208a96806f1e7c25f40358eaa152424140338e5605da00bc017006e20040e585d30066197c03d83c7013a1f5a019c0371002005c1b7803300da0ed401a887104f900ce0e585d3006635c201ac8010396174c40380ef06de010c01a406d900201d201bc037076a201c400809506c100de04a8801002e174c077836f00da00dc18b806f09421294062809f025204742d380710136080433e908a8137003c342886f09d501c6038880b0602220433e809a813f026c0df80f70271026e0078d691ef61d5428f909280df0dbc01b831700da01c400b88071002174c077880b013e168c2d480f7023a01bc082880513aa026c27385290a3603340848fa50e950336180873d1102212c6b38298813715a42b9800f212e1cf2037c4711fce139a01bc06d00e2005c077836f006e081423e832701a100de0f181fd03ba076c0378315012a200400b85d3100e00dc077836f019a026c14c840b04c2036c2d080e31f161bca071c80b0ba628f439e8121061e113402082df1586092c51f8a4317fe28ea06dc40b0ba604d43db85e108960b72066c1bf01ee04d2037c1dd00da01bc04a8801002e174c1be89e1002a0e54007822d2115026e34285490aa21d52036c095002e174c07d810b019a026c03681bf0d0a038c6bb406d819a005c2e985a90136033400b809501f6042c40385d301de0dbc07b86851aee150c08e84e5062e036c1b78317012a01b415582a50d5a11341ca90348137033404d8016819b005c04a80fb021620042e9836f1016128425280cd021a071403985a702360af40fd8316821b202c1b7908b0b4e03dc00783ff08a2113417a8880819b0dbc34285a1037e069409a8451089a033435988808217174c403836f021619ec14c867d081604340e2807305da113c437857d024212842d0827f02b604dc09484ef100a121a09bc31703f602da090c5d30b520484187410d8532102c33d85d3100e03bc1b78451089a21bc176857d00e6033409a83170b42139406dc80501b60812085c5d3100e03bc1b785a306fa040c2d384a5001e201442d840b090e15f42778121089a0bb4779885c81f7005c2e980ef1016042c0df8281021a168c09b84a501f504360e2807301de0dbc405867b05320bb4205844f10de212c2be810d06de174c04f85a9056607ec09082bd1656139a09bc09b021b)) (q (ReplayFast.packedGroup 6 0x1945708ecb1dc901961128a99045a2b8c1c182490c7e1efc04280650e2e022437f8a3704662b7a042c225153208b4571811b06960bb457240658f7e08b45718ae712c20cbc772881b15be1bcc106822b0e9628dc3ab8aaf0ee633fc6d2815d15ba02143648edd0a1a0192124c1db0b1a2b9a11ec0ad05d908960ed825515cd07c68a6854a83b7057c40d8ae4839b0b6c0d28551001d064e1248150830701543a5417b90fe216435786b082c70924572415182be2b9202ac28d050e015400784f90a060542046c3ff0119057e3ff8abc827b0ff409e414190022b9209ecbd91a721ab459d411b815e046a08ec5630eb2097c63982c105cd046e1998827045a2b8c529834b069e0cec1a88a99146e29ac50e8abd02362b6c6928ee507fa37dc69885dd073a0d241958adf185244a408e8279001d04766fb8acd07fa08b45718aad0e06335c2da846704da39bc6128c29001e44a46ab8f90823708b4571833b14d60d2c17f8a98821f00c446440b381ce047203fc07f045a2b8c059875903ce2d0a03fc22d15c61c243ac802d12c2043c67f87d105c601fc15d8635016501fe38487590d9603941a0811b105a0b5416c807f0399046e3ac8f1f0c6a0eac0c9410f845a2b8c3848759005a1b2c25d8f5d01ca0d044b0850d021e3c7c75b86350756064c04a8aed07d2038a087c759045a2b8c384802d1eba143436580e5068220b416a82d91172233403f82810f8a10dc0b186970c2501fe384875909760d0431e8cd902ce04a2016c22d15c61c244b083410eb200b43b087cb04be0b84364807f0a1a294c1d38cd90c6a0b540b3810b023501fe3df822d15c61c243ac881f15062b7c01687cb00fe0b843b0810f0682109441386cb1dca1ebc0a0407f845a2b8c1a08425104e2fdc06f8ee107ba2b9c3d7813c805b08b457187090eb200b436581e7016500b61168ae30e121d6401685350fa20b8c4b0881f0f1e2b9c03f8787021e2b7c5418341084a209c3df86cb0282294c1d38cd90c6a059c15d811b05a21a2c1ee90d682830c140f888cb1152087418e83dd027b21745a88c81051a045626a8888821f08b457187090eb234bc67f8535005b08b4571881b0059037e5fb831c805b1c241a087591dd61e6c0db8927005a0fa446d8435063a0b945fb821c803f007c1d380b2803f007c059ca53015f201c55e401f845a2b8c37f86cb10362b9c54c83a11506100c1168ae315b62af476e8a37075a0ebc1cc86ff12c20c1c0f3830901ca12ec0878d93015e1f44639850d02162ab400f807b0136060441688a912020894237845908b6433c03580b30dbe0f5c10d8a1d0b82037c08a40af9dba0b9c0ad87c511c6239415d80d1037e089409e80af030a063434e410f8f96390c0ad41058eb202e41848f5d105e119c77e40bb85d21f3c36d853101c502b61c18425015a147457383df14d6207c57283e107c60f741168ae3188e0d2c1cd830d021e1efc4b083f315b6041405d843718b60b9451b87fd15ba079c0a0863f0bea05ec0af8aac8283362c0a08ade82f738fc179415f95b608b457182590b8218c450e4141946e29ac1168ae312c221740758f910f0e003c36e820d0416086c26884bb115209f40dd4105845a2b8c3fe8088817702b4215822d15c60d2c1cd830d02be207c5728383084a147457383df14d60fcc56d83dd188e043c05d8aad020a1ff41e94105903e2b941c18425015a147457383df14d60fcc56d81b5143a06a41168ae306960e6c18680b906d2092c318874f0b5e2b3406c81050b2d02ee1168ae312c231cc2b1829f0f9e1e1c42e863f194e145c04fc09f122a1852056c22d15c6311c40f8ae506960e6c186810f116610c42178da1146e0b846dc81a902be0e6c1168ae312c2079c38480bb052a0e140c180ad0282231446388c3000e027c0dd846b0d9102ee1168ae30e1202e41a5896111c2237c458809d03761b24235846d157a001c55680ab0176319450e8a6b0bb6092a087c383021e09da0a5c25115b9043e5708383021e18fc0a58adb0cd205ec566410f95c20e6c1c1822d15c60d2c18a832314d60f7c0bd82d5188e0c3468a8c65116610bc287823d0156043c0ed432386020c5e40f8ae4862b207c5728c4b060229aa174c7cf0f960a7c288809484a3200c55e41058b2218fc541839b045a2b8c1a58adb04b21914604864902f62b8417483dd07be0f84535810510ba1e1c18a8437036a1a3c3488a1d1dda3aac37f8089146e094456f431595060f7c53583e1045a2b8c1a5839b15b60c3405c817b15c230242c88259084a0b94171842b146e0c540ae816704fa2af435083690ac62ab402585db1d990c56570822d15c6258408580950d42145c3e48abd10060222174c22d15c60d2c1cd830d188e22dc2178dd905c202044708203015a1402101c0d11b3d05ee541881f15ca0e6c1168ae306961efc0bd863f04ee0c0467282e914d62b7c56d83df05aa0b7482786491166080c21742e99506207c5728875084a10720bdca83103e2b94212814b10462b6c57388750839052e54182e90296207c572882302f62b9a174c59105d10c3e37c8e0c85d308b45718a8307360d2c3df881f188e0c3457288231b9a2b9c0bd8a6b07be345463288b3085e376411e850f0156076e07682e911a623020a5c22d15c61a2c1cd830514d60f7c1a0842512c2) (q (ReplayFast.packedGroup 6 0x843078611104e047c08d896100f6019e0338e0c80af00b456d80210c1e184408d801515320e9c18588271dca34944b0863f0d1e331421b8c2f18b629ac13583e9039500861168ae3023600b456d8015153201b41d3830b104e3b94692881b12c218d43ab829f00ae02b40108aad015e040c4f880890c7e331453582d5011e2b7c6c5814907ba151c2bd8d50811f1c0c16e80c501022464492865d18761e643af801c811301b402b8015153200b456d811b0c6a1d5c0568021155a02bc1d3830b053e0c344138ee51a4a206c4b08da71c7e0284044808f05ba04166628a6a820701b402b8015153200b456d811b0c6a1d5c0568021155a02bc1d3830d104e3b94692881b16de2b34081863f1b4e38fc78980888207209c7728d2516de2b3420b81811036046c00a8a99005a08b45718cc51b1621645358adf11120b7438187bf0102075c61d40af805a2b6c4138ee51a4a14bc2ab800f0d322dbc3248acc80af005454c83a7023608b4571802d15b601b41858635053e209c772881f103625843c387af0f3e149456f8ae103021d6437f875f17da015c36e85e30a6e034406288cb00f623d40f988b704260fea010c01515320e9c08d802d15b618d43ab830d104e3b9469280ad00420f742098417185e22dc2178b7b14d627c40d6826b055214bc1014021802a2a64116802d0c6a1d5c05688271dca0084566829904c9008600a8a99045a00b456d811b00da18d425e83a706160a7c18688271dca099442a863f11121a642ca87bf0a220082056cee31a4901b64138ee51a4a00b456d822d15c616f42e08259157a2ab40368a1c814f03e46d585ad095e3ecc6d183311a5a04bc0fe814f18b10276289846e811f08b457186d5005a2b6c2de84bd0c7e0a640ee8acc811308b4571802d15b6005454c834b0eae0e9c41380ad15062b9c4b08adf00ca1ebc0a4895314d613c405382d105aa0a7c1ee83e7013a0254132885501c6249431f82991112155c56687bf091a1e5c29e406d9b961bda00fc22d061e2b8a00ac15f15ca007c56f8015103e2a0c77280338806362a00ac25102be3b9456e815f15ca08b40578a53002a07b440f8a83003e2b7c571820f19ba2b8200ac0af14a6057c572822d005a00cc40f8a8315ba00540c0863f0236007c56f8ae315b6258451b848b14d6076c573867d041e2b3412c8ae100ce1d6423a8b430d92079c2898d3d031100ce56e822d005a057c572801f15be2b8c044870f155a207c541820f1b7619fa00ac15f1dca057c572881f003e2b7c00a82990f76102c0364015845a00b40af8ae50236007c56f8ae3015e294c2128adb12c219fc04784db01e201942a68549103e2a0c107840315c2005456e80890206019c3ac823b08ea00cc4de8aad0a16098408e40158a9a007c56f80151fc5040e00f8adf0806019463a82351e3502ee5da84848163056c05d40858776219420185d510aa136c0cf8b66803f054468c8827003e3b9201cc1030579007e00f821115c1007e55e803910563834016801e807302bc529822d15c61bfc08d802d010a08ec058842515b62584186830b007220bc307800b0ac61a4c3468aad10062b742f58cfd020a026c2e389010faa2b32058c02d15b611d401cc8030071021651b80af14a606ac706401f803e33f203fcea7198a0a3414c40159b2632bc0cf816f002901961168ae300fe2a0c20980651ea628dc1078ae10e2e02bc529815f15ca2af44018add03da3532032c0650c7e0a5c566822d15c600b412c8c7b02be2a640578a53157a2b941d3807f1506104c08d8331045628dc4018c9515b901fe0af831680cb0504541814b197a08f454c402d844a2a640ed8ae7015e294c0568a83005a081c570402d844a2a640af8ae5157a00b403f8a6a805b089454c80af14a62af41168ae3005a2ab438a80ad1506076c573806502b2331456687870f5e30ec56f402d957a00b40588ae100ca0212058ca6b044a2a643ff8ae500ff01fc706402d805a2af40588251045a2b8c56e8adf15c21bfc1128a99063201943ff8ae50eb2206c0728ae70976207c5418cc50f0e14946978fef03022fdc10540b180ca2af4042c0b102c500b60168abd010a1ffc75a408580ca2b9c042814b95ca207c54181418f5e3312042c863183609fa016cabd10062b7436a8225153229ac0428723005a2b82042cabd0282089454c880315ba02145354141957a01942bb80b115ca206c573886d0f4a1fa437282af0fe1021657086d5005b00b46da40658326019201bc86d006d019604281db15ce135403282490282218c572881f00d905064f68ae6810b089454c8ae114d60214572807f029502160ed8ae700ca09244a54079900e294a036c9f915050196124863f07ba0694032809305ae0b4c036807915ce1a2419782a515bd01e60368ae100ca106420a8a6b1506021403c8adc810b1ff418b4079844a2a6454180ad14a601fc0a0406d80ca0f741168ae3010a213c20c8a6b00da2ab42bb851500f228dc8278ade80db08b4571824900ca02144278669159a360c56e841515061064535822515320d0416682b907ba18fc4b084bd0e1e16dc63280e901ce08cc0368a370e4a0772036c22515322a0c4d8806d14a508ce72087eb0eae037c0038f2501b502160328ae7122e3ad2032c1a507ba092411284d513e2347421085490a9a) (ReplayFast.packedGroup 6 0x1844bd881b1b260acc01e80af1eea083411881fe80270114006908b0076054c0a685ed0a0e0384029801300da2c4421d80870bfa02243c384cd0af20494178875900d21b2417d84670f661b02044d1731cd9021e022800d002601b42f6908b00760384029843b0a0e05342fb88b504ce049484c828d0ff61d54582878700d31d5c28380ef00e61b6c2948d54802701142f6800d211600ec07080530a0e00640a9814d10362c34037824d116a1d5c13385791c8a1b2423384651aae12240098ce3051a1fec581405395f6206c17b403b80a6003401d80dd1036141c3018bc921161b1c2f44053801a00ec06e881b0a0e180c5e481cd136a2b2a01dc045001a422c029803b05160e441ca81cf050e161c8268f550112003c5f58b13010e01a2044c1a50342181479d80b6810f0034845803b072a0a1c2c38f551a6500ee029800d211600ec40d81470112003484580530076206c0a3806d0732298408e8099025e05f40a08086823b003484580530076206c0a388d1023a09346b0812308be003c0d281a30269048e6b0824d001a206c5308aa7010e048c0398179016e03640d1800f051a0e5c1ee8f3482470a1c15a874c823b003401d881b14c2422c0298147023a01b41cc80ab00c2048c1438ead01721d441ee80b70a0a03647fa800f08be33c40434147801a00f208ec00d0076206c036811d007a432208ec00d00a6422c1da80899df20efc27f8099087e07ea01dc00d0112422c01d8ef909fe3c3c564403b80a60034845811d08be04bc01d80b702f2098c1ba838708220a4201dc045001a422c029812f08be2c34894803b01fe289c0078ad71ac216ec034412f971632bc2829110823b01145528a5f161a0e64029800d211616ac53b811d025e02640be81418b1200348458caf2032301c2ff412f816e047e06c8f34823b05e41318375070e1d32029c045001a422c08e84ff0a0a1d243a18397072a33ac04686fb039a0e6477c800f00a6104405f85ff02fa02ac428811f016e02e46b68123801a0c34530411f808a00348458283023e206c2e88808823f011410680bf16222a947708a76823b1814006908b023a15fc0fd8f551a6904761438395056a1d4a06ec00d2116141c5e48603023a03748b9411d9eaa2b2206ec551050e41a415a83931db60b6c009406f801a422c0a685f900de055407080dd186a138206ec00d211601bc0aa85f902a6037400982db09ba14ac0308f6681df1b24233820881bb0114006908b00de05540708b0d02a613347228afb0bf205342a780dc80df17e4006908b02a60534588828f17161d4c266852b00c2160c58480731ece2bec1598283041a087c4348c27160501a6034800d211601bc0aa85f9171501be0378623159101be006908b00de0a3c3a0406f808a01a43038b0d01122a94037850517d6181456b863f0cc22bc46428a27015a31ec05b40ad818e2b22037c00d2116003c1468b41051501a6006908b0a0e01a40a6815300de0034845806901c217dc056860701de185c56440ef808a00345868b0915ae2bc48028ca70b2a2adc24489a908e62812034c0ad15ae141c006908b179218fc03481a507220ea4646846480d32f24006908b01de45cc4da904d00d203c2077c4db209a42641788287056a0b6c1c940ad8a0e003484580ad01122f2433a86b7051a117c26e875500c202bc1c940ad8a0e0034845814d02a6038403780ac81c3054c0a685070b061aa426e807308f2003a056c04516120034283908b16222c3457d8e45015a03764d484670a4e1b24039875720d102b624484af19c62c0a044c00d211602246b08603011a164a044c0ad159101a65e4800d00d2198455a85831bb901a63d08ee50a0a18146b089b5159100de146840f00d1007e0228b0d0f7e289c552835715ae16ec4bc800d002a00dc578859d0b723214306860901c2165c6918fe50d3e0374244808916062fd424b801f0ace316c48680d101de085413d81d881131e9436140458fea36f404480448237003400a410582461492081c1b3028d00a614b8028818306e407140af8a4a3cba056c61f1eaa3de46bd40898ff20222055c17d07b502263fa85cd1b7a207400a407982760cd421b8e5d0746072a036ce09161d01961e1828700c9019e1d288b7061a211471f406585f20ada00ac01502a1015e717869b00f6059c1d2830c805b07b476e8c89061605940dd40218d32154c15d807a803f02544874015957a01e44138ee51a4a046c1168ae3005a2b6c00a8a9912c20e9c036830d0042184430780570a5e022400f806514d60b441ee82650c7e019c04d88bb01422dbc5668df918fa030200fc02d104e008408f8adf003e2b7c04480570a5e209c0368ee51a4a2e7c5668b6f0143372c007408f8dfe1e2c5c4408980ae0084414822d15c600b456d88271dca1e1c3d7879f15be2b8437f8b8880af0084414802d15b6183c308822d15c6005454c88271dca258402b87870f5e1e7c2928adf15c2060437f813b0f95015e413811b002a2a6403683a71dca349402b8089011e10dc61783dd057e034416a818b14d6165c6628acd1b9624da047c961005a2b6c010860f0c22015c033809b1176022400a8a99074e046c036830d104e3b9469281ad036a034406082b90a1e37e40558acd06420a640824067805a209c010811f0236019a044c02d15b6)))) (q (q (ReplayFast.packedGroup 6 0x2342030c045161a0c645c78235144e096c12e80ad0261014e42a8ee4807f0034005801300ea00f60c1874c807701141958331046e118479b82530fda222201ac34106762a945ed8a5e80670034019885d1dc900ce022800d00161d2c03a874d051a3b9420b800f09f2140c0f88015103a331453b8b0d08062a941a0854707ba004c02a811915ae0c7c5ad80d9006e289a00bc00b001a005440e80751dca1d343a5828d002e2a940198cc514ee00d45b7885d100a003c1ee8a5f0a8e047c2d64035808a003400a881d002e2a945868ee500ea00cc6628a770682002c3a680130e960154146803507ba105c007850309f207c4402831f20c2036401bc0c3016d00d60068ee510ba00ce0068ee500ea002c3a6828d053213543a5854901e2105c4b98015103a005c009805507220e640fc8045002a20745868aa51dca0d2c18581e30da600fc3968196802f003403a800b0e9a0a3477280330532005a019c00d1dca01d4201885c802f01140068015103a2c3403a8ee500161d34009874b00aa2f6c52f828d002e29dc19d84d50a9203c4096820107323de427e86630619005e2018319198a331c2718bfb126e0b2a005c00d002a20741518757001a01d477280350016104c662801713f200fa00bc045001a3b9403a8015103a2c34271813d071225d413684610532014a005c045001a005440e8b0d006a39142bc8afb0eae01d47728a770076002c00b8069001e0184019833b14be2f6c0cf885c80670114364800d002a20745868b4303022b5c4bc80751dca00dc58186cf00660e242dc8259033e3f9469e851301462f6c52f81e703de12747198188806f01142128015103a2b5c5868979104a3ad407284bb018a23d41fc831d063e2d6c827803701b200f45138a4309462ada030c069001a005440e806080d3003403a8dcb1dc9005e01d800d00ea3b945b789f9001d002e3ab8035001a005440e8a7700763b94049800b05322172005c0450eae00d40068015103a2c347228afb0d9201143ab8035001a005440e8b0d0af22bec5a180930eae00d40068015103a29dc01d8ee500d2002c43886b080170114212800d002a207456b8093012229dc5868e450af22bec009897900ea3b941c485b904b2091c7f281d31e22144c5138489002e2c0c01986e9028608ec3958ab70c0238cc0054017808a2b5c53b8b0d12f2095c88a80b3002e079c52f4069801a005440e809300c31d5c01a8a7700763b9401fc04510aa045442e403b808a003400a881d161a39142bc8afb002601d47728eb507ba105420b8403001e2a9429783411686034c0ea8eeb063e036401f8ad701d200ec04081b711b234bc10e403f808a01d4772870b11122f5c177403b808a2c348278a4306820c7c06c8b4308523bac36480d312f22d6c09b80e9006e289c22c846b01a22adc56481291196031c67a82eb074a3b5a01bcf5d08d205da01ac7710ede099c0068015103a1d5c00980751dca00d418c8413198a2274368885507121f6c01d803f006e24dc00f83690656014e06c8052807f011458689751df23084753807f02da0a3431b823706be081201dc045001a3b9403a8cc50632005440e8b0d1922206416789751cc63be41004035808a1dc43b7800d002a207458680751dca29dc01a8207041e0e2455283410076290c65c81e50f5225942448045041a003400a881d161a3b9418e8fe507ba2b5c7e88d8a807701140068015103a1d5c586823b12ea201c1774035808a003400a881d14ee1efc57d8b0d1d6a2c0c01a803b0686084c68d8fef0a720b1c3cc89250642062c040403b808a003400a881d161a099c3df80751dca3ad4521803b154a0f9c1f4803f1a363fbc29c8799019a249a01fc00d00ea3b941ee82070712005440e820d063600fc029c045161a2b5c12c8f10806b01140068015103a2c3458186f914ee099c0ae8757002625e403a8ee5209e290c01a803b154a0d040698219042e1b2c364831f085203640298415082e003c297806115ae03a407380c080c33efc03580b701962b22029c00d00ea3b94103803d007f0a9c42e87df174e0a6201ec045002a20745868ad70b72096469e8045161a25e456b8259173e01c201dc86f08060ee417e817b06b500d6022800d002a207453b8b0d00ea3b94106821101a62a92009c045001a005440e8b0d00ea3b941448b8b06d631d453b851f07ba100c55283410026073c1cc8ef914be00f449f4013801a005440e80751dca0a2453b8c75171600641478483006a0dac15180450a7e00347728075080606740b8816b002a20745868aa506820f743ab8afb120e004c01d87db007e2c0c37c86cb007b0c740f1817280770114297800d002a207458689791dca14b466685b904b22b5c5818f5d1a7a04da009c86d0d7d0036006908b0076054c0098155051e00f43aa8b5106d62734282808d2222108201ec00d211600ec0098155051e014c2fc803d0ea5014e022800d211600ec0a984cd0af201a42f6801302aa206c2e88053024a0184862800f1ad2078c66e406980760034845801302aa054c0a6806f010e160c0344087807601bc006908b02a613342bc8061002605540a685ed00a601a43ab87430bfa3e942a880d50e7e078c5a14069a0ae3ccc039800f1ee235a2030c045206100f60228583001a422c01d8153099a1e1c009815500de) (q (ReplayFast.packedGroup 6 0x1ae11583cf04d23c5c6984031919200c411380688047297c011834b154901a607c8369065900de15e8036808b011405f4061808a08ba002c0450009014e022808a809f01145b54047808a055a004c045001100fe0229028807701147a24035808a3952019c0450701008e0228b0c803f01145894019808a2c5a00bc04502ae18c4801401380161db443080130f3e2ddc06782288027002c3b18240801b0114563400b801a005440e800b15f6200c177400b801a005440e8ee500161ebc58180750a4a105c0098745071e3fd41cb8399003e29dc030801700a6053a00bc00d00ea3b940058525082e004c3a2838f1fea1e7c3628907056a01cc3a180190f6e3e1c00b4013801a01d4772800b0a4a105c0098d930526004c0068ee50016006403a8525082e0e3c14387490075004e022800d1dca002c3cf87af0d8a0064009873d0476005440e8b03161a15e403a852503021e1c4bc88251d6a0e6401a803f0046036401984591fde085c10c831f009e10947bc83b507f2142c52f88f1008e03ea027c045001a3b9400587af0f3e00d403a8525082e006401981a31fea1d24143819b007e1b1439d87b7009e3be4055826304ca01a4022803306320034772800b0f3e1ebc362873b0a4a005440e81070bbe06f456484d90b1d013e0198019009d011e37f8fef061a24fc10c80bd03de02c2011c0450032004c01a803f0732003400a881d1dca002c3d78b03161a1e7c2bc86ff00ea149420b878700463de41da8a5f127e3fbc0f1820d1eea07d40238857088e04141c58d97029d008e0228035007e0034772800b0f3e1ebc362873b097a006400a881d16062c342bc86ff00ea149420b81810f0e3fbc36d804704ca01ac34583051df2142c01185a515ad008e10c8499092e033406889031222232c2b2829b08de008a023c00d002a2074772800b0f5e2c0c1648ad7092e011a035c0450732003400a881d1dca002c3d78b03161a1e7c2bc86ff006a297c18680750a4a105c01f87871fde0864362873d0e7600640c0897904ca01ac0ef85ad15ad01ae05c8e97144e2b240e082ea80d3172c2cf4035808a0034772800b0f3e1ebc362873d00ea149420b8015103a018453b8f37033600d2030c04500c22c3200cc045001a3b940058015103a1ebc5818b0d0f3e15e437f8787091207d2009c00d1dca01d40058525082e004c00c8d930525006602280130066003403a8015103a3b9400587af1606149420b8b0d0032007c53b806186820cec55283b514bd00661cc8013001a01d4772800b0a4a00fc00c814f0716014e022800d1dca002c00a881d0f5e2c0c3c38b0d12423fbc521820d03c2078c0fb830b14bd0066019800d00ea3b940058525082e32bc0548019059216b200cc045001a005440e8ee500161ebc5818b0d0f3e15e437f852503021e1c4bc8018806701140068075002a2074772800b0f5e2c0c586879f0af21bfc292841703021e1c4bc8ff503360a3c1c880350152332401f801995ae095c0ef4013808a1b140068ee5001601d4292841700261d4c834803b071600d401f803303460064132846517b63de423b8808803301140068015103a2c34772800b0f5e2c0c3c3879f00ea1494009892114861edc00c831904721b1450d896f009e3be44d2829d04de09c409390c0809f1194006847705dd00ce22c800d1dca01d40058525082e1edc7c38047034e05d40194047808a003400a881d15ae3b9400587af16062c34292878712f218fc33782590b2a3fbc24c80710b2d00fe0068015103a3b9400587af160601d4292841714ee007c022800d1dca005440e8a770732002c3d78b03161a1e7c2bc86ff0a4a06043da878712f2209475a81a301ea04040f48a2715ae16ec7f7820d1a3e2e7c5528bed01a2020417a88d90862369410d81af03762fda01ac045001a005440e8ee500161ebc5818b0d0f3e15e437f80750f0e0ccc01a8a771892025a01ac045006a2c3201dc00d1dca002c03a8525082e1edc1c8819b028a3e1c019c01700e5007e0228787161a45bc1984017801a005440e8ee500161ebc5818017222a11c42324017808a003400a881d1dca002c3d78b03161a1e7c2bc86ff0f0e07d2009c00d1dca002c03a8525082e1d241c7804509fa002c3a480190d8a003400a881d1dca1ebc5818b0d0f3e15e437f852503021edc3c3807507323de477c8aa512de297c7a3834b1fde083418585e303ea2fb482d81ed1fea3e1c56b911509320a7418c820a80170114019800d1dca01d4005803b0e9a0a3414c84d50e961524078828709fa01cc2318015103a005c57d8b0d0452004c58186e904020e641dc8ef9154a222452f834b0e4a416c1854013808a00cc005800d1dca01d401d874d051a0a6426a82290c7e005440e8b0d15ae0e247f2874b0a9203c420b828709fa01cc0968459007e005c57d801312f21b542d89115003e29dc5c78047144e290c0228199040205e477c82eb1011007e0228bfb0662013c444801f046d00ee005874b008a00347728075001600cc01f8015103a2d6414c8ad7161a135412c83890c7e005c57d801312f215244b9850901e204b466d8417033208040298fe509120184581803b211a16c424b8a77171e289c0238a430096139c2ed82ee808f0d0c0234061808a2c3400a8fe509122d643748f1b00c229dc5fd832b0626) (ReplayFast.packedGroup 6 0xf743c3878900772aec53f8a671586046465186530912036401d832a820b1ff408287ff158204843ff912d1092208431f809901ea033406a802700aa030405f8f77071e2abc675800e82431ffc5548abb178a44b44248821158618fc045c099023e0f54045411f8f661ec400780bf0199041672b87ff020902be05783c501821612082c105225a1e1c5338821023104760dd809508522d0a070caaf01c104661ea808b016202bc007828d081e2d42082c105225a1e1c1ea811590420446056808a820b1e24561878715762084896809907aa022c05880af1e96003c50c828d12a63cf44bf81c70185022e04c808b004e02247bb807300ee03040e740f5815a022a018c5bd00621e342b1810501ea043a043c257010e165a051c0a30d92144c094410f808a1a8434f860d021d0436086869f021f0254077410d8c1a3b7a02bc0f1036a015c34f86db0f8a0652078c69b0d320ec42b0804480af06d40d8869f00ae042c29881208043165424b802101e206b461c401d83761d6c00e88b703660e9411f8eec820f0e940dd41058eb631aa081c1b30c1a0ac204fc69b1c5e027a080c4fd0e950056013803d0029000e1a5800281ef209409540f58f162eb2078c18f1ead03be32380e281d30d2c45b82d0811b02243a5406f877603a44a987b1011a01ba075c28d16a503a64a9836b0e9602440448027011a003c7bc829281cf1e4412240b38f6202ca070c0e10e9503963a58a0101c3009c039403d817e133401e40dd9b960a62067c1c5018e030e06081cf02fe030c044801480df01bc0074093804e024a059c0910e9502ae0608014813b3ddc1c8408b8132024a03bc0cb019900e66d585a706fa00e2037c0bf0721019643b913c80a702cc045800e80a304040294045836606b40e5404381b203dc1908f8b177500d60b080348047158c2de85f50046154c0d6804280431e343c586f90392034447f809d1eba1d743e080208087034401ac1bb18e500be430802f060100c62b185bd1d561f243e782e10062123c011864701b6226c01a8103036a390c26440358d423db4306813a8063158c3e782e105363aac2de84c70986390c66f85f50d42191c321860d0035008e2b1869f1b52040a004c7cb0a221f3a001ca4b008201146c28351142e008c02080451b0a010c5258351142e0024199859100062a4c39b804b07b2177c2bb8f030a9e127c6a7865b152a01dc3168882800701045258351142e00240228b19006a010c54f8d850062004c55385b70e062fd46678657031a1b7c162820b00060142018c4890b9e0f6438e8a968013292c1a88a171b0a01140208009004700c454b400994960104022835100862a7c0048a9300462a8437f8c5d0c7e03ac4c48aa680472a8437f8a17021e2a5c61d87870f122a9c037800a8013292c1a88a171b0a011402180410666008c0048065021e2a5a032c5df009604e400780cf00ca11fc54a40658156019455340ab89aa1ed405540d58122024a067c5910ad6139c277854f093e353c39880ab80ca2a9c66280aa80cb2a7c54e8ce31541008e022804114960d4450b85df06663614025813909122a5401184e70ad6003c03280ce8047010c54f8a9508fe2a742338aa119fa2a843ac87ff0045033e55387ff0a6500f61b5803c802b180c00a40cd8bfe0052065c1550029031e31380148183053400a40bf82a6005205bc625002902ce33a80148163199400a40af8cc20052056c65f0029026630d80148123141400a408b8ce20052044c5070029009e27f8014800300040134025804a06fa043c0e9016501de2ed8222802f005c00f4055851e015203ac949181d01be43184f680d70cf400640699002002a032c0451b0a089c1998f8c801301146c28a4b06a2285c113804b00860ccc7c690c906520b3413a800900e9010e5258351142e01046c280450666010c0328a928087012c2ef81390085019619980451b0a292c1a88a1700ca03d45ee4065808a36140208a4b06660d4450b8407097a0194115806914f634c41db8bdd1f46340c6368e71095a2e2c8944069870601dc69840658456025c53d881f07e62a92021c22b009601aa020cd85008a0ccc383834b06a22a6c50b8041153e01940348a930b7a101c0218407152e08ac5ee80d901ea3e845dc859a80d3012c1814065808a3614383834b00de0106383834b0082019454b870706960d4450b80871b090196048870706962a6c0458f1315250106383834b01161b541a88a171b0a011419986a50082153425c80ab076e3d040448068805f00bc14c404180821c1c1a58d85008a0264552830121920194055c44314f501963b68efb104200541268b4903d6019204cc82700150246383834b06a2285c022863f0132010a020c7070696022c5498351142e01145508091008218fc04ccdb11529024e2fe801480830114383834b06a2285c0458a931542024454d85630b7a1c0c6c285f50352024c24484c70082323c2e48a9481271c1c1a5808b15262a846c283510122285c043c045010e01a2048ca9b0e062a5c0218ca1187638cc2fa878d0f160614086408b8e0e0d2c1a88a171b0a011419986310096096454b80430b2e036454a85db03a101ae3958bdd00d620e419f4089834a153408840879b0a011411380f90b5a3f4435b90c900eb208400a40718c0a0052037c493153d))) (q (ReplayFast.packedGroup 6 0x122003cac115861be44ac811b0c82020c01080d90dba083468380f2800b1ffc000802715821ffc4008041152a000c00280131589001655f811b000a3c6c2448fe500522aea002c20d045602b2000c801004e000c3ff801914ce2a54009806b00821c1c2d78047003e400c00e8ac305ba2b14560863d157e2564031811b01e6001c011800500b605740d983a5000224fc18681e31e0e02f401286430ab61a72012c0b90b22038c06d80fb117e116471e8321041a3dd401c8eb90115008e08d8647035a0fa462a869d1e6a1f1406c8bc10db5001616e8ac50c7a2afc4ac84bd0b220014285875b1b862d0c25d8f5d0392078c78380db08ce11ac012804b1212126c36f820d1eea02a42508273022500160858095000a072434e80370f9d001e31e84bd0b5e046c15d85f30be217bc34a86930c1a025404d8001000e06041f48c550322149406982df01b208342d484a505422e9c0074007920201e40e4808f0a7a1b743ab8489092a083423780070d9a078c7ba80a901d6167a00ec4a9008616a200cc01300821c1c08d80510046006455f8a9514ce2b045618ac5005600c400e82dd0366183408188b7074a1a8421b83b107d21f143e380db0db63d744848186803b0b740158035076203c4323800501a2042c00e86a10fa20094215842d05520c3201ac02b00620b7415d85ef00f6015c4828001006a00ec03e8c55021e1f143e380670db500ee04a810b03921f3c34f8037885610b40744035810e3f92011c0410026014408d8abf152a299c560806b104a29fc0118abb006a0f7406e8d8a806b1ebc5b780bb0141008e0098ac50f5e046c3208fe509123c6c374820d015a034c39583e715521234011402b83de0e8c05240278006005608d80f710c6372c32a84d51c8e1492002c64301dd000e00187ff1abd000e3fe8003000a0054015803e802b000c0368035000a1db400a80050eda00f4013809d19d6301a01ac8230c65009e3b6803d1eee35ec01340038ffe2b2c0028003001200ae3b6803d0056005605b80148057117c7bb8391072a1044143800f00e6024406380aa804f006c06680c700e5000e3ff8acb152a44b43ff8a6715960fac0018005100201043b6803d0ffe009c801801f1b762b2c02387bf12b22afc5608a671586293c16e831f15da3d9401588490f0e02341b5803701c9009e3ff8acb0ffe44b43ff8a950ffe0aac0018389000a1db401e80270ffe200402080510f7e209c5608a671586293c1618aed055a0b7445b802b013e088442481ad036a16543c38793021202341b580a880571be431f864f0c96194401580c50a160aec8ab88c11eee03b403881cf011202a2013c7ff225a00143b6879d0e96009c046803d12a60dac0728f770722301c06380768057193c328802a805b0e5406380b7229900ae040804511d600ea00dc0b70125001602687fd0ffe2a540158019000600143ff8801157e014c562804117862b045618a4f00ba00d46e1863d1fde338c533820d0912006c3ca884907ba0fbc01683310ab603e40238e1a803718fc32786510b5a013c06c80f9143206d463081170276006c1f6843480cf061c7ae40538ffe000c0028e0b00571ff43ff802b1529014603a89448057395c04c8003000a1ffc560806b005644b401a8a6700ba2084033875712a602cc029800f014e0142033cc770146132a02ec95904b22aec32586591092386c03483ed1b86156c0208a4f01c618f40338094806b25641f583411e1230b43288069149e370c45b807902760a12015c7ff00d62b0472b80990006001402e80350056299a051cfbb146500ae3c8878f0f0e256441380af20062aa401580a30cee1d743ad87c3038601142a986a1108e05a421940af9f763784519820d06aa02ba051c7910f1e1e1c4ac85630b7a3f7c639867714660b8c073822b0d6a23343798a19091206d41278cad0bea043430a884702d225aa01ac7ff0006001404c805d0f221e3c3c389590daa0fac1a080b120062aa4015867701a200d43e180df014502c63ff84a91bc2310410680af900202b2051c3410f221e3c2b185bd1fbe19dc04088d9043a3b8202ec7910f1e1e1c4ac82591576192c4118a7f00ba299c0518aa90e4e20045278f070c7a2d0c3ad87c1008a1a7a051c78707aa192c3c8878f12b2325c2fa80230c0e06a40da80e114320f14061405d8f0e192c4118a7f07aa1e443c7895907d620841a081d301c2039c068815d023a06ec02e80a281332d8c001c7ff20961ffc565800310421db443a8099002a3aca001c7fd0005022e025813280071ffc56580fd0ffe2b2c001882100bf04443bd808a807710d47b484308007000c6e240098ffe44b2001c0fd009a1ffc54a80af1cae00ec25e868b0ffe25640358ac11576200452780030c7a208432c805915863fbc8b08e4d027e00b41f682e10f9e002402f402d81a200b41058bf7020e178a057ce570f121ffc561882100b102b65198f07048500ee3ff803b0019022e04c80f5022202b406680d501120f0c14380bf001e032c1c782db2125016604c805880771ffc01d8aca80b3047c1ea808b01c202c4057403b9ca21ff408283e51cae04ac01d83dd09f6045201dc3eb07ca0f743ff8059023200ea08fc7b30f62048408f403b8ffe2aa45608abb225a2f14410803b1586022c3d987b1024302c4007411980b2) (q (ReplayFast.packedGroup 4 0x3724095400380061ffc00a80030002219408d8005010a03ca002c9e90bc20a6427a40039b8a1ff43ff80030002412c1fe893b09f63bd41468055104202fc060800f155e01cc3a585510035000e07e8003000220843ff8007000a2abc0378000800f00041dd80ce8007000c00380611002283c0008425104e3724543894d149228b400840039002000c3ff8047000e283c03083830622000421288271582293c7838010800f00243ff80d70001000e3ff8acb0006208402f80fc80071ffc56587ff0006001c000887901fa00041dd83fd127602d477a8d9306ca0d8c14682371a09001e000800594ce2b0c7058823124229fc06b8a3280071ffc565882100b203f2000c7fd0ffe0034013800310021c1c3ff804100020014023801f152a005c01780f915823c1c5198ac5188e090c53f820d1a0d001600180130ffe2b040028ac30df2009c54a8abf10020104000831900061c1c08d8843158a001c0d9860d116e0e9434d83b117da191c41282f4800f1ffc00188010e0e009c0208001000a2afc54a8ac51582046c4ac8ac30df218f40188007157603cc00e8095003206042928cc5051201fc14c839912fe3ddc18581011e0e03fc064401d8a16370c7bb878700fd00662098a951132072436e820d012e0cc406c80f9143200cc0da81170476) (ReplayFast.packedGroup 1 0x587ff001a1ffc0018007023600143b68001077600f40168064800f000c0098d5e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h58 h59 h61 h64 h117 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z4008,Z884,Z884⟩,Z1563,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3311,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1034 117),Z4080,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1741,Z2430⟩,⟨⟨Z519,Z3635,Z519,Z519⟩,⟨Z1212,Z4155,Z1212,Z1212⟩,Z1889,Z2653⟩,⟨⟨Z686,Z3940,Z686,Z686⟩,Z1427,(R u122 Z2155 122),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3117 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z4025,Z925,Z925⟩,Z1585,Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4098,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z558,Z3820,Z558,Z558⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u70 Z1944 70),Z2678⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2214,(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z141,(R Z3208 u125 125),Z141,Z141⟩,⟨(R Z972 u148 148),Z4045,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1623,Z2383⟩,⟨⟨(R Z443 u42 42),Z3427,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1120 7),(R Z4116 u42 42),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1812,Z2486⟩,⟨⟨(R Z602 u5 5),Z3905,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1382,(R u71 Z1991 71),Z2699⟩,⟨⟨Z772,Z3974,Z772,Z772⟩,Z1514,Z2242,Z2862⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3292,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z4062,Z990,Z990⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z481,Z3524,Z481,Z481⟩,⟨Z1172,Z4136,Z1172,Z1172⟩,Z1842,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3921,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1405,Z2025,Z2768⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3990,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,Z2269,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z2998 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4012,Z896,Z896⟩,Z1567,Z2331⟩,⟨⟨(R u71 Z308 71),Z3316,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,Z1746,Z2434⟩,⟨⟨Z525,Z3645,Z525,Z525⟩,⟨Z1286,Z4163,Z1286,Z1286⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨(R u7 Z695 7),Z3944,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2161,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 Z3166 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4031,Z931,Z931⟩,Z1590,Z2366⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u70 Z1093 70),(R Z4102 u42 42),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2467⟩,⟨⟨Z564,Z3854,Z564,Z564⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1950 70),Z2682⟩,⟨⟨Z739,Z3960,Z739,Z739⟩,Z1496,(R (R Z2220 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨Z164,(R (R (R Z3236 u59 59) u64 64) u191 191),Z164,Z164⟩,⟨(R Z976 u148 148),Z4049,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1631,Z2387⟩,⟨⟨Z453,Z3472,Z453,Z453⟩,⟨(R u71 Z1139 71),(R Z4121 u42 42),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1825 u164 164),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z612,Z3909,Z612,Z612⟩,Z1387,(R u71 Z1999 71),(R u117 Z2742 117)⟩,⟨⟨Z781,Z3978,Z781,Z781⟩,Z1519,Z2253,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3296,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z996,Z4067,Z996,Z996⟩,Z1696,Z2414⟩,⟨⟨Z493,Z3548,Z493,Z493⟩,⟨Z1186,Z4140,Z1186,Z1186⟩,Z1848,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3925,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1409,Z2038,(R Z2778 u53 53)⟩,⟨⟨Z856,(R Z3994 u42 42),Z856,Z856⟩,Z1540,Z2274,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3090 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4016,Z903,Z903⟩,Z1572,Z2345⟩,⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2444⟩,⟨⟨Z532,Z3696,Z532,Z532⟩,⟨(R (R Z1295 u58 58) u154 154),Z4167,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1921 6),Z2662⟩,⟨⟨(R Z709 u143 143),Z3948,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1477 u89 89) u125 125),Z2170,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3195 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z4035,Z939,Z939⟩,(R (R Z1610 u64 64) u160 160),Z2371⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4107,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2471⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1965 7),Z2689⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,Z1505,Z2228,(R u117 Z2844 117)⟩⟩,⟨⟨⟨Z190,Z3257,Z190,Z190⟩,⟨Z981,Z4053,Z981,Z981⟩,Z1636,Z2392⟩,⟨⟨Z463,Z3495,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1830,(R u122 Z2581 122)⟩,⟨⟨Z619,Z3913,Z619,Z619⟩,Z1391,(R u71 Z2004 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z789,Z3982,Z789,Z789⟩,Z1528,Z2257,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3300,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4071,Z1000,Z1000⟩,Z1720,Z2419⟩,⟨⟨Z503,Z3608,Z503,Z503⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,Z1852,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3931,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2048,(R u117 Z2783 117)⟩,⟨⟨Z866,Z3998,Z866,Z866⟩,Z1546,(R u61 Z2284 61),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,(R Z4021 u42 42),Z916,Z916⟩,Z1578,Z2357⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4093,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3754,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1322,(R u70 Z1935 70),Z2667⟩,⟨⟨(R u71 Z721 71),Z3952,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R (R Z2194 u41 41) u59 59) u171 171),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4040,Z950,Z950⟩,Z1617,Z2379⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨Z1110,Z4112,Z1110,Z1110⟩,Z1797,Z2482⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,Z1378,(R u7 Z1977 7),Z2693⟩,⟨⟨Z763,Z3968,Z763,Z763⟩,Z1510,Z2232,Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3261 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z4057,Z985,Z985⟩,Z1640,Z2401⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2613⟩,⟨⟨(R Z628 u69 69),(R Z3917 u42 42),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,Z2017,Z2764⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3986,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1532,Z2262,Z2893⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3306,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4076,Z1004,Z1004⟩,Z1725,Z2424⟩,⟨⟨Z510,Z3612,Z510,Z510⟩,⟨Z1202,Z4150,Z1202,Z1202⟩,(R u117 Z1881 117),Z2649⟩,⟨⟨(R u70 Z676 70),Z3935,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2059,(R u117 Z2787 117)⟩,⟨⟨Z875,Z4002,Z875,Z875⟩,Z1558,Z2311,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2980 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4009,Z892,Z892⟩,Z1564,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3312,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,Z1742,Z2431⟩,⟨⟨Z521,Z3641,Z521,Z521⟩,⟨Z1213,Z4156,Z1213,Z1213⟩,(R u117 Z1890 117),Z2655⟩,⟨⟨(R u7 Z688 7),Z3941,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u122 Z2157 122),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4026,Z926,Z926⟩,Z1586,Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4099,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2462⟩,⟨⟨Z559,Z3823,Z559,Z559⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1946 70),Z2679⟩,⟨⟨(R u71 Z730 71),(R Z3957 u42 42),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R (R Z2217 u105 105) u123 123),(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R Z973 u148 148),Z4046,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1626,Z2384⟩,⟨⟨Z448,Z3441,Z448,Z448⟩,⟨(R u7 Z1127 7),(R Z4117 u42 42),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1820 u164 164),Z2487⟩,⟨⟨Z607,Z3906,Z607,Z607⟩,Z1384,(R u71 Z1993 71),(R u117 Z2729 117)⟩,⟨⟨Z775,Z3975,Z775,Z775⟩,Z1516,Z2243,Z2863⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3293,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4063,Z992,Z992⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,⟨Z1178,Z4137,Z1178,Z1178⟩,Z1844,Z2627⟩,⟨⟨(R u6 Z648 6),Z3922,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1406,Z2028,Z2770⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,Z1537,Z2270,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4013,Z897,Z897⟩,Z1569,Z2332⟩,⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1043 117),Z4086,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1748,Z2435⟩,⟨⟨Z526,Z3661,Z526,Z526⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4164,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1905,Z2659⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u122 Z2162 122),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 Z3167 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z4032,Z933,Z933⟩,Z1595,Z2367⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2468⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1951 70),Z2683⟩,⟨⟨Z746,Z3961,Z746,Z746⟩,Z1497,(R Z2221 u123 123),Z2840⟩⟩,⟨⟨⟨Z187,Z3245,Z187,Z187⟩,⟨(R Z977 u148 148),Z4050,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1633,Z2388⟩,⟨⟨Z454,Z3488,Z454,Z454⟩,⟨(R u71 Z1142 71),(R Z4122 u42 42),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z613,Z3910,Z613,Z613⟩,Z1388,(R u71 Z2000 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z784,Z3979,Z784,Z784⟩,Z1520,Z2254,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3297,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z997,Z4068,Z997,Z997⟩,Z1699,Z2415⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,Z1849,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3926,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1410,Z2042,(R u117 Z2780 117)⟩,⟨⟨Z858,Z3995,Z858,Z858⟩,Z1541,Z2275,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3091 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z4017,Z907,Z907⟩,Z1573,(R Z2351 u42 42)⟩,⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4090,Z1057,Z1057⟩,Z1757,Z2446⟩,⟨⟨(R Z550 u140 140),Z3743,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u122 Z1308 122),(R u6 Z1923 6),Z2663⟩,⟨⟨(R u71 Z714 71),Z3949,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2188,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3196 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R Z4037 u42 42),Z942,Z942⟩,(R (R Z1611 u64 64) u160 160),Z2376⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4109,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2475⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,Z1375,(R u7 Z1967 7),Z2690⟩,⟨⟨Z755,Z3965,Z755,Z755⟩,Z1506,Z2229,(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3258 u123 123) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z4054,Z982,Z982⟩,Z1637,Z2394⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4126,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1831,(R Z2590 u113 113)⟩,⟨⟨Z622,Z3914,Z622,Z622⟩,Z1392,Z2005,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z790,Z3983,Z790,Z790⟩,Z1529,Z2258,Z2886⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3303,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4073,Z1001,Z1001⟩,Z1721,Z2420⟩,⟨⟨Z504,Z3609,Z504,Z504⟩,⟨Z1196,Z4146,Z1196,Z1196⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3932,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,Z2049,(R u117 Z2784 117)⟩,⟨⟨Z868,Z3999,Z868,Z868⟩,Z1547,(R u61 Z2286 61),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u61 (R u57 Z3106 57) 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4022,Z919,Z919⟩,Z1579,Z2358⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4094,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,Z1339,(R u70 Z1938 70),Z2674⟩,⟨⟨(R u71 Z723 71),Z3953,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R (R Z2195 u59 59) u171 171),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 Z3201 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z4041,Z951,Z951⟩,Z1620,Z2380⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u7 Z1113 7),(R Z4113 u42 42),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,Z2483⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,Z1379,(R u7 Z1978 7),Z2694⟩,⟨⟨Z768,Z3971,Z768,Z768⟩,Z1511,Z2233,Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3262 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z4059,Z986,Z986⟩,(R u1 Z1644 1),Z2406⟩,⟨⟨Z477,Z3506,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4132,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z630 u69 69),(R Z3918 u42 42),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,Z2019,Z2765⟩,⟨⟨(R u65 Z821 65),Z3987,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2264,Z2896⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3308,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1005,Z4077,Z1005,Z1005⟩,Z1730,Z2425⟩,⟨⟨Z512,Z3613,Z512,Z512⟩,⟨Z1204,Z4151,Z1204,Z1204⟩,Z1883,Z2650⟩,⟨⟨(R u70 Z677 70),Z3936,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1423,Z2060,(R u117 Z2788 117)⟩,⟨⟨Z876,Z4003,Z876,Z876⟩,Z1560,Z2317,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4010,Z894,Z894⟩,Z1565,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3313,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1037 117),Z4082,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1743,Z2432⟩,⟨⟨Z522,Z3642,Z522,Z522⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,(R u117 Z1892 117),Z2656⟩,⟨⟨(R u7 Z691 7),Z3942,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1449 u25 25) u157 157),(R u122 Z2159 122),Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3124 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4029,Z928,Z928⟩,Z1587,Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2464⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,Z1356,(R u70 Z1947 70),Z2680⟩,⟨⟨(R u71 Z732 71),(R Z3958 u42 42),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R Z2218 u105 105),Z2837⟩⟩,⟨⟨⟨Z162,(R u61 Z3227 61),Z162,Z162⟩,⟨(R Z974 u148 148),Z4047,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1628,Z2385⟩,⟨⟨Z450,Z3445,Z450,Z450⟩,⟨(R u7 Z1129 7),(R Z4119 u42 42),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1823 u164 164),Z2541⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,Z1385,(R u71 Z1994 71),(R u117 Z2730 117)⟩,⟨⟨Z777,Z3976,Z777,Z777⟩,Z1517,Z2250,Z2869⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3294,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4064,Z993,Z993⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z487,Z3546,Z487,Z487⟩,⟨Z1181,Z4138,Z1181,Z1181⟩,Z1846,Z2630⟩,⟨⟨(R u6 Z650 6),Z3923,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,Z2033,Z2771⟩,⟨⟨Z849,Z3992,Z849,Z849⟩,Z1538,Z2272,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3072,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4014,Z898,Z898⟩,Z1570,Z2333⟩,⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1045 117),Z4087,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1751,Z2437⟩,⟨⟨Z527,Z3689,Z527,Z527⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4165,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,(R u6 Z1918 6),Z2660⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u122 Z2163 122),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 Z3168 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4033,Z935,Z935⟩,Z1601,Z2368⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2469⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,(R (R Z1372 u89 89) u123 123),Z1952,Z2685⟩,⟨⟨Z749,Z3962,Z749,Z749⟩,Z1499,(R (R Z2222 u105 105) u123 123),Z2841⟩⟩,⟨⟨⟨Z188,Z3246,Z188,Z188⟩,⟨Z978,Z4051,Z978,Z978⟩,Z1634,Z2389⟩,⟨⟨Z459,Z3489,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,Z1389,(R u71 Z2002 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z786,Z3980,Z786,Z786⟩,Z1522,Z2255,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3298,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4069,Z998,Z998⟩,Z1705,Z2416⟩,⟨⟨Z496,Z3551,Z496,Z496⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,Z1850,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z664 70),Z3927,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2043,(R u117 Z2781 117)⟩,⟨⟨Z860,Z3996,Z860,Z860⟩,Z1543,Z2276,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3094 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4018,Z911,Z911⟩,Z1575,(R Z2354 u42 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),(R Z4091 u42 42),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1758,Z2448⟩,⟨⟨(R Z551 u140 140),Z3746,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u122 Z1315 122),(R u6 Z1924 6),Z2664⟩,⟨⟨(R u71 Z717 71),Z3950,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3197 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4038,Z945,Z945⟩,(R (R Z1612 u64 64) u160 160),Z2377⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4110,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2479⟩,⟨⟨Z576,Z3898,Z576,Z576⟩,Z1376,(R u7 Z1968 7),Z2691⟩,⟨⟨Z758,Z3966,Z758,Z758⟩,Z1508,Z2230,(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3259 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z983,Z4055,Z983,Z983⟩,Z1638,Z2395⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4129,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,Z2594⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,Z1393,Z2011,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3984,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,Z2259,Z2890⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3304,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4074,Z1002,Z1002⟩,Z1722,Z2421⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,Z1879,Z2647⟩,⟨⟨(R u70 Z673 70),Z3933,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,Z2051,(R u117 Z2785 117)⟩,⟨⟨Z872,Z4000,Z872,Z872⟩,Z1552,Z2304,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 (R u57 Z3111 57) 61),Z35,Z35⟩,⟨Z921,Z4023,Z921,Z921⟩,Z1581,Z2359⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3355,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4095,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z555,Z3757,Z555,Z555⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u70 Z1940 70),Z2675⟩,⟨⟨(R u71 Z726 71),Z3954,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2203,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3202 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z4042,Z952,Z952⟩,Z1621,Z2381⟩,⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u7 Z1116 7),(R Z4114 u42 42),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2484⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1380,(R Z1979 u167 167),Z2695⟩,⟨⟨Z769,Z3972,Z769,Z769⟩,Z1512,Z2240,Z2857⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z4060,Z987,Z987⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2408⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,Z1839,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z633,Z3919,Z633,Z633⟩,Z1403,Z2022,Z2766⟩,⟨⟨(R u65 Z824 65),Z3988,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2266,Z2899⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3309,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4078,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1731,Z2427⟩,⟨⟨Z513,Z3632,Z513,Z513⟩,⟨Z1207,Z4152,Z1207,Z1207⟩,(R u117 Z1884 117),Z2651⟩,⟨⟨(R u70 Z679 70),Z3937,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1424,Z2061,Z2790⟩,⟨⟨Z880,Z4004,Z880,Z880⟩,Z1561,(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2977 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2982 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z4011,Z895,Z895⟩,Z1566,Z2329⟩,⟨⟨(R u71 Z303 71),Z3315,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1039 117),Z4083,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1744,Z2433⟩,⟨⟨Z524,Z3644,Z524,Z524⟩,⟨Z1280,Z4162,Z1280,Z1280⟩,(R u117 Z1895 117),Z2657⟩,⟨⟨(R u7 Z694 7),Z3943,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R u122 Z2160 122),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z4030,Z929,Z929⟩,Z1589,Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4101,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2465⟩,⟨⟨Z561,Z3825,Z561,Z561⟩,Z1365,(R u70 Z1949 70),Z2681⟩,⟨⟨Z735,Z3959,Z735,Z735⟩,Z1494,(R (R Z2219 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨Z163,Z3231,Z163,Z163⟩,⟨(R Z975 u148 148),Z4048,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1629,Z2386⟩,⟨⟨Z451,Z3446,Z451,Z451⟩,⟨(R u7 Z1130 7),(R Z4120 u42 42),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1824 u164 164),Z2560⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,Z1386,(R u71 Z1997 71),(R u117 Z2736 117)⟩,⟨⟨Z778,Z3977,Z778,Z778⟩,Z1518,Z2251,Z2875⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3295,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,(R Z4066 u42 42),Z995,Z995⟩,Z1693,Z2413⟩,⟨⟨Z490,Z3547,Z490,Z490⟩,⟨Z1184,Z4139,Z1184,Z1184⟩,Z1847,Z2639⟩,⟨⟨(R u6 Z651 6),Z3924,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1408,Z2034,(R Z2777 u53 53)⟩,⟨⟨Z854,(R Z3993 u42 42),Z854,Z854⟩,Z1539,Z2273,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3089 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z4015,Z900,Z900⟩,Z1571,Z2343⟩,⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1048 117),Z4088,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1752,Z2439⟩,⟨⟨Z528,Z3690,Z528,Z528⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4166,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R u6 Z1920 6),Z2661⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2165 u105 105),Z2814⟩⟩,⟨⟨⟨Z88,(R (R (R Z3184 u58 58) u64 64) u190 190),Z88,Z88⟩,⟨Z937,Z4034,Z937,Z937⟩,(R (R Z1609 u64 64) u160 160),Z2369⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3385,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u70 Z1099 70),Z4105,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2470⟩,⟨⟨Z569,Z3895,Z569,Z569⟩,(R Z1373 u123 123),Z1958,Z2686⟩,⟨⟨Z751,Z3963,Z751,Z751⟩,Z1500,Z2223,(R u117 Z2843 117)⟩⟩,⟨⟨⟨Z189,Z3247,Z189,Z189⟩,⟨Z979,(R Z4052 u42 42),Z979,Z979⟩,Z1635,Z2390⟩,⟨⟨Z460,Z3491,Z460,Z460⟩,⟨(R u71 Z1146 71),Z4124,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1390,(R u71 Z2003 71),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z787,Z3981,Z787,Z787⟩,Z1523,Z2256,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3299,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4070,Z999,Z999⟩,(R Z1715 u42 42),Z2418⟩,⟨⟨Z501,Z3602,Z501,Z501⟩,⟨Z1193,Z4144,Z1193,Z1193⟩,Z1851,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3928,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,Z2045,(R u117 Z2782 117)⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,Z1544,(R u61 Z2279 61),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3095,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4019,Z913,Z913⟩,Z1576,Z2356⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4092,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2450⟩,⟨⟨(R Z552 u140 140),Z3752,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1316 u89 89),(R u6 Z1925 6),Z2665⟩,⟨⟨(R u71 Z720 71),Z3951,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2193 u41 41) u59 59) u171 171),(R Z2828 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3198,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4039,Z947,Z947⟩,(R (R Z1613 u64 64) u160 160),Z2378⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3412,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z4111,Z1105,Z1105⟩,Z1796,Z2480⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,Z1377,(R u7 Z1976 7),Z2692⟩,⟨⟨Z760,Z3967,Z760,Z760⟩,Z1509,Z2231,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3260 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z984,Z4056,Z984,Z984⟩,Z1639,Z2399⟩,⟨⟨Z473,Z3501,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1835,Z2604⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,Z2016,Z2753⟩,⟨⟨(R u1 Z798 1),Z3985,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,Z2260,Z2891⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3305,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4075,Z1003,Z1003⟩,Z1724,Z2422⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,⟨Z1200,Z4149,Z1200,Z1200⟩,Z1880,Z2648⟩,⟨⟨(R u70 Z674 70),Z3934,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1420,Z2054,(R u117 Z2786 117)⟩,⟨⟨Z873,Z4001,Z873,Z873⟩,Z1553,Z2306,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 (R u57 Z3112 57) 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z923,Z4024,Z923,Z923⟩,Z1584,Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4096,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z557,Z3817,Z557,Z557⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u70 Z1941 70),Z2677⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2205,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3203 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4044,Z958,Z958⟩,Z1622,Z2382⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,⟨(R u7 Z1118 7),(R Z4115 u42 42),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2485⟩,⟨⟨Z586,Z3904,Z586,Z586⟩,Z1381,(R u71 Z1988 71),Z2697⟩,⟨⟨Z771,Z3973,Z771,Z771⟩,Z1513,Z2241,Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3291,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z4061,Z989,Z989⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z480,Z3521,Z480,Z480⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,Z1841,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3920,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2023,Z2767⟩,⟨⟨(R u65 Z830 65),Z3989,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,Z2267,Z2900⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3310,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,(R Z4079 u42 42),Z1032,Z1032⟩,Z1733,Z2429⟩,⟨⟨Z516,Z3633,Z516,Z516⟩,⟨Z1210,Z4154,Z1210,Z1210⟩,(R u117 Z1886 117),Z2652⟩,⟨⟨Z682,Z3938,Z682,Z682⟩,Z1425,Z2063,Z2791⟩,⟨⟨Z882,Z4007,Z882,Z882⟩,Z1562,(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2978 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
