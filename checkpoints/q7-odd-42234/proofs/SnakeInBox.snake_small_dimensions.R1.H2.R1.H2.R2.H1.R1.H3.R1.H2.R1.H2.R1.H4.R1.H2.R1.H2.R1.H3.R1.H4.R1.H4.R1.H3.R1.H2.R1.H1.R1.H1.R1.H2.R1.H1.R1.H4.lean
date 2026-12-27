import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1135043461647171776) (lf 286739) (lf 286739)) (node (lf 12684992677) (lf 138548666662936) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396149973103861782) (lf 123158187999296) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738501) (lf 6913040425)) (node (node (lf 4093878293) (lf 3424615) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559963) (lf 131957099724906) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573217428) (lf 1957999)) (node (node (lf 99517413531813) (lf 12885426183) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 53332555817037) (lf 16577781975))) (node (node (node (lf 109962438246537) (lf 3227913) (lf 109962438246537) (lf 109962438246537)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 1585320401457348640)) (node (node (lf 118209782210711) (lf 3506497) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 136352864600136) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 8120770601)) (node (node (lf 4228128799) (lf 3539313) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 9076798002144061571270) (lf 132507192090831)) (node (node (lf 100617059377319) (lf 11275477032) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548590) (lf 139103322218715) (lf 1040443))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 106114751766697) (lf 139650057355316) (lf 106114751766697) (lf 106114751766697)) (lf 936859236700815496) (lf 1876195)) (node (node (lf 101715094462613) (lf 3195211) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 126458199326806) (lf 35737953443865) (lf 35737953443865)) (lf 132505178595533) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 123709622493385) (lf 9372026984762097385646)) (node (node (lf 101716705222821) (lf 14630920282) (lf 101716705222821) (lf 101716705222821)) (lf 12953575601) (lf 9298167940976811344028) (lf 17114783935))) (node (node (node (lf 1319057) (lf 3211553) (lf 1319057) (lf 1319057)) (node (lf 101716973740197) (lf 109963645616186) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173398221003) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 3359067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184565) (lf 128657893703776) (lf 136902151184565) (lf 136902151184565)) (lf 1744981) (lf 130307900350637)) (node (node (lf 123705863938201) (lf 14362001413) (lf 123705863938201) (lf 123705863938201)) (lf 9298010295745849426076) (lf 12765570287955624935450) (lf 16174948529)) (node (node (lf 128654538801323) (lf 17046839422) (lf 128654538801323) (lf 128654538801323)) (lf 1859787) (lf 52232909938719) (lf 17114603713)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 9371954918371161194702)) (node (node (lf 116560313417877) (lf 3408183) (lf 116560313417877) (lf 116560313417877)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (lf 1695823) (lf 8121016393)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (lf 1761367) (lf 69826572574823)) (node (node (lf 98967590600869) (lf 14630469639) (lf 98967590600869) (lf 98967590600869)) (lf 106115691372703) (lf 68725718605909) (lf 2039929))) (node (node (node (lf 630829) (lf 3195149) (lf 630829) (lf 630829)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 4899528713) (lf 15101321437)) (node (node (lf 963870386419859607) (lf 3195205) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 35737953558569) (lf 119860995244116) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 6375596055) (lf 3424633) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 9076798002144061472918) (lf 132507192058031)) (node (node (lf 100067236446375) (lf 12215001142) (lf 100067236446375) (lf 100067236446375)) (lf 9371806279240076607646) (lf 121510733455517) (lf 13946306041454304903226))) (node (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 116560447045686) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 1876069)) (node (node (lf 101715094462601) (lf 3342673) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 138552827412566) (lf 106115288719541) (lf 106115288719541)) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 53330676293663) (lf 3473791) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021021) (lf 119311307448473) (lf 62129856946225)) (node (node (lf 792726454291169416) (lf 15302008932) (lf 792726454291169416) (lf 792726454291169416)) (lf 12953559217) (lf 1826911) (lf 140204310388927))) (node (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 123157785346106) (lf 99517816152213) (lf 99517816152213)) (lf 5436448837) (lf 135805726941351)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288604825) (lf 139653010145376) (lf 106115288604825) (lf 106115288604825)) (lf 186922681532436) (lf 132507057823949)) (node (node (lf 8265006124671624741008) (lf 15435874309) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244527) (lf 121510733439179) (lf 2023603)) (node (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 123710025195735) (lf 16980517089)))) (node (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 117659019165736) (lf 4228243495) (lf 4228243495)) (lf 14430052551) (lf 9371954918370892693662)) (node (node (lf 47832447000599) (lf 3522871) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (lf 5302214727) (lf 7584129097)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (node (lf 7010609527555859234970) (lf 139654620758136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 188022797295638) (lf 69826438324327)) (node (node (lf 1368103) (lf 15704342535) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 53332555767837) (lf 16711884985))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125765) (lf 15101305049)) (node (node (lf 31338296188951) (lf 3162439) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136297) (lf 128657088397396) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 130307900137643)) (node (node (lf 12819112095) (lf 3539321) (lf 12819112095) (lf 12819112095)) (lf 68723839311901) (lf 136903762043093) (lf 131407411994831)) (node (node (lf 3288670247) (lf 12886089792) (lf 3288670247) (lf 3288670247)) (lf 35738221944865) (lf 139103322218709) (lf 16980484285))) (node (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 125356540198966) (lf 12550856883) (lf 12550856883)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 119307817394325) (lf 3490133) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115288719529) (lf 126458467762266) (lf 106115288719529) (lf 106115288719529)) (lf 8855446076609906933904) (lf 68726792429613)) (node (node (lf 53330676293657) (lf 10200743941) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 136904298930329) (lf 7583965233)) (node (node (lf 1400875) (lf 15704662122) (lf 1400875) (lf 1400875)) (lf 1630405) (lf 53332690034719) (lf 17114833137))) (node (node (node (lf 46731190542357) (lf 3211559) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163571348) (lf 131953878499386) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 1108016365720846502)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084382990303170461848) (lf 136354743648356) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 119311307530389) (lf 139104127590605)) (node (node (lf 1351717) (lf 16912449541) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 122610245001371) (lf 135255098540210)) (node (node (lf 7315234853) (lf 117657945423896) (lf 7315234853) (lf 7315234853)) (lf 14295834821) (lf 123710025162959) (lf 16712081601)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 53332690051105)) (node (node (lf 84023517438318590189256710) (lf 3375425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 125357748158536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 100949364644900102929465414) (lf 6778593321)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 119311441748119) (lf 110620845065368920025317422)) (node (node (lf 30239724199971) (lf 17046683655) (lf 30239724199971) (lf 30239724199971)) (lf 140200551866527) (lf 105181121531399715726917660) (lf 1024091))) (node (node (node (lf 112161730035856) (lf 3260687) (lf 112161730035856) (lf 112161730035856)) (node (lf 106114751783085) (lf 128654940913716) (lf 106114751783085) (lf 106114751783085)) (lf 119310502109321) (lf 15101206689)) (node (node (lf 10330428900450345598984) (lf 3375433) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023605) (lf 139652204838996) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192781) (lf 1071986469458690218)) (node (node (lf 14966579355) (lf 3375485) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 123709622509721) (lf 140203773452495)) (node (node (lf 101716168335525) (lf 14228267092) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238511067168) (lf 139103053717709) (lf 8523604031))) (node (node (node (lf 270353) (lf 3522841) (lf 270353) (lf 270353)) (node (lf 1387141674337476644) (lf 136351656640566) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14698537163) (lf 1062975421309026468)) (node (node (lf 119307817394313) (lf 3424599) (lf 119307817394313) (lf 119307817394313)) (node (lf 136901614297257) (lf 138553095848026) (lf 136901614297257) (lf 136901614297257)) (lf 1745107) (lf 132507057873101)) (node (node (lf 106113677910173) (lf 12482723845) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 9150593986187843240088) (lf 16175194321)) (node (node (lf 129204361732267) (lf 16644186232) (lf 129204361732267) (lf 129204361732267)) (lf 1663175) (lf 69825498701903) (lf 17114800353))) (node (node (node (lf 83418980732527781374738436) (lf 3195179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 9076870067985174806694)) (node (node (lf 119859250970779) (lf 3514795) (lf 119859250970779) (lf 119859250970779)) (node (lf 9150449853405433495704) (lf 131956831289446) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 119311307415701) (lf 8855504637150434525356)) (node (node (lf 29140078370853) (lf 11274616839) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 990912328639266970) (lf 16712130743)) (node (node (lf 15906218155) (lf 126454038577176) (lf 15906218155) (lf 15906218155)) (lf 15369674949) (lf 140202833862815) (lf 1144052860462170304))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3162371) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15906218149) (lf 139648178307096) (lf 15906218149) (lf 15906218149)) (lf 1026937276964864197) (lf 140202699612319)) (node (node (lf 98966516727957) (lf 3506485) (lf 98966516727957) (lf 98966516727957)) (node (lf 1396146674501730326) (lf 125357211287616) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480325) (lf 8121098343)) (node (node (lf 6241361941) (lf 3457383) (lf 6241361941) (lf 6241361941)) (node (lf 103916399648939) (lf 136355146301546) (lf 103916399648939) (lf 103916399648939)) (lf 972894631594852500) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 13422362631) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 68725987057755) (lf 16577781943))) (node (node (node (lf 237585) (lf 3293449) (lf 237585) (lf 237585)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 1035945575865450695) (lf 1585320401457250336)) (node (node (lf 100066162573463) (lf 3522881) (lf 100066162573463) (lf 100066162573463)) (node (lf 31339772813353) (lf 138551887888456) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 13282196221107966115880)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 35738222026781) (lf 8191327264458147414166) (lf 132507192090799)) (node (node (lf 127005338443943) (lf 12080021521) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548574) (lf 123709890977949) (lf 876635))) (node (node (node (lf 647199) (lf 3277077) (lf 647199) (lf 647199)) (node (lf 132503030833321) (lf 102266795671606) (lf 132503030833321) (lf 132503030833321)) (lf 972888033719779464) (lf 15772475619)) (node (node (lf 119307280507029) (lf 3440975) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023593) (lf 128657222615126) (lf 66524816023593) (lf 66524816023593)) (lf 123709085573321) (lf 62129722712165)) (node (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 136904298930389) (lf 9372022478413690945710)) (node (node (lf 97318121808009) (lf 15033171985) (lf 97318121808009) (lf 97318121808009)) (lf 12953575585) (lf 9298167940976811278492) (lf 17114718431))) (node (node (node (lf 1450129) (lf 3244321) (lf 1450129) (lf 1450129)) (node (lf 101716973740181) (lf 116560715481146) (lf 101716973740181) (lf 101716973740181)) (lf 1679437) (lf 1612349146650951718)) (node (node (lf 7969822190145161576584) (lf 3391835) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973658265) (lf 131956428636256) (lf 101716973658265) (lf 101716973658265)) (lf 51132995510293) (lf 139104127639757)) (node (node (lf 123708011454617) (lf 14630469637) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 122610379350227) (lf 1085498367919390896)) (node (node (lf 128655344107691) (lf 92369177608216) (lf 128655344107691) (lf 128655344107691)) (lf 1017928978064261316) (lf 69825364418639) (lf 16980582641)))) (node (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 3288719399) (lf 105564391079976) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 8265145767599913156766)) (node (node (lf 1237015) (lf 3424567) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 136352327729216) (lf 105015642841255) (lf 105015642841255)) (lf 5436465223) (lf 8121016361)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (node (lf 105015911276699) (lf 138554572243056) (lf 105015911276699) (lf 105015911276699)) (lf 52232641372183) (lf 62129856897103)) (node (node (lf 125355869667493) (lf 15033171975) (lf 125355869667493) (lf 125355869667493)) (lf 140200686117047) (lf 51133398294557) (lf 25233924152))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436416069) (lf 15101321433)) (node (node (lf 117659959279767) (lf 3227973) (lf 117659959279767) (lf 117659959279767)) (node (lf 35737953558553) (lf 123159530176596) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 6375858207) (lf 3449251) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 9076798001593970114710) (lf 140203907735759)) (node (node (lf 126455515512999) (lf 12482723857) (lf 126455515512999) (lf 126455515512999)) (lf 1581121) (lf 139103053766861) (lf 2072701))) (node (node (node (lf 1695889) (lf 3227927) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497287824) (lf 117659958689846) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1486246156383649867) (lf 6778560549)) (node (node (lf 119307280507017) (lf 3375445) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 139652339056726) (lf 101717107974313) (lf 101717107974313)) (lf 132506252353737) (lf 68727060930637)) (node (node (lf 35736342732825) (lf 3506559) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138605) (lf 136903762026649) (lf 62129856716849)) (node (node (lf 828755251310133384) (lf 15435874321) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953559201) (lf 53332690034775) (lf 140203773386943))) (node (node (node (lf 1220629) (lf 3391779) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 125356808634426) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184553) (lf 126459138850916) (lf 136902151184553) (lf 136902151184553)) (lf 1531274456545656852) (lf 132507057823917)) (node (node (lf 8265006124671490523280) (lf 15704342533) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244511) (lf 121510733439131) (lf 1859795)) (node (node (lf 3288703013) (lf 105563317338136) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 123710025195727) (lf 16980517057)))) (node (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 15503794375) (lf 9371950412022486253726)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 117661166649416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6375989319) (lf 7584129065)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (node (lf 855787295844221098) (lf 139654889193596) (lf 855787295844221098) (lf 855787295844221098)) (lf 188022327394326) (lf 69826438291535)) (node (node (lf 56627600613411) (lf 16107044871) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 68725987057741) (lf 136905708208312))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 15101305041)) (node (node (lf 31338296188949) (lf 3211591) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279136281) (lf 131955623329876) (lf 66524279136281) (lf 66524279136281)) (lf 53331750412361) (lf 131407411962027)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 119311441764505) (lf 131407411994799)) (node (node (lf 2751766537) (lf 13422362641) (lf 2751766537) (lf 2751766537)) (lf 11806208975238779568176) (lf 123709890928797) (lf 16980353213))) (node (node (node (lf 113261375897744) (lf 3408153) (lf 113261375897744) (lf 113261375897744)) (node (lf 102266796671155) (lf 126456051843126) (lf 102266796671155) (lf 102266796671155)) (lf 14698520779) (lf 129757741859012)) (node (node (lf 101715094446217) (lf 3539285) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 128657491050586) (lf 106115288719513) (lf 106115288719513)) (lf 8855446076609772716176) (lf 110016382146554406048989228)) (node (node (lf 87045020344130017658339344) (lf 11274616837) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472861) (lf 136903761928345) (lf 13577312605488510795824)) (node (node (lf 58826892337187) (lf 16107044881) (lf 58826892337187) (lf 58826892337187)) (lf 1663173) (lf 53332690001999) (lf 17114833121))) (node (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 136351925076026) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 102265185861787) (lf 3440993) (lf 102265185861787) (lf 102265185861787)) (node (lf 9150449853405433594024) (lf 138553766936676) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 121510330785941) (lf 139104127590573)) (node (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 999920078253867210) (lf 17114800375)) (node (node (lf 11879686315) (lf 119856968712216) (lf 11879686315) (lf 11879686315)) (lf 15369576645) (lf 140202833862871) (lf 16711950529)))) (node (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 14430101703) (lf 53332689952801)) (node (node (lf 100615985504407) (lf 3408193) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 126457259802696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14027448523) (lf 8121098313)) (node (node (lf 8117414157133615939732) (lf 3457393) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 122610110881991) (lf 110621361578709332567638062)) (node (node (lf 56628540137507) (lf 10200743953) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 105181121517887267174711324) (lf 1024059))) (node (node (node (lf 253969) (lf 3293455) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013001) (lf 8302034753247350751392)) (node (node (lf 10330428900450345582600) (lf 3408201) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638497305) (lf 119861129461846) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3391869) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 136903762043081) (lf 140203773452463)) (node (node (lf 92919941079177) (lf 14362001425) (lf 92919941079177) (lf 92919941079177)) (lf 11806208974138999439392) (lf 139103053717661) (lf 1720444884026638398))) (node (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 1387141674337476628) (lf 138550679928886) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15772278987) (lf 129757741613220)) (node (node (lf 6789122479188201341064) (lf 3473751) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 139652607492186) (lf 136901614297241) (lf 136901614297241)) (lf 14698602707) (lf 132507057873069)) (node (node (lf 106113677910169) (lf 12885426181) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697964) (lf 9150593986187843141784) (lf 16175194289)) (node (node (lf 129205167038635) (lf 16912449553) (lf 129205167038635) (lf 129205167038635)) (lf 1728711) (lf 69825498701855) (lf 17114800321))) (node (node (node (lf 99516339658901) (lf 3309873) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 7584145509)) (node (node (lf 1286173) (lf 3539297) (lf 1286173) (lf 1286173)) (node (lf 9150449853405299277976) (lf 136354877866086) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 999919527894007962) (lf 17114783975)) (node (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 122610245099727) (lf 1144052860462039232))))) (node (node (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 98967321215016) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 140202699579599)) (node (node (lf 116558702772373) (lf 3522869) (lf 116558702772373) (lf 116558702772373)) (node (lf 11437260579666835849238) (lf 126456722931776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 7584145481)) (node (node (lf 6241624093) (lf 3211625) (lf 6241624093) (lf 6241624093)) (node (lf 103916399648923) (lf 138554169589866) (lf 103916399648923) (lf 103916399648923)) (lf 990909030104334484) (lf 69826572574827)) (node (node (lf 125906229469349) (lf 14227767303) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 53332555816989) (lf 16577650871))) (node (node (node (lf 368657) (lf 3326217) (lf 368657) (lf 368657)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 1585320401323032608)) (node (node (lf 117658348617879) (lf 3547567) (lf 117658348617879) (lf 117658348617879)) (node (lf 31339772813337) (lf 139651399532616) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 13282196226605524254760)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (lf 68723839311931) (lf 9076798002144061571222) (lf 140203907735783)) (node (node (lf 127005875314855) (lf 12080783412) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751483038) (lf 121510733455565) (lf 876603))) (node (node (node (lf 9961593105864873607174) (lf 3326229) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 132504104607913) (lf 105565330604086) (lf 132504104607913) (lf 132504104607913)) (lf 972891882211819656) (lf 1892579)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023577) (lf 131955757547606) (lf 66524816023577) (lf 66524816023577)) (lf 132505178595529) (lf 68727060930667)) (node (node (lf 35736342749209) (lf 3408255) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021045) (lf 123709622493337) (lf 1974385)) (node (node (lf 6789194545579406164104) (lf 15033573472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12953559225) (lf 9298154428528259072156) (lf 17114718399))) (node (node (node (lf 1712273) (lf 3277089) (lf 1712273) (lf 1712273)) (node (lf 103915996995749) (lf 117660227125306) (lf 103915996995749) (lf 103915996995749)) (lf 5436448843) (lf 131407143526599)) (node (node (lf 7969822190145161560200) (lf 3178845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (lf 186923151433796) (lf 139104127639725)) (node (node (lf 8264866511433774596240) (lf 15033171973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 122610379350219) (lf 2023651)) (node (node (lf 128655344124075) (lf 98966247473176) (lf 128655344124075) (lf 128655344124075)) (lf 1613893) (lf 69825364418591) (lf 16980582625)))) (node (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 109962437656616) (lf 4228259887) (lf 4228259887)) (lf 12027736546106405347334) (lf 9371954918371161194654)) (node (node (lf 30238650343447) (lf 3473719) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (lf 6376005711) (lf 6912811049)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (lf 188022797295686) (lf 62129856897071)) (node (node (lf 125356406538405) (lf 15301640199) (lf 125356406538405) (lf 125356406538405)) (lf 140200686117039) (lf 53332555767885) (lf 16712130777))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 12101424440460528091144) (lf 15101321425)) (node (node (lf 1253401) (lf 3293509) (lf 1253401) (lf 1253401)) (node (lf 66524816023607) (lf 125358553464916) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 10805829787) (lf 3473785) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 123709622509781) (lf 140203907735727)) (node (node (lf 126456052433063) (lf 12483436602) (lf 126456052433063) (lf 126456052433063)) (lf 35738356260897) (lf 139103053766813) (lf 1711436585126035516))) (node (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 119858981978166) (lf 12282405043) (lf 12282405043)) (lf 13893214411) (lf 1603340847750348836)) (node (node (lf 119309428007063) (lf 3391829) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 123159932829786) (lf 101717107974297) (lf 101717107974297)) (lf 8265082710607389065360) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 3539327) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 136904298930377) (lf 7584194641)) (node (node (lf 828759099802173576) (lf 15436226662) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953460897) (lf 53332690034767) (lf 1148553160883421374))) (node (node (node (lf 46732801122323) (lf 3457315) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 135805189808295)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184537) (lf 128658162139236) (lf 136902151184537) (lf 136902151184537)) (lf 1531274456545656852) (lf 139104396091597)) (node (node (lf 2617548835) (lf 16107044869) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 121510733373595) (lf 1859763)) (node (node (lf 4094042157) (lf 109961363914776) (lf 4094042157) (lf 4094042157)) (lf 11953940561512800755716) (lf 140202833862875) (lf 16980385985)))) (node (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 123156577386536) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 1843297)) (node (node (lf 47832447049751) (lf 3277117) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 119860189937736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449731143) (lf 8121000009)) (node (node (lf 12684861589) (lf 3342703) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 1540282755446259734) (lf 69826438291503)) (node (node (lf 30239724216359) (lf 16643981319) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 68725987057693) (lf 1040509))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 91882494582086001678942224) (lf 125356405981236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614601) (lf 15101272273)) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542185) (lf 136353669906516) (lf 35737953542185) (lf 35737953542185)) (lf 62128917192783) (lf 129207851638955)) (node (node (lf 10671579287) (lf 3195259) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 123709622509769) (lf 140203773485263)) (node (node (lf 89462576903014139050622984) (lf 13422960712) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568160) (lf 139103322218701) (lf 139104060407996))) (node (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 128655075131446) (lf 1482805) (lf 1482805)) (lf 15772262603) (lf 129757741858980)) (node (node (lf 119307280490633) (lf 3359063) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184567) (lf 131956025983066) (lf 136902151184567) (lf 136902151184567)) (lf 14430150867) (lf 132507057873125)) (node (node (lf 87046200935750735069642768) (lf 12080021509) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 9150593986187843240136) (lf 16175194349)) (node (node (lf 10994736881380318609451) (lf 16107315312) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1728709) (lf 69825498701911) (lf 17114833089))) (node (node (node (lf 46732801187861) (lf 3424553) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 138550948364346) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 1108012517094375590)) (node (node (lf 119857371906203) (lf 3473761) (lf 119857371906203) (lf 119857371906203)) (node (lf 9150449853405433594008) (lf 139653278580836) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 121510599237829) (lf 9298240007368016167116)) (node (node (lf 29140078338083) (lf 1187847) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956079) (lf 999920078253867162) (lf 16712130791)) (node (node (lf 11611234469) (lf 123155503644696) (lf 11611234469) (lf 11611234469)) (lf 14295867589) (lf 123710025162911) (lf 16175079617)))) (node (node (node (node (lf 92369178460297) (lf 3178761) (lf 92369178460297) (lf 92369178460297)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 15503843527) (lf 53332555735073)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 128656283091016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14027448519) (lf 8121098281)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 122610110881943) (lf 132507192090855)) (node (node (lf 56628540203047) (lf 10201735192) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 123709890978005) (lf 1040491))) (node (node (node (lf 385041) (lf 3326223) (lf 385041) (lf 385041)) (node (lf 106114751783081) (lf 136351522422836) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819716) (lf 15504023779)) (node (node (lf 88520954929301) (lf 3457353) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279119913) (lf 123159664394326) (lf 66524279119913) (lf 66524279119913)) (lf 101553901283135817486237712) (lf 1062978719843958954)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 119311441666201) (lf 8855513644349823500462)) (node (node (lf 97318121824393) (lf 14362484822) (lf 97318121824393) (lf 97318121824393)) (lf 12953575613) (lf 9298167940976811344076) (lf 17114783983))) (node (node (node (lf 663569) (lf 3277083) (lf 663569) (lf 663569)) (node (lf 1387139475112755220) (lf 139650191573046) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129207314800843) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288703145) (lf 125359358771296) (lf 106115288703145) (lf 106115288703145)) (lf 1761491) (lf 139104127639781)) (node (node (lf 123705863954585) (lf 13422362629) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697948) (lf 9150593986187708924056) (lf 16175177937)) (node (node (lf 129205167055019) (lf 16912621692) (lf 129205167055019) (lf 129205167055019)) (lf 1859783) (lf 52232909938767) (lf 17114734817))) (node (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437260579666835849238) (lf 117660629778496) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832771277) (lf 8121016421)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 990910679573217476) (lf 9298226494919463764140)) (node (node (lf 55528894341157) (lf 12214255623) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 1810525) (lf 17114783959)) (node (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 140202699612375) (lf 1144052859925168320))))) (node (node (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 8707709976289488486564) (lf 100066832859176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 116560313385109) (lf 3359031) (lf 116560313385109) (lf 116560313385109)) (node (lf 1396149973036613654) (lf 128655746220096) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 8707854109071898132676) (lf 7584145449)) (node (node (lf 10805813403) (lf 3309929) (lf 10805813403) (lf 10805813403)) (node (lf 103916399583387) (lf 139653681234026) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573102740) (lf 62129856929871)) (node (node (lf 125906229502117) (lf 14362001415) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 51133398294605) (lf 9372063017957162926262))) (node (node (node (lf 630801) (lf 3178765) (lf 630801) (lf 630801)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 117659959230615) (lf 3178821) (lf 117659959230615) (lf 117659959230615)) (node (lf 66524279136309) (lf 117661971955796) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 1925227)) (node (node (lf 4228112407) (lf 3408249) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 9076770979996205891734) (lf 132507192058063)) (node (node (lf 127005875364007) (lf 12214255633) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 139103053766869) (lf 745531))) (node (node (node (lf 1302673) (lf 3162391) (lf 1302673) (lf 1302673)) (node (lf 8855234388183685070992) (lf 109963377180726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 972891882211803272) (lf 1925347)) (node (node (lf 119307817394327) (lf 3211601) (lf 119307817394327) (lf 119307817394327)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (lf 123709085556937) (lf 68726792478821)) (node (node (lf 53328528793625) (lf 3441023) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 136903762026697) (lf 7584211053)) (node (node (lf 828759099802173604) (lf 15301640209) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115557105825) (lf 9298167940976408625308) (lf 17114587327))) (node (node (node (lf 1543675923) (lf 3293473) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 119859250413626) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 131407143526567)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136901614280857) (lf 138553498501216) (lf 136901614280857) (lf 136901614280857)) (lf 186923151433748) (lf 139104396091621)) (node (node (lf 8265006124671624773776) (lf 15301640197) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244535) (lf 122610379350171) (lf 2023635)) (node (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 105785658228184424664121374) (lf 16980582593)))) (node (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 116559507521576) (lf 7449485359) (lf 7449485359)) (lf 13893181639) (lf 9371954918371161129118)) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 139650862661696) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 8121098341)) (node (node (lf 10805813397) (lf 3211631) (lf 10805813397) (lf 10805813397)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (lf 1540282755446259734) (lf 69826572574799)) (node (node (lf 125356406571173) (lf 15435874311) (lf 125356406571173) (lf 125356406571173)) (lf 140200686117023) (lf 68725987057749) (lf 16712130745))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 62126769446959) (lf 117659824472116) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614661) (lf 15101321377)) (node (node (lf 18143619768341) (lf 3342661) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772715033) (lf 126458065109076) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 10805829783) (lf 3506553) (lf 10805829783) (lf 10805829783)) (lf 68723839311917) (lf 119311441764553) (lf 140203773485287)) (node (node (lf 1384489) (lf 12885426193) (lf 1384489) (lf 1384489)) (lf 35738356162593) (lf 123709890928845) (lf 16980484317))) (node (node (node (lf 1695903) (lf 3326231) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 123157516910646) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 88520954912905) (lf 3424597) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (lf 8855446076609906966672) (lf 68726792429645)) (node (node (lf 53330676293661) (lf 1187845) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 123709622395033) (lf 7584194609)) (node (node (lf 828759099802157192) (lf 15704342545) (lf 828759099802157192) (lf 828759099802157192)) (lf 7121298999747529801888) (lf 69825498701915) (lf 17114833145))) (node (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571364) (lf 128655343566906) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 1108016365720846534)) (node (node (lf 120409073885339) (lf 3375457) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614182553) (lf 131956697071716) (lf 136901614182553) (lf 136901614182553)) (lf 119311307530437) (lf 139104396091565)) (node (node (lf 1306066984232058915) (lf 16643981317) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356211759) (lf 122610245066907) (lf 1728691)) (node (node (lf 4094009381) (lf 116558433779736) (lf 4094009381) (lf 4094009381)) (lf 13758963909) (lf 123710025195679) (lf 16712081633)))) (node (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 53332690051153)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449862223) (lf 8120999977)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 1540282755446259734) (lf 110621361578709332567834670)) (node (node (lf 56628540153895) (lf 16912449543) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 68725718556749) (lf 1024107))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 97318524526761) (lf 126455917625396) (lf 97318524526761) (lf 97318524526761)) (lf 119310502125705) (lf 15101272225)) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 138552693194836) (lf 35737953542169) (lf 35737953542169)) (lf 53331750395977) (lf 1071986469458690250)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 136904298930391) (lf 140203773485231)) (node (node (lf 97318121824421) (lf 14227767313) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779502624) (lf 139103322218653) (lf 2089087))) (node (node (node (lf 139273) (lf 3490073) (lf 139273) (lf 139273)) (node (lf 33538661720085) (lf 131953610063926) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 125909249589412)) (node (node (lf 119309428007061) (lf 3408215) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 136354072559706) (lf 101717107875993) (lf 101717107875993)) (lf 14698586323) (lf 139104396091627)) (node (node (lf 88521357631641) (lf 12214255621) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 8265118743802991411352) (lf 132507192107217)) (node (node (lf 102816082665643) (lf 16643981329) (lf 102816082665643) (lf 102816082665643)) (lf 1859781) (lf 53332690001951) (lf 17114800369))) (node (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163456660) (lf 139650460008506) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 1108016365720617126)) (node (node (lf 119859250954395) (lf 3490145) (lf 119859250954395) (lf 119859250954395)) (node (lf 9150418326558640242840) (lf 128658296356966) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 121510599237781) (lf 9298240007368016167084)) (node (node (lf 55528894275619) (lf 10200743943) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 999920078253801626) (lf 16712130775)) (node (node (lf 12684992683) (lf 125354526933016) (lf 12684992683) (lf 12684992683)) (lf 15369609413) (lf 140202833862863) (lf 1144052860462170336)))) (node (node (node (node (lf 109961364504713) (lf 3211529) (lf 109961364504713) (lf 109961364504713)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 15503909063) (lf 1585320401457348688)) (node (node (lf 118209782161559) (lf 3473729) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 7583899689)) (node (node (lf 2214846487) (lf 3506545) (lf 2214846487) (lf 2214846487)) (lf 35738222026805) (lf 122609976533143) (lf 140203907735787)) (node (node (lf 88859811084653856798556166) (lf 11274616849) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 123709890977997) (lf 1040475))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 132503030849705) (lf 138550545711156) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 15772459235)) (node (node (lf 84122774184073) (lf 3162443) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (lf 114912858317001) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 136903762043033) (lf 9372026984762365821102)) (node (node (lf 101716168335497) (lf 14630469649) (lf 101716168335497) (lf 101716168335497)) (lf 12953575609) (lf 8265136760400524181660) (lf 17114783967))) (node (node (node (lf 1187977) (lf 3178785) (lf 1187977) (lf 1187977)) (node (lf 11363464596172608667668) (lf 105565599039546) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15772377291) (lf 6912794663)) (node (node (lf 7969822190145161576596) (lf 3539287) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288703129) (lf 126458870415456) (lf 106115288703129) (lf 106115288703129)) (lf 1794259) (lf 130307900350669)) (node (node (lf 106113677893785) (lf 14227767301) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 1794139) (lf 16175177905)) (node (node (lf 102266259734699) (lf 17046683665) (lf 102266259734699) (lf 102266259734699)) (lf 1728715) (lf 69825364451415) (lf 17114734785))) (node (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 1396149973103861798) (lf 119859653066816) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906513101) (lf 6913040457)) (node (node (lf 6241394717) (lf 3359079) (lf 6241394717) (lf 6241394717)) (node (lf 11584834534455803985946) (lf 139653412798566) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8117540287063797563540) (lf 9298240007367613317292)) (node (node (lf 88255274378863047984037892) (lf 12482723847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 53332555817045) (lf 17114783927)) (node (node (lf 15906250925) (lf 136349643374616) (lf 15906250925) (lf 15906250925)) (lf 125908377215173) (lf 122610245099679) (lf 1144050660901912768))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c2bd81d103ea11241e986a90cb21b0c56e4b3b86062b843d18acd0f2e2b9c3ce8ae90f9e2b943e88ae30d6a271407880530e762e0235ac4510ede1db43b4830315c21e8c566879715ce169c555857d0f3a2ba430084590af60c2c3e684ab16760f8c2b4c3e509c911461818ae10f2e2b9c3d18acd0b5627142d68039068e1e745748451062a15ac3e787d115ca2b8c5b08ae315ca1dec5c044518ad20c0c570879715ce1e8c56685ab138a16b401c83470f3a2ba41cb8b7b0d6a0c642b587c10f2e2b9c3ce845115d12e0e49e892696ff0254598c093168d240e48e89028d6b0c3426f857a8ad30c0c570879715ce1e8c56685ab138a16b401c83470f3a2ba42b4856d170a11463b887cf0fa22b945988ae2860711445c38ae706061ac435a8b7e96c709640b886588d6b2d8c574845106062e2c5c38ae716762aac5c18add0d6a1ac45cac57d172713945c8c3e50ca52e3e3be83990c0e1f325c5cb8715ce0c0c22881db138a2e2c23b85bb00712e2e5c38ae708a20c0c3588b7f96fe1ed25b1c3030f3e2d8a5c4c06b04b92e0e5c38ae70f9e1f445c18ae2970f0c0c3cc8b6388be2b3259dc8cd1022249c59d8b62970b1da43e0831496fb0c5409f857496ef0e0c18a4b7381220a025b8c3e909c92d960cb827e906b14442738309970a2352181c30309be2b343cc8ae70ed60c2435b86d715c61b7456e8b7d17050c2618184df16e10c0e22881dd03b62714184830315d21e543cf8ae7159a03c407780530c8e2d5c01c86b70b5612b42b94303861211440ee81db138a0c0c5738799159a03c40778b7b106a191c01c85730f7b121435b430388a20c2418783030f7a1ed45c686dd0dae2dda3dec45106120c3c5b286b30f7a1dc25b2c9c5021a2d5c5c3430988a20c0c5b2857b159a1e7c574879915ce0c243d78b7316ca15ec566879f15d21e645738b878d6e190c3e88b8696e72d942bd8b71959a1e7c574879917122b9a184c309062a1da43da86ad0f990c2618487c10f6a1abc3b84b6588a2076c0ee8b71159a1e6457383030f3e2ba45b987c30d6e1b5c57186dd16ca2b725c1c68f15c92dce3b687c706292dc64e2857916f62ba43ca8ae716e216b401c430388a207744e2830716e62ba41818ae70f322b3426f857b16f7180c300805286072dcc5748451060627145c18b8b0fa22b8c5bd8b8d8ef6190c3b84b8b8ed61adc5c4c71f0e5e2e1e5718b7b96f62b7a5c2c81b11952dee3e7868315c92da6001817d16d12dce228830703b627143ca879f15ce2b341a4803916e316ac5b7c4df0af111464e28b6f16e21dac3b6831908a22dcc57487950f3e2b9c5668349068e15e45bac5ab00712dce2288b6f16e21db418c831b0ed627141cc8397106a014c35d8b8315ce1e6456686010af511465b78b710eda0c6418d89c516e62ba41cc839700a6114422e8b7496e32dbc4e28b7115d22e1441a86bf170e2dec18b4b87938a2dc45748b85106a2dfc35f4b8596e22ba45b789c507320c5c18d876f16fe1af45c18ae70f322b34301857a97070d245ab4b7f938a117c22a8b75959a1e645738349068e00e25b8cb6f138a1e543cf8ae7159a117c5b84b738f2a2b9c1a48b7496e31af45ab83490b5a0c643b7857896df27145b8810b16de03c43238b79106a2ba43ca8b7515ce2d5c5b94b798d721afc102847900712dbe5b8810b138a2b345bc879916dd2dc63238b71170603d40868acd0f322b9c5bf8ae50f6a1b5c36e8b5915c52e0e566879915ce1e7c5748b7f15ca191c4e280eb16ae1ae438f872f15c62e063418ade96ff191c5be8b71938a03c40778b6d08be2d5c35f8ae70f2a2dc25becacd0f3e1e6457487cf15cd2dee4e2845f08b62b34029879f072e2ba25bccacd0f322b9c5b989c502160d1c22a803896ef1f3c58b4b75938a1e543cf8ae7159a0d1c22b803896e7191c35e4b7195d220d639b873500a520a641a8809805620244144b6f96ae2b9a401c80300052db6323845f0d792dae0018b698056200c499882696cf250c4434b5b8f3a2ba407889c516b6014c30084590ae52d7e5af883296b71e7457480ef138a0e5c5ad84790ae200e40fc86f30dde0c4c3b487cd0f9e1cec58b4b5b8f3a2ba41cb80ef138a15cc2e485fd157a2d9c189876d0faa1f443e78a8115c62b9459a8925103623542868b5b080a00e424183e296cf27140eb80390de21bb456e8ae316cb1a3c5b1c7cf15c92d86598877096bf24cc4624b5d880a14325adc6f316b31a3c56e4b578dca1b8c01c4b5588ba18042b94b53849e0ce418a4b518eda1da459b4b4f883214825a6c3e9152d2d2e2078b4988b20f8a5a3c19b033a2d160018045100e24dc41a4b43906a01125a0c813127d2cfe1eb83d30d6d2cf63c58683055a2a2259dc7d50fa61f445718b3515012ce604f8526966f069433a4b358f160a7c15682c3058a0ae45278a1513ea28cc341868f0d362b7c56e8a97034a061400d81ca966701fc2814b318d061a3c56f863d15b92cbe3418a88965b0ab43c54b2b8d06294a594c1850cad2c9e51b868314752c7658e8b1a963f0ae45224b1d963a2c7c0c28b25948a2c8e1618a0696432abc3418ab2963f2c7415882ad030a282a58ec29f04de2c6e58c8a450572289258cc2a7055a28a258bcb1515e22bec33d8b08962b2c54575868315dd2c5633e868f15f1) (q (ReplayFast.packedGroup 6 0x1e2c36e833f124e1ed440885a717512e763c589611786256c0058009000e249c408887f119a0974274895512be135463b8973173a25a45f78ba0973b1a2c33e895312ce0b740c28bb7173931de3d0879d12b225ac63ac24f18752f0e0058009000e2f0c3c0877d12d225cc33e87a10f2a1e7c3ce896712b225c44b1896b0f161b74493881110fe233412e84e912aa257c1a28c738b4e1ed25e1c78b0016001c0028927125e204440b88cd10ae13a405d895f02a22f0c4b24c71865a25c2637c009000e2f72636c18518d718fc633c6d50ca92fbe34d8c6717dd31a611e83ce98cf106434d895c976f093c19c826e91db0b7412283ce907b23b4407c045101e20f2058c08b016202444ab8009000e00145d8895b18ce255415b825d10fe20444298bb70175319e3bc8877049a306c4b887cf12e61e7c3ce896312d6318e26f8c3a8e971eec1dc874b0c452f4625d862297031db435c40b1811625845c080b117022f444ab87771762318c4ad85370a6214ec15b896512be25744aa8c67049a25cc3ce84dd12d630ee3238770976b136c61d4b819762256c5da87770016001c00281510176214c42a88111026233447984e912be13542988b810a4e1724310857d07a213f2633c00b000e1f3c3eb897112da163c25d8c45988a13b2632c8cd127a23c2631c29f18c31ddc3c94c5f859e1e4a62ec6e90071316e36a876290eb24ac43a4bd185562f4262cc5d90f75315e1ff8652986f1bb461b4c558efe0e2c5fa4b4196822202629cbff12bd31461bf8c14989f06943384c4d84a20e5418a4c4b883219ba624cc3d10a5311e1128052988b233c3128c43902623ca620cc3d113530fe42b8817125e1e2a61ec93d10fd30ee2f48524987324f447e4c378dde00e261ac78b186702ec4978c3191f2215a617c7110cc530b61fd84fc9857221c4a188989853204c4944c27925224ac44e4c25827e0e9a42dc93710b5308e611838b06fe25cc3d089589847308c4b8879b0f2a256460e8972984730844ac87a10faa25ca610c251067e0c5260fc45f0af13076128877f052e0f1418a4c1b8f361e544ac839512e530661a28314982f0b6460ac251052d304e1368658982310240d28968981f13a44af48778ef209341678296902b205443b4c0d8bf611742bd4c0b870a2e764ac879b173930263e98970980f0fd427e4c058de600e25f9c77d17e5300e49e893a980314c43c94bff8016001c2744bfd89aa149a5fdc009000e097413f8bf996ce21f25fbc38516a52fd612682c9052d2fce26a852d0be614925f8c5ff0a552fbe5d1895c97db09fc5f4cbe9110d2f8e26b8be297d72f6c12c4be990362f9e492878a97cb117c2bd4be38b3a15d2442c81911092f8612281cc97b32f644664bdf92aa2f7612e8bdb90fe2f6640889270f152f5e1a88038977f2efc3c54bd5924e24f443f825c97a7205c4684bd192b62ec63ed87e717612f3e12e8bcd91a22f2e47c8882979324f44664bc785ca1e4a5e2c7a112e52f0e26a852d0a4a17cc2f489730f3e258a5e0c185038d2efe4928bbd928625025ddc8ff12492ee62fe852a976f05445dac96517671f643f28bb192e61e544b84baf8012001c12e4bad88322e8a5d5c3ff088d2ea64af88cd09d12e9e46c892b128d2e9620c8674916b248c45a4ba389aa14bc2934ba18fbe25b25c1cb8310fd2e7e1268779059e0a625cec7d512e12e6e3c084190a7619d43b5852691ff250c47f4b998ed21d9c280850304e20464240803897031354298852496c3195c32a84830dd600e22b7c4ab0add2d6e39d84ab00a52cd638e86be92131dd43b846b5928624222b7c22900a5114623c81f900710c0e1818ae10f461e5c5668ae708a21ad42b78b5b06062b843d184df159915be1818ae10ade11443d18b9715991ad62b786b508a20c0c570879d15d21e5c57387a3159a27141a4834700722cd42ba85770ece113c5c087cc966b0c0c570879715ce0d244e28347007215bc35a84510f3a2ba43d18acd06021f343b38b3a8adf2cd42b78305173115be1818ae10f2e2b9c3d18acd166a15bc3ce8ae90f9e1f443df8ae516c22b8a5ccc30315c21e8c5668b350ade11443cb8ae716b72d6c3da4b3586062b843d18acd09be0c0c570879715ce27143d18acd08a215e459a87b506920d1c2298038966b11241818ae10f2e2b9c3ce8ae90fa22b8c3df87cf0faa2a043d18acd15ca2cd4492881b121227145bd83970d6a1b043d88317062a074410f876d07b21aa433c870315bd1ad61818ae10f3a2ba43e1830315c21e7457487c508a20c0c57087a3159a1ad42538b8b89be15ca5c3c76f060a15d235ac30315c21e5c57386b5170e27141a48b8b00712e5e26f857497170c0c57087a3159a137c1818ae10f462b342288b3b88a615ca35ac30315c21e8c56689c50d6a0c4c18a822316752e1e1818ae10f2e2b9c3d18acd138a0d1c35a8313062a075c59dc0f100a51ad6228830315c21e5c57387a3159a1dbc3da8b5b0ae911461818ae10f3a2ba43cb8ae70f462b344e285ab0b5a00e41a384510ed21ad45c08b8716761f325c3cb7b0ace2e160eb831697030e641cb805296770c0c57087a3159a1e5c57384510f3a2ba43b787cf15ca0944527824f14661f5454082a10f16249440d89090fa22b8c3d7876d0b5627142d68039068e1c043e287c31676) (ReplayFast.packedGroup 6 0x271430885c70faa26c4621899d01c6037414f806b17a72f4c3c54c43858a05443c58621188624a2685c04b008e00c401686290c221f3c2e34ba99752139a41ac9b90b9215f40258047006200b431486110b8e339c4de808b00ca018402f88350a2201ac46a8d0910362694465892500e613944b2899d07ca26c407282e91a15343e35089a09a1b019402f84469a172684350844713693426030805f008e029405582cd01c9341e3e985be9a0b2e744924d03808e00b407a4d018122144267fc81b011623542884cf999f2096a67ec06300be0b646444cfb8fae275267ccb9d10f933de3e789dc9997332c3b14cf5860a03ca679c9d1193e1f3c64e4cf1863a1ed2675cceb193933be0a3862299db1e5c4e84c9980c6017c14f82b3193133ae67187cf13b233a63e88c9099cf1f3c4ec4ce580ca017c34c8c0c99c7327c4e84cc382a22f425dcc7d113c1228e3be8bb8903320644514cb593a205c465a8ce3134205ec4d28cc3049e09bc1a28c9a996b32d43c889d899c7018c02f81ce99c30b3c126826e99bf32944f04cdd8122336e1b3828099b3018402f804700fe09cc06d824d015532d665a8cd78d2e268266ac6c10f69334e34a89b499a301ac2744ccf910e250c4284ccd8fc62752665c7e30df9330e3d289ac996b05c4031805f196a27643c881ce996b32d44e689d10c921a3c66189d499931fac4ee406f829601bc05a4807926e201a663c151077533160a7882990520112661cc9f198301940318031005e1c943e886fd0ec532fe0f781eb077532f60488282996b32d433d89d49977018c02f80490392073c16c81ac99730dc404a8280996b27443ce8cb4996f05241b883b8996b27843e88c9a99670b940e74cb180de096a657c99d195b01cc2744cab863e0ed2654c2b9063e0962653c79d13a132963e889d4994715fc2724827904e00aa650c7d5193f1e744f04c9d93a2326e3cb89dc993307340d289a8992f01cc2734805857e1e2a401c80510053256204850c992718c42e34bd397a624ba648c68f13a92f4e5e984e6991f01cc12d4c0d888226d245fc4db18190d7649988be86b70d74019835a991b135c2ba4c8b85a232260d281cc97af0d4c5eb4c8788fe11ec3294c8585a20a524adc42112b5320e3c084dd083e3204337852b0e521c9c05080529903107c63fc66f18fb19d439481a89837306c63e8a0d0d262a6263ec69f0d22285a63dc725139931e6552869915e9306e60d8aee98ef18f432b4c71959614c455c4c1b953e1a6450e4c1198222a6c34c8a18982319fc3408a0c981f136c2bd85730b5a03ca5bac5ad16e93026174816301c52ff61a7827097f7105c3374bb38a662ff25ccc3f30cad259615c878a92c309040e7495d8eaa19ba45ec91d1179256e393866e91fb172c3104873880a19e242bc19104fd205e5e4892684f709ec14f896f016225444a78bb112b6205c3b487790ee6255c4b982a105521e843ca879f0f3a25544a9895912e2258c4b5834504e209bc03d818116ae00e42d587b4902f022c4b7827b053e2ec44ad881712aa0a844ab82b512a62ecc4b280b112a2306c4b087930aa621cc604895d12e6232c3d085d51036256446a82510a1a304414c481784f60a7c42b427b92de02c44a8800b0012001c5d8895b1766259413d87790eee1dd43b9878d0f1e255c4b0896912e61e541b985d512e21f8c4b687090f76250440d887d119609744aa88fd181d09ee4b780b112a2002c004800704f6215c4aa825d1106205c46887930a96303a42bc96f1762256c05889510116002c00387930a96154c2a8853f12be25744b2896109d2232c40d88d5128221cc4b988570f3a17544b5850d0f761014204870112d222ee321866e90e7002c00380b112a225bc2a5895f09d2233440888bb0a7e25842a889650aa6257400287cf0fae25c44b68b990976142c216427b92de2ec44ad80b112a2002400382e705b60bbc4aa895712a6097443e887f103620444a08873113609ec4b987950f3a0dcc4b8896b17f61f8c3f28191032e25b44b289690c8619d433887010d3e1eec4ae85d508322582629cbc909d9308e40d88d50a19306e0588951181714fc3c94c098a96314a5f7c6c10ea509ee00480050fae25b411981b504f61f3c63883b297bf2e9c2864bc3925623625d4c3090a192e764a188d49733152c2a9895f12ba2ffc2c784bb119e310c30f48fd8ed2253c03f8b9904e20804139485786ca0dcc43b89568163022c4a780ad016225bc5ce809112ae215c14f82bf058a25544ad824d18aa25cc61187a10f2a1e7c3ce895912e2258c4b5834501de09c45ab8c730109215e5ce809112ae02c44b7808b0012001c5ef878b11fa25cc3bf80ad000e0014493892f1786204440b895b119a215c5ff80bb12be05444b28ba91836302247ec009000e1e843ca879f0f3a25644b8896312d62f7c0058009068a1e2c4938811119a23f45ff895f0b4e1ed436086dd0c9a259a5eac5b90f692f160c2865497870e2c5fa89550012001c5ea4ba9849a253c14b82cb12a6007434e86a10d2e25b44ae89670a82132c5d54ba18c7e1dc25cec0b112de022c4b08b9d053e0afc15982c512aa255c4ad878518a22fd44ac8c0b17892e764b0808b016225bc5e1895b173a002c00387810efa25a44b9867d0f421e543cf879d12ce25644b8896312d6))) (q (q (ReplayFast.packedGroup 6 0x1f34313c7710096012432286269037206c4d487b3067226c44ee831d13b22004156857d00ca018c41a878b124e204449d87ad0d821d8a40dc02d00621ecc2e385c309ae0ce44ee83610efe1f343b8881b100220d638f8cec90371dfc02580490fae0b3c14a86670c4f191c39e4361808e20d458a8d3f06c2276440d89a90c4e34b43e380a510ed189e40d89a90c4e34fc6a98031005e00b41b188d5135a31342b386290b8523566a9879b13b9206e313883506c2276466c89d51aa634fc58a89bd0b9215f402580470c521f1c3e189c50c1615942b389b11272344c477881b11aa34b4680899c9a5b018402f82e70a963512689c06100be187c31084bb02a226d44ce854705ce351249cc9b113ba0194030805f005e00b44d28363065a0a846ac8939127624fc40d88111026235447888810c3e188412d84bb02a201ac4da899d0a8e111406e840501161452684c1511a0221fe6aa86208c4f34fc1b087db13b10d8669f8b15008e189c4d8836110fe34244d480a518a9342658a89bd19b2275431389b110fe26746848925103623542e48d009a13018c02f878b05660b1c6894c1d9a12268243fc3610c4e26c466c89d5106a018402f807f05be03942a48d5086c318a431389b11a7e15f46a989a51aba249c4088c1d1252204c479887f124a206c46a8b15137a33644ea85c90096011c4e2860b0d3618842b389b506c226a458a89bd106a1724032806100be14442868d01011610144ce85491a5a03721b0c9dd134a1e6c4d6836105a62674626831d0a22357e057825a86c30e2c0318061005e00b41b083ce983b26946ae89251036235431389b11aa62c544de8d3f0b92018c030804b008e00bc016829f054e26a431487c70c160f3c2b3836186c2355c60e4d5d8c4e26c466c89d500c6017c3c582a7057a344e4d489a10d06342664589cc8c4f357449d8811124e189c4b289a48c4f357449d8811124e2c5466c89d51a7e20d42e4857d0c4e17b44e2869b18861e2c4da899d0a923422313cd5d127620444938d53162a20d4018802d0b86189c3c58d09858a344c4ce807f1a11357669f857d1aa627743cd89ad19b2275441a85c900c2017c0178799138217b426b89c50d36310c4da899d0a9235743d6831d065a269403f824f01ca140c13a82e307fe062a6aec54900ca017c3648bab139133666a989dd1a7e2c5441a857d00960124023802f0c521efc3e387c30fae1f7c30589d91362135c2b2856719b226a4156878b124e204449d8d5d0f3626b4127831b0ee2191c0f04d5d93ba26c4017802d134a0d8c1968d598f5a1e5c3cd86c113a226b435b876d062933662e48d531a7e1f5c4ec87df136215f431489c5162a310c4ce80470096182c2b3883509ae1f0c3e387bf19b22774017802d059a357266cc9dd136226f4621899d005e00b466c8925103623546ac8d5d86c631346adc79b1359356612682971aaf022c2884cd980ca018c018802f0f1625943b182c3134a26841268cd90ee2061432386fc9aab2e744774d53962a20d402580470b4e16c43054d518d3626d26a7c0470182028a6a6c7410d6d352e12783149a9327746a3c79513c1351603f80e4962b2c5469fc9e11a7e350e3ca89dc9a83300c4784d3f906a012c02385a70b62183a696c4fb087d2c562f98d2d13aa00b401885fd0b861f3c4ec869b136a17cc6968835005a00c42fe85c30f9e2764032805f0a5e111c22283ff08322c5243ac87511e534b601680310be617f43e885c29767027c5d94ce785e601fc17c4835806200b441a8ce70be617f42df4ce799ce1724018802d13c218a42df85671a5a2754671806300be34bc380871d139a1ecc3f187eb13b226c469a8941103624943c5867d0d160a7c15c89c91342269469cc185039d34d63dd87a106ca0dcc4d689a904a20c52697c06500c61ebc3b14d2d806200b431485bf0aca20d426d89c513c2339c2be8d2d13521e146978d39194d34be4f0883519ce18a44e28031005a16fc26d85650afa34b44d485c913721e1469a89b51a5e276469ec68f139134ee3d089ac9a5f1e144f08d2b139a1e744e88d391a5d34d669188f11022233469a8ca69a73012401786dd0c7e1af43b8825103bd34d63d084e5135a0fa41288ba1139134b64f089b90b921e744e88d2d13b234d44da8d2311e2204446684e507ca0fa44e486dd1a6f18fc3294d358a76019402f8411088934be33d89c89a5b1a6c4da8d2f0d0634b4699c419139934be34d89b50f3a27444938811119a13941f28d2f1a631a0c4e64d2f8c8610641f14d2d80ca017c3c582b3088a14f44ce4d2b80ca017c20c853b088934a629d87929a4f05443104d2580e60972691c4bb0c3d222e495888a920324ac4804d218c861ada68fc09f01c53476162878a99cf20d4018802d0b8e17a42e248358096011c67386110c4e20d2673c031005a339c2e385ed0b89346e2028c229a23237447c888e99cf18a441a85c90afa1f546888ce69a3310241f48d178a1a0c242724d1587ba0f5c2204d11936226e44de806300be1e242aa8d1512ca1e2c4d2829f05860ab44d089a9039e07340c281a51a213456032805f124a249c40d881111aa233428684e5080a0f942204d1380c2017c14f82c501c62672688c9cd1a1719f44e448359372342c4ec88350b9215f4030805f0096011c018802d0c52) (ReplayFast.packedGroup 6 0x190c40d877506c200b401885c709ae1dc4321802f0062117c2bd8d8b061e327459a86fe902733cc62d8939138a190c40d828d0afa327c4ee85a70dba26e432983e509ca233449e88f11a5a1cbc4098d5b87e626d2696c6431b25327e67989390c86206c3ba83610092011c01680310f56171c26b87710f2a278439787cd0cde189c3ed8d81073d316e03280630e3a316a5d5c547175524e640d85a112722772467c92b119d204e4ea89e10baa348a182c9d10f9e327a146c81b06c2011c4de84db102627643bb8d5b0a7e0c142958d850ee2028c1468d2d0cea2732696c9bd102627646ad8d2d1b0e2722696c04706c2206c4de8d2d102627643bb84db1b0a1dc4182852b1ab614fc0518251181e0f4c3d786529b0f14ec33f89b49b0b26f440989d91ab614ec4da8645139a190433f89c8860b0f7440989d91a5a206c4de877709b60d84024804b0ee20f642bd8d8b06160c3c182841f19c61afc5b686d70e81356e40989d91a5a1f3c6ad4855925621526c0cd851af1356e1b0881b137a204c4ec8d2d09b61ddc29087af0fc6356a6bcc3d90af5356e4f080490096361c20f87411b26329a696cd2d102627644de802d006214c429b85c69a5b27746968d5b1036204c4ec8361137a1ddc26d852107b215ec18583051a8d34b640d881313b227744de877709b635e266cc2f10f2524e63ec8d46902726f440989388d6714bc35949399ad63522443c36519b1204e4de8d6b13c2324c4ea881b0092011c2d085a7138a26e440987650ed21e043c289cd135224e43c589271252249449e892b128623344a388870fd626c41d383730f3a274436b87b30502206c2be8d2d0e021adc2b683151a7534b64ba8055129e1eec2ed85d909ce09fc0338b46902726f46c0881292730ab449c4813992627546b589e1103626a426d83611b2a1484295808b1a5a1fac4d882ad1025224645288909b2b35ac64989d5083e273440d85a713720124025857d1a5e1d0c36b87eb13620ab43c58927127a2334272867d07ca34dc4e44d9388be1ada6c8c4110ab936064de8d6b19c6206c26d8361008e191c6c04d6b992627543e88d6b13b9324e64988f70a5e35426c7c7890fed324e64987811a61363631f8b169b0f1e7432389d09a5b0d944d4806300c20de41b989ad13620cfc1e780cd1a59324e6c683611036136c2958c9311ee011c6c380a29b1b34c420c8d509b17011c01680f29927324c6984d819b021dc26c4c07309d9361e29e8d509b0b011c016825101e5324e3c2881b1926136c1b080470c8a1dc41288d811b0726b43d289d09b03094422f8c0e992723dc0168031192535fe31e8d7a9afb1e0420f80a30a5535ee12687709af31e5c61d89d09aef09443b84d7587d213b26b7c2e9079d34b602380a2972b12ec0a8862491ef1a6c69689b49037206c4e48b9513b223dc64846b38f021aca47bcd6f11ee27026b9c2530ee12e566b78b95138135c606e899c9adf2c544e04d6d93c235ae3138d5a9037270440d8b149a671a6c5d589b491ef1f4447b4d2d80ca017c3418d3308892eae032805f1755206e40d89c11ad234b248dc91d123535a636e8d678c7e1adc69fc3d30ca5206e01680311a7e359c40d89d90f5e194c3f283f90b7d206e69f8d670f5e206a6b3c049009618fc31e873c9037270440d88f69acb205c272481b8ca600c401687d30b7e0ffc40d4d638b9635862048d5d9a4635666aa850c9aa71df42904d3f938234fc38f88f69a7f2704696c7a313a1344e26a8520979718f459448d191a22f2c12d4d0381220aac68083731a220a0265acb67119532961408b7f04fd20de41b8044993302442048512972b1f3c47b481b903626d249cc7eb136123de3cf89e091ab0b1c64c89a090371a6c652481397d20a02408c8f911ed189e4ee862712711ace26a8b4e8c4f0c143e086270fb21f744ec89d50d661a0c34788d513991ace4ee84df06c21aca313c9dd060a1f041b08031005a171c26b86270d671dc4185881a8c4f27742e1c64719d90c161b08031005e00b418288110f9e1f5c3b987db0fb227744ea87cd1362170c2e386b30df6204c3b686270629204e4e886c509ae15f43b88251049e26a44d282a1065a1eb449f88131102096c12c806b0b8a272465a850307e224ee34889b48d67135c4ee83610afa00c401786b306261db4128824f135232744d282a10d821bfc19683f90f5a24fc409888104b205c432b46b38d661ab464e877090230c141b08031005a276440887d10fba27742e18ced0e3e1f343b287690ef60c544e6856d0d6e1b5468548119022276449d89d4962b1e644ee4811860a0d843e68811062a340c313c56b0c4d20464ec83610f9a27541828049008e00bc0168b150f5e204407a8317106a0782408c24f134a09444d482a70eda27542d389b91a7a1e2c4938811119a2e5266cc08b050132763b7845f16da0c3c2bd4b1593aa327441ac72f1a6117161fc8652860b0d84018802f005a1ecc4ee85c50ede093c18283630fc2170c40dc57b08be33b22e2c7b306c200c4017802d0b8a0d8c3ef87db0fc227544ec85c70b86135c49d88348b8b1ecc40d87d90fba27644ea85c512771dec69845c586c21f3449d8627006200b426f85c4927727742ce89398f32270246ac63d1391206e3d98361006200b42e385c309ae206c3eb8773106b)) (q (ReplayFast.packedGroup 6 0x12620b7c86d02dd20e6435816e906321a40b7404590760112416c839008900ae418802a905720ac015480d905a00aa001c80d0005202e40580029c1b19142e24b7f801e2dfa5a3c011168d37ce31f8e1e80df0adc0374d9785de37ca6bfc7831c190e8e3c183a285a70b4c6cb4c19849e3062637c7831afd2cd61538c6e8133003c04c440d8c862cd211ac05b0469054e02c815282ab01640aa4079800e01e20bfc00902fd025e0078096833f00440cf43ed80261032005c00b07d912f602e84bc8033001400c4077800e01da717c2e1176d389e0318e269baf0b746eb4bad8f022eb2268c06509a1134e03284d2899b019426644cf80ca133a123c063048d092e031824a82d301840b4416b80c205aa124c0630491059e030816682cb01840b24e2983020782713c1f30491383612883a29c0f054415b83b49b9704642e38dc5806e0d8a317c62f1b961fac55b4db58036038a317c62f070a2ae46e28db50c5e0e1455c89b907020e0c02986150fee381c6da8b211569381e4dc879d0f3e2ac455486430e62117435b86bf16ae0c3426f85ad0af1381622e86b697db06445f64e0388ba190c39886b69b9b006c2224dcb8c5e0e146d84db58c5e0e146e5462f9b9a2a447028aaf0c5e36d455a869b15661c947014e058d0a1a2455987f1156937e60dd84409b9b38146fc8db5156a2acc3478aad1b9a18f47038ab90fee376436e8de89c0f373431787d50e5e371e6e38ab69bef006c0724deb880a19d26e6cdb5156a38145904db98306073a4adc78112b5312e3c08c4a8c5f18bc1228ab31c6a36e4548869b0d222ad4556863d1c4d36e66dc8ab50c5e0914559868f155a38d471783c9048208f418981e10c7a38a26dcce351c5e18bc1e48241047a1dd46fb8df092571ac42bc462f9b6a2ad43178a910d36381a317cdcd157237ac317488192562202317cdcd157236e46da8ab50c5e38d4559868f155a18f42098673037237861f98c768c6f1e043b8462f9b6a2ad4559868f155a0f3c71a863d1c5e26e418a8313020e37843f6862f0c6e18e47068e3b03f238e437d4e3b9c5a00e471cc3fd1c6f104c21e4e2d8c7a38860c186549c1b38bc18981dd0826388422d84ae9bc338bc18989b91c1a3784716801b0346073c0c181e09c6b373455c8db5156a36e4590490b927a242a6e6c7df0faa2acc6e68ab69c67196c0b88bea9c6306dc3384e2f8eda1da46f84929925624a43c54e2d839a006c6f0876d0ed219c2710cdf100a61da47104e299c5237c43b3876906261ac42098e2b87e60f8a714c6430caa06dc20986729c4f1dd4338866f036e104c5488691155a0f4463b4e2587fa196a70fc6df0d6e11d43294dcd8e8a26e43ed8ab516421a3c3bd8aad0f9a18f433881a31b9938363218e1f0e8a383455a87f70d361a3c5488aad1c471b746ec4e0d93720bac3ba83cf0ce219bc0d184130f26107c20e8e0c9c4304b418a4e1f8e8a1f6c55a8b210d361a3c3bd8a91155a18f46f84e1d82720c5270dc6d90db600e270cc1db062520ce41980449c2f07e40f04e158cc209fa709c215042609fa708c5d51a0120be01588eb105d383e2c18aa89c1b014c0ad85569c17024415282831a221452704cc0311ad37de3218df6900f201c00148ad91d622b2703cab31c0b1f7c701c7eb1b652e065c083129157248c4554e01841a082c13f4dff83ba0c4a6fcc7e11bf137f6035825a9153231c49b88a89bf7006c06d4df98fda36ca6fbc1e1062537d6202866e9be7006c2a980e29b9b2dec6e64ba7974e34026f8c4130cdd37be2a987929bdb078418b4deb867e36da6f4c79d1561379e23c86fa96bf2d7c0224de583ea063a6f1c7670a45378618a8165079d377e20885269bbb093c1894ddb863a05c412c4d298eee34a26ecc3f30ca5375e0c28bb69bab05c40e34dd3882214826e8c5fd0f99373e26d87709b9b1e645544dcb8fce36ca6e4c85101710596096810702c9371e3cb8ab09b8b2aac3f68db69b871e7c5544dc195521e7c55c4dbf88b60f8a6dec5d50a2136ee1fe86529b731fac6dbc795156d317618d831302162de237bc6eb18b91bd637a80370ded22c649988b09b6b1f9c3ed8db3956e36c63ca8ab88747069414a43a1806a00cc37c429b874601341d0429385361da41494c4f8f06313a6d7c251062636b618c839301e936ae1c9856e9b53088c0f04da78b7616e401c4da58b6a16dc01c4da38b9e310a6d0c5d30c46367e245850c877b0f141de82949b3b00d401b83589b3704fc1d24d9984e609bc08a80849b2f0e2404d82969b2b0aa46c3c36704fd361626a85310a01360609d852a9adb1dcc3be8ac6906724cc4194d3595ae151c54a4d2f8f9a0e144004c9f902627644e48c9f139a1a3c4ea87d11a5e278438e8ca682f305e4685c32904b1327e4098d0b13b1250602280971072244442648cd8f9e2782409c9410f9e15f414688131282206c2d089c5193e0c144ea8049009627843a085d50f661ebc3f389b11a6a2cfc4664d359026273464f89d50e12206c4a085a1138a0a342ea8d350ada34b632386b6993f1f8c4a04c0d93ba1f5c6a3494193ba24e63ca8d6c91b30fcc22348139036137c40948cd80ca017c4a389411256250c46c88ef0a1a348c2028c0c9027206c4098cf30c861dd41b0877108be15ec6c587af1939204e409893919e6) (ReplayFast.packedGroup 6 0x1cc05b4005800e001413d8baf1e1a25427cec0b91f37216446f4f8780da3e1a647c22f076521be15b8c8e90cf135c2ce850082ff05fc0aa886710dd3e663f68eaa8beb17d42f8805299a30f946684c058de230127cbc5b11f2b13542804f938026003c2894f91805623227c7c63d18953e362a0859d09ae3c2a5a7c535169d3e2e3ba87929d573aac7c4c7a114813e1e04b85109f0b15f46784f83858205441dc4f818c861b747a3cf470d713dfe1e984fc9e373cac2824ed186da3c6a755c2fd1c961e845748b131d56288c3f18b0d1da23dde3498af49da3288c3f38a8f0fc62c34119831f1efe30f444d893311f23b4452e8a030ef237bc7bb4f7f94461f9c54782b5063e09640b887a5160e3df636e8efa9ef7152c3c94f79903223ea7bbc69f15493dd622b8f6b8d7a1adc11181de9d571e845118b11057a2c4c7b5869715ea1e2c49387eb151e30f465481711ee618fc7554103829e040c3104f738f4a2c1a7b8c3ff1ed93dbe03585049edb135429784fc9ed71e845888f699d52288a7b3c06701313d9629985009ec7135c2d3850090cb21940aa4b419682096a7b0c4d509ae3a0a7afc05d1ced3d763ba877914a53be615b8ef89eb71adc3d785729eb314ec5a74f578eea24727aac49d099d3d4e18e825a9ea3151c7854f4f9e6a15ca7a6c6d50ca53d2e42080789e9323ac35e4f4791d619527a2c5911e8701d42734f418972187a5d9c78517653cfe31e86e70ca93a56310861f023e054c25c8e949e7b0db479dc31f1c0d3ce625d8d2301fe188a439c19110e53cde79585789e6b04e42bc4f3382a6219641688649e63188c23586209e5f069c33c4f2d8fd62b52795c10901053c8e791878a9e5314bc2924f278fd6295a792c07317a53c8e49788111d3d3c8636e87b499631b7432c4327864e32c26c8c5251b2214aa78fc47309993c761928f1b82a20ed278cc9a500a502be05786209c1f163c7074f178c7a315a5edc4d50a05049608980e481d3027c3c2829680d3049403480e8966b2f6c12d4957966a255a765c5931d953c5603385109e2712cc31140b1800e001405880b69e231db43384f0f87fe196a786c883186202da785c3ff09f93c2603485109e0f0fe427e4f0582a63682781c06d09cd3c0624a850c9dff1dd433c4efd9db6325a77dc63f0ca93be618f8ee89def2a3c1b38a5c9deb23442734ef38f06027c778c53d0832149a777c83716863b6c4058eed80da2f4a767c7851d9d3bae577870515d93ba60398e071dcf310412d4ee5863e05241da4ee380ea096a770c9130e8a1c62633c63d18cd3b7e31f86e10cb13a4631e86548b0f161c7484edd8e3a19ba76dc5910b1a202276cc073179e325a59cc78516713b5e4e5898f10513b563508a989da7054405c4ed191f224cc50182db14b93b3e04f85249d9b14cc27e4ecb896e187a764c1710cb53b1e15e878a9d8b195c329820303113b0e64384cc9d83027c14b4ebf9162229a75ec23311f13aee63284e49d733ae43c54c239846249275ccd1b12493ade0058077108a22ba75ac4e904ba0f940b88c769d6712cc4144eb186f20a02757cd0114ad3ab631e87750cdd3aae32a86e71d531a745864ea789b20fe41f14ea58c7a194a751c76d052d3a8604582969d3f017402c86229383270402948e38466238a001c00b000622ba74ec7a11d371e9c56d4e99909620da74bc1531d2b20344324e938b1a3a461f584e49d1f28c42e58a2e9d1b3a3416182b914093a3650582bd14513a2e74582b1057a2892745ca05054e281a49ac31f12693a263d08e878f3e299a741ce831d0a2b342ef8abc9d0b173c2ea8aba9d072ba456585cb15b53a060ec86ba9cff0f442934e7d8c0a181c0294e7b893e12a42224e7987ba149a73bc4b9096a20a273ac797158539ce040834d04e139c604885149cdf39bc50382c713cd39be15982b113c539b61e985789cd72bd4734c6971445399e37b80391ccb100432c4e639c361ada730c051094a397e35f891103bd39763cd879714dd396e25484a507c5396624f84d09caf1e6472ac79715a5394e1b683791489394609c80f29c9f012c02386109c4f389c58086c715dd393625687410c1b013430846098c1a013c3044e4b8f3639263ca8a769c8f136461d4e45827a0292721c5111c8334441414e3f827a02aa71ec6450cdd38ee349869d15e138e60c582768043017c0104e359c6a281c15589e29c6b0b0415489e69c4f1b143648aec9c3f27cc0488a4c9afb140c08b84fc927b0d842d2893c99071e64640c79b14cd30861e983f512871adc48886fe927b15942d48911007124de13982710402062a49ac2b502f60962499c36705520eca491c45f07c524762a3879292231adc0fc86be91f3054416083ba91d707d40c448e386ce0aa40cb827f11c330ac1d948dd8c8a320a461c6451901230626e8d7c914b0dfc6104897842e389a00cc057001a0062015c8970055000e44b8002909f225c4274825912e2092422c89710890116475804490cf23ac433482391d6208a416c91110592036488880c9017248c405484b9246212a420c9231081208649188208f5324dc3d44893926e230243cc93710f1211e4998846907324f441c486d927a238a435c93d112520c64a1883090d3250c4704859914a216241dc8f911b905be48e816e8f5324d43d444999186)))) (q (q (q (ReplayFast.packedGroup 6 0x35c605580dc9a6715f45e94ce990ae19c2325c04b0092011c284827921ee0b8c78c82e913620a7c46a89e100c2017c879808b01ba01ac32589b919d22774196825b187a249c5964ce98fa233a44ea8d331391192e3c58927179230f46b8825d07ca192c0b88c77139143de030805f008e43e2879c8d513c2019402f829f21e6275434d89b5088a101480e50f38ef61f444ee8797203a27442028edca0b7018c02f81a505ae0732687c2511c8d235687989cd11aa190c65348d5a1f626d446a8695139123566a188d517131b7465348d5a1f643cc4e688d50116416c3c58927187a2f2402480470096194c32a83e502e2343c78c8d7113722e24024804700963d8c8764d7180c2017c274806b00e635c2687c9b5178a343a82dc06100be43da46ad0fb136a43cc4e6850900c6018402f804720b61e2c350829f11aa26844ce81cd01c60694055505b8092011c025905aa1f302ac07146778eca19da878cc5b194d416e4928b9d0a22416c6de90f9138243c44e250fd8f061dc287dc06500be43a2611cc230f1543e603280610b92175431d89c4a1ef0a7c07188d5133943d65ce8c94a1e7019402f868921d226d2878c5a11a8543be2b989c0a1db1e7c4e050eb80fe1402874c44521cf0f4422350e58dbe0fdc35b84ab07c5438e1a98b56a1c30d146ee45e78f72179a369c79718062f242c784e51e0601d436987aca1bf0a641088296a1b309cc137811521b14376127826f21b70d041a18038a1b3081401c50d7901e245286ac769062a0c6c08c81f70071434e17282e700394346077811aa19f135429884fca19b1e5452e50cb890a046401c50c9849e3f62863c10701e94316282865104e9430e0d18670a183104c33a50bf827a028a85eca8d14ea361c52d50bb8c861da41278e5f21730f64337490d8f0637c2369c1f107d611c4015890d0da542de04080f4a16b01d485690b398ca139a858c2a104fd42be25c858d20fd42b60a785910c4142ae1ed8442a153045404150a7940a28dc5128a3b1452238c51350a5846220a2199c17d066541ae02480470096135c28685cb13813bf602a894f103f01cc0a8906b01763bf440f801886c31dbc2bc83610af5428e08c810d062d42863b4876d0ce9427e2a48082a13b152406e41fd83fa09227fac2c51fe9426e494889ca133042c0795097928e42561568928a127045c2df84fb09ee10fa848c1f503bd423e08680f4a11b190c3bd8678a11709c413a82e5031542262ea8d02a10f190c842c7810cf1420e165818aa10317941bb87baa0ff175430f4b69865a1eb21f5c3eb16d141f6321871d0ce5124e28984930a2141ee0478511024602d283cc2bf170541de168837f1afd41d60bb825ca0e70e2c1688292a0e3024405a506f8c861ccc7ff433386662faa836c135014941ae194817d04bd41a620490678b961432832c0a10bfe149282ec40520b9418e1968beaa0c3028414e502f8356089c817505f896208b43b1505d8962110282dc5df0a2141660a880b4a0af1de43c9505581160d9414b50538e5e2c5a828c5cb0a21413e2c784e4a09b117439086b6a09715cc824c4ad0d6d411e39a86010f99411610d8248a087027c6285041872a1f32108c2250355082e108820aa07f05b412c420b84160eca658c63f196140f6312848d097940ee1a28274a0730e5c18941eb865209640f583b2a06f0cac0a78c26a06b1c7c4004bdb8a662f6a819c32904b540c60ee831aa05f087c35c502d84520e9a65cc2a119713b8e1958ee2984f1e2c61383b48bc7178c203850c99570a841b38caaa05720144938bc9192d40a62e58d00a04f0cb4039858f1de93c4e2e98f1291a301cc4688c96a04b1b243d65023816e333c141502196ce23ba80fc1a90ce10df61be808d050140763c58d050a25406e2d3901989ae141280bc335202b203444a5013979213a25fccbf904b5404604a8510a01f2d9c141500d867e0c4a805c3650b921f32772c36b1dc931663878c58a0131c3c2f187ba88d711a423584e481ff40241da80ff01fa139a804c1050202139a803c53d0a49401638087baa007172c691500183420e1c1494d0b82fa342a7ffc1dd0d713ff61b9827e9ff71c746254ff9827e04e418b4ff7848a073a7fac151076a22746148d1c9fe7072c0e78219049124ce119893299f301cc67c8d009fe30394070812f02cd3fbe2218f55088d3fb60a88c9718ca18827f5c1511fd30cb43128d410f592dae03a83eb16d53f9e6808309192d3f963988e5e9fc704cc0b34fe1858e1e2a368c6d11fbf0cbc3d64f958a5a3e527eec6e10dbe00e27edc2e71fb301fc13846fd806a00cc37e4fd788162d127eac35506ae00e27e9c0ef0af13f460488a029f9f1da418a831b03ee0d8a7e6c31503ee0c6a7e5c32511c50cc66a583190442385a0a5c33102960eea7e4c2811f620dc44194fc7859e1de45cf8295072602927e2c39506253f0e18187a714d13f060c286e10dbe09bc139811500713efe3cd8fbd860629a25b4c17716d13eee1ce80a49dbb190c76e4fb9859e0a527dbc2df176d3ed63be86050e721f327d9c13501453ec6140821105053ebe0d282d903953eb600d84429cbf1db472f4fab8e3a19c27d4c4010ca53e9e3f489da9f4b1fa456c4fa38b62167456c4b8380e620145c1825a9f431a3c50b4f9f8a223c36682878a84f7) (ReplayFast.packedGroup 6 0x36164e6867b1275340e68189bc9a9f0adc8134d0d849a3ee2681c5c30092011c02587a10f3e26b44e08cd784a2333626d87850ee126963848ccc86fb26946a1837d13421f8c34989d4934b276466b837d86fa27544d28d0d13b1327e0c781ce934b2694380837d13aa0eac3db87890f3a2744091806500c61d8c36b87fa971306447fe49a5935226944ec82ad177e26a41b98049008e048c4e2864900961e543dd879d0f3e27742e485d513a2270464f8b89137926961be893b9a1a27521bec37d127627643ba90fe92771d1409183ab0f6e1e243ff437d8e8a048c1d587b70ffe353c49d837d133a0bbc29f8bc701c90df649d8d4f137226a41b98123138a25d402a894f02a20aac1be85d90bb6340c44e88f3076a0ee40f6822f16863b6c31284bb1cee26d419589a49a0726a41558691110221544678123138a06bc4da8efd134b14ec5e389a486fb0aac09189c502a20dcc6818947129625344458811103242b431183b9097212d41be8d309a070dcc2e187bb0e021c244e6841f0cdd1d2e1b988df1786206447989470e9524ee4d48123138a26f42ea893b1a06267249dc2ef21ee154c49d4d4f9352048c4e28f01136a12ec6a789bd1b0a26742a582ef21ed36162ea837302a20aac64988ef0c45353e40990cf09aa14c46c283d10a4e353c3c94f47835a0712780c81313520dcc09189c500ca017c0248047005a012c2a38bc71e3211143c982a1080a0bbc4ce8e99137a020c6c24e998baa2dcc6888e709aef332c4ea4c218f0a35da146c3f91841048e09189dd051a351a1f3c59707ce1392275c3e509d5362e3bb877921ed0396030805f005a02240724d5185b61e4a69ec2ad050934c64ba8055129e334e11790a4982b06ac14945e7872a3052146c5e7051a1f644ec87e113621f744ea8cd31a6235c44d4869d20b62682669c5e70fb227643ee8d5113a90a364de853900ca01844de828d0be618ea60ec4df0ee12c562e187010e0a3d1c4e8408f811e1794288483d85a20e8a41ac06300be1a0c34e8c1c892f125c78045e799a6267409189dd0c2a25d402a8049008e012c58a89c10f2a1e6c3cb89e1135a27443ee85ed0fc21f644d889d9058a34744928b67173a34f441a89a9012234047d88b73092604ac41e85e6906b27644ea877f106a1f3269ec365072a2dcc4d44b1582462c5269dc58909c9334e14689bd02462774024804700961e643cb89c113a217a45c4c4db221523de2e185750ee2093c6c545e3849e09d2091c06500c223dc3f287e90fa627642f189e10b9218ec09189bd0a7214b44ce89b919a627245c48d3b0f69334e3f487e513b21f4c03088f700ca178c2e4863b024626f429a8cd29a770c7483c89a5068a34ea091c7e513b21f4c3f485e313c2275402480470096177c4e081231a79357e0ef86be91ab08cc1dd474987aa1dc2091c8f70bc617244f081231372135c2b9845f194d05fe1b98b728247178c3f689e113aa329c47b89b113c21854790831d0e9226a415683730f16249c4928931187a2d9c40c83b3076a08c41198123055a0c743248049008e012c3d089ad068a3ff478c903f20f22fac771817e8e9326c44f08d3b11ee3c8418e86dd0092011c02583451e320ae43c58927187a357a2f1c7ed1362278447b8049008e012c64889c90e920dd41b9836d06ee26a44d6879d13a23c8418e83451e320ae43c58927124a30f45ce8f9521da26e4056897500aa0124023804b0f3e096c4e088d50a72153c4de89b51f0e178c74c48d580ca018446a863aa1db01940308049008e012c2a291089f2b1e744e88049008e012c4ce907913721e7c12d89c100d6135c2808f95137a44344e6854121ea26d26afc5c30d061a6c34e8655139a26d44d081711e2e416c12f89b900e6267247bc5a110351d264f08c91139227543a488f7133923562f488d5137923de47b89bd11aa35462a78d5091ef14e447b47498fda26c403280610092011c02582c51abe26f4146874921da18ea6afc7ed13620b140248047009623543188d1d124e24944988c3d173a20643ce89d10f423c8428889ad063a0d141da8d5f1e31324e5b38b728e93324c0248047009614b44dc879d13a21e8479089ad063a1d22886c7831a1d442e22f8572a21318ec46a89bd21db17a48764b838cfa27623a4c34517063c621dbc749076d19961b989e08b87170c4e48ceb0cca2764321867d139944162d3881a8e87019402f83ff0881170e31e89cd0c7e170c4ee866513b20194031804900961a0c4ea87d10dce1d0a49cc7ab12712eee5dd878aa2031db43b282d1052d43be196825a9f233e4425e4ce5918e12f2665c69b13b102ce0598620993717242e590ee8ccb199464d89c8981b2e74833466580ca017c1eb8665139a19fc88289b48ccb44044ea8649181a018c02f86431996199c3328ce51342441e3c881cc99970194031802f0062332a880c67b220144161ee8440a2070c7412f5101939a190c6794d0d8fc6350a3a1c7430ec5303668689d50fc63032686cc9b139224ec1eb8d0ca1ff19ec4e64c9b8c7e274464d87cf13c218fc6534d718c96268446a89e11ae21f448794d718f12142413c90f70c960eac1798d710c96268446a89e10fba43ce34e89d49ae3142487989dd138a26e428490f7053e018402f80470b1e2f4c0358d70a1e7018402f804700fe)) (q (ReplayFast.packedGroup 6 0x23344de8305136a019402f8c5b08221102466d0a511ee1da463d89a9119a27641be89c90b8633f44dc878b124e24c45e4881919a20f9427284e90afa01ac499865504ea443c1a28d8292670df44e481850ca226843da831d068a26b43d0893319bd33461be89c90b86334267ec8cd13b20df44e48305136a170c1ff8cd091ef189c4ee88cd13b20df44e48305136a170c032805f0f1624945ce8c5b0ca61104202850d0f5e23da62dc37d139226961828d5a919b31ec4d48305136a33f44de8d43134a37bc46649a5824627143b98c5b0eea27844ee89cd0baa0dcc4d287ba9a8726f417388cd933a42944d48123138a1f8c4ea874b919a02440a885d50e9636f267ec37d13920c144da806500be33c629d88d898f7093463d8cf10b8633d626c877099e30df44e48305136a0ffc3bf89e1194f329c8134c7ba14a33244ec89b902462714126837d1392170c0248047009631ec4de87851b9e27042bf878b124e2f2427283e519a3195c329818521ee43cc4d04c7b999227644dc8123138a0c144da806500c2017c284878b124e24945e48b9d18f61dfc4f090fb0baa36f42ac850d01160b342028cd098f733244ec89b9024627143c5892f1022093467a8cf1059a26740a88c7a99e326e44ec878b124e2f2467a8925173a0c144da806500c2017c67888f70a1a1444202808b19a3110466880da99eb170c60e881a99e327644dc8123138a1e2c49788110a120c144da806500be26742ac8151088e31ec1f28d64999309341be89c9060a26d409189c510262eac49c8779059e26e44d08d291bde26f44ce815118f623cc47d8bc31032189c4ee87e30f9e27544f082331b7a41547c14c7b824627142e18049008e012c47b8cfc97730cb41b0c2a104b10c165dc89d9060a1f5c4f083611a852ee61b08cc902461e243fd830521ee0194031868918f61d8a1b0c30506c22ee2665ccf104b10d861be89c9060a1f8c4ec868921e22732182c37d139244441fc911107a60f5409189c51372332c4f083051992275425d83e50b860124023804b21ea270431389dd22260d843b88d7710261ddc727857286c3011c0168cf506c1444e09187b510261ffa87ac5cf0afe3aec30f4ccb93aa189c4ee87cf199533160a48cc4860b27541828cca994f443c6534cc99a9233226a3c77d09aa1dc2664c9d91a8e332487a5015939a1dec3374d658afa44143c58d651371351e4ec8d470d364052831c2b920c544461be89c90b86194c87b89d52222332a182c02f00620c12888c02f0062170c1be89c90ca643dc182d10f060a1bea47bc123138a0124023804b0b92172c4e084df11ed443e1be89c90dba4292886c77f04a20e5414a5109849a1e1404f82cd053143fe0c48658a1ef0df44e486e7214935263f387db1a91429631389dca0b71d144004ce38faa338a6b8c9271792189c4ee84e520b635c44f0505b87ca0df44e4879d13a21b748134d718c4e277482d89d50faa26c46b8869d1341416e4938bc909ca0f941be89c90b861b9c3294d71924e2f2427283e5009601240238f19192e26741be89c9204e1b9c6b889d4a04f0df44e485c30ca535c64938bc9024613941f2850909c21e24032805f0d06273482d89a91ae215542098440a02b1f7c4ea4c5b8ee6351a313c12318b6189c018802d0f56171c1be89c90092011c02587950f2e1e644f089d11382137c22f8ba10f7e15ca6c5c073054a096a6b5c8cf192d316e3138123006200b43d585c700960124023876f0b861e543cb87990f3627844e889c1135a117c1b08573061e1f0c35f462786fa27240248047005a012c62d862713b2204c49c8d8b0f32270426b808320d524e61be89c900c6017c659464b80fe0b8c139462786fa27241fc8c5b0b862ca41be89c907f2136449c850509fa189c4e6802d0106152434489b48c4f316c1be89c90f56048c2e190151a8e1dec1fc84d91796409c4ec8d6b137a42943b8864b0a06156c82d862704a5192e016808309ee416c32589a8a14b048c4ec804b0092011c1be89c917963c642e1865702e213f4282855b00d6416c85289a89ad700b46b584fd0a0a14cc04150f58d362752659c185196543b60c282dd04dd42961538bdca04f0df44e48813204e41ae1fc8504a04f0df44e4802d204e152c27c8bcb0105409e3ba802d1f162f1c17780829b17152c1778d8aa02b0df44e484130e8533b63bd877098b70df44e489a119da273480a89d90d3a316a80ac9a119da27341be89c9175626d434f8c5a99db0df44e4868b0d1a27645d589b498b7275462d8cec9f7301ac61880ba9b17362c3c94f95868a1ed219bd015066d3e1e2a4850099f701fc2824cf388263b72451c4db114533065e484e499230b8c2a4807f1bed2e0e1da83bb041a08d21beccc113aa0df44f087d719222e0c4e64cc1992243fa64dc405024627140248047009626f428683db07b2326a648c37d13c232443978cfb136a1dec2e18df099230df44f0864919e627646608c909e032fa41414cfb86fa278434a869119f6276277ec123138a135483589bc9b0b1dec392867086fb350c6c289d906fa26c43f58c909cef13642804d8586fa26c43ca87e713b933f6310857f183a2702675c54b1f1524ee0f6823486fb0df42e1893b13b21a5c33e868f134227344ea8c4f0e3a33aa49dc37d1b0a33f44d086931275) (ReplayFast.packedGroup 6 0x1cc15b90589373059c0b4810f003603824dac2d9035526b6150809100e605445b98ccf016926a65fc8b72934b086c0e649a1827615ba4cec01b039d25d600d81cc929f089c02448d9805a39f2466c9f91a9e2a12369c2570da51136323844c82ff0aac0bf4677854a2dca332c7650cc919ce01681090071170633b86728b7b16f401a85c08da7001c36943eb9d3e3a52004c00907d5230e0098fd6889b1134872488784a23f1a40dc2a519f1204e02c8f32851b0f5c146474b92d23b5a0bcc2b502f11d0e2568e608ccb1dac73c46278f02230a2e1c72921850df63c08ef0860b1dd46f741238e5e4232072c2d1200101962968f9680c709447e2405f8c823a9a02ac21f03bd014e3eb8a9e80972fec024c02d00a5011e50f81a515f500c60168c46805f2c4c6de8ac8805b00c40258049008e233478c8055005a0ae415b89d9110e2672016c055005e27840168d02805f017c4ec862719ed00b62848123138a00c41be89c90c4e277402f89d90096012402388cd1e320c144da8bab13720154443899d0ef2204c1d5802f005a1f3c4f08e4f0baa1e747f689d10afe3c844e08359170e018626f8ba080bf017c02a80310096012402388cd1e320c144da837d1392170c03089b90e86326c202910f12ca27444938925187a2e74654879d1dfa26b44f082510efe1dc2030c0610c4e27741be89c90b86018c4ea90f70ca60f943c58927179230f44e6857d09c9018e0258049008e233478c805f17d61d14031803102461e2402a83ab0efe1ffa031c0550062012c0248047119a3c6418f89ad04a2170c31389dd0ee20c741be89c9005e00b426f881b1b5e3c840f04061860a26d41be89c90b862e6202fc5c306fa27240b889a50cad015631389dd00620eac0258049008e233478c8305136a0df44e48123138a170c031806100be26a415080e513b219943c58927125a24944978931179230f448d8b67173a204440c88d913723b8c3a5853d137a32e403283e5086213a4272806b0afa16344e686550d8243dc88789d513a21e744f0805504ae253c30c861d0a22022c06d82f30392064485883af0ea61a0c3809014929f00c409189c51b4234c41dd40558096012402388cd1e3200c41508123138a1e2c4928b671972249c61e892f10222e744ba806300be01544a7825906521a7476d89a103920644858836f075a36845a149cd8096012402388cd1e320df44e481710ca2332a032c04b0092011c4668f19135200c415080e513b2048c4e286650f1624945b38305136a23644dc874b0a7a26f465c8927187a3b8c4988819173a0df44e485c312ea019402f8055129e195c329844102e243dc20282591ae2275428683290b1a3b6c2e986191a622d0c1b783b891b300c40258049008e233478c89a9054203944ec878b124a2e744938c3d0c4e277418289b506fa27242e183ff0e86441432b840502e23bf47b7825c8e9700c446680e5133a012c02480471e3226a415089d90f16249c61e837d1392170c0398d2502e2195c1f290128ccb0df44e48305136a019402f88d881cb189c4ee88cd060a26d41be89c917561f8c4ea874b133a154c07282ef1342199434389cc8ccb1d2c4ce88cd06fa272418289b51756154c07282ef0b8626a433281710caa443c31389dd0fc6012c02487750f9e1cfc80f4b15816a26c642c88d28e9726a431389dd0fc62754018804b0092011c4668f190542048c4e289b10e9626f24d8c0ad135219940b88031119a0c144da83ab1a5234ac65d82f08ccb048c4e2803106fa272431389dd0096012402388cd1e320c144da8bab13720a84032805f0cca267403981511a4a220c61880b5012233c44de4665806219944a38123138a0df44e487e313aa0c144da8bab119a154c07282ef134226c44e68d2b137a1f3c4f083730baa1e743dd89d1221e2c52332c04b0092011c4668f1906fa272418289b5175626e401882a100c2017c440888b04ba3494035899d0aa6037404587cf0cca0a024d8c7e30d0e2752443c305136a20d63bc82db1bdd00c60188bd913b100c64d8802f006220d44dc8c7b193520d64d8804b0092011c4668f190c4e27743f589d5110e0a9c41a488793620df44e48c5b1342189c4ee804b0092011c4668f190b86018c02f88870afa1e2c4938bc9187a32840b881cf0cae0ba41f28cae9943012c0248047119a3c641be89c904b20c747908ce2910f189c4ee87eb13aa221c41ac8351351221e1be89c90096012402388cd1e32170c031805f0f16249c4928bc916ce221c0b881cf0cae0ba41f28d891339221e61e804b0092011c4668f19060a26d403180611942097412c899d00d60c741748dfb110e0f3a276c4ed02e233261f2865a994f06b40e64c5b98b64292650cc3d0096012402388cd1a4a3c6264dc305136a0df44e485c318ad316e4d887eb21e524e61ff8504919b233449c89d918b6268464d82c31361326e18289b506fa27241f9837d1392170c329802f006231ee87b910f13a2328437d4c5b919a0a7c1be89c900c6017c69c493992722f666a489b0927324e44d088cd19920aa44d448cd860a26d41be89c9119a27841f98ca6919b23344d887d521492efe5ec84e492670de413f48f780d609c2466c8cd128e2f0c1be89c9060a26d447b89d907e60c144da881300ca017c22384410a76326a47bcbbf119b))) (q (q (ReplayFast.packedGroup 6 0x1e5c581520794761a3c51a52059606480e3cb8b0ea4030d2401c51ff849e3caa8fec7810a4d47ee0778115063147e65a3827ea3ef00e422b8e62a3eb093c35c86d91c36383e86d8e0ea3e704d4055510b89be442a8f8c18505ba09da81dc24f207547be26b8e6c966b14140358b34a3db0fbc220847307c547ae01c916922d947a62a091c6a3cf1cbc3e651e58eda09ca8f1c63d0cdd1ad635a8850a3c3190c3978c4aa3bf0f945e551dd89b214cc87551db8a66475403f85010902369c7ea91d9830209da8ebcd530a4a108404e8048a3ab01fc5ed51d38c7a19c28e8c4190b81473e1e98440a39b236435951cb8c8a19e28e4c63d0095471e31e8efca38b04e4128831b1c3a07dc0f05171a2e246863e188d92333069c8d0876d233146860d391a0a2e347143e68e7d2346107c8b851c587360e743e2841f0c8a46ac1478678a38715fc64b51c180d6096c62480b49b9f14bc6e751bf8fa22be28dec1a1053946ee1cd91b9873a01228dbc5031afa020a8dac1a1052546ce28280c309f946b631591aca363104c5a851af85ae469a8d6c62909f946ae024841b22e144a639c9128a353069420c8b512341469e1ce91a581360a4a8d1c0a122e9468683091750c8a4662830c39d20c1467e19683b4a33b05445744b378c7a2cda8cdc8b51055466620f8678a32f0dfc18a4fb99f7224ba8cac13f095a08a4024438787120e1c02451938e661cc40245191814201343359170a31f1f44562518d88be3daa8c5c24d05960e8a8c4c24d0596378a8c3c81d003146160e681cb03f609228c1c7350f99460612682cb138945fe551917d8f2e2a728bdc62b0a0145e62a285af0a0145de0d3839b052945d639c873b009145ce010855501c145c646c901789ba14aa753c5ef1d4d206e7f380911a4a206c2c785910b1a26f40be9016a2df077c35d516d80f609c28b5c3451f2a09c403d8c369bc706943c182988a53378c2945169869a0d2c01c51678afe2f4a8b1d1630ae9459626b8c8d22c715cc077845700714586488805498830ecc6208258a2bf0b6c16c801ca2bb1ddc2988d129c330d1c70c515b8a8e456616c8792a2af455c4f582ad13cd455e16282b3148945564fd82c5150d454e3d287a314cd41ce2bf83e91d76338a642c1a50f060e2c8398c8501361db45a88b5b189d45463c1839b1cf9453e1198f82a29b182c3e6514b980a1ed28a4c319026e03d28a3c76f010209d28a2c33d067600e28a1c7b522830d2489fc347007144f689d8aba9ccb3014732513b8f3e2b2a89cc799157544de1ca910d0f9a0a7416b8e4499cf09bc67382749cc3398451c5135861a3cca899c55f190544c68988a170d162baa898c67d0d2e2862897caf30d2e2882871cae50afe2b5a016c02d21c5432e01690caa1a700b486950d5805a435286cc02d21b1437601690dc9fab00b47ea45f5805a17d2602c02d18093f760168fdc9f8300b47e04e67805a399a731c02d1cc5369e0168da68def00b437b4dab805a36aa6d2c02d1b4931760168c5c9c3700b470d48dd805a237261bc02d186d2f5e0168bd696eb00b45ba4b5b805a2d6a228c02d08a12d860168b60803b00b400e401f805a007a2b7c02d0add00e6016803896f300b45bc4b57805a2d5a896c3190626423e09b908ea2571c9c894c4170b81449e56c879f1625347e16b8d1ea24b1b5c35d5123805a16a42d28038a24308040c74bf389aa09443be8bf30be614b405087cd0a4212ac02490e504460c6c08580f49d830b5c760511f840609d25bdc02d16f544760168da70df5446e24184850a0944660168185178a195c24190d8a22f2c341b98a88a22b1d943b38efca1b700b486d51138402444608c835ea21f081410182769c7301ec16f8e389f23187c0818f90a20b00b45ab86b8a1f71484295853d01452cee01684df00722dd459d4301805a0d241a3830100722dd422b8576934300b43c182990cea268433850f78f2e2bda87ac4a721e7136c2bd88a30ae643c60868e78a1cb0e5c18982230f99387609f8e1ca14f0dcc1bc8a8d1c5e29d2852c7690eda423633a8e3d20b3089c0d445af805a16bc2d98038a0ab16942bc502786e61eea80fc4df202b3f5c809cb1320031e6456d4fd78f2a1e7c56c4fc796163f163ca8b0c9f2f2b5c3cf8b109edf3ccc35d4ca586ce0ab46524f338442077a77ec02d07fe3c2c32986571afa121410180389de31f6c52087e719f93b5e22d81e09d4f00b422b80390b4603b42ba4e958eea19c273ec73b0f9939e609a80f29cc31e745204e4f8f3e2902707c0ef0631373e20a85209b5f0acc5124d898f3628fa6c1c32f04620eca6bbc01b0ab135c63cb8a389acb0bbc6fb4d5b89363c7a6a4c7a1144d0a1e1bc82869a872d743374d398c063c62698ca3f0f2a2902695c5370a41340e0d3867099fb1e5451f4cf98fae28ea67bc7991461338e2e5861e99bf0a8466d4cd194e2332e535867b14d932ee535817b141132be15082b5140d32865148a27064a429a64dc57b0ae604340794c7b8066171a62dc79b14e21b245354c4782a20aac05c4bf98f36297a5ecc2ab06ce3c725d5c79915a9278633f867b153d233651b88cd15bd27767078aab0b122b324ecc9d10af615cc08689d588fa171a4e8c49b08e6133a4e6c3d30af615cc08684810b8d272664b89b1137927160d08294937b) (ReplayFast.packedGroup 6 0xa5a9e6c7d11ee532f65248cbd13dd4c5698a8a6a9e5f1e0c797513f8f6a0fd489f53cb94722ac45438ae1137a27ea9e4c925173a4c8a9e3d0db06254dce19d81d726e54f160d0822a964b2c9415682b11415412e26f8f4f20964d14024430f8d7a0c3c3b853c3860e1af29e0c5730aea11d40778038a77f29541b98a86a77b0d1c3da53bb95ea4ee63408a22a76f288c3468aa4a76b445c52b53b3950a0dcc5294b1581222c529d8c24f0672492a9d7c27501ae09ba9d6d30d15e54eae07885ef0aed4ea635b93450e814e9e755933d274b29ac3498a08a6f74dec052460d80a218329d1c4d727434c9c280539f834e0a529cec3d3264d35369a2904b1a994e6e12682cf126d4d1e9a38aaea6ab4d5456452d1a5a22a329cccb0b0b1e2b8a9a3d34715f94e5e13a826f05ce02129cac76f0af23d3c07953938f4a2ac26cac1971b29403e80788caa723026c024538f94121a2c536538d89b617a42b9538b8f4229a2060c29501820a729c4ca6106da29e29c3ceab14d13bde77b8a7697e3136c5f853858ece3d3a9c1ca7514d2163c531538194da0db4542537b827a4dea9bfc37314bd487e90f8b10a6fb1e8453152b5a56a2c429bdc1350aed4de63d093778f2a29d29bac07d0a01412e22e904aa6e708e4103504988ba41229b8ca690baa29929b7ca4105722a3a9b6c24d059609ba9b5ca630f362ada9b4ce4d0ae54d9e22e85eb0ae54d9653d8a8d209e2a029b1ca710f4a2c0284cd0990af14d865608d0113f14d7e3d28a64a6bb29a43d28ae0a6b71e6c5325359948e325452953579d3e270a9aacabd0b1e2a9a9a9c7bf0ee14d46544836714ad4d369a68a48a69f29746808a02a54b4a94521534d86ce29ea9a5c2f9126d4d263ce8a54a68f163c56f53458d6e088c35e5343854e0afc4f353418f4229aa99fd33b0e124cf63d08a70a6771e84536533994a228d4153825aa66f2adc51f8cad14014cd6026874098b7316c3d653338e6e076435c53318f3629b28f3c77b23cd4cbe0c0826ea65b17a4689532b8a22024452d532994be0dcc52153278ae64c742bc532594c2299464a8a6ca6472b24990cafd192a2a8a98fc76f0ece0a7414a82cd1c890de61bc8a48a63b04e4934531b94ea0de452d531994ea0db454653178fa2498a98ac36715051c4638887090e0a2bda388caf90e222c02989c2e104e14c462f584aea61f09443bc8770a61b1e5c57652d7849e0632969d2d325ad4c2e110821b040d4b561eb83d309be1af49368b3f061a15ec09f92d4a6131e04290530796164c163cb8b00a5a70e5c96953038b4e49c2980ca51054e28d297fc25121f94bf60ed86bca5f72b0c2ea8ae0a58b04fc96252f98c8649c292bc5fd24ad4afe12792bea5ef49b40ed86b90d7a11743a052f5861a15ea979d2c10e8604fc02452f18aca1adc2568740a5df30ac8a74ca1994228fa960c4df25814bb63bf8d7aa583117c96052eb95d22ae45208a8f1fda280a974c5a300714b9e3ce8ab8a5cb045c08c8274a593013c964529d85964a72971d16923e14b86079857aa5bf298c96ec7a115714b6e166826ea5b30b3494e52d78f8a12ba96ac4ad00914b4e30080489c93392453a52d1863e238a967ce8d1c6a2a2a966c79b14e54b2e8b48270a59301441d448e394ea296c5468afd1616238c51052c78b4e498a960d2c10af54b1609b83d30af54b0e7ea8d72a583043409b80f2a57f436c13a52bda47e4abe3ca923ba4762c32937d26f255d3dbe52882b313ed3a061148e811edd4aee1e98572a57329cc95bc79b161d4ad655292b38d122bfa958c52b0a4214fc7d952af94ee1e6c58952ada4462c4a955ca7325531e8458852a794ea25463d08b12816302c44a852a594ca34044f452a39d5629da950c79d150d4a7e028839ea53b0934139529b9976289a94cca5d054e290294bc79b14e14a5653592938f422bd2948cb050e222bf2947ca6b14e64a363478a70a5170b8c1385289831a081a928cb9d0f3a2c7e54e925115ed2c6658c8a5905422a2a58ccb19163d4a1e1268bfc971718045c54f739ee64a163d092838f3a29ba7b9cf7314ed4a0657a927f961a1a3c588527d95ea2a9493dc67f15fd0d7e01a803706bd49e6541832d146949de551868915f9389e7138af3160a1b0c58552758f3a2c02939caad155e1a045075271a44a4842937ce4b0f4229d2936c22904421ae2935c13f026e15da934c10901e5499e26d87850a4149963e992639cba29d43d28b04a4c329cc92fc7a51605497607080e3021e022292dca71151228ec5718ef913f949665598a3b195a27f292bc4db1aa548be9178acaa4ab2f5c3da5253859209ba928cc951585493e7259210a49b1e54907524b85be3f62924d225241d491e49888190f3a0c0c5438a391c0e27ea922c79515f9490e551923116154906172826ea47f2bcc57e8681144148f65898ac90baa2b9a90ad215157d48ee57a92398cf62bfa91bcb0d158a1754571523595fe48ce3ce8af6a4631a1457e522f95d22a9455c8aff0b1e3582916caf908122a7a915caa5161a48a63428afea44f1e7457652258f2a488e3cb8b06a4432ba48278ab8a43f2b1c2ea8ae4a43b287457786971611486e58192198f3a2c4290bc7b5067e1ffa90ac5d515b9484e3c38770a4232c4c907c79d160948366f48ab8a4172afc3478ac4a413)) (q (ReplayFast.packedGroup 6 0x30ac6ca553f8eee14c4a9c553d8ef230eaa9cc4db2a72149261dc24d187554ee0a880ba86f30de453155398a420f6487842a3854628f2878c57321e215eaa9bc183040d54d61b38ef8aa671e94539400980ea0022a98cb750f5e061c32c552f8f4a2a1aa96ca3919522a1aa95ca7b145234944f5552994d2298c5138a5f137a27a2609d0192822301460987b4aa4f2be45448a571b2a2872a92caf7150e29546ca8a1aaa4730143da865904020d62a90cae102a227eaa8fc185253954762d39268aa37041c0b3551986aa540aa8bc9f7137a2a0aa8acae315662a2451d89bd13f9544e544868f15054a369468a6aa9ab2a1c1568a54a9a753543d294d29feb3fd44fe54d394d2297c5218a6529a627a2a88c7a514a94a7e027929eaa1f1dfc1cd87ccaa1b013c22c92e0aa173c842ba95098402042c01c5449a8925222a83ca49144a325c4f3550596ea1ecca81c18126d954061178eeea9ff2c04a7ec69d143553ee25584a707c553e6027804d0e7914e629c80a2a9ef29b43448a609c0b1cd470250f5895643d2a1cd10b18f650e2a7ac1f516d950e622f910b28724632a79c1831dbd53c66af94ef88ba2442098c45d1285038e098813b01c54b2e16e92ca8f7b115c3de54ed8e7a1f32a75c241079d373e3be8dcea9d34cc457e548d806a1214a4654e7956e325c51f54e59afa406403e855aa84b1bac37b80ef2849538e31f904ca9c3061c8919404a7d74fac13f8a48a4d349a46464d9396f61cb46c953f588ba537c9fa8b54a93f1174a4f54df9c3641326e8c77d1ba153763cb8ac8a9af535c54c48318ace20c29e4d4dd0f2e4f22a6ec925173a2c7a820c77f2081536ea6a879729b32a345738a5b1592534c50054d5a9aa2b0aa6bcaeb192a2afaa6aca8715c227ec52a94d382a241c2934d26920315346a688c9515f9534664a9330a097191c22f904aa99f296ca66c79b148550460199410a9971da413854c98ed201ec94554c78f5a1e6c9c1492389be248a9add35b15915316a398aa2a9871f1c89a857aa98301f47c343eb87d61442a5fc1db16d900260368008a97b4c9c80c4825904a22baa5dc9d1099e128435b54b9944e0afc4f454b7843e06b2a5ac79d15c152ce2a484fca9630dd47af4f8789ae3e1aa57c5d5204d52b65ab87b4a9572a1415c8a36a9531ebc10354a7869e09dc1a787b50dc62d5c372892b294b117c993492b81de24ac70754a38f6a4a2c03d8b56999b3334933c3dd24cd52860c08038a93f24448b2549da8f2448a8eac3f123a9166601588e90b31526e6f281c4a9330a9c1404111821e044413854978ed2374aa4ac7a113d1524e4f4879b140152463ca8ac8a1d71524875548f84420c52a46c0f30aed522e0eb831298a7314c4934b3585722cd2a44c4d709f9521e3ce8a9ca90b2dd42b28567068e076c97e876d0631520e18f82b90765520602e80590c49364e26b8d930db6386c22f91231fa5410e3c29042a8ff09441bf947da28a5162a3dc1a1009151be36d946ea8f30d040c0824f04dd4636323918ca8ef1e6c53454758c8e117c48854738f362982a38c0ef0af5383e1278e0f007151be1a0824303b60604103546d83b62dd2a35c0f11f9a50926c9c6471b2533be015880911922d0c25e8ceea8d312f430f5165a2464592a33c24f21b65162a32c05900b60ee2a31ceab14d551862648486a403516470c9200a8bf3f543da545d918a12f2a2dc79513b5516618a831301de5142a2bc7a114113ef63d08fbca8ab1e5451049238c8e248aa29c7f5135d51460ed8038a89f2dd48b1544d88ae121aa03c4d70a82501aa25c1f50315512680c85491e55511e04580b8a88b0b0c16289e2a8871e6c546544189762a927bacf75030e2dd47904f7584021b7431f8f751fa950fe0c3943d96ea1ed2198c24f066150ee2f78b968a47136c2f485350a4550e62bd810d1fb92cce2a48b329f83061431f8fc10cb150de03d82769667135c5994f1ba84a448c78d543594560a9c52354338f3629daa08c4d701025042a18c4db285f1e143208d7aa32f45148cb542d87020122a15d1630aee1dbc3588318a8533f1c3ca8afd14b62a343849026a84f0cec0fc8312a32f09448cb5425a2463232a11caa31522163c54b5421872e507e1cc8048a83b11645c5541b911642c2a0cc30b08b215ea97dc79d15854946928879d25f5505e7ca818716e9505626f941388be0f8c35b84ab275150468918504a81f137c2ba857301de114c01c51eb85be47aaa06d2e922c5502e3b7831aa813428c2e34fff8e463ffa6ffd26d1bfd4ba62cf92e8a80f167427e540589fa141403f855a90633f34891419382e6064c418540388b2012263dc03718f550066a58319044207829ffc20106c54ff63188520a7f7479c93153f989be0124078857aa7ef489c57a53f5821a15ea729ce531ded4fce537879d14ed4fc63b7856b1f994fbe3189256a7db436c12793969a571ddc69553eb941e065c52453e991022ee29e3d2bf049e07d49e353e783ee1af294bd29716154f968a28316a7c729845348d6114d94f863cb8a86a10b088c10f9084970b0d1c5c253dfa7a22c2a9eec5fb0bfe0122686c7791a194f6e256873ea7b317ac2f78048a7af093c3b853d59546288434c8af2a7a7293c2c78a48a7a32a8c3488af2a47f1e5491f53cf953a1a6450d42fb85f6) (ReplayFast.packedGroup 6 0xae45e98965124e496e36990629b130d7c6c49442a2071b54a714d899b124adc15c878b0f36249c57e8c3d195205c433e8c6b15e531166a7831f20f22c3a1afc35f2ba2574caeb87e52206311492d955f0f5e554292dc4db2a7931161af95d32bae1f9488187772ba21f9cae595392ac614fcab98c4524b6567c3488a60aaa3136c323910b08be46342d69550a7134e2454b8a7914563be44f6559f8f423112ab7ca9714f228ac79e89ec988b57441af95d32bae1f9488195cb2ac61f9c3bb95390a7e55cc5868c45245315f48855103aba60d7caeb92292206558c9a0d33b13c24d02ab1c63f28c71b7432995b30ca9440eaeb95d306be440ca3182e70aa6567c3c98b750f661ebc3b494f504dd518e1af910324521f9cae9933d28c61e845368a6914ca297c4f48a430e1217545d39026a8c7558caeb5103a45257441af95d72ba6518c8818f472abb55747558a090d0e55ba881c63f0dba194c32a817107ca1f9c3d08a6314d2299452f89e9144e175403982b7195a3fb4469857d110a440c7905463aba20d7caeb95d32bee3d1ca31955d0cf655baafbd2292ba20d7c3f395d324b657dc5368969131e272c5578adf150a2b0451b888313f157de92d867b2ae5496e92d8a70a4535744aeb95d306be2bfc58692292bba57d633d8af4abbb18fc36e8f750ca948a6ae895d3161a0d7caeb87e7254657747a3922915493d1e17785530f261d943b38f470dba194c32a83fd03062dd4a854f4785de154c3c987790eca006c3f3959f0b562dd43d794bb1e8e111caf9c3d30d7957c657c95ef8d222a6aaf6cb0d2bd71a14552559f8aa61e4c3b3857313a2567aaf4caff2bcf1a1c5114e258f6238947ea55e5ab2615d2708ca3313ca38445124eaf958a27f491b8eaea6c34d8452955e388f21be2af0c2e70f661de4a82824d0f2609c406190deabbf0b3c126808504e1374e3bc8dd2abbb2ae49f58a76abb71a4453c525b95120db492d53eb959625cc4cc89df140629045478ae911062c32657ca7b145a32bc9f555d98eee302aaebd5d11ee557565018a411df22a3a468c8d1148155d6aba8af4aba71f8c1af55d18f9e0d7aae7cf3b185619da1afc35f0fb249baae6c68d1441235655b88d5147d572e26d87771ba714ec6e94de78ca6379c1f155c9ab921a343428a1cab932a7c3438a0cab8f06140e781cb047a06b26caca5b1b2a2882ae2d5b51615565e4a781cc86bf498cacb835f09b650e2ae1c4790ca557060c2936cab7f18fc6bd55bd830a2e62adcc3c10399550e2378598935301cc15289a886bf0d7caa18a750fb62542aa1d5431c9535962a98d64aa871f6c1afd5b92a860d7aadcd5b91c9556ee3bc85511aa156e63ec835eab6f0f4c7a449d9ab320aac4f2435f93b24a9cacb89d92b6e1f5c9218b0b0ee62b9c5648a8d14ea0d7c52d95b919670d9c0a8809105563374447888b1862227405c914f07720054510822d196556e6ad48a00ab6f276495389d9151a29d451f8ab715922bf457389db132e25c43b987d7161623543c995b711070c7c0a88073056e3be44378ef506d60da443e8883187a2e74408889b1b420eec5a182311db556de50085532b6b1a1455149d9a662392c4ec879b14c21f5c3428a70ab670f4cad7d34521221af24ecce4b0ee61f5cad789d92b530b9c6f749d989be565ca1c95970ee60d7c4ec95a90f2256c686990e8ab5f1e6c52f8a2714d2298c3eb8a710ee6353c4f48def05de44463438a0886bf1dcc167824d1bde0d7c26f91110c7e4bb2ad6cf5f0c4927664ec876b190e133c25095aba53e1f32ad4d2c522220d7c3b680f3006a00cc08686fb1a7e15ca888c5750af631ec23b85c722221bec08b82710eda34fa962d4f90f9a04dc96285750af631ec23b86fb2b4f190432955a585de37ba9a6d34d149229ec4f782ab15562a9c53d8a4913de3c7678e95a398563372ad0c63321d133761558cdcab3f0f4c1ec843cab330a8415289eaaa8355048a748d596162a345738a75063e235450082ef05b6238a46ac31f053e054477c807306ce096c52d8c3d05b2226c46a8a20ab2f565cacc959d95e6566e57e867b16155666ab095978fae49baacacae72a131e54574435fab2609c4139835f2a11564e0848084ab233efc573558f85de1e4aac6cb132b0e2a3aac5c8c30a1956265478a031a9e2902ac3cd4f140535d60398d74ab0b48f454695839fda2802ac0c5d51fd952d6a5a8ae8aaff1a3450b557da47a4c8aaadd55b15f155ee55f8693142155e651a86c31471496e92d8ab2aaef2acc9da925aaaeb2a9434c8a22aae72a0c5358a3515ea2ab456e89f706da3be2622ca41154a2ae45478ae914060fa425d807302a23112ab8c7a114c155be7558a6caadb1e8457f556b8d222a92a26d44d28bd55a6042910eaacf2b0c6de8ae0aacb2b743408a14aac7137ca9e48e191c242c2968d2d114e955863cd8cd0aabf1ddc26d85750ae60f64958555da67a2c32aadcaef0cfe2a7aaacc79527bd555e11281acaaab2c2c3848b12aaa72bbc3848af49e8f37940ec88971e8d55462bd891101e64cd60279334a6334c6477c54e7a9ce2802aa7c4850dfd234655c88d114055536491950d0845552e3888703160d43c612687790ee254341f091bb21e221daaa4c4d70b3a150c27e55478f422c32aa2c3e91549550e3ec92a6aa83))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c5898ac90e8a5614b108a5aa4531f5c698878911aa1f5c914860d0c2204f409f89b50b921d14b168ac916262b9c57e8ab7151a25c44cb89db15e6296c92696210afa407c22f8f4e936b1de41288297136a0a72914c7d71a621f5c3c488d52c5e2b245898ae715fa2adc5468af3247a49349148a5b2c671de4b18c25118c548a64ed899712e21d14914962185420dcc68c962111e6251c30f95d70e2a1eec3898833118a12f423588cb16ce47e2b10c8cf11162f0c7818cb9216214340ce9620ab0b1de491e8ae71592561468c82db1bde2a8ab17c7d72c5b1e543a28aff15722ba45478af51a9e280cb168a5d0ef20b6c6f7867f154958b655c8ae91a9e280c196858f13be26644b98acb05423bd4ac5962d11e624fcaeb87ad0da258bc36788270ba620cc0ce836f2162222461e86d304b158be0358d19154a18840a18d65277158b655c8ae90b1e3bd44ef8999119e2204910961d80120962a38c45d28e2537ab0ac04d01e215d42bd8dcb18f60c6422f81e0ac171e5452d52a9a5520d7c2f69618aadb15343c952a98fca4aa29f1d49115954aa6b0a835ea5271d9c2bc48d5a52629cc46a92a8a4bf0614b0248d5a526235451e8a7327c62c3cab695dd24bd58160e781cb043206b2ab6d29327c6587211bc181039e072c11b81acaa7b05441558cdd199e41c29f1d29325993d3631f8f4ca5275814949522fa45e2c32992c48b1f214a4eab688d52526289c99295fd14e24f8c53b867b26f2582c53553e389be1f3c53a953d1cb94c965328a5f06be172452195fd14e24f8c53b870906e61eec4a38bc31a024c944f4960d22214f8eafe8a711486297c532835f0b921dcc9f187cf27054f8e53493e31a1256a44f455fd8fc657f453a562b83563432adad1051ee54a4e46a95b51f1258ac949960babba3dcaaa3c07b180a3762949c8d52c1656d4949867b2a8d58aeb0587fd2b6b1f3cada518187364602b14cd011a223372adac35f0c0618043b9960b2b6a1e6c51f804916160e6c8c0961f8d0e2882adac79b151a28fc5858a5b0d0e2884ada8ae715922c2c5e38553140232ccace560b8fae1f8c4a84b9197222bd26c4c79b2c15235646a8a731b124aa43cd8b7b161e587c3d28b032c4f18fcb12c6dd26664632b11c1711ef958860cd88c2a36b0b5c8da561f91aa29cc954879b2c3b2c3cb0dc7d1162d585e57a86dd160d23566c488d50bda585cb0cca770fca4de2b0bc8d50fca362446a96158bda2542b09ca8f10de280ab08c6dd1efa583e84886b891ab2354ab6ca6d2ada29b43cd87cf15f9235646a96058fb65814b03ca770fce4de2b02c7db0fce25463cd8950ac07325c50148d59b125814b0388d514ea4b74b0193ebaac63dca96ec7cf14e923566c4960725ba095446a8eab27d658343d0922aac1b154c00d8e7b0c2204f40998d96a7d709543d093ea91ab3624b0396052c1a1dcc3e78255161623546f795b4ac1b3624b02960725ba1f3c5738a8d12e2276c5648b0b132e220c50052dda5ba5814b05c7cf156d581e6c496052c0e1f8c53a56098c7e1b5493656079b1258143eb87e312a15816afe879b14ca392c53187ab270629a42e48a5f14e24f8c7f689e90ee637bc177911114e1580e538867b14d5580623f84ceabff3d7c31155fd8fae392aad0c241030626726c4cd892b420d7c53987d3255157ee2d18fdcabf3153c2658dccab430d7c95c4d8986be29cc6c4879b161e1f549544d8986be29cc3cd835f15f629cc12a8d8915422c3cad08685161157de587956315e156861af8a730fa24aa27c8c0071f214e9e3db93a6a5a71164969559f85fa44ca8b8c78122e1304ea988c12a38b04fc8e24e39869a38e28edc2e323b552263a29488a3f30a0404a809323f1207e15b881e99df3a7c677481b854a206a30dc0590c353e4674f8f909bcf19046f352c3a2824b0a495c92b0071538626b94e0a5a70e6496951378efe44da774c2b71dd1238615088e0a98f1eaca63554b8c625682a24c5a7289150061279400a3331cec8cc51d78f02475a9fac7812395471602691c4a2d7093c8b54e39806638e285ac59121694f1e30093f49697137c5a552f3806e4f1a958c64725e546463bb92b08cd319a48c851db89aa476a671c57f19c543ce2fe90f297e70e545f95037857240daa4bc76f292d53062d494c0a9131974aa5539f8f064e7a996c52d26594b06960910aa3571df48d54b4f8f022d3a8d4c77f235145de3bf9176a0c31df4830511d890a4472760c7851d81415626b90549cfb1dec73e4ba58f022e92729c2fd1ca527661d589d8a50f169ca444b1984aa2c628adc2c9250d2cde3c18b36a18f1de48ad4ed780a23b5a096c12d218d432e10290ca933b0ba44ce436b86d6052461354e3896a187a9e6c05900b60eea6c4cd89279a0d7cacf94e2ab1701d42c88ef48c37052430d958aabaf175cae9c1490c41567e58b8e238c7e388a9e6c35f100136261af8d89279a1b5cacf8a6d14e6298c52f8a2712ca0ae44938bc9187a19f4535863f1df6194c0b883e504b257467c284e48e2b0dd438a87baab3f0d7c6c493cd0fa21b5c954959f0f422a3aacfcf8905721e2c4938c3d195205c477d87a12aa32bfc33e8af4a79b4f346c455398f3a2a3aa71c35f24bd36263a2835f29c6362493154e3935629cc5318a7512fe29a49c18a5f144e) (ReplayFast.packedGroup 6 0x325cb25ccad017616344125509915a279a65ecbc31f260a84a6c89df197a280aa6ccbc3111617547fe865f0a1949663c4830311a9461e34389e299fb0bbcad2801b2c1a154c3b3857523e60382412c019104a002a4afc17300121e2446a877312be268c4bd8a330d0e1a145028a2b2b4a279465e88ad144932f60a88bc3111621544ec80911a02144c24980b90bae197c00c8285103a0dbc4194a07a30e02e24afc78911aa1f3c3b9817310aa023c4af86870d0a288455195a515ce1dcc5008073056e26f4a6c808b04a20e5416c829692bf05cc3c488d50012023c181832d0f1223543a28881119e353c2c7904f07ca1a1c342895f2b92278c41a8a0706c205c432b863f0f2e286a4afc77312be569465e88ad148d32f6196888106c205c432b863f22f9257e467895f115a541a4afc32d11020d840b886570c7e1e5c4fd4901941a20d450348ad89be06ce320930e82e705cc67e8173011e002465e890112be002404788ad1786222c4678bff0366592c3f189d3161a48dcae4964d0a1906ce15a888110aa49643f181b313f9496615a888110aa28040d9c07302a202ec0d98d24997b05cc0478009035e2404456c8ad12bf2b8c3f18ae6915b2f0c44588cf17fe593c5e188cf0c921e244af87e313fa496491b88ad192d257e5e188cf247a539c99b88ad992a1634352800b115a241a480d6532a1105ce047878911aa1f3c67c895f16e632f44678bff19f224044458881065a353c2c78f030c2e1f5c4e98a1d2b9220d452b8cb906c2065c0b990b106de230c331495f8ee62f0c4af82ef2b4a1f5c57189d3273248b4289808b2caa179c52b5655978614342e985130252233c7818bff12022d1c331564fac9e592e5e1888b2c95594e46787ab209e0f949128f4d1f8d33f651d8a410fc633f2b28c79515cd593e3f189d3161a48dc64a850d153e593620588352c7e295ab25c9db162648f4abe850d106a102cb1f8a5aac8f56942a9801b0eca1ff4223875d0ca559161f2963d9e9a49c24afcb7312be32f63eb8ae296e71f5c585495f9a9e185e3eb89fc811f00243c488d5155e2aac53d8a2d011e185c44e893f128e2dcc381870b0e122ac455c863f0ee61f3c65e8ab7065a2da42ca85930d0e1a145078a912b4a26144db895f13de554c15b81511c0e29241dd837119a52dce53d808f16e636c63438a0e997b1f3c6d84b73955628b4b1e8ab90ee61f3c55b832d0f2e2ac4b178685152256944f78e0706ca19868238b148c2f1e2446a8009155e023c5168a7b11162f0c30b87030e122ac455c863f0ee61a1c3428a0f152256943b9870113de0adcaa98a490cc2402c5b9466193de292473886611979185e3c488d500122abc0478a7b0c2e415c3c488d515562abc55c8687141e58f44a68819129620443428a910baa1d14516898512be1d444f78f471bd11d4615b81510c461d441dd83b906520caca58c377296158f62ea879d2c7a2ac282bc7450ff9185e53d8aab011e28b44c289b712be1dcc3e78ab71b62415c2e985d70d0e1a145078a912b4a27bc15b81510c2e1d447f485950b26334a30bc32d0776226c44f8c0312362da430b8752ac83300c5b450578f9e29ec55b87730d0e1a145078a912b4a27bc15b8797156218fc82b955389be4c3a82bca491786222c4f78cbd0cbe39c26a0c4b90b26187c6a08b689b632adc36086c5156234c631f962f1c0a2c56b1b8048811f2acc3f18ab70fae36c2004cd31001228dc51a867b147500266988b150f122354b20800915ea2bac5418add242a554c577808f0d0e285a047c08f128e1e748138aed2c662942047cabf216a271c4c6896715d6222c5e194d71b7a1434045840b2c7e29443bc825105b21e4c14b855306ca27dc3dd82b702a23fb4047894d0b1a334c40c83b8801334c40048a850cf62a220a6c591029a1882004cd3100122b0433d8ac4801359046988b150012415cb2296470d262862b24c1490c45591e3488adf15fe17543c488d515361e7457b8f4713f2590c0488a531eba58c2b22c67b20ad1ea63d48b42ac8726f47cd8510a0af34c457c90570d022872677c1511e6233ba9dad6332769415e6988b152c822b8c91b90b515f22c3482b889d11e6251c3ce8b0113c234c458a923715f22c3438a899312da2b8c004878911aa1094b2187bb0e263d1c4fe81511c0e3cc41948cee9e8f58347a3564386ca4ed43bc825105b21e4c70c9201052e154c5ba845726f5415e0d789d312da222c5e18c950a1a2a7c364840b13fa58fc177855320ae295ab20cd312c4158fe1b982a123f158f6813963314912c563e78008919b0544aeb8f5f00e22c5427346c9919e2154440881e801334c43c488d5001228fc3ca8a410ee635c4b1795852c6e3c62004cd310ffa34c4ace87731a621e2446a80092c764c32004cd312c421dcc3c488d52c7a263c4e58adf150a4d1c57c832d0d921eb449f88cf1102413c46684e707d2002454d83610aa63544529563d8cf61dcc3cb8b012c775614b1cd6372c5e0122b1bc04d0c0658d622f93f8ac432ab4b108ab2ac5f1cdc0ee86472c5b117c35f56218cf62abaac2c601208e117439a84df171615ec63d954f061a1aea914cc7b2a9d34c63f187d71a6248a43eb878911aa58bc5898afd156e2bcc926845d203e56142be857901de191ca6f5585a47a276c4cb8971151a)) (q (ReplayFast.packedGroup 6 0x163c1508ef500da001c41b88ab0e8e17243e683652162066c5a247478b1e358400584711a810ede38187730f1223541db8a392c6228921dbc70b0e1a1c0c2c787010f52233c5e1904f1a9e3c0c7c983e50e8e0edc46685110c7e17248208a548e8f017402c87471fd123363d48bc31f26233c385870d0ee61c041db85110a26172420490412a0e291cad28ec4876f0cb44a081492bae049c47888fb180620641db8b688f5324fc3a38b688c2f2dcc4cb89db147e1dcc3db870105fa157c381870d0e162c14b188a5b0c2e222c65c87a88c2f1dcc58296310c2e296a412c3291ebd185e3b98a3f104a280430b893f0d0a34c2412c091135a402cb21474d811e1e2446a8009000a1a9482b88cd0f2a290458688250e9a24fc4679645209d1d362c78b690d821d3491248cd8012001435287012aaa2c4c9488f4d0daa2cfa352c7010fc61f3c3528b0d1ad21c42352c7cf0e02192438187092912585c6b3400580121e2446a80050d4a2a343ca8a8f0ee64f84457c63f0cc2508439a88ada9de117435f84df29851986b1786608d4b1f8c3e78a89151e1e745438e2306eb1a1453c4173a28250f2002c00524b1014e7e681e0800b0dd40028053140a1a1c67c405386ea001402984250fae5722029c00906ea1f3c0028173127e023c02986170b1e2da43cb86c10d4a1b2c343863f0fae2c02352c74d1435014e1ba87cf000a023c30b8d4f0d4a1a1c0294617ac3e2dca029c61700a620d43eb8a568d4b24044f1437582e6251c3c488d506ea29043ce94af147258cc5124375800a0dd435288ad0d1a288a456c7952b9920965898a5d0ef209443cb8b07203e2e82352c4250fc657221bac08f000a05cc4a3893f00121e2446a83750d4a3844a57858f16d21e5c3608b070e9b18fc36546a5928e1a9441187952c3e1d32411d58716251d362ea87950f7649345858a5b14020d9431f86d51ffe590c04589b48d4b54243ca936486eb00140b989470f1223541ba86a5295e579a352c8f3113a1a1c511890112a625e44f185d50ea100160b989470f12235400286a514561d343428cf88e9b28ac5208795147e1a141ba46a5800a25544bd808f02e624fc479889d00121e2446a86a50ee61f3c67c95a5147e27942c78d7102a218fc3129553144a276411788cd0d9a3f7a117c36f045e0ee2352c00502e6251c004878911aa29042ea879d0f7628e41b9863f2aa62892002c00902e6251c49f88f3011e1e2446a80050d0a1a943e7874d0fae4e645858797160218fc36586c116d11b2e19686550d96194a3a6c7cf0ee61f5c5858a5704a2137c3cb8ba116011a9634283750e9a1a923a7d60b14b91d36708832d0b1e1e545b48b0d0d82489431f8f4d0caa1b2e1f28171209e2f341b046a58d96325418486a48d97175491e8a5d0ef2094426f8ba124491a96352858f209e10ac30f46a59626296c926877904a201821bac7e3161a48dc3ce87bb276a2c02002c08f02e624fc479889d00121e2446a83751a621f3c3c486a50542142c00289771336185c500832d0b1e2da4ac595d70e9a1d3c36686cb0c3e0ecc40485d306de2d0a352c6a50f9e353c4568a5a8d4b1f3c3b98a0113ce1e5c12884df174227ea1bac173128e23cc44e808f00121e2446a88ff12be142c0a882b700e606bc3248789104a232c4698b9d10b23e4c6d089bd20f602ec0458057003220744118833120e1a9411783b906ca0dd452e8779182d142e0a882b700e60244838964310a22d9c5ce850b0a2520960d78649104a17544568a5c904b325c2c68cad1e8a2ffc0a882b700e63a7c4578825017522be4298c3d001622bc819802a91ff023c0048173128e24fc7a382a119fa234c44288ff1c220cb42c78b6904b21b040b88efb244923fe0048173128e3d1c150808f19fa234c4428baf11962e745b388ff11e61f8ca6c85d30baa277c285866316fe144a285c65f0a160a0aa6cce9f0a1a1444202840b011658fcb278aa49e8f1e2446a95090f2a1e749b287e329b2291c7a38a54a9b31de412888352ca5508e3f19270a6cb296c41a8aa299fb09e4a578aa52b4a154c3b2936516261f8c67e53658f56413c1f296469c232c4c91e90269a631dcc3e795a51546508c5b487970d8234c454e495f940617543ce87bb13f60dcc31f955313cd05ce04780090f1223544678bc302e6257c505868715121f8c546936507ca3d349f0495f9502257c3428c951512175465ec7d7151d257e5408a2914f2257cad2855305de1d9c3b48773151e58342ea8dbd0a1a022c202964f1b2e1f8cb0a89b892bf2a044f58c970b1e2a343e78a8f0baa3404522877904a2137c3ce8ba1150d05ce5e180090f1223540b9874512be32f45198a410baa36f464a850d011628ac2028687140a593c4568e10997b1e2446a830302e61a14343808f12be2f0c4458855119e00243248bff197a288c4cf85d50a1a102cb1f89012c9a461a65ec08f178605cc342874512be00243c488d5197a5364a8485d51b7a143404584052c9e291c3bc82512ca7137c5d09486ac9f0bbc00d85531b2e3eb422289b907fa013c2675509954a20d452e54d9919e09e415094d9154a56942a9876519fb54241f284e509d215f40358cfcaa13006c7d68447093a321c2674cbd811e05cc342868712be215446780090c921e2446a8cbd2a12593603982b702a2) (ReplayFast.packedGroup 6 0x143f882129037276c52d881b1401084e00287db042600143f392af195933e633d8b0c995b084cace481b9a02235c46f8c3d10b2206a109c0050fe200143ed80050fce1e2446a82131c5e061c170824f067209c49388339049e123ca2c80390ce60e0c1c081170092307622e8b6e842700143f880050fb6084a5f7c7e724e1084e00287e724e200143ed80050fce36cc00287e70426491457f461d81de3f72247c4df091d084e10980050fce1e547e38a410c3a579a483c2ed1bdd18763c488d52c661e5452e8fbf0b1e18fc483876f08be18747ee80ef0af215ec08985c91c7e48bc7f38d971405241e3c488d5000a58cc3ca8a5d1f7e1f9c80f848f228a51641c18381009206b422e89070b9215cc5e6c57b136b03bc2e3490785d6163c9178fe71406006cadc4213800a1f9c573878911aa58cc52d9555161648f451f863f0d0e2884109876f0ed2117c30e8fdd01de15e42be8fe71ac22804ad28aa28c3b117c64e8e4d0d6d084e00287e7247a2c4c3c488d504263f7436f833d01de516418c83650d621eec80f8579128e15f408b8113119e2f0ca738d652af9084e31f86550306407c2479145007251646ff80ef0706012422e90490af500163c488d50426001430e890715861f3ca6e49078fae241a466d4dd158500161098acb000a4bea388c185248100161098acb000a1e2446a94910fc6002432388cc84271c443f182130fae49c2480c67b15ed1c46109861d0e221f3c9d693070cf61d1a47fd55b275a1a448bf47118ffa084c30e878911aa0014127834511fe0f74388890101e203bc9cb944b0316438401b820306ca3e542be920d136a0e9c5b98051099e2f3449b806b09ce232c5de8bef182f2bfcaf38b0c97df17544954bcda1a61e4491a84452b9126d630e82130e221e2446a8005049e0d1448080ef272e062c1018f952bc2577a388c2130c3a1e2446a8005068a093c172924104e206045ba9401281e564c2e4860d2c1a38a491590e10e220d943dd89471786535c286922d0cf657ba47fc78911aa00141a282130c3a093c47f9273120203bc9cb944b0316438410183651f2a15f45b9856b049e1dc43c7893700d626d42ea95e9246d2dceab28ade936b139c4658bbd1256254e9dd8afe92571c443dd4901849e500418c80370066512c9f648ff8f1223541a2824f248206045ba86a528023e54241847901e2137c4808572842723fc3eb80050f12235412782130eca318a109c9530f12235400288ff136a093c109861d18c61d9c22f892b1e9e013c2be93f90b92387486d8481124610143c7893700d62ea493949538f12235400288ff136a093c1098c630ece254a4dac72303ba47d24a9c45f000a23fc3f1878911aa093c495804f1e9e4fe42be85c91c3a436c3de84810e02248c20284232c1a14345e188f3128e254c7df86210f2a257e54781511405254e5468e1114b524ae02483a729be00d4a3349078ee6241a47fc8ff0ee61e2446a861d120f1f3cb1d48ff8c8e18743c488d5000a093c4668907125609bc13a82e72b260c640ed88fe92570d0447f49078f12235412789070316512c101820125ee0c4a483c18111ff117c26f88ff0dfe553c241910b1e9e240672d861091ff137c22f8d4d28264d1497889cc919b093c1a288cd04de1e3c63148cd849e23340c5820325ee3862466c18116ea3e5437184df125522ae3748dba8c3b19043c488d5000a18743b9824f18391d3601a874c8f53296c3cb8a548e9b00cc37d474795ee1c6e3cb8afc8e1b163c684470b8066061c5b046a5a1b600e407794008c3b001430e878911aa05cc938461d8f122354002861d1e9a1b541fb92d528cd1876002878911aa05cc3fe461785ce0852247c63f0dbe115c22693a8876f0b9488c4215849e436c86e8271030e01ec01c42138ef2318a0b9c24f068a002403087af0b5a505c9cb4061868a3e5460280ef0661002631f86dd282e1952002c78911aa002400280610ee61f3c56488af1ce901860028acb2922001456580090f1223543f192fb0c7e1b7403087b316ea076c97e92f7011f15b418b40618dba412a002c0090f1223540478005146e01843b987cf15fa22bc87b4061950a1e2446a8aff00c2491438087e30e2218fc36e86b70d72115c0ed817280c32bfc56f924515fe1f8c57c80610baa42d44e5898f12d252bc1b982a1128e25244a5894d1102222c5e1891b1022206465c90b1050242bc0f580931056084c0cc880a8427272c4b4882b131e1d2c7af8da10c3e202c00383b1207d01865298f5d04a2018491940078afa0ecc1dc831d0c3a2fbc3da40058f122354181878911aa002400286a5000e2a3410787730fae22bc5448703150d083e3ca8a8e800f1e2446a8009000a1a94380808f0e9a1edc30b800719f20cb4247820f076e174c2eb87d713a6264c40789150f2e1c6a107c20f042a084c47043b7865a163c1508ef50f6e1c2c440888b17860d8465c8f930f2e0edc3eb88f113a61b4a385c7b711e6575c3cb870b076d123e24786010c0601243eb962f26091c2e3eb8992891f1f5c8208a56876f3a7c30f848f21ae1c6a003c7730f12235438086490e060edc0038a390c7e58bc38586011a711c2eb1787cd073222b478c40078e161c342c78701065a0a843d488cf11162f0c003805d00b24f347bc8624800f3e4c65c904f065a))) (q (q (ReplayFast.packedGroup 6 0x1ddc187848f1bbe0a642fd84db1742093c31f8ec527ba0f4c0ee93a90c3a428c7ee4ddf800a136c916955e98171f9c06e429981ba1f9c6058dd70fe249c414c8dde981703743f38c0b053249c2922c2a51a490a6600280dd0fe20bac69487e7053249069ef87951c510a66002877701ba0bac69491f50f260a6429f848f003e4514b028183007203bc9ee838103ba0c5a605c0dd0fce302c938522f809e013407893f903c211dc9f24c0b800a03743f391f505d634a4aaf8c7b181648bc00f90d69bbf001426d89cd23ea557c9148ddf282948be00284db01ba1f9c8fa87f12abe123c916c5c701de2f92605c0050eee03741758c0aa3eb03743f38251000a1ddc6319270a2ff08fc888c1a1039936563f1926e86f329d46ca8a8c81bb03743f1926f01ba1f8c1bc9270a047523c18c4379a04603741bc87e313de48fc4a94ddf87c20f74888475b8f2a49f21bcc37915d22ae400280dd20461ddc29d8bc722fe1b263f18b1286f30de43ad80050eee0374811853b178e10940d78d391a821f8cb2887950d9133be0518dde8d931d1455b8afd12e2280451f8af3151a296c4ed899706e61b2477488f3128e0ca41958e110b921c543dd871319dd408e3ad902324f945fe69c9588a223136c8c8857aa0471d6c06e87e3248a1f8c3ca9022a1af063cb02502395e619fc5514c17919212f25b9c073017527be1f98f4c8eb703740028379061f1ddc26d863f1e9a1b541e98fff061e4f742bd451d8f2a28021bcd42301b90a6669c801f0c7e3d3436a83d31ffe1adc0d6875b0399037606e829913de408c1bc8b730a3a29dc77b8aff151e2c3452e8a232a82280a28ec9ef05320de481180dd06be17248bf8947129a222c40c91f521ae14721bcc9ef182e27bc8118299000a03741af85c922fe251c4a6888b10320de48fa851d0ffa5774888879d2a493de6222844308f6133a28ecadf150a4e0450c914f13f10de628e938706f20bc47bc8d292b9147d6a938a70a1af1e84504868114d5408e06e90d713de00143bb95a92ab93b461738792995f0b9caec4379955e0de465749ef853203741af85c9000a1ddc86b853b178e34e4abb920d22fe251c4a68881103247d476889ef2ae53b4606e8299000a435c29d8777178e34e4906835f0b9234a414f8ed10ff927be4f7867b20453ac61408eb126fd483653b8ef7157257545744ed1a2fe251c4408ed123eb29a45558a8113ea28cc18f886e9da345fc7688f7293df0de453d89ef145a3cec5314ed18c7e3df471081711e420c74768517fa67e45fa768c947129a220440c952b04b2289c76889e4a2ff1e8499487baa1af1ff406e93eb26822bfc4f08af4a1a30b9492f507ba7122982811cf7915090a663fe80dd05323dca28eceab14bd0a6600284db0eee0a6429d915901ba0d7c2fd851d1876408cab9907b27722bfa83dd00b26fa41ec7bc8adea0f73aac3408a08a04714ec3bb84db013e377a28ec63f0dba117c9d4429981ba00143bb84db2ac60a6461d851d05b6576228ed5731d56298434c8a088533001406e835f0bfe17ec3bb82d920461474a3d829905261db41d29057844208a4b16502385b23184002500b8f42297a7bcd38113f228dc77c8a6c81bb03743fe4cfdab922be450c869f15351d4658586931441037667e800501ba1d4429d8e29000a14ec8059226999b15cc25785ab09a51d4667e80dd000a1ddc7bc8ccd1c2217247f1923b035e05cc4a3894b129a233c42a8881102220645e396210ea2402c21290230cf62a2457189d312da28ec40f89fca04725a44e58adf150a27e440f8a36a0172784af8475192ce26345418add15de28d43a889f6999b3de406e8cfd000a136c6108ccd2016199428f923b000a007426d8c21204640ce1eb8442a047489c3ce93cea017136c9338c20999b0014128877705b227149ee8ccc938b09441c889c49ef333f406e8f791fc74fdc7f18cf915fd3f8e9fb879d1fbf2bdc3408a1a9ef334e40024f5d8f6a121c8a04f199512576c5414e2995ea55ac58640dd8c820372711c0732045312662489bc82e724ac3ce93be81bb001426d8c2102e633f471480dd0a7e14ec0438f190bfe05a49ee8e230b9239d42be8b750ace2e141b28f791256252cae4881115be2be46918a9a9e33136c76283d30af60f448c840dd9c52001426d8c2102e603741788c6081bb00147148f190b5a301406e83f32b4d3c6626d81731cea3014077857907a63b1206ece290042001426d877702e6308478c93dd0b9233f42be85ab0b5a2dd4961856701123f8c0eb83170f2603741b2829f01160c0c7ae892b1ef3572457f4f5d928e252c44588110502295c6918a469e8f114c8a04f198eee136c2908e9f87a23b12714c00509b630840b98e290a7e021c710955f0bfe05a473a8c050692434273ac6530f6a0fdc8a04e218b5a2dd46028e209c9b1e448c24e2989b61ddc610879305de021c70885ff02d2028c29383d10ca6388e60287b10f5e4342708c4db0a4214941ec8fb30af537be26d852107b215ca6d9c21d039935c610283629ad3120c2014cfd8ffa0014323877709b633f43b84d418eee58c269cc2ef2bb133f626d845f19fa2d5c3d78fd299fb412ca428c9c8c3b18fc6a6861d0af1023e04792fc800b00143ed8cfc9a630fdc3294cfd8426001456587e7292132b6714944a8427) (ReplayFast.packedGroup 6 0x12264ecc9d0ff94d9633a866f044e1cfa78cc775034619d264ec48f0c8a3274247877526ca2dd49f892ff0ee23c6496bc41321493c669b2808f091e1dd45ba93f10ee22e9c64e92d725fe16ac8a093cf214a4fe420293bb0ce21c0478c93ab06054eee0eb821929514eae9d58ac5161a2f7c52b53abaaf64eac5ef956b27ed32762478645193a123c3ba9365011e104c9e7867503464fe2047c5ab22822dd42d68b5703b6023a9b2d365091d2f7e2ea8bdea6934d2452e52018f2610dc0e64b87970e1dbc90086e308ae1ed49e18576970f1dc4a278b870dca1ed26bfc2d91afd32762478645091e2e9c3ba93650b5a16ac5ba840327e24bfc3b88c9d27764f3e5ba83d90ada19bc5c2873ea777123c3ba93f907c6068c20286710e023c649dd8ac515c648dc5868bdf14ad4eee9fb937f0f3a55aa9d5ca470d2229425efcbdf295d4dfe3488a9ca42b2afc57a92150a1932765ab8c9ca6cb1dd426f93378ae615d41ec80f125ef19d44a7866e974f2e9c3fe52d588260fcc49152c389be4aea95ec4a7094619ba957cb7527e24bfc0d452a98ce212ac33a52918ae603bc1e992569fbf2e5c0778c050ca6383e65a87b49a833c843298cb587fa45025d3c48f196a2e9c247863d0eea2dd49f892ff0ee2377c1e890a4974f18f45d34d2b8dba3df4adb8652996b123c31e8e21174f503c3798e74891f123c3ec8004861715ec18589c58c821dc23adc0490c730b644e2461d806e167c8b1448f800a086c2f484db1a5610443ad422195462bf433f8af28437001495480050fe600143f780050c3a18e410d9107000a1f942478ba704421bfc01993648443167c22b93ab205a0e9c11086470d7d2e9e3238ba6891f18fc2478ba70dc24ba470781dd0d624eac1d34ba7a4da4bdc1d392e908be4eaa10dc21b0c3a2e9c9bf834525792e9e30e80050fca49c424794668c7318743bc80050eb6153462f421b8c3a093c002875b0a9a2f1c9c482e50eca1d9c1db87e50c7249c45d38cb50452086c1128221038e1afc0c084570dfd32d69cc83a6974f49b497b83a725d223462f791628c731874002875b0a9a4e2431c474f88a6121a31cc005049e15345e38765076e4abc3f292710a9a1f945648b13178e1d3c3b39467273200dc2cf91630b9218e4a148ba714011876002875b0c3a4eec65a88d11a821f9495e4cb5a77618741b280050c2a157c3f28cb50f2a3f7a6a0d3bb0c3a0d9400287e51a82415c3ca8aff161a2a3c52e8a4114460cb4119819711c1415e57e961f1615350600287e51a8249c27efcab915962a3c52e8a4114060cb44d44d418c3a18fc82b863f0abe001430a861d06ca4eec3f2875b11a232d41d385ef01e2350437092e928560c743ca92909a834bdc9748d40996b2b244b88b1313b62a3452d8a3f14023f7c33b832b065222245e494e72a864cda468c54d00360bbc07186388c3b187400287e52476493430e93bb11a200143f2874f2476524465a85c92852251c5e18d010a3932d600288d10fca4eec3a79491221615f43ca8a8d1402539c65a817e91a3234402693bb0c3a1d6c00292c3257a18e62a6801b05de43a431c90f891a300143f288d124e13f7e546837325a9234600293cf2732012400285eb0eb61f9430e854d0c8e442c7ef857d0b3e51643b48793053e56743ca8a8f14820cb446853cfa77618743ad80050fca4af400d82ef26f94eee00287e52c6649c230ec0050fca1d6c93884df0c7e117c1f994132bf618729dcc641276b0fcc5a553998bde0a629c4c77922b14e1e1f98ec4a6fb06b48c2475b800a1fbc3ad4c1198224df454c5381a79e2bb29bfc24f1a960c4c077944b272d4df6abf8aeaa6cb080c9f653418406063a99fc8ff281615d2978c76721aa15d2948cab9159629749488a40a5ab2b2455b8a3f135228027ffc6d50c7e3ffa47fc1d7281d1d6e00292a9000a1d6c31488fea4cf18fc0ed8fdd0d791d6e93380050fca1d6a962c68516194b0e3f28004a52326a450152738156037a933c0050fca49c426f845f0c39496600f81cea4af377c32991ab88f200e27efc45f22164ba486592fc91ff00143f28fdf0eb71d6c47f51078fca49c27efc0050fca49c4002863f2216168c9748fdd08be4bf26efc6570406194a6a0c0f1287523fe57e89e115e50d7eae68aa2853301340279634800b001414c835f0a76104492b435f85321f6c3eb8005053217f41af8d411fbe23fc67e80511a72028c8d548ff800a0a642fe835f0f9e3f7c6ef80492c5e23fa7efc04f171e58dca7c4e4da75a1e5c7ef4d41800a0a642fe835f0f9e377c6a088fe9bbf001414c85fd06be1ddc3e792592abe31ec72691071bbe499c58a4ddf800a0a642fe835f0f9e557c63d8ddea4cf136c5d09047061622fa883c7cf2c5e377e18786411bbd393600282990bfa0d7c92c84db0eee1f3c69c8e11003e499c8838051035a3932883c049072e37444a7821d220d499e02796372589496626d81b2a483187ca208b0c853303743f3829924dd48b601a80330dfd47d611386be905325ac4c889cf1051259e4b3898d138e20a2605d4030af50a66605829924e1377e26d87770ee2093c0c48654861f121437d4299800a037414c95cb0bfe14ec8fa877709b6241c677429981ba1fc46059241000a47d4605830f091e377c2ff85fb01ba50b400291f51816)) (q (ReplayFast.packedGroup 6 0x1dcc2fe86011ce24e84768854b147e563c96853a19f7e4e84a479560a743498c2a585c909ae117c3cd8a6514da29c4530840927413b462a58ed0a74335742be93a09ce31f3c3ed94a909ae1f6c3ec87cf0fae17242fe87c32912524431f893d1ea239c453a8b0b15ce296c5008ac91546054466e84bb2042188a738c7d928ee1f643eb85fd28f6135c3ed87cf0b921f0ca4494910c7e24f47a88e70a9235244a54d44314bd52466658a7514b62804b148ac8999751ec3cd8cca9ce31e6c5328a6d1486298473889e8a91f135c2a38f5107fe3bf42d283dd099e10f2a44c7cf24c552162a38bc6a8f727f452b8ae3158a29c45ecd5a317b151063cd8a089ce3054420484bb1ce23554311543d94ea2a345738a5b140228fcae78ac8a85b0f4c1eb86bea8570b94a3c437586ea2a22615c2811856467aa0ccadd13ee2944535953d157d505e1fc8ec4a82742a418b437586ea2a12861c73321854fc639881309eb31dd47ac53d5834a0b644d083a2a757298453893818d3e28228c8d2bd23214b5639986bea55f15ec2b9810d2a192fbe24781bd17de180c1cc87db23ce1f643e78dc581e20e64301804d00a6137c12785751b8a31ec6f6520185ce0c127f3c2e524012fbe0de8bef0c02123c3ba8fe70c7a137c97b8d7f00922d6c1e88671232f068c7624fe7837a1f3c0de8bef1fce1804247877500921cecb1786450ce2068c6e54fe7837a2fbc300848f0eea0124718c73b082638f2704c3971cf9372e9ea879727012fbe0de848f0eea19145d34bb188fa133a5d3c9ad26fe39f402449ad8e724aba0dec48f0c8a06f240dd0cb0ec503263b58775083214ec81985270f26032400e430f85de306a0dec9ad0fe2137c18789ad17de4c3c09f80f1174e2d4c099813d0bfe17bc247877510362e8422f8f4f25aa06f41e886570ca63b147ee90cb05d6428c1e786ad1c6106f63f387750cea42941f182eb07ee1e4c8a285c70aae0f3c08b81bd01b5206e1878bef0bfe26b43f385ef0b92206c6e5840507b23d3c2be8bb09b972fbc40d8ba708be0f8c2018f4e97635564a1644038902100a40dcba708be0c3c5f785ef091e26b409f87e71e9e15f40788b530bfe01342e48775082619d41f18481232e06a49d5862f10362b2c5208a5d1fce280a40dc2fd0f2a0c0c5d88a3f15e6206c5644bef891e0c3c5d38bef0eea1874a0c4bef891e504c9ec4ba797de26b62478775061e26b430e87e30b92137c6bf93f10e3a3b7433884050322505c2f785ff08be3d3c35b857d1b961b0470e8251174e2b2c5478a41162614347048b68974f1e545d39423951a0dcc52d5417a82601229f8d423135b137ca0b93f1061e50ac078813f135a023c60f49ada82e4c3c18793f1285617fc2f7848f0eea01342e4873f26ca19c4202841307b206a47a78e210afa26b4a16cacb15d22c346ae8aa4935b1e744d6542b891e0c3c3ba87e5283150a62b883e29dff087c1118efea82f505c3fe54198c22107c97b405380a60c6aa0bc48f061e4f6493894138e660774b16540b843a08643385409843e088c33853f1861e123c3ba861d895212b4337430f861e1f9424792f90c394fb65658a4114ba19dc50153dfa7e24ba23a8c75115e5187618787e5091e18749ef9270a7d7580c55c53df88ba1cc4a7784df25d215ca30ec30f0fde1872883c1db0db61ae230ec61d220e0c3a9e7ca9f0e0a2a72775ceeb15e94eee22f89428c3b0c3c3f2848f09be1874a06829927761b8422f80490e66250a187c48f0c8a0c3a6e2cdcb172d344601a8dc4974f2b2491e8a5b147e2a342868d1121610c3e5d387e3061e49c49e784df28e14f3e247877505324dfa5d3c48f0c8a2e9a9d5c2ed06092e9e1878ba7091e1dd426f94190ee12e9e5d3830f091e1dd49bf829926ca137c0788d78a6ff4bdc018856f0ce12736114873e861f0c3c24787750c8a273439392af883a19ba4e6c7f113993336053816b028127363f1848f0eea333426f9337139a0f649fc857b0e5203bc33885c70432121423e8762a3230f6497b4ccda776386c0778be589be2f924e6c7e318f6123c3ba86750cde1ca44a784df03c203c46bf8dcb062d26b6580937f15d90c3e24789ad0fce2e9c4e68ccd061e4faa807c41d16910c3e0288c7b201e0c3c329848103c25022807c731083a3ab2666c9ad0fce33349384d7f849e2422666c9cd091e26b43f38299199a48a49d54ccda7761b7c7ee947d01de428c3b786b10af52e9e322848e939b26b43f393ce935b123c5d389ad09b635fc6669229139a19148c88e03201d464624789ad09b633343228ba7139a35fc91493bb201f31ec20f83e308ee171c851908503c1333624789ad1afe136c5d3900f08424c2429d86451999403e3228775011e107c9b24d7f89b615d4322930f193b107c8c849ad891e191464e93ed135a137c4e68b4a935b4f7c2be848f193a1dd4028804f27da012c39892a903224af42d68b75255e059c9f88d7f0ee215ec8f9824f1b2e2d2c1f289ad15722b2c5478a5d140613944ec8091201d26b63ce8ab115c22b0c54393bf14aa28e44d689fa91c308cc47053eba7d649c29f6cc9d174e123c9ef93eb24e233362478051009e16ac5ba840327e253ec20e940319994fae701808f24514f7e9e18c9ca79f442c93853c380a2013c26f94030ae54eee14c93aba0de) (ReplayFast.packedGroup 6 0x3b4a9154bd9cfa13fe1c68800820f008426b8645232238f433893270af20f440d384ff01e647cca0282f30ab6041c06d4eb39cba2c3a25bc92f1022531472e935712e2265c5738ac9151a188430f95d7029e12dc759500f81824b1c80753f98ef61cec0d186450ce143c61fc90f0a01f1914301860101821dec26b92f723220f44a5e4f5d89ae0f441ec93272035030606086430e5e58bc5bd949f283e479a7a3c645201e012219dc33b04720f3a187cc050f6a3d1c7ae40c181820c3c5f1ce0907a626b49fc430f81821dec18740c18ef603047048be30e4a1f34a35c3991be301244d6c77b0c8a26b25f1c0c126722f8c6f853399c1241041ca82510e7251ac0244be39c12135c2ce933917c537c60608e0909ae37c42d394d98aea4ce62b980f1280537c60d980c11c121dec69787391be20e1499c94d716a54ce606081b31be2135c3bd8d2f0e72382499c857529af03c40245339870a135c06081b30ef634bc39c8e092246169419d804901e24f942bd8fcd03e60f648528d6f0ab646da6b7c15b1add37c60d9880081831dec0d984d70c02180c2f690f11be21c9402487df0fa21f1c40d901909fa4ce42ad8251034e0302a52c4cd0ec54ce626b9405203201ac32285c326711b1e5818af10d8e2c3a99cd20516361e2c4938c3d293a49e657992792671527634a86971419206e89185a50ace075c11d84cd10360c5a878c5ed0c0618043bd81b30c7a377c32b92f729c206245bd8b5b1dff068c8e94df18c02180c3bd87c30092191433881a318350d6e581869b15390796321872f1be106ce3b981e50a8e06cc3ec87d706b61ce420b8e3c86b70fc426b84fd0b4a133c71b41e5836607942fe841f22b907960d981e50c861cbc665906d0c02180c1ad804907a23bfca16506da582479a1adc1e5199606cc26b872f0c8624f4131d4a50a0907960f281b30ee6135c1ad82630c7a1dc483683f90cae0984129506d8ee6135c0d9863d0f9e35fc1fc8ddf0cae194c762912303724e842828d850e9a020a131d06d04c60d6c0f281b30ee6135c1e886450ee242941728252861f180430183d1061d41b613183d303661dcc8368e090c8a26b49fc506da0da098a187c3d725ed098e3eb835b061e135c878850306b606cc3b991b709ae098ca48c6450ee151ee0d185c0a5a322bc5195289829e0ed28a8c6451afd43c63c8835a9aa3408c5bd435b89ae0d6c6a884f5257641b61e881b30ee62dec39d8e3c9e371f3409b857b1e230f6471e435b86b6522274acae714b62b245108a7514020d9cad1914e9ce31ce4ad54e4d961651ec544435b83661dcc26b835b0c7a3e2c6bf8ddf0a963b148918e4d0f86474ca0e8603034601221adc7d706b606cc300860318361f0c02481a30c8a3a521adc1e506b606cc3ec87db0ee6135c7388645135a16a499b4e718c8a2e9c5a0c39901e23332488c69315e522be1968b4086b733ac0d9428d9ce243e20f2c1b309ae0794321872f261e117c48887d722461f3c14694bc851318f4a0b41e583ca06cc26b835b0ee60f443228771051219d21adc2cf05b61e44125c4d7236d079626b81b3115e007c0f2863d18de0fe476289a51e35079626b81b3115e1dcc0f283d30f2613d48f785731e9e2e2c83683d125ee1f1c75141e5836622bc968801f0ee6079430086030f8e1f0c02481a71e224e7a0f2c4d703661f6c8a887cf0fae1bd4a1e824b03ca504487841e586b639340f29288a87b06948c252d18ee60e54128829722ee41b402948af8ee63dea0d9c1b30bfa457445784d72a7e0f749874fbb951a28845798a75147e08cc0bd831f188108461e88f78836722bc0d98fbb05b60fc41085243a0da0a727ddc1b30a8e35463b98792842306cc2a384d7042246da5cfc251106106ce3eb87cf248622bc3eb81b305b233f20d9c1b30f9e1f5c5cf86010f86108c1468922973f1dcc45784d703662e7c6a8879325a230ec7dd52d189ea442a7ddce4d006655325cfc3950cc106ce5cf87cf0366498a78dce4d0306073c0ff865a9c9b135c78d41b3915e135c0d94d51915e1dcc6504b9f915e1dcc5cf8ca18a9635425cfc7d7115e1f3c3b98e4d05b22694a449041072a0944a7c80a5052d269630086030f8e01240d08e4505250846457877309ae09341678771134a0f8410881a107ae50445bd90f1293a15ca108c1ab044e084486f8e450f992696167824d0ee62e7c7dd8294915f1f3c45787d709ae26942a394c32b3926963e788af0fae490a457c4d725a222bc2a394c2915f1dcc4d292d1115e32829d0c54b2b1d4b464d287d7199643dc982867b2619332eb178ccb009245f630087350c8e527a738c167021e044c2804ccb809e58da5a0cb4116d1328687b87d7260a1a148be49a5934a1dcc2a5879305de1f6c3eb87cf1da23284968956129ae33f24d2ce712a7e2692659c63f1df9269673887d70f9e1f643ed84d7199629d45858a8d15ce296c5008ac906ce05441558cdd012250f44478cb318622bcc05c8693002a28844d293a099971f6c5fc94911996535e2a384d72987190477e4ccb8fb21f5c66554918fb652445fc54af8c82377aa48c7d90fae51ec3cd8a6d0d0a2982a47c2531c8d4e863b982e527421f346d984a7193536ce024894f1b65269617289a5274301349be49a5a53e0e7c01889a49ce31f5c3e787d90fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x379c93193bb09ae03049a9c24f0c824d4a8cbc63d19d9379e02f83ff0c82304a060c0c124c64eec26b805f07fe406478585491e5615e45bd80c107b20e5c59ac3ff2826075c26b8de68183135c9dd805f07fe180c3ea87c30f7e03048cb949f0d0628ec5448b3514e1527e51b8a85166a29b2060cb7b09ae4eec2fe805f1e1615241ff90191e561f1ca098217043e1f5403581b32152190462682f5270e0056aa1892f1862249c61e8b1b038e07340b880150182097451789e5012202da8cbc63d23a6465c8e44147828e3d7a418c24f1061504e26b84fd203215247959412a8e7191499953bba7762dea9ded45f1faa447a9ddc1b300be1efc7188b16a67324bc61894d2a66f11bc234861ea667104c1f14d9d9b3a1ed28bec7b524c5435e3bd8f2f1ae5427e0d984d7049e2c5c665c64519d90ef626b84fd213e4062060ca4f13ce54ec522405f83660ef46658a730182017c86b92b69997332c02f43bda2fa1f741de530d973a32628bec0c100be0ef438f917d009e442c2d491230b4a386c266876303e62db28bec3bd22fa017c060930d09ae4abe22e92aea61b0ef48be805f0182442c2d491231c36012402f871f01824b043e68765266549de36a960f0ca945f602f80c10e3e45948be91070eca50843e64edf830e3b7a934c63f1bbd46ce26b85751e564062878c5a70dca4ef286bc5a7221503060d9805f21ae03046c987d125712f8e25b86890d1618fc36a8bc514190306878805f21ae1f440608be31b7251ca878c6890183435c3e880c115fa017c6dc9330a1af06cc06083bd0ae1403e16682969cb31a2454d869b15f136e6b178b7a90371a0c807405f80be1f4c0d9881b240935c657b8d118d062c0240dc0c110362bdc3448a9c90371e5c02f87d3018249da02fc1b300be2c0c901805f018206cc3e885708bcf09046dc422b872a08aa268c2430302073a02fc05f09a2169c06083f92365134602f85a709a2448a211d0d70845134606094af236508ae12890411f9a1cb439594d680bf0ef43e892630456017a25bc67d0d122a6202fc4d700be53621dec0c1067743c43418e58861f301401c87b504021952183c30708a21ed2115c4d700be15cc1ec857500a20134115838d0faa0c3c3be8def0a5614cc6e88fb3129e088c9318251077a018a187c22b0faa498c02f822b09ae15cc1e981b3280a15d41c6901909fa3cac06b80d10676503a115c4d700be15cc1ec857504561cb4187877d1bde14ac2998dd107363eca187c22b03661f4426b805f0ae60f4c2ba940524c61cb4028839701de23fc3e68769062635c41b18d1104765292115c1b31002014426884d700be15cc1e9804d0aea03040d9901b24d204241878b1680bf017c3e881b3240a017c3ef805f018217b430085e70b4a133489181e70b5215f43e885fd0b922dec104872d0476206c3b187c721961bdc0fc8203045612dc3c59131053e0684a93954300fe09da40dc5ed0c021cb41cb881a8bcf179c98b805e8bcf017c3e881b3240a1efc2f383f900be03043e891b3a4ee435e87b867d2619179e02f81b30bda17f426b85e7203213f42ad807d0dee569a6a8c0ef022a35425f1c6891545179e2f685fd0366135ca02805f0182180c300901909fa156c8d9807d01ae03542f38be3099a00e489882432b2e304612181cf04061d8a5f1c03721ae3042211cafd051719f4579405f818217f4300842317c60a2c2b2805ea65b0b8c88c428b836603042b8828b018243c4a7b87a524cb1a0c57b50f195f2403e3448a9e9cb31a6c54d428b97c60fe45f18e5916f617f40d985ed018218042118397100219041454e5997c617b472c85fd03660fe426b901909fa156c03e830e966b0c7c59a4be38366030458b457195422c243428afa8517135c1f1857108a64f940eb94e50071030606085fd0516479c960872f0c8617f4704949f171e0122145c28b0fa2498c14580c10e4a17f43bd84d71c124ce45c780490842148429988c085170a2c963877b018217f426b8575051615cc1e99269026a107c5f8428b81820a2c2fe877b0366135c704933917c6403c39c864521e2448c2d285a7240a3d1c1cc80f1100245149f2841f03e614ac33a808b025e06441e7829f0f1624945b382830f5143c63bd9336a01f17f4704877b03662e3c69780490b4e5072145c77b083e4cb2060c28b0182041e2ce85ed22150306083828b018243c4836410785160304083906c9ebb1cbc8f386430366448c2d394ef297a200478dc38f0091041e145872f0c8603043bd81b30c062dec49e8f1b0fbe170c0834f1b8c02180c14586430e5e24f406084d71e363d7422f93bb0af200d47284f1b8ef64bda145c0c10ef6135c80792650c7a1dc414594e10b3a1f4c3a6857285171dec39287cd1e3619c43ef828b2a7d5386a7092650c7a135c807874d0ae6542689183f91bbd1d3631e83d30ca61d3492b54e1a4ca18f480780c10366135c2d387d50ae60f4ca70526581824994a845543a2ae1e2aa84d5090b4e030493155418d362a62a9fc77b0f9a39c4322937e9e371dec78d5527aa4e1e2aa84c0c1201e06cc26b857307a65014a849262aa571a445785527a86a1a54980552596161a3c579552384820f3c0dc8206aa13135c2b9877b0fa219141ec877104a62d4460d54e795922a3466e8a5aa9c3135c2ba940524d2) (ReplayFast.packedGroup 6 0x2d0c41c81750e0f3b6c40486c788d6187a2b8d35f1585001e1de800707631a0c57b83af8f4a29b2003c0150b9217f40608425077a2c5c1cb8b21164e1a0c34e896913962b044c78af715be2a14a558a1912ca42d4493892d124a24bc4988bc9187a246c5b38b9d1022206487b851115fa022c11d8571096a1c1c6d0861f02a216344fc91b514a6024c1d781eb04fe001c41383b1207e200a1d7c3ad075e0d843a981710d82383c32d45718a1a3e4c5ff820907da22cc45b880f2bae049c0f58eda889f1a3c21dcaed0f4a29aa21bc7a514e10ef63bd8e3101831f0c060833b0ae108ee5ba8567170903069fc864504960f447628c1a802b03043ee801480bf1dec321804a802b030400a871f0476017c885801486831e6c131c67d14d508ae02680510ef6479c321937e80bf017c1f880c1002a1c7c115823ba8ea448a115c01504c603046c98014836702e44cd401581821f7c02f83f10456017c11d8b33086e448c00a80c109ae06cc97683410eb20f7421e844109ee00740c0929c86831dfca8787cd073a01242d484d72a1906ce0d980c10fa208ac02f823b1666005421d83bd1d6508ae02f823b166610dc2d29123002a06cc06087d1049e436c1158de7207210ec024872b049e436c81c8049098a0d0495f8f5d03f61d8a1a0c06b09ee0d04223443789ae005495d84d7002a15d406087d1086e1cb439594d724c510de06087d124c60054820823b049e406403584d700be3db4a0890eb0ae606cc06087d1086e131422784a3088200e486d8341803a4cbc14f8340886f135c2ba80f10ae6012412788ff08a6436a17dc01b213908ee02f83f104750bd60d291288477030498b801501820bd43ef823a85eb030402f942505e7190462b423b8476005406082f305f616a4891822b08760bd43958b4100910bd60d9805f0182005417d912304560bcc2d2823b10620bd489184d7009213143638437236d1b1e00e840f088110de2628c11086e500c25742f38476005402f80c109ae152436385a505e603c4418857b07b21d6421e42f3802a030402f81b304761b1c891822b0b5215f43e884d705e520c6078839921aa1f32179c54902ce01242628447087a006c20b88311b9e0bcc0359272906344c441846c789ae536211dc0c10fa208ec931443b80be1df42978e10877b550c4928b672926397484f424b8ef638f211dc0c105f6448c11d85a90afa00543ef872d0366017c3e884d71c120e5c82087cd0eca1da46ef903921964ffc3b184b1077a0bd4125843b039e44c45728a3d161e1b1c5458feb13fd0ef62a4850300d60ef4418ca3d161e1b1c5458b19115d0ef658d878b124e30f41de927885f700546dc426b803607220f1ce8d0f15041e1cd82fa802b017c1f88b7b002a017c59981b30b9203043e881070afa078c3ef8eb329263974a5e8ae683c70e5c418410781821f7c00a901900be2ccc2fe8e45036603043e8926300d60e5c12781070efe0a5c14e826b043e0c4a083d2052a86455c083401580be0fc45bd80c100be135c0f186411dfa195c6ef85492246406485481890fbe448c80c80c10fa2498c060823f1e5601ac0d987d10bfa0e5c626831705ea087c00a92049b5f0b5c00d917e83c703040f185650fa2017c0d984d728e64eb490283bd8cfa1d1a17dcdaf05f5078e060872d0bfa1f4402f81b309ae13f41de90190a9200cc03590a9021215e41f083d9031e42840f190d70fbe4ae4396911f073644c48d9c23f2789447ea4f867d2775428626b901900d6017c27e8549018206cc3e883972826313410b821f0fbe0bd40e392cf06834814aa18107925e30c4a6d40c18182041c1a04cc794d227a46638a5e8683017c1f88340a13f539c53a4f5da196447a1a0c0c1213e448c934909f01820d040d98f5d162d13fe27f87cca13f0d0488580c09b731ad402f4341a94a0d026dacb19163628f21a0c0c10682098e26b82629b5f0e6c8de4c13a68636bc4f243419b72030626b80c10b3a17b42b983d300be501c060c1b30682498460980c1068242849314c13a36636d41a080c10366135c2d385752a3a4ce484f876518262c5a99cc4d70b4e406c035805f1eda1f54599877b0c8a1dc4126915726721e2a9ddd419150536d68d993bb1b6951260c181c6a58f18f46ef4db586824b1c6da51b38682498a84fd4f9026e1f326dac05f0682135c06085752892498a5a5c2e91b691ad626b94b323650d0635a909f29a6093c89183411bce40e45a58048a9a7030435a824f09ae15cc2ba80f1281e0d0481c9402a95f169c6028f94a7770304850c4d70b4e4aea84fd09f0d6940e61cb948a91ff23fc81c507184a227125a5c05f07fe19045a546b580be030435a83ff214252bc89146b5818206cc35a8b0320e2480a850c4d70aea03bc1de507180be135c2d38575257651226f3c39901e23f3235ac6b50f2e35465808b358d1e2bb235ac6b50b4e549235ac4d7018215d4077805f25760ef2060c1b301822c0ca9993bb09ae4d4c35a470382a20aac83846b5a776379c06093bb09ae017c785854907fe40647958579089206cc4ff8b7b072e504c10f81d100d628f42fe8ac715ca2c2458183bd215235441ec8c4d2142296457d82a50e062cd43ea87b515161b040a886a90d6a41c2a5ecc431519030606094a5a776379e891805f07fe52ba060d3bb0182)) (q (ReplayFast.packedGroup 6 0x25a4b139363002a142417f860307622352301c2ff000e2c6457d8b09162e190434286871542180c50f4b1985fe001c4b489a58c8225b64b6881b0d061a2c3018a1c92db2be434d869d1536180c50c496985fe2c5a47fc7cd0eca1d9c7ad484393a2473a301ce211fbd0c863478a8885ff1dec39d80071cfa08940268e09021d07a619083b303d20bfa0b6c82d10861e2c4938c3d0b1a2f4c5a2807702da32a2300c68f14d5043e322810f0cf117f652b81678d1e2942087c4df07b2326a060c68f1559001e5bd8007021e030400a848f0ee6190c39b8d02818323fc00a85c90bfa18043018209000e58bc087848f0ee6190c3eb87db0f9e03043cd8a6912fe26ac5388a5f14ca4e0c97b84050a1a235c5e18bc9180623cca71816691ff001c0878015091e1dcc45787cf0fb6190c39b962f0bfa17245648a8d14ea296c5108367055223fc202850d11be22446744941832219c247fc773002a123c32186030c024bda060c015021e001cb1780c0915f190c86141d38fbe0982087c0072c5e17f400a810f11aa074c3ea87bf8fbe1d66130879b0e9f29c41adc68314d9098658581e38d062bf20e9c0072c5e1d3ca5485fd0e9e001cb17935b002a17f4087874f000e58bc46a880129d2074c3c586890d160ae40f18be31455074e00a85c90bfa0824003962f021e23543a788010eb209e43df877f29d20d6c13084df0cfa1a2cac8879b04f22bcc0e995bf188a28fa41cd47715cd0d6e1ad867d12ca1a2c5358a2718da28222aac6d517890d6e5349383188626ac4bf8927124a24bc2aa8bc9173a204420584e70a22575c1ad47bf802a001cb17936a8eb34dac9ad94a90e8a08243df94e91062004c20587590f161a2c58d81e317c51d664938925125e2f245b3881117fe4d5c3ac48318aaa1e2c68e86890d160ab4a62879b03a51efe534897f135629b453a938314862cb4493892f0aaa2f24408840b0812413caeb861f101e4cdc60b4759994a1b363cd8a5a82cf2ffc5348a7114ea4e0c856904f2bae187c99b8f5f02ce1b34a63474f8fa2001c0878d8d000e58bc0879625162d1c6e1f2892286b73c544a0410f800e190c3bd8737281258b2003c0070fb6001c08787d52409043e00387df021e0d6c25bd307077b4994341871a86b71f54003410f8bfa001c3ea88cd000e1f5493180070faa481400384df0fbe1dec087878b1c621cec3bd93f9183618f433881a71d16093c8cb410f800e1f543ef877b07561724718810f06b62c02087c73b021e1e5c4928b9d0a1a10147c98511125e20441048b0b15463ce434884bb080e2bcc311863d023e3cbc9958812821f1e5c5734007800e1f5c08741e38f16347415681d30f3628244f48daf1485074e5108a011b5e296a0b3c58f215a575c419832f104d043e1de9263000e1f4490280070fa217f446680070fa2059c08781d308461904455870b0d49074e00381670bfa074c0f1878b053e2c6c6d789a483a700542e480070e8a1f446e38167084a08244938925125e2f245ce88110a1a14447c993570606074c2c7904f0c3e188499b848b097a047c5af41d3821e001c3e880150b92371c4938bc917fe24945ce850d1f2624bc408935706061444045840516ce059c1048b05147e2a3457e90b5081619f457984b714b6024c04a8b7f03a512de320839709be1dfc128829d043e0fcca14831a82cf001c3e8816724c509864928b9d29a253120b3c0070fa24814130824f072e005400387d10bfa043c30186010b9212dc9e4878b053e059c189831b0c82436c2b38ec30dd20fdc3a74167843e085c88695431782059a25bc4b715361a54575426184c2498c1dec7d1000d098600387d1240a001c2fe872d077a078c3c5826116350ef600387d10b9217f40878925173a2c7c2fe85c90f2e4c84a6e426184a2068489b410f8ef638c42fe8007077a1cb43bd863d0ce2069c00a86010c061f4497b840509be170c2e483d10eb21dc463b824f04c2043c38385552a862b945638a8b161e296438689fe8e0f1c1c53147598c02180c00383bd0ef618f497b83d10b863b12383d34d156d15564928b9d0a1a4d6a285ced5142d0ef63bd8e31000e4fe41de410f804217f400a85550c06043a21dc69514c10ef63e88dca82cf00842aa810fa1f2059c0878e3f22e5001e0038015020f2fbca4440c19b12298a003c5fd002a001c060810711aa137c9a98b168477093c4e241078bfa03040838ac10d062b12083c1070bfa030400385c9077a2be440d868b143a061421d8af914ae2cf44928b9d1a0208ec4fe43bd8d061a6c34e8a85153628641de843b8efe46021dec18514a60ab43c58925173a4d8411dc2e300365812083cb170183001c0609261000e03049b1877b0c06180434d869d0d1e10ec08393f91419041e31e841325ed030612784df1995001e06083bd000e2c0c3cb8afb16121a1c50f8b170bfa005446a839709be2ad45458ac7147a2b942e48b0f04761efc383801b13fe142cb218a590116094408347078bfa005446a860107e6190473a9601180a110407783d90af1001e2fe83bd002a08242e48b17000e2acc4e9899312da2b8c5628b01151228ec57c90b512ca249c492892f17922d9c5ce87a5102214342888a710816137c32f87bf20e2295c65c809303a71d644618b4303a61c1a3acc40b179242d465c80931186) (ReplayFast.packedGroup 6 0x498a211cadf075f19f456e42ff85fe00540ce8069000e4104400872b07610bfe0ce9263033a1ea40ce83af05fe2ccc4b68423260e0ab43c58927124a24bc5e48b9d10222d3439683030b1e413c5e983e500d652043cb8af70d16286c92d8a39030a196c37492be8e5b2bf4396868927722a8a4b6d3e115191cb603480150763371402442ff833a498c3bd800705fe1c9439687cc875f067482d42ff900206763ea82ff00d2001c00a819d15f623543e8830f075e2c220cec3b10fa24d8c1d8819d05fe1f448df839512da206a32fd0410fa21cf21d8c2ff0cbe0ec25a0c1851c4a4db232fc19d05fe1a0c3a28069000e410432f873c918707d40f0465f8e8a1a6c58b93b9153506760ce865f0fa22c2232fc2ff033a005446a8afb0d0a2a8400380690e8a0c3c3a293b9162d10de0c282e304dd0ebe3428b1727722a820cec3af033a1f44580419d875e463c1d7819d0fa210da0cec3af033a1f4452b419d875e06741568b7a833b001c17f83af237e230c5a0878b124a2d9c5ce8b4d0d161a243e88a89153e25b432f83650f8a0674142809116fd197e03491bf0d121a2c3c58925173a180c58f892717922ffc498881916ce30f44e98a9f143a25b41b2827f0322066c32f8513012227f400d918505c62d6c51d496d962e01a400393b90e7a25b25bfca9f143a2c5c4fe801b12da0d948588a3b05c6497a4b6cb170f9a1d944b64b7b8fa22a225adc1eb1ddd2d063e88ae291870054441c7d115650ebe17f83af24c9180e20588c2896f06741b7827e875f0bfc1d782ff000e12dc3a280690d061a6c54d93b9061f1cf41878048896f1d1417f8b16861f03c41cc87cd0ece4bc42d5857485ff1f543e882ff26c60bfc1879260889f09345bf430f85fe180c25b830f089e137c637430f896e113c17f87d1002a0c3c558896b1322273c5708ac314de28e444189fb29fe26963bd8b37034a24d48d78b5a861f12dc17f800716820c3c34e89a49633472449a8830934b1e945044935834a474a25bc44f00d2001c49a82c505720b0c4d2839d0fa2481c25b8b190091269614f877b0f9a1ce402489a5049a462c14b809b13c526967468b7b13c924d600a844f05fe01a43c58927124a30f45ce89a500920e743009393169a1e945708ac315da24d451c918b29f92dfe04d900e926b273c4b589351106286c4fd8b7b834a46ba5a6c013001e144c4c349a5802a113c17f80070fa21dec39c87cd06ca4a3c9c989a5096e2c66a8293c2934b1e2c498881928ca12244938c3d26ba1e944b5899115da28e4a9681771dca07aca809482889f0bfc3e89363089e2c0c17f9532900720cc40180930925113e17f844f000e1f445a08b1916f626945a64b7b861e2d363d294fe968318f43bd8ba6963301a417f80070ef639c4024844f163228344d2c63d1c422f144d28b9696330c3c506c69d14110c3e31e8e21172e03b46028d9d061d26960768c04919b1dec8e9444f85fe1f449b182ff089e4982461c5d30a19113e17f844e90d74c5452842ff800e01a417f9041072a094439c804901e2014a418c69b0d3a283217fc2ff0e5b0e640348df0818303045594571802a4f0c2018f4689ff487425bce3b1f42287a17fc4df05fe1dec00387cd0fa2005403484b701e219142bd83d90ee221ac85244b78e72012217fc77b000e1f3439c87d100d208ac31e804901e215d42bd81e907a61ebc3d9865903ea0c5a115c10f161208765778695153d043e418952b1541041e5558b4d15b901a6003801500d2123c1158015020e01a60038069021e35b410e82ff071a1f3439b920485ff043c10e8b0f000e01a46b682ff072e4b3217fc7cd0e5a200210ec069021e2b1c10e87371ba20bfc31f86dd24d90bfe00387d1043a08ac58b421d821e087493042238d0a2a8210ec0071c12043c0348d6d072e1f3410e822315f61f4458484b70d0e287c0f483470de654da087c57109fe1cdc03482ff021e4d6c6e89609000e0bfc0878571045653a4461879b0515230e003822b04c653a227fc0070ae21cdc08782ff00d213fc3be935a8ae30bfc931810f85fe1f4408785712c4e2c5a435c3d313a2210c6bb843c8ae3001c3e8810f05fe4b0473e410f85fe4d8c087926505fe043c1d7c683075d043e2b8877d05fe01340038e7d0e76089408748318d1e55023acca610d2229aa2b8c2ff00d215c217fc0692c5e0e5c17f87590e5a37444664759ac5e0bfc9838683000e0bfc704962f0e8d12de0038e09162d0bfe0038e090fa2269458b41e996ea503a0b6c41121f501a600a850905fe2c6403488d52c5e4812034cb19002a0bfc003855f096e2d049b587590e5a1f7ca8794e900d23efc3cd87df0e5a543c5218a5f165a249c5e4904f07ca1e5c7a68a6e80d3142410489db12e2265c5738a7514b62a3415683670f16249c4928931179221ac5b38b9d103233746c38281163e03fc0cd8093118620c42e98833105a05b442e882700d207a23acc2ff163212dc3ac4b5f8d062c2a5a0cb19096e0bfc1a0d4e906820a2a25bcb19002a0bfc0038397096e1cb43e687650ece2d045af8b7b0ca60f4c2408bcc96f71bdc37480ef25e12d7e948933e968358bc21144b785fe58bc58c84b6966700546e34b2396c2060c01c4b1f8bae404258cc2ff000e3824115926292d30ab45914603aa5e297a17fc7d10c06))) (q (q (ReplayFast.packedGroup 6 0x129c25585730af6228c2be8b750116027c4ff959325e6272451e422384a24104024865f03d319a483041d3833a1df4034800703a6088c0f484c11629088e0e9819d0efa01a400a81e9061a2c520f4c0cd1606033490181d3819a2b940ce8069000e1f440e981e909b61df43d48afb0f82013c58490fb044507a60ce84db000e01a43e8830100920c3c078857b03d20f4c96341d386022c0c578877d09b62c2436181d311460c2c34890fb15410c2e04587d51516005455a84db07322e3c078809d0e0215ec2ba8c1913fe11243d98a3d062e26f40e8885312161aa20e9cb090602107c1878691082a2a82066c00703a6067418584db255e0c2c06692628617005406681d3033a136c0348007061619841ca90411f6a1cac25384ab0ae6228c2be809f162e50c46e3834113fa40ac51d4341800e01a433083bc861703340e9819d0efa001c1a0830b09831cd48818d2e861723540ce84db0efa074c0278007019a0c2c1c290fb1ba21cac7da881b0e8d0c2e0ce8341019a074c1858dd10e562002185c77d09b6001c22c830a868303340e9819d0efa00541a0830d917e411cac280ef061a386c5b64341833a001c26d877d11aa03340e9804f21f60d04395874e8683067400384db0efa23540e980cd1ba234bc00a941d08b24b4c2bd84c113690336003819d03a60d0406686cd009e116460748d5833a106c0e946cd8efa136c83840cd8faa074c0ce8007019a43d494f8dd0819b074c0ce877d000e013c26d816d033a001c26d877d03a60d043e08521114601a43d487d50fa21b3406580cd26fa33f23e0c77d09b612ac251830b1ba11ea63be84210e72478a1a0c7d106822c5a366c77d002a15747084571849e09c21a0c1d3033a3ed4210873911460d0414793f48683067400381d30842228c02780690146136c3be84210a42013c29e857083a7067400380690092074c1a086cd2c6e136c00a94388d9b1ea4366819d0efa001c034804903a60d0447f963725811ea60e9800700d20124b1b906c87632dc45354341800e06740e983412ac60ec4b0d46e9813a401a1d8c007033a074c1a0906c843b043c10e41d383a6001c0ce806900921ba41d892628e9f043c98346e989b604ec09b8d7911450ec6034819d1ba21f4439e83b12346107c45143b180d206746e880070efa1f4439e87d503a6012420f90f317e20f4c045809d026a2e5c8ab954316ea4b1c4928b67251a544466d952e8683136ca2786e5297d074e0ce8069002a507c6e881d306821cf43ef83b086830674003806909b6507c00a86e9009203c43d4857483a706743be84db00d2001c02480f10af60f645f880a1000e01a40ce8dd10efa1f4439e804901e2136c2ba87af0c8a15ec1e981e90f660c5c0fa865903a20f645f8809d0116112400a8c190e021f54aa181d3124e24bc4858c3106064f2ca8a86a90d86545cabc41d3800e067426d877d00d237443e8873d0c8a1f5400a8a49009229ec15680f10f1615ec1ec892517e214845b3808b013a0a0c2ae8191174906760ce81d3000e00541a0906d11a91036b088af0875f2f2461e961d09c90d060e9819d00d21f043a787350f7e411c1d7838b1002440c1a0845d0c861034a7780550ce10ebe0ce81d30e9e1cd403487bf208e11741d7863f16a91efe22e876529e11d3e3e081d3033a01a4003874f10161efc003819d16b61d3e0ce81d30f822cc45af800700d21e6c3ef8b7b0e9d2d7e003806916f61f7c5af94e896f73c6c8f34b31833a2dec00a87c103a64d6c9b58b7f29d22e145738a8d14ea296c1568b30970b1e6ca748a6914be290c59689271792413c1f28f4d0d0629c25bfc19d03a61f045bd863f00d21cbc93b880096f706740348007075e202c3668007033a0ebc5adc77f0f82074c96088ffa06a1f321d7c8ff002a1f040e983af0d9b1f7c58b43afa6b653a41d794a926d6098c59882ad0d992cc63c58927124a24c45e48b67173a20645ff86cd169a180c58f83671b0e5194598828091ff074c0ce800720d91f060ce87c111fe18fc36e8e0491ff1f4458b819d0f821cd400381d308ba23fc3218b55a9de2cce79986be915b1a3c55f47c1833a074cab1819d000e1f4403487c1162e202e8dc91e68f8306740e99563033a1f4482981d3033a01a43e0961b0c7e58423e0c1d3033a01a43219611033a1f041b287d10bfa1f543e895130c861dec15687c98f1624945b38ce88f830674003845f11fd0c0618096348cc31dfc1ca90472c69074e0ce80070cc2074c3b287670f921f0422e92f50d7d074e0e9819d000e1f0439a8d2f09be4f1c3b68c628cc3067433087650ece1da43e087351c0a2d5486587bd28b11f06003819d053201a402446618cc20672180c7351015074e003819d0f820c040e9863f0f8a023c5c34301800e06743e081d30f9a18fc36e83010d7251b479047c18ece1da4a2787c11c31074e003819d0fa201a40e98b169017117426f8b8b289e1ebc0ed86ba83a7479c3978643073222b4024419d833a074c90242ff8f2e34420e9c19d05fe202c0e98b330fbe4c12599c19d10160ef24b6ca57054e28ea405c19d12da0bfa401c82b104e202c40180931f6125b69318015000e1f7c3bd8069070a34bc39c804901e21cb43d4cc7b245d1cb62ba876f00a50bfe0ce82ff24091ba63bd87cd0e4a200217fc19d05fe) (ReplayFast.packedGroup 6 0x29dc5208509063e0d9c39640b594ba2a3c50182ab02a2024430a850913be26643f18b0d060e02d453b8cdd2c52223c44585d30bae30c441d889d0172144c117914f106e20842148018816b1f8c5868a0302a20d140de85a70f6a1efc3e082e50f22288c7b1914f00d6227442a80b48f83093c13890dd0102080c01c47bf837a0d142d387b509ae1f8c501848309fa14142a3874f24550c1e3f183651dee093c8708c19068a06f407785a709ae52bc18387b50ae62d5c0fc860d0df232b4241826f0f2213f23d4c6150a122b6c74185831a111e962bf8d088e9f01ac3a680b51f3641423a6cadb037a1d1e26b91508e7b067c40388708e5b29049f68a0311162274703472ba266392c361c00714cd1aa63e187c5028119863b480070d7e397c7998051009a453231bc4f902123cac5ab944c898353d48c6440d8c7a18da1adc00724e105ce05f852880c305cc2608061000e0d6c3f6921086b7001c908835b00c2001c9a4869b0d3a1a0c33086a9069e1b0c2068a190d9b061416e865f84de1db45cc440d869e001c206860d27b61b343c58925173a4a143ce865e8d9b18f41a7829f05661b344f195470352532c33846cd8c7a0d3c5e58dd723e2388488c83d30ede4c9a361c34f0d361a0c4188a9b1796375c8f8863d07a6137c71093268d531a0c34e869b0cc248cca43879d14720a9c3c58925173a4a1419f865e8cc3001c5528aff144618f4ade8007154a4a643c58925173a1982206c63d0819197e2e480070c7a10343068ac327b61434202866f0ed2197a330c007160e172431e840d0c1a2b2c9ed850d080a19bc3b487a514ee0cfc32fce1d276a1842206c007081918a658f8aca8243048408f82808bdb1a0c91945398d062bfa260cb01000e078e3ce8b0c80c301840b9c0072435018603085c9000e078c5868af914ae05cc4a38c291679078e03085c9000e1a0c5298aff150a425c0b94061800e078c0039271000e01847b9440d8bf61e0420c936480c30d6c00387ff0c5618b431485e90bd617bc030921b0b922c6c34e869b081a13044a3879d14aa2a1c56180491436409c3c58701124a346ca3d44c1963624a2206c5c9000e2b2c5118aa50f1624945ce850d269e10146e6435b800e078c003835b27ed0c3e003830f250a001c1cfc7a514ed0d6e347921a861f4a1458343019572551457a41e3a4ea2c3200ac68f2431001e00387d9000e00540f18301061e1f4c95c430183c6001c3e98b0f06024b321a0c2ab13fd0c06b1c801485ff061c32a41e3802a001c3ee87d305fe0c3c94b8683002a0bfc18780070fba1f843e981e326620144187804f000e17b439a87bf208e0e7c58c830083c7001c3e987dd0fc20144187804f0e6a1efc823839f03c60c3c39a8051000e17b42068300861f1cd400385ed09be51d4a0642ff800e1f4c3ee801505fe0c3c94b80070bda005417f830f06b61e6c00385ed0fa60d040f1435b86820d6a1f3c7372a1d0d068f3839b10150c3e00385ed2c5e198217fc0070fa61f7400a963905fe4a5c00387d32c72078c3cd835a85ff005400387e10fa658e417f94cd000e00543f087d32c720bfc5fc82ad000e17b48f383650c861cbc3bd87c885ff190c397877b14b62a34156878b124a2d9c4a090bc802b005458180070fa6480a066c9e91b16289a034c18316c1005618787ab00d2005493182ff01e201241a0841b01990d0600385ed0981005618787ab002a498a142ca0b058e27aa00ac0070fba005429c8d70802b0d0439c80070bda1dec3e683652082122402787e10fba005418780690c2a14e4558896b1322273c5808a5515862a1ca6a8b2d124e24c45e4881901fe354431e91c9050a0f9c54e4285965a24c440c8d83124a2d9c4048861050914e63cb830e850b519414280950122334c0aa83b8850b407443982848683001c3ee80690bda0d0439e8049073203c429c87cc868301a402480070bda0e6432280f106824bfc9ef872c86830c3c00387e100d201241cc80f10f2e29545438b2d124e300c1a080070fc22a1c3ee87ab1c4e197c2be92e916d2379c1278a388cbf03c4a1d80068a734bc43b3859f0ae90c3e00387dd0fa60c3c13044c1a082129c25593ef27190c3e00387d3061e498a206c77b126a0ef634e8a20861f01a418780070bda0e5482082510e7201240788de725d21cb2187c0070fa61f74034830f0f8a1ce402480f12a4a0d0600385ed0fa61f74396874d27be15ea187c0070fa61f845468a5b055a1e2c4928b670ef61f7458580690bda1f341b28399009209fc0c8912923a64f42186c233032a21941dc42ff8efa136c00385ed0aea35e49fe40cd8efa136c00385ed114614e42904069800e1f4c90280070fba01a406682ff21ed0c2e3b28654819b001c3ee87d304c201a600387d30bda38249314007802a001c034848f17de41b406643018c86479c405839d08ba380ca4693f084474fa449f41d3814e33340a08113172d06769729396819b0334034801517de498a066c7cf00d303340e98a73256e03340e9819d0f56088c3e88b0900d211748798415060257da034c22303a603340ce8069000e558cb0d80490fa22c248f3872f0c8604ec20688a308320c063488aa084470334581953303a70334572819d00d2001c0e98223161e19849044223872a410400a8ab509b60c043ea8a8b0446)) (q (ReplayFast.packedGroup 6 0x17c62a88a300a2089c112860b0f990f1e02f82e91bf609dc1e3899c81cb08dc29e85490a9e154c174801b01ca10142188b1b162e1f7c2118ac7158219f455f442388462ad45878ae5243e163c5d44423884610ce556867d155d108e211843311ae2f2427393470b1e0a2a219d2150a1a19f42ea8afe886308dc07284330862154c174801b01a211ec4d489d504da103c0248929162b2c540e64929836e24a40d649d58aa62c544ce49a9830a345432b40e585d2006c58c8237139226a407280510a9e154c02f8b15114631541e687f69393017c174807b02be37ea4d4c05f05d2006c4d495c7049a0e2488091189353017c00d82e902b6036c02682370aa62c544ce88a304da24a61c48d6e91470ba425fc01b194d11ee02f801b05d2036c11e89b504da2672072c01b05d208dc2a9805f079a2c5cae380e500910f36174801b09a200e400d84c906230fbc220423780be0ba400d8c0911460f3411b90e908863de423d84d1007108de02f8b4b00360ba40708c09114601fc11b8929079a056c20983db07b212fc096804901ca08f48749605039a060413682690062253c10f8039062211fc35d9262897f15cc4ea90e8879b0f34451801b082e111425f89a8879b014402f8b4b05d2006c4e493890799272600d82e913922c5c58cd5c70c82093499649c98036131420784449253006c73d805f1696056c00d8c090c16104400d82e900be2d2c0ad8c091146182c02484dd0cca03948fe960523da528211bc05f1696056c00d88a3181208dc4948411081e182e30580070c2108de00d82e900be228c5a5815b1392104c207804901ca2c6411b8b3a9633017c5a583c300be2d2c00d82e901c2056c207804901ca0f741ed841108261f543f3878716322de613487709633006c174805f1696056c2078049047a1f540968c1907ba0f640e28227043e1afc7b949c98036228c494c929135300e44a0c18104822672494c3ef0885228e174807b0cdb057c6fb40c7a2722b22061cb1909cd017e02f82e90cda056c6fb807b0186026c00d90e9026a04ec0639605088609a40c0826d07ba0f6401c847d08fe0c54ad7917c8cdb017c33689a9114625021e6c1ad079a0732451c05f1352030c174801b047a07340d08411125119b6061805f05d2006c03d80bd018e110c2078411009202ac11e9110818f0fbc8b4803904822722061c05f05d2006c5bd80c30092105c22284a12066313c62580aa81870ba400d805f0276056c6fb841300f61114221847b22d253ac01c405f818619b402f88a316f2013c063834f16b52de600d82e90cda2dec06182910a7a012420b8b7922d22dfc13b81b70cea1db49654b7f991602aa5bcc66d00360fbc5bc4b7b834608f40e640c7818619b414882e90036031c13b89b5009204ec32283cf082606dc33a4b79882e2d7e25f844096b70ce49bc4b3196b64b8a02fc0c305d2017c598827696b70ff45e5405f8cda030c14882e900362d7c1a7833900be06dc5ad405f839a068c02f838f027a4fea02fd17500be498a5afc66d190a030c14882e9018e14f45ad81b7079e0e3c0554b5b8c8a43025aac67d161d2cf64ee8c5a96630f244ce466d80360ba40618b1b0aa619b458b4b1baa3e571a336c0c705d2006c122899d139245a40c280c30aa60fbc58b801b099219b42204b1993ba15fc56c4b15848a2c5a4e4c9b5039a0f3c14781ac936b0144026823d039a00c41e749a985d2006c6fb84450886057c23d893fa2d2476401c466d88220a44174801b0cda073449f892905a606844a0c40f009124fe1268929835a0134055466d848a0f241e691f11aca2c5a148c2e90036532c14883c903990a463b492cb0eca1d9c00d8929052219b48f6492985d20f2e1e594ca85230ba4a65834b067201541a6876917fa1d9400d80db052206b41138b7924c5228e00d88a30eca1d9c3b4841323da4b2a485c73124e1228e32284130cde19d411381a511460ba400d876f049e47b48b48277030206dc01c815f01b60f3c09d83a891470ba400d84132402228c57a92cb07de1104264927e91ab056c6fd48bf960e0e7c3ff807f160e06f43d18ada914706148f295bc90e7249c492892f17922e7440884e520ce187c1f2905c90df1a3c58648658a8e4452410c61515963a0c6b0481b89be2422405c4e51571201e3df8f8b091d1efe16c82eb100e06f477b8a8f05ca290452e8ab905de280c53b831f13521efc565480785ca0b6452e82ef05d60a7c56d874315d21f263f290148f7f290452e8a8f14062ae43bb81bd14ee0c7c437887d16ce337c0458bb524191d0e5208a8f14062ae44cc89730c2a05446a7857f23862c4c9758ed911a62f243f185d1110a20644788b0d1dc608bc65f95ac8baf4e24863854d0a76123c55c8ae91596338c56d4213961a18543ff86150a122bfc10985a709ae3d44afa44298852022c5208a770fce2a3c18f8a030c2a123c55c9613187a226c3f1920d151e0adc0a88b0d1dd20eec1b28233052606945114429948229dc3f38a8f063e10a42eb8acb18e231822ebca4114ee2a3c18f8a03056e05448e08a8f148229dc18f84291572135c2d385d720360f4c7a790988baf290453b86150a122a3c18f83070ef210a455c85a709ae406c3f187b507ae1dc41fc83d3272a3d3c2b983a10e861842214ca8f14063124b09430794ba) (ReplayFast.packedGroup 6 0x293c4fa8cdd14d1074e7c58ceb0fc61f5c3f7811103a613c438e92708e8f2a343a78a5a8ccf31245748a8f14ba2c4c5658a0314ee38d478e44f189ae14c43ba86451c7a19c41e8841d282213c43058c93049e4b82278c531009a06a4126887709ee24da0e9c7751e220f4c7c5853119d61f8c3eb87ef0fe21c9c394871d09e21d1c14d866700d640642b6856503a60122333c53126f22ba45478a5d195a2b2a278c4d70a62493c44386671afd083e107824d09e219146228c9389ae242243bd37b24d621da622c7e30fae40525bccabd1592160c55d4b5f883a38f24a8c7e30fae093497c93d489e31f8c3eb87ef09e1099e3068d9b1c8a21da107c7ef0eea099c3eb8bc70fc6083c29884f0841f1dd413387e3178e1f5c3f7820f0a9613c64ee8bef12a1083e3f187ef2b22083c52d93d30b0629343a394cc841f1fc43f782670fae1f8cac8820f09e22d7c5f789dc96bf50ac5bc8c4516be2a342c1874714fd31162be8a010b06503c4f94b798afa2b242c1940f15752d7e3a785830f2a1d323a7d089162513c63f787e32b221f8c3eb87f109e24de45898acb1406189e5ec8a7689e3402c547420f8fe21f5c3f184f1041e2a32278c7f10fde1f5c3f195910c4e2c4c5658a030b1e0aac55c84f118923c7453b46278fae1fbc30487e326f22fbc278c7470c11099e3eb8266802f28045108ae7151a296c56c8aa315920544814801701223e72133c7e30fe2099c7c582e7188a13c45008a8d14b6189c5899089159113c62be8ca304ce31142c1877509e2135c27e85e38c8a3292278c79515b5099e3f887ef19461f8c2a585310a8e099c2788b791f7e151c2a584e10f2a2a3c52e8a2318e2280c5528b5f1c6a054400b80b910a22d9c66e8a770e9e178a63fc64512112de65008a2115ce2a3452d8b1315922a8c85381510556005c0488c931b9113c665187750afa191426c8c7f07a22de4282426782221e44133826d04ca24da133c6450eea15f46518791194e099c2788770995b280ca9e8a76994f09cc8f2876f0a0a32961e88c7e99471f5c64c495192a24e0a64ccd9517de32163f1901498b7101474c4c499dee394c994490d9c3e2aea0d3caa307d22bca0abca4d06e629fa088c63d0eea1fbc6428c4918be0b3c12693d502223ab48e9890d083e0f4420e81a70aae0084329804902ae1bda088c7ef0eaa0442624cc4907a21f8c3eb963c989318f43ba91e31892316a642c7d70fc60fe4b1e4c7d9ca609fa62dc63d18fa478a46ec9b10175044631e86530e521c9c5e2870b0eea0f441f983f7009219d401080390352317c167824d0222321462d88dd014204fc43b4c85813632120abc09b02ae321603d80da98b738341f9855698ab120401c4c498eaa2f12622c7ef0fc6564260bca4f0b9e2932607ca8f148243bc5894bf989aa149c85f852097eb0c7c7738caa974f34e43bb8531178e1e4c16c853117322e9c5da4bf18f3a1e7c5694be39d123a6c53b4bcda65e00e25e0cf630b4e3cda5dac53109aa1ddc73f4ba7814604f41e8915c973313548db46c995ea1b2434a8b108d93233c55c842506022e645d38ae909ca163c3644ba78fde2e662128e2897172f0c64c4b87a0d22b6a5c2c18700712dfeb148a5c84bf0ca415b8cbf04be01cc55c90c706c229725afc4e10a963f446384b3d88fa1dac7a84b3b8f6a0d3c3ff4b1b9f862b3258ccaad159e15fc56e4b158f3e2b524eec9dd15b22b9c2bf8ab693ab19dc6678702939315fc2e58af91a322a7cad28773108526a646a89418f322c2a494c06b126d24661fd8506922f190c9ea48d58f9e210e3cf8b0c8adf3e2c0d28de30196461223dc3e91945108e02a91f4879b04f430543c789d22ae21e1c1cd039609040c740e38c7a313c59b83890add022600d82e916f6017c1e083c3133a0124071813b0a92036c044818f071f104c188c3f308810a4601c8c051b7502260198088846f2ad487184e681a3006c1748b7b00be09145f0899d0092056c0688033040607d4100952301c604ec2a4808901b5034600d805f048a26740c7841307e611043ae8ea480bf2724211805f08260f3202fc9c9128200e421183ef082627244a0803908460ba400d8b7b00be0a4446a823701a201ac4e489410072006c211844108fe12c42a78bcb10860c441748b7b0aa61914148933308621d9c26f8e3d0cea1c041e3826d036e0f3c1c787f6878f08dc2a483110a9e56444a082e9133a2edc137822d1ed60c7471393070ea6246448b88cf1806030c59e8ab6862327244a080390846006c1e38413062110c63b6876f07c5108e018834f139208dc29e855300be0ba400d8423048208f401c8431078e0fbc68a829108820f6c23d93af036e1f549098389052511ee12682692c0910c602f82e9003637ec0ad8290884700c41a789c900be0ba400d81cd0862456c5fe8dfb2996228c3b6824f02b6108c113821f2b6910c64e4899d030200e4174801b039a00c41a7823701a226d44948290878f0d3c23e847f0f69039655b8ac915b215fc47e403185d20394035801b163608dc2a9803116290a461f783c7009100c602f82e901ca01ac6fd815b139224fc00d83ef052200c41e3c40f16bd0a4611b85530a9e017c17480e500d637ec0ad8291078e06dc21189c9127e2fd445187f7044e13243b186d924e1108e11b853d0a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ca60dc77709ba14923c7c8bf03f206747ca87e3049e0d1417290d30f221e3c4f09397006a00cc6b2877107aa42ac60d4e458f761e7c3848ad493c3080c0c548bf833a3e5436e81f917de1f3c44bcbf115b61c463d18b068c232bfc3cf8ad083f306747ca834503f2301437880810f8240ec3c886510a0d07e60fc819d1f2a093c1a286110e22225c45f80390102422a45fc665090611fc9438e45003a111a44bcf950fc6225c37c8483250e391460d489796ae020473b47118fc61f9c44b8665049e0d143c8854704de1f0400f944b0dc6078410f81cc8c230dd40fc819d1f2a1f8c3e787e50cca093c1a290e1063204dc38882710f8242dc37184790906135c2b990cf250e172430686110f1a151c9ed84a91c7a48ac92888ef117e278491348bf93f22be456f8cc315351c4612783190f221364279c4fd0a02120c33941f9833a3e543f187cf049e0d1401b80330dca07e4379942b0f8236b43c784d70ee219147f1419d8fc61f3c3f387e50cca093c1a287af126644b40ce8da70b7650ac2dc81db03ea007413782751a320b3c3c8878f09e622fc3b8804f07ba1914267843f246a2fc4af6419d833a07d473a81170e2209c4320878f0e931d243294e75810a00e48458e718902569a58cc0071267169c0de47118066045c8454665849e0d14173827104de43245f7807b1b5a07d401c87e50fce1f3c49987110cca3a0c45f804d03c22d5c22a86470d6e1c0458c87bb0f3e055a58cc947119e093c1a282e704e201ec8648bef1b5a09bc0fa87e70f9e24cc45f804d03c22d5c7ca857d0e2201ac58c48bf849e03d481183a71a95199612782e704e201ec8648bef0eee14fc12784dd0ee21994323809d01ea5002388c7e30f9e093c17387110eee13743b88641117d36b612783451ce122fe6948e288e231f943e78ae905ce0d148648bef15b62ae43f18b0d049e2b2c45f87111cfa1dd491d48bf8fce1f3c3f287e3049e0d14173827100f643245f7826f117e2d5c7ca912d0b7e1204ad3944a92671f8c3e787e5049e0d14173827100f643245f7826f0ef232bc6d681f5007224cc5658ab915d22b6c5868e7d1cea512a73ec7112b4a2bd455284bb20e524ce127834505ce09c403d826f21922fbc6d681f500721de43f287cf195e3a0c4998e7d289618e40f0864716ae528c22a86b70e0239fc6a583650f7539fe847844f01e936b612783451b5a438273ec24f068a0b9c138807b1cf924ce1738345049e09c403d89331cfb085473acc050c8234c2499c34505ce1f8c8648bef126626a456a4933928e233c173834521922fbc127827100d624cc58cc79f09ce2aa2499c7790fca0d1417390c917de2c643cf8691152a1a4cad28a1286eb1f9c3e78a8f06ea24ca738d14921c13916127834505ca4cbc13887c101021b8c19880f5009a04dc0f090e086eb1f9c3e78a8f0fc6391426b8e710a8e45441ba4e718b4e3e543f387cf151e3d8c0408b572541397629884190d66394e73d8f789c8b2fbc499c79f14fd065e1588197126538fe01b81889c7718f433a473d81261cf2718c3452b81389e2bf8ed89c2318f43bd86749c1f135c2d390f122c538162e58d089bef1dd476e48e186e60cb44704de790ca24726e8c88b113a0ee26e6c5b10a01372e2a085b11e15372601981db2209209665b822f104a0eea6e3c2e503a52ed65da8cd999321ff25daccd915ce1d1c3bb8bc715ce1d1c58992a70f3e1e7456c8b05176a17fc14c4bb589aa46dc0518bb499b32b9c3a385310eee336457387470eee2c4c9389379049e391a25fc54b0036563c1778767051a01348748761097d371680a9271224636e6321871d220d1d1e3a38ac89b3b1dfc8ac4d9b8a6a10642944d959ef212842224d939572163c5894d8d849a44626c1cd83000e1f3c54a8799154536263c0851f027a4bda6c1caa5145629e4270861513da41ec0de8a950afe173c7f64d7f849a19149ea4d7999062b626bbc7750c7a3ab482c86749acb1db486d92bf0ce60c6481186af1c2d354620f8b369a5f1da43b282dd2231346e3b4876701024312059c57f0f1602cc2734d19890209d497284fb0b7d33a652e8acb14062a3cb148a7699bf1de462f4ccf80d601fc2738ab8999b432c08c864709020f4c9f38038999713641fc85052196196265ec00714fe32b63ef8ad4994f26fc00389de994b17542e58a5d000e2932649c685148d31e63cf8a5c90cf1ddc76846678a86219a107c7ef0f2a083c3eb8ae8841f1e543d581d305ce0b9416787ef0fe2083c3eb8c9918f23d8428491510ccd31e610785c90f2a074c17281111932288c56586b318f1083e3ca820f0fae326456584d50f361e5c53b8c93160d083e3ca81d305ce083c3eb8a02841f1e543f88cbd0f2a074c167820f02a2188465187d714b9328e4798bc31a01324e3218d7e988b2c4c2e78ad892a35484543493787b21ada43bc1511d7618820e9c7e303a61f5c43b8b130f421d3453a48778fc6074c3eb874f8f2a50cc3a6cbef2029189e895804883a71f8c3f795910e9e33ac7ab801f03a613447c585310fc61f5c3f787f110ee1724741923d0abe448c313879b281e2992313c5d5151e2974501874d0c4d21de3a78f8b0a6233ac3f187d7041e1fc49f187470f2a2a3c52e8d0914051d1e3a38a008e9f25440e9c7e30fae074c80a44f19502) (q (ReplayFast.packedGroup 6 0xd3c5fe959306320874955402d805a19ac2418479090a1b6c32284d926660f8c20f87ed0fce501237ecacf0deb1a3c56a46db8dfa0ce4016866b09062f2c242847905ba191426c93330db601fc136801f1fee1bd45c6932720291cf61c3918a8dfb00b426c866b09062f2c16e8fd908f21914999848509fa0f8c20f801f16f6107402486fd0dea2e343b8938520291bf616e81d30fea156a335c2dd1ce645a45e6402d85ba00b439e875f07f2120c37e893f00fe09a4335475f8e7a00b43b6876f05ba2f2c37a82450ebe11e424293330a0a01fc13492588ebf1cf40168bcb0dea1bf43b4876d05ba24fc01c807f09a2007c209895c8e7b00b43b4876d0ede0b743f587e70ebe2f2c1d0873d0df224fc101807f0f591cf63b7876d08f21214999873c8f5b1be412081cf038e007c0d18413266619bc95e873f000e11823afc2dd07f2120c1d086f9127e080c03f866a8ebb4a14940473d8ede1db41f187ed083e5012316c7e1202900b601682690ed21dbc040807f0c860b74335862d007209040e7801f08264ccc37fc6ab0cdd19ae24183f10072007c4b0462d8ed2190c861876f08f242ec1f193330cd6007c0e5402d8c86136436d8769218600b488d862c8db70b7413892cb2196120c282462d85ba443c97192cb0dfe1c7485d402d85ba443c3218b57005a1b8c6d38bfd04ee532c3e0876f212214141e8942d0cea1cc40db894f02b210d608d8137079d09ae283850509aa156a0e0c71d0c8610d436b86b72172190c21a86d70e3a1adc3f5862d1d362c441358aa51ab61d8c11686db03821cf452041c1806a1da47ea945f25ca045c0e094ca8e7b2a3c36b8965124e24c45e488190eba1cf457a83d31e991d765478a771892520a39ec03522821ed42be85bb0ebd1b6e21a86d70e3a18b432186b704d6356c3b18243154a2c4401c8df30d2a2bd2135c62d0f022b2c74d8a5d162210d43f58a8f055a1b5c321871d0d722ba432e86db0e7a280c00d875d048637240fa8c4917da09aa3aecacb0dae1adc588803923ee11d42398e831d72110239ecb11055a1b5c35c873d0f6a07dc8fb8adb1e1a40a239ec1510dae1adc2be84770072090c6e4876314ee12c466e90210c491b6e5658a5d151e0ab457480330db6280c048873d0f6a2dd47418f9e8e7b00d4547831d06ae4504624872c8db700cc01a8acb14ba2a3c15681af133225cc00d84cd148225944938925126230f45b388190db61ed418e914114ee31f466d820b207e1cf236dcacb15d215f46d38b7515722b6c7418872899b00d47ea94c8886b18b45748e9b14ba2c443fd84350d821b5470d84cd0ed21e0446886db124e1e2c159929900be280a36dc2450db62c4c5e48c030f322b6c3ae8ab91b26139c3d6806b1c960c7496580ef063229046f2899d27d51d7612286db1d362974a608a0305661e2c4928b6707e250449f6879b06ca1d72468caf511a22c42266c62d0ff610d436a8b11099a2f8657a88d18d2a2a923afcb711571133638e86430cde101474d8a5d16222fec3af4435848a1b6c3168e9b14ba1c743218b110ec610d43378405093a13343afc0d11896280c56582b30122407221ac62d086a0644122871d0ec63a6c52e864316221e0435b8acb09363c7c0688a0305660244780475da8fa29da21ac2450e3a1d8c36d864320fa127426686b9086a10bc5f081c91e9a0b746f246db8e3a190c36c876308e61ada316c7e90ebe1d7431686db203e3acc3f4875f0c86170c3168e1b0e3a19bc4688ea7009123461ec90150c6703b42bc462d8fd21c743b186330c5a442c80a475d9d36297458887f5151e0ab43f48b130e3a190c3b388d10c6618b431a875d09961adc3c589271792442c56d83d31e9a13f455c83011a7523463b387e90ebe2c4c38e87630db63acc3cd8a771d86234480a4ec38fd22c4c3af871d0ec61e6c53b86431d8601240d1907d03ba0f6496a4ec38db61d9c7598ea7a6ce40523afc7e90ebe3a9a75dc4550d6d3a9e121871d0c863aec35b83d91dba1d9c75390149d7708fc0248e0320293ace97490149697058c2a78b4a9d371e0c0d28e7e9d332b2c9f58309269d1ca63948727009139fe3218faa9cfb1e843d38acb000e2aea73bcacf0d26284a6f0c94115a93596a3d80489a9707cc1234d1fa64e47fc2bc40e9859a03a260dc6e717892cce03f85451b9926e689190ea917f0b2ca3c8da71f29221e3d087a7073b2a3c0038a7e85eb0e6c1ce82f500911e9602a86be8f1f0b8c00d81851bc2497a3adc01b1d9e027c68f813313711ac649b86e107b22cca357c00f00220a0c4be437589b20dd40fc80810d5e00dc7ed84cf0d624cbc00e90e88d6307e404086af006e133cad846af9b4e00e43da85d7890613f21bacfdb07e2103c27e8da706ea4cbc00e844286eb0fc4869844283f30fc4281419d8fc61f3c3f387e50cca093c1a2819d1f2a07e45f788bf06ea1e3c137827100d60214ac9803507420c648118d4b0d5e1ab4358944b06ca1e943bc83930eb64c3c26e83db110e182425781a50962134c3088e831836359455c8ae915b6175c2bf90b29acb2c54384867b0f762ab456e8acf129620446714c1b958a19ec55f47a597de0e9c70e813b18361e343b884dd0f49306e60d87a5a27a3a0c58d8d6514ba2ae456d87a5140535966b28e758f3e29326b2d0890f3e) (ReplayFast.packedGroup 6 0x29dc3e484e1091e3a72421c4e10756210c2478adb1a522b2c52087e515d215fc4a295a50ef22974150894b0116144446b88df17861e8c44888f3160e0a0431083ad1af5252e2a9801b24b9251656d8ae90afe1384975484389c20c143f28ae90f924bac2bf8adb037a10a23e4c3051a520674674813b83a648043ba824d2312462c0d28d99027606041d2904504523f9c2e0474396a2378a31cc7d90f910d763cc8a3e83c72fbc2de819d0f9e0d745f781e316351246694801e83c712440f18bef0b7a1f3c3f18c7d033a15f431c8743108634ec5f7857d0b7a067463e87e303c6124431c87cf0f3e1d0e5478adb161a280c15b91c30e862f2452e88f105b22e546948d829087173c56a89f300e6173c53f82b702a226244b185db0eee210c54a853b22b2305c0ab8ee906560ca427388d317922064478822f2b59210e5ca8d6b11e518e669c81e289232fbc2de87cf1b81078e5f785bd0f9e31f40ce857d1d06078c9758dc31d061e7c69d41e397de16f43e7819d03c60d767278a3083c70bbc5f785bd0f9e0d740f1830525ce2fbc2de87cf1d061ebc3f1857d163615bc248863d0f462a54308c691159d15be4218ad48923124469188f3119e1a44272879d1721078e0f1835d17de16f43d987cf0fc631f42be8b1b0c2256943b4856e8c231a9c2488d5f0c2112462488a94826f0c641898137074d15be177801b0aa6119c0278051074e43e4a8d831488cf2ec487441e386ba2fbc2de87cf0fc631f42be877904a218e4ad2856f1d06251423381e2928b1e8c55d44679636119c42ec79d15fd119e6b0879d15490d765f785bd0f9e3a0c3f18c7d0afa0d743bc82510c725694233856f10ba2fbc2de87af0fc62b545718ac516022724577863f0ca60f545d0456f85de15ba42ece830c2244f442e8acd1ac22a5242ecfc31ac212463cf8aa488cf2acc5588d2f122e2aba1aecbef0b7a1f3c6e08bef0b7a1f3c1ae8c7914990d765f7857d18fa16f43f187cf16360bbc74187af06ba258c4df8a7f15aa2aec56d8ad3054242d41b98467179230f427283e50922251c4a5894d11162f0c40888190a1a348c857861f03d6122cb1f919b07d91246177837308ce2f247228ad1060a190c3298a9516e22b3a233cad511e225146918e45152a0c14568435d97de15f42de87e30f9e2c6c741835d11ae23c489d85110c42022c0a18d970f3e49021aecbef0b7a1f3c89d8bef18fa16f43e7835d0f3e2a3a1aec2fd17de15f42de87e30f9e2c6c5e484e507ca3d147818bff10da3a0c3d7879f13be2c345838d7b06520d742b0846701ce21744068e931a6e2bd2233c6291aaa575a1aec467104e0d7422584b5092235646714d7b93be26641508bc909ce30f41d783612c462bd26afcd5f0f3a356c5694d5f90422c326adc79f160d34ee5188a7f159a3fb44f94d2f95222aa45558aa72006355464a4c9b95d22a3c5ca8b0c98fb2fbc3f385bc97db150c7834519891e4052052c2cf030a2f343bc824d21be337c05285191af52f363bc824d059e437c026813b2c55267631e8c770caa120c86c4961a30a01346d9495d825e046a4a7c413127f0fc421e48d18c8a107c98485f10f4b47f46c493088ebf19543298187080200e23aec0810b66140237fc63d0c3b187497b46e38c861cbc3d281228cd7190c02887311abd149632183d90dfd13363ed90148753001c95380071c950c265548799156d09a63d38a62847b1da41374237886209ba0e1c383062505661c1804881f3549458740b38d362a9200ac2dd069e02cc32287eb002a1b8c5ab86e502be133403d91eb04ee456c12787d50f5e046c0ac83cf226a04dc1d480f908be4b520acc23d038621cc09a80da802b0b74059864500be1f9c1a7801523e209c4a65876f02b100563ea80b300be1f9c03d8c05043a2c245788015160505663b8824f043a4982076c66f29f64d92059c7af0fda1fac3ea87e7069e00b416e80ed0ece1da43c18781299634bc137806b2b26080c059857908be578a059c0b315ca27fc52c8ac7046e2b5c184902881673a0c0598925173a3abc3478abf13ee340452840b382b223cc74188d101661a3c4658b9d1d5d05665e18c29127d03b63f587d5005a03b40ac82690a4a1db4126841f26ca013c30e88c08a4b0d3c16e87eb0faa1f9c0168bfd081a564c198875c8167234434780c115aa27f40598ae288ff14ac29284190ab909a616e876b0ede44645fe83a101090566321815909ba1dc20acc7af02b21b743f587d50fce0b743b7824f04d2529c94a8f971d1221ba21ac13f1b01056632190c316ae0d3c16e827704e2093c20f88730cea05640db843481db1ebc3f687d50fce0d3c16e847f0c862d5c861875f04e2456c127887302b2046c076866a8ebf1f9c23f87d50f5e1fb416e875f0ede093c1268269294e19ae741866a927f3abc34788d19ede1e2a439c643009246447f2475f88fe2d5c08486430fda1f9c3ea834f0ee2137c74183db0cde19d435681a5063219ae9558e890db511fe23f87ed0fd61f543f3802d05ba19ac3af87ad8c7a44623afcbcb0eda093c126875f07a24d923afc76f0eda013c95e861d19363a0c95592850db7280c52e8acb056602447cf466b874255a437c447f805a1f9c37886e308fe120c01b87ed0ab21f543f58e370fce0b7400f8b7b03c219ac1278f728cd7))) (q (q (ReplayFast.packedGroup 6 0x3aac94192a29e0327a45348ee79486347e8448a6492671dd45e34901883e38f212fc115040209b41ac40ed9dce001c9388f730fc62fbc12f854b0a8e03b4480879d245524065808af70d0a2a7212fcee7000e49c47b98933033a2fbc26b87e309fa3d8c8f780ef1e56347c78082ef1f16097c3ce8b0112022bb2780cf0116022bb43498a1a9e031e7477bca231eee2c3268fc401180a450a076cee7000e3dcc5f784d724e21dd449987e30c8a1dc407683d107a64b0c7a7861c81db191426b8007203603b41ec8d1e9dcf225c3e78cee9947328c3114cef9cae33bc5824ee3aa722a1a76dc7e709993b663f28fc69dab1f6480a4ed186e63102713cae915722b6c7138a028a3b14745014ecf9a922902761d495140535ce3d18b0099df1e8c56c4c9794f6325c4f54cc196162a345008ae7172a2a8a63eca8d1402296c51f8ae7156e54d453a4c658e6a1cdc024428d851a2ae254dc7e50c7e1b743298f7d07f20fdc1e99563033a33020f1cba70fca34e40f1864118ca007c54d8ec30dba3df432983f707a63302632c4dd0eee34a429d841105b21484293813d19dd2a6e5d38c7d1a722e9c3f287e70fc6078c2478641003e3b0c54d8c6515aa32763428a9498cb1f9c0f186411a72007c76187e5174e123c3d18d7295372a144fc8ad115f22abc56f8a9b193a15fc6324ec3a1a20b946c64eb980d6547a739c7a315ed31966328b9493b32764acc8a28892334e486882e5092131f663e8ab09ae72a1c57089fb15a628e42bf8fed0b9e1f3c5834c9d93f22b4456f91c3146d078e6b987cf174e1ddc3f281e30c7a34e43f184dd083e38f497f8f191ce618f464e86dd07ee321cae184869ce739cc39f804f118135ce31e87770fce34e43f1841f1d5a2cdc26e8b5f003e07fc6b94e8f94ce298c4f491c3144d39ce46c93da910f221c52f4b7f94ee280c5bf8a8e86db29fc1b68a66819b290c0668a629c3f454c53787a715a52d7e29d84191eb212b43d249e38fca29a2169c24f068a40ec18c81091b5904b67478e8d025a0b4c50487df1d550b4e70f8a131d1a3a2c128837f05a640343cc8a2085a73a2c746837f053e281415f89e304a204b47398783273e0b4c024872916bd39ce70f8a131d723a2c70f829f1ce53ae60ee87a3143539ce50981ab221a1e7c5114e1f800e288c746812d0fd65152096ce8f1d1a3a2c14f8e1f025a001c7558a0904a239cc51088a501de3ae470c8b751d4d3ae60038eb394461e7450d4ea796ae412a739ce8f053e3a2c746812d000e39ca096ca131c3e1e6451087d51d56282419f88a5025a091a747ce8d0fda1f845108e738f2a288a123c251079e091c0f98312848f094412382170625387e1c5837f28ae288a6f1c64321f9370632086549a770d5c01986dd1e4232c469d92e49b670b8ca1b4daba5da0f9c26e931e828f18840a3861e9b330f4c97e4d97945e3a3c2ea80071481365631f8d8c83ff18f41728185178a073c0ff8d94824b01ec0924d95830a3fca6c1ce531ef214a402780a29927324c5294d8187ee19623a4c6410e9135ee31e8185178a30143d894369ad713746104d1980f60b341384d079a321ed22fcc0071a0d0bfe37982fe8bef17dc2fc4d65ab2609c26afc2e70aa23e2a6acc4ad0c1531f63ce8c7c970b2e141374d3b849e0f4c7b54d2f85ce45b2674d25f0f26195c21c801e998318fc35e95af11d645040f18f20993b190cab18f7d0dba06748a086530f6a0f4c0f18f4898fb1f3c55c45f98bf2012263cc4a9027a01221cfc783034a191433a86710e52170c74d839e982f0b5c8d2439f960e0e7c1288dab053a04d40294bff8fc6431c5898aa517fe2bd493d8e9b24452ffe3f18b1309b21de43cd8a7704a22e849114bb18c9e14125c8c69f16192d462a38cb293ab117c7e949c98c7e505a391c7210e4601224a6c4dd081925162a687fc9087093c18c48218d72129c35e47c98a1a144c2e58e1e8a370e4481844298a960b9c03f80e08493123c80040b58afe2b6c2708a410afa02d426d877505ca2f1c1088d7f003e092464e8574849317ec2ff851b1b66359205ac7750c2a02d41248bc704cf08442ab424989be31bc0ce939b04ce579205acacb033a185405a40c994821dd43a2861504922a9410892010a76106400e80c91b2a19ba124ca41195e10942708a8f003e280c5ca88f104920c04660424994821dd43a2863d0d3e288c5e282e5030a1bcc0e7940b049102d667480b51d050dd62478821051b15fc56d425f842248aa109c3d31a9908463f2842915722e9c86385470fc61f9c3e487930ece084c00d828d009e119c10884fc842710a455c87c91eae0dd452087e7151e1f8c58690c714ba2e9c56587e515d2280c109825e8f930dd452084291572431c52e85470fce2a3c3f18b0d174e1f941778a0304be0fc4943425f95d205445658091054226644b98adb1d0640a468488d711be2f0c2c28c3d112220644798fb11972097caff442986ea29043f28ae909c210a416c82ef05d61efc52e8a03151e14ec0398acb13aa0244624964317de3a0a214c4e106ea1f9457487c9091e06f418284288f9334a41ba87e51d06210c3f38a8e86eb1f943f187c9157252142a387670ed20dd43d98c2d1fa91f263f28ae90fce0b946948acb033a13843e48e8301ba0c1409d80b48f930b9427087e7033a) (ReplayFast.packedGroup 6 0x12ba386c5cb193a2b42383cad915ce172c56444afab4a560a094c0d90736005c5b78fdd01f61b7436a863f1a722f3409484af09ba4c3c641412993ba25c4585899713b628fc56c8ab715ce28048e188d31792216440c88f1202a1f6c546837919820adc4de8fed0c4a14ec6ce81290b9a12e452d8cd3104912be36e8b6f01b22f344ee839b1a72005c36090150fb61c3467b89d90e0e12ba386c6dd16de036418447078f321b8653f8d4f13e503661cd801701b234e429886ad87f22e6206cc39b16de1b7406c93a10c2f1dcc80a40d996de1b7476a8b6f0dba133430b84d90c7e4c3c2de801716de1b7436a86c11bc220e406c8d790b961ab433094c48d5b23cc5e18c832645185e2de801716de3f7407d86dd0daa1b0430b89d91bc22c6c06c80c712c626fc5188ad915a226245268a95121a29fc4f984bb065a05445c58fe918562274479859306e20eec7898cd281b32b245178b79152627c453e84bb1fd5031e2e580c7178623cc33080d9154519862e584bb2006188c2c183788c2f1b745b784cc8b7b13645a845b38f42299a021c04313f9134ea118b12895f28cc4fa8a8100e64b42111ca3115b2293453f822316d1108e1ea8ec4876f2bf456c8ae71592358c551439b802e18fc9c386d519f90de65738a8d02a228020efcc951529036654b8a9513da291c53c85831c09031e9b093590a22325404889ec802f36b43ec8016814b16cc5f64017814a093c1268dad0ee61b847ee863f002e0b94868818519d21e4c24880d90196035413b865702160f4c33080218e6e1cd43548048802f0294127824d0ede36b45b78fdd0dba008404083f90a06152c2a385310fb60edc00b4021814a36b43b98b6f1fba1b7436a80c705ce56a465787db049a093c010807b0b7a077c1cd814319062bf45738379204203921cdc11b23e6036a0efc24d049e077a063c6dd16de0294127824d1b5a1dcc36f86d5003a031c3ed8423073633c46498887095e320c53a8afd15ce28041bc836725dd12be5048a212b3e284a1dbce3513d6282c1578a4487372c2c538959f15a9031e3ed87071c9a031c1cd8a4a818f031c1db94cf095e29d44f4870d14bd12bea21879b1d290ede5348a4f150227d4b148abc818f32941cd80c714d22b9c56f8a811f9628521cdcac9158229945088fcb14f9031e2e58d78814b36b43b98b6f0dbe1b7436a863f076e1dc4052839b003a185c86d87d9095e137472389dd07aa0f6c85584410f2212c4138806b0606031c26982130b96284c3438ad089a70c0c30f88f309a6233c2738ab289a723cc4678bc309ce36c49b044af8c2e36b436f90db0d5a1f6c3ec839b014a18fc3b9877116de1b7436a84af0f9a137472385c913ba134c4718a5313f22a1456f8d091581238e47186851589238e3328d610605134e54b8a9313da29e46848a46895f1b7c36a8dad0c2e1f6426990db0d5a18fc3b9877107320e5c3e3804907b60f7c25746ad8e6e1cd4356804907320c4a30bc39b014a18fc6d68773076e2dbc36e8617053e0b844718bcd1a5d36ae3438a129a5f1dc426e80179906005a5e6c7d91b59238e6d687d90daa1b7c6d68773014a185c17084230c7e0edc1cd801d0f2243a230bc63f076e0e6c00e80a51b5a1dcc3b886df0daa43643c987db0ca213743ec8e470aae108c1ed84408847133c24f929f23050e6e052863f076e2dbc3708fdd0dbe1b7436a861723d634bc0efc31d1906238a052c63f1b5a1dcc3b883b70dc21b7c16790d9179a029430b83df03be0e6c2118daa83bf077c02487350d7d36b636e8b6f202919ae22e866a8853430c2144d45a55225825d5c7a125492dbe36e8941075126a637092e90c7e137c885845f27b22fb4247877528124b524a0c9a912822fba4d4cfdd01de1b844d492e9162b117c5b749a9800e1b7436a87f692833f7407786e109ae448c60f485f87e638da214c0490e62012a1bdc1171b4e169c0fa8dac8427142430a85cb085248da0dec37b1c261eea0a9c50d0c42187c0a9848b10be22c41f641b19e4249d200ac63d002a2f12021c941161a010c79981bd13522b5458a80070ffa152c4d48ad509ae219c00381b1008603b42d38b570c8e084a58ac0071db1219e03e85a90a0106c62a5886716164a1c0d848678f561992214c00715a904be173854b00423514214812f10ce02aa46ac07f25b119965858bab1f8d15be3d38a708363235456a404392823b640218941036206f43fe41b19476250458686652679010e0de81b0808301040218718837b1f9c58a41b1928206c4577856f03793d76ab180ec8adf095478e856e962b3d74585456f939203b20d8c941161a15bc559933d0362295c322930f0f3e135c56a41b192822acc7ae8b0b15123c7450e8b0d222e06c418e8b151883152c07685a71ec601f4a5641b1856a05ec1b08c4110fa2d9c0d890b09ebb25047e2456f89c225040decb0d267a06f42b74941800e250456a4bab800e2eaa7adc64516bd3d6654d80ec9e93107c6bb49418f9e250279cc4dd0a7e107c59c4f3789ba2d7a799c48f16293cbe03f8ff09e3f14c43bb879305d61ff278ccc890782462a512c7290b81279e16c8f188e8f1d1c57349d993b2279c51282b7148932965278ca514953c762a582ef1f152d7e5af8c4a9e370b64694801f1e333ebc64481fb031d3c4616c8f8a9e17)) (q (ReplayFast.packedGroup 6 0x1c140638c9314be04bc3f287cf1242279c52147058cd604bc47c8a670e0a23ec31b87e301da29c4472845f13e91c163828a0891f318dc3e78d7c91cb324c52f866b13d216042a185471b3a29a2382c637103219ac4f4812f144e324c52f82b70fc629c4119869f14c21f943e78cc714ee0cac382470f8a8e0ffc2218447082e2cf2335c0c70cd60b6c675466b992618dc6908a5f2506558c52180c71e3a28243f18a71046604bc513929b18822d42097c0c70cd61c3c78e9201025d1c3e31a870e8ebf02943af414586e205141dc470f8e1e0b8452f82e521a619ac52180c711ca29c43f1820f14e923964f48a690b02031c3a286c314ca39749d546c3a1123814361470f818e34bc53489e90cd6290c3878a09126614c453288f914ee248447248f98b02001c3ed8a671c0a297a387c0c71eae29840e9869f14e119ae06384d9049a31fa2c0c63519ee29a46308a630afa031c47c8a77123e1c3c2c9858114ea299c26b80ed12921b94335910b08be4e8c7a78b78929329a447c8a77123e1c3c2c08a6701da15f4825492194ee29a40638f1d174e347a48fc57d01f616542c28a7514ce3a9c07648f994d2001c6688a6691cb297c6bc87b71c951c3e3878c9314bd1c3e3db874514d2318453183ab1ba629843fe870f13d21c1450490c7174e3b9a382ca6913d205443a280c70eea3d5c4ac897f035e08cc00e8e5d14ca17548448a43059e289c47288f90962188c65b88f30e021c145e18a6f0c86350a47cc0c71eae0b3c2a3844707fe4e9a472c23302a2247c49088111032188c47c914f065252c2387c0c718c2298c7ab829f07561edc78e920105b628245138a43189208cc5cd88e5096a1c3c62c8949123632de3a986930d823c5c53548e5818e31845318f1d141208cc3d589ab12fe23941d98c41863a310474448e5913a222c7fe879f032a23925cdc3ab018e32dc44e888b1ffa3ac465c819101162e6c5324dd3884a1d140638c6114c6374c6308a6314d210941d58745018e1dd44f4801f27022e9c532908914860b64a1e879d115e29ba6e9cf1d275531862be84e118c218542bf938314ce1f8c0768a711ba6558c3ac4ddb8bb659226e9c0c701da190c5af86150eea137c209910b08be38f479a8d5896bf136c5af4dcfa362245a4d8c4e9136202da6e2c41909b617a49844db19d72139a67bd5fd14e1031e0638cf69ac715fc6b140c7818e123c7434d218f9e29da59ec3ff2c02133c71f865a89df111c221849d2c02133c59e8c56818f29b40638a092bfa1a1c53840c7818e2e9c53240c789de031c17789e905d6297c5218c61211229dc0038a670b963424668c58325b9031eafe866114ca031c630c63514d119862988c60818f18545388cd11bce13bc52185090cc2001c3b987db0f9e299c9d080c68cc329dcb038a5f1a4242244f444ef99a21de49c490c72742150c2988a6114ca198453b84ef0eda0fe43298129250513be53b877919a21e7453780d90c7e194c27787709aab19046c6487f8b0621fa330ca6914da001c3ed87d70f9e299c53886611aaa41a26cecb9514c121fe2e5887f20d13346afe8cd09a3f347c4f44d7d8f3e29da6bcc7e714e9348631b87cf14ee34847444d2f8fb25862690c007091e392468cc54b0b4e4a1c1e993a297db3a2453b4b3b8c860c3a31ac6370c6a0c3e1878e1e8c6f29d45f6926e8c6b2cec3f687ab1d121f945398635144e18dcaee8a6a8c6b297c3cf82b90c6918de3f2863714e52cee3e98a768c6b29d43c58927187a299c00385a11ee618d453586378d1e1fa453846359efa376c79046018f4229c43db8f731d124de426b85a7167629a43f68d790f6a18d43008f7d0802542c12f862b1b9918d62d384d720364a1c8d685450c6a18dc2ba4b3b9d124de42d384d70f4229c43db8f730f1218546908b3b20364c9c22b8d790b4e346259dc5a714e23dcc3c48d7916761ed46978a2729720c743ff8beb17ae0f240b883fb0802007c0e7929a9af32dbc3004d218c2a3a249bc85a714e21edc7b987891a423e1c6a6c69b14c134be3da83c50ffd34862d384d700fa4c9c5ab84571a3349543ff48e5906623942cd4b1f973a2c7a67ec1a50f0646c414e46c38d8629da67bca7719e31f3c53a8ce9800e1e645334cc1990629d2649c7e70fb63922454c00b115212f25fac1831b492fce5b0834d1b652fb60038c82979b038c41e475b85ae14f43ad4bc180da09725ccc7a1148500b60168bc4971716c439a4427884e13925bcc5310c15237646e84e6861b0aa418644bf8fe212fa09dd0c70275030e27080c296a30a8476846378b4e18da5a4c00728292a5e0038d4c949713645f6421d8f1208723d4c7950f5128561508bf4814b13640524a119b8a49ba403c007100d27d626b8bc082db13740b6486789ae219a4f8c24d1a31234626e88d09373135c4dc49ed89be3d1a06ec00701b9086e003821a93b3137c5a4497189ba374a471c4d51b9d20e60038bf28a37094428d40e9849a03a2412c72f1a411cd626c8f068e1b137429344cd8d061a2c50e44af8afe574a1f3c3ff09b235f21dbc051009a182c1f343098dba04a458786d504c104a65b786dd202a1b5436e8b6f002e0e6c06c81290fb2277426687fd0ee6378418483b714622b645688acd15761b84ad28a950e1a35821dbcfc30f3228fc1db8a8d0e0e) (ReplayFast.packedGroup 6 0x71c55281a5256515a62708481000e2c4c3fb85c7048a046408983cf06fe50ca002c48107ca15f400385a10b4e2ae42b4876d0c7a193c57f80051622314c5df868326de1fac5864c539faa09bc13a829f00d6314c3c5456996ea001c71082ff12a6288c5208b11057a1e2c4938bc9000e169c55c857d0ad137de26f8e6c9b2731ec9e14b7781e22dda5cbcbef1b262ae42c7861504f215f43ff927f067e2bd47908061242e30140778b96896b12d42e6861e9bdf1a745114b498c8e117c9998b4888ff1e0423f4deb97923d126f3cf4f0c1615ca67dc4d906aa33ea6f0c081180912be2e884ae96c71db45b1463389be046422f86329ba71e0c9cf9391052d36b62ce80f10bde32326cec201022a00e2697c7e719bf40545c8cbef24dd206e31f881a8e9b2e449378b910e9925164a28cde97232e440768d2b8c7e34aa662d5f30ca52e4666289539722254c076863f1a5e376240dc81b091d34be4a98dad01d933ce28d83930091254e67989528e9f1eac3a74cf381da2e443ba8cf31ded31ae12692d696ff280c5658a5d151e2ba474187a916fe06745894b9198d629045528a232aea34bc0888b9098d731ac0764d7f8e3a1ae2635caa514462e44aba863f1446095455286d518d623ac35c871d1a5d35f620284091bee2bfa6bcc4d90a0213f403e8b57227d0dd61ba8ab89a8b1f9c6a24b8795fe123c5c3437586ea2bfa124c249162535d63bc8ca0967b01fc59e4d458e9e2c4a5e8cae917a22c326a1c151058202e2697c68d15fd34866ff87409a3f2a940ee942d0e6649ea49bc70101da24dc3374d1b86260e4c1c880489a0f219433089070ff919866f387fd05c20bac00e849c81a70ffc33080d317b533de1f28ea499e30bd416c91b1074533ae028804d0c163822674c2f5231533462a384d9238d332e56c8ae7178623cc34f900314423c744ee4cc39a6a27cc6618a7e99472b2c7418ca2998f18f45e242ed85da3dea662c19d153532de3d59014995f326c5524c93800a007c1728dc70ffa2dec9ee910b01d91cae6a8872a98ff19243c48e6b0cfa070457f4b7d96fa408c2ba8579094a01225bec0f116f9316670b8316967b0fe428145e184e6316413b439d8b9617541ce45dd8bba178441b449d87fe151c2238443093a2cf2630d4670db216948254c598eda332a5e7cc5906ab369c1aa8bce98b3136462c8c05010241aa62ccf95110d2f3e2dd8da7180a061c5e782750eda31061fc8658979f369c0c385bb180a13ec5d84b9b849e2e6c6d385a70f5e061c6838bb18c8219625cdc24f09b23e5460286f10102346c95f8bb10ee102be2e580af20a12e2601b86f121fd2de63c0837d0a7a027437f930896d71a2c51b4b518fa628ca29bc5370eee1f6480a85e91bde16742474b3b93e601cc5544a9b8f42031a534c64309b24c3a512c2e31e5d132e00d84cb0a9e439cafc493f882224fa4f1c2cd1fb125260788b52925348943d5800719dd24863c1828f2395247e0d285c091f30e4c51248e5800e48923acc07311b91c363c0870c813f0b5c04f470f8f0213748fe8521013a191430e409f813e107c3a14705826a03d2361c7651d4516063758c568763187c310846d198904be27384e51e062daa063c637018e0ec452186c305b627a40978a630b021f94534870514ce001c07687e714ee190c52f84df1bc62d7c1268a652b02289a382c0c714d21c1438787cf0c864fca382c12f14c6031c1d88a430d860b6c4f4855f0e0a0a7c16782d9144e4a6c7478073179d1c3e534855f018e0ec452186c305b627a43ba87930fce14ec3e78a5f1d061c3a16dc2db06091c3e38280c70762290c0978a630b0205447f68621144e23cc12682cf119e4f5449484e68d87031c1d88a430d863ce4382870f0e5735fc78d46c399e229dc53095fd14e204bc531858114ca18d453485d51a4623cc46784e50f3a0fa45378a6b2ac64dda335cb6f098219521d8cc930c6e297c1d889e90b0219ac53286c313c519ae33583b104f257f406387e50e5614ec20c8d83003a06fc59d8ba48e570ec43f28a690cd61f3c52f95fd14e227a42c08a61172a23ec40c88f3119e09e40978a6314ee31243ce914f14de282454d82e514d635d4513466b876227a452f82ab04f257f45388581018e1dd43c987e50f9e29a453b8c4902a23c0429d8a61003e2e5447988fb111620648a783b9141208b45c481cc876357f4538812f14c6160406387750cd6289c65782e7240229943c98a610aa229a425d8c930e561f3c53b907f250a23ccab188cf07611caeafe8a7519d21ff2335c72b14ea1f9c335872b14ea031c3e78a770eb23d6c26d8e888eb31cac53a87cf1a721f9412a95fd14e23c2c54d87588cd71cac53a87e514d257f4538812f14c6160453288e50aa6298438284bb14d641cc1f48a6709ca001c5e4866b14ed239606387750e5629d43f2827914ca297c53482550f260bbc3e78a7701da190c4728f810e021ccc5ef81a91bd52396afe93a514e11c3eafe93aa8e0b1cac7ae8a748cd723c483f412fabfa04bc6978a68825f29c433588e5003a28240638705025e1854387869f14c1239606387050c7a324c52f866b13d216043ba86370fc6078c3f28a6514d21b0c52190c7034a24d416c801f1a891c1631b87051926297c33589e90b022e9c53287e514d21b0c52190c7003e)))) (q (q (q (ReplayFast.packedGroup 6 0x32643018b870ffa0a342728d7b060116062c0853f0c6223cc66f8acb154a2ae457487e3161a12ec6718adb17de3d743488af48c632b2c5528ab915d2233c5e186c9170e1d3c5898f5d01da2fbc36e828d19ee13922c0ca8f154a2ae457489530aae160447986c903c6208a2d4caa515d216a4056853f1596180c56d828d20063264021460392a600b42478bef0eea03b426f8643218624242f3c45f1e9e21ca2d4ca41154a2ae457489531406155c2d4802d091e324c64c80b5195d16a6574828d190a326a2c0ca03154a2ae457489530b022974395848f051a56343f18c9a8b03280c55c807304aa2ba454781512b1228545898a770fc62fbc1468cae84af2bfc5018a5d15d21384298854718e22a9498688ef113221f442882570b522a3c0a88bb919562c4c53b87e301da2f442e48e0f1d05095e52e8a03054a2ba412a8953035e26644ef8581151e05443818cbf1e26095c39683bb06de0dc4022887b0d0a08d22d4c5e70a8e16a455245e794ba280c152848f1c4d16a657f85818fe24b122b4c5351b89158e4ca896f168913d612282d1039d11ae175879288cf1e4c280829f1bf9100e15c945284cf271c5e689ca8383001c4c4418980163afc1f640c989ba3bca016c00700062bd40c48b0d12a603240168f1d247105be00d88a300a2119a016c00703122c340018af52472001c0c480c90b4e16743fe800712a603b406485a71626448c17582411eae007c0e78203005903260038d2f0382001c4a9848f100e2fbc53b818902de15f462480c90b42337a064ca8f14062ae4586895315d23be43fe80c904cd07060038953100e000c0c485531c5106260c480070fc62e420c4d123031203b438e94748313001c2ce85a92246135c0b789530312151c0e082ef05ca07461f880830a05070600387e312a6151c3f88a8f15d2135c5898a5d0f2634a456584bf140602441558bd902a229dca158a4118560d947e78f2b03f10626003800324f905be003895302de0e7c5ff848e82df03b40b78779000e254c001848f17de201c32190c3034a373c31886750806107c4f692b1182e155a0b7c00701da169c2d2859d0ffa51fc9374003800e000c0b78b130312254c9c480ed0c7e2dbc32984f51c6906260b7800716222c4c001856903121fdc3c589271792392c912863f1ffe440c0248393053217242b18565173e4f74565922118460f9420283e28313001c0b7926f000e05bc001927104a2168c974926703b615b422e8cf3063505be3208e4c8007001c0028aff00062c4c2d38b750b5a1d24247818300d22c42001c007000618fc9114003800600140b78189091e03b472491228313001c3d587f725d2060c2f3865482df001c3d589530fee4ba43cb85e7160e00b6a5f943280071eac003800515fe00b458880031482179c5e280698d16288a001c007000a00b40018b10805b001c4a98069091d000e00380032a122ae2001c007005a1fd457483ab14ba1eac0028aff0ad219242be89731332157c65384e10f361e2c7768a77124e24b4492892f179237ac5ce88110bce23947ff91030092047414c85c90aca4f7430f86210db61af4565922108d602b40e88603192a000c74b8b4702ea05ba016c00704aa1d143d580050ad215f42af8ca7151e0cb40168ab9091e2c440e08ae925d21bac327402d800e001457f91230b0201a49db4005800e15a42af8ca70c7a00140168b1103122ba43ff87451c9a19840e08a11157107065208b13151e26643c58927187a496c6074189800e0014016857d0ad22a3c58885a11626167455c81c114820cb40c4864f977e0f947194189800e1684327402d8c7a001c4a9802d25d2060c71f80ec805b001c4a9863d1c4200b466f8069a24616a4034402d800e254c31e8e210ff9001631e8007031200143308953005a3512002c0052a6119860038b11038218f42b48b130fee1c2c891878b124e2f242f3865307ca48822f3c0070c9d070631e800725d216840c3864f0ca906262f387f5000e179c3f88a410382280c2b4857d18f6179c31e91230b522d840c181888bcf001c0e08a031482387c71e85a722461fdc330895305d6007c2f34e3d800e29040e08a031c3e18f471e8e4d96ea00146ef4e3d800e2e443fb4e1f8ad215f4003859d1c3e1fcc5884e1f800e3c9455c4c7b95723c9458841c1800e07044a98b1114463aa40e087f50313001c3f5863d2a1231ec0c4864f1d21070631e80070382169c89185a90b3a3c740c18b610fed07060038e1f0c7a388471e95a125d207043fb4e49830638fe5b786549c7b387c0038aa5000e18f47108e3d038307049384e3d800e2c4471bc69b1619387e0038d448e930014602865a8c9f2dbc93845698ad21904003864f1482387c5b78e2124e115a6003864f1482387c3a4865503062dd48918b131c6a2c442b486529c6b001c5f794328e931db43a44e1f92a6288c15e8b108c9f0a7c0038e351c6e061c0c28b7512a62c443278e1f2196099424086530e931d943a44e37a3ca09dc86586549c6b045c71a8187007212147384e35822e0a7c0038e3504de1db432a8b6f180a4ab271ad0cb1b81387e14f80070c9e436c86591692226479432a464f853e09c413b824d030a29741588a228ad30a7c0038255057e0af49b792991406288c2b483f9157115a63c480070ad24ba40c195a10482) (ReplayFast.packedGroup 6 0x1a3c4e38185053e1a0c4ce89ca94231f7c4fac9df0fd6516a201c403134e0a9c15982ad1346266c4d787f502f6267c02f89b312a71a6c4e9490980be23be34d89b28807100c4cd82c5135e180e44f860288070a7c43989a3057226bc20188e593a6227e0bd899f0d361a3c34189b3138e272c43ad1b11799100e14f88730806268a439c17b133e21d43b588730a9e006c1ea90aa90e705ec4cf88731b1a271a43ac17b133e21d443988999aaa271a43fc9db0fa6277a43ac17b133e132c4e986830d1e272c63789c690e71a544d9464b80fe192c0c0917890471fac4ed4815849a0d3c92941b3811606ca0bdc03b007a009401f8023004e05ec3a588150d16275a3acc05700b226dc2bf8758903715fc3124815807600f4012803f0046009c0bd874b0c1a276c3f1868713a5202e0ce86da900f0cb49e6474f8f3e277a3a4c24f1a1a06ac028821f1a351c0e1fc8cfa8c631f5440341b587e213f20bdc025007e009c01e8023007605ec4b3874f0c6105ee0bd8749036a1a844d946618f3a20a20dac025007e009c01e8023007605ec414880b02f61c0c20981b50c7a009401f8027007a008c01d88290cde1c9440341b58c7a05c40d7805b00ae017433089d70eea3ab433a8227032233440d489b70e9a3cdc3ed88350f6e1f644dd89af1336329c4e182c119c621d40da480b8ef6201e3ce89de8e5b1e7c4df4703804a00fc013803d004600ec0bd88290e061d3c4eb869d13a6009401f8027007a008c01d8f3f0e591efe3f289c28f531f3c4ef474f82f603b23a4c0ed13ad1cb634b89668e5718f414847038f2e276a375c3f31d4918e604880b882f705ec4eb8639138e1a744e98f4d0d420fcc4d9463982f618c2107c31303ba516407889ed0092120c701418d8f32329a0bdc63913b605ec10789d3035e1a4c34f89c7136631ac668881b0dd505ee01f803d0076009c011802502f6274c0c6869312cd06360c6863913b6190c32a8b6f0dd71e644df417b831a05ec63389c682f7268c0bd87750c6105ee31c89db1cfe06440bd86eb135e0cb438146eb8d2e1baa381c815113e0ad49e6417b82f6016c02b81b5056a0af44d786eb8fe2275a0c6c1af031a06bc47586eb0c863b12375c6510c8657ca36dc7a113551b263218d7e8c7318e44d787e70fd6275c330c69d13a518e631c89c70c861b7432983e5035e193c4eb82c30cc2518c7ca857d06aa2efc4db400980123dd2330c1af0c7234ac4e3464f9a56190c36e86531efa0674ad946398c721a4c4e946398fc618c634b89d68c1b1e643ca8ca68c071fd44e945e78f2a277a2dec795005916be32191930cf116a61ed87708b033a7c852454d8f3e26221bacc7f10dd0c1e3218ffa860340f431042498f56392c91290150492095c0168b110f5640549128b6f15ea392c12483011c3621ba180d0150b4603bc80f8c1e84af191c22f904b25fa4ba2124c7ab202a48940168b110fee095c12480032095095e0168b1116de092663f8af4842300e42d78c2c816b03bc5be402d805a02d42a6824912a6084458988072001092612b8953016a08445898249161a03b42de8af5005a392c80a859d09ae4d9c6d68049115e48e212bc0b504922c3407685bd15ea1dd491c40b5805a1f9405a8cde814b194c32a84010306029401c40b5816a18e401642498fde00b205ac0b515ea00b42ce8a4a816b00b4aa484d70b3a150c07683d326ce4e8c7a78d1f009100b64a98ae9016a00b4586824904ae3c747888f8b1266280c5d38a5d05d62a3c3fe815104222a9425d8ca3250e0f4c4fa4257849200b40768b0d15fe095c57a85bd2bd5095e57f802d19f1092605a895304ae09243bb958e849309244a9825705de02d47c5425795d2254c05a8807051a0c0474183070eea3c4474c8256860f0c04124c95315d200b45868375154a084412443018eee02d44a987bf0f25095e05a8953178e2902016cc990fc649c43f19015016a00b412b845f2745095e05a802d04ae280c4338e1b2095095e016963314ba02d426b850100d6254c3f88a8f0fc62c4c57482ab04ae1d943bb8acb0e06214c61e90ef14820204a158c6122ca46548fb425792a602d4056802d178e3cac60f40b595d2254c05a84e10a96151c6388a03154a095c3ba8301151e16a452083070fc62ffc5898a5d0f5200b4076910b1cfe35f42e481911c150c1e3c882570eea254c07688af016a151c5528ae9161a12ec2a58a0306022a3c2d48a41056e054400f84e118e214c4a1e91850ffa29740c8809119460a0c183888f21e2459440885808b530c044a982570eea02d42a3854b003e14c41728dc701da1ff426c88af0c860674a1e890916fe00b42f34301816a1fc42a38e2904ae02d407687e71c1a2dbc809425784ae1fc42d480b484af254c05a854b0602290412b8bff0b510c0605a83010fc616a657f85472bd90c0618087fc8b0317245e84301816a2ba42708c710a8e2a942a58a03151e054457f8b1310fe2b6c1808779049a318c911430192a602d42a3854b003e0b942688ae909c231c45528a03151e054457f887f15b6135c016853114ba03b45ec8a7722c631843068c24816b254c05a821119bd02d66978ae90b0216a447988cf0c06155c66f8ab912a6078c180880b051a02d424746038b0216a44798bc3119e254c52082e5154a2ae4574853f1596)) (q (ReplayFast.packedGroup 6 0x272c05d806b16611b6e018819101d2269c201805b00b21b6c4d583671ba2361a36dc24f02f6267c0c2863113a6100c02b80590d06272c31e8bcb265a120c4cd92bf1f723472318c4030c621e2a14ac031032203a44d3829506e6506c44e46318db6514c49888190c611b6e4e18a11135e1b6c65389df08061e2c49788110fa252042c189da87cf14bc1f346619c2a1eea14ac0e9134e100c02d805906e60ee2018c295136600fc01e803b004e008c0128899052a26cc018803f007a00ec0138023004a1a2434d89cb13a618f473f8d850cc11b6620284091c76272a362c5451715197e1aa906a852b0a544e5865f1386227c4dd86451749197e02d803f007a00ec013802300ba00942f389d30db21c04396804f009a197c414873f16fe24b448d87530d8a2df232fc5e713a61b643968295139600c4397864313be2e9433a89bb080a03a44d384031036197c4d7481b88061fb44ed8c230bbe1e6c4df939913551cb62f389d30db20a544e5803f007a00ec0138023004a1cb402491290e621982396c03f007a00ec0138023004a1cec39986618cc2277a36cc295139600c401f803d0076009c011802523a628522f3c0e9134e1fd44d78631212a227214acb7f052a26bc2f389c30db6329c01f803d0076009c0118025125e204439689b70db219f44b3472d80b2017440d46d989b2530c29786d913751b6e07489a70806197e1b98bcc8bcf2e447d387950bcd18c607489a70806016c02c83b906e6179e3ee89de852b2e4441184030f1605ec4cf820f1336100c02b8059125e30c4408944702f6267c107899b0062016402e87f51386188c31286390b92160c2c789bb137e26dc26d8f28841f09141074267830a197a018c03104ce2e1c65342678db600c601f803d0076009c011802500620d945e889af07020e0c1c2804913be099c4d9829513a61a0c4e584170b821cc4330429580620d945e889af070a27d2133c36517a226bc34d89d30fd61fd44ed85e71385083e17489748063099c14a8403006226ec3be89df0c621cb43b4876711e61e744e7879513b61fb470c93570f3e1724a2789be8063083c07489a708061e240bd899f00b60164284872d0f0e227447987b70772329c4d786d90fda1e2c492892f16ce30c431c899b003600c42a78c091346022ca4c429584ce1da43b2840300b601643bd89df0e5a22741dc879f0f3a26bc4df89cf28fa115c14a93451c0601245bb8795067e276a396cc2916fd083e201820f0c632f344d7420f92a6270c4d985e713b61da419f83150faa277c34489cb0c62273c107872c8bcf21cc5cf85e692a726cc5e889af0fea254a2f3c9bb0efa179a5e8c403179b426ca324b7d8fa6276a133c267125e2dfa133c81104ce277c653877d13761b643e988e58f32276a36cc9c30b964d5a31cc0e9134e100c02b80590c710a5601a803f007a00ec0138023004a3f7436c8bcd12cd099e40887690ece03a44d3803f007a00ec0138059004601740128373135e099c4e18623290217245cf85cf0afa26ec4df87810aea03bc2b9874b052a509c8d542958ece15cc2ba80ef0eca05ec4cf867d138e0c2c92b81832781099e07489a706e626bc3f6945a81d3100c02d803f007a00ec01380590046009407489a304ce26bc472878b125e24c46188819279a0ee4403831f06ca276c4d5825116fa0a543c187e90e962e4634189d2852b05ec4cf805700b20a5414e82d703652df65c88b7d13a52e4613389af01d2268c201878b1262206440389db0fd223925bec03b007a009401f8023004e05ec5be899e91cb270c13389af01d2268c201817b133e016c02b80590f1621cc4978931173e30c44088819137652049e683b90f0a15f418e831f06ca26ac12883151d823cac4cd80bb00e626dc26a85050c070f5c3b8426784ce26ec30189c3113f2e7c439c4031e45099e3c2817b133e0b44201805700b2099c4ed879b0f1626ac4978c51208630c40d942678fd62392074c17b133e227c07489af00be26cc12686890d2a099a074c17b133e0b2c44f88731386100c5bf824d00b6016402e892f1262204440c8623279a0ee418e836513c603a44db89bb19c62e425e6c68f13a52e7e2e58b918baa329a5bfc4030f15227e4cd817b133e100c02b8059113e271ca8f806b1869227e4cd840300ae016444f808b017330fc05c489f82f6267c01f803d0076009c0118025231219f43a548998d2a259a325c4d90c95100e44f89af055a269c0bd899f0806274c5bf89df1132272c0d286451b092e1e3d389aa9133227c4d782b913460ab44d3829f02f6267c33e889896ff100c4e9889f135e0ab44d3803f007a00ec0138023004a2e1c5bf874a970f05ec4cf803f007a00ec0138023004a3a6c3304b7f913e26bc15c89a3055a269c14f817b133e1e7433e8b7e8807100c44f89af0572268c15689a7053e05ec4cf868f0f3a2dfe4e38d95139d100e44f89af055a269c15c89a30806270c0bd899f007e00f401d802700b2008c02e8025194e2dfc4dd85cb0c4623cc5e19051011646245254b7f913e26bc15c89a3055a269c162899b02f6267c01f803d0076009c011802522122df60d28a4b8d061d2a50ac68f12cd26760c28814913f28444e9899d13460a9c44f89a6933b28444e9817b133e267412689a705662426484899a933b05ec4cf8a1113a6) (ReplayFast.packedGroup 6 0x4400982b90bbe262c30681b313261fa40ae8991177630ba0d9c53f0365057629f89950cfa263431f815d130e265c3cd897f19ae13d2306c5df1316004c008853f132a0ae433e898d12fa1abc444888d187a240c61786831322264c31f86d50fd219544cb81711771177e29f89950572177c2f3cbe90d5d177e1d587b70a7e18543ff80130022265415c867d131a1fec373815d130e1e2c493892d187a240c61789910c7e195426e8171184232a44bf453f8a7e2634155867b13250aae2ef82ab133114fe29f89990bbf001c3e785a9131114fe14a853f12f21f8c34389928a7f05744c381e3132e14fc2c1c795133114fe0ae898703c6265c28bc00709eb1e644c4415d801e004c0ae898909ea266429f84030fb21dcc28b898b178623cc3e787d70fb6265c4c989810b06348c343898312f2569469389768a7f05744c489950a7e16a63cc89968a7f1a0c4c984f50fa22662290cf0f0306369a27ac15d0a9911563f789928807177c2e5802d0fb2262a182c98904471f3c3cf899882bb05744ca83051316001c4cc8013001e175428a883b125e19f44c6801111b6240c617899116de18fc111899322061a24345898312f22f144bd878b100a259414f82a712ee26044be801b048a0e1c27a8daf0092056c04d8d6f1bf622ac6ce430582ba265400389990a1200440078013060a264c5a6901d0d1619f446d8979131a240c617899116de18fc3fa8bc513020ae44bd430582ba06ce341899482bb001c4cc815d000e26640d988db1206088c4c982ab8fc60a563ca89968447004400987090cc506ce00389991316175400780130a29069e3ec818d933205763ca87e5132d03863f08980815701fc648864b00360b8c0ae824d015603820bdc63d0832312c21e84a109ba1e92083c50d157503a612681a523160b2c32289a08177320c3d38ad880bb365c519405b87320c5418980430c8e03ac5ab86b71c3a1f3c38f81db23ce1ed45ab80390c8e120402cc653162d010e0ed80eb08aa00e201fc04d009e346c09b403d95aa1f8c56b403b879244840e740318062190c3ba872f0cde22bc2d4876f007500c601e80ad0e5e0bbc3eb80430eea22bc3ed8643189e00c478e87cf000e1f644ee866f080a0c1401f8df3042a0f6441286c100ae05c402c879904450166056804315921c1c5518ccb0a19015e1e88656807f001c4ee86430e5e19bc202803f2272190c397866f080a001c02b8aab15522a442e58d5c80af190c397866f080a001c02b85c928d6479a02bc50d1a2e2f0c08388f31a461e6454a403f93ba2b243838ab7034e345a01ec7d90e5e1f6c3218c4f0eea19bc2028671032200c43e78007007a27cc3cc8a00807b00fc3cc803d14fe0aac526403f95922a343838a5b01220aac721403d8f323efc55d890d149a39043e4403b8c861dd4397866f0ee20f6472f40318eea1cbc480402791b2475a012c251122d008e012802311c90096653945b004700c44eb805b00ba26fc07685a70046266c2a58d791a31008e02c89bb0062275c02e805b0fca270c3f389af194e1f8c4e9803b007a009401f8023004e015c3a5817b133e42244d390c70d0a26ca02ec74f00621f3c4eb405b8062275c02d89a3033a015c2478e890f51016e01889d700ae123c4df89b70fc6274c01d803d004a00fc01180270e9601644dd817b133e017412a80bb00e6266c02d82ef13862e7c6718d6311e626cc5e18d57129502ee01889d700ae123c4df8059136e26ec02e805b138615fc8598ce280b700c43f289d680b3015c01889d702f6267c02c829f05ca0bbc4d1899b0c1a276c5d3848f137e1d643df40598062275c3bb8c0100ae00c44eb817b133e123c4df805b136601644e381e311c9016e0188d2913ad016601d803d004a00fc011802700ae19fc3a540578176516c05d803113ae015c40589a280af00c44eb87e300ae05ec4cf87750fca1f9c7c589af1386274c02c805d00b60adc150899b134e569429f81a5136626ec5cf862311e62f0c28686910db2271a02dc17b133e00c44eb80570fce26bc3f289c30176016402e805b13762e7c31188f311f62f0c40c8dbd0a1a5194045840506e61d0c4d3405b82f6267c01889d70fc6274c01f803d0076009c011802503c634a44b386911365015e05d817b133e00c44eb805b00ae016414f82e505de0bac16c89a3133626bc4d383730772227442a888b02fe26ec5d38b73136d02ee01889d713be06343e789da806302ec4e18025004e00ec01e803f004600c44b3867d13961a544d9840300ae016444f89bb09ba1e0420c878b10e624bc2e48c310a4214ac29e81b281770094013803b007a00fc011803112ce1a3c2f389d2806300fc01e803b004e008c012863113a6292c31889d311de05ec4cf863d01762f144d1840300ae016478b89b70062266c4028073186500c607489a702f6267c31e80bb178a268c018819108061cb44dd889f16fe270c492893116ce2064141808b052902ee31889d30062064407489a7080605ec4cf805b00ba1b0405d89a30db6272c34d89b30f1624b4492892f1262246c5b38c3110321d4c141870101163e3c4dd889f0c72270c4cd8295969626bc14a880710fd1cb626e841916f11b6e3188b9081771b6c4d7863113a605ec4cf89090c62274c201817b133e015c02c878b125e1a6c3418c311366))) (q (q (ReplayFast.packedGroup 6 0x38e14a8979004a26540ae898f0366260c3c5829f0d2a263431e80e313020bd615c82ad12f60b6e6c6897c81c705744c7863d004a2654071897d054e25ec0c28bf281c718f40d28c4f01c6305c3944287852a25e402b8999004a2654008800f050e0a9c4bf8dd712f506ce0ae898f052a25e4012899500361e2c16d898100be09144bd8c8b03650b6e0ae898f004a265415c82ad12f625f40d291891b5e44ac9c84295804a265435086970d3a260c4c68993052a2f9c012899500ae266434e89930d42260c0ae898f173a2d3418382ab8f3a264213dc63d18d609ea14ac15d131e18f4012899505620b1c15e82c312fa25dc4bd8981049a09ee455870b23d50386006800f04f5015e012899500ae25e407082238d42260a070c0e1130e05744c784190446015c3bd8295131a18f48464295804a265402b869712f1088e012899500ae25e4070898702ba263c1118983052a1a5c4c6429588321dec31e8f8f0e7219d433492f680af03844c38985004a26540ae898f00220034007805712f6088c4c191a9034e25f44bb93431c45088e070898702ba263c3bd8025132a074c4c987250d2a263420f91e283a7009434d8994838313745a7405781c2261c0ae898f00ae13740e0898b0be62d3a0e0c15d131e03844c38057235225f40128995034e25dc1598007131202e42ef8980834f106429e870e80af05744c7877b004a26544c186950d3626344c9863d030a1c9402b91e281c3001c4c48985004a26542848b4d11ae2f24070897d031a0acc15682a7056225dc4c0897b12f2017c4c181c109ca16240d341c182ba263c1f283e9179626320c6c509027700944ca8f0d169903862848025132a2d3441d892f0f1614244c28025132a2d345e188f311ae2f24003898902ba263c070898b0afe139409d898105860ae44bc897b19c6462c215818c827704ec128897f0f36069e3ea899682770e2c14f815d131e00944ca883d12f20b1c4bb89ad1ba503860708025132a05744c782c3058a0ae44bc897712f604ec8c5818d85ea260a09dc025132a05744c7813b134a1a544c6413b804a26543508978804b069c4c58025173a088c0e08986804b00944c087db133200944c087e70529009642880251306088c4c3815d131e00440078013027625f40d3898b031a25dc900897b05420a0c447883b0609070600780130a2a41442ea81c0831b00340078c468277069c0c683ab10a205744c7802513060034007898b03a625ec90082cf12ee350c4bc8cf119b2067409d41d3831a26144288025130605744c7800f137a0b6c4bb418d90a205744c7802513061dd4006800f218e32844bc8977034e350c4c540258556074c0ae898f004a25dc78e8582804b100c4cc8223130e00942ea898b08060632012c223130e0aac00780130a2a236c45e802512f610b44c586910a7e2632216c2ab03a605744c785431266160a012c0130446261c15581d302ba263c0088e0b12fa00944c585431e22160a012c0130446261c2018999001e145446d88bd055605744c7800d09761e7421686910d3e26441f2898d12f23a940128b6f1d11100e15581d30446261c0ae898f0eea00340078013000e1f644c4898b0806143c46d88df117a2164348869f131a25e429f93a10fb625ec4bb8981056e3b4a0e9c1d3131a13d44c5869108a913d64c281d3131a0fa41118987001e004c34889930fc6265c82788cb173a0c162878dbd080607020e9c1d309ea26020e9c2ab02ba263c0e98977060a25ec3ba80110a2e262c3ec85510fca56ec4cc958f132e25f447089788a2f1d140ae898f04460eac4c38985001a004c30a84bb0a2e10b41f28ea50c6226643fe879d0dba2642318c0130446261c30a80070f9e26244ee84031ab9145e00788b9117a2e7447a8dbd19c607060e08998860b05744c781d312ee04444c9830509eb1f9c3ed8cde860b160c15dc2e71f16357c088863d265a07fc5e58cc7030a35ec12780d507a6120c88780570ffa1b8c37d41d3884a088c0ae898f015a007c182829f03a63e2c2ab87ef0fe6260416082b712f207fc4bd41d3860a0a7c21280ad003e05744c7898d03a625ec15b82bb054a26044bc897d034a0f0a0e9c305053e05744c781d309e90c162128517130202b44c28223130e05744c7830512f60b843f985571f15145e21280ad003e088c4c3898502ba263c1d58517131a0c144bd811103fe264c2c1c69f12f10c16006800f00e602dc18288508a2f26140ae898f001a003c1f489b100e625ec34c89791b8e13d63488992860b2e747c94223860a26340ae898f09ea1f8c4c98223131203b43218b5f0d22260a111c22309eb265c27a89930fae160a27ac51713021f6c27a4517932e1d140d383ab0a2e1ff2155c2ab132513d62c18996860b13d44cb8631060913d627a8631800e26647ac82948a7f05744c7800d002604444c9869f097625e48ef842c81730034007815101710d360c282dd048a073c0e3834d23e24db41339557003e033c476434d830a0d343208b6082bb05744bd853f132a16a44cb867d131a1a0c344868b1326260c4bc8c1b0dce06143b68f0f0cb638944c283e507fa1ed42be8c528c1b13745d045a98a2e160a0aec53f132a05744cc800713121a0c4c987d10b51177e3ea85a883670a9c4be415d82ba26040d989930fd60a520aec53f132a) (ReplayFast.packedGroup 6 0x3c0af8027019e02f41be802f292e09bc05c9130805f14f42088e52804f1fac1a787ab04ee2ff405c9497289627845b68060801f1fac3d580090a7a017c16f8789004e2ff4a4b8061001e16b40c640278012017c3c4807b001e0d3c16f853d292e09bc02f807b0172136c20893092261003e3f5834f0f560b7c03093dd031a2d5c0508b750aca08e474083ce80171fac005805f0f5e06343ea88968017017c00491d50faa0d3c16f87b500ae2ff4137807b0b7e00dc23e848108ee002c00780270c82062a013d3a9112d003e29e805f02f6062a005c53d082a10f2004c0090faa003c004800b00be0b7c3f087df0f1624bc408800713ba009c0178cc10672093c1c28313016e0f3c0a18621163502de10b8d4a805f001c3839139000e27740178bd300d618dc19c8570805f2aa42e58aaa804f0bf4012c0bb1981002e00382df0a9201fc9d8802704e603845fe916907f6140c283876b219611dcad78cee8013038c004854913720d2c070400981c602dc012800f05be02b400480fd16b636dc0068023084a0eac3c5892f102224945ce8b67177a249c5e4825502ba4d543ca8fbd26f248f4017858d0b222c7c0de8093036601dc27481d31066204c45388c50c46002c34784bc83a7093c5bb84891b4201240a180a083670034011883f108220cc4318f0482bb4de45e9824f11ed03f60078025016e038c004805f015a0eac3f5878b124a24bc5ce881102ba06342be87af16ea079ca5f87a11f7a25645328a630baa2f4c31080fd07d629c20c6c34f295a3c8471c415d801e038c3f580b7069e009400482df02ba2c043d08a6f049e3edc5fe807b01722cd20aec00f01c602dc012879d00131e2402f82df15d205743f5878b124e2f24004830f049e2e5c6678bfc80131fac1a782df031a333c5fe8277049e00244f084c0831b15f493f8f2115e905761248b1281c7038c3f5901481c702dc00780e302b9059e3ce8ad282bb0b7c3c589271792363c1a78be3049e2ff4035807b02ba06342be8166831b52b444b416797a6370a0aecae9051a333a09dc7a714ed038e16f87890a9201fc0138bfd0fed02de3f690150fda49bc0b180b70a9e038c02f809f0fda04ec02484c30c760b7c10a815d0ada44c420b890b2621057626f8c0a827745a4937824f16ed038e05b87ed05be058c2a7809f22d2028493740b78f1217ac2f780490fea02dc03087ed16261e8453a8339070207746ee40a18702377410b83ce804b00940508a5a81c3009c9254025869e003c16f80e1149a038c5fe924b00d629248b3802481c703841278a430f4e2932070c00714ba03841278b9881c30d3c79382df17fa09bc03d816701733014a1f40b78f2a0922050c799149a001c866400f801e0ac402f86970d161a745288a5304f6295a04fc4c70b3e18ea012c7ed149d00463b785490049003e02f800f049e28240088a23000e1e9c50940578eda31ac6ec91308023017c00840278ede009603f81f88023093ca2b400f80be004400782df04de512c4f08025143219142098027000e2db47594027942e1a3c8468a1d0ef639ac3f58fd6804b19f450b401180be003c16f826f04e2061c00891ea802715f47ca40118c8222ac50e86831432321c1c780d510bd003e02f834f14420ce4a20400d801a16a44cb400d801e260400687eb132500360ae898f002200340098f1703a6260a009c011001e260436e89910faa1e744cc4011931a003c4c08025132a1fac3478992801f00944ca800f12fa0ab42f3400f801a1364008899902ba263c0128995001e25dc009829f05860ae44bc897b034a09348d791771be1004e009813a801f004c4c38025132a0b1400740138022266401289950026262c0138977058a02e2013c15d131e1e0c00685332332009a009c0111332001c4c4800d10721e9c4bf4011804a265400889790026261c02b898b044605744c785690a99015e0128995002225e41618057017225da02bc025132a003400984d9130e00444bc815d131e3bcc1114013802225e4012899505860632007c00f00264072008c01102ba263c31e800d0f4215344bf84d725fd00460128995131a004434a8982802305744c7841302ba263c0d287830cea190c155400d804a26540ae898f001a003c4c28057052a25e404f897701c6260416280b90f16262c492892f173a30c45a680b701c21e04035897b002225f40d2951f2312462c4c680a1050e260c20c81c123a216bc2f8872913990046012899500ae26640718981013e25dc162878b124a2d9c008800f0609038e0d980e3131906ce0d98993004a1a3c4ca41b3804a265404f8977052a25e40ae898f01c626340d988050f161a544bd82b3130625f40d2912b0e7906ce0ae898f01c626344928b9d050e2d344c1830713221e5c3f5899681c70a544bc815d131e038c4928b67173a06cc6a88b4c81c705744c7863d004a265404f8977052a25e4402878b12f60a7c15982da813f038c14a897900ae2664012899502ba263c008800f124a2d9c5ce8b4d05ea027c4c0897d060b0dcc69e42f582ba263c14a8979124a2e745a681a713060a1c4c68b671aa206ca143c0250d2a26520d9c97d050e1aba071c29512f200944ca815d131e038c4c9869b1306069c5a6878b0d1e237c4c688910366260443a828712f906ce0ae898f0c7a0a7c01282f51329)) (q (ReplayFast.packedGroup 6 0x522a069c0d30939080e1018a068853136487544038b721bb41fd946087df01fc17181850bc10fae3f787d717690fa631e8ec48797097c32c43b192b61ca46818048875f18fc62b43a983da086a1cec5490a0d0e2e1fd8f6c8707451c040865e86fb1e0c49a436380a20b441c38c68860b136449c4061800e0134078836300c2093c029813f26063232030c36301e2135c1be87ab0b4e03b47a78c8d1bee114c8e28061060a450437787b486fb0d6c1b1c4d70532117c3238f4f2246076c97e82051ff10d2e5818a39054e29520f9c0f103e60d8c64641f386960e0c4a480f109ae04cc1b18f4f1bee114c28284fd060a45149f2803303e6020c06b83ce86c7001c981834b870603c426b845f1e9e4154891833783b64f92186c0f1009a3f3418a80530c660d8a183c0f1062a3f3422b863300710c1602684d7224607847a785051ff2114c8a08115228a0d8a151cae5158e487c2e5800715ad02fe7458a1f05462962050c773014202fc80a428d9e9a2c1211ccd070e9902fe3f180a10ee600b43cf8ad51d120674518877715761dd4568828d1f7a3a0c05f87790fce1c244b18a7f02ae0a848138bdf128e102c445823883bf077c56842f589e22af216dc32b25110aae3cf802c852b05bc067428d8fca028430b40238046158a006c00d00461772143c00d00460ec2097c023001a04ba0a3c00d028d09ce006802310050926011800d061908f6011800d075d08e601191f8846f00340118cd28447008c2cc42218046207a10dc023066d085e00680230da5080e011800d1f9107d600680231ddd074e0068023168906ce0068f5e831b00340118b4282f70034011883682df008c006883282db0034011880e82bb0034011882c808b0034011804482b7008c4064131804620ba015c023005503f6011882a81c3008c40440cf8046209a05ac023168d028605080b50fca1dcc924802c8143033c05a87ef0eea1ddc050876726ce086caa486670fca1dcc01687690eca1e840638dad009207748fd80e1090600e4102945908be08a44a140e18eea1ddc06fc0a12095033e05a87ef0eea1ddc050876726ce086caa486670fca1dcc3b48765135210040528efb0ebe23ac6ce86b90e8237fc93740c58e46398a05ac7770eea086c067854701fa03b43b9802d016a037c3b987fd0eea1de43bb87730436033c06f80c5005a12fc3ca8746818b1ddc3ba821b019e151c07e80ed10ca1dcc016923f016b2a6c3bb8775043602d406240df8eee1dd410d80cf0fce21943b980df247e00b206fc0df0fce1ddc3ba821b019e151c07e80ed017e1dcc01687790ed21d943f88ef127c656542ea80e1224609040b7851d0f42031c8a28b7728b20d941c086770092222ca778947200903863b987e70eea1ddc10d80cf10ca03b43f880e081fb1d9c2d28c2c81bf1dcc3f380cf01da49bc3bb877504361fc43f388650ed21d9c19c8e2f01be4c4c89184fb04062d22071ca81073a29f2067c0ed019e1ddc3ba821b16de038c891904a81c7033c5b794f51df5033e0678773005a1dd43ca822081c349bc06fc7770eea1d9c3b280df006e115c8b18a971bce12a424189d881bf1dcc3bb87750ed21d9c3b2947d07020e0c024813108ba4da2067c7770eea086c3b387650fc603b42d3878d250e0f4c54b85790dca13ca05fc773005a2a6c3b9802d0ef202fc52d80cf1cea02d61a487690ece2c6405a40cf8ef202fc52d8773005a033c73a87e30eea1d9c3b280ed16322d5c54b40cf8ef202fc52d8773005a1ddc3ba8e75043603b422b80c5a1e200e205fc7730b7902ee2048ba881732bf43468aa28143167410d409fa93a142a02bc26314d900be3218428801f1064846400b8c86312a004c2df0012002c0b1853d001e17a404f949722d200bc2918271017e110caa583d32719003e00587ed0c59002e005800f00ae0ce401240578012104416f80b9047a09dc0508057001214f429380bf07de10fc23982368173028402b80370012017c3c4818b0e5a0ff4208864107c622ac23c80588143137400440578012137400780090a7a0b7c050802f0176015c0ad860f1cf6031406794cb0a4d015e05d802f0012003c050853d05be015c06f852700f61da411e803903f607d41e7813f01ea03843074057817600bc004800f014214f402f82df013a183c73d849f017e10f413b80b905be09dc007805f006607ec88781f50e0a0f3c02b80e186324b2205dc02f001214f402f82df292e4c2413791eb030e44c2050c77d014202ec3ef84110a7a149c0628e52817723641c686050a7a017c16f83cf0fbe08e4267803900f6037c13b851f087a02e61f9818a81431df4374816c804f1c14293400f85be003c0139169001214f4005802f017202ec02480a1075102ee29e91d50bf6525c6c991ea817302742ff8528805f10440044027801e002c3c480070fee00dc00484db0a7a0b7c26483a90672028420893dd087a12049e0400f801600240078411004e136c29e82df005e132422280c5019e0f2c293402f82be136c29e91d505be45a42e3802f2996149c0628e791cda110a017c4db0a7a033c9ce8442804f056c26d8411005e4f7402484c5004d00be127833905be0e046ee81d703ba1a9413884c9019e34548f640278a7a14a40628444801f001c6c7800b801214f402f82df0f120d3c00584db0fd6) (ReplayFast.packedGroup 6 0x1f5c5858a2104661a1c57e4277847600c43ec8ae7000e20d43ed8a01151a1f5c13b8d2905b2457c1678a3f093a277455b8fed0b9225c213bc031047620d413b8547218e007428342778fb22b9c018823b106a28045648233000e1c1c3ed8379151a02844ee8ab701ca3fb44798a3f119e2f0c167824d01861444035808b2a3e437a11dc7d715e6566c119c03101420794076421f843e06a2018c7d715462c2c918823300622882119caa30d3e2c2a00cc2b7035e10943ec8ae7000e005c4ee8ab71fda01cc8e187070b9a174446e88d31a52006440c82d9103a296c117816e843310743bd91e28427190426e877d27ad07fe3208d3e838f028411d417384262b8a0a5c2370775032e26b85a713aa52b205ec11f0a2100ee26a87d50fda1f9c29984550196191c01d8da70b4e1ecc0a580bd25464cf47558d4d2555052e26a81db25fa37241ec845b099e344c98487691a41032e26a853308aa1f543f687e70196485c19f8da70b72169c0ed853309aa0fc4208864704322f6ca5d84cf02e610fa065c53302961f540ff8bec8077135422a87d50fda1f9c90b803a817b135405e87b509fa0fd45eb40bd85d2135432381ff0faa1fb46d387b30482071c27d821901960124307926d268a53ac1ec80bd0a51032e04e8d6f071204fca4785290f02032a10cc41b1b7d071e12082e909aa2f6c1e883d316721af4ad7948f0f0252dc0e3414b85fa07fc3f682190036052c5ab82770c8e08ca13bd4ad07162f5a119c5b9297608cc1f88bda8467104484942198faa3e620a5c07d029507fe2d38867274652b422b8bd680771f9c0fd84ff04560ba402f8549007507ee31f86dd0b8900ee00d87ed0fce2c5c01d894f03f610bc20b8fef2c022f520fdc9d10c863de4250847322c217020e6c86f15e906fe2dd8c3682970ba4336412580360b8c0928a24828b072c0fd81cc81a7005c56b803d8d2e284a00bc017007a39dc0698ad481b31e6c56c403d828a00f454a814b005a03646e7816681b3052c01680d9014200f454a95a513e60864566814503fe29fc3f18a4d21122aec29d8d2908321c3426e8d83261204f40df860f095a47420a5c7cf01b100f63c480d9029600f20a2c78901b200f400b8145159d08663f280d883ff1f9c06cc0d915b1034e3f187d701a5078e05093a08297005c30840d9802e2b3c2de87d715aa03640a2c67b15a103662de8031806203b2069c5bd15b1032e1ec8516802f005c76d8a7e802f02843c480cb005a1f643eb80d91462005c54a95a901a600740a28d3507fe13ba0a2c0cb005a1f5c06980a101b228c400b8a952b5200743ec87cf03fe1e440a283e503c608620a2c963019600b43e78ad90fb22b343eb8ad5014203645188017152a56a44f980d31426277455481ff059e293427282c1046605444698bc9103223c475e814b028a08bc312832f036508666ef8653088e086464386fa8433194c22384430dbe3d520ffc0cb005a1f6456680d914622aa43e789dd03c603b40ff8bc901861394012806b07ca093c329827106863f720ffc0ed002e2a546948abb019600b43ec8acd0142036451895a913e61f3c4ee80d314260b043eb8ad50466054456c8963113623c475e814b229e189469395d7063a0c94197836503661724063822f23ce1d2452640d3814203645188017152a032c01687d707562f1c0c280d30872195c0f1c63f01d9005e065802d0fae2b541d587cf01b228c421280170d3e284a00bc0a105ca06145e380d3003e035415d91e504ee2f1432b820507ee005c37d40d9819600b43eb8ad50fb22b343e78ad90756028407680250c7e036455489dd0dc2078cad280311a722a5456881291576358432986cb194a0f5498741e3819600b43e78ad90fb22b3406c8aa901da18fc01282550142108c9878ba1149a16041cd86ca81b3032c01680ed04aa272431f803101b21712065c7b7019640520cec74d0a8e141a069c18505ca072c0e7821903fe07f467096048197032c0ce8e8881971e2401e87b70196078c50982ef03c6034c3a642ef8d3e2a52065c0a10a3a2b4431e80cb01da1b7449b40cb8a3a2b4431e87b70fca3a0c55d8a31159a1f8c1d580a10a3e1484177958f0a4e313c59b81a50a4612ac06589608a4f0eac52681570542409c5ef8947080a222c42b8e3a8a4718f43f193d5189e2cdc0d2825109560a4cab189cc8a4318f43f28acd0fc60eac4f99089149a4f546278b3705b206948d884ab003e258228fc51d15a2193c076451d94621e2401e8dab0f1200f455d87b70fca3a0c56687e30756192405081af0a3a293416c93890a3e27cc29088f3128e330c7228e8915520d941288ea12c8514864f982b702a2233c42a86851a6a2aa459d964b1fd9147e28e8a4d0f1200f441a8c9c8a3b1e2401e87090cba1edc3f28e8315762b340509089204e27cc4a395a51786077a28bc41b275114563418ad08a1f0144026860a8a17312c3598bad0e4e3622283c3ff08860f748558efc8a07028427ac24f19e911f62a5847c89e313647a844cf9ff2183a069cba70fc61f9424e80d300390f9e7b883e7180a148225fc07f1b4e1ecc25f44c78c0a238a261c4d51ec9130612689e2897f0b8c8ec449f872a490c626447d89b22cf2239c7310d7d11563d7937516ad11163da82071b4d084e1098ac4885b1ebc290442ba616))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6c56842e18f5618b216cc0170f162b5a167c59705722efc3c584712c82249a0e0c1c115290a361d683008377005c3478ad680632b3c0038af4801b0254140812b1f3d001604184251572003401880050c7a1e047c7841909b619d411393dd0a563ecc2ba403194ba280c5658091148201cc0168b11182619740188b67173a4fb47d8934f0926144c09582bb02f5003652080831572280c039802d16222974609865d084a2b6c0dd8031173a0a345658091269e3ec42498513001a0aee45a83ec851b020c55c802d162201cc0dd863d0f023e3c20c86750322089c141808b1e4a15fc57485f51b3506ee5b38030821b1f14086877b1dfe47241cc830e821b1dec31e872f005e19bc1cc86b0810718f462b80830daa13641ff93330d560b62041c30f0c7a136477e854907fe04345e58c57258e0b3c88e83051e5631dc209933301060a3416c82bb037636a425383171c22273216cc10d07fe31dc209828d03761702167c63d18ae1b9c167877b24e10b3e20982ce85ab1f7c80a42cf821a0ffc63b863d18ae478c71d87571bf10aee08a90cb06090a3e2e48e8322461ad2086c2bb0c7a315c14786d50dee1b9c26c8efd0a92151c1ff8ec518d60204a0885052196043413882f90fbe0cc464192a6857718f41ff82bb049a3b1215dc7830c7a33d2157d40903c10a3e31e84d91dfa152400e828d89b247a41ff863d18ae0e3c999849b2c010a2614789a0850b136432f84f9176109de3bd872f1175099e33e8a508197169c06587b12095091e32193d68477100467d4239a88a0a12119c0e10f32258a090c931103224945b3837102420ed20f9c7ab0fba40520b1c163059a0ce41bf87f5048d071e1568927187a096c4988819124a2d9c0f594991c0e03f40338f4a8353011443d419da2823c845fa8f7c822313743ad40e5947201cc4fd40df80ce0a0206ec4dd171902e61338bcb07fa45a2018c8cb10fa3ad200cc01919be037c05c85310032037401887f10fde2ed206fc0dd006202e400c87f107d6150c3a340dd80322c4c07693792c663f5a052c16d119102860b7945c8063006406f80a10a6200c44688f1e806300c43a840a182221fcc06f80dd014a044400c80df2422190c05c854301421e4c17885030471029608885431592037c05c8a0100322c4c05089331e221fcc51f8a5b09a62a3433b8889187a1e7c8938fa309ae03b423380a501c9044600c8ac901be02e45008031247a067451081a905d6044400f84d9038e296c048823922a228fc1e182a50322390a0f1c64527ad071e1758f1913cd06a600c87fc833b2c2c01889108253190c97f41118142247206fc0312b3902e60f18d750171037600c8b13153629a407640b98062288457980b90d022bf205cc0a11ef60b9c2a5801916260bb414f80b916161fbc7558a750f3e2b6443380ed1cfe386c83781a8817300c400c84d30e8a3eec3fe921120ae4054052c643014255242ce84d700c24d9c1e892f6806303743f78b0b00622a8c052869f1441029605c80dd033a18f400c8b13014a1e7c56c879d16de2c1205cc111025202e406e80df0475044658280190f3a2c4a06ec1110172006458980a1038e1d1c06e823b09ae08e41288ba1241d037600c81110172071c3a38a01247a2b9c546803101422adc2ab8c5f147e3fb406e89dc838f02840e38a5b194206720e3c01903e6071c51081e319bd07ce00c847d19bd071e08881af04f2006405081c715fa1ff42f183e8838f06bc018835e8223006480a80191626067426b811115fa18f40e3920f261e19aa0e3c19d0032044457e80a105da00c400f8b13038e0bac5bd87a114ea07cc1fc89ec838f296c0888afd033a02843f982ed14022b9c26b80b9159200645898a21055e0a240e3931b18b635da088c0310fe2571205cc2330fe208cc05c811104ee13745008a3f0c7a02843f78ae7051a037429883eb20ca0ec206eca8d00322c4c06e8ab6851b006411987ef151a09dc50080b9022228fc5738c45051a2adc4ee8fec851b08cc05c84dd0c7a256c298841f0f4909de05c82771e723d2205cc277144200c405c4277814208cc3f78ae7003234e43f88a01151a09dc14682d918022adc24789dd188a349c7f688f3147e233c6d8428d80320fac298848f224d09de00c82330fde1fc469c81111aa20fac2988c7d17de449a11dc019224d08ce00c8cdf0a6202841198c0105da0b84356423980324a9a119c0190ffa14c446885368063006466f80310a76135465980ec833b006466f4031803200c466f40e5863e031a018ccd1006103765f79319018d00c600c80a10062037416a891d19bd0376018801901420374ab682d922be067206eca8d006220d4500801916262b9c91e837901ba151c2478ab701ca08cc7f688f3147e233c4a284e50f3a0f9414640dd803248f45738a8d006220d450080a10f26317c8af8a3f0a0e123c55b82331fd900c600c8b13014200c42a995a5120e415c3f7879f15b2037443386f705e500c600c80310472151c28c42398fe602843f8846b047100c600c874719be3e3480a40198142001c3ec8ae7006208ec13b8a5b00321c1c5648233057656943ed8a011a122a32119c57d09e2277200cc23b006214ec00c84d52985006611d80310fb62a343eb8b0b0a7609dc11987d901420aecac7849114020de400c8a3e8577) (ReplayFast.packedGroup 6 0x5547238ad282ab052c1c440d981b2052e0dd812b017a1dec8d0850f038205540a58a6704a20a7409e8c7922ea472a0a5c1550382052c095877b23422aec2e482f11462093416c829d19fe24920aac1a51426005c0aa8ad683d31f4437e41c18f8e04aa0a5c12b0382284c0d287d514fe0b843e5814a8383005c56b82c303771f5453f412b82560694509801715ae0de40aac7d1026b1a7456a412b8256299c177812b14ce04d453f87d501b104d60958a670ef604d43e6814b8ef619148dd841d0cf104d600b8ad705e228c439c91bb076104ae3bd80bd159a005c56b89631c1209441ca90410e721c940248ad5023a07a455d812b221a0a7414f808b026a026c62689f3063a0f1453f880102a20d148a08a3108c61e2c492892f12622e746188819092601bc0a5412b802e2b5c820872515aa06941a6412983b6369207fc67d159d02f605e81f30252005c56b86830d36070456840bd83e6005c56b812b15b202f45188225159e1a743418a1315a203fc31e86f3178903fe05e8a3102562b6407f84631faa089456787d315b63694790816681ff005c56b81f30e8a1bf405e8a31002e2b5c1448a7f01fe0a7c15682c3149a355450940ff817a28c40958ad90fa62b6c1a1801715ae0b7455d828914fe07cc4b1878b124e24944988bc9177a2064804879d01fe2b4c36e863f02aa08dc1d9831d1e4215f46d28bbf07ca3b7a0aad08117c61c047ca8dc91b4902f60958ad90686005c56b82dd15760a2453f81f312c60ae43c58927124a24c45e48bbd173a206407f81bb044a2b3c0aa85b50de21f4c3da8adb063a402461383b3046e179405e4225802e2b5c34781f28377005c56b81f30e8a118c37e8155851229fc1788a6702562b648a08155149a09443e98adb0f3a2b4c79085b71b4a076c933845b1a3505561448a7f002e2b5c15c82dd068607cc55d878b124e2f24498881901fe24945b38bbd02562b641788a670c2a32e433b90b102aa118c15e87d315b640243ce824915a60674509415585ba005c56b828914fe07cc55d82b90f16249c61e893110320d0c0f5892516ce19dc65c8bc901fe2ef40958ad90c2a258c070886102aa0ee411b9009044904ae65b801715ae07cc0dd8acf02521a74341869b14262b4454a810d02550d0e0f98745002e0a241a187f915b22b5c1b281290d062b44095d1e71ca9049e093812b0a210d0e14483650fa62b6c0ab836d04a20d0c6d28e19112d0d0e14487d315b60db400b8ad703e61d141a1834706921bf40f9801715ae1a0c34d8ad10e562a521a1c7d306863c8444b4343802e2b5c1a181f28763462c1a643a7802e1bf456b42dd85ba2a5400b8ad70d3607ca16ec2dd15a20e6c0f9c1f315a90e6e00b868315ad0e263cb8ad883e71fa40f98ad886f32b643cd8a6720821cbc67742dd9552005c56b8083159e0b7456c87e90de90b760418acf037607cc56a4129825207cc16e435f89b206d216ecfa502510af60dd8ace83471a6c54a412982522b5456d85f705ba068a112c7d315b504a656a801715ae145400b8ad7051229fc15e8abb044a0b742e482e102521dac3b38df518450d3634e8a1286730b3460c9593207504a61448a7f044a04a4170c01715ae0ab416182b9149a284c8c58a308253005c56b828914fe0af455d82dd0b920b644928b670f421e745338ad3184610140948a4d1ffa06442e042bd8be62b6c7eb87e90be62b6c2d985f315b60af45f84225827e0b84028822506721f1c158861286731f1c19c8ada85c304fc14485f7074e0b8456a87e920290ce63f48fd685c3005c56b82dd0e8a1a7437e868314260df456842dd8f8640543f48adb17e22f8c15ecad5002e2b5c34e869b0dfa284c0ce8a950dba18fc6dd42b195aa005c56b869b0d061bf454a8ad10c7a2e92021c1dd03b6010c76b80488347005c56b87450d060ac434e8ad10346284a0acc38102b10ac600b8ad715aa1a0c56888cd0df90a26170828881731d1400b8ad70dfa005c56b869d0d36284c54a82dd01710a263f68ad884f70d3450940d389b2301a061c7ab004a030c15e829f002e2b5c069827b159e375c53f82ad1aaa293213dc0c3002e2b5c13d89f3058a0d7a13dc2bd0186034c00b8ad703762b5426586951529058e33e8ad081a7005c56b8a13058e0b0c15889f314fe058c52640c38512030c0698ace8187005c56b828914260b0c53f82bd01860ce464140c3857a005c56b828914260ac4526824d058e27cc566829f0f5609c44f1806b1552030c40b827a8513005c15e8ad705122b3c1c48a4d055a0de453f4389857a0a24567801715ae09341bc8a7f058a27cc320932c86f3375c6414289857a0a7c00b8ad70d2a19f454a8ad106f22934126918b231219141444379802e2b5c15682b314fe017c4f9412580be1524092842886871a3c56742bd9462005c56b82a7149a0af450982b914fe0d0c568907719010d7e1708a7e8687005c56b82b90f5640543418cbc865f19046c6878e84f7005c56b8a131fc227cc16c82c3057a29fc518869d0d421a2c56a8a9504f62b42192c08315a10be61b8818c85e717dc40042f1802e2b5c1788927187a32a40b8879b15b20bcc17e830f03763df456742f385fa0bbc5f142f1802e259456b42ef95aa1e6c176c7d115b10bae0d38ad085cf1f4456a42e5802e2b5c34b867d1426)) (q (ReplayFast.packedGroup 6 0x96c4978811124a2e745b387ab202a1e5c641879512c63b2c08182870d36085c0a58167096e0bbe8208a4c85c30b6405b8a7f002e2b5c05e8acd01861e2c4938c0316d2037c54a832d187a096c4978811124a2e745e487ab202a1e5c6418795171e2aec17085c91d96040c30f850d192a109c0a542e18f56405464183991cae005c56b91e70d122b4216ec01715ae030c05e8acd0f1624bc40887ab202a320c24484b30092187c5c785d315750b6600b8ad70f56405472b82cf8e5e1c7c0e9c15515a1037e05b8a7f065a030c00b8ad7017a2b343c5892718062da43608c3d04b624c440c892516ce1eac80a8c8312c6068c1678365072a0e648cf83b3149a27040a48e012162037c244903f03a50b3e05b8a7f002e2b5c05e80c30f16249c6018b690d82068c3d590151cae0b3c55d877d11b223fa167ce57190602dc53f801715ae02f456680c30f16249c6018b690d82109412a81a305b21ae435b8043065a2fac0f88c3d04b624bc4088925173a2d9c0b887ab202a258caeb82dd0ef61dfc7e78ad1149a03ec25b82e10ba605bc06782cf0d9e2aa47878ace85c3187c286848b050d0b7647f85c91002187c286874508da4c9216cc0b714fe0cb4061801715ae02f45668beb0f16249c6018b6903e230f412d892f102224945ce87ab202a395c3b2863f11fe2b3c2e488d9204a1b3c30f8abb1b3e3e420d1ce570346320a158c6451841099600b8ad7016e259453f40e9802e2b5c33e80e915a106e6166824d1faa27c45c241b38eda09946c0408d95b61f4456a82b10eda1dbc3b4824d05b208945098185011a0e0c60281b8811b02dc53f80bd159a27cc0a8801715ae29341b382ad12c6550c492892f12622d9c408881919b60ee411783b5011624340468231064606cc31185c91b210b663e88ad50e06089450981851b6630143da865907ee17e2158cadb0fa22b5400b8ad7056227cc21b834c85631f4456a801715ae02f456680b714fe0b141128a13030a09d49b6806b149a54f455d82d9124a2d9c6c3819105610b56127877f059a0e544f88c4d0e0a0a5a093c149024e0ed214ec07f25150a263e883a684931ed485183970f8a1dec8f1877b04320f6c1e88049232e2d8c1cc831d1ff21f320efc63d017a077c0f0803700660d1c3da8e0d0bf1077e675841f210907063bd872f104a0f648f141b98c8231020dbc7b51702076c6d341a383ba1aec1f086b882cf197421285c911b2077c55d414b802e2b5c05e8acd016e29fc15c878b124e30f43608c2915a60cb43d582f114ce2b6c4b18ad101b21dec412906f149a11245dc81c7024207c41b2836f0262038447f818d1226172446c880109662aec3a284070e2e126205cc01715ae19f40a540b7816e2b6472b80b715b2070456880b90f36299c80a8153870a479a05cc0b715b2395c0e08ad102a6059c05b8ad9002e2b5c06180b915b6181c3c58925173a2aec3bd85c90e5e2d748f14167816e3f5a0a9c017016e2b5c16a86fc817302dc80a81c115a202e43c0801715ae236439d81531dfe3e3c50986a11529054e05b8ad90f36070456880b911b20e3405b8ad914ce1f7c494864303ba41bc96a922d01ea11e49f240b9802e02f40e08ad115ae18246ac860b0ef61f7c37e84a90382478c56840b783822b440a9816715761f5456d8249051202dc3d08a670fd604cc09f804f0c7a1f543c0833f083e38ec9b28f7d036e06e41e740b782a609241448133027e04e40e08ad102ce2aec3ea801715ae02e405e8eab14ce0cfc7fc88a51c3a23ac05b876f1e7e0bdc20f8ad516f2068a144c1c115a2054c0b38abb0faa1e0405e860f08421bfa13dc1a315a9092615e8f2c844b005c34e8ad683e71e04480416782a602f428487d50c11054e00b8ad703822b440a987d515b61fac56a8e8920ee0d320a9ca4d0fd6005c56b8ad502a61bf40e08ad1002e2b5c04181a282a7092400b8ad7017228c40e082a70f1624943ea8adb0f3a2b4c497881102ce2aec05e8acd163e2e744938bc90f42299c19f83ab155234047a2868f159e3c842be869b02a5059e3ea8adb044a29340f98166844b02f40e08ad101721f5456d827b1d56299c3ce822515a502de1e787eb016d09ee0e08ad120ee3a22124c7d5112e1f5456d85b303822b4405e8acd1d0a17240f98a4d044b094426e8de283e70704568801715ae02e4518841f09ba0a9c3c086430a56022c3c5892516ce0a0c0c886748383070456c801715ae1fac0aa41c18f5640541cd8cac82970ebc56740b98172052a0ddc24f174102e605c8ad50fbe06ec80a416382c62b3a0ddc14b01723cb20a5cad1002e2b5c0a581558d062b520a5c01715ae2b4433e868b04f62b3a095c01715ae2b5434d8683152a0c9437e40d9802e2b5c06c8a6704a20e54095883d14261f7c09a412b825617243bd91a11576005c56b814b15b2030c3c58925173a355c13c812b0b921dec8d08abb002e2b5c0a58a7f02aa28c40dd80d914ce0e54128829d09b2069450991970d2e2b3a0ddc017017a2b6456b80c30f1624bc4088925173a249c6018bc9159a258c55489dd1e8a353c16785111dda2da483195d7012e07c442380ce82ab29fc06c8a67072a094400b8ad7017a1dec09591a102962b64061878b124a2e7455d85c9159a05544ee85111886022c80789f282ab036453382510ef6) (ReplayFast.packedGroup 6 0x5c56b803d14620bc4533806715b21f4456a8225142618f41328927187a0ae4329865502e2060c12c81df063a092462a87b4807b005c56b803d142604d4038806705d900f60388079002e2b5c01e80d92a3e058a01eca4d007a01c403c801715ae019c56c80b714fe0d9c533903b030a07a201ec01715ae02dc53f80bd159a29345968931103224945b382ad00e201e40338ad90502022c01e831d076a050c0a889f30fa20b8c6fd827a807b01c43db806715b2293401e8a67011a0a2201ec01715ae00f455480b714fe02f45668b2d126220644938bc9055a01e40338ad904aa258c17e824f20764a2c0c289f3159e054474983b5077207b410d8101020a2f4a038c079002e2b5c05e8acd007a2aa40338ad9016e29fc4b18adb17c6225c127834520761ffc13887450dae0a7c7ca878b0afa249c497893117a62f24408881909ca0f94061815701be4a2c0c289f3159e05440388c4316e23a4c31283b5077217640f6812081bf02dc0338ad9112e1b5c5f1801715ae284c3458ad120de04dc7a6944a8187005c56b80bd159a00f4554806715b22f8c44b80b715b61ffc36b8f950afa29fc03c8345049e09c414f878b124e2f242728931103224bc4088bd31d3a09544b182cb059a284c4f9815100e2310c31287b908d23e0c1d483b480f3005c56b80bd007a2aa40338ad9016e29fc035807917c6225c12787ff0dae3e542be811717a616fc14f82ad058612045268a131f8203a45674079816e019c56c806b00f215f400b8ad7007a2aa453f80c3149a2cb44938bc909d20f940f480df1f2a1ed4187825f1961037e60286dd06ae0424198830e8187005c56b80d915a2019c56c80a58fa2055203cc01715ae00f4554806715b202dc53f8bd3055a293406c87d103a500f60338ad900f20d54144803d00ce2b6403c8da717c6225c1bd81db05a500f60338ad900f2369c1aa8acf002e2b5c0528be32076060401e40a5802e2b5c0338ad900f20d540f4407980ce2b6403c8f9517c61f4409540798256019c56c87d10dae225a033c0a50eca01e456880671462395c00b8ad701861a2c33e814b1425030e3d580bd002e02dc40040a58f56405472b8017017a02dc81a80ff00f22b4464180671462093c3d590151cae030c00b8ad7017a2b3405b8a7f01be04745c78399157623fc3c585c91c3a2004492892f1886436c3a28b67173a20444f98463192a143430f844f0816293425e84b7014903fe03c8ad11906019c5188e570f5602f400b8ad713ba136407f40df8f56005c05e80b71002037c55484d9020d04860708ce481bf048406f80488243320c0338a31049e1eac80a8e5703ba0e5c3238c5c81bf005c56b80bd159a02dc53f80c30f16249c5e484e5125e20444928b9d18062f4c3a2807915a21eac80a8c830912037c55d8121149a41042e4861f192a4cdc7c886d11151048605b8a7f017a2b34061801715ae1e2c49788112bae24945b3874500f22b440338a311cae12dc3458a13020e1dac090814b8aaa2b3a090c16f118a063405b8a7f017a2b34061801715ae1e2c4978811124e300c5e48b710da23a4c180814f0465041e03c8ad100ce28c472b8c83002e2b5c07fc1bb01fd037e061801715ae1e2c4928b67124e2f240338a310f56405472b8c830c0a41048c18a4d06ca0a0426e808b037614ac567841516e22a5203cc0df09ba041c00b8ad70f56405406c8a4d016e29fc05e807915522cb44938bc913ba395c397877b190633ac024880109ca0f943218bfb152a2dc47a68ace820f005c56b87ab202a036452680b714fe02f45968925173a395c39786430ef6320c5c7839911fe17246fa810681bf1eac80a8e570ef6320c0338247146101e672b86430f5640543bd8067146213d464140678f56405472b8c830186005c56b80bd159a02dc53f8963065a1e2c4938925187a2e7412d806b01be15f44ee858f0b2a164c26c806709120b6409080d90ef629340e3836511fe17240d180fd1082052c5c78abb1e2a340403c414b80920774a168504824302f43d580df13ba15f405b8a7f065a030c00b8ad70f16249c61e825b00d62b4400b8ad70d1219f454a8305159d019e00b8ad70f56405472b82cf1cae02f43d580df13ba005c56b80c3016e29fc3c5893110320cb480a8c830296059c03383bb233e08340b78121149a1dfc687406792c602f456680df0b2616540a581a301fa21040b3858f016e29fc19680c3002e2b5c3c58927187a096c4988819124a2e745b387ab202a320c0a4815102de01e4104820b1e2a019c55d828311b20bba0d1c0bd0f56037c4ee84d90afa02dc53f832d0186005c56b878b124e30f412d806b066641ac5674167817a2b3406f85930b2a163c3d589dd0afa02dc53f832d0186005c56b878b124e30f412d806b126220644928b9d17d6258c41f80cf197e05444f9807909863c5455d414b817a2b3406f85930b2a005c56b80c3016e29fc3c58931103224945b3832d17d61eac80a8c8312c6172430c90410776467c65f8a4d1c020dc414a40df802e2b5c06180b714fe1e2c4928b67124e300c3d590151cae320c5b486c105b2068c06f8a9505c227040a585c9208229343448ad123ce20941b284a321620644091414b85b202dc53f801715ae02f456680c30f16249c6018b690d82068c06f8a9505ba0cb45f581f1187a))) (q (q (ReplayFast.packedGroup 6 0x17240288061027e17bc099813d156e2b9c0548c43062a0c3450090cb199a1adc1f18701080a2ea46118bdf00d60a7c1618a5b01b6288409a951f00360872028cbe50c8e001c937811928ea24f497480510c1504666ac92e927b2095c0ed820504520c5a065c45f0c8e001c93780cb00be2f942ff93dd03ba146c9a286bf219603fc18b40cb88be191c003926f01de03c408980c50195044e07880ef09be117c323894124ce4d1401c844d0091032e00c80f880bf001c9378b1500be448c06585a5066d017e58a857d156e001c937864708be2f94028815900be044c9ee80a91591044e0ee9345090a4f9202fc00724de2c54028815917ca017c18d81dd27b902a600c8b0f049e094451f8a5b17ca0a9c2e48c23177e101438d405f80322c5426f8ac9000e49bc587864708be2f942e4805102b20c545a98ccd00be0f8c41d8405125e02a4611405197ca191c00380510bd641245b79228815300649378b0f147e0ae476382a7151a04b452d90770242098202fc5c902621432028c019202a2c4c9268b0f0e42440c8978b13249a40548818af300a2190c09b8afc80a30064589924d0242296c80a8b0f24de01440a584df08ba15ec254804f0b922b248818af3183a537c3de893d02320554a2c8113184a022c0548f9f054e28fc34a805f1545055600c8b0f0ed23b7408bc67d15f9044e00c8ab7202a2c4c9268c1d29be044c08b8119209a048452d805109be11742bd857d24de440c5879459184a396c1f28d69177e0efc1598dfb1401048600c926f202a04d4391812100922c3c74d8afd22060a2a0a5c4df27ba191ca38413780322d5209ac0191d362bf41288b0f009a0e4c0788299062a3f342e4813d27ba137c183863315923d3c70d8039090204c4611850d053e236c14986c31206064435b87010cc504c62028922824307741c891b2823b0064545868b141636bc024811d14be0e54547879f002e440c771411d9b5e0bf41d287d12885041e3618107052e09443298a5f0dce510a083c77f1e9a3b8a033c5490a0d00ee26a8a03007629745d983dd184100ee589803b161a1fac5478a03011a0ab40838af5023a29040958927187a0484035807d0d2e097412d8c37144605c418e8c730f6a369c033889682432c4c01d8b0d1406130c0df812082571e2c04641219626280c2618da70a663d8c5ed83d71b32225a08ec107011a093c1a2829d1cd5041e3f4810702230d145cd4107811a1fac54782ad14821e2c4938c3d020e01ac7a9811c820f0fe45ed403b8032280c2998b1309aa1d14088810715ea1b143ff833f00762c1c08e8f630f46005a08ec07d180a1ed427d95a6822300649d88b330ffd041e347808c80e3001c03840eda92e104485f8ba2818f4c2485f91fc805b03a40464019805a031c3c480ed011a1e6c00c40ed805a2a6a074c0070f4e01c206cca7d205227aa016c02d01d900663e78018805b00b45f7801701b203a2082c64303ba41bc29292d4820729ec2bf8a8081b300b406c4101957e400c54c402783b60c4c18b876d25fa2db41ec8026817b12142eb402d805a005c05e87cf01d102f601680bc81ff319481640cb89ae056460e845d0b4a448c2bd914503b6465418c876d29dd00b6003802d01961e5400c40e98f32006206fd0db0f8103663e78bef017b0aac00b40b9846e0a841dd822f06520a5205bc0c714e502360168b1080cf0d1c0ed808c807b369c1af402b82e232c200bc071112e02dc53f801715ae00f4518802b159e019c56c8265124e30f415c80b9063a588c12c40b980e2225c05b8a7f007a28c41788a6700562b3c05c81db00ce2b6436e863f04ca249c5e48f210afa369c5c98aa88173019c56c8071112e1b7431f8cc4805702f405b801700e200ac3ff40799bfe1af435c8137094e346a015c01715ae02dc53f803d1462019c56c8265124e30f40618079152a01c444b8bc9017a2b341788a670dae00ac2318e9322822aa43da8da703b6019c56c8071112e1b5c36480b915a1030e15c8d0a80571d1403c8a95017a2b3405b8a7f002e2b5c01e8a310572019c1328927187a24bc4088931103201c456d80a5186224945ce8bc912c6033c098802b0d2e21ec46488e91426030c07489f301b2037c1bb8157075a05bc0888da1157503a60a882210b360c0206fc0bd159a02dc53f801715ae00f451882b904ca249c61e892f102224c440c807115b602944b180cf0e8a2a5406c80df0242376c0b740df80e22b6c01e8a3104ca24945ce8bbd017a2b342ec87bb092e1c4c1758aba81b301c444b8adb007a28c41328925177a02f405b8a7f01b2293474d811115a23a0c38a40d980e22b6c01e8a3104ca24945b38bbd002e2b5c05b8a7f057202f40de84b705d63a0a061ca130e8a00f45188265126220644928b67124e30f400b8ad7016e29fc15c80bd159a09645c1817102a227cc00d80c3076608b411a81cf1c020b5c52640c3816e01c444b8adb05ca055a052c32b05b6096c3dc8102811b090c1034079802e1a5456b407180ce2b6417382bd00ce2b6403887d10dba2b541cd81c115a101c60388ad100ce2b6400b80a515ad01c605b8a7f002e2b5c01e8a3105e2299c0338ad90fa22b541128a1300e21bc43798c0522821a6c54a810d00f21ce439d89c101d637b203cc77b1dfe385c18b80eb04320122038c0b714fe) (ReplayFast.packedGroup 6 0xdc6112808c86db1524616435d8f3a0232029c0530a1e0c0214ac1571a4e059a0a4c14f02920a521adc7a315d90d3626e877f18750d2e4188a1d0d422a7a1a0d1bb0e721dfc11984211242405a19bc7d104150cce32188250efe09341ef877084af095c5a8432d8666095e0388257066e0d04515832f022e013c3bd80710c861cbc8f0832d0cde28bc492840518190d0e24583ed116622dc449884f012e3c242b087a308ca112a1a0c11700621a6c51d407787da01dc42288b6836f131c13d852f2842450401e86e5036d0cde0188144866728cc03887d306b90cc678a8eb6865f1f54001432d8f16045a192c53916190aa64b4813f055205b2076c52f01d908463bf8210864700dc9de431b89b2197a10cc739043102ae0558124862718fc69d43118066499a186c55f0b7d03de2af80f681eb157c07a43098abe1182183c55f0c11005e2bc8016860315d400b42f788b2005a179c5ad002d0bc62b6801685df159c00b40ef81de005a078c0f1002d0bb62b5801685d7169c00b42e788a6005a172c5ab002d0b862ff801685bb17bc00b42db8bd6005a16cc5e9002d0b562d1801685a7168400b42cf8b3e005a15fc45d002d0af62fd80168573117c00b42ab88ae005a151c4df002d0a8626d80168533135c00b423d847a3bd2076c01101d90846128849e83a313640e841c38a820842003c00705a902ae2a780aa807f070c01f429785c635ea149ce6901190a2e297893e85130b8c197428792ae058a13dc5b9071509ae2fe813e8183030408c4265a40e045a130d4d50295092ea1a813284934c0407c4247a532023211ad36f011908ce3bd91a0845f45540a5422b9cd602320c7cb21023105165938116820f0fcc7d6404f9d1a083414f823305720afc4f5804f150a041c544811d0d3629e208ec01b045d041e1068e8d04660ae40278a851d3608ac3928ee2809f08cc15c804f0d1229e204dc573002d023e2bb8016809f3a34106823305720afc4f581450342013c04d8049081e006c59784c508820fcc11a404f84660ae4597808f0466083415c82bf13d60a7c027867d150604741f98106811f0514746820d0342012411982b9165e023c119414584660ae4746820d057e27ac5978daf028a0124047c08f0005051614f820d1d1a08cc15c82bf13d6091c1498b2f009e047411982b9057e27ac14f8e8d0036072c0a2818e848f2cbc6d7809b0092131411a801b081e0c42119ce8d041a0a7c51482c513ca0924123824b1456006c119822f22fe189a12bc7a31471092e1248a291d1a08341238689146e1a5434d8a3514761ca41be42499d1a08340d294ab04921a2451542499d1a08340d2823384662c9a123c20d05720b144f2809b053e469c14982b9041a0e4c76742378af6005a047c7d1041a0ae415f89eb0136013414f936f0f3e005c3d08a5f0f3a0e4c54386c3011d08d633e8a828467000ca5582330fa22902119c7b71cc227bc33e8a34811f094436b904d00920e4c0788307052e023c949422f834a46c46448145208a0e8a115c91f07ba313a114d2270cfa48ca112c79d0295086e09e81050d0a04ca10bc151058a188c82f83ba803300641a5420d803236d205fc019017d082e00c84fe841300641514207803209aa102c019269507c600c847e8047006401141ed80324a0202cc01900b107a600c822a821f006408741df803250120e9c01919cd071e00c92aa8377006495a41a38032485a023c019008d05b600c8a1e82cf00645724163803225ba0abc0191515055600c87fe82a700642ac414b80322c0a09fc01914b104f600c8b08826f00643fb413580322c3a099c019154104c600c855a825b006456341218032157208cc0191569045e00c8a3c822700644ff410d80321e1a082c01915f503e600c8af081b7006458b40cb8d2a291a062c01922ae29641a08a8a80631f4400140258c820f5432c400380060d6c67740038032000c00b90150f322c3c012872f0e3e0982012c0190006005c3cc8b0f202a00940188af30c8e1adc1ec867d04962bf2054cdf520cd018635c80430d6d00c66b380258032000c00b8799161e00c436a83090cca00941be83bc804b000c80a80170f3200c4184802500c2054c3f083030ef63f74082801914b61dec58788d923c62b2420284a920ce182c41d80eb125e2fdc3c582a7147d01860019015002e1e6401883090daa199401280190ef62c3c34d869d020a2a8c510810d00c100c600c8003002e1e6458780312a49018600c82f30f9900c600c8003002e1e645798b0f0062045c00c8003002e1e645878643189e44ba018c0190006005c3cc8b0f004a405452d80310ef61f743ef864306062a341568061144236142e18edd080a2f9c0c88003002e1e6480a8b67173a09fc8338365159223648f340618032000c00b879915e61a5c58740318006005c3cc803115e501460b689148063006400180170f32045c5874003800e49bc001855f022600c4028805f86ea0232028c019000e49bc001811301de1e54587805f2096386ca92403195e61e540184003800e01443ca808d09be117c2bc800306ea2bd2028c45f09be01442bc405f800e49bc077856d0c8e017a028c00724de191c22f805101de017e07880c50032001c9378051022603e2028c01901962b2426f845f0c8e15f4003926f16262c3c02f8be5151a)) (q (ReplayFast.packedGroup 6 0x60411c4201810230da055c02d02ae02ac11d8113058205b4a8f81852b8219040408e651fa902ae0ab802d01560cbc0b682c10226235403f84c10a9208047ea8da712310cbe14f802d01560e0404695191b4e093426c832f0102070c01c879f05ce100c0aa43818fa20cf667480da865f09c428283fb1fa902ae05581398fa207a2055c0ab027204b2191c2e706e904e60168785011a09343ce8e470295032e1fa8504815702343cf808d0a12055c14f82eb053202ac040807f02260b040b680cb02720dd43ce814b295a0aac7ea413981020a64175947907d600e423c83f5235a026a065c07f05320bac09881df07a60dd400b947909e63e52055c29905d61424046802d049a0a7c13883230a0214141a28fd507a6120c00b809b027218ac6ac850f22de0892016c0ab018a0a7c19e80b7070200b2055c0c5053e0cf444380c50552476c055832f01950e06062829f067a0e0414f80c5067a0e6a1c0d00b055a2e6219ec3452191032e15680cb14a10aa61548b2502ad0cbe0628bcf07de0aa217cc29905ee3cac00b830108ea46b217bc2990a0214143158475013509967528e2d0802369c92a410986de0be206fc6f90072369c28081150f6902f606f80bd067e180205ec79f0f6e02f43dd879d0c020424123892b1602020c3478eea84970fc4a39424785d60a641074109817a18043cf82eb05320424107d4ad05720c12084c79d0f764f3c34d8b00817b1e7c17587b5053217242ea809b0602083c08492fb017a091c60240bd85d60a64180809b01be0e841e9845109fa141429980bd1e564384300410985d60a64a56810907a61412107c2eb05320c0410794ad048f03bc300420f8f3a2b0c0adc3f11ed905662cd815b11cd037e3db8154817b1edc30082eb0532068c0ac8381077e083c0988501017a037c7958301094a005a107c2eb05320af417b809a801f18f4007420d85561af2044c0171ca2026a00cc20d011200643cc83a6826b0ae469640bf841a022400c87df02690226001832f041a092c5eb87b5041a1f54123879f041a02fc12582f3007209043db826517ae0e3c197833d0fda006c00c829f041e02240e3841b0843191c41084228113006c5bd8643044e52ec02480891add0996106824b17ae02fc1c7832f067a56843ea8039048e09943da424b8032092c106832f0faa1fb40d181c6883752dca4d424b841a1f541258246867b0064106800308360cf220ec2ab1ed5106e20d8247003204f420e800302660cbc05f879f08420bcc17280390d2238b407c442383b64bf40ac82f127c9108600c841b048e000c197861503460e6a20ec0190435105e3428104866b16442c6833502b622521f4c1dd0e6e1ae2153d34500920a8c16e809a84930afc1888248844f190c398822684cb1e7c179424b8f3e0b920a2c7b5026f1e7c1754019826e25b434d824b00320a9c19781450dd609921e7c2e5034504d63f581350f2a091a1c7c01918260fa408b433d8fda059a197c20d065e0e3c12380030f3a1e843cf814b016e2d5c179833c871f000c00c82a7065a398400c82a716ae0e3c1e782f3067a289a1e7c32d1f110e3e1968e4e867b03bc15182b9002d0b3e00d854f2c020e3a083c413020d092616782a3057e0b6c04d4019827e006412581370d3625b2122c2ab013504de00187eb041903461a982908033006420d8247041a1e843ca8a43067e296a00cc13f01a225b4595801901a2106c09f8c13082e02fc10682452b4218f41488136848b04fc068896d0d1e092200cc0d104d6106c123879f0f3a1e5400c8a5b05e63c82113c2bf0d6d083e3ce801881a304fc60980bf083a0a7c10680d10dce000a068d5a1044e083c12287630fd613142648a5b01a200e4aab815f079e0cf4a66441d841a02fc09f8c13044e0a7c00d8245039e327c8908de526821072113c20f048a089c451872701a1107620e820f0036304426280d12aae296c4948b81299910763a28f268837000c3ea820c882f083420d8417048d106e3f0820c882f1fb4b05430581de005a152c6870d0605b212bc06706e2020c6b884cd10b9019e26c80031b96019c0a582570faa0d7212bc3bb02a9019e0338003085a0c1432083ff0cae05c4594806b17ba095a033c067000610b418283ff0c822ca479582a51826105c02742a580ce000c216830507fe19045948f2b022e044c15b82a502ae04fc20bc8a5061d095e12b8e6080cf006c03344158f3e02321d7c2d3075d10367ca839a880f1e7c14c43f389ba04b2166c2cd04290b56322841f09ba0f8a167c2cf05aa00e21f5c2d31f290fa6152811287c3052c3e9835c87bf0ffc02c43db90d221f21e2c31f016d0f0e03887a302950ef60a58225011a0eee3d18070875318f41d48b36876318f42f18652875f0a8c04d43a987a2194a177c2ef0f6a1904698914087070e0c077864103fe194c591848101350e0e0ff823686170c2c32a876d07060c521d3c7eb02690e963208e2a874719042e2439b8f4202da1ccc4d51d990df6179837c872f04441a2827104de0e36ac9804c847708ec0dc438b854210321c4c299070b3cac835438385da27121bec2e5007101364219023118500fe02688c3007d0de61a290e11832564c13882750596512a0f1c2a10f02078a1bbc4e102ce044c0f8808b13790af617082bd00910dd604d931d002d) (ReplayFast.packedGroup 6 0x3b206cca4515021e2c68280d881ef03dc5ac9543126220641da81510f4e27a207bcff515c5029e00880810fa2029a069c0111faa16e409880d281db4d4453840898fa6020604080111faa16e414280ed010200447ea83450b720d5c14c82ab0111008604080111faa16e4142802101db1e7c055c05f15e9029e7ea85b9050a07a201bca8f140600dc52e40219faa16e41a2829905560dd4010408184da004203fc2990586140201bca7719ba2b2a010c5b905ed0046010807f06360514008829d066e00840a28011053a00dc03f831b04ea512c06580ab0b621ebc0aa86c92261008601b8021049a0b04065808106aa00846d39503060e0baa010c03701021ebc2d885bb02d60d542dc8da705d60514092820103021db43b480ed01ee050405387d100421adc1ec866f01b5049601b80810f5e16c41aa85b9028a13dc32381250fa252ec4a780da82d3093c02d8c651b91049601b808106aa0bac2d8857d028a032c0aa81410516072402f867d150a2b7c6d189f8810300dca568081058a0512055c0370f6a1b5c0a2816902a900de0a280370fa202ac3e981bf024a082a0dfc03701561f440df81d9049a09c4165820a83b306fc01b80ab0fa2051426c82c51b4e16e410281810ed20fc40e9947301b5074e0e98070837f00dc0a281bf1b4e16e427d84f703b21f4c3e89503003a3fba0ecc037037e13642dc80ab0fa2051406d80710ef61914676824f03a6092a0dfc1bf0f69074e18484a5094e56aa0dfc037028a02ac3e8807101b606fc3b7824b135a11e418441bf8c8a13646764037828a06fc00881d9053a00dc0fc81d305d507e60df81450022076401b829d21d60a640e9c79f045506fe0a281bf09b2074c29781f883a70bd46d382eb028a06fc0ec803701960d74175857d019600b4102878b124a24bc5b3881103a50bd60a281bf058b13641f8850485370f4c00b41bf828a0a6c16282f502aa06fc187428b8c8a142a0dfc1bf09f60bac040827b007214bc26a824f06f610ac208828b098a0c2402483e31c3a1d9468942c581960a6c01b82f505d60b146d3835daa060c1e3cf8e6a85eb020414d832e858b032caa1829b124a24bc5b3881106ba15f417582c503a70bd40ef81d2858b0a6c1ae82eb02aa13dc27d84d90b7215f40a2824f058a04343b883dd087a12c4183435d81020cbe0aa8c370f690c1e4978811296a077c30f42c5929e092c262830885870a647bf8374853705140ecc5b102d105160a28355027205141aa82eb01961e7c5f041d38f3e257c31041418b620bac1838da70b7605540ec816b06aa074c053829b01ee05020ecc6470e46398c882845b03b20122116c79f0e2108161aa85b90402369a0c0c18104e9080612792bf0303060410241df8b96173c56541c98f3e2bd20a2c1451e421ed436b81e8828b05143e880ab03d105160ef824d0f6a07243c284d50c0605120e4c7b503be130411681c9040205520efc1df045b1ed43f481e903e7378418d41df806e032c5f084d903e61ed40aa8c3703be0f4c11641c9826207220f9c0cb03e61fa416181cd0196477416184d50a5a13f41e88bf90f0208a2161c0650102452a0f9c0cb006e13543da8155028a30dc3aa83d303e65544116c30f0f3e0c120e3c67d15fd00de01b8154828b135428284fd010214b416140cb81960934117814505820d140e341cb80fe072a0a2c22f045a05142d887d30a8252b404684070eb90516065822f049a0514160c77f1c8d0516117808d02aa1b5c0a2422d819608bc12682c1045a16c43da94ad1e421b940408275210609c2116c13d026609340aa84d904590b063e886d7028a0232117c3e1045d0a167ea834509b21bc4200864107961412136c345061d08be1e1815502961f441ae41c9840e0f5428041698a820d7a065c3bd01961f4c04685b102d20204a5683451faa1e7c14c82ab06e905a63e9808d0b621e7c14c8dcd0a0a18ac1e9809a819708bc0658169039212fc105422d971a105a0e4c42903d105a611783bd02aa01c40b3813f02ae00b408981690afa369c26c87b30f5e38140968d6d039203b472341c9827e01c4089813d1c0a04b46b68c75016e0d9c0a88133003e2e5447d8819229e0ee40b6822d030211140ec88d90392479c460841f08690726a5b81c882d308bc1de815502d2097e038823b8f4e02da11cc5c90a56028e7d9895d014505a61a2824f1f2a016ca5686e502d2020408d84d90c8e13cc2828d4707e204c2117c7d1011a0ef436b81370819074e3d98da7049e51bc0e9837b040904462639039284223648e694ec81970d54055808d044a3c8436e831b068a3f5412f828501a502ae1aa87d3063619040888081180a517c3da8401079500de373835528be0c6c32087b5006a00dc1368e66805b00b412680cb015601c43bf8e470f4608ba055c0ab0581070e3919124815702ac06582390476070c01a802d117e0b0e61b8154858302ac0658ec3058a221a065c23b0b7201fc26c80ca83fb2a3c1618a2283970fec1ce41c38386136459941bb8f3e06ea0e1c7e9047600dc01a80ab047213640e181cb030a07a20e5c23b006a00dc14f802d015608e426c81c305821fa400f9259039606840fe42c18fd202ac016824d053e13041378239030a544c16289fd0d1e27da11dc0ab005a093414f8fd5098209c413780810072)))) (q (q (q (ReplayFast.packedGroup 6 0x37c184811107e2104421840898f462a7202fc05f006e01fe3e8804701b6019603283c280bf00dc3e8805f241501be310861f096a12e40a44065882609da02fc0370fa2036c01b80710f460194008804f0f1624945ce805f0a1a101413b8b3480cb0044027878b124a2e7401b807100be143420287d10f462c0413b80da80bf00cc01b87d100e205cc05385cb1159011e09c803680330cb4038829f00320ad4023910c8077053c2c288fc806f00dc01d805f14ee2bd403287a7053101960088235148229dc547831f0256249c61e825b00d6019429785010f4e0baa032c011046a290453b8a8f063e00cc0958927187a096c035808d018624c440c892f102205543a292a3035e2ba456587a71dca0c7c4b984e10f560bac28085491406054479d832701122e0c1b485d30351017e01d839b0f3e00dc02f852f00760bac03f405f8f3e0044019804f0f1624c440c892f102224945ce8927187a00ec01b84e10f560bac18780531d9e2ebc3008fbd0f421b5c5328a5f14d61ed428880a501860c74045808917d6096c0a18151197601ac17d89e880a71e849b8403b89b200dc00887ab013e014c297803b015a017c2dd81d080bf014c0ad803680a7004404f823515ea04ac4988819125e20446188927187a00dc02987a300be2c1a029cacb011a00cc5748a8f12e6004452084e10f560bac0328137140605440378a5d04a2014c1b290370282381a037c1510122030c0378088813f00cc058879f013d02c6112879f006e00cc00882eb026e02c42978f6d01da1402058c033006e0bac09b809f0022013c27087ab00ca1e2c493892f126230f461888111032047408b80b1024a094402983650f3a491c77180a512a205061948088826f15241b68501228201f41974053813e0bac008813722820fec1b685051e56014a09bc2eb065e03bc18a4125802200cc027878b124a2e745b38bbd1dc61e745618a55277e143465c81bd0f7602f43308495008a3b8208ec033013e0044730409f85d6055436b809f0f69045e0198fbc813f035c8a0406585d600442e4830101de0cbc1a3914107f60a3a01bc4d9023a1e7c04f8065002200cc27087ab05d600dc2e48137024a044c0b18157022e03e405b8167056e054418f8f3d113a22844408811064e09640be8088824b00cc032809f026e0044027878b12622064092956f14c104960088033009e019404f878b12622064497881105d600dc18785c927160b8444381370f4204944f4413785d6130c1cc83d306e90496175869b14e21c8c36b87b5063a085a04fc11d0f3e027c08ecbe10119027e019806500220bac01b82e1057a047404f8224823b0bac0ee815503861b5c1559142813f1e7454e869515d902263108f3102b100de01b8301013614cc79583d3040d019604f806502761e7c032c09f061e0bac04f808100221b5c3da808906b207dc032850505720dd204fc0810066004404f82eb1b4e047409b8a41011a2a3c5748aa5159625944928b9d20d236e457f411d813e0bac3888137013f02040198011013e1b5c3da914101ae105406b804f0f1624945ce812515d22a94565906915fe1c7408e41258f3e035a08ec6471d75035e155801701ab04d40788722813f0dc406a8b070f46027a06ac79f013f00cc04080f7186e027c89f8504813f00cc07b832f22820d1c0408c37002244fc08a84fd01ae035404f8c9f0ec20b9c243411582623cac14d84fc81ef03bc14d850509fa01f4098408182aa00ce3e987e909b200ca01ec2d7023900ce01985b10a8206d2019c03d011a101c008803d011a00cc1cd808d0b6203dc092879f010103de09980f901ee034e33f8104807b136408a80d3028216c408a82b900790506187811583d216c408a81258a8a1cd208ac03303d2032c00881bb0101032e31e92fe810316c404087b50196042e0778c0481ef191497f40d38c0204ea044c11502160a6c282403d86ea45ec04d40338fa600f401984d90a8a16c40da403d8fd200f2032c3d307ae1af201ec5b10066151439a81e8806f0a647bf809a80671fa40698011017e00dc0ab813f011a00cc07b812c8067045c08985410b6205fc4448c3d0f3a1e7c0a582991b9a01ac01983c504b500de06980110b6200dc0328f71011100de09280d30a8216c4aa1892516ce00f40198036807b1e7c0a0403380660d1c01e4033a95a00cc01e414181a615042d88299036904960698541002208b42d8829909fa3734076cf2b0535034e3f480d301da023207bc79f00c903b600885b10f3e1e740a581e91e4202041cd40d381a61e7c06cce371549034e0f48011053216c41c280cb85320c0414d91ac810316c417c914080cb0a642d8806505b23cac1804021947227ec52a8b0701224efca4c401180223f542dc82850042072c09c8080814f3f0c03840a18f4e297a044c79f039900b619e820a8043004401080890efe09341a28e47061d00860088345110e036401080111faa034c13d842508c60d1418e80cb005a1e2c492892f014e2e744088ec30f3e055453b8acb15d21d141b4836b03be05446d080a10c4503660088fd501a60fec2dc834505320c8c28240d380220d14044824d01a60c3c3c28e4681a7008406940a792622064761879f233a0ed2044c0111faa16e41428345063a032c016808100e21f4404480a704f6036407b886b0d1e) (ReplayFast.packedGroup 6 0xe0a047c30f00f7020c00686e7049e3e542be82f305ca00e40c38cc918a5004e5478a5d165a249c61e8bc9010600343738f3f1d4a05c41f28013148257441b0401389ca004c187404b80224b9a006c371010600345478af500960a4c59680908097003458387a3001a2bd402581c680bb24bc6188927187a2f2434a8220809700340258a41000a004455c8a8f15d224bc6188927187a2f2457a897300ba1a5434b808e80bb1974006804b14820014027801115722a3c574892f102201748568925173a249c61e8bc918722bd44b9808315963a4c61180c3019e22c41158695073e2974314807b02ee41d41f68beb02220c7430f857d09c63354326407b924e30f40618925009e2e745b382728097003457a81c70022003402e830f124a2e7404181e31596012c9a7807b0455024652e839f038d01760068af500ba071a03dc24f068a0b8c945916b04de01ec17294a080bb0034041805d073e08aa025c78315ea031434a839307222a94394864500950176008800d157200145748af5061e2a3c02e81e31cc21a5c4978c31124e30f45e489730d2a023e5528221034e280a02ec00d151e29741568011157200145748af5124e2f24749830f126220644928b9d16ce30f44b98acb0c52174c047805d1e8a030c06780e102de042470090b10772066430c812e811f00345478a5d055a00145748af501061a541158aa5035e023c501801b05c61344065408f925e30c44928b6702a20244101400d8f3e0032045c92f1022249c5e4857f08f651a2006c2291dc6489c047800d0f06022c3c5804f049a0a8ca48408b811e00343d0808b05421e741588a6e8117023c0028925173a020c3ce8ac3061e559c286808b080a1a5454e86971436069447c8cfc801b003406f8695165a550c076c1a7148d037e0068925177a2d9c3ce8261277e29543dd87011ffa1a540c891d11539003632e80830e8a00343c5879d04c1032e8b58345049e5004172867304e100364928bbd16ce2e743ce8ac304c24efc52a850d0f76125400640c584a20d14065408f8f3e08a4913808f054217240028011018a013c3c58925125e2d9c61887a101be1e749df8a5505021a540458a9d034e07c206fc2b101be3bcc21d40df83e2022ca9440c583c60c3a047c08f015b175497d408f800a3ef2041c00502a901e61728244806f0a1c4aa4033965a09aa013d0ad019e16347a040058fd20012010c58b1e850016019808f000a558c0564005800a023c04180ad0dba18fc0108079006e4cd40138d6b01fd009e09286dd0a6a03147908da50b6e137470c8769004d031631f914107fa2e22058c2a10c823082056c0ad064a49d42f680ad810603b4002c005011a037c002808d011e02c41b88005811e020c0568b0d000a031429c4005861e02b45868005011e03ec0108538824b18fc36e8dbb033903ee3888b0d00fe14e2056c0ad01bd031636e86ea815b023c05880df0f3e023c002927500fe17b2002c08f0106001405f80c505120aa2002c0050067023406f808d011e02c41b84005811e0014ab18005004200cc19240378c7e1b746e48da51a8100ce00280b1011d008604786dd0dd6020a002cee3061e0084586853900421e2c4938c3d17922c1c3d1808f0106004455c82d3015a00cc60287b1148200140778161023601ac75a4021804248cc341927480431e7c047863d0106185400887ab05a600dc0568c050f6203ec077879d1cc225ac5588ac3277e1e2c493892512622f2461e8b67103207ac0108161023601ac27384e908de088a056c0ad196a3a9201bc34505fe00dca00411d8832421a005c00b01b5045e1dc893b0769023e04781ec8223122c2468c22811f023c06f40e98d26283a047c0e90f3e023c06d40ed8a6a2342074c371039a49d4069c68f244d032e870918b06f2512c96d4079849e0d147ca812900f1020e04180cb01da03a404640cb81da04cc07c80d301da023404180df0f3e023e32182d30196023c16e82db0092077415c86be81db03b406c4097908e05bc1b7809682170ab46c3408f8e661cc404782dd009103b604181e901d302c406f408f8e661cc402480f1011e0aac355914281bf1e8431a40958bca02547cf40cb85720eba058c79f0c7e1b7412482d3015a0a9c1559140801b0034709805180a21c62056c2d30f690226077914a81070dc406c927501031a6ca43407f8546032a019c345006500de08583ea80670fac3798c0501de5002008c07f002200dc3e8803307861b7431f808307bd00ce008803700fe1f4401986dd0382086a019c011078601fa008c07f006e00441ff80830fa201f4019401180fe03a40088d4d00fe00c4008856f00e100ce187801180fe00dc3e8801107fe020c019807d8dba18fc02c4033806e01fc3e8801100ce020c0388e731ae61e8c3438a1a802300dc008808100fe01c4044803300fe1f4472c4033806e383403f803700661ebc60286f109b201f2040c0ad01022722056c63f0dba1ed47d491408103369c1fc94f280fb01c41fc82190e6a1414184807d05aa04c203fc03701021b9c1d1404786d2323a01bc037008e01fa04fc03101b5011e023803700e2027c052c7a714d5027e0238037006201c4347856e808f1364023405f80e21e8c5704047806e017c023852f013e06dc3e184111aa5027e13d9141098e14bc3be87d100e2)) (q (ReplayFast.packedGroup 6 0x1b7401982a50209018e031807b808a036a031c00d005a001407c806302661dec0f28077801a08ba031c00d02ce00140388011023204b483984bb0fa204f2017caaf0d16283a006c005001a00bc3bf824d00c61b7431f8ba1069a0ccc03b902f000f558c1a28007042101de0c2802480c70034017830f049a00143bf87d300220d141ca800700c60e5c19c88c321ca084c287405d81c629f42888621023e012e2bf84e70b96419c8288ce3015e109c1a1403b849a0b2c3d6402f801a00bcab18005001a00bc36e863f068a093c1f4805b18ca012422d86b6806718fc3bd872f198e1ae410f91d2805f01dc01d803300ba00340178bc9124e00343c5804b2a8500be01780050efa13941f2894d05aa074c378847703661ed201dc03b00ef001403887d100bf39cc3d18d10807700cc006805f061e00140388345049e00ec58e806b22cd017e00287d300bd00ee3e98ceb2076230c01d90e080d31e8c558405d800a1f4c0388069006500ee10c94208067004455883bb000900be127894c801b0014018800d000a01c401780a5005e00b4002804104aa01c4008807b00ba0284002807100661e9c5214033800a01c40188fc3006624945b3803b01b6001434a80310e5e1a3c5388a9f0216064408e403b806624bc4088927124a2e7433e8bc909ce1a542b784b5007639f4532403ba052419c828803b012601da03dc02f005a0014038801100d201761348070805f00b40028041006209540388011005e2a0c56e8aef155a29440198927124a24bc5e48b9d102201742bf84e515060ab48b38101157e10942e590290076004c198402f800a00c41908005008200c4017805d80a2036a017c05d000a0104018807b0d2a01fc0198927124a2f245ce84e700d640ec06d8005068a093c02d8c6500e21dec321802f01522a4a03fc02d014e0012017c345000a093c02d877b0c8600bc0b4818a80f70174002802d00e201a62bf8fc280bb0044002805780620302028c24f01b9010600287d1008101163e8800480830014038835b000a01c43478d72805b1f4c002400d805a0872002c041082a0144002804f0082020c00686d700221e2c4938bc9008a2ae4574857f09ca0f9469b80aa80a3010420a8051001a020c022805703fa31b474d955080af0104008804515720014574857f0106003436b878b124e2f2427283e51a6e0104022813b00220014022804115722ba48b3806b00a209341a28271059639aa028c041082a017405f800d00a2010402b808280bb010420a8083001a014463682a90082015e0028011008a2ae4574878b0afe249c5e484e507ca3d32028c00d015601163cf804181060034020804500a218fc36b82b92b5e3df2022c041008a558c0064041801a020c020808d00ae01441cd4057808202341cd80458106003436b8057001a020c36b80d5054601740228c250c8e49b2022d141062e076c02287b480bb1b5c06a82b9046d010600680ab00ba020c006804100a21e84131405d81060034020805100d24cea028c6d701aa014402bc2e50546035a028c51b04a2450418a831905460e4c0ed804900720afc1798304808b0bcc01c4041801a02ac03d805700f60104541867d1509010603d804127660dcc1334041800a0c0c00680830dae035403d807f009e1a9c3a2808f0082099c00680830dae1e2c4988819124a2e745b38bbd0d4e1d140288b65050212dc02287bb0e0204d2022c5d90bb60574022884d10f6045c0a886191ece2f4a020c78b126220644928b9d16ce2ef44938c3d179200dc5758a53146e3a4c028827f05023d140f580e115822124438890f0d2e0a8402e80910f7606f402080fb033d02462e485db06023d9c699408f80f60044219407f8106003403f807b00af1e8402b407f8dae03541a28f9510860bcc172945080f7020c00680698dae1c7409a400d801a0dc2009c58d0d8d00360068d5b0f4600361878069001a02c417e8069000a004c570801115622a1c583896b010600343738ac300fe175457b807b009e28e43c58c23124e249449789310816102461e8bbd173a204440c8a9d0e2a0494048818d143621e40bc81d5032607d203dcf950afa0b9462182cd13f501a61878013000a020c3a28b0715c24efc52a8261150e2cb44928bbd16ce2e740288ac3124e30f4006806915ee01ec51c80df0d16286a03dc013002201ec558406994aa1b9c3c081e31472037c1d840518baa02543dd8c23092e384c330805080970a5c154401380960034041800500261e745478069016229dc047804f14824a8c04d878b063e0af44939079047e068461e8a0319520b5c6ea408f801a004c0478069861e1e7400980ff15fe2b2c0028083001a0434027878b124a2e740628c95154a02440344125abae3e1409340918dce024415191c505de182c6ac84c5094a1d8c00b824306f90436718806881ff003403f830e81370a84041800d0dce03fc3b6865307ee07fc59182f3013503fe150800d0f0a2712065c2e50f69023e150942e8027012c00680830f3a2a3c009808f1482032c1878aff14ba2cb44938c3d01be01a207dc0010131037e15086e707060af417780df0f6a408c17982e50eda2c8a06fc31d0f660d8414d8ec881972bfc52e8b2d124a2e743738acb021a0c3c0658c95154a0a8c4e2876d1bb1032e57f80c58b9201a4048c6e70546) (ReplayFast.packedGroup 6 0x1ed460280a303e20b8430e928507b20c1201cc2a10c7a195463b86f3180a0df414d80ef250900de3c080190c7a00ac01980bf000a1e2c4928bbd017a0d9401b8183055e1e7c0c18da709aa00041c58265180a19441a985051e560c5c129403787f231da019c019006600dc0b88183017e1e2c4938c3d0032096418e8f210f3e0df201bcf7d003100ce3d0879f0022289a018c00106fe4032016c00106fe22941288e19201a077402180f101de0a8c0248b570072191c35b84ad00f100863cf80210c0100ae0028fbc80532dac502402796ae000432181a3044e0b9421180388047000419f824f001a0bcc172803903b6386442183bf1ac90086175800c8033006493a801901a5007601b80bf00020eac3d5879d14aa27ec51c81bd20f234940a681ef066a051a00cc0190f424a3200cc79f00210056000834f049e2edc1c68bfc80271e7c0088053173a2eaa008c011001b0a8c006401180020bcc1728b570072076c210400d80020cfc107400b80020cfc3cf8246800f005400040058fda000600287d1002600140388001005a059c018823b003a0414005863f0dba00143bf813d002204640388251072a2e8470c800706920a440998d6307e5001e1288c4d00b631940304001802604f40028071002204640ab8163000e0cb409f80bf00fe15fc0188001016e0c7c1b38ef5001a3ba4444889b11e2336c7728047076612d40bd816f0462212c01385cb1ecd0006018800b0c7e1b740028007065a01c40088013023204fc0ab80bf00fe15fc019813d02c60bf41f480011dea01cc0368113001a222444d88d711e212bc25a80210052079c11880b90766050c1b2836f0212216c44980e700461df400c88d923061f34024809d0d52086c0758290804700a4038857f096a1a9c30a813f02c604b41048ce30a1a101401181050c3605d4225836107b61582011c63f0ef61cbc33740218026055c0028071002204642bf84b5095e001c19680330016192401d85090032041425b817b1096008c04c819b050500360028011002604640ab800b000e0cb45e48c3d09ca00341b04001806201fc00380bf002604fc09e80211112226c46b88f10026055c0028071002204642bf84b5095e001c19683290066058c0058649007a000401d8509003200ac08284b9016a18941d690b0807b004c0028071002204642bf800b000e0cb40118f0311a62214b118bc08047004c0ab800500e2004408c857f096a12bc00c8105096e008a01dc57f096a12bc30a8163025a082468490512006338c013806f012e12e425b827f01c2065448286a28043002c002801300621b7431f80710022046403f857f179213941f2802100b100c6009822e8057000407080b9109204240c681510132066413e4013800a1f440038005009e01fc3c58927179201c4015857f09ca0f94009800b00fa017a015c011031e004e00287d1002500760058007000a1b7439783a91f01004e0028071000e013c3c5892717920074005807f0afe13941f280210f46004a010c00b0dba3a92009c78b124e2f24497881122ce24945ce865d0c922c04072801315861a6c0d38a9c803b004400280210033002c00286dd0381002e00287d101b60014038800b02ae001c32e801d003208ea00ec005005a002c0088007065a1f440388167023215fc0ab813d0062214c46b88f1003a45c4096820920063fb4099802b0225007609e865d00e2059c08c857f01f2055c087820b0d2200740d384dd02260ddc2e48294803b059c2bf813f006612d40b1812d04123404671850d022612c425c8405003611041f284e511a6221400e82bb01f900ce03a832b1de900c6038816701f22f2423d8065026500ae01e820a801701ec0058279000e00b4027800500e21974015803115062b743c58927124a24bc5e4886d173a2044257804b22e22afa018c02b002200140058007005a1f4432e8279009e0cb4038878b124e24944978bc910da2e7440880311502040c64b847b14f2032402e4031809e1e2c4938bc9125e20444928b9d10da1a3c32e827900e22b8c257804b22e22b12015c011001600b45568011000e013c00288830f1624945ce8aab00e200840158123080a419c55383410466479a015c1a501d1008603480708017001c01680050022010401880db009e00c402b95130f16249c5e480711f860cb4397865d125e20444928b9d00620084577801300162afa009c57f096a13942e590672006004c0c440218f1624bc4088fc3095e249c5e4857f1dda470c0108c3d124a00dc2c38695047a030c06780e1108e231c0158509013200cc076950680672d9c140868f051900ae3c589271792161c347857f125e20440b98ac50116044430f400b8016043a00ec17d06520d82006c3e50055001e006800504be007400280070efa093c3068076803b001404f800d000a01c4003807700a208ea003c011001a04640028071025a00cc0168167041215fc031803b003a01dc1db81ab000d00760228005006600340088119025a00b4104807102ce15fc031803b02da055c09e801d0d3e04ca00ec63d023204b4104803b02ce0bfc14880350372044c0a9801d10ee0f947f7403baa3e2d0401d806b026602ec0824033801a0014038802d00c608ec0068167000a01c400881190afe04fc0968157041234240898345049e011421b813d00ee))) (q (q (ReplayFast.packedGroup 5 0x8e010800500160c3c00082d1067e0dfc4528251006205941b194eb03c10086002800b00321e7c0168013003f3aac5064013805a18fc36e800105a20ea40098f7d03060df401b40138dba18fc00f80131e4200761be82f329e6060c1e980250d6e4ea400ad335095a03cc11b401380022f5c1a883c9041a0aac02a95af0389003e00c8039001600643cf860105d600041c488a48017004c93a800b0026001452b89fd05661e2c4928b9d1d5e2d9c4938c3d17922acc00c8015147600cc50e879f0046003c538819715f100560398d8b248a0c7401d400b802649d4005933c802700640028021002600743cf830f00020d3c00a824f077e0c54ac980ef25e630141be81a2801f0a84007401d8026008400c879f0046558a009c0050042004c737878b125e20444928b67177a249c61e8eab004e00ac00e80ad0056001401080131cde1e2c4938c3d124a2ef45b3892f10223aac013801d0b921e7c00c82a100824e3c01e857d0f5e00bc0148e6f0f16249c61e8bc92a0e011403984ed248901168c389f8803b1e7400e8ab080831e7c15080210026001400c800f8f02107c0078121018d009e0098021000a3aac00080190dba1e7c737878b124e30f4020837d05ca010c5e480270d064cea021c63f08460afc18840419e42003418e80cc804f3aac01380cd25be289c4f4831d1a4a01cc01dcf2102e215f42758cb0804f0034179802680430064010803986aa00041a781f30f69008600c802104ae00e400281310f3e0a6417581150a0100e600980190f3e0bac7b8834a802700640008013069e375c366869b2ae100ce000834f23e206140fd83130109004e0028033002600e47de80ad007500e60098005006602fc00c80670f16249494292510032019c002800104ca13643798c05223a1e7c07b4013800a00cc05f878b0026249201bc0d11e4100ce00c8033005600dc01c879f0076172402080431a910106150803d0082060c1be4043806600ac01c803b0b9202fc3c5879f0542249c61e8019008605c40c1837d007a37a46929494808700cc01580390076172401b879f00320c3c020c2a100020cfc01e87af06fa09049b981ad06160efca24403d80020cfc0448300807702fc3c5892f102224945b38bbd124e30f401d8000807300dc00c83e7067500de0158033017e000401b878b124e24944978c3d177a2d9c40880390b9e00ee94287a1003a18ba01cc037017e00143c5892f102224945b38bbd124e30f43c08019005600cc00082a10072060c1be803b1a9228b43d0833f034600746028087083e08e201dc00500321e2c01c81710542249c61e87810c7a096412e831d00d6) (ReplayFast.packedGroup 4 0x2c00680050012004c942800105be085437883ce8027000416f834f250a093c7db8215009a00fc01a80f48013002c000800d00120064002834b007200041a78f210c7e1b748768007030a375c3b78db319620f4c1fb8b3f27520c3400a400d80321e7c0099275001a4cf2009c0130f3e0064002801b0046005c00f401b8696005e00280130f3e006400b830f00020cfc1bf88a501de30140d1837d03060c2a00bc6dd0c7e00341d4801d00021b74006863f1e422f5c1a8841c8027004c93a801700261e74a7e401780264a143cf800b0002006400b95a106fa006c1748013017e001419f81a3180a1e2c0af80ef124e26d408d8c3d00d61e7451c825d02e2073c1e08c58802f0204009c0190f3e003a006c6dd000200341be82e50085003e008956280170064000800b001e004c1a78815030e005c1be81b0802f003c4fe80190002002c009899d143a0b1c8ad806b000a2b8c8b380391565004e007800b00321e7c00980252679004e007879f001600640099274801f002c00c80050002003c010899d22b620541649593030e1e7c151837d18de50bc00b8301094a0f3428783871829008e00088a504a200c407780f1180a068c1be82f105da075c024840f074900863cf80230042002c00c830f004b00044528251006203bc4758c051b81)) (q (ReplayFast.packedGroup 3 0x43ea808d0f3e00441cd400580021f540048b0d1bde002c0008005069e1b34003833a800b00140048f68800b00140058009161a000429c8875016500160048b0d1bde002458685390002003c0068005001618f400995a1052203441be87b50546041c167830f060a129401e401380120362007c009161a37bc0048a41140620144938c3d179229740058b0d001e2ae492281710a72280c5208ab900e631dc1f283c6801f0024002800b161a019c059400d80121c44002c00b0c7e1b7400480bf000a2ba40fd8ab9001e1e2c4938bc90afe2e4a005c1cd0013000400c800b001a0d3c00481b90de21e7c06540098032) (ReplayFast.packedGroup 0 0x300021fac0028001000e1f541b84007800a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h81 h97 h122 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3316 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1100 70),Z4030,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2422⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R (R Z1345 u25 25) u59 59),Z4094,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1949 70),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z650 6),Z3787,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1457,Z4158,Z1457,Z1457⟩,(R Z2166 u122 122),Z2806⟩,⟨⟨Z882,Z3953,Z882,Z882⟩,Z1562,Z2331,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3353,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z519,Z3618,Z519,Z519⟩,⟨Z1376,Z4110,Z1376,Z1376⟩,(R u71 Z1994 71),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z694 7),Z3832,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,Z2217,Z2835⟩,⟨⟨Z929,Z3982,Z929,Z929⟩,Z1582,Z2358,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1200,Z4062,Z1200,Z1200⟩,(R Z1848 u116 116),(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z556,Z3663,Z556,Z556⟩,⟨Z1392,Z4126,Z1392,Z1392⟩,Z2040,Z2753⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,Z1512,Z2260,Z2857⟩,⟨⟨Z988,Z3998,Z988,Z988⟩,(R u128 Z1622 128),Z2378,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3470,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1297,Z4078,Z1297,Z1297⟩,(R Z1902 u69 69),Z2613⟩,⟨⟨Z577,Z3733,Z577,Z577⟩,⟨Z1414,Z4142,Z1414,Z1414⟩,Z2117,Z2786⟩,⟨⟨Z778,Z3919,Z778,Z778⟩,Z1532,(R Z2298 u41 41),(R u128 Z2905 128)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4014,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u97 (R u65 Z1685 65) 97),Z2395,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1110,Z4034,Z1110,Z1110⟩,Z1754,Z2429⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3574,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1350,Z4098,Z1350,Z1350⟩,Z1958,(R u52 Z2655 52)⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1465,Z4162,Z1465,Z1465⟩,Z2170,Z2811⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3961,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1566,Z2335,Z3052⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3373,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u52 Z1809 52),(R u128 Z2464 128)⟩,⟨⟨(R Z525 u67 67),Z3633,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1380,Z4114,Z1380,Z1380⟩,(R u71 Z2002 71),(R Z2723 u49 49)⟩,⟨⟨(R u7 Z704 7),Z3860,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1492,Z2221,Z2839⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z3986,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1586,Z2362,(R u61 Z3129 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3424,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1213,Z4066,Z1213,Z1213⟩,Z1852,Z2541⟩,⟨⟨Z561,Z3696,Z561,Z561⟩,⟨Z1402,Z4130,Z1402,Z1402⟩,Z2049,Z2764⟩,⟨⟨Z749,Z3884,Z749,Z749⟩,Z1517,Z2264,Z2863⟩,⟨⟨(R Z1000 u116 116),Z4002,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u128 Z1628 128),Z2382,Z3255⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1303,Z4082,Z1303,Z1303⟩,(R u6 Z1918 6),Z2638⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1418,Z4146,Z1418,Z1418⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2791⟩,⟨⟨Z790,Z3927,Z790,Z790⟩,Z1536,Z2307,(R u121 Z2938 121)⟩,⟨⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,Z2409,(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1127 7),Z4038,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u97 Z1774 97),Z2433⟩,⟨⟨Z484,Z3579,Z484,Z484⟩,⟨Z1368,Z4102,Z1368,Z1368⟩,(R u7 Z1971 7),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1475,Z4166,Z1475,Z1475⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2817⟩,⟨⟨Z898,Z3969,Z898,Z898⟩,Z1571,Z2342,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,Z1827,(R u128 Z2473 128)⟩,⟨⟨Z533,Z3642,Z533,Z533⟩,⟨Z1384,Z4118,Z1384,Z1384⟩,Z2011,Z2736⟩,⟨⟨(R u71 Z720 71),Z3864,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1497,Z2252,Z2844⟩,⟨⟨(R u52 Z958 52),Z3990,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1601,Z2367,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1255 121),Z4070,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1881,Z2586⟩,⟨⟨Z566,Z3713,Z566,Z566⟩,⟨Z1406,Z4134,Z1406,Z1406⟩,Z2062,Z2771⟩,⟨⟨Z758,Z3903,Z758,Z758⟩,Z1522,Z2268,(R u52 Z2878 52)⟩,⟨⟨Z1004,Z4006,Z1004,Z1004⟩,(R u97 (R u65 Z1670 65) 97),Z2386,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z434,Z3500,Z434,Z434⟩,⟨(R Z1318 u122 122),Z4086,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),(R Z2642 u116 116)⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,⟨Z1422,Z4150,Z1422,Z1422⟩,Z2147,Z2796⟩,⟨⟨Z845,Z3935,Z845,Z845⟩,Z1540,Z2317,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u6 Z1076 6),Z4022,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u97 Z1721 97),Z2413,(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨⟨Z164,Z3339,Z164,Z164⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2439⟩,⟨⟨Z496,Z3614,Z496,Z496⟩,⟨Z1372,Z4106,Z1372,Z1372⟩,Z1979,(R u52 Z2663 52)⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),Z2200,Z2829⟩,⟨⟨Z909,Z3977,Z909,Z909⟩,Z1576,Z2353,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3386,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1191,Z4058,Z1191,Z1191⟩,Z1840,(R u128 Z2481 128)⟩,⟨⟨(R Z552 u44 44),Z3652,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1388,Z4122,Z1388,Z1388⟩,Z2025,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3873,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2256,Z2849⟩,⟨⟨Z979,Z3994,Z979,Z979⟩,(R Z1612 u64 64),Z2372,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3439,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4074,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u97 Z1889 97),(R Z2592 u122 122)⟩,⟨⟨Z571,Z3719,Z571,Z571⟩,⟨Z1410,Z4138,Z1410,Z1410⟩,(R u121 (R u97 Z2098 97) 121),Z2782⟩,⟨⟨Z768,Z3911,Z768,Z768⟩,Z1528,Z2272,(R u128 Z2893 128)⟩,⟨⟨Z1034,Z4010,Z1034,Z1034⟩,(R u97 (R u65 Z1679 65) 97),Z2390,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z443,Z3519,Z443,Z443⟩,⟨Z1322,Z4090,Z1322,Z1322⟩,(R u70 Z1941 70),Z2646⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3763,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1426,Z4154,Z1426,Z1426⟩,Z2158,Z2802⟩,⟨⟨Z856,Z3945,Z856,Z856⟩,Z1547,(R Z2327 u125 125),(R u121 Z3029 121)⟩,⟨⟨(R u70 Z1093 70),Z4026,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u97 Z1727 97),Z2418,(R u128 Z3312 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3317,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u70 Z1102 70),Z4031,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u66 66),Z2424⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3569,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4095,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1950 70),(R u52 Z2652 52)⟩,⟨⟨(R u6 Z651 6),Z3789,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1459,Z4159,Z1459,Z1459⟩,(R Z2167 u122 122),Z2807⟩,⟨⟨Z884,Z3955,Z884,Z884⟩,Z1563,Z2332,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3357,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1797 u67 67),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3619,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1377,Z4111,Z1377,Z1377⟩,(R u71 Z1997 71),(R u52 Z2671 52)⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1484,Z2218,Z2836⟩,⟨⟨Z931,Z3983,Z931,Z931⟩,Z1583,Z2359,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3417,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1202,Z4063,Z1202,Z1202⟩,(R Z1849 u116 116),(R u121 Z2525 121)⟩,⟨⟨Z557,Z3683,Z557,Z557⟩,⟨Z1393,Z4127,Z1393,Z1393⟩,Z2042,Z2754⟩,⟨⟨Z739,Z3881,Z739,Z739⟩,Z1513,Z2261,Z2858⟩,⟨⟨Z989,Z3999,Z989,Z989⟩,(R u128 Z1623 128),Z2379,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3471,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1298,Z4079,Z1298,Z1298⟩,Z1905,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z578,Z3735,Z578,Z578⟩,⟨Z1415,Z4143,Z1415,Z1415⟩,Z2135,Z2787⟩,⟨⟨Z784,Z3921,Z784,Z784⟩,Z1533,Z2303,(R Z2908 u116 116)⟩,⟨⟨(R (R Z1055 u69 69) u81 81),Z4015,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u97 Z1687 97),Z2399,(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1116 7),Z4035,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2430⟩,⟨⟨Z474,Z3575,Z474,Z474⟩,⟨Z1359,Z4099,Z1359,Z1359⟩,(R u7 Z1965 7),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1466,Z4163,Z1466,Z1466⟩,Z2188,Z2812⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3963,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1567,Z2336,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,(R u52 Z1811 52),(R u128 Z2467 128)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3635,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨Z1381,Z4115,Z1381,Z1381⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨(R u7 Z706 7),Z3861,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1493,Z2222,Z2840⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z3987,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1587,Z2363,Z3158⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3425,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1214,Z4067,Z1214,Z1214⟩,(R (R Z1875 u5 5) u33 33),(R u52 Z2557 52)⟩,⟨⟨Z562,Z3707,Z562,Z562⟩,⟨Z1403,Z4131,Z1403,Z1403⟩,Z2054,Z2767⟩,⟨⟨Z751,Z3885,Z751,Z751⟩,Z1518,Z2265,Z2869⟩,⟨⟨(R Z1001 u116 116),Z4003,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u128 Z1629 128),Z2383,Z3257⟩⟩,⟨⟨⟨Z421,Z3479,Z421,Z421⟩,⟨Z1307,Z4083,Z1307,Z1307⟩,(R u6 Z1920 6),Z2639⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,⟨Z1419,Z4147,Z1419,Z1419⟩,(R (R Z2142 u41 41) u58 58),Z2792⟩,⟨⟨Z791,Z3929,Z791,Z791⟩,Z1537,Z2309,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z1069 6),Z4019,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,Z2410,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u97 Z1775 97),Z2434⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨Z1369,Z4103,Z1369,Z1369⟩,(R u7 Z1976 7),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1476 u125 125),Z4167,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2823⟩,⟨⟨Z902,Z3971,Z902,Z902⟩,Z1572,Z2343,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1181,Z4055,Z1181,Z1181⟩,Z1830,(R u128 Z2475 128)⟩,⟨⟨Z539,Z3644,Z539,Z539⟩,⟨Z1385,Z4119,Z1385,Z1385⟩,Z2016,Z2739⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2253,Z2845⟩,⟨⟨(R u52 Z967 52),Z3991,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1609 u64 64),Z2368,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3433,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R (R Z1263 u73 73) u81 81),Z4071,(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,(R u97 Z1883 97),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z567,Z3715,Z567,Z567⟩,⟨Z1407,Z4135,Z1407,Z1407⟩,Z2063,Z2776⟩,⟨⟨Z760,Z3905,Z760,Z760⟩,Z1523,Z2269,(R Z2883 u64 64)⟩,⟨⟨Z1011,Z4007,Z1011,Z1011⟩,(R u97 (R u65 Z1673 65) 97),Z2387,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z437,Z3509,Z437,Z437⟩,⟨(R Z1319 u122 122),Z4087,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1935 70),(R Z2643 u116 116)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3760,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1423,Z4151,Z1423,Z1423⟩,Z2150,Z2797⟩,⟨⟨Z847,Z3937,Z847,Z847⟩,Z1541,(R Z2323 u125 125),(R u121 Z3026 121)⟩,⟨⟨(R u70 Z1086 70),Z4023,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u97 Z1722 97),Z2414,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3341,Z187,Z187⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u97 Z1783 97),Z2444⟩,⟨⟨Z506,Z3615,Z506,Z506⟩,⟨Z1373,Z4107,Z1373,Z1373⟩,(R u71 Z1988 71),(R u52 Z2664 52)⟩,⟨⟨Z682,Z3829,Z682,Z682⟩,(R Z1480 u125 125),Z2201,Z2830⟩,⟨⟨Z913,Z3979,Z913,Z913⟩,Z1578,Z2354,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3388,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1193,Z4059,Z1193,Z1193⟩,Z1843,Z2483⟩,⟨⟨(R Z553 u44 44),Z3653,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1389,Z4123,Z1389,Z1389⟩,Z2028,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3874,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2257,Z2850⟩,⟨⟨Z980,Z3995,Z980,Z980⟩,(R Z1613 u64 64),Z2374,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4075,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u97 Z1890 97),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z574,Z3721,Z574,Z574⟩,⟨Z1411,Z4139,Z1411,Z1411⟩,(R u121 Z2102 121),Z2783⟩,⟨⟨Z771,Z3913,Z771,Z771⟩,Z1529,Z2274,(R u128 Z2894 128)⟩,⟨⟨Z1039,Z4011,Z1039,Z1039⟩,(R u97 (R u65 Z1681 65) 97),Z2392,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z459,Z3550,Z459,Z459⟩,⟨Z1339,Z4091,Z1339,Z1339⟩,(R u70 Z1944 70),(R u52 Z2648 52)⟩,⟨⟨Z633,Z3764,Z633,Z633⟩,⟨Z1427,Z4155,Z1427,Z1427⟩,Z2161,Z2803⟩,⟨⟨Z860,Z3947,Z860,Z860⟩,Z1552,(R Z2328 u125 125),(R u121 Z3036 121)⟩,⟨⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,Z2419,(R u128 Z3313 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1103 70),Z4032,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2425⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3570,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R Z1347 u59 59),Z4096,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),(R u52 Z2653 52)⟩,⟨⟨(R u6 Z653 6),Z3794,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1460,Z4160,Z1460,Z1460⟩,(R Z2168 u122 122),Z2808⟩,⟨⟨Z886,Z3957,Z886,Z886⟩,Z1564,Z2333,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3359,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3620,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1378,Z4112,Z1378,Z1378⟩,(R u71 Z1999 71),(R u52 Z2673 52)⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1485,Z2219,Z2837⟩,⟨⟨Z933,Z3984,Z933,Z933⟩,Z1584,Z2360,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3420,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1207,Z4064,Z1207,Z1207⟩,(R Z1850 u116 116),(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨Z1394,Z4128,Z1394,Z1394⟩,Z2043,Z2755⟩,⟨⟨Z745,Z3882,Z745,Z745⟩,Z1514,Z2262,Z2859⟩,⟨⟨Z998,Z4000,Z998,Z998⟩,(R u128 Z1626 128),Z2380,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3472,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1300,Z4080,Z1300,Z1300⟩,(R u6 Z1909 6),Z2632⟩,⟨⟨Z579,Z3742,Z579,Z579⟩,⟨Z1416,Z4144,Z1416,Z1416⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2788⟩,⟨⟨Z787,Z3923,Z787,Z787⟩,Z1534,Z2304,(R u121 Z2936 121)⟩,⟨⟨(R (R Z1056 u69 69) u81 81),Z4016,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1693,Z2401,(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1118 7),Z4036,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1769 u33 33),Z2431⟩,⟨⟨Z480,Z3577,Z480,Z480⟩,⟨Z1362,Z4100,Z1362,Z1362⟩,(R u7 Z1967 7),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1468,Z4164,Z1468,Z1468⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2813⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3965,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1569,Z2340,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,(R Z1821 u44 44),(R u128 Z2469 128)⟩,⟨⟨Z527,Z3639,Z527,Z527⟩,⟨Z1382,Z4116,Z1382,Z1382⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨(R u71 Z714 71),Z3862,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2250,Z2841⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z3988,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1590,Z2365,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1246 121),Z4068,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u97 Z1879 97),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z563,Z3708,Z563,Z563⟩,⟨Z1404,Z4132,Z1404,Z1404⟩,Z2059,Z2768⟩,⟨⟨Z752,Z3886,Z752,Z752⟩,Z1519,Z2266,(R u52 Z2871 52)⟩,⟨⟨(R Z1002 u116 116),Z4004,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u128 Z1633 128),Z2384,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z431,Z3483,Z431,Z431⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,(R u6 Z1921 6),Z2640⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,⟨Z1420,Z4148,Z1420,Z1420⟩,(R (R Z2143 u44 44) u58 58),Z2793⟩,⟨⟨(R u1 Z795 1),Z3931,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,Z2311,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z1071 6),Z4020,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1716 u33 33),Z2411,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3335,Z141,Z141⟩,⟨(R u7 Z1130 7),Z4040,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2435⟩,⟨⟨Z493,Z3602,Z493,Z493⟩,⟨Z1370,Z4104,Z1370,Z1370⟩,(R u7 Z1977 7),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z676 70),Z3825,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),(R (R Z2195 u44 44) u59 59),Z2824⟩,⟨⟨Z903,Z3973,Z903,Z903⟩,Z1573,Z2345,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1186,Z4056,Z1186,Z1186⟩,Z1832,(R u128 Z2478 128)⟩,⟨⟨(R Z550 u44 44),Z3645,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1386,Z4120,Z1386,Z1386⟩,Z2019,Z2745⟩,⟨⟨(R u71 Z723 71),Z3867,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,Z2254,Z2846⟩,⟨⟨Z972,Z3992,Z972,Z972⟩,(R Z1610 u64 64),Z2369,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z315,Z3434,Z315,Z315⟩,⟨Z1269,Z4072,Z1269,Z1269⟩,(R u97 Z1884 97),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z568,Z3716,Z568,Z568⟩,⟨Z1408,Z4136,Z1408,Z1408⟩,(R u121 Z2093 121),Z2780⟩,⟨⟨Z761,Z3907,Z761,Z761⟩,Z1525,Z2270,(R u128 Z2887 128)⟩,⟨⟨(R Z1028 u5 5),Z4008,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u97 (R u65 Z1675 65) 97),Z2388,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z440,Z3510,Z440,Z440⟩,⟨(R Z1320 u122 122),Z4088,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),(R Z2644 u116 116)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3761,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1424,Z4152,Z1424,Z1424⟩,Z2154,Z2800⟩,⟨⟨Z850,Z3940,Z850,Z850⟩,Z1543,(R Z2325 u125 125),(R u121 Z3027 121)⟩,⟨⟨(R u70 Z1089 70),Z4024,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u97 Z1724 97),Z2415,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3351,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u97 Z1784 97),Z2450⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,⟨Z1374,Z4108,Z1374,Z1374⟩,(R u71 Z1991 71),(R u52 Z2665 52)⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,Z1481,Z2203,Z2833⟩,⟨⟨Z916,Z3980,Z916,Z916⟩,Z1579,Z2356,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3390,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1194,Z4060,Z1194,Z1194⟩,(R Z1846 u116 116),(R u121 Z2516 121)⟩,⟨⟨Z554,Z3656,Z554,Z554⟩,⟨Z1390,Z4124,Z1390,Z1390⟩,Z2034,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2258,Z2855⟩,⟨⟨Z983,Z3996,Z983,Z983⟩,(R u128 Z1617 128),Z2376,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3446,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4076,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1892,Z2594⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,⟨Z1412,Z4140,Z1412,Z1412⟩,(R u121 (R u97 Z2104 97) 121),Z2784⟩,⟨⟨Z772,Z3915,Z772,Z772⟩,Z1530,Z2275,(R u128 Z2899 128)⟩,⟨⟨Z1045,Z4012,Z1045,Z1045⟩,(R u97 (R u65 Z1682 65) 97),Z2393,(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z460,Z3563,Z460,Z460⟩,⟨(R Z1343 u25 25),Z4092,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1946 70),(R u52 Z2649 52)⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,(R Z2164 u122 122),Z2804⟩,⟨⟨Z863,Z3949,Z863,Z863⟩,Z1553,Z2329,(R u121 Z3037 121)⟩,⟨⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,Z2420,(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1105,Z4033,Z1105,Z1105⟩,Z1751,Z2427⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3572,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4097,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1952,(R u52 Z2654 52)⟩,⟨⟨(R u70 Z661 70),Z3799,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1462,Z4161,Z1462,Z1462⟩,(R Z2169 u122 122),Z2809⟩,⟨⟨Z889,Z3959,Z889,Z889⟩,Z1565,Z2334,Z3050⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3372,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,Z2462⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3632,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1379,Z4113,Z1379,Z1379⟩,(R u71 Z2000 71),Z2700⟩,⟨⟨(R u7 Z703 7),Z3859,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2220,Z2838⟩,⟨⟨Z942,Z3985,Z942,Z942⟩,Z1585,Z2361,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3422,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1212,Z4065,Z1212,Z1212⟩,(R Z1851 u116 116),(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z560,Z3690,Z560,Z560⟩,⟨Z1395,Z4129,Z1395,Z1395⟩,Z2048,Z2758⟩,⟨⟨Z746,Z3883,Z746,Z746⟩,Z1516,Z2263,(R u52 Z2860 52)⟩,⟨⟨(R Z999 u116 116),Z4001,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1627,Z2381,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3473,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1301,Z4081,Z1301,Z1301⟩,(R u6 Z1912 6),Z2633⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1417,Z4145,Z1417,Z1417⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2790⟩,⟨⟨Z789,Z3925,Z789,Z789⟩,Z1535,Z2306,(R u121 Z2937 121)⟩,⟨⟨Z1057,Z4017,Z1057,Z1057⟩,Z1704,Z2406,(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1120 7),Z4037,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u97 Z1773 97),Z2432⟩,⟨⟨Z481,Z3578,Z481,Z481⟩,⟨Z1365,Z4101,Z1365,Z1365⟩,(R u7 Z1968 7),(R u52 Z2658 52)⟩,⟨⟨(R u70 Z670 70),Z3820,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1471,Z4165,Z1471,Z1471⟩,(R (R Z2192 u41 41) u44 44),Z2814⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3967,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1570,Z2341,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1172,Z4053,Z1172,Z1172⟩,Z1826,(R u128 Z2471 128)⟩,⟨⟨Z528,Z3641,Z528,Z528⟩,⟨Z1383,Z4117,Z1383,Z1383⟩,Z2005,Z2733⟩,⟨⟨(R u71 Z717 71),Z3863,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1496,Z2251,Z2843⟩,⟨⟨Z951,Z3989,Z951,Z951⟩,Z1595,Z2366,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3430,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1249 121),Z4069,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,Z2577⟩,⟨⟨Z564,Z3710,Z564,Z564⟩,⟨Z1405,Z4133,Z1405,Z1405⟩,Z2061,Z2770⟩,⟨⟨Z755,Z3900,Z755,Z755⟩,Z1520,Z2267,(R u52 Z2872 52)⟩,⟨⟨(R Z1003 u116 116),Z4005,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1634,Z2385,(R u128 Z3291 128)⟩⟩,⟨⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R Z1317 u122 122),Z4085,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),(R Z2641 u116 116)⟩,⟨⟨Z616,Z3758,Z616,Z616⟩,⟨Z1421,Z4149,Z1421,Z1421⟩,Z2145,Z2794⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3933,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1539,Z2315,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z1074 6),Z4021,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u97 Z1720 97),Z2412,(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3337,Z161,Z161⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2437⟩,⟨⟨Z495,Z3613,Z495,Z495⟩,⟨Z1371,Z4105,Z1371,Z1371⟩,(R u7 Z1978 7),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R (R Z2196 u41 41) u59 59),Z2828⟩,⟨⟨Z907,Z3975,Z907,Z907⟩,Z1575,Z2346,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1190,Z4057,Z1190,Z1190⟩,Z1834,(R u128 Z2480 128)⟩,⟨⟨(R Z551 u44 44),Z3651,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1387,Z4121,Z1387,Z1387⟩,Z2022,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2255,Z2847⟩,⟨⟨Z978,Z3993,Z978,Z978⟩,(R Z1611 u64 64),Z2371,Z3211⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3437,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1286,Z4073,Z1286,Z1286⟩,Z1886,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z569,Z3718,Z569,Z569⟩,⟨Z1409,Z4137,Z1409,Z1409⟩,(R u121 Z2096 121),Z2781⟩,⟨⟨Z766,Z3909,Z766,Z766⟩,Z1526,Z2271,Z2888⟩,⟨⟨Z1032,Z4009,Z1032,Z1032⟩,(R u97 (R u65 Z1676 65) 97),Z2389,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z442,Z3512,Z442,Z442⟩,⟨(R Z1321 u122 122),Z4089,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R Z2645 u116 116)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3762,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,⟨Z1425,Z4153,Z1425,Z1425⟩,Z2156,Z2801⟩,⟨⟨Z854,Z3943,Z854,Z854⟩,Z1544,(R Z2326 u125 125),(R u121 Z3028 121)⟩,⟨⟨(R u70 Z1091 70),Z4025,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u97 Z1725 97),Z2416,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3352,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u97 Z1786 97),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z510,Z3617,Z510,Z510⟩,⟨Z1375,Z4109,Z1375,Z1375⟩,(R u71 Z1993 71),(R u52 Z2666 52)⟩,⟨⟨(R u7 Z691 7),Z3831,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1482,Z2214,Z2834⟩,⟨⟨Z921,Z3981,Z921,Z921⟩,Z1581,Z2357,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1196,Z4061,Z1196,Z1196⟩,Z1847,(R u121 Z2519 121)⟩,⟨⟨Z555,Z3661,Z555,Z555⟩,⟨Z1391,Z4125,Z1391,Z1391⟩,Z2038,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2259,Z2856⟩,⟨⟨Z985,Z3997,Z985,Z985⟩,(R u128 Z1620 128),Z2377,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3469,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1295 u58 58),Z4077,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u97 Z1895 97),(R u52 Z2604 52)⟩,⟨⟨Z576,Z3724,Z576,Z576⟩,⟨Z1413,Z4141,Z1413,Z1413⟩,(R u121 (R u97 Z2107 97) 121),Z2785⟩,⟨⟨Z777,Z3917,Z777,Z777⟩,Z1531,Z2276,(R u128 Z2900 128)⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4013,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u97 (R u65 Z1684 65) 97),Z2394,(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z463,Z3564,Z463,Z463⟩,⟨(R (R Z1344 u25 25) u59 59),Z4093,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1947 70),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z648 6),Z3784,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1449 u25 25),Z4157,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2165,Z2805⟩,⟨⟨Z868,Z3951,Z868,Z868⟩,Z1561,Z2330,(R u121 Z3038 121)⟩,⟨⟨(R u70 Z1099 70),Z4029,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1733,Z2421,(R u128 Z3315 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
