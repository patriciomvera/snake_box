import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 16107315312) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 12913148743045081579550)) (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758963909) (lf 62129454243913)) (node (node (lf 6715326495144419672198) (lf 3375473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607913) (lf 1053955576194228418) (lf 131957301805228)) (node (node (lf 4228128799) (lf 1089656) (lf 4228128799) (lf 4228128799)) (lf 94300641436780481776779288) (lf 1613973) (lf 8121032761))) (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 140202699579551)) (node (node (lf 401425) (lf 3195211) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 12885917760) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 828750302635278484) (lf 3187075) (lf 828750302635278484) (lf 828750302635278484)) (lf 31339638579237) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 94905178124557991190806554) (lf 122060220711062) (lf 1711436586065559612))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 131952670539816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208974138999439392) (lf 106993846205060452603936802)) (node (node (lf 10403111059) (lf 3195229) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 14362280022) (lf 7449468971) (lf 7449468971)) (lf 128106595147973) (lf 109412288176132714901618730)) (node (node (lf 120407060603027) (lf 1105925) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947558) (lf 14027448523) (lf 140203773452463)) (node (node (lf 1335331) (lf 16107233392) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 104576584825608357357961290) (lf 1974465))) (node (node (node (lf 9887797121271134814212) (lf 3424567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 17046683700) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 13208364209916567142438)) (node (node (lf 30238650327059) (lf 3506535) (lf 30238650327059) (lf 30238650327059)) (node (lf 62125695688745) (lf 128658296356966) (lf 62125695688745) (lf 62125695688745)) (lf 58829174300739) (lf 59930565189677)) (node (node (lf 4093878293) (lf 12885991488) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 14027448525) (lf 16175194345)) (node (node (lf 55528894275619) (lf 12483436602) (lf 55528894275619) (lf 55528894275619)) (lf 103916332482716) (lf 1567303803656044572) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3162391) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 1187964) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405487) (lf 14967070879)) (node (node (lf 1433745) (lf 3490115) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 57731273269289)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (lf 8855301943827497287824) (lf 6241755211) (lf 69826572574823)) (node (node (lf 6375596059) (lf 17046741118) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 5839151175) (lf 8389615707))) (node (node (node (lf 303109) (lf 3326245) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 10201563160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 1826977)) (node (node (lf 1450129) (lf 3211601) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 13422592072) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 131957033582792)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 33538930286613) (lf 8707854109071898132676) (lf 132507192090831)) (node (node (lf 35736342749209) (lf 13422878792) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 8120885273) (lf 1720444884832075870))) (node (node (node (lf 79791760533807327459983364) (lf 3244337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 12214255668) (lf 128104447402121) (lf 128104447402121)) (lf 12953559225) (lf 59930430971941)) (node (node (lf 29139004465171) (lf 3342687) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (lf 128106595131529) (lf 131407411765419)) (node (node (lf 120409073901723) (lf 1089553) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 13893198023) (lf 9372022478413690945710)) (node (node (lf 6644080675) (lf 1106044) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 122610379350219) (lf 3195139))) (node (node (node (lf 1286277) (lf 3391803) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 117659958689846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 131407143297191)) (node (node (lf 84023517438318590189256710) (lf 3391851) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 139653412798566) (lf 62126769446957) (lf 62126769446957)) (lf 12175328513094859710530) (lf 62129722662989)) (node (node (lf 10537361557) (lf 14362386518) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 14027432137) (lf 16175177905)) (node (node (lf 55528894341157) (lf 13422960712) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244527) (lf 14832853149) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 10200973336) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372703) (lf 17114587343)) (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 109964048269376) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 66527500738633)) (node (node (lf 3825410069) (lf 3473779) (lf 3825410069) (lf 3825410069)) (lf 3557187603) (lf 7315529805) (lf 69826572574767)) (node (node (lf 86441664369572614550798358) (lf 10201653272) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 52232641470535) (lf 8523833403))) (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 102265856147496) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 7181475939)) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 13422755912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 1925227)) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782356) (lf 6376005711) (lf 132507192058031)) (node (node (lf 106113677910169) (lf 14630838362) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 189124053631000) (lf 17114718431))) (node (node (node (lf 7379454313395251101828) (lf 3375413) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 14362001460) (lf 128104447385737) (lf 128104447385737)) (lf 12953460897) (lf 13134568224772871192612)) (node (node (lf 10268876947) (lf 3391845) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 14630748250) (lf 11745452199) (lf 11745452199)) (lf 1044945627757707400) (lf 129758144315562)) (node (node (lf 1286173) (lf 11275378728) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 16040714439) (lf 62129856913457)) (node (node (lf 6644129827) (lf 10201735192) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 122060556427466) (lf 3293443))) (node (node (node (lf 1679533) (lf 3195197) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 128655075131446) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 127558852591782)) (node (node (lf 118207768879251) (lf 3178861) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645491191824) (lf 139653681234026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410282221763) (lf 68726792429645)) (node (node (lf 12684894365) (lf 1089636) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 774711505958748292) (lf 14630920282) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738356211743) (lf 1810589) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 109961363914776) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 126456722931776) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 66528037642281)) (node (node (lf 101715094462601) (lf 3424633) (lf 101715094462601) (lf 101715094462601)) (lf 3959840803) (lf 14027432139) (lf 69826438324303)) (node (node (lf 10671579287) (lf 1105972) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 14899929286) (lf 68727731888189))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 119858042454056) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35737953509409) (lf 6913024067)) (node (node (lf 5570256915) (lf 3342681) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 14362116182) (lf 4228259887) (lf 4228259887)) (lf 5436416069) (lf 109412288176133265261609002)) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 7449731147) (lf 131407411994799)) (node (node (lf 10805813401) (lf 15436144742) (lf 10805813401) (lf 10805813401)) (lf 68723839311931) (lf 51133398278219) (lf 140203706269886))) (node (node (node (lf 368645) (lf 3506485) (lf 368645) (lf 368645)) (node (lf 8560081976655523119240) (lf 15704342580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 61029808365607)) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 16107044964) (lf 16040452263) (lf 16040452263)) (lf 50033081294923) (lf 68727060930667)) (node (node (lf 6241361947) (lf 12214902838) (lf 6241361947) (lf 6241361947)) (lf 104465886920854) (lf 62127843434569) (lf 13577312605488510992432)) (node (node (lf 11476983971) (lf 1187892) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 122060489179290) (lf 3482023))) (node (node (node (lf 647185) (lf 3211583) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (lf 11953940561512800755716) (lf 66527500755045)) (node (node (lf 100615985488019) (lf 3162479) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 1015928) (lf 106114751783081) (lf 106114751783081)) (lf 129206509461699) (lf 132507057873101)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 6107586579) (lf 811091)) (node (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 69825364451407) (lf 3326223))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 983057) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 14967070935)) (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 12483067962) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 918844288368394372) (lf 62129454243881)) (node (node (lf 7895918115861830975622) (lf 3408241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7084346957107568115856) (lf 1053962173398221003) (lf 1957999)) (node (node (lf 6375612447) (lf 1015813) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 14765555860) (lf 206716307046456))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 128653061865496) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 9371950412022486253726)) (node (node (lf 663569) (lf 3293515) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 828746454143238280) (lf 3219847) (lf 828746454143238280) (lf 828746454143238280)) (lf 33538661834789) (lf 14832738501) (lf 110621361574202983892762670)) (node (node (lf 14966841503) (lf 12885426183) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 122060220711062) (lf 1711436585126035516))) (node (node (node (lf 1368199) (lf 3522861) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 11275272232) (lf 128104447402149) (lf 128104447402149)) (lf 12953575613) (lf 59930430972003)) (node (node (lf 84672462880915) (lf 3277149) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 14362312790) (lf 4228243495) (lf 4228243495)) (lf 114912455614601) (lf 131407546245323)) (node (node (lf 120409073885339) (lf 1089543) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947542) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 2617548835) (lf 983047) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 104576584825608357357961242) (lf 17047617728))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 102266795671606) (lf 58827831877675) (lf 58827831877675)) (lf 6644392003) (lf 13208364209366475784230)) (node (node (lf 47832446984211) (lf 3539303) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 58829979639883) (lf 68726792478797)) (node (node (lf 6241361941) (lf 13422362629) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 14027448521) (lf 16175194321)) (node (node (lf 29140078370853) (lf 12885426193) (lf 29140078370853) (lf 29140078370853)) (lf 105565801250972) (lf 1567320846287601692) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3211543) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 17046683665) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405471) (lf 14967038159)) (node (node (lf 1695889) (lf 3539267) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 12483231802) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 66528037642341)) (node (node (lf 2214797335) (lf 3359091) (lf 2214797335) (lf 2214797335)) (lf 3691421747) (lf 7315497035) (lf 62129856897103)) (node (node (lf 4228112407) (lf 1187847) (lf 4228112407) (lf 4228112407)) (lf 105565532897448) (lf 6376054855) (lf 8389615675))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 1810641)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 126457259802696) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 131957033582760)) (node (node (lf 32437673631771) (lf 3441021) (lf 32437673631771) (lf 32437673631771)) (lf 31339638464533) (lf 1695823) (lf 132507192090799)) (node (node (lf 35736342732825) (lf 14362001415) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637226) (lf 8120770585) (lf 1720444884832075838))) (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 12482723892) (lf 128104984289445) (lf 128104984289445)) (lf 12953559217) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (lf 1044949476249747652) (lf 130857723322570)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 14966972619) (lf 1974385)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 122610379350171) (lf 3219847))) (node (node (node (lf 1417349) (lf 3440955) (lf 1417349) (lf 1417349)) (node (lf 10994736881380318609451) (lf 119858981978166) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624729795) (lf 130857454854342)) (node (node (lf 84023517546408279848181766) (lf 3441003) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62126769446953) (lf 131957099724906) (lf 62126769446953) (lf 62126769446953)) (lf 113813212455107) (lf 62129722662957)) (node (node (lf 12684861595) (lf 14630469637) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 16174948557) (lf 16175145169)) (node (node (lf 88253503491431971867082756) (lf 14362001425) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244511) (lf 14832853197) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 100065759117336) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117047) (lf 17114587295)) (node (node (lf 1433759) (lf 3293509) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 117660629778496) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 66527500738601)) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 6241755205) (lf 69826438324327)) (node (node (lf 10805829787) (lf 11274616839) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 52232641470487) (lf 8255266907))) (node (node (node (lf 1613957) (lf 3375401) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 105564391079976) (lf 31339370061861) (lf 31339370061861)) (lf 35738356228145) (lf 6778806339)) (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 13422788680) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 61030211084331)) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (lf 11363446580124630417428) (lf 7449747535) (lf 140203907735759)) (node (node (lf 10805829785) (lf 819207) (lf 10805829785) (lf 10805829785)) (lf 104466155389082) (lf 1794139) (lf 17114718399))) (node (node (node (lf 237585) (lf 3391797) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 14630469684) (lf 128105521225897) (lf 128105521225897)) (lf 7121298999747529801888) (lf 13134568226422339960868)) (node (node (lf 10537312403) (lf 3424613) (lf 10537312403) (lf 10537312403)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (lf 1044949476249747592) (lf 130857655943338)) (node (node (lf 2214830107) (lf 425989) (lf 2214830107) (lf 2214830107)) (lf 104465954168982) (lf 16040845519) (lf 62129856716849)) (node (node (lf 87650737709102135901454371) (lf 11274616849) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95507501207548606221221916) (lf 999920078253801626) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 131953610063926) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 130857387475110)) (node (node (lf 100615985504407) (lf 3195245) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645356941328) (lf 16107110512) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 5839151171) (lf 1007715)) (node (node (lf 92370051022980) (lf 819217) (lf 92370051022980) (lf 92370051022980)) (lf 69823350956087) (lf 1826911) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 140202699612367)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 90673421238059478307651620) (lf 128655746220096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007083520195) (lf 62129453998121)) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 13758980293) (lf 69826438324271)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 122060220711062) (lf 68726792364093))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 11275108392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568176) (lf 6913024035)) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (lf 44535120437257) (lf 109411845445267746617638954)) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930791) (lf 6375989319) (lf 140203773485263)) (node (node (lf 12953329821) (lf 15704342535) (lf 12953329821) (lf 12953329821)) (lf 33539064504365) (lf 51133398278171) (lf 2089201))) (node (node (node (lf 368669) (lf 3522869) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 16107044916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 13208364209916567371846)) (node (node (lf 47830433718291) (lf 3408231) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 983140) (lf 16040583343) (lf 16040583343)) (lf 50032947060803) (lf 62129722712141)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 62127843418185) (lf 13577312605488510795824)) (node (node (lf 93469629776035) (lf 12214255633) (lf 93469629776035) (lf 93469629776035)) (lf 105565801365676) (lf 1810525) (lf 3547567))) (node (node (node (lf 253959) (lf 3277119) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 57731273498697)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 17046683768) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 1810629) (lf 811059)) (node (node (lf 30239321546787) (lf 15704342545) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 69825364451359) (lf 3391763))))) (node (node (node (node (node (lf 286727) (lf 3227925) (lf 286727) (lf 286727)) (node (lf 56628003266595) (lf 1187960) (lf 56628003266595) (lf 56628003266595)) (lf 96114251527134608856825886) (lf 14967070927)) (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 66527500755017)) (node (node (lf 7896026205551422750854) (lf 3441009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8855234388183685070992) (lf 1679437) (lf 62129856929895)) (node (node (lf 2080595991) (lf 1089660) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 1761367) (lf 8523849851))) (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 1827037)) (node (node (lf 1187977) (lf 3342667) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 128108608430249)) (node (node (lf 828750302635278472) (lf 3375485) (lf 828750302635278472) (lf 828750302635278472)) (lf 29140480991253) (lf 15906480325) (lf 132507192090855)) (node (node (lf 8191210140627843104918) (lf 12886007872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 8120885321) (lf 2089087))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 11275305000) (lf 97318121824393) (lf 97318121824393)) (lf 12953575609) (lf 57731139264549)) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 131407546245291)) (node (node (lf 102815008776339) (lf 1106053) (lf 102815008776339) (lf 102815008776339)) (lf 11437233557518980268054) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 2885984291) (lf 1106040) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 104576584816600607743361050) (lf 3162371))) (node (node (node (lf 1417361) (lf 3178809) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 105565330604086) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 131407277777095)) (node (node (lf 47832447049751) (lf 3211625) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416605737) (lf 15436021862) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 68726792478765)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 132505178595529) (lf 16175177961)) (node (node (lf 55528357437477) (lf 12886089792) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 1810651) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 17046839422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117051) (lf 17114587351)) (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 12483264570) (lf 7315234859) (lf 7315234859)) (lf 56630151012419) (lf 62129454227529)) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 5436448837) (lf 62129856897071)) (node (node (lf 6375596055) (lf 1105937) (lf 6375596055) (lf 6375596055)) (lf 105565532897432) (lf 6376054807) (lf 8523833451))) (node (node (node (lf 1122437) (lf 3211559) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 11274715176) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 122060556337312)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 128656283091016) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 128108541313192)) (node (node (lf 50029725442067) (lf 3473789) (lf 50029725442067) (lf 50029725442067)) (lf 33538661720085) (lf 5436465227) (lf 140203907735783)) (node (node (lf 10625473221738958618640) (lf 14362402902) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 104466222637210) (lf 189121771929624) (lf 1720444884831944766))) (node (node (node (lf 6198790635083801870468) (lf 3326257) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 12885426228) (lf 101716168319113) (lf 101716168319113)) (lf 12953559201) (lf 13134568226422340206628)) (node (node (lf 10182728842672787832836) (lf 3195235) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (lf 936859236700815496) (lf 130857723322538)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107859607) (lf 16040714443) (lf 62129856946281)) (node (node (lf 3422871587) (lf 17046757502) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 121510733373595) (lf 3227907))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 12214632502) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 130857454854310)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 15704457322) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 14832345243) (lf 14630821978) (lf 14832345243) (lf 14832345243)) (lf 35737953542185) (lf 16174948553) (lf 16175145137)) (node (node (lf 88255274378863047984037892) (lf 14362484822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956091) (lf 14832853149) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117039) (lf 122610245099727)) (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 84122774184073) (lf 3375481) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 7315497029) (lf 61030076833871)) (node (node (lf 10805829783) (lf 11275395112) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 12617996332616565440534) (lf 8255266875))) (node (node (node (lf 1105927) (lf 3408169) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (lf 35738222010417) (lf 6778806307)) (node (node (lf 5570207763) (lf 3178841) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 139651399532616) (lf 3288719403) (lf 3288719403)) (lf 4899528773) (lf 59930565173291)) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 5302214727) (lf 140203773485287)) (node (node (lf 12953329823) (lf 1106020) (lf 12953329823) (lf 12953329823)) (lf 1548349) (lf 52233044189259) (lf 17114587327))) (node (node (node (lf 368657) (lf 3424565) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 819252) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 1892455)) (node (node (lf 10537345173) (lf 3457381) (lf 10537345173) (lf 10537345173)) (node (lf 16040452267) (lf 15435874404) (lf 16040452267) (lf 16040452267)) (lf 1044949476249731208) (lf 1941613)) (node (node (lf 1946378261) (lf 1089588) (lf 1946378261) (lf 1946378261)) (lf 101167352037526) (lf 8781650092566125297862) (lf 62129722695729)) (node (node (lf 11208532131) (lf 11275477032) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 122060556427418) (lf 3350935))) (node (node (node (lf 253969) (lf 3309885) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 12214796342) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 1908841)) (node (node (lf 118208171548823) (lf 3309933) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 16107143280) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 110016382146554406048989228)) (node (node (lf 14832345237) (lf 15436128358) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 5839151123) (lf 1007699)) (node (node (lf 94569074278532) (lf 1187940) (lf 94569074278532) (lf 94569074278532)) (lf 69823350956079) (lf 69825364451415) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 140202699612319)) (node (node (lf 139273) (lf 3457353) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 131954281152576) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 66527500509225)) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (lf 92484965266054652776169490) (lf 14832738507) (lf 69826438291535)) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550600218) (lf 14899929238) (lf 1711436586065690716))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 126455112319016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779568160) (lf 7181459523)) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (lf 5436416009) (lf 109412288176133265261412394)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930775) (lf 7449731143) (lf 140203773485231)) (node (node (lf 12953329817) (lf 15704580202) (lf 12953329817) (lf 12953329817)) (lf 33539064504349) (lf 52232909905995) (lf 17114734785))) (node (node (node (lf 630813) (lf 3359031) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 983092) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 13208364209916567371814)) (node (node (lf 30238650343447) (lf 3424615) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 1015908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 68726792478821)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 35737953558581) (lf 12396576851988690042896) (lf 13577312605488242360368)) (node (node (lf 1351717) (lf 12215001142) (lf 1351717) (lf 1351717)) (lf 105565801365660) (lf 68725718605901) (lf 3383707))) (node (node (node (lf 385031) (lf 3350935) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 13490495683) (lf 57731273498665)) (node (node (lf 118209782145171) (lf 3309935) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766697) (lf 17046683772) (lf 106114751766697) (lf 106114751766697)) (lf 129207314768067) (lf 131957302051020)) (node (node (lf 2214846491) (lf 16107217008) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 14832672917) (lf 679987)) (node (node (lf 56627600613411) (lf 15704662122) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 69825364418639) (lf 3473683))))) (node (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 1015825) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405495) (lf 17114587355)) (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 128655343566906) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 66527500754985)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (lf 8855301943827497320592) (lf 5167996997) (lf 69826572574827)) (node (node (lf 4228112411) (lf 17046683653) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 6376054867) (lf 8389615723))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 10201530392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7084410014100092207262) (lf 1827025)) (node (node (lf 1319057) (lf 3178833) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 132506789159081)) (node (node (lf 828750302635262088) (lf 3391869) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538930286629) (lf 15906611405) (lf 140203907735787)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 5839069209) (lf 69826438225983))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 139649252048936) (lf 128104984289447) (lf 128104984289447)) (lf 12953575585) (lf 59930162520101)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 14630551642) (lf 7449600047) (lf 7449600047)) (lf 114912455598217) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 1187845) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835849238) (lf 16040730831) (lf 9372026984762097385646)) (node (node (lf 3422855203) (lf 1015815) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 104576584825607806998102042) (lf 3187075))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 109963377180726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 131407277777063)) (node (node (lf 84022336846697872777953286) (lf 3359083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 15436054630) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 68727060930661)) (node (node (lf 10805813403) (lf 14362001413) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 16174948559) (lf 16175177937)) (node (node (lf 55528894308389) (lf 13422362641) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 14832853197) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 92369177608216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372719) (lf 14967038111)) (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 62129454227497)) (node (node (lf 2214797333) (lf 3424627) (lf 2214797333) (lf 2214797333)) (lf 3557187619) (lf 6241787981) (lf 69826572574799)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 105565532782744) (lf 5839052823) (lf 8523833435))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 100066832859176) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 6913040483)) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 131957033337000)) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782372) (lf 5436465223) (lf 132507192058063)) (node (node (lf 10805829789) (lf 14630469639) (lf 10805829789) (lf 10805829789)) (lf 855787295844155546) (lf 189124053745688) (lf 1720444884026638398))) (node (node (node (lf 7379382255801213173892) (lf 3309875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 13422362676) (lf 128105521160357) (lf 128105521160357)) (lf 12953526433) (lf 13134550210374361710628)) (node (node (lf 86321931657363) (lf 3375461) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 14630715482) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 14966972615) (lf 62129856946225)) (node (node (lf 6644097059) (lf 10200743953) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 122610245001371) (lf 3260675))) (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 100615582834835) (lf 3506539) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494582086001678942224) (lf 15704490090) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 10805813397) (lf 819205) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 8855378520966094717072) (lf 16174948529)) (node (node (lf 95119098552483) (lf 14630469649) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 1810637) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 140202699612375)) (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 12885721152) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 66528037642313)) (node (node (lf 101715094462613) (lf 3408249) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 7315628109) (lf 61030076833839)) (node (node (lf 12819112095) (lf 425991) (lf 12819112095) (lf 12819112095)) (lf 32439015923739) (lf 122609976533143) (lf 8255135803))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 117659019165736) (lf 57727649128485) (lf 57727649128485)) (lf 35738221944865) (lf 7181492323)) (node (node (lf 1812127763) (lf 3227993) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 5436416071) (lf 109412288176133265261609034)) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608667668) (lf 6375989323) (lf 131407411994831)) (node (node (lf 106113677893785) (lf 15435874311) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 52233044189211) (lf 140203773386943))) (node (node (node (lf 630801) (lf 3473717) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 15435874356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 61029942616103)) (node (node (lf 702645114753925252) (lf 3539301) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 15704342628) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 62129722712165)) (node (node (lf 4093878299) (lf 12214255621) (lf 4093878299) (lf 4093878299)) (lf 855785096552431766) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 11476967587) (lf 426001) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 120960977551514) (lf 3449251))) (node (node (node (lf 385041) (lf 3162431) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 12214829110) (lf 102816082649251) (lf 102816082649251)) (lf 11953832472922519257092) (lf 62129454243941)) (node (node (lf 118209782161559) (lf 3342701) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 110016824881924623630434348)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 6107586627) (lf 1007667)) (node (node (lf 94569275629700) (lf 15435874321) (lf 94569275629700) (lf 94569275629700)) (lf 69823350956063) (lf 52232909938719) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3522851) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 10201366552) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 140202699579599)) (node (node (lf 270353) (lf 3162443) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 12885884992) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 108807456308923179341512744)) (node (node (lf 720660063086346376) (lf 3539321) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538930286643) (lf 15906480331) (lf 69826438291503)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 94905178115550791936065562) (lf 14430027926) (lf 1711436586065690684))) (node (node (node (lf 1122439) (lf 3244331) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 128654135607336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238511067168) (lf 7181459491)) (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 131955757547606) (lf 4228243499) (lf 4228243499)) (lf 99135754491495030974873608) (lf 109412288167125515646877738)) (node (node (lf 102814874558611) (lf 57349) (lf 102814874558611) (lf 102814874558611)) (lf 93694038668630720082395158) (lf 7449862223) (lf 140203773452495)) (node (node (lf 7084274890716363292816) (lf 16107044871) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860085) (lf 52232909905947) (lf 2089153))) (node (node (node (lf 630829) (lf 3408183) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 1015860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 13208337187768711561254)) (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 17046683748) (lf 1450033) (lf 1450033)) (lf 50033081278531) (lf 59930565189709)) (node (node (lf 6241394717) (lf 12885426181) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 114912858317001) (lf 13577312604388730732592)) (node (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 864795044787617948) (lf 68725718605853) (lf 3211529))) (node (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 117660227125306) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758931139) (lf 66528037642343)) (node (node (lf 118209782210711) (lf 3342703) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833321) (lf 981897982156300482) (lf 131957302050988)) (node (node (lf 2214846487) (lf 983045) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 1810581) (lf 1666398938913718322)) (node (node (lf 30239724216359) (lf 16107044881) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 69825364418591) (lf 3490067))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc3d54c4197021ea2605cc7f0f59249e3818c4091bb31243d448b1940a282431289f50bb627c43c4892719162804373879d1256246c46e80a9014a1a2c45889ed187a31844f289dd0f7e3114506859913a212141bf8bc913aa16ac4fc8c0b180922c64fa80ab014e249c6458a011412176c4f887890dce1e74495891b11620d6c05285710b4a16a44f489d1024a049c06c857d099a276424283710b2a27942fa87bf1419322e3e089e5140a30ce1b889d8924f281449386750156029c4f88a090f1227d405285db18661a4448c86790afa27a450089f909a61eec24284a1141a27b42fa857119121e74495891b116216542d480d9023e2742644c0ab01521b5436e87710e4a27f2493c9f114121e244fa85db140a27643c18919122e280449487c1124e301c4f24c87842a19b2642cb9b0f05320e2d589d099030f941a84c5387ca0fb46294c7f97021e0a63ec4a70b31241e484890698f712ec1204c7987da1eaa63bc6d718eb18c43264b4d86862d341a047f38fe60212604c37f18122752639c7870db21e72638cb5b0d7131be373864a98db1e2c1df87a0906f1e2c41b4c6b8d4227e431789f492332c3c373891898d32dac4924c678eae24ce4998c65926a2402631c69313e931861b189d898bf2f9c3d04c5d97ce1ea2619c0ab014a19d43488c3298b724643c14c598e0a18dc32d4c5786160cba617c485185d30f605380a506b60d9c1be8c3d13b931560f38b6898a70eb44f04c51845a1d62616c78d1859313e36a864a989b080c32e4c4b868224e4430c91b10c1312649c8c4792362372622c0a7014a310e07b8385024931063838c3f8d9627f261ec9d1187703dc0924c39879230de0f38336986b12142664c3389aa27a2618c2eb0eb130be381865a985b1c1c3d44c09815202941ad836b181130ae5a8864c985308843384c27927a221621e87db8fb62212612c7130cb5308e1898342962f2c5c4694c218e26197260fc4750c9530762b987c698371e1c36e879e983318c436b868b0c951f2649187c88fe31fc40424c1786160d0a60ac6c10d72142c2734c138f0e1b745924c1181960cc2607c3b7087930361b8830d076e0cba605c6a513d12c66352866a8fc71f8c030491996322462604c25d0436277259cc6a506fe27523e3c7c71671301e1e487a0913f021439087f7118e23f21eec921113d0f6e1ee806d07b51f763c287a1124a1f744998b28980b0e0c601c21b04b930063988bff843e19b25fec38306a12fc62548bf097f70e245fcc1bd02492fde24f866a91931a84336485b90b623243c14bf58f1e1eb244ec90911392fce305849d0b412fc6397866a97df07e41a04bed92ee1b744b74beb83f219b25f4c79d17cf2dfc4924be587e61eb25f1c91b116122b649a88ac97c30bac1204bdf96d6233a5eec97316ee25ba5edc085080621ee3fa88fb10f521c6491887097b3122c32d4bb58a622ed2464c7db123d1fe646487d5810a1f543fc4bd7877e0e6a5eacbcf0f512f4e38e87a897a30c2c19948398fb620e25e7cb7f119d2f365e587a096ef00ac0148b7697972c5c42a4bc98e122f1e317865a978b18bc32f4bc38c5e1c2433b865c9783101c1a94bbf843619b25dec41d075920d64688834977712843354bb985ae02625dbc85311012ed629987a8976721bc1ea48539252214a5d8c6030b39234649488d090672cbc4194b8396221c245c14baf89421682331c7130cc5217642e893510fd1f5e3eb8918975b2114407c921101d2eae48c891b11052ea63d6853f0f5520464918810974f1b9c33b8b68974b1c3c3d44ba3923a237c32e483787721e823ecc7d9106d2e8630a84fb0bb12e7e2f987a8973b1e845cdc917173324a44934b9796fe21425cac60f0b392e4e5978850972317cc2ce4b8f8c1a16725bacb75106d2e3627e85d8971717942ea4b898fb6216a5c3c9171252214c1994b8591aa215a5c1c7ab170324545bfc93512652df65b5891496f7246448d890496f3122432d4b778c5e193a5bac909123920be489882e90cf1f744334b738052009c1994b718942167a5b7c4a10ce1226e489889a969f2d3c4294b6d861a0efc1974b6b926a23625b4c62f0c992d9e185893312721f743eb885110fe2184198843d02120d0a446c89f124222325acc55116b12d963a0855101312d8e13e86d296c318c436b86b896bf18c436e86b696bb18c436e8b250d6e2d6e49288e7926a239a5acc2db01312d5e31886c096ab147c151807296a7147c2eb4b5191a22d3e4948916969b03940718b1e91bf242446f4b4b884218843dc4b49875a068c2ea4b47829617525a2c40b075923563ec88d49687037c1a14b4184060d0259fc6cd0da60abc28f8072967b0b5c0ed47f18fe21f9603087cb8f961f9259dc7050cb92ce63e2800c966f13f43684b35801a01843e289210fc52cce1a08b31922a2cbe49a885c965b1a2c3264b2b89f6186c2e84b2987f21eaa593c6e7164b0f243cf4b2389421662590c4f708d92c7e1038209163b003404287c912461fc258dc7f101092c663ce8b178fae24aa58ac38702492c4e07b859e962319fc3c14b0f8d161e0a586ca570cfe296a585c37114c92c26532837b145d2c1e53385a514d12c165818a6506e22922581c36306ce2932580caff15b62b9433b8af295ff2bfc56a867f15b12bfe33c868b15c5) (ReplayFast.packedGroup 6 0x2a3a4dcc481099926d623e84cc9363068408249ad8d1e1a6456d49a9814a01424d2c6d90dce2b5a4d0ca43151629744c28ada933b03f41a949998f121e2c540499588d211fc4b649918f1631b43ce898d8dce29524c2c3bf0f161b9c4a58bcb0f3d25e62eb896d00de05324bac045008619ca4b6c6cb053e1c020f8c1d703e1257634c87829297079c5b64945861a0db40f3832e928313f4236429f8d960a8c36941f1853e07c249ac1e516d124a61858d22924719f45c249218cee2f22010c97d0041244e4b4891292232584488490f92b2243a486c9851219242e4c0890a91f7262447d48f392f223ca466c9651199232e4aa88ca918f253446348c192ea230245ec971117922ee4a888ba916f257445b48b392da22ca04cc94b0131228e4a488a2807f00b401f4035928600d243ec02310f900c60188cf092370b246904051805a0142026c02d0099013e016804e804b027401b80248133251404c40198032026200bc0170131005600a8098804327040104913935a0082488c9a50041243e4ce8020921b2724010490b938a008247dc9cd004123ce4de8020919b26a401048cb93320082463c991004123064dc8020917b26d401048bb932a008245bc9a1004122ce4d8802091472634010408f811e0082046c08d0041011602280208087010c010403f807e008201ac035004121f64a0802081230244010404180820082030c87d00c1003643e800c909b21f4426482990fa20a2042c8c701091f4646387d09143231c45147e991f61fa23e9c8fb0fa51f3e47d87ce8f9b244c3e6488b922622da412c91310492036489880c900b244c40247e192261f82320c9230c81222649188f2910f248c46048779246228241ec9231079208e49188229007248c401486d924221da41dc921107520ae490882a90132484404477f92361dfa434c929121902ee49480ba909f24a445e4843925221a23fec9350ff9207e49a88ba8537221c14d41d3910e074a0c8c8870321205e443886c8fef232c3fb47f591961fd23ffc8cb11651dfe487877e8ffb242c3bf47fb92221dfa320c8cd0c81119644584648fef2224232431d909e0c7214dc8430535074e40f81d28323205c0c840bb8ff602ea3fac7ff01751fb63fe80ba810b1fdc04247e98fea0212030c7ed00c11f9e3f380608fa71fa4030400d8fa600323e8c7d100191f3e3e7800c8f9b1f340064c698cee31a25b3c36116cd21ee384887a97bf18bc5ef4b1f80762c7a5aec78716b91f1601487c4996f18bc65b46638c6e198a65ac045197931561c28cb496cb19f462a4b29808a2d92074c03901d10bc605082f085df028417742f381420bca0d6c09f0359033601380cc8abb1e4459442ed81420bb20f5c02903d507b601481ec81cf00e407340eb807203aa106c03b0419082e01d820a841f00ec1074493807a124a24ac03d092911de01584768093028c2ae4025804a012223cc02b08f1349e3c28b249a4b1e143d54b5f8f0e2d7a678c29f19e134860548d20895f011425744ab808a12aa256c0450959014601f80508adf02ac2b740d7805e035a182c0a906090c0e0548302861302a418441bf814e06fa026c03f0099013e01f804e96b301145ac410180820402081c041020508960218224820b0104082430781520c1a0fbc03103ed08a60218228844f010c11344838066120a0fac03103e907ce01881f283e300c40f84ca78a36329a3e2c62f0c7218ec00681ed0f8a24844104d238ef60c540f5864c9a430a741834d1f80e20f8a68ec4fb0ba1346e25486729a3313ec36544b389661d5a68bc4fb0e6e1b2a484c04b09a523b648488ec9a2b176c2f9862c9a27012c0934d11865e215648d885491d324a44744d0f833a0eb2686c6f90df601ca3f7c7ef0109342e27786ca9a130f443d04d07858e0b141a04d0581960f441984d0382c60cc23f5c061118e1faa680c7d70f0533fe3c38cfd8db21e7a66accd50ead33ee3c2879e8f931f240064893918e224a67cc2ed0f9701843e588469123244c4484cf785720adc1a04cf584f60eaa679c3b50755223e491888e99e3075c0fa4cef8a661d7a676c1d9075533ae242866a99d324cc3ac4ce780960492672c7030f71338e103863b0cb933862b4862c90f71c2c386808510f6101266fc7130f51337613e83aa99b7185c3dc4cd980962fea632c6e70f3d236663288d899af1d6466ac79f19a72e6448146ff87660eac0b58b3e8dfb1bf403886fe912f248444b4cd18c9a194c3198476999f086c1a84ccd8d1e30c2665c31307f20e6a664c3ed14c9331e1108358998b1004661c5ff0f5933066338b28997f1ddc3bd8c910f5532f620d8b5899772d3c1974cb98892110c1a84cb78cf21e0c5be865e996b1044659c0f306a532c654383b9153532be1b2831307ce0d02486c90d0efd2ee60218bb8995b0c341858a62970b079c5c28c549957067c2d14ca98c5e18c457047ef92421fba5c2cb85065d329e234850097bf196c5ef864a91f3248447c4ca5861a0cba651c41d06b132861858b42993f1e1c36e879c993b1e143ce4c9b85d61d7a64cc6770c95234e48d88d29923324449d4c978616301c1ae8c9298d31e143738bc918d21e7264ac6370e263132649c92b10c20d0a431c88710c5324646f865a991f12142cc4c8d8cf227d263fc78d0f5522c62f288b0988b)) (q (ReplayFast.packedGroup 6 0x38ee23585490955379e1b68de698ef079c63b4e398f5230b43848ae0816f02dc5224e378c1e182c6d14e3598322f3c6164e3391aa1fea718c037007626cc0f3823c9c5f028c050875c9c5b1e441fd8e278e221eaa6c8cdab03ce27ca621c1bd188536067148791153a0fb46c887ad127224f442a8d809c4b012403088aa8b431b5c32540b78b4202dc3e14de78f220fb47128c3b9ae21eb205bc9a90f220c344e38a0715f22bd47138ab306ea245c48a885310862cbc5bf8d7b187616ac51481bd1c062b0c6218a7707f20d0c6a5855d03f62ea40c682c50e0e02140748841016e379a701c5a5156530ee713891516fe2acc57c89a90f22270453b85ab145206f41c28e0318762b0a701cab30b4a2be22d0ce030b421f0a714c37506da2a7a712c3b71afd379654c8b23152536063ed8d808b4317cc3c88af915ea389c1ba8699122e247448a885310861f645978b7f1c4a2ea43d587030e0e1c243888ae71c5228a46f28ac3094219cc2d081f901ee352c53b4de59b320dd450389c70be612c43c8830d0bfe17d43f98b1b15a21f8441e80250bca175456e812903ce37941d04e25920e17cc1fc8a771c4a28a47168d89158538b61fc8a7714520e140de87a707ca1a641ba85f30bea2b442f2862d15ba155c42d875d076a38ae16f84529c4b214c6cc88df11a21a641ba8983140e271c1868c111c522b9c7158de11c4a359a715c53b12422b72714c5f30b522c8c5614e038f22380c71487ac9b032bcc6c08a9c9c07380c714c9390fae389e57c8af506ea2572701c3ed15421e443d483fb07f20ff41f284b1138e281c57c8af514ee0dd434c87090e1e1e0c6f087f3122e24743f0882f0fb2380c5148025037a0e146bb82df08a60ed442d8adc9c07214c468869906ea260c50389c7061a380c712cadd03ce1ba4199864d018e36e2711c8910fcd38861e08e1f8dde1e7a628cbc30dce31445b4423f85760b1411f439d88220e7270ec63b03fa197270dc4690a36120a70cc88f0fca07946684e178c5e2ba26f9cdf30359385642a83309b8f1fac42083bf061a371a709c2ed0ebd38465e58c6c9c0b2f2c1984dc796da371c7024c918e3a12246488bd29c1f2e646da4e0d85ce1bbc3ac4e0b804e00a419a4e099b1229ca703c2610e061c4413488410fd61b344fd4e05873e077c13444958de211da230c4610929380e1b98c111af61f92700c3ed0f593736242846c87770c341dd8dcc92f325e46facdf50ba137fe40280cc9bfb20ec1344dfb95da18c456d4d81876e360236dc55b0db61d5a6fcc5c30a12171a6fbc4950b2937d60ce85d69be71fa440e4df1844619ca6f7c66b15a937b60b480bf01ad2cc634382030f062cc46a54deb861a0ef46814de98a2e1f926f3c2690741379613481cb0479304618683bd1821378e1e0879f051a0e626b4c7111ad137861fe83fb1635377e37989349adf0c4c6b7439d881e377218dc399073a0c6c09b4d539256249440f85c30b8204cc1ca85391aa61dfa6eec9d9002a006400b88ca830b061405b81369bb718bc33e864e9b8f061c6e34dd990aa21aa6ebc5e10fa6230a6eac0171175374e00b890a9ac7358c0664dd1962e1e7a6e7c71315c937360f183349b9703dc0914dc983be2cd26e3c30d1af60cc43e980b1102a04da6e2c269073d370e3188a589b83296c3848a569b7f29643838a5a9b7b1a845dd4dbb894219ca6dcc6350c661f226dbc1d904fd36d642f893706861eb45c8c0d9172136ce55183e714f136c63fe88cf0c9936be46a864c9b5b08842548da29b57027405082409ab70aec162823a88bb117443440e98686341c6ad80e89b531c2454c4da795b21c1c56b4da584e61b326d1c019002a010a42dc1e70d26216c6524da191a2367e0f386529b3b152c6534d9b8e4a19aa6ccc3751af70c346bd4d978e1215726cac0f70241364e2bc87cc9b230fb41bd8c0a9b1f1bdc03088f69b1b27dc4db87f09b171a745544d8981ee16726c3c63d1b0b15dc4344d83840207f458e4c4198821e0a6c0cc0d046e10ea6bfc2eb087535f607b83529af70eec6bcc1e3065d35de120823f0386083a6bac5790aee04c458e4d7387ba1f8a6b8c7db127935be1fc83429adb21a46b5c9370f5135a6170875c9acf0ff41fd87f08f9f03343e788069acb04cc59a4d63900a1f9a6b0c0b70b8d27c64f88019002a005c4594d5f861a21a26aacd55026935763c8879715a5356e40687f29ab321a449b4d578c5e21a26a9c6331aa52e5e1f68945172e1eb26aac8111635354e31a8b1c9aa335441bd83711459354651983751499353e6a7836906ea29226a7ca2d06c628ba4a2c3b7128935363c8878f1501352e18983409a9309bc3674d478c3e188400c45458a8a153c2694d4587ce0ee421d4d4384fa1bfa6a0ca710dba29b269fc37f008e090269ecadf0d26291a69dc2d505b2076a69cc21f0ce534de13e8d0d0d9934d668686ca9a67025c2a586d3053e09fa698c6a10cd534be3c58787150d34b62a7854b08d934ae02280410b3d34a62a784ae99931e243c38aca984318dc61049c999922722691c3ed07f22992664c7ad138233225e4cbc91a432bc436e8ade99e31c1435b4cbd833a05325e4caf1138a2b7a5c2cca9139b1b7432549c994f62f9453149c58c62192a4d2c9a515d61b7456c49c187f21eb24dec78b0f0a) (q (ReplayFast.packedGroup 6 0xb8c68387589d1b0864745c2f905b93a2610b840f06ad3a1e0f483c5065d3a161ff8d070f553a0e13d86cc9d030fcc1a04c798f2231e273fc7251b7939f63c28c069cf715b426a4e798d26079c615cc2b0f0539de0d1819d075d39d631986350f8d39ce017802d1b9539c62458c589cdf1b9c0104e6d8ffa2492735c54b0bad39a637983cb0f4531d60f48c749ccf123c2488b1c9ccb050c2eb4e638ada134a730c467095d248e1d682a1076521ee18586770c5e2d944918203119e0f245b58b2f0cba0d141a0818b10f5397e3ab8b7b0f0539760c9862c9cb70af40e582669cb30f241b681e71cad324e1f9830b1926349a70cc0491c3222a2712c79f0f3a0f341e5850f1c49395e46988551cab1934729c77b065d393620e83aa9c67141c23b4c699c66192a628c635061e1dfa5bbc3cf0de61e7a44cc635061e21a2259c7850dce18bc33b870916ee1eac3d4818f1c9a12cc32d8bdf18d2236c623802b0a2623445cc890516d21e7c71787570eb2059414a87eb0fc62ed4218884b0fde0bb401d8233196e270a259c7090f0a2ddc3d486770c5e1b9c259853b18a2241448188d31732192c3ce84571ca622642c584929ca7144c44784769ca300f47284c518f0a1c245bb87a90a7612cc01e87ab1c9a063c33b862f0dce38bc3ab87ef114e314432588d5125a1e74727c50f0091314629d850d00912dde38486770c5e1e143738939126e24ec4698c471732241c5b4864b16ee2f0c628879d0f3e38bc3ac82950386144c15b81650fca1fac423882705da349c0f544b38e1219dc31787850dce393c3d489391276234c48384b30c95393e24584850be6393c38486770dce394c25b87569ca700f438486770c5e1e143738905120624044698b9916fe2da43258b770f3a1e7c3d5829508ea05947268e518fca392a727c59913d5393638486770dce0b0c15c8bc311b21d62080c1990201392e29d8e43831e2c6a720c34305860d1271fc0c706220cc259dc6371675382e34987829c0f005c00c80409bcf06f40934dc78bf22f4a6e2c7c1153d216e1ba885a9b2b1c9433641d183a20efc1f68d951c522a7c42d8a969b2b1f0405b4d7b8d3a1e0a5a7c5ab0b4e2b021ddc5f90f51035e05e80d683a302dc1f687c1154102de05b803714820eec0e8497983be0e62445cb4f066107460e88a4283bf0714144826883a3264c4a789d3077e1e4418681d10f5a38b45d485f303be245c445892b124a21544338399073604a40c487f3104a25e46a78377141e362451b85f5171628e24bccb0f065e071414481ec83a30efc1868939126e21545cc884318da1e7c710839907361bb437381590fa61fac6eb8807104e16ec3bf81d103da0cbc19a83771c7d0eee52189790f4e17cc1f68a3307f228bc52083bf0f2235ec1bb8a0f1b1228dc2fa8a39037a29042f2862d0aae0eec3cf892d120e1d5c6c0c68b14750eee1dd8a409aa7180c6c441c9839207b24bcca43148235ec1bb8a0f06b60fb451983f9145e0fec1fe83e51326253c4e9879107223604495892511a62dfc3d4870f0faa22e46ca84b114761a2c2d68dc512f228e42b88d5292f317944bc4dc5948228ec373899313a61e443d4870f1bc2223c1f68a3307f228bc1f2894f0722176c4bc8a391c9217740f48cd092f329043d48709147a30b451f870312a2275462a835306a203bc110822312f213ec6d14d95935228d462185a5146d36064458a409af7222c49587d7161e28ea445c3bf0f221e7c1ddc6e71475077e1df8791061a2e644218c6d0f3e38846c0839b0dda05646eb40518dce1d7a01bc0b7006e0eec02885f31af6077c1b9835f144e29d444585f51b122b02445c3bb00a217cc1df8791061a2b3c445892510ce0e6c0948b8a9b0317ec2fc83bf0f220c346368e210b6e17742ef839b0fca205c58d893d1c5935ee1dd80510be60fe453a81df06e6289c6c48ac10bea0eec0288373144e222c496890707da2a7c0de87a70be62b3c2f2862d0aae2b6c4d689a18dce1d5a445c3bf0f221e7c231c6e715b5077e1dd805107222682028c3bf0f220c341ba869912ba245c48e89151732214c421890716fe31b43cf8e211c160cbc7168deb0daa1bb436c81df00a20e6470387aa80a337ac18683bf1c161e443d38e2f0fc6371c41d85b71b8900de05b80510f2238a42318de71c862a7c4f1895d122a2dfc3d680370f51118e6c08af280a302dc1df8791077601443d68939126e1f5c5cc879f0dce118c1ba8ada88c70e44720405188c60d6c1ba8373144e06f451383f914ea0f941a980f71582280c4e18a0512fe0efc3c8830d15b626b40f386e70f3e24ac49288d310aa2dfc6cf8051066a11bc56780c50c8317942c144638722390c23189a08b6306f46ca4463930a1e444ae891516fe1ea44f9803687770efc579837510b62b6201bc70f0e1235ec1868b7307f60fe41df87910d32257448b891d17321f64636879f1bd61bb43a787e71ace20bc01b8d7680a315c41fd83fd0f221ea461687090e1e1fcc44583bb018a049c02884b10b610eee6f083bf0f220c341dd833503be079c7248c6d125624943bf881f0c82118c2e04e498bba177c6b34e47924a207c2e04e45902e24c2721c3911712247c720c95d134138fe099812f019936561c28d949c7b0b8c21d4c778982119c24147f98d1e31da300c7f90c01) (ReplayFast.packedGroup 6 0x134c73084d49e4f12bc792c46b0d953c8e78e858518a7282448a8b7f122e2e644f287a50156029c043806500c6022c3c283c91a4e39f460d83e30daa176c4fe862d0be6188c3d487ad0e06314c2e786ca9e3b1f0478e4f219062082a78fc6790f06322c78eca010966282278dc6d70d6d3c663ed843a9e2f09f43684f158faa23fa59ec6c3055a2cf437f4f13883e1cf43dc4f118572389a787c79d0f421bb41e187e29e1b0bac4ae8b7b0eb13c2e39c873d14de12cc53c4f098a4e05dc0394d938aee364a783cb71164606843058efd0e6236f26aac5c70b82061c0ac8d549e0b234c42a8e530c9d3c0e3518f01843219b277fc6f1183d100e1df83cf080621b43f14efd93ba005c00a8019121d3bee3d58ba903060aec58d4ed7805600a43294ea58cda19ac24d8221008939ce03088f70de939ae3238e529c872c3c5a88c189c6f39ac2ea4e0793a2005c00c8015118d372e185835d068136b63828a589b470ba43f8400f801e38da6bcc00f1c0d350e0078dac9a6f003c6d14d35801e34da695c00f1a85023e007808e9a1b003c69a408d801e0232020c00f0081024600780908087003c0214cbb801e34aa022c00f008925d600789748dff003c37f4ca3801e34325aac00f16a901ce0078072967f003c59f487b86be21ea4c4c525090526060b7862c92fb169446649718f1e17d43d449698a3613fa4b2c2a7060d25860b5814c929b003c4a6495586c60c2c65d878292a314c4721494d8e061c244ba88c080670f243d1402f8402356c32e402d8706101c6674023801e010c020830b061a243c65188b680270784187833280230e0c1ab400f92aa00cc4c0835b004600bc01680130022003c1b8837506ee24444a8894d1b9625a2019c981001e0044009890d0066179445987890bb625c44b0879d12561f5c705895112ca246401049658046004c008800f1d4a25942d285ab122625341c38e7292c325c4007801100262434373897d0f822584485800f00260044019890d1af226244b886e712fa176c73e8ed7125625443eb8ea50f061a444b24d799af225c2708ce1116d93b5e0078013002200cc4b8890b0d261e0c48b8b991dad3a0e39c8e829df31e7c3b9864c9def06640814ef58bea30b2779c6a3177d3bc61e281e9066d3b5e0098011001e176c2f28ed69ddf0b940f2823a9ddb0f342ef87a09dd717ec3d64ee981fe0d62773c3d101960cda772c5fd17a53b8e25980209d8b089c16c8ec49dc31c4c63f4edf85be1dc276ec4710c66193a76dc30f0f8d3b663c785f50f593b5e4868755116539ce73980229dab3b4412a4ed38ba2154c36541838302060c3d64ed1859a0c1a767c38501ee2f02766c2eb0792335a765c385037a114a6f3c78b0f3d06d60da862c92d325a42d48de712993b26416820a9d730b0c75c4ec7839a070c1974eb9856e10ea751c82f10913a860578b349af31b9c75c40238046255264bc19f032e047a5b3c3c51af125661e2832f12930a3c21d49438d4619b23aac789180d040613d83b281331f9c035c82503d901a629d865a804701ac0348ea307c6008c4c4800f002600445b389130c1a04044a689430eaa3a8c4b0895900d6004c008800f07ca0f9c45b83ab01321ee24a1c02f005a06cc07a811e8eab003c009801116ce244c01189891d46258448683c912b20c2c1ae89430f1222cc5d880d90686217c43088631732220c48f843b1d421e8c0098011001e1eec48580210eaa1e0a4a1c9591d4625840078011002624345b38913004626245c780d91d42325a011cea312c2003c0088013121a0f24080894d16ce2564185835d1292250c017802d07e61e14011834301b2047c0d3843d110621fc42a8b7f06621eac5d48eaf015e03a2011c785079225244a1802310be21845cc8853110624e46938e7d065e3af421e87ad0f562ea414b851702be0aec0c187f09d8b0b443664ec3905e0832760c2db08553afe13d841f07653af61e4843a9d770c2c1ae83f101ca0d0a6e4c1e31b913ae63dd897c981f0d741f38c0e81330b5404c873b0501383e3838c7e96cf25641858ea312c20d740098011001e24341e480330bb6179445987890ae2242c4b88c07125621543eb877f065e19143c141019d420402019c033005e160a320c7ad17521802080c0130022003c019802f02021904459410180260044007890b16ce3a8c4b0895907e62624007801300220f9c45b83e5020e01ac03485a912262e3c08083e307592d9e7078b671d7226225b3c0130022003c4ac8ea312c21e3c5f28b6707922432707c95900260044007830b1d4625841ae8eb913121e3c2fa8913121a383c73e4eb992b2004c008800f1d4625844868789192e036406f8b8f12253ade37387a29d473a8c4c04eb59c0a1e7a751c95512b21efc4c48ea312e13aa638c87ee9d473aa47514eb38a9219ca758c5390b8d3abe2008343031a1eb2756c6f11b3e144c3ce4ea99d423aa2755c0b102693aa63c2836312321f044be4e1f879e387a709c50f1c253a9e20080dd0685379e1c48de69d4b1a9c019802d1cf521ce1ea87d310e53a8e0098011001e2432750c033005e3a7e2ed85829bcf00bc0168de69d3b11642734e9b8fa621cc1e94e9991be24745884e978f063a563fe89149747080c1b48ba312b93a4e3ab84b70cb5057621f815d08753a4638187ae9d1f)))) (q (q (ReplayFast.packedGroup 6 0x12c12e4e3385b228160318a049c43018c3108d47002e005477e804300820d62201c3c9080521ee373887a806f08ac01b40b78f4a02da5c2c6b1170932861b08ca098eb1b8463a4e1980c605a40394e0181463862201c3d10805074611581d0806f1e9401b4b978f222e5a6f1c6e719ad2e8e3438ba29bbf00f47334dc78f16378a6c1c03b1b05324e1ae8c929b6f0dd473c4d8d92e636326c3c6311e3534fe3c88e0096cf0db45b34d378f16388249ac67d126934ce3c98d869997154c6994c8d8d3a34fa612c637184927863c589e0991719f46ef46818d0239c2641c7311e052546051895098d71e3c6e34c61807a392a4e0c7911381315e3c88cca988b1cd43394c3f87063a2261ec4591c6530ce1688db680cb15240324c2389a2150c26a4c0980c6005c00a8019118130160318017002a00644884bf797ee25d25dcc0c11ded25d603180150032005c4ba4b399486086c5724a0d81a2030a504c0631771281600b8d3694030fe46a549fd879227e61ae8c5693eb031c19949ed883a0d424f4c7e512a127963c583bf1d6927861df879e93bb09f436649d98792079c72c892b1df2275646a891d0f0527461098350936b0f9c611498b91a2214c72a4947887a110415c82ee924f0c2c1a248e38c6a070c32648b19e2a1c8a419c71f1a4a0b0c04d423d868a20cc11e40ab98be1eaa053c29305321102052c29105dd026e317865c811708840fb81da81130dec70540878dd61f8a033c36507e618bc33e82030cba238c46f886312763114740406588d612b2031ca05014e22c4055806313d218b40528087011602245068f370c4627d40328c3d18c227944ee8f1d188627e44e88b391811019603189e91162029c055862d0112022c0438a0d1e6e188c4fa8a090f0a17cc0328a010f82279403384850b2e12844fc8c8d196e1e0c0fc891516fe2f943d689dd07ca0d62033c0651402018c4f488b1015602240458a0d1e6e27d450480a500ce13344da84d308de13fc33a8c6b0eca1d843c1891711a2192c36e8c3e80cb018c4f488b1014e02ac31680890116021c5068f370c4627d450487850be6029403280670e9612cc587870113f224542508b7f136a1ea427f89268113282405388b10156018c4f4862d014a0224043808b0f761efc3038a0113ca27c461987890136135433a8783122e2e646ee8b2713e9026e3df89e518661eec50080a7116202ac03189e90c5a181c3d8808b00ce11bc23e84ff13ea25b472189fc80c7018c4f0809b061a276204dca050136320a3e5c15f0879026e5048a051316018c4f0878b116202ac053862d0be6026c49c8e011ea6283204dc09b13ba262c5028c331412018c4f083b9014e029442a87d70f961e0c093869d070e275204dc98b140a30cc504806313c20ee405380a507ce0c4c04d8d4511062154430834301b216ac4e887cb023d026e502809b0b4a27b23e5c0c50662276204dc06313c20c4c4c583e7140a30cc504878b085e22c405580a7013602240438947011616147a2862d141a1f0c2f98603138236d43a589f112722e6442188610fae20dc6f18cf71af617742ef87cb05dd018e7aa8a0514121e14031898b116202ac0538c0513da30f431685f30f5224e43eb8f590f0502a61e4830b0661018e5028a0900c627f43c38703131610bc45880ab0152029c31685a513da3d1461e8a0d0f861c4c4fc8c8b0f0635ec2d5867513aa27443b8866b0daa165c7964c8b94120224043808b122e2e646ee89f50dba349a031cf5719163d5c5028f5914121eec506898b0f06245c5cc80630daa349c4ec40639eae28143818f590f7628343c1891516fe262c21786cb14121e1445880ab014e021c03280630116019c3168f370be613fc3d6801d07c60f940a783ac9eb31a444fa4f57931610bc7a78f55941a28147a9c5a51e893d460b18dd69e9f1e943e1498b916228244c580ab014e029404d8089010e251c04589e50f7e1f045068a0514021e1434b85ab0b4a18b479b89d113da17cc4f88c4313ba31843c18917122a2e645bf87a90f5a3d0c3878401163637744fa8e1f12323d362ef85dd0fc93d2e7a18e1f0fe13d263ed84409e8f0d9c1a34da385c6368a377c6ef05d21d627a2c0ab014e27b4458860d0c593d0e38883ff1a492f861c18cce86f3011c1bc8be09e831e143d44f3f8f160ee43cf4f3d879610ea79dc5310a7e1d5a79cc4fd0ba12e065c08c7e9e6f02ac053862d0c0630144f64f35852610ea5efc6d717bd3cce0a583b09e631b743264c638dce318c3254f2f8296175a644cc490f55318e46a892d0f39314e2b88d591db1301662989f90b5227444fa88b1180a19d4345878118c628044ea87c113ca28243c28c891e5a036479789dd19262762797c0a9014a086c1c3825c9e5b029c0528089010e022c092811f070e03146ee89dd06160f2475a4f2387fe1c443d74f1f824e049405e810498a73c7c4fa4c058f4a16140458087014e02ac31686230b6617cc602891516fe245c5cc88d11e46314c4ec4f2b8c9e1dec1994f238b52274405480a701360224043894701161f046ee8a0914021e143738b770f5a1e7c64e83e5076a0f442298dd707123ab44ea4c058b0a02a405380a50112021c045878306b616a42d289d113d2049c09280d11bba04141b8837513ca27543528c049e3f3c7c79189d89e53) (q (ReplayFast.packedGroup 6 0x28241698dfd0d9a2964770870714ae232452d4dfd84a224545bf875514c20f942bf8a511db2294c2f28dbb033637741598a5f0f0a2ea44cb89d70f5a17fc58d8887107a17cc2e8812914aa245c4218b9911a21b543cf8c9d02ca178402f85131bfa1ac47b38a4b077229342078a4906260e8413481df0c6a19426fec51f0dfa329c280856d08d61d942654dbb8baa094448a8b7f0eaa29841f285f30f5a325e3c28a5e9303094448a8b7f0eaa29841f287031a4a297a2bfcdfd05b60b5c6dd8a5705a60b6c128891516fe1d5453083e514ba3b8452c86cd14aa19e42bf469d8be616622bfc0630daa1d545308251122a2dfc1f28ee114b2245c5cc88d114aa297c317864b0f0a12cc64e846f0f5a296c2ed85830be615b44c08ca284a3297412887830cea15fc50885a90b5633045288a4f1bfa0b6c52a8bbb0cf2295a2bfca5d04a21e0c2bf8c97149e1a5c342869d0b4a296c52b8a2d14a2320c6fe4f7b859a1dc26fecddd1ef6067c2ce4c978afe297412887830cea29545878e0b0cf2296c5168a570ada012c64184d51bba160464b457f94ba09443c186750afe293c2b18a551c1619e45168a570096127c269457f8cea1a5c34285a514b6295c5f88a5084a31d5452e8251012a025c6608a110afe10ac6fe806304a2025404b87550afe10ac52e8d51198228441ad8a610096158c52a8a5f1f1a127c52b84b314b61a9c26a85810902049c09181b9069e01cc17f825c9f1b1d5426986a70f853e2671a8a588aff29741288cc1142202541ad875514c215fc6a78f7f0c16166452a8a5f09523e222bfca5d04a23304508857f1bfb293c2d28a5117e7182c6c4457f880e292c52e8251198228441ad875514c20f945f98a51037a158c52a8a5f1bfa153c7c6834f0afd37f631687c10bb6179452d8dfd13213e363aa8a610aa619cc7c4ca5709663e163e08a5a8aff158c0de8121024a0d5406885810afe012c265862d0f821aac696822101212fce07b8bf2998316a42d58a51149e0e763058e8884a329741ce835b14ba09440d1819f032e16740928a510b4a293c0258d5118aa353a128c35b0eaa298452e8ddd14120b34128840f06aa354407b8a510b4a293c0258e4b04ba330452d425185a60b6c52e875514c229246a78b030812292c3e082509f031c4c52c4e4b8d4e392a7bfca5d14a216940de8a4f00963c7a128ca5d14b63e046608a4f04a23e0a660c6a51efd09460318a5b0f222974581878106b606f452a86a914be1b9c33984a71f0a32ec0ed81ef04a20494093859701aa15fc039862d0a32155c29086cb19821c1c52c4f8581a203c40904f818cda3dfe52b8a550966297a1ceca1106fa0dac526839d14913df61b58a489bfb294c4928b7f1db11d563da8754931b20ac410475594be1eec52d8755083a10942098423149637745268dfd0e7e3df47bf898d122d3dfe5268a5d0f0635441be8bbf14221a946c48ed59f06293a6fec7550826293421184251bba107452587bb14b6297c52e8a57161a37f446d891716220d6c6a8837d1422362452885a5149e158c0258a550c5e1b9c79f892b11a62e9c32581dd08de133424285510a92316432f8a5903f20a7c76a4dfd94b626365cc87a3931a3cfa3aac7bb14b6297c1f28a5d13ae254c4cb8a491f02245c48e8915123e23445cc88df165e1f6c7bf8a57161a37f47c28a4b0842107c2068ddd149a3e2452a862f0dce2e9c32587a30eaa144c3f388251f160d0432f8315062e115c3e64f8b8406081c0f5475594b61d5463985e5165629627c2cdfd14923e043dd8a5b14be0f944eb89531a961efc5264dfd949237f452e4f7f8f7e29247c08915165e2474483891717321ecc52e87bb14b6297c1f289d712a629345818d4b1496108420f8ddd1efe3e142548f829f130f2c174843a8f47247c3ed891717320f343e587a29f0f1f8c3f387ef104a24a47474f8594ba19cc0fc834701b2168c7c1c5a514a13dfe7bf852b13ae254c527849f0cd619cc35281f914aa28b41a086e719361ddc7124f7f9efe29727c0ca5d0f76296c3df8b03161e29527bfc6750d2e19ac24f8a4e9bfb1efc5814d4b923e1f6c48a8b2f122e210c5cc878b07720c4c41b8f3f1a6e352c1cd83990a2e056436c87e31d72072c6fe4f7d8cea29743358bbf093e28b434e8a4e9d5717142e081891d553dee305860f1bb903ee07d808c9ef324dc2ae40ed81da02327bbc78518ba32727bac7390e7a1cac52b8a611ee712cc52d4f71853a0c0a7b7c21717f93db663c8be71e7d3dae111866c9ed31e1c62e8c9e9ecf018c0a58143029213ec27a84fd1bba01cc46582791ec61b3416d8d3b05560eaa7b2c5ff0f5a062c2ca4f6380c613f427a8143029601cc59e808e9ec33cfc5f38d3e9ebf2dfc40f87ad0f5217041638539113d3d7610f81da939b18c44e64f5b94960c4c5244f598a3a14027abce6d0f393d5654181e714613d4e2ec85d102da05327a2ca890dce2a0a796c0c102991d567968f450dce295454b8755158d3d1652d8a9d0eaa2b3279bc063002a35e2796c79d0f12294c0198a949e3b18bc78e4c998c5e32626d6ca5b1b5a295a78ec65b0cfa19dc5204f1b842e0d4278ac06304f61bfa781c2751df305cc1f14ef78c3e3a2624e85989cf3018c00b8019002a2432738c6d50d962692733c19f16b13956025825e9c97) (ReplayFast.packedGroup 6 0x407e1df89e1203b39141cd501b8f7e2a6280cc21706b1405e10b8356a0270e1c80950158032128c6a34fb18e7e3ec2809c425202303cc1ab49438e5a250a807c4fd0d9540362538044a01703fc7f14ee99dd20d647b38fe3200a0102774c4251dd140261e4843ca00f0e1c4d4811e9fff3fec7ff4ff7895210442078ff6a00b129c339500387063f62800c40707593ffe0d1855305b63ff600a801911f53fee2a981a305b6005a7fcc0fd0b453fde00b8fee9feb1ce439b8f369fe71cbc3988f369fe320943f34f199e3224c27f7c4a7095200540224fed8442005c39f8d1a9fd7006400a801712250c1e12e825b054a0c1a0b7c06f02de15bc3164fe995522acc60d8aac9fcf1a943374fe588460d427f1c73f0e823cda6a3cd470b453f8620e87b89f1b18247c6498d8e560bec3b842bd83860af4144898c9fbf0e240de81209fbb0b2c1824ea98e363aa27edc38517813f6610d83549faf354c50f4fd5812e0254039814f09f63f4c18486fd05613f4e3b6876505613a862ea85d1028613d40394de987923ae421d832f12b208b44c6c20d131a07b232cc78507e6196431c8ea085270f243c28883125624e475e843d1a4e301c1498efb02be37a25dbc43b176e0cba7e8cfd1142e0d9c5094fd186fa0dac5324ea187920d7418587ab127224dc49e885510c22e643ed83410686301c592895906623b1c0b185171d413f3e34c8e5e9e9b1c4c46e8c209e1f1e5c1dc83ed106e3cfc21e843b0bba177c79a87e51df539263e08a929a6f1e5c48b891517322dfc7168f4d1a6e1c3c1dd4d3787fa34dc3cb8e490fde3c3a7a6c91516fe38b448b8b991a6e1e5c3d68ba90bf61fbc58d8f4d1e1d3f362ef87f09a970f9c6a54fcb84f2005a7e4c1a708793f1e48b87828ed71dac3164fc587b20f5c0394fc38c62306c36e8c709f83101c1a8489f8f562ea444f4f3585323cd24a4c29512913efe1b2831503f63a027dec7290e5600527ddc6cb0da20b543948dd49f733ee451d868715a93ee633c869314792cf656e86931489018e0318b3c9e13018c784400f80c6003a6bcc0631af1350e0318d429a6b018c69a4d2b80c634aa686c0631a19005e0318016802b018c00a401980c600626a3c0631a8d32d60318cb48dff018c37f4ca380c6328a594c06316512d560318b54809b018c026404f80c6013a5acc06316b101ce0318072967f018c59f4fb78d0e080c59987829f6b018c1d583ad04ea050c0394fb38d421cbc7d8c49f0cdd3ebe31786790c9517ae03185ed0bd601ca7d6c37116213a5618683711d2a2c42798c6311e613eae15581f49f532e3c30680fd01fe1ee42cc85511e6e2ecc16a83b302d6053a7d3c3871af93e961b78e3e9ba7018c00c8dd29f47018c7d186210c3e00527d1c0630c42187c00b8d471215399e57b83f31539352e1b38d4b0f05200e401881a9bab018c00c8dd49a1f018c1aa86711cce19b2669ccd30ead2ece20f83ab05aa1ee241cc1a31a1d00be1af82030cfa18bc0f3864f119e235c5b58b2f10722e2404d865f06820d14017823b065e0ccc29e818b052210c40b087ef17653e8603185ef0be201ca7cfcc4901353e762f585d69f373e6457e878915a53e663c2878f15a13e5e57a878515ed30ae3458c2a9f2b1b4436582d504fd22de0318017002a006445b4b4d86ce2d327c9c2030d12197a7c8c54908d613fa7c7c01f09f20a027c6c06309ea01cc2f4813d0ba92dbe3528b6e9ecf03f41ac4f5d803a040a796c7410f7136ee0cc8f2c8eab077415842518afe094448a8b7f122e2e643aa8a6107ca297c3c287ad0be636ec36a8c9d0bb63d7452c8ee114ae3d9c254854914a2174476c8a529ecf1d5453083e504a224545bf8a5f1a4a3d7452c870714b63b8452b87030f0a1eb42bf852b122e2e6446889d712a6265c698866b149e19d44648a549ebb297c128891717321d545308dbb0daa32742ed891516fe0f943c287ad0be615fc7ae8d1d14a53d7652f8251122e2e643aa8a611b761b5464e85db122a2dfc1f287850f5a17cc2bf80951db229442ce85991d12128c2a189890c5a160c223811302de06fa6ddc75514c2094448a8b7f07ca297c3c287ad0be63494381857f1b76296436584fb0a92294c76c859914a136ee3aa8a6104a224545bf83e514be1e143d685f30afe3b8452b8dbb14a63b645288dfd895216626ddc75514c20f94128891516fe297c692870714b63b8452b87850f5a17cc381857f0a56245c5cc88d113ae254c4cb8a55193e176c2e885491a6219ac52786751191260636c8a588aff15fc5278251122a2dfc48b8b9911a229743aa8a6107ca275c4a9899714aa297c34887851a4a2ea43d687030be6232452c89811bba0b4c36686d30a3e36ec2d98ed909fe294423585989b771d545308251122a2dfc52e83e50f0a2ea43d6899712a6275c48b88d117321a4469288c914b20b4c38186cd0da61b543cf8c9d0bb6059415985f31086294c2ea84fd1ec604a452583c11bae3bfc23a877b0c6618bc31a86530742295c0ee82691eba210446580ad0fa126060cd819f0eaa2984128891516fe0f9452f87850f5a17cc5c58a531db2167452848c98c62306c36e8c9f0e36193477f8165052a1f4c3f288c3163617ec2f0457f84a224545bf875514c20f942bf8a511db2294c4c085e514be36ec692819b1bba))) (q (ReplayFast.packedGroup 6 0x292a839c5d1194e150483950cf8f82421a7c0cf8114ad433653c836314c1413e31886dd209d432e30a90c58032005465d508b8b3a166479b80fd09460112843d0b7213a0f9421482db05ae430c2f9908b0c06025c86090ab08de19d482586731952421a860c4c12181422e84e90b708520b6c86180970c0617cc16b846f218a19d41f290631c6e42ac128908b06e21a9c864ca93218f169454850c58d42430433950c3812e329c2e850c188ce12aa85fc0c1020542f657790bb8e262b9a85bc7b5204e066c12985d1194e146c2a684690a82025c2a4848301220a0c26480c1028201cc85b90bb0f7e109a85dc19b20f2104c31681bf02460d2c1c390b98ce61aaa85bc76d0d4e1ef40f983db056142d60f982b0a167005401050b18c0a0062857c6051ffa006400a8dd311e622f471a8020a1272c2c53a835d153d2c2e5818b0aa0bf21843eb8783182e29d271bd06f1c6e424c3d689390fae1e0c82f50ad94123cdc2228354a14b2bec8528a60a0f302fc83c50ab9a5e2a343ca8aeea15303040819079024d168656e8aef0b422bd284cc9a50f3d42562598af2a1272f2457e508ba0c632a46a890590f06245c48a88d110a62dfc3d5905d20d61d565468a5f15422514522425384a6427400b907f0ea9421e4d2905b0f5a24e449b88d31732192c3cf9065952e0f2452a505b95be298457b8aa317922c5c5934755a12a409c1d28253194e17442f98143213a005c20c841f08120b3416983e508de19d48328755210e1aa4240807303de0ac23aac675211619d423784810d4e01cc3aa905aa11711bc831906f0be6180c85087ad12722c1c3eb8b030f05419684a8253213a005c20f840920de329c2e885f308320f9423786752126077485586a10d4a422c84c87ad215224e43eb9064a1574254129909d002e424c20f8ca70ba217cc20c840905b6007c1f2846f090601c485581dd20de19d484590990f5a41147388939126e234c5cc86531a4e2a5a855c6a303ed42a656d8afb15da1eb45e78f30a12b094c84e9095002d169e5588ac10b4e289a853cab3213f1694561509d8346066c2ea5095a0fe425284dc2eb152d425604982d705a642740ed81dd0036094c6538f53213e42541f2846f0cea409c0a6907902ce01b42bf81f70d4e093c689907d0be6418c301810306aa426c852cadf15e22bdc53c83631c85428e36c89e0a0db32a485087ad20da24e2850cab50b4a2b1284fc2db213a130469c509d8126007c00d848300de0534813508d934a423456e509b8f5a24e449b88d31732425c84ccaf915ba2bbc71a8af4a12f2694329879f15060efc52a5095a0fe094c65387b50ba1424e16b909184ee076a847c41f0842005a843d06f1952421c84487ad1272234c32589a5211b2bbc36b8af49fa33f443c1508b95f62b7c5788aa315ee29e41b38e42a0c32bf456f90612105422651d8ad515ae29b47708c491929421e5238afd15d22bc457b8a791792080c4678b6b167541be82a906ea10b28dc0448a92a107291c0448aa2a10326f43c88a8ca0ff0b6c16986cca0fb26f4837cfd515f9418e8318afa9c6f233c46a8b7f123a1eb43c18afa84a7094c83784c5012a006c71b814d02ce41ee302862c81171a94045507982d20532837c09504a6007c00d848300de146c0a6906ea0ef059c3164bd7861a2f5a83aca5714a229643408a4ea0e7111c31650718c6e1972837c6050ba541b64698c470c9e41a2835cca920cd41a656b8ab915aa2aa42458c24a0cf193c5c28a5903ce28fa129c60504a541966a78782a0bf2bb456d89cd15f13f563c2878d15dd094e1298e37074a1eec0a183a9003e006c1f2846f0cea174427684fb09061a8435387c11faa077482dcca920b2418c6a8905b15ba2bbc82f8ae6a0b732a43c18917122a23445bf864f20ba416a831caed15b62b9457c8ee1179e2e12830cb511791417e3278bcf1dc1373e6e78aeca0bb2b5c3898ad4a0b741543d5505995fa2bec5238adf1a42415e6db8a60805f2b744e38a0715ce291453b8a5f061600ba7a6c78d1e9932a66548ad70c6e2b5282ac7850f0e2bc2129c2531c6e41342e785410c5a111c3e1505395d6290456c8af314b618c46db505195ee2bac56c8f970c62413e3d68bcf0c95413630285d0a0972bd457e8af915de38d456e4c1995822ae455f8c19157941262d28a4ea08f0c2c1a0425384a60e9471b5045a08a2972129c61b081a107404a801f0036174427685490a82120c71b85990b0213241d481430c5a041403981bf02460e2c129824f056141165248a5b14b229545818e42a0870d6c1b183551df941062d28912a07f0a446eb503d993a1d5c81dc50f1bad40e658f83409dc73b8c45e50378a4e1b2a81ac07309ea3432819c19f03320eca818c19901820412817c679013640b65be8782a05723a446d502984021c5e38b865c9ffb005c7fe50279c6e329c2eb50258e521cac79b50238d160dc46428b26a0431cd43dc50158b321674254900d81ea3cda6b2c12f1ac935fe1bd8d7e9fcf12847f34fed96462dc4310861f1e6d3ba6077838e9d9b109430987b89c431b64766434f869e187c3da87b11c42088c1ac8ee90b2e34e21a7c34f00363fe47f68423084a3fba7f6cff90f7219a47b3434f869e1ee48058cc7201a168a1a7c423084a1ecc7f68fef12ea024480a834f0ce5) (q (ReplayFast.packedGroup 6 0x27363528d171c36120c88386cb1f3a01bc39c819d21f915ee8108d170c3a1ec462286cd05a225d2045c067211a42ac129846f0cea15ec04590bf21ea17cc82586090c0a180c65385d7139a1a946549115214a440487b911b0f5224e4469910d0c9643c288ac7452229443e58b89e0a1eb42fc2bd908d215611bc33a91070ba2175426484c50d4a135c6538ca9012a025c31687c308a2059c2278dbb029a0d4c00d90a50452440487b825503ba43d4475892b12721adc8878a8713c2296285fc57b22511d1610b835106b20e1c85f41bb8e820864339408b80ce1abc26086ab04a611bc33a9129204e06ec2f9819d0c0a44843a28223222e19cc6dd80c105aa01b4045804083771abc26284c10d561744653911f0c5a025404b86730f8606ec2278dbb029a0d4c00d8224a253181c828c7b9223e17427c4c6030b3127363548e1b211a42ac23786750ba217cc30486050c06412c3a290c1043219cc381912921a21ea449c88d3139a3e24828512b8b4a2ad2894cbe10f853dfe7bf9062a24f29b42598a72a24b2a648848aa1224712cc54e5045a1264112890d11d2149447e2a68ca6a207181400b502594f60fcc5314f95877e0e7a033c7c100cd0dae7e586cc80cf17941b5806721da1a9c03780710a36441c2eb8cbd00363e52033c7bb06d6094c88586a100ce1d847adcdf509ea05e4762c6090ba905e609e81471eb601ca033c1790e061cac7de87291c6640947fe80171baa302460288bd06b2019c77e41798d961b3427d84f51f96160476283db1dd22cc4881808f04de01cc0a085d50c5205e2774c35906a23ba4020511996a2376a581c5d11606175a885ce1b0d5a1c943655103802a375445b8dd31bba22f4827885a9eb736940464cad87ce29da5eaccad1eb52c0e0ce907886d71eec33a910b06d61a84353846f160617cc83e910315b62bb457c8ae5170a1c4c5ea510388de2c0c2f987c108de42ee6a88f7fa0fa38dc3c191032212245c48a88d116fe2e1485d87a896072bec3e0906086d71eec88586030c1217942f9825308de19d4241806f2232447c35190d12202446c1ad8b0706c60dac50d8f7f1605286e50d85a51431447e30185f30cea434488ed11d179f2a2c56d8aed15f229d436e89c1179e271288ecd4f223738dc3c19113122e23444e651198c0a329c30491190d5a175c6dd901921f944662eb8dbb21fa445e1118358a22b00546bc8a0506b1444e54683f914ed273688683f9139944462c98868a2171f04885510f951a2b9c5778a770e2615724e6c9cd150544368868a6c939b2734543510d94e235044e2510b8bca17442ea9107194e146c2a086a7012a025c316816707b601cc0a6801b03e60a0c7e9510995060fb454b51079c36120c29185d0a20b2a341f68aa0a0c72a2c54f83ed20c5440e54383ed153544065458a7507f2418a87fc1e714bd43f600a814c96632a3457c8a4514ee2a841b483e7166143ee1f38a96a1f3332c3d08c9f196143de87b87090e0e2b8287bcae30e262baa87ac8d30fae193c3c190f394da43c61b18a54a1df09d43684a0d941a00fa637cadf15ee31bc57e50ed8d4e120a875cac314be29dc6508a28a1d3185c2cc50e787521762872ca8b18da29727dbc3691f6d10a600e84fd0851438e3818672a0eb41d452d50ad83b6023a710ca4315e629747108a9ea0ef067c0cd80c30119413e1df83b9149934763c5862f18c52cc65468a7715ce2be45988a4499972a0c41b8a9684a7179412948c7843619ca222c673195110a62ec816d03360532129cccb213a10a422290e321be413c12983e50cea3474264847d20ee244c47d890d0f0a010404885f31ba61eb449c87d70f0616a41ad88c7024a37740de8371180941de86f8cba9a3b386c2eb83a90da1332e3da8444888f16a451544458852413c75085d104ea386c26284450d9a18b422387610f85111682784291d4209d422247b386ce1e0a222c7b30d9910b668e80148853438c129904f213a41dc214844519960052214c42d0852174427d90ac888b438c129904f213a41dc21490e5099211f4865809100823fac2228dd30b522fe446350e59c36175c0a6806d1f2941de871904f213a2cac00a86071ea6175470d814d098a41da871d07f209d425656d8afb15f2425457250e198923b82843cb47210e174286fc0150a963cba4bec97d122537a67638de8a1472a2c5768af915e6428c52e50dd95f643343c150db861a407a3a2c74512e94366489897d1215433e8678a8c9b7f36fc53050d795162bec05b8a5ca1ab35443c150cf816e297a861cc49184942de2d48a14a12f2a4c5488a990d022a72839c30d076e0e6a836ca9b1dc22a62827c25307ca19d484e9073204e052c84385d120da1024206906f0be611bc827506da0e6094c813814b210e17441d28143075242741f2846f0cea425c85b842b059a023c23e847f00e60ac430181dd0be619d483690c3208a424c71b50c38d4607ca836d06f20da418a85bc6070ba1425e2f983e508de106420e906f209f18147fe80191cf223cc82788bca10f329c2348090a0e7427412983e5216e421c8679073085a430c2f9908d08de19d482890a51f1342ac82587ad126e2e6449c88d31c6e425c84c832714ba3e2452a50d388fe01ca868cac5215f2ad42d28afaa0e74274237840f20e617cc8574f559eaa) (ReplayFast.packedGroup 6 0xeac13a8149168e0f5c15590ad02923c4c87480171ba630246ee911500422c2c8978b5116212f2601780671d4209d42ea81490ba213ec125825308de19d41d58b4707ae0aac2608d2b1a76005a260c90b119622f446088bb21aa079c88c41f184220b72017c067005e36746fa84c104a6440c5e481f121da01c4033802f1b3a175c0a19188847b2b7c578917f15f907c68948067005e36746fa8bc9049613041298675047a0eac67681f1210d08f6654905920de17cc23783b50f8245f48448aed22fe2be2017cbc9049644a403384c119520e44129846f0cea441c2e885d5204e131435384d70292050c13883ab076a0aac1eb906f20b218b40df802f20d643548448d89047a07e467e5089a1aa245c4688ca922fa419c87f864ea0d729745768af9153e2b6c572871316b908f66549059122e247446888df047a308432f858b157908f6573906b15a900be844802f22fe08f25e4c24b2252019c26082530cea46446ce8df50be611bc837904b179242641da9103875609dc8814bc9925624944698b7f1792464e87b87a8a3234644813512984a644a28c7caed15f245fc56d510b957a169455650878c0a4242813c5d10baa146c0a18072921f29c41f98a9a8af7354462044c18496019c1298675210e17cc6ce8f2f1216232c46088f30086181c47d87130f1a3102021c04100860d6c1b18357121d092e03382530496345c741857b098209f400b894d82920eca2bdc6a10d46442a260c24b0982019c7418d170cea15ec3528e1b220e3cbc6fa86cb0be6242c4658043008223ec4868703208645e22bdc24b0982019c741846f0cea15ec2f9894d0296437c0d085810185253648588cb004223ec45d890d129a38d63c28da186ea31022bdcb471216232c01088bb117a24341ba8da112b9130668b82530af61cd42608cdb0955092e033824b0d42441c70d8df50cea1a8c7978e35090601c40fb918e847b2bb456b8a59147e29c40f38954808f2b0452e8a4315622b6c513830b03ce0d7c02380df047938d6237890b119622f447988bb0c62079c1ba89d50c9d092e033825308de409c0a4814b225238d48c986a50496441a62ecc2d0e0e33a2127c54f0aa619ca125c5f3042a181400b918d04ee092c12783ab05ba333c1da870320de412c8528c5d2131464e81381430d5e1204039919184e20eac1eb87c29c6b11bc84385f31c69463e302918da122087c00b4e35921622f401088f31c6a23ea67ec27103b531c63c386d918e233f2121c24305b943fe87f8a449b431b9c6d089169ccf399c539518b95320fcc53751898f820f8a8c3c8e90d7146161e48cfca30709f41d9508994da2a5c1f99088a3032a5c36e8a9aa2ff2e1458b8c1aa2eb2be45228ae715421c4c8ba517d95b628ec54b905d22e945ee5768a9b011228fa830d06115f542468488016a2f31e1462051779556169455d517586f631028b9c727206945c636589cd0e8d2c1e5838a74a2df023c048808d1c2d45b62598a82a2d7088c1a85169945a31345245167937a1e848278a8f149639f453d4caf840632ba84dd04f2136292a8b2c0f31e6d458e30185d0a2c3169453f515f98f229328aec0df1add456e1a8811706b1286e50d8b4f0b522a928acca7d07da2a428abc15f088125f600a897ca2ab1b643ac503f951202dc52d4c738db233f463987070eb21d5c0b2850f207d454e06080409303260452d4db39b662a3a8a8ca8507da2a628a7c3f314f5453630485d50ec205e2769c4fb1da5452e17a82b0a2933f2c0ed40118082010c008514794c20dc45514da99b522a728a2cdeb1bad413627d904ca15b1b3471990ad0e8d450630481b4a27f0e640c38136a27b013c1c682549e930bac7a4891ea2770e7c1cd82bf04d144e609e80729f2b1e2c7ca5125802a050489f509b879229ea7bac24708a5222e7f881ea88a3426c51d444f91161e0a045c0bd0081019e2f280670c12441c2ea84c51cb9019e033808b2282094c33a844f0be6181422886a90d5613247ba50c194a23e762d48a109eeb385c84a846f1f3a1b3438182d922721e0c1ad83511eea0d8c5368a771e1629ca7cec2d1059200c412a835b0f06245c48a913b11a22e645bf8bfd18de42043d691251a7e44f454649cd8d960b5436844518116450422786030c0a430403389cd08a2005400b88b71ffa02dc46544518e721b341688672889f019c04591410bca094c2378675220e17442ea84c50f8613ec27a862d02ce06f4227844d08a201cc6dd90fd06a609bc36682b10e061ce40ee90951f3a1e0c7ba8a1386c60ddc5094f9d922e24544688b7f18de42043d5911322863e7432751439506157453651418bca181c59591070ba2175426284f50c5a064c0b390fd227f4404039513d94963d14693513b922e245489c88d116fe31bc89d870914e62704544513b950a27045375139922e24544688b7f18de42043d44ee383de095270bc0151dc531be56f8e1718dd3b8e73c8c09002e3b8c7fe513784de44dc0474f7594be3dd452a51378422076a899ca6d2266295289aca7314b644ce1b18330a25f0054897513186d6023a897ce791812005c45e80210dce3eba896c1ef03b5448613981daa22f2a246368a5aa2031cf487ac26f0d9943c60a3808c9a3b2a2c56d8af915ca34745794f9d8ca618bc7ce50bf8dce27827cec6e715c5))))) (q (q (q (ReplayFast.packedGroup 6 0x64c0179199037e0dac2c180d10089375600a8dd4a35f14bc32d4d5b9ab6349415c82c3047514a637c802f0a5146b637983cb19f546ae100871f013546a628b864aa34f1f044f151a584ea01ca294c6f909ea179c29447cb923e1f6c48b8b99079a1f2c3d051a3973223443788faf0a2632728d0c03d0076197a79ec2e51e79313e33a846f189e00ba856c271083242b28cfc7c115353da629b8e9c9ae71e343d4893711d22e6449c88d31ed23cc45c28c1b16be144c14a81650a6a35cc74e519d922e247448a88d11732237c5bf8f31170a327c60d8c2510663b8414a851302ca39428cdc19302ce06fa8bace5b0d8115ee3e0857aa0cf225423b4f758a76063c3004c8191b6245c49b8c210f063b840fc835b190132f620383aa96af079c798457ba0de32a433a85b31eea435448b891d11a223a446f857b140e2b9c56e8aef220a2a845229175217a297c6108c2521fe0e441fa8c751b6e14ec630864f0dbe20f443b84571cb6139c5ab457b8cea435448b8853173223446a88ca90af62b5c54d8a59147e32f483383c903ce176c2378337182703142c1457b8cea41bc86a891d11be245c5cc86ad18261c4c612857b090a17cc8cc508791d22e6464f908716bd46665c5856d0bca1dac3b2819302ce00bc0df84cd0236160a609ca571532304c56a519795c63084575515fa2be292a8cac8ed127546460778040a31327ac4d58600a2ff18e432d517d9e7614ec4828c47184945e630185990b3a01948b9c5d10bb217a46dd5171949e0d8c533514b8bca3dfa894c3bf061a0e6288ec37506fe284288dc5ab142944662d58a2aa20716ac51450fb90ee3782876c5171bad437e7e29000a1a743dc3d550d187ae0a8c1d54e379c6e2bea865c5eb0ba942ee559848b158542c620d8419002d42b61d982dd0292005a5f4cbe90f55429624c846ca12f06f431644f18baa17440a184f100e542265778c5915e9421e2ed84d70ba141b60a58b47124617aa835c83d18c11136226862c9b4317cc00b8e79002a37743c28da11175418e00a8dd292fb005c00c897c99eb41fc67a506180ca166282dd07f20b31cac78a504b89f61ca436550278c0643427e9c4f700313dd66a890d5122a1f5c5bf8f749f771f3441f4f7f837a1daa7bad06d0f563e047ba8ee113ee26dc4b9829315cd3dd64fd89bb12ee0a4c5774f5b95ca30945764f41803205242ec4f13a31e396654f83c914b9348e6918db2997b2bc452c8e7d153532b63178bd8979f32b45464b098dba2a5a017c5e5005d26a652e8af915160efc8c749619cb224aa463c6050c1200623b6d0971535094e12989c514b1094e4e28d9f147d09261f183aa808f0e0c7ba8bfc805f00bc23485d10c0e011a11ed0fb1505011e01784690bae011c0338df504a608f43e1801d197a059c4b0846f049211f435742498cea17cc302801905f2114c1ad83830eda429211ec02f008e11a403385f308de19d43e082490d421a9c11e90bb20c509262378253005e011c2348df500ce175c00e8cbd02ce1f04233801f0cea092435190610be6181400c87311be24472124c5f308de19d4356823d20c63dfc1ad8b0506a60d441248217219642a211eca8f15fa08f41dc8aa28edb446c5e740478c0e011a121c0df124d011e017846900ce175c6fa8047048611f4357847f08de17cc825908d20de119c33a876d076a3f143cf905b124a2dfc3d484c10e06231a3b6c14308fe01cc1298605003209b41d5438b87ae0e2a260c7ad049630b4733438b84da452a121c047005e11f43544047805e11a40338df50bae094c12184c108d2175c35186a10eda1d840a1804700e24622023c4690bae0e9c1da89a91bea17cc23786751f8a1814301862900320b740fc822307162c242c08127008d130612186a30eda050c2604e3794ea0fcc54f4bc9952e2f9453644c188fe007c0f9807317920ac2121c14304860e9c33a846f076a1db43b08253098211fc7e244c1847a463c83785f32112130430280191c6b085c16e4b0b8b4a2ae2121c76d0ec2094c58586050032434c136824305612c2e00f86ad03e611ec5854bc984da42c2585c60500e600641368fd2961341845858b0906ce0da45194b0ba0de38dc3c18917122a2e645bf8fe916162a845f28a7696171e0c48b88d1221a0fcc3dec5a51525011e0238a74898308f48c7906f160a1e0c71b8c41122a462c3898b7f04972a6c5f28a7080cf37d476989cd003100be017824b00ce094c33a8b0b09822f240178ed3049613041298067204e2c2a260c067005e1ef426090ed0a36175c1d387610d9d13063de825300ce00bc5858e35049619d42604e359e2e173c8c144c188de3c4c28d8f130b9e0ecc13a827b0d9201cc1ec84c11eb6437a3decb0b0be600bc03382530cea33743de90ed00de01c428d8f2f1bea242c465808f121a02440218783122a2dfc8b990351ffa1c0c7a047bd84962c2c017806704a619d42378e3516a21ef42604e358be63eec71a4bc99e26146c3038f130b9e460c2f983b304ea09ec039817320b22f2486f50599216232c460802111f62434021870922f1409e30391711f77173c1d64e359e5e37d43658fbb1216232c47d890d0e0638d2789c5d7074e1b425e4c1a101852d4630e814b1d7e437a585c02f0496019c129846f0ba21754750851b09f609d463b8bc921da) (ReplayFast.packedGroup 6 0x27444ce801083e30edc1b8843a822b29fc1868a50806b19d42d9803503e2045456d8b9715f104562d98675022a1a9c01a81f10a5241bc85385ed20ba237483445eda2ee41bc46485a50bd926a60af89468bdb2af44b389eb0bd923264b189e7155a17b638987a91ae6430a294c1150d4e2c5a0f8c675022a1a9c4648ab1006a2be43c28ae515b618bc58b8ac103e22a2c2948939126e234c6238b9910863bfc5ec87031516280c4bf85b314ba0efc18690e516ee27846eb86d502b21b34130839e8a5334fc6e241f1822a1a9c4648ab115ca2c5c56085e5209a07c433a803515b618bc4d485291272311c5ec85ed0e062d3c2c18a2701a2035469a808d011e374a294c5e50a522be2464c1150d4e23245548b171615232608a86a7119228646368939126e234c5cc85a50bca2c5c8bb8a1b158629fc3178c4f14a241ac2c189e10c122c0c06886d5122213f44894c6d943200d446481150d4e16948bc8a7f1a7e3922465c149122117b627e88cb028617b42eb4a19919200d408a86a70cea2c5c50c89390fae1e0c2d28a5106e2392250cc6a7143231b258bc5e5162d31b62f285a515862c5e8b180651f11286635385e5135207c429449a9805e386c7328ca2919300d408a86a7156623243538a4f14fa1e14555862f13ce258c33a85b30bca41344d48939126e234c62387d71732468c627878313c231b4825906b06ee1b546eb86030c12160c50c815112fa244406888cb011d26a635387ad0f824562464c115006a1a9c555862f0cea07c44d48783122e24544688b7f189e23224d4ca4f06e245c4548840712173f147da48c98bca2acc294c7850f521eb438183e50513160c7da86ff1f8a3c0a13cc30d077e245c48a8b9910a6210c8d18b7f18da412c3d68de11ace20f40b18159066a078489d41f18ad614a201ac1150d4e19d42d980351386280c5728adb15622be4317878503e22bb436e871314ba09e454589a913c211d4238892b125a249462388ed16fe3d6c35b87ab0a7643ec27342798f0a2bb41448ae50e2618bc5588a03138625fc1c888c911b624dc7ad8c210f5614ec161818f010a1fbc4208278851331d458b8b7684f31b7472d8fc30d720f4447587e311a63bfa0f8c03515f21e1456d8ae50c5e17cc08a8a5d05122a2c1868c810bd6432c79c85d1025213d427d8073027a0504831890b0e560bec13c81f112220f9436a901e990317cc640428994ba2be43c28a03138625fc2f986751b421bec17f900f0ec20a2453a83d706162a7c71b90930526417c3bf80d90b2616745604c818df610b25c2c09b05861eaa144c2751e66230448540358be6045435386750b6600d4654828913e626cc56a905d15522b5c5c287830b4a16ac55c8c81143d2e1648e891511be2dfc6108c2517b23b841618f74851300d48378ca90be60454353822b0cea16cc5c289c7140e2b9c5778ab3217a0a243c185a50b562b0c5148c818bca3dfc6c48b048513245c48e891511a223a446f8b7f1842309477082c30a763184243818f0fe620f443b882f182a072c10583f91cb61b84144864c970b00d483781150d4e19d47de8783170a17ac2f986750ba201948438599119245dc3e08c8116092e1665485f3022a1a9c5c2802f189e386c36a88d5125a32742ed85d0970b19d43c185f3170a1794835c5830baa1dac6f681b320f12e1614285f30d4e19d41c890871192236c49b90f5193e24ac49688d311da2e148358aab14ae16ac1b88a2122962a62835c6dd0e2630846128ee110661ae425a8e5b13ce41aa87ac5f30b66176c2e880650b3245dc6128ee1106614ec2c5818f2311421e5568a590b560dc42f28a231efe2a6a7ded06f0d4e19d47de504b8de60f0467d4fbd922e2e642d988c915c22ab452c8b7712ee26ec4fd891717323ef2464cb9911a217cc36e90871dae1c4c38c89f7136e23245554fbda332467a01ac765006a00bc2f98ea18bd6432c2e884f51c32160a642cb770fc5244682580170e560daa01ac0350be610b2465c4fd08da30bc686442d80da01c42f28b8b1e7245340a68fbd21ea10b2460c1ef04e60ac2451c7c122cd1ab627e829e806b1d942f980351b4201c43b085e5229a2d1c82686ad117921f627a8f16806b04542f987610d4e19d42d985e5171641345a38ea102920a1435688c1006a21f446588cd114624343e0891106e232148ccc7850c5e349c1b88c070de21e0c6eb891d0f96237c3d3818f07ea196c5ec853b0c01439e1f283b28ec313f4825905b1e811ab682d8016822b1d9408a8adb0d5a2be43b087c10b6619d45cb85f315da2b94389908711b63d6c2429198972f2b9457687130f0a280c4bf8d730f5231247ad47618f821ab408a8a4315b629748d98a9f172e1d84545500fa1ce41b480787290e56418c0a489232195403e695900f1215439e20d841920c613ec39490e70d9d1d862f28761209a182482d90629743052c8368ba10766186413d8014a3733c5c66e91b789ea3f128dac71d0922196a852c41b0832418a793cc8b162e46b26d0c5eb1d4115ee27e90a4822b1d9408a857a941b101c7da45cf82c60cda08ac02f0d5a19d42b685e50ec241342c186030c120454381872b118e368208acf2706d61b2c26684fd0b9e013408a8a0ca36717cc3b051b1813e028421f47618bca2e2c3b5904d1e721d943b087c102ce)) (q (ReplayFast.packedGroup 6 0x375a13cca61130e282c5519147164a0f240198777089e144c7a8426d8ec200d484a86a90d5619d42d9827912de27cc56c8ad515ba1c243c28289157209b43d48c41126e24ec1ad8b99120e16a46398a1f0bca2b5c0de804b209a43cc093812501aa03cc79b82f9081e085c2298255076a3eac155879f07c21b548dc426d84f200d435586a9212a1d841448add0f0a2b5456c8709136627cc4b786750be629541368a1f06ee1e0c48b891d122a2e644838b7f0bca17546f68583005e1b543ce89e919f509b62f98ab915ba1e1438489f312de19d42d98389037a012c0938125017a1ebc49c89371276311c3eb8b99120e1e0c639858b21e62b5c33080f30bca2e5c06a904d1e7207e403985d51e6e010483c826d22591ebe69283e50712012c0de8127024a17cc2f28b9701aa01cc17e84530baa3f140cc907885132b743c28ad515b21c2433a82891882295487983771fad0a26301858515ba2b5456c8709136627cc33a85b314aa0a2450f83770f06247448a890716fe34941f2818f0f5e29b47a186011e761b542f28b8b005e24466f685828f5f166424c8383133a27448b7428994aa16143c289b313e616cc1c481bd0096354c093812514da43cc06280f506161e0c2278915076a2dfc5978d251e863abc1f2860108a614ac17c8f3684f31d8401a90950d521aac33a85b304f227dc4b98ae315ce1b9c3c287af12222aec52b8b4f0f0616a41ad83630bca288453781bd0096049407982890f5224dc49d8b99120e1e7467d8b7702ca40f2144c70321ee41341448c08969f295c573878515c61b9c48b891517322dfc3ce8cfb13c21ea471c87ad0bb60ed4542870307ca34ac5068389037a012c093812508a6022c17c88c71e71283651085a91575244633a860314ae24445a7878292232b9c3c28ae3122e24545cc8b7f0f3a27843d48e390f5a176c54287031e720f9448847af95ce2b8c217822b0cea16cc2f98a0d15762e843c185a90bca28841ad81bd0096295c092862d06c6158c53780f3171642a46049115074a1eba5d0cabb0bfe17f43c286e712e626dc4fb8917123a24545cc890716fe1e7467d816513d21c443f78845117e178402f8e12941b19d4506878314ae2d3e1bb83631442354c5374a0d8b0a2b9c3c28ae30dce25cc4db89f70cea16cc48b891d122a2e644838b7f165e1e7467d8f3b0bb60ed44f490f70e221e9c3008a5722c606344f088dd09ea2a145068a6e93d305943c287590eae34941488f110a1e27a23d7c2f9037a012c0938453081241e213cc761006a425435486ab0cea18bc13c8af50e1230e45d0878306b62d3c21685a9145206f40258a5f024e04941b18a7701e61ebc49c88d3188e313c4908bc3090a07e42668bfd0ac6103c79b47af81e617943d487af1faa0f948268f3718db085c8ad4b4f969e28a41bb8a5e97432bd4384891d122a237c5bf892117861ebc24281f907ca3e2421685a914522e841c481bd009618245fe8f1e987300d413c8af50ec2425435486ab0cea17cc2f28ba10f060d6c52f837706c628a453b81bd0096354c092862d01e6158c79b8b8b081e1d125d0cb970bca18bc48b891d11a2237c62789211786160c24281f9171616640b48e191bda0bf41c481bd009609540928031055640c465e8dba969f354c585ca7716070d8c52f42798c5e1d8401a90950d521aac33a85b309661e144ff897b0bca2c0c13c878306b62c2c3d4893911a6311c627809b0cb6160c0fc8d7315d6296c826837706c6289453980d118aa0d545fe840f1af12c2e1ad85e50e0643dc5a7904d0c06182421685a9144a06f402581251e3e3cdc144c40f042e0be416e803104a909e62f284b3137e25ec4ff87850c5e245c48a88d116fe313c3d4852923261eb45e98703209a0f9452d827915120a2478a8569172e45044638e1696071e14259862f0cea17cc5818783169e2e5c585842d0b16161c32d88db173221a452d830d063e32fc544909907ca242a5cbc5e5090215a42c1862d171606f46f64b4f86b6179438190f7209a3ce45c585d109ea2c2c21685a9144a06f40258127024a05a470c81991e6e022c6dd903105fa08448564b0b94b60ddc1b18e0914492c0e2f985e5096625ec4ff862f0cea245c8ce88d115d6313c8268f390b062e2c2e88169017e37b427a916f071206f40258073024a07bc0cc85c8922334ac5d0916e91bb0d8c60b48cb84fa076a3b0c0350f8517b61b88a108b933ce489b8e16885b2afc2598ac2806b172401a842d0d4e409a2e4c7c1006a10b456f8ae90c5e2bec841891711a2313c57d8adf2106245c4298a4715460dec57e85c90b06031461c8a608b9318143048ffd0bb617242f485eb0bda2c2a216c7c1006a2b7c581892b085a1d841ed483783f240ba3b0cafd076a306c5788da10df61d842f28b470baa232c47d442d960624ac01a8afd154620dc5478f3f0daa3484017842d1d4120de01a8b03125620dc46e8035160624ac57e8d2120aa2a8c5928a6091bb2d1c79c88fb04fa33741d8819b0286328c488483795fa2a8c2ed8b0b106e23745474b03806a2bec33a8b0296172bf457d867520aa34843ce892b16071f5c50cd1470f0523762f485eb1946237413a87290e563ff40a483b091bb09d43b08da51e6623ea169c2d30759232618687fc8bdb328c3958d488a531e3466f40118706) (q (ReplayFast.packedGroup 6 0x2d3e5a7814b1d7d18760a491830126187464084fd1e812d3e39e827b169e13f4369505f8f5a1ea41f287031a5538563c2830b07e60d7470a504f885a2ae2821d12714ed40fe3c5879115f933368918a9691b319dc66688d91899405e1c390168cb31964740503d926e34fa466c0150032005c46650398a7e14c43ad49098ada242281bc3eb20e540a63dd8af2a04f1bac0f48b6893b30db44ec4d19828e3462807cf37201d3c361bd8f0c98a71e3c6294cad8cf632b280fc34301ca038c81c4f879dae3e1a7afc78f1ebd380676b8e009c4b028c712501d803244ba260c7a50981196601d865893b31a4c4ec4efb81423bea668ced719a1346668c91249a5f34bc87c500f940a410a786c68f1e1907463d281d092533b5c4944e498cee39224cec67713393d8e3c391848e8b0664854417581261d120b7c17502dd1b1e3638f6280c709f403148338cf220ca65ec0191979403633e91aaa00f18dc8144fc38f0e3f0a7ffd00702413ea620e8fa893cb0c344f24b4f8e7a2d3a5a8cb51168d3e561868f94885310a479c4bd78f162f5a6a1c2231a85348e1c88d229ed3141c7b44f8f812e3e3a74ec5071d3925a63d290808f6f1edc7ff446988d225a2784c2af1e1139561c48e549faf027c05084409fab1c3475c865c9f7b1c2c58d4fbb816244ea60ec57518393d4e00a80191ea6385c037851d029a175270ac77f052536d670a8292995f0d746da494594822a245718ad914b62a744a28cae9727295436b8a58930b29545168ccd149925165c9894486bf0d7c4c24f7fa07e2bda7bacaf50e122bf27adcad90e122b7a79dc5270e013cce8a18ade9e07005c8594e658a3215ba6f1c4f50bce1742669ccd30f3935e668e8a8e984f00546134d1da2da2a225d0c1dd1e6123064958cfa90533e045304795a0ba2b7a296cb5b1e7d105e1af8a5c84ab17942e8412b806a1efc5d086ab045609545458af30cea16cc54f812b082e2e8446086aa882f00d43df825517422bcc20b8a8b0d5608ac33a85b3153e04ae56d8aed0dae2b9438287950c5e280c4e1897f15f23cfc1dc8de3125624b48c78c711c920ba4469890711da09945d3875719e2143422c852d1d3a229441480610faa00340f583eb02560c4480f4c4f989e25b220bc25515b62e845798af90dce2a2c01a86750f72105c59585d518da04a40cd8a751cde418c20a8a9e882f1ee456d8af315f21b9c545878b0d622b9431785db189e1e7468e8d79125624b44928c6d11a6219c5d3899d1cca2a7c20a841720c539963c583b91cc93a8673787bf153d39be189878b07723cfc1f3901c98db3b3463687b89ccb270c4bf8a7506260f9c1cd83990efe07140ef845b01723eea724c2e30e1a378a71cca59181a2a6a70bc54d0a0132be54e8a73195e29026d2c2611b49384e28991a89c1329543178a568e87025404987429a331cec68c4de78bd63e342e84dd3837218b26d2c129074133c631b8cf09af313ec4b643df967e0a841ef4d7392de27cc56c8a83152e352c5364d6b832e067c0924d49a01a167265ec015002e39bc45e4c4f89ea40da12accbd174200d412a86fd005e2e2c6a4809303361d0c3dc4255997a2e8435486ab006a1efc2f28b8b0ba213d4460825515ea2b9c56e8aa1099218bc6a48c4f0f72094446a891d1f5923062f285d11e722e2c36186c9005e35247c68147011a0f6c0f781db048e230212acb8b04aa13260cd87b884ab179433a8d49005e131426487b904a21b54380862d07ca282415482ad034e09541ad8783122e247c5cc87db13c2402453d4d5f85fa114a61ac04b186932f65d08cbd0dfa00bc04a8d498bca2e2c679d0790b05337e3c590da997b00d42f28b2a99031084836808c98e7064c0b390fc98df1e2c89440bd89f602f2636c42320c530e63ca88c892970dd44a54c27802e006445e4bfd8dc224d25d6ca971e7e2a0a5d0c7bb00692e5e51d8a97195e29b25a7c41f1a56023a59bd04f1bcd27a609b8bad05dd019e27e8066936303c4020499d91be241c386809b056e1d622bdc2750af62cdc47d47af82fe06b23b0cc271dc117265258377142915ee13a8f3287c31e446b582898f22357a13cc2ab054e0952136ca9906e2295a05ec29f1b4100d61368afd006a2bdc56f8ae9212a1aac11586a90cea16cc13c878306b61f0c53090dd06ee0d8c51581bd0096354c0938125158a03cc2f280bd11b60a2483789bd209a101c6368ffc85130d6c373862f1396261c144892b11a62e9c0f083210efe16242ba8573178a196c3e4870d1d910a264c38a0b13c22ddc3cf879d151e0ed41e88dd7080e400428283ab08a60a7470c40bd94c22bdc56f8afd0dce2ba44c38a0b0cea16cc4688b9918de2e9c4f081dd03d22a3c05e828884f300d41368af715be2bf43738ae9130e282c84a86ab0d5219d42d9891711a22e646378ba703ba0f845628a6113c207a454782790512111c05ed06f071206f40258127024a02f42f2904d0af618244d88ffd080e3c6a2bdc5d51b4205242e443e184da2b7c574862f122e23446278afd006a2bdc5d3867518de24545978b990dce261c50590950d521aac2d9860314c227840f48a8f04f20a243bb906f0af60f842f2891117150f865308389037a012c6a98127024a29e486680c501b2022c1a1844f04fa0f94679428997321e7c3ce83d10a26) (ReplayFast.packedGroup 6 0x19d433884d10096089208bc0bd0bca181c2e88583171637b408d80c509ae42340a484ed0f7e32a458081170a022bb45798af915ca39643828b5a822f362408b4501a11a30d45828783122e2e644798bb3076a10a43cf8777089d046e2b18549023513b63038b8b029202f42f285831bda17448d58b2109da14042b1849f023718b408d84cc89db181c8d584ed0ad22ca44ba4c3d8712339a5c3cb870f0530d657a8ae715de1c1452f908d186a29dc2ab83631cbd30d657a8a5f14ee2b9c61a83631d3130d6654908d18e62b9c61a908896b71e1c35b8b5b21312ca68d58b29002e42cc26648f39cf223cc6ee46bd95ea296c1df8a88884f109c54246bb8d761af2446cc3d111a3a72679caef0c622b72650ccf315cd31b624d846c847b29b411e8ca08c37296c3458a548853296452d8cff14bd02f63dd86070852378c2f28b2b0ade2e2c72e84290bca2cac05e90630e7a02f421485e51656181c6368a7515f22e2c0948af30c362a2c56d86e71d41186e05e8429169e186c30e9062817b1eec21485e51656181c2e884f50ade2e2c72e80bc9ccb29f45418cad14fd33ce5718a57150a42fc56a40bd8c0e17942e88b8b017a41e46794b1797321b5438090d905520ab43b98259238e31ca05ec0bd162e10a42f28b2b169e25f20bccf390ba2175427a813d194605e2340ca9915ce2a147378a6e8853181c05e85e50ba2019487487bf0c0e17942e884d7017a10a45588aed15ca2be456090290c6e1e1c38286d920561a02214c7bb0852181c2f285d1171602f4679907909931d0c26444298f7610a269cc3f1163d10a6214910a99e717943b6ce1b0b0510a685380bd22ee10a45578a91149e3eb45cd8f628853181c2f28b8b0ba2052408b90a70286052c05e85b308520a143b641179fc210742a6911f1c660d4488a8359071e045c2c1476d8f0e2c1458391770d0a1e0c48b891d123e2e6442988df0fb61db483a8b25180e0f247b1830b0dc63f5c89a897b1ea110a627883e300e613b42149040976319e43428aa88c2f0bfc12f82ad0ee110a600b8277211e0eaa213ca57077e2b9a060c423202d02f606084270c2e408405e8429220e17945d88b8b033e33ca05ec7350c2e46ac05e8b4b12e9336e60b8a7698e72b7452f8db714890306213861717622e2c7c480c1033212a42538b29008a3d648478cda8d771dcc35d4427884e17943038b8b16563ce4810819b095628246224427884e181c69c85e5171617447598f2d0f721eec39f8c731cca18b28e4c69715513ace2e8914b1d65404e3468ada9ea72bd43458adc9d6717540cd916e99632bd45228c311541109e3dd84268a5b006c1ed8282884f179435786750c0e34e42e884d71c3642ac84691c90f7e109c381873f0cce3d4c5d6891719622bb45798adb15f22a2c54f852d1b0d32c63c18a1b20262c125d6d08d21562e644748eb3213232c45af8bac9d672bd45778d8715b9109e2ea85d10f72066c213821b1d6625d28e4c5d5012633ca3aac853173234bc3aa8adca38f2cdc53d8a8314622764525435f95b62be45218a8b14ea0d7c52e50d99732210c7e98b2519be29ea7e9ca8d20e62a8269cc7bb1a712c8659080189a73471c3578607235617945c585d1168e05247e990d91a72085439f8eb285eb0f5c17a8452a38f181c8d585e5171617440a4914b119a3fac2d29062a38b2bb456d86dd15f144ce56e9065226528d634886931469470e1e4844ea2e73f141d54f59a2e614047ac806f1b7542d610c866e85070a0c85a51c197720d628dfc4230f7146f6832906a8c37186c39d80bca167005400c803ea10742cc719908291b342346548ae715ea236456e485d868621748044f018e723c028ddcd0f199d46ce39c86d29a73007c00b84ab0e8234e28d5c41f1e5946a64308c169803300400b4c5f8f0a317c3d4519f8e7234aa8cecaa107e629da8ccc54f0aa619aa8cac70716c1463e3d086e720c93d067a083b2a3130b4416a866c99432ae45368ca1143d461613a86fb0d99369e6d38ade9a3f01bc68f517f89f61cdc5b15179894a11b28b7d14d14122d64336516d8f1a1adc8ca8c7e96431294590514f94aa0c2c536514d8ce238cc335514b8a9a152433551418cda154433851378c6e1ae2897c1130c5923ce00c8017002a30140108f6311e535661858d5896131e143d68be719f5243e6a0890f07e62c22055c785015544a615681f489e317ac278512795062a145478a8909662a32815d02b0d6d2fa63c28be8a09f413c55d5125944228942598a1e999b333454c5123830610f288bca7921f7410c537506ba11a41ac56c49919322445a7b9ca5714c2297c7b98a54937701bc036870092ef25dc4dd89fb0fe143e64b789b313e61fc287ac2fb042e0972169c2d30761439636e8a58a1c303fc79b50dba1b6462c3d650db8a52092a861c3431ade453a859ca05060d3d662ec8f590ba942b620c8f1aa1534384612508786ba0d945164b939726296a60bc35d182d420e167825ca103106420d8a0506a933d615783e285570aac67a4c4b98961eaa702ce050f4141b627d85d691b32a845778a77148a1c1446c506b95aa2a5c51d8add15ae1a0c17587870e0a335a797c3170f992d4e3808f3b16a523ee79788faa0d33f845394f4192460a02640c48f22fd1966185835d0cb2385230ec4210c39)))) (q (q (ReplayFast.packedGroup 6 0x309a010c0451dfa30148318feb0b52381c00b8019002a0dfc5f58021119a00fc79b830b0f06245c48f8b990fb622f445d811f034e39e48048b2707e61e247fe8023116522ee06291c31219011660290631fd616a47038017003200544be837f17d600844668045007e22ec1c38dd51bba0bac3c18917123a234448388bd03ce281426884d308de155c6ed875d18121c0c7524a059baa005c00a8019004222f48318a050e063c3465e8e78940b005c00a8019008a281485c48bba0c63fac2d48e07002e006400a837f119a00fc79b8a05024a0d5c0d383e51bba1e0c48f87db201224321bfc37f180a0dc46ee437f802e006400a80451e6e0dfc45d859f17f3006400b8015007e3cdc7f585a917f6381a1bfc35b002e006400a803f1e6e0dfc5fc8e0697d7418c00b8019002a011479b8beb0b3e40a25f5ce6320c6005c00c8015008a00fc5f5902b197625f2815c56d09992fae604846f0032005c00a8ddd205625f435388bd1baa0dd40f38ddb11aa24745f5502b802e4312731d063002e006400a80451e6e398c2cf897c9cc7005c00c8015008a398a466c01700320054022803f0cea40ac60490630d0a19fc4664e63807e398a815c015140a005c00c80450cea19c25f5c7830cea005c00c8015008a00fc5888685119b2fac73188cca053005c00c8015008a00fc4be90258ada1a84269463d8ae618f4434501d890a166a670c5ef19c1404e2a384d281e303d40788c010081403e2cb81a122993fce5b88dbd01ea3fca7d8c34b1086214c1f28c0d076e0c340ee83990662098406281db20ed1c5627187150d6d2e765ce878291f7019c47d4f7d8f1229e40118a6a9183395c4604f59844219b27a8cd9b0e4a3e443654f339f663cda6d9cbe514d1348e6d98d23204935066a08a769a43348457e4f03958e2b4436e8aca9df329ac1f98a949d67248c77c83ac9d472f941f991a912713a865448a8312422a1274ece67153a296c60b8a72985f250461786ac810f1ba40434e5d84362dba71ac1e70d1e1b9c72b4489890e122458e4e1796d21d64471828f045a222a6f9cd8906aa0d4c307860b1411379e3e383c70fc536d61e48db49bc7369c7994dbb84ba096c17e81f4899f11ec00c8497099d06de0db8d129b032bcc5728b3b15d900d601180349ae7086417c825c899f157c2674d39a09e2b1268cc01d020927d61bb831113e9327e4688f3103c231d45cc8631193e306c709832307a221a4673c7e71b26375a653c30305920b341d54ca183860adc147820d1d460bb263bc8610525316653189e1149130d654589e514b92e061f98b810f6505fe0c0817f068525d641c897497d700647814bb38e7a46fa5d6c17d02a637ca5cbc9030ebd2df637186e50fcd2d6e7128c9a96a32fac1a04b4f80920bb442688aa9663196c5be87b296572df462c446b88d612aa4a1c21512850d3e19c834e965304dc0e2839e928b1c344a24b1795de2bd433f9070960b29a41b18a50942729cc1b18a5a928b082404d491391e62bcc5098ad891e726b46c08a428d0318745798ad90d222aba30ec61d20262ac230ec68b2391181e41181ea8a5b2ec455584ed8d222b5220ac3b710b50d7e2ba877d06ce34e480f42738c6230e211ec6a52169008e3dd802283273ee43c141698096047a0a6c21b1f61051e10c814180960962095c423043a0d6205fc387009643d205ed14f226500be17d8e34804700bc30385e50ba213d405e8b8b02522cac011814116a202fc0a3858321fa11bc39e8b290f721b541f28a09082a094421188f309da1a048498b0102561e0c0a68917122a234458b8b2f1f5e012c5cb8a82829b3f4448b88d11f5e2d3a011c02f0c0e2e2c05e85e516563ce40a6802308de05a430e8de7011a42740c9819904e640843168b8f160214b42ab84c70f7e16043dc811f0e0608f41c78d5106a62cc44a28d730dce397a11ed12d03f2084c7e88917123a24545cc88df165e328404d823c82d3377479b8a05184e418c73c8017171e32f401f8021008a244c6228c09203a18bc2d488d51b6e381c48e88bb1f5a05a2011c02f0c0e2e2c05e85e516563ce40a68583018a37b4011861d03661efc0cd81990c5a40843dc8b8f0aae2c040958703095e1344025811d06a62cc41af89451ae61b9c5828e5e8047377479b8a05184e418c73c8017201e008c01f8021008a1a2c62284d123861aac0b4cbfb18090536049873d02d205325a7cd7315b92ca668c910121952c860258f2894271a4c52048f3941245bc63b867291b32b746ed8a448a5b2bcc56d8af90dce13b2280d139219508f611e8a5489db2bcc52e8a8b15b62be4572910f19310e9656e8bc715cd090e5618a2914be29dc1bb824286bf0d7c5794309871a095a0a6c093169e0532158d093160a29720b4c06f00da25b438084fd2261046e2119018822f284c7be8a10805f02f42f286071716174437e811708de120488f8ca7005e025404b85630a9218b426987bf02ce06fc039804b0612452c828811b0a5a053208dcb011952423482986fd1fc20ea41d2904511b20ac48de81dd18563c4a08bc6070bca174426b80bd211a2e2c2c180c502d237b408b90ab20f236ec04981b30f7e13240cd862d0f7215a43818e17175a007c24d891709da2f5408d8a5d15f239648498eb489db456c1a98667023a134208dcb050f06) (q (ReplayFast.packedGroup 6 0x4127e6c42514110de657a8a4515420de45594fb196221e0c3438a409f2f3dd43068ce4962b012c58a4f67a33a2bf26f3ccc9149112be00f84ae99d33c046f342e19c5a0b846744f19a07e26f45464df3a3063fec5b14de7802a1cdc5fb4dcb81ee37ca4cacaf50f123e5c0118acc9313386c4ca89890d9531de63b8dca86cb0d941858de6966b170c2e0815508b22cd271ac58d1611020603f80810e41379e0f38d109b630c2c0f38db0979b2f341974d1185260f246884dd1834645ba6e1cdd10ca5332e398866e999329341f98a60996b129c3354a0f9992283c5774b6f86da2c9c1e48e3512552cee6668aa0941f1e4c56848a18e761cf400a4767842a2dba2b0ca9507da2a022aaced914a1030e061808c894b370c52a40f9951e0c34530404181f20102209c9df133e02121ecc53704ce210445080850bf63da21dcca971506442466583b91e3105b651f86dd147503be2938f0902d9010e5168d5106b6353c1bb8a450f8229043df8a47016e28c42098a0f037a25a41da83d71f8a0f6462a8fdb06a203bc0fc8043029e129451f8cff125624946238b7f185a17cc278808d044228f433f8b3a894b12941a880151c663c52252c5eb0ac241ea021c3b303b20b441138f41008600547fa84a509de15843b385550a4a34b24b4c45312d20a741d549699fba0d42209c413080e291c05b8a30902f004c7788de7066d18463088613002912ae2a781a10029076e351821b1f1a0e1c51581db06b22bec336873101fe12aa0edcf671f1a0e0c5518afb06b62b7c5308c0915e2086c35183e50ce219b48a0916f196a2a3c83e830d076e3ec4606833103ba031483b81db04c20e6440b8931183625a27d8caf110aa24ac60d8afc9f1b086c35191ba9ecf1a8c10d8671094e2b1424d90ae9ea30e1c8084f39908a251a394c7290e5600520cac197032a0d6279bce470f393bf633b870b235e1d5a752c62f0c6a083273cc7c908e61f9268dc7371a3535666ac8be49cc70e0c5e0410188320402347c2eb0d1e08ea70bc677204e1bac70b4e07955e2acc55484b31555375638489709b0b108420f801482db0eb4868816d00e5034e069808c968f3ce45a3808c9b07245c48e89151732468c46f8b7f0f3e1e8441986f31f99358e13e83b087f71c7c1fd87aa9a2f3e443674cbd8c723612183c3070126420a655c49b17e311f426542dd944a16a455f421f802a087c7e5873905b906d630781b49437129c4bac5990c161dbe2cf900f0b31169e50d85a68ed3065431647679fea1b2c74184ef00291be68cc914c8a37146c56341af8a3e3e440d7462b9dae25ba314c7370ad71ce400a45678816005228ec5f51585146e3458acc8603068c655427f8e0e2bca122c6a30602095a0d7c6c30cd5003e351872515f6091400786f90ad61dc2007cafb048a1a8c641851b0df63e843518d95048a320c10a851b0df6328c3b387250cd6003c5fb8fef2141003e65e81af012a0854369827f0c5a003c0d08ac50b4a16a455a8975145605cc0b4413d827a175a28dc7250ee218ac3138567002a05e47a842458d461dbc3b482ff05f61474314824500e606bc0dc801514562fc4255c5a91589091617d86a30e4a365433582450d96146c279914b09aa005425581950b39147617d82ff0e4a345c039851d1a16005228ec7250d4619b404a82ff0e4a345c03982fb0d46085412286cb0a3a146c279866b0c5a135400784aa9a2f0bfc351872500de345c3658cbd1b35345e17d80151a2e01bc3518f50997b3e347c84c0984361a8c6ca47318e621cbc00a496984362be46048969199e0d641c38a29197a040c72e85ab156532f64b48ccf070e28a410d835915f203fc2d48ac292d3297c57c821b0e060f9465e8411084a067c20d8aa115fa0d54546837112d21eac1c3830d076e24e449e8a2910aa1f6c198810f087932f616d83e504361c0c5ac80150ce21cfc397873715ba19d43528afd15ea41bc679908d15661eac49c893b11a6241c3258cbb89721d5a604ca5f003a2be410d8c090ce22b7435286a315662bd465d82db197a0054208842501f2106c5508afd06aa2a341b88b0f12d23ec448b4cbd95f2154c7fc909e9977086c60486710d4a2be46678f67070e286a604c01d15f2086c38185510cca30246678f67070e309e56185a91451302657c821b07ca45bc687841b082210941ad8a8d15422bf481f87ab1f6224da602c49f1a612fe63c28b990d262c6c3ea87e511fe1bc48d187210f3a143c64d462194f62a0c0448a308c3f2be462f8afa8613187c31084a1047a00520a0c14106110c1614e830497d7183c00a4b5796fe2cbc4e08b911add2816025837e937307840038013065e05846b1497d8f221e5c5518023152905362118425029a0052486c6210c3e0052163c0390076249c4cd40918f520b1c3d6408f94f225c4534408d8122023c0468014919b1a4c5ab48738dca0f3c67d429986660cbc0b0829910e514ee5e9871d0a76198245ec77b061e0c443e68d830fe61c7c32e48bb83c2364c43448b3917e145c2f0485986e20a4a1bfc56d0d4e134a022c7f510b100fe1f9835d061636d2010c0d50372047a00bc5691371005600b8015003232ec831837f002e005400c88cd007e3cdc7f585a91c0e3774010878317f206f448b8dd5024a047c4298385018a3bf4185833303ce) (ReplayFast.packedGroup 6 0xd1431081e11b2621a473a80ad01c632d453f462192aa0ccc3cd80af1cea1932196ce23122e214c46885db1516087453e8a830d22292c546895b133e28c47aa8edd065a1e6c19b832f01663b6a196ca8b1b6e367c3bd862086472a342ef85dd0bb62a2c10e8a7d15061a44525907b12b6277c4cf8a891e8a360c5188e23122e24545cc8a1516fe387c593879f03c20c9c191832d0fce1f8c53d8d9310d239d43df8a8f1d42298c8018be101b20f943d685b701753a865258a83151a41ec711891717322c9c70f8915165e2dfc48e89071516087453e869112b6277c4cf8eaf1e863fe42ac8f4a9c472a2c10e8a7d15061a4452585a50f0629fc1ad85c906c641f250aca8d20f6292c5418a8b043a29f43488a891e8a360c518895b13be267c4688b9910a63b74329864d1c3e2c9c237877b0c6a1f9c53d87cd13ea28541c48583018a0ccc1b1907d22c1360e545837503ce36dc3f8c7830ef6245c46888531b3e1886199841388de304a10ec95b13be12c410e867508262a1435286a1150628c4310891711a22e64546907b14963d547118b771e8a3ab466880230f3a225454085df00c1188610e8413150a1a94518867515161e0c1ba8a4a882718842098a4a8c4341ec3108a4a882708742098a310d4e2a245458fad14f62a343df8d788c4308742098a310d4e2a245418655006a2a0448b8621151e1fc453f8a8d0ae23d146194621922a2dfc48e88df043a1a9c5448655006a2a046ea8ea10e1229fc242869d0f51104e10e8655006a2a0433a8a8b06ea1e0c48a8b7f20f6104c3dd8a8f18d6188483a8b2b8bf60fdc3d6462194f61f04209c21d04561954355421d94962a3477b8621150a2a2c6bc8a830cf2087448a878306e23e4210ec621150a2a2c5418679043a41ec77b8d790e962a3c53f895b13be267c5bf8b6b1dca20cc5958a7b21360dc46618b9d0f06360c20987d520ea245c48f884b118a2e648d187db0bc22ddc4d44b2b8c422a1477b8b2a9f231f0453d4ef79506087453f8023150215c483d8621150a2a2c5258a8d0f762a247a28c33122e3eb4744c7bf14f530ce31788d1173221a45d383230f3d08763108a850fe22a3c545907b043a0ce47c88c3314f62a0c33c87b3122a2dfc59789c90be6167406c8bd5218530ce546862118662a1210eca8b043a0d6c83e85c8843b2a343108a8514c60874619c7f116571f046bc421d8c422a143f88a8b16562a2410e8ef70f0508763108a850fe22a3c53d907b1516256c4ef899f122a2dfc10e85f30c062f4c3d68a8107ee2a0c546909b1b0508763108a850fe22a3c5458e890b321674242849901fe03f445b821d18663bde33c8a829867247446f891711a2309454391490e5207741b586d516d22a0a595ca7b207e2a2a3f8ca8b1dee18342cc859d090a1efc3dd8a7b151219fc3f88a631b1203fc50a88b706fa2ecc5888b2b150d1fc63dd8a89151a1efc53d907b1f222a2c525902b150518864ba862118663e4454587f10f062a0c34590769f232a2c1b18a4a8fe341ec7c88621186610bc53f84b10f822a3c48a8b7f198a24744838917151a2e648138a8f1e8a33ec0b28a8b15123d0c541868b12b6277c4cf8a4b06c62ddc711822b1ff2143c5da87f09ff32a2c72f875f0e1e0bb4209884a9c472e645418a4b16ee2a2c544868b11a228c47aa8ead1c453e4631087bf186729fc5458a7b06ce0ce4546907b14962f54541909b20562a247fc8c1b164a2a1c36a8d951b361c9436586cd03f230cc841807100463e427fcca8b1256249442a87d716fe27e43d986450efe15c42c38a8117ca3fe2310ca7f1516298c83d8a8d14962a0c8598a7b06e218848158a888c43292c5458a7b06e21eec54786211f1a0e1c85b50b3951a2a0c525907b09622a2c85787bf14623d541ba86930f06245c4688b991d5a2ddc3e08e239506256c4ef8f45204e1e7c66881651c4542be10d8be10706343a850c5f31645427e1f881a9087d1a6e34d8c9a974b17f45d2509d89423e22847c0d90b29420e5478a6312b6277c4cf8a7b1a4631da83ecdcb14c525864b08b24a0f72a3478c8023133141e610d83588a7f14fc15d87eea0ef1f04544475b8eb21d6c34b80488c43292c5418a7b14623d54310891720ee426c546507790a62e644688693066e394c062864f08de2a3474f8e7ca0eb247446f891711a21a1c1158a4b13be267c5418f550c5e40345b2864f0fde145445f891710a62e644ad89df133e2a341e48e7d1b060cdc0b185e09e73057c79c50638e3e4102829d1a310661fc2828c6eb078a07a47298b2c99870fdc66150458e2241061fa87aaa07f2a3478c8a4b20462a0a815cb0f17362c9a814c3711739409e4de8f450f3940462f9859721c61ea27fcc023151d3fae418820c9cf336e4326864b03c239e27eeca6d0d1629ca722c9e11c8a31ba4bac4a112e93ea60d08ff48083010409c80c28a8715bc2a1860b0b312cd60138b349c2f017c70b4c7786ba31da1afc57306bd2176185885c9dfb18bc77e48fb804623ea2bdc0230af513260ce84c887f71e441fd47158c6e1c524a2c7251a1919de33b8944829f008c7d4413f8e6a1b2a046c13f011904e609c808c828b051404640fd81fa0232067c0cf01190346068808c8297052c04640ad815a023200ec01d029d006e00d814e8207006c08141058036))) (q (ReplayFast.packedGroup 6 0xa7654386dd15050a0e14e91c4827304e41418a1486031bc43718ad682730c041ed8139054e350c1dc835886030f6c2548301002a068c07f859c86030f6c7fb83e5134a0acc21184191a4241541808b95134a1a8c8e288b702da460409c8d7b122e245448f87cb17322dfc3ed8d2f17521e6c28b912318a92e566c1859c86030f6c2118d2120aa088c1f28139134a17cc2cb835506b647143d689390fae1e0c6bd85ab0cea0c023aac60b17d51ace351821b0cdd0f6e09c859f077303dc1a5c5010b564712180c6911a0628ea153c0ff17290a762d28a14850747142d28139934a256c09c872f180904e64ad8139134a1a842b68caa8273256c14e8e89134a399415386a118520c0445b816d0daa0d2c1a98359070a088c1ed91c5002a15b40d984cb09a6047435989171c161204061819d027218b403987bb0bb60a0c69082df07711ace3aa85db0c5a0674061434b88221aca153c2a721020d4a153c6a118520a9c1ac8223002a051406880c2854f0d2c20d8cca853b256c7328cb5142a0c0445b816d134a1a8436a8ea10ada47146e883850b921acc6638359015a088c33480150ee21eec16f83031a42415414e82a71b9205141d74dc9a3020f246e486dd10b62a1a6e4d18107922b5c4d9896f13e62a0c88483b90dc60a4c1868ebd10aa2edc4408deb0c7a3722359c9a5238a15b418086a10daa3b6c20d86b29db71cc47bd80148d6742ac1f291810b920f2445b816d0366068c212862d1a42176c8b38b9d01562494349886715ae2a0c3598c6e9ba326948e2856d1cca0c0445b816d0d421b541a98355082219a45048fcd0ee237440d9841b1a42415416f862d0bb60ee484d869317393a864ad8e898a0232d47508a149ccb32d450a89a50d42399424f849b1d121404750c5a923893a260798c01232139961808e6501e6013481289a49ccb269435087310cd515962b284d2996b2694261c6a1094230a45b880ff19690c064d286d5043639942618a1501fe128418083588987269436a84c3238a0e1c2d485009ccb086c7d986a1002a1cc417d856d0ee1130e10d8fb30d42333c7ec819f002a1cc416690f5047a130c3b844ed976213b2711cad50dba2b826faca971a8227cc4b789b3121e31da6e5c7c1134932d63988cb501f9360e25384a901fe300407e4d038a021be4254859d0c1e320c00a46f98b3e166407a86f881e3129c25480f098ab315456b86f312ed315637286dd21f12de67d0858293f71b7437989fb20a62b8250acabd0dba2ae24adcaad0dba2aa245bc8b70f824232208c40f0822005245bc95b148a22dc550495b82da256c45b8a9692b705b436e8a9b116f0dec8e245c9a1ca2952280ca230dba287a256c4ad0332006a256d15303320072191c7e3010e07a4329406997a61c74034426f9a1e0d4210ec6a5006905e610e8a7d1516256c4ef899f151a41ec5258a830d220c8c54285011af2388c48b891d1732327c46f8a870b9205441e88ca30f42176c2ef8a8100ce3b4c2568f891cca1c0c366903504de22dc30481788b932a2c10e8a7d15061a441918a850c5e14045478a8d1c46247446f862120f6292c48b8b9916ee24545978b7f12b6277c4cf90531146298c2e48485091629fc589911a8b932a2c83d8a4b0a022a3c5468e23122a2dfc597899f13be256c48e88df122e0c8c5428a8317322ddc10e8a7d0d2218bc31090531146468c3f3882f106623445e285c9142a0c3c188820b0f9a079c2388dda8b932a2c83d8a4b0a022a3c5468e23122a2dfc597899f13be256c48e88df122e0c8c5428a8317322ddc10e8a7d0d2218bc31090531146298c1ad85c91b96458250aca8306462a143178a8b151a14045478e23122e41ec434821d14fa1a4448e88df178a292c48a8b7f165e267c4ef895b17322ddc31090531146468c3f3882f100a20cc4298a15016a16ac0664a158666004c0f3820a91470d8c1858eae8c431c745bc45cf86160d8c1e88d03173914067118a83149641ec546891717321eec5448b271d110c8e545821d14fa2a0c348907b151a0c8c2808a8f0f7e292c5458a7b213640a2280c323151a1e9471189171732228c813432d87e62162191ca8b151a0c8c5408023151e388c48b8b990fae087453e8a830d22292c83d895b13be267c64f8a870a0210bc1b88b2710b20cb45448c091a4514062ed832315022a345418a8b1496087453e869120f6277c4ad8e23122e267c64f8a87209a2e645bb885311a229ec310832d0b9e298c5ea8a1503ba14046eb83d11a0514065458a8d00462a3c83d8e23122a2cbc2ed904d14f6188419685cf17aa2dfc5318eaf1506292c48b8b9916ee2474483821d14fa1a4428285170a1e315445b8df50c12140427e85d521e208548904c5584560acc6418ff9151128564aa81650f36375c28986528b9f28545f0432da0f62a345418a4b1c46245c5cc8b7710a62344545821d14fa1a444ad89df14623d541968ead0fc60f442e74a15881e104445b462194962a2c1ad83750b920d8c5188a63199e315420788b686470c8c5468a8b043a29f45418691149641ec4ad89df133e388c48b8c9f150e18841ba836314623024531462186461c944ef8a8d0bbe256c2ee907b1506292c711891717322ddc3f187e7122a2cbc42988d11516087453e8691133e0cb43518c091b2a298c5ea81f9042a) (q (ReplayFast.packedGroup 6 0x5242b543018f1e1c3c2fc8c4085ef46247b8877081bb297c5168a5d05ee295c3438a4904062844526908713ae254c4cb8fd1122e247448a891f120e237c5bf8b2f0fb60d2c529802314c2379c1808785192a14ec83187cb1e7a0d1c06e8bf914a90d2e52e84650f1224545bf8a4d069617cc3068be514c10d2e52e891d11be2454597834b01b21a1c101842306821dec80e865e88470f9466487b90e064074330434b8d0e080c1a3834507ca33243bd860d19ca313217bca5d142229245269087145a275c4a989970696108c52f878905ee245c48a891f1732213c5bf87db0b52294423c8a611bce3efc7878be516562ea43e58f3d0be6167406c8343068e1df418b81ff0fd22c6c40a87e50f9204d42ee84db0b8911e65248a4d210e284452e84230b52294423c8a4b136a03645c74479949a284452e8a5f149228b4843842305ee16a4528860d123a241c8d584e101b2123452c8cc1002a11e45a544e1a356138452c873516960054254859e89c346ac516847916960054254859a88f31c0c3968478891b46ac39a902116960f9400a834703f2346a23cca5b05d61a648aa44658b522942211ca5d10c6247c17b8a2c8697297450885a914a6294452e8a11213a16ac52743018f4a379c64b87ab12721f5c17bca4d01122952165caf5232a2bba14ec5df0fcd0a0e3868fbc837f1b9c79f416da38a04e6165807b9b96460403d895b05ee01f465489a50f0a04e448b891d122a2e6446f8b7f037e19d401a86a700d23c0c0b68b2b1dda108a0dfc07b12b626942b68139123e1f6c48a8b7f123a237c48b87851b96460417b807d19521b540df816d116e3ee4141806908460fdc0c18d25087e1c0c76f428380fa06fc7dc88b700f6256c4d2856d0272247c3ed891d11be245c5cc87851b96460417b8ca90daa0f343d085db0bbe057c781844105be1dc43818c410cb617cc24285d1223e132a0dfc60f05ee372c8c08785027224545bf9063123a237c48b88e900fa32a45f68301037e19e456b89f320ba1b94770852918f20fdc14187e318aa394441d853722ea198a141c07b12b626946e5918105ee06fc33c8ad70f0a04e448a8b7f122e2e64294856d0be60f343d085db0bbe18b47818b8b0506466a0dfc22b0b9204e448a8b7f1b96460448e88df0f0a01f465482f700d24684831891f0fb6245c5cc87d717da0c044d2874b0792301c7eb885907ee31543f7805b1e7104e609c878105ee19e4343807d1f7219d403d895b134a15b414185010b52285423c8ad70dca01f482e89f31366372c8c082f717da0c0436a85c920ca0d2c153839d002a0acc17d82170ee20b6c14e83f707da0d6423281bf03ba34ec07e447989322fc20dfc50100f6256c4d2856d0dca1e146e582f717da0c041978bcd037e21446eb8c5516fe31aa232c50100f6256c4d2856d15ae1b9403e905d13e626cc3c28dcb23020bdc6548bed06021d2c3be830f062211940f681bf18aa1f8c030883b0f8e225413384e1091a11e436087f711dd06fe3c281511dce06fc428885516fe24ac2948d150f4111964108827104a1fbc3e388930fd62124270848d08f206ac4a387db08c90a7642c8761053a215408787e706620cdc412830f03d90a0e03d895b134a15b456b8dcb0096135423e848120ca0d2c1c3828301aa0344039821305fe392a1a5cdcb20ca172456b86e500fa41744f989b323020bdc6548bed060235044878df51c2a02ac14e820719cd0a0e4d2807b12b62424025856d0f4a372c8c082f700fa344c0d381b90ec201cc4878617017e15443a4407b80fa12c48e284ed00f604e6337878280f7471409c8d211b9646045f687d7050601d403d83f710b21722141c2f71b9646048e2813920aa348448a8b7f20c612c403e84ed1952247446f86212342245c5cc82830b0a0c0462a8053079a1e842ef8f030c02180c86d8d8906951ebe32f82c50cb51b8e1fb91228cdf4714307cdcb23020dc42e4412381a2048a211c07d19520bdc8d08bed060231544fd900715ad0f6e1c190ac8773177c68442f79c4601f68e2807d0597348409cc7bb134901f66e59181027235041b389a50daa1e14487807d0f961ecc17b867512b615b41658a15053a1c0c3b882df02ba220c43f886116fe2f942c68c170b910a761e68d25015624f40af888480fb372c09c890f230235044d286d500fa24e449e87d70fb61ecc33a82f712b60a741dc85a9142a0b2e165860b16450ee603f8bed1b96460409c8d4106ce46c41808f350fca206c1ed42f79b96460409c8d410f6619d41b389a50b4a16ac6bd8a150a0205b437c80f11a050a764d283b902f61cc45f68dcb230204e44878d4106ce01f449e87db23620c0479a87e510361f8c41589390fae1ecc33a88610caa1b542b6877105be427c21f8d4508761ebc0bf829d076a3d1c18a81f9041a3ecc115801505ee329a1dccbed1b96460409c890f1a820d9c03e893d0fb646c41808f350fca211c40d89390fae1ecc33a89a50e961b5462a852b0772256c1658a150b520f6e0d690090b910b2e2b684a11646183c39880150ee20b2c33743b98b5635ec0d682ef087d01f66e58139121e1e141808ba900fa01d403b8c5480fb372c09c890f230235043c28be517520d9c180807d18aa060c0c6885d0b9101f66e58139121e34948c08d4117da01f41628c770b91) (ReplayFast.packedGroup 6 0xcc40888a471b32252c4e5802900d6300c5cc878b13c21e8428b81630a0239ca03fc22b00fe11920f6c7c115ed0566237858280ff22ec035800715ee2bec4298b990f160efc3d08deb0f82451a003c0070b622e643c583bf03da1e844298d51073e14ea003c5b117321e2c1df81ed0f422784088884310a60c341c8822b000e05646f5839b1f2a0d6c1bb909306e20f940e28a17134635f454986392211001e5cc81ed13c21e2c1df87a10a2e044414b80291806210c18687d31852205443486b507fa0fb44d1829d00fe001c59446b597321e2c1df87a10222210c6378bd7038a16ec03f45b1973207b44f0878b077e1e8428b8111052e00a40358c0310862a7c1f68c6f17ae05643f587d311ea230c2d88c048c8f350c33645b1852e191c35a86f48a0304440148b9913c21e2c1df87a10a2e0a5c60186e51bad07b6280806b030f1f04579407f82222e644f082970f160efc3d08517180600a43f588410fce20943e9881510860c340f68c1b227602e409b807f030e2db2280c7c10b6201ac4df8037053a01ac4df839111763dfc5cc89e10f160efc3d0851702220a5c0148c031086214c1868dd702c6056489a8f950a02071456c8639852e00a44218b990f16306c323913b10d221042ba85730fa116c603587c115e626fc5128037053a2e644f0878b077e1e8428b8111052e00a46018853061a0ddc6828dd68a7737ac232c78b061a300c088802917320efc3d089e10a2e30a443482970fd621044218dd7053a16ec0028c3f22750e7e0888b9913c20a5c3c583bf0f42145c014806b1806210c429894b03a20dd45eb8deb1ce611941cf429d82222e644f082970f160efc3d085170052300c5b9829c88cb16ec6eb439f97322784421878b061a21a40e886b518dd0a361b187c114c90446429830d077e0cd45cc878b0f42058c0138ca508ca02d4146811101990a365cc878b077e1e844f085171176300c421830d1002201c40787d316ee0a346e38adf073e0ff42dd813688cb214c18683bf066a2e643c587a102c6278428b8027194a300c434846506ee031c4e18adb1cea3212232c78b061a21a45cc89e102da1ac442983bf066a1e840b1851708ca009c652806b1806210c29d8adb136639cc1ba90f3051a010c604839f15aa02c431d86390f9d14ee5cc878b077e1e840b189e10a2e009c6018843061a2ddc5be446580d60efc4298ca515e60ddc512836314e6303454e830d066a22ec1c88f7f018a0d6c0de85b1157e344c29d806b9806210c4298b990f160efc18689e10f4233fc70f851700d6177c41f8ca5066a009c3e987eb100e21040888464907f01ac4218b99077e22ec3a58cff0f16387c3d089e10a2e300c2ef80290fd6210464b85bb104e1b9c1868869039200dc56f406b97321e2c1df87a113c2145c70f8c0310a620fc62a802900d60dd48a2406b907e31545cc89e10dce1e2c1df87a11c3e33fc421806a907f2e6423189e080d732240ac8f95192e0714035883e991300a45cc89e10dce1e2c1df87a10a2e387c67f8c0310860c343e987eb18522054413884110d207b464b80b9038a44fa62acb990f160efc3d089e10a2e387c67f8c031086214c1868ca5066a0ddc013816316fb1f4c3f58807108211925b9cb990f160efc3d085df13c2145c6018843061a31546444b6d83be31ba45dc853061a2e643dd87bf16fa32545b9878b077e1e846f58c0313c2145c5b6829700c223dc3f38dd7194e26fc54e86e511761bd2653cb990f160efc3dd87bf0f42214c5be8c951bd6300c1868b7313c2145c5b682971bae1fac42088270fa6201c198884319fe1b9c2328c970b7621a408781c9152e3d244ae4c978f160efc186839b1f2a0afc0ef4c9593c20dc454e86e7152d3226614886896fb2e643dd89e108c62bca372cc0317321e2c1df89e10f42177c3728b7c987f2e644f086b102d91b9628b8c0310861e2c1df830d0dca315443446e58f1618fc3728c3e963b270c4bf8b1c987f210c69986b5187d31562dd8d93038a3e5261fcd65073d22ee429878b077e0c341b88c0d1cd622ea614c2971fe20722602cb991cfa210c1f68bd702b2349c28b878b061a21a42dd85e09807280c02b805300ee01e402a807521f2028404f885317320efc4f08c0313c60dc460684410c9234044414c0380ae014c03b807900aa01d487c8b9913c21b9c5f8c7c113fd2fb62d289e68393191c0e44beb9d3e301a22ec45b08b92ee62ef8b9c972b0e1c5dc4b8b9d0600525a4ca4706ea2bea5a2c14916892856351803493f710244e684f5121526965bd875e863318d418c87fc827b05dc0b9813d09fa030a4adc0f706b2088c1538014921f45ac8b2835291df17940a48ec489b318cc0998d651b72136458d48b7a01a1c7c1fa8c8891271544809488585ee1b323fbc8fb0e9343bc2f5419b8336006a2a6c6cd0da2153427f470d9a761d1a360c5f518bd19be1d5841b08320052331c0970126188a32fc3f703524022310cf7515cd183e06a85828b9334f433c800f15d10b4e2e482d30baa175c2a580148b9305245a44211812e0844848456b8f1a1c1c6c3453b955e16945794501891a2afa270c411002a357c10b827889b71a94601448d81ee0a9c6c48c3f0c1600521ddcb2b0fde3aa41dd44799bda3aca232c0cd000e3eea211c6a5177d0d2e8c18d2b22fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc34280d911ba275a342cb8f0b3a20fc50544cf8dca279c03c807700ea015c02980551b1a1a14267878b00ea01dc02a807900a6015c3e78d8c899f1b944f385ab139e01d403b805500f2014c02b8d8d0d0a1d244f5827913b6011c05080a30fee27fc26787b713c5133e13c89db0fee27fc1f2804700f201dc03a805700a6028c02a83f3141618345c787b901ea281c38188a1099e397a3fbc7c10fee278a41fc5f30c061eb43c789ee906b09e44ed80470142027c1f9843e8e932fb4372c74913fe1b9438189f3104b011c3458b0f16f638ba400c68b0dae397a372c09d13a61b944fb86a50cd91d2602a807900ae01dc0298075013a274c37289f70d4a36544bb87bb14161f044f187490e0619b23a4c27913b6011c1f991b11ae231fa372c7cf0dca278c023880111061f5c3a48782900309e44ed80470142027c21f87f787e61ad2372c9e3008e27fc5038b11123e1f6c37247cf808e028405187c113fe19fc3dbcb11123a241c3ae87090f7e282a3c5c9e304f2276c02387b3175646c23a2c08d00e51a0e1a88b9506b109e613c89e313ae011c3a2891f0fb61a0a3a2c09d13a61d144f585a9139e0e1c02387830cea1d244fb821b23751d2633c89f28e8b09e44f1804700f201dc03a805700a601543a289cf0b56279c3a488830fae1e0c33a90f912ea19e46c6474993ae1a0e3418a068e8b09e44f18047013a274c07b8d5313de0a9c6c485f30c1a182c50580150f1e405c1f28c3b236109e602a805700ea01dc03c805321f21f044ff8279140d17262a7841084f3011c05080a304f22c3c37389a4899f1b644bb42798d1627ca023c04713c60dc44eb4047813a274c02389eb04f2279c2d589cf091a133a13cc279099f276c1b189d684f3011c4f5809d13a609e44e7804b188509e61bb89d6808f1e041ad809d13a616142d485a5139e279c02581bd19b2275c093836301aa276c2e4809d13a6012c66c81bd024e03cc4eb80a100f201dc03a805700a6028c02a87c113fe09e487c8a070dce1d7c481806b13be101c1d690ad008e357c2678e188b93172404582130e8a01cc6708569002e13543528d288e8b0bf477145c9890211f4039808b05fa084c7714279837a1f044ff809d13a6012c09380d513ae172404e89d300f201dc03a805700a601547e28073140e277c17e827900d61efc26d81f911b6282c6c68bc321f1172666c81bd0096338400b84ab042e32e204eca03013a0dd44eb409d80ea01dc02a807900a6015c04e8d8d14061a1c2e4872b940e1e0c48f87db234e1b9634189d68b93172403a807700aa01e40298057013a36345018687045627fc3848e2f120a1f5c7d845c98b9227fc35ac7bb1415172650389d70b9227ca341c3c91fad172603a807700aa01e40298057013a363434180a10146079c37385c9174d18e62d589e68b9323445cb409d80aa01e402b807700a601d404e897713ae280c50389f306ea079c34988cd106a36aa2d8c0a101461c0c392875d13fd02764eb809d13fe015402b807500ee01e402990f903ce172204ec9f313ae16c46ca81f9013a1f6448e8a0304730dd4705409d83ce028404e823906ea280a2e4ca0306ea1a644ae8b751b5516c64eb805500ae01d403b807900a643e4501867506ea36443ec891d1c1501460288a068af703fc7fa453b894e19cc2cc8fa90b3d119678882ec87532bf485e83a4822311941d485e502222a3c57d8a6100fe245c29d8adf0a021e0c86e835b1da610444e8453b82222a3c530807f122e2bec29d8a2b06ee15ec3c1453b8bca0ea47698111151e298403f891708ca2bec29d8ac515be140486e84111f4d14ee0888a8f14c201fc48b8465075217940338afb0a7615ee2808ade8a772bec86e85a52322336455a45018b921a2c57b446582222a3c57d8a470f822bdc34c8a61081701fc1ba8fc6875317943e08afb15be2bdc3458111151e29841df807f10b6245c523878321ba0d6c1bb8a2b037a354c56285a5156a3364025904d01e61d142708b528223044456f86d508ca2bec1d4827b08120eac37f83b50e561ce43cf8a6115d22bfc495862f0fae36dc3c18501148d0ea6088853b075203bc4858b4709ea175c463814a875314ec2058ffd09f615ec14f86d307460ea4169c5eb05a515ee27d81110f6e17646d085b1029514ee13e853b1ffa1794826453b88162532088c11123723c5c4fd840b09f63ff2088c57b0a7617ac0a58111236e0b4a2d8c4fd0d5a43443db82548af70f5c2bd453b89fa1d2403344658b62291c2328ab515f63e6c82a89bd15be1a442f288ef209a005429d85010f0514ee4de8f9b11de41542f2904d002a16c45238465156a2bec29d8adf0d221b543bb8773122e2344429864b08de298488c82f9081217941c481bd0b06114c06283b50a020cc22d8cafb1f3641544de853b15be1b543b9905688cb26f482a8f9b0a761b543b98afb08ca291c82b8ade8a7727ec29d84f509f63f145a280148a773c5c3fb446595be3e6c82a89bd0ee62bec2f288ef08ca41347fe827b08120be4280853b15d21a94780453b8bca195433c80350f06245c468864d1f5e07742378e550b0637b41d9450195f60d6c85690cc88cb1b9c0f6439f873e177c2ee87ea873f1e843ce83cd0de21faa14ec82d1d49044678b88fa80ff22ec0038afb00fe214c1df830d1692) (ReplayFast.packedGroup 6 0x2b24dec14b0bad26e68c38902882f353c521841714e926de67187d5178d26ce3c58712935f29442b88a528cb30d7414988610cb10e7e3a48304814718bc6294005800a028a023c047073d26ae0238b1c934f011c61449a5808e39ca26cc005008e1362196c005008e0cb24d1c04720750c8e02383228c83001402386408777001402383ba850700140238282933f011c0028e788a7f011c002853e933700140238bda9333011c0029052932f00140238b3486cb011c0028364932700140238c76931f011c0028d1087b3001402383d892bb011c70b4087808e021a4a8c0471371205e0238005102d1226002804709112536002804717f122f60238005117922c6023800511612166023800510b100fe0028047007d252e00280471b6924fe0238005193d0a660238298921700140238bac9117011c445435f808e0d7a47dc047203d23d60028c1c91c3011c67c48cd808e363a461c047000a385232cc005008e196245dc005008e368a44fc0471d3521ee00280471699180602380050c0121760238005113d20fe00280471ac90a4e0238005052520d60028e74904b00140238ea88fff011c6a547f7808e001469b47f3808e00147c347ef800a011c7af47eb800a011c6aa47e9800a364a201c04708051f9e0028efa8fcb00144a847e3808e31823eac0471bbd1f4e002804710f51f460028db88f9f00140238de08f9b011c0028d668f93011c6eb40e9800a011c07447c7800a1f42006c00500191f1600287c88f6f00140238d748f1700143e64749800a1f1a395c005008e2c6a389c005008e1fca372c047000a1fba35ac005008e1f5234bc005008e1fa2042c005008e0212344c0470fa519c602387ea80c3011c03045c9808e1f9a1a3c0470fc90c1602387e2859300143e242c7808e2c7a13cc68917b1097e2a98622848b28d46c58a3a830b1a94674415785920c12028c3990742055c0c2403d8f0a3df201cc7bf222d001601c835b048a00144d189c3007a26dc02889ab0b52263c0de899706ea0d8c4c9899b0d4a344c10d8d0f22b5014601c8279132d00e6163891d0fb201444c98039132d01464e18051137e26cc345825f132d0b1e4e182c700a226fc34589b2858f1e0c4e14245848a269c4cb85c913260d1c163898e8b93270c34b825f04f219c212fc9c3138e00144d1803d04be26da163c9c3138e00144d1869706ea102c4ae899f122a2cbc16386b51fb50d1e2d589c284f309e44e1425f8f06245c48a807f165e267c01682c6848b01444df40998c1637f2028c00504bd00ee1f28c7e807326cc4e186931c61001600285c9138500164e3899300a2263c4e18245133600f44db803b007200144d7802313960fcc3c28f4710c224e45f285a90be616ac4d58b23134d001602389c3048a266c1b3899300a2263c2178005127e1e244cb82c706160f2442f88631732214c48f87a1164a27f46828fd10bba0a5c324809880a3265c4e1824513360d9c01e89b7058e218c48f834713961ecc02884cf134e1a444d94051848a266c4e18367058e2cbc02889c6868f0d1c4e1824513360d9c1638863123e2c3c4d94245938609144c985c986f6270c4d98e0b0d2624743ec8e31132d091601e89b7048a17244c783871fb117264e185c90b56269a122c9c30b92269c12286b5938603dc338c5a5135518e631681130b05172601e89b704361a942e48639093e19c44c783871a1e243a338c9ab0b52270a31cc03d136e1a9410d86708b9300f472e89b68b63183459144cf8d4a128437c4051808e0fcc3c289ab10fe249401c893f1d4639f4693835d00a217d40af8f3521d900f601e8996848b16ac4c7403d938600f44d5824511be2474267878304f30d6c1b8837706c6268c4c7899b1afa36242e48b12848b270c122827887bf2cfc13e83de807b00f4267c9c3048b19e44d9403d938609144d78571007200f413c88db11c2237c3ff891d0b2a17d44e589b30c5e133c4e3878917321e0c3cf8869063e265a267c9c713661b9c1a3c7bb137d09e601d803d178a26ca12fc7c1134509164e38245137e270c01d803d136632dc3e089a306e2265a122c023139612cc4d940a3862a3cba050c7132152117c8b6409da0f626643cb8ad080f31dcc3c4865b159101de13e8275028a04ec279807280eb06c40768c3c80af112c12e825f042a3eaa02ad18f1939014e4869014808f011c501405186ba2172023c05500ae01d403b807900a643e4028868b13fe469c02a805700ea01dc03c805321f2014434589ff0d6a281c02a805700ea01dc03c805321f2014433c89f70d22279c04e81f904f2276c023883507e61e14441887f10c22dfc1a38be501b217cc2c68baf13d5014602889ff008e1caa028c04700aa015c03a807700f2014c87c8783123a241c05080a300a1027e1f29046813b011c04e89d3014201e403b807500ae014c0518055099e027c33a86a313fe43e4587891d120e014204fc9f30e92133c3368a070dca279c348891d120e245c468809d13a6027c31c89cf0712133c03c807700ea015c02980550e0616c4412897713fe3cc40ee82448e93027c37289e7008e1e0c34b8bf08c731b9431c46858c4a160a04fc6e513ce278c04f85ab139d027e267874913d609e44ed809f07e60f9c50589df0c1a46ac80a409f84f2276c02380a1013e10fc441887f10c2)) (q (ReplayFast.packedGroup 6 0x237c4838b990ffe0d9c3a9879902fe01e43e986068ea71b9c75b8033079a222a286c8a5159e1a2c37387b3122e23443778b69123a241c46f8efd1f5e267448a8b2f17320d9c4b5850d0ea63adc7348033079a222c1a38b4107e30fc439547538dce2b3c34587b3122e23443778faf0a1a32144528b69123a2674317891f0fb6237c483896b0ffe0d9c3cc817f00f2208c44387d313fe1d4c5d585e08fa71a2c3d9891d120e1b9c46f8efd122a2cbc48b885311a20d9c3e990512386058c3f946ef959e1a2c3d9891d120e245c5cc88d112d60d9c3738c550dde26844528c850ee6192c2868a53238600cc0b187c8991332248104c55959e1a2c3d9891d120e1b9c62a85330ebe0ba44b58917173223441b388a5190a1dcc52991c30066058c70987c899131bfc13d8610990b2b3c34587b3122e2e643738b2514a52296567868b0f66245c5cc88d106ce1b9c3bb877b114a1e7a62acacf0d161ecc1b38c5518ef0f2452948a5914a1932630cec30e25317e471831506813176471820c914b2b3c587891711a20a54345896b0eee1dec452891898ab2454597891d120e245c5cc86e718361e7c67d87771d1e05fc4584c4b956e310e2d28aa698771efc5694c2998761d745e3852f0e5527ce3178ac685933204164865d0cb6070c3ea87c51d763b224f4ca0707550e666148399159e0dc45878ac687332b3c61e8ad3072227cc2178561056a31e41db83711a7e2ea409b843d13d2216c5634137876e0c34441888110aa210c198839920e60b040c480b102aa04da4f4cacf187a2b4c1c8842f0ac227cc15a8ba91a7e31e41db8371030627a4440843b0a7e0aec40c88450c820bbc2d4805b035927a61db830d10a6210c198839920e6043c160890a856b0edc1868371127224dc49e88550fae210c3ed8c0d06621e0c1cc9073087a256421d823702b60ad40be80b113d130fe3438ac8987b1eec5664c3b8eba1d6414b8511068d30a648b807f15a1308e42282ee983b1efc7cd463b8c761e2a602c7c115992fe65fc8ace9807008c5678bf1122e2fe63c1837114a52fc6011807f14a52fb6563802315bd2fae72c8a3497b71c943b8476983421da25ecc04b04b2051c10a801517af034421a4bcb8c5e2f143d7849296eb1e3c6038bcb07922f3470883370efa0c3c2e185c118be055429c8b74850728e40118a4680f31954141872b0eae14bc03c417f923e1f6c48a8b2f07e205fc21e474f8e9e0a0c0c0c43b030211025dec7bb1f352eb63068fe097570f348ab4b97835a1102035c91700d61fdc5294b9595ca08ac7dc8ad515ce0db4705891710a623440f385db0792394c19b84130c9d178e03088c50bc5243639e890c970f0c2c7204b7d810a212a5bdc7bf15d102fe09180bf00292dd673e8925103e1e143d683f701220f24594871310221fa42e18b491c0a0c4409a4b1d963a1b3a3b0c1a907ee1d825b9c3f313252db65958c6b0dc911ae8a5846a96a702bc1a14b4f84f6439a092c1b301e604925a6c30b07e632ba5a4c0b102aa04d209bc13710221caa5a2c3c30f99098e27284dd04c60e7a59ac14507592ca659580910e552c7e10988ca8d2f1a5c0d641ff8e2207fc6254b1d89f6005234bc69710392c6e23b864e9157012403088aa95ff10746954a3595f22bb45798ae50c6e1c146384a0b907a1caa503c16b0959280e2ee830493ff19743778f8a93f71f1c7f549f783c20cba4f9cd5d1a9a2a3a0dbc0d5036d27be4e982dd1c862af42d48a2293d7176c209400d8ef60c3c188864f001a419a4efc37513bd06de1c481b693cf047c0b380c293c719c44254565893e15924efc69303ce2e1a4edc3c9066e394c19780c50c9e1ddc2378bea8abf03cc58a412380960e1c2af8073184611f415282132322048a152c25b054a09722afc4810abe13524dcc3871a250b8638882e0914b384c4e548978e1e1caa397cf9f0f5516d61ff8e268a6b33dc470404f809e0c1a249c713105e082a21ac1b301da047a1bccdbd16462dc4350872f201d0d361bc8a28867705bc274428b883a47045de416f90ee1caa06bc59d02de035a050c34d0185000e33f828b0c6e1c24050833b185a000c47588e9188e240c749433b8cfe24e449d8c47120e3a4a145c6370f1a1c248be87a9127224dc62388e90cb614d467840a18f1a19fc38480a1092630b400188ed11d224b4481879d1c9e1d5a001c67f137210d40c78713105e1ad4452872b0f1a1c246789137000624ac4968c470fae241c61087830eb20cec0e5822f0415000e67d879d02ca0a2c28485b5068e000c27344938cfe24dc49d8b9911d2241c3ce8cf10eae142402440a1886a19fc4dc878d0e12229c45580a10dca21343d48c411e9a31741fb8937045e2e6447482ed19f60a2c89b44358cfe26e431b878d0e121eac5f490a9170645b449c89371276142429a8c47173223a44838c2119f644dc3ac8757051610d411784b7169d028631b88970dca063c2ff90a90142124a4dcc6370f1a1c244ed893b1c1e3c4415f89b922a9276e384890711be1d6415b8c2093af293c4f08a7c93a7287c2d48ab893a3144c4e549cf852a272e0b287c8938f2bb452c836314e1270e0b6879c827b05240498923075a3d0409e83e2937f2bec56f902f15d109fe13f8aec8a8318142e885410c59030607b80c11f450b1e0fc82c71196) (q (ReplayFast.packedGroup 6 0x1ec3cf8b9d0de61bc43e487cb02be2eac3dd82b915a601a41fb83ed0e260214448884b128e02240f38a528113214c5cc88d113b6193c23b800900160c7422e407b80d62b4463b8a9480f32b3c1748783122e2e64468896b1596270c7988c1b1c26273a019c07d159e2c8c55b803300f201ec2d48a1d070e3e3203dc07915a22ef417486a10ada01ac5638a95159e28e43dd88a51c162b4c48b88d1173246b403d872501121b544424089959e2764529407b959e2b1c4b58acb00f6270c60d89d1138901e60198ac7159e2b3428d80790f4a01ac3e14079959e01f44b58ad315a20ba43118b0f1502245c7f087351596283c49f8a5280672b445358ac700d62a540198acd00f201ac5358ef9011201ac5678a9500fa2c8c55b896b0b1a294c8d4832c811301ac54a8ac700662b345de8acf06ce25ac5f289f1126e2e64529830b131e1924693407d80d62a5456785f305ae158455b824f0c4e2b4c3318ad1107215b43438ac90d422b1c03e85a90112287451c89090096294c2a784ab09aa0f2483c802108d23be44a2807b161101f60358a950be601f42b0824f0c4e2b4c5de88390d0e2b24350856d0cc60b5c48a8b7f17ca29ac6558d310a9e12ac00a8cc706b20d4c83c819d014203441c74687958e2b3c2f9824f15a22ef40358a950c4e2b4c2b08993122a2dfc5e98ab7198602444598687122e214c5cc88d105d2294c4f9c1e713b5264e17488c5959e1e0c33c8ac691671ad446280851096294c1278ad1177a0ba40358a95159e189c569874b07922b1c33c8783173a245c48f8b9923461f6c8d685e105de2eaa41ccacf0ac2312a313c7bb049f294c1278acb00d62a545668ad11ec62e6c61d424f849e2b4c3088acd05ae01f45688c3b122e3c545f88a808c4701ac6018a948c172b442cbc033158d093e5688acf05d227cc3c287a500d62a545668561156e17cc48b891d122a2e644838b7f1a7e30b482287ad19861ea45d28a8115963be438486e515920b5c03e86ff04ea01ac54a8acd0ac225ac2cb86230a96093c8cc86cb043619d436a8a390d5e12c45ad459780d620e41da83e30f3e1e840a888b28ac30b5c03e85f300d62a543aa860d15a62b442b08acd0b2e24545bf8d3f185a2a0478a8aca8b2f0ba44ff456195a20ba43068ad31f3201ac54a807d0be6158433a859714d63be45f28937127a2e643ed8c770c15167e17d86d50b3d182e3cf843b0daa0b7c2cfc6270ee1165e2b0875505ae165c567901906b228e41118c3e8b2f158403e859713262b1a2b0cad105d22b3c3068ad31f3201ac54a860b0eaa0b5c2f9878313e2245c77c85611732294c592859f0f6209ec0b647b18cde1d1e50383b28b3f18345698f99159e2b44174806b152a1e0c48b8b9914a62c9436a82d70eaa17cc4f88ef90ac2182c03e835903f2088c1688ac90cde167c7a68d1f1a2e2b2a16bc7b50e8e0b5c04b81a300fa17cc31187b1158e2b3c34986790d2228e45648fe7154d1ec60358a95159e2b4c1f287b114d60d9c4f8cacf1f32302a3d8c06b152a1064540839914a51d1e0d183e500fa01ac30889f10856153c3d88acd158e264c0358a9515a617cc3a38bf893272b3c349867914721acc56447b1959e17cc3a58b410a362b3c56987830e8f24545bf8f9b0f5901f62a98c9700f9097e1e48993061637a203ec7b11f361ec456987030be601ac54a8acf12d61ea449c89370fae2e64474825f15a20ba43c18ac70cf246b4564872500fa2b2c4e1879f16be14244e5425f8e062b3c3d88ad30be6154c0358a95192a198c12f8747193e2b3c1b3837b06fa310a64ac703159e1ec456985f30f5224e43eb806b152a1d5416c8c950f663104535835b06fa0d5c07b8a1c993f146c6204c9785b6068c00a4c4394d628e46218a1c992b146c5674c858aea21a262ac385121d15368d2854c9887086c7a84c0585b61d6e0d1855300291d161858e8480d730145688a530f7e2b4c7cd8c3b122e2e643a28e1f00d51d161e887450f3d01ae4b58c3b122e247448a806b120e2dfc5978a810eb61d163738ac680ef09ec13a8077002a13bc7c787448eb72e644688f99159e1d2c529842f0f3e1e743ad87090e1e1c445648c430a1e321453588a3010a212c62a82ed0a361d7a62acc55159d3216567802d1472315634c8ead158d310e4b589ca8eb73e6456782e912d61ea46928c55068e310c45480831e221d6a62acacf0e96143c28d87569887063c18283470dca211c3f290391f9e119261dc2e90e9627fa5a0c2e915a1159e204856693ff2b3c4f9c51b0f0522965678693158d1ffe37883468fa716ac55347998c5e01a44cc42e985d2294a2afc6a7017d06c60d8855e85d32b3c1b88a9506c629ac1ad837514720ddc50e82e900fe2a042038ccf15921f04566867f1732234460e89f3158e1b9c3a9c64d0ddf0c9c3cf42e9891a307449b86ef05d21efc33146ef8dde2b243e08ac7159a12cc61d46ef891a2adc567821b188614360de804b0d4a06dc67082a500e50ba62f9861115a61ea43d683e50f822b343848be1159101e63dd8ad280671bbc0198acf0c5e01e4529417f959e1a2c48e8bf880f31b9c1b881e1185500ce567868b0dce1ecc48b88d10dde2474483862f173225ac4528c850a1a326c3af82e900f2384c0198a5280f31a2c37387b3122e23445b4891d133a) (ReplayFast.packedGroup 6 0x10345508367007a358c1da8b3f14be2b744dd8c7312862b9c33c87b312aa24540ee8b2f17de232a01ec01900661e2404e8f9b15fe29dc6958b6313ba00647cd809d081a066c019878915f22a841b383e50daa1ddc3b98add13761d940d78ae70cf21ecc48b891511a22cbc326834103ba07e4465401980463c6401e81490032052c13e80670da61bfc4ee86c709f6159c858842a80cf008c78c803d0032052c13e80fd0b9a019c36840fd80463c6401e81490e52265407e80190296050c2d987770ee6048408886d50d8617447fd85530696337438683b5055e07740398b2d0a4a235c5c48583018a0cd47b9411190fa3b4c0398015055634ea07ecafb0f0a2be2033c0231e3200f40a487290e0600640a585b3045e3c2479d878519ba0ab457d811107c6232c58f8aa303f20884141837b137d006608f802300322bec2d98f19007a04842808afd09fa050c2e580670222231c13d91b30da62ba43818a190daa13f43b9891d0552237c039865b0a4a373200cc5b300463c6401e812109fa007c0a481430ee61e1457c822f168e019c36a8ca3132a3d4c07e8917123a234446f864b08de11b469684850032248413d91b315cd03f60118f19007a2be40a1822f00ce328c7a9801f168e087427e81490f0603f41ad82750d5a154c60280191c6646cc1ab8f7306c6445a090cadd0f0a2fb208fc4fd04a903f60118f1909e2008c78c803d028601cc27e801f02921dcc2e580670daa328c2928d2d003209ec8d986d3006a42546028e33059e03f43c28583075633d40fa8c731bda0e2412b40fd89fa01cc03385251a5a006413d86d3180a008c57e8111049100f618380231e3200f41d8827505a500f60118f1905b603f43c28afb076a298408f8b6303aa13ec01e812115be07742808954823f008c78c82db01fa1e1408f8d1f0bca2d1c8368173020200540d181a1027905ce8368b4700461e145308aa315f616cc01e823100e605cc06180d90342005413d83b307ca305c431891f21ba14045f6423184ea0abc366411f8046044207ecaf9023e2a8407e837114bd03f607e811f85b6008c78c83d71f8a13d45b1852281fb0b6c0118f19023e04040ea80fd018605cc7598cf50746106c58e40fd80463c6416d81d515f2464407e8c2683ab2d8c8c184fb2161047e5508d1f14be2be41da82db00463c643b98f6714ee149c08f8b6307be277427d806d0daa1c046398add142a04840ee81d512aa19e46ca8ae68243008c78c9183119623bc504411f823e2be406180d9182e217c430886310a6220c48f89f9087610f43c18237034e043c33a8a45145203b44d88ac30b4a17942a08ab31ea6160c0c28e611211047e57c80231e321ddc227833110a2214c59788810682237421d843d03f2036411881a7021629145148121023e093446580c28a4f05cc7598cf507461b3216dc0231e320b6c27d86c90d860ecc83f88ef00290b6e2ec80231e320b6c6f985238bd626f216dc92305b61d6c2ec430780463c6427e8b8d0bae17ac356855304ea43bc15783af1cee0b6c00c422f80463c640a185cd045e3434627422f80463c64183814b0b9a0524117801905b627342938f091f690aa63b98917123a234446f864b08de30ba117c0231e320c1c0a58af902921ca47a98af50e062b742e681430ee61cdc2a88ae7006a2504237852300e643bc15482ad0daa192c46788d511a22dac48e89030cba1e0c3ac81f906b608bc12b8a44860f17340118f190292050c57e877315f209f45b186d10e061ca436a85271e122bd40398fb515ba3d4c1568cfd16b207e4504917f0a8e2b9c01a8bc311b6311c46889050c961d5c23784b909962aca10ec0231e32050c0a5806719461b545a384fd02921dcc57c8663158634647ae85a5209a231c5598c7304f6087410b804b070e1b4c6dd83068cc713f48b1402f84f61064017422d845a328226cc63509b1189e03f903c8c47008c019415d910624e40ae843f17522cac34b460b9416099a1f1c8a11d8105de0bb83e28b2f07643a38cec8ac3417c8c944b7896e165228dcd0b00e5121e6358b2888bb009c0148336873f139426e839e886f0dc4743439983ce36dc4ef832f02c2021a1b4c7d50622321218ec51511990c6e10581cb00163052174c0b316a50a1e1f687e7086e20441a3828706350b5e34c8240849f0c443c5417f83ce356a0afc15b0661028610d8d1b00fb10445f0407b91c230a203cc915165e247446f82031f260da42438749062e03841a2406b82d6006a019c07915a630f40358a9515a200cc2cb8a6a806701ac54a8a53159e00cc5538399150201e4569814f00f501e6567807914d600cc553807d014228746c4807a81432b3c01987d281130bac6cf81e718f61a6a03ccad100d62a541f98acf06ce00cc553896b011201e203dc5a5156d01e656787830d222b1a019c06b152a2b3c4b58033159201e4535836700f62b3456887bb15a63be446280898fae2164529407b94d601ac3058a9480f300cc5648acf00f62b3433f8ac70c5e02245688a0f00f102265678ac715922b3433f806b152a0ce403e8ad105d21b9c0bf84b311aa241c46f899d15a63bf43118a811fc21c0c4508f0d205e05ec471849280f72b1c5688bbd05d22b3c035874b067200cc56484b1152a25ac33c862f0f06245c48e8915123e2e6446f8b7f0fb6)))) (q (q (ReplayFast.packedGroup 6 0x8c01e841d012e1ec416a8fe100ce1efc31282d113da0d6c13087bb211a00646548b0117d61e0c48b88d117321e7c1da90650516192c8ad815880cf008c01e841d012e1ec416a8bac807b1eec01e841d06b2088c04d8cc71e82086c1a9835b0046006484689130f06245c48e88d11732241c0338fe10e0619a439f8015028a1efc6589099076a393414080710a0611b4237825320c9026e20e8359007a086c57c80190f76244c0338fe10e061efc04d4067807a10741ac82230c2100f620e8359004600f408c8ca9083a0d4c1ad835903f200647a082271cc61eec84684c902422c043818067023623ac4959099076a39648328e4d205e098435c8ae08237311c3eb87831b010466654841d06a60d6c1ac8023012604ac08d82d905a23f841d583b3076a11240b5838f003a03443dd8625211a2c04835858308de192c08188d5123a064a081cf1315f103f66548193122e23a435c8a3f15ae36dc52c40cf95f22bb47e18ada813b02543b485830ade1314263825880db3d0403689e8807b076401e83b30f76132204dce2115d901b67a0828100da12b203dd033007901ae3a1814f0205019e3818af9083a0d641a981f91c660d6c399873f15ea2b9c74c8b16807b0eac03583b280330064507802320dd006600c80330f122b74067801900661e247cd803d0e6a2b9c57c8727132a19fc04e88a1084205ec381898300ce1b543629033076606740d18a77043a01ec2cd8ac30232066c004849101fa1dcc48b891d11a2237c326809b03ba0b1a03dc019013a00cc3c48f9b007a228421080670d8a0eac39a8ae72066068c53b821d0e4e26ec15780730d86033c39e8d47035d019e0338019013a3e6c01e88a10842337459a80cf075609d436481d480cf00647cd803d0e4e1cd406780670d5608ac019878915ce2be44ca867f013a22840bd870313061e5c7cc8777076a08c4117817301b205c422a8783205e24541038209165e0d0c0cc842f1f8a10142828a5f10f201ec3e2419980323e6c01e809d114210848198275033205dc75980191f3600f439387350d5222843b484c50b0501ee33f87770f0640bc2278955123a082406481e9120e237c03d4173819e019c1248777076a006401987891f3600f439a8ae715f21c9c4ca867f0462297c22788a1161e247446f891710a608bc381902f04121aac35480cf02f6260c0b989b70b462b0a0b9c0c51c7e28a40d98168819f08c400c80330f123e6c01e873515ce2be439389950cfe1c0c242817280cf033c0b88019013a00cc3c48f9b007a1cd457388a108422be403381a31615019e06781710032027401987891f3600f439a8ae70e7622841178067033a051409d8f170a9a11a428c859b0336132c85d406782e2006404e8f9b007a22842109183015a019c08cc01900661e247cd803d0e6a2b9c57c8727132a19fc450817b0e06260c561902d023105c600c809d00661e247cd803d15f22284819827d01da03ec61341198cee26da067c019013a033c36890ef03aa0e9c118822f02e20064019878915f21dcc7cd803d0e6a2b9c3818727132a2e8c522873d003e0ce411487bf12ca00c40a0825704b2046489e417180323e6c04e803d1142108439e8d47049206940b881af00e5092600c8f9b007a184c450422f803200cc3c48f9b007a1cd4573809d1142108453b81a300323e6c019878914ee00f457c822f114108c600c80330f123e6c01e8af9013a2284210835b043a29dc1a9822f81e603fc613421d96062be20eac01900661e247cd803d0e6a2b9c04e88a108421cf457c83ad033204ec6a38073034629dc0d783670f7e2a820d7c01900661e247cd803d0e6a2b9c0cd90bb08f611b20d1c70315f20d4c1ac835b106d066e00c80330f123e6c01e873515ce2be439389950cfe1c0c1d288df123a03f20b9d02d0749033e00c8f9b007a027445084210d920eac279803d0d92007c00c80330f123e6c39a8ae715f21c9c4ca867f114205ec39e8703013a1ddc3b983b51f8a2a844b28a5f1f560dc47d6902f122e247448f81f910a6237c3ed832f1d8e0e947ea90ff03ce40cc6a38ac3217612440a083390925019e48685a2807b00f40678019013a3e6c75f8610807b006404e803d00ce04f636680770d95033e00c8f9b0f72006403386cb013a1b3413d8f9b0842005427784f90a9a00cc3c48fe114ee2be42068aa106ce15241f2803d00ee2b743bb8599158603f448a8b2f06862d0c06c8a29019e030a07ec0330f122be47cd8b0f0f762652033c019013a3e6c07e89bb00ce107409e812104f633d4726413d80323072033c13d003200cc3c486d501fa29dc03381211f3504f600c80330f121b5407e8a7700ce26ec04e827b167e0eaa090c6110f71047e308902080cf0064019878915f23d4c4ca8add007a02747cd8f990d621ddc3b983e5083e10842068015154214ac1b387b31856019c48e89150386241c5978e8f068603640908ac301ca047c04288b110623c341064121971e3e6a08fc77715f23edc52283670f662454597834301b21dcc615891f0fb6252448e89071d1e245c468864b00ce260c5a1887b01ca1694514845508e61b9455987f3104203447c58169078e3f22088c6b511fd03f600c8bbc80cf1ddc1b38b330f6500f600c80330f122be404e8f9b0eee1dcc13e8aff13ba34ac53b86d507ca) (q (ReplayFast.packedGroup 6 0x2084415883b0dca1d24105826702620fac2bc831705d2038405d40bf8f7e02fc52e41f5873e171a0f7c6371d721c5a0dcc7bf14ba0ac45d980228323426c84c4147844209ba082c7590a221d7206aca93153e16a42b68a17140a012c26a848101463e8403981b9004203544dc862d034212ac08282fb03ea051a051ca05093e012c2b68cab05fe2f6415681ef0ee2034421a8730806b29341588d5106ee285c05182b11aa206445268377142e00d41ad85850b4a2a44353804b140a15b47948551092e34a430b81231f42374a234c123024b0f7c6e94035949a0ddc50b8d51056200d4051c139152500d68638a4d06ee285c6a882b103220d6c0518035024a2a4c232c7551b1104960258125002a11cc237847b08ca2a6454e867f152e184423487030e76120a243c92118923752241cbdf153511ee2b8862308c911ce2c28563099a154424b85491a5211a42b8846b87be10e2234ca99152e18bc54e8b3b15463f8453d8aa108d21b9c233c92513c1028e1588a4d06ee285c1ad8d51009604940c8848516262a4c2c48467099a158c00a80a308c9119e0c88a99152e18bc2378a4d153a119c64c88cf11aa24b400c8aa10ffa0c7c3cf446992fa2322233ca9d0dce05ca232cb3b15450bce23282f280b3016c02c444982621362023c789008d000618780008697101c1a540bd817a2b6a18cc21d063104f64ee813c80071b64001401b8b66006a00ec5b3003911162d984fe8067175c01944398ba200ca219c5d50065052e0a58032885713dc0194143828600ca0a4c149006510a630c8032884b1824019441f8c0a00ca20ac603006510362f4803287c7179c01943df8bca00ca1ddc4fb00650ece30a8032876313f401943a789ea00ca1d1c019164d0e5e00c87a0870b006448c43838032301a02cc05912b90dfe3c3893e86f70fcc32c4001800225421b3c3630e890d763c78b2883ff0ffc0ff40578892015a1abc78d07750d5676b899e86970e144b443318f123cda18cccf30b410c1e3c7848685eb0f045a242db8f1e2db216cc39113210b2e00c82ca85ab0dbc32f42d387061382168c37120a1090e1218af8859f00647e942cd98e62be2146c37105190b1e3c78b2a828f1a940a342b78052222a155ce3915d90aa68428ac0854b1d548454283881e3dba140c41118a909de350856484e31a9485740a986ba02a2108c029134d024e0498210829b1a940a6426d8f261c5212ec40905e909662618f0681ef0e1c07b407784fa01da12ac9d315b509365068ae483930a5c0e44249896213b2118cfdd14e9003e3dd800e845f186c52e4227960a2b0210ecf5315f107668b88ab083af43cc56d41d5a19a2bea0d7d17715c9068e59e8af8833734f457d40438086290a051c2b11aa2085c1ad8fe4806b0ac46a88a4d06ee285c54e81391526085c025819104da19fc1ad8fe5228e36a41a883e5059a32fc12e80350066028c54b41998f8e3c820c8ca4d06ee285c6a882b106b605c40c88a9082e3012c092817083230d6c1588d51149a0ddc50b80f70f7905de3988ef282e3086c025817081ef03dc7ec416780961a940b341718d4a3f640b390f51e65059e10d84db054a3b44667402382ce0ac46a88a4d06fa284409c8a5102e60064136835b004600cc3dd86111fc22c3452d8ecd1bba41242958a4b027226bc528822b0672012c2b18171125624944698be3188e29543738c99063211bc2668485178a2f2c0fc85f7211e0d520b8c7a31495059e1588d51149a0df4508813914a20d6c0b885a5149e012c0b38125112637720b8c0bf149a0df450882b106b622842128cb282cf1a9c7b940bf949a0df45088d51056202fc09ccd890eaa085c0b840bf817e04e441487bb1b5902fe52c817304da008c05f8177228d04e65288a4d02e60df4508826d1aa20ac401989af02ce298401e8a4b2136064446d8b9902722cda0c8c37d1422059c530803d149608ac19c87bb14b218dc00c8b0d14b610a44c08cd50cb641c466b8c71125624c429782b7086610e4132877f09260e5c2fb858f0321059e52c8971127216946238a4f0096059c242837f02ef296c4c0800282cf1e0461240bf949a0df45088d5105620d6c6a98a51209200d402589090ada3ca409286050a92154430b85eb0ba618b40b380be82e7297c57c8371154105c607b838706a905ae33f865c82571e443d6411b84f64254580801902020ecc88b83e506c6302a003c9c1000e24da04ecfb921a9026e57c8a8d15ba1054522409788d619aa03dc5711ead01b6319883e80d71a9c59040678f0601fc48b403d807a107401180190f764234033806d0b2e01ec4f6826106b601ac57c8aef15ba33cc57a8b0f122e048447487030d7101ae3df80970046107401e806700da01ec130859713da075c13887bb211a006448d812101360e1c03589ed070e107408c8fe320160a2c68f81770139026e381835b071e03f40798fe2812f008c20e803d00ce01b403d82610f762bb46fd87bf15e6048472c870318e1019e011803d083a025c3d882d51fc21efc31282d113da09dc3dd908d0232160c237806723220e1c23389131be21114081809b18e5019e011803d083a025c3d882d51fc2019c31282d10f7e04642c1846f13da0d6c13080930f763d74145838f076a347c241811b13de28d208dc6a5231104668ad84788137) (ReplayFast.packedGroup 6 0x16943ab82270aae11da24bc6d50bb63c2479d8be907ca357a23dc2b100720d8c20b805303b2006452f81bd1ee61bf41ad87030b4a089c04c844308ee24945bf847b07be17bc3128599094e120e222896c88f7014c53081b50c5a00542f987ad13820f9478a8a4a88ef02640de805314c21b5464e879f0bb60ed40da801508db0be41288452889b0a4447082f31dfe11d442386350c0e194a225c0f10df1110e290856e865702647c1431b877610e214fc3e507f2114c7e28a8a851b0eec3654257812e0a7c18d843884531bb41a34127863603ae1dd8075883e10e201cc07514ea045c20b82b106b600e42368429037a03ac1f2845305f2445c1148b0681d729d408b82b1037a11b4509842903aa00e403a81d903ae1a44524835b003229dc88b86e701d61eb45848b07127224ec19383bf11a6241c3298a63013212e42b38e2b0ebd03ae53a846d1426075c53b86e70852445c01c807503b21a44524811712ae0ac42f980eb126e2e642d28c59044e0dfc2cc8099138e1674253856719ba26c2075c5f314ea11b450981d714ee1b9c214911703aa00e408b8a490562383c4e380eb0bfe06241138cdf18fa298c2cc859d136212a42b38cdc81d729d42368a130852075400c87ab0e222ea4524807503b2075c53b86e704ae255c20b822b056210bc37280eb12062e642d281270f3a19041e88a0284af29d4348828516ee0f3c0f4892b1b86234c42a846f0c9a1dec7d0812d98260cd2075c7ab0e222ea4389880d0dca211439586e70d220ddc179875f0ab60d1c1e8879f125624bc46985a50c8203ac25c864b1b861de43bd87d1065604b43fa403994ea292401c828d14e500e6158803900ea1d2c3548a75076a07640eb869114ee049c495892d11a6241c3df81d504ae271c8868707054312e44d042578e9601d41588a7503b21a441da81270b4a089c08b87bf03aa02644928b7f125a241c53b8019082e095c15085570ade268428c85210e061b2a150c099089a06d43aa844b08860864785821f200a40440688fde84af3c247d082a10c4a166433286cc80730ac412b803908db29d41468a4884af075c53a841705620d6c23682f90432095c0ee80310f82284c1588417076a01d40ec8a750d22110c00c8a771d1a1b9c3818dc309723352236c07503b229d408b85a507d7089c114c7552029049e00c8c6514ed01d653a8117056201d43df8a7880eb0f8c20b8075099e43ea03ac7a500ea0f8c20b82b106b6445c0258bfb037a3c7c0d0850c80eb105c158835b14ea0f8c093856300962fec1f5801501ea01d423984af045101d620b804b056229d4093856307c60fac00a846d0d4a0854268847d00e911b61f1911687d7086488b4127822e0f8c20b82b106b610a40ea846d024e086487d412780962fec0de812703421d5478f4127809606f409383eb222e11ce0de804b099e085424d80751e3d11b60258bfb208629bc3528d7309a612ac28644298f7e0ac21f5c04b212e15f426643e38f820ac21e5c14300650ece1ba8042873f29dc01e8a8c86e745ac870835286c3052c2194195832a18b21a8c4a708d90c6e1f1840d00e50bfe26985511e510ab60a48425086509be1b08a2684db10542ce40c181823622102c6370f1a308467191b5040a0c6a133c2bf0c1508fe1858a8b007a29d20f5c4d70871070e21483b3002906e61b98a26829b1fa42e440e194ba424c7148ef3148502ee57686d915e501e625c880080a7014c3dd8a5a80a7014c52a40599e02047a029ca5d0f7e293434580bb029a2c3c48b891d11a22e6448387d900a628b44c28c9b0a6601640f2807912a600647128a5e80f314cc51684b9097a094c11f807880a729743df8a4d029a2c3c48a8b2f122e2e6405d80230456038452481b900a62e3c04c80d91b0a26d452541b981761efc5268a5d12a6188c52885710b4a297c5878917173223443458789070a1e7c2ee85df079601843388895104e33440f589290c6a21a2029c91711a2297434580230b0a18348108a5f14b22e8402940e18046297410d80e106a20e1c50885ab0b52293c2d88a5081c31efc526841d01c1053601187bf149a29741ad82b11aa20df46678a11029a064607b8ed481c3292c79f8a5e80a72944306891d120e245c5cc80bb14ba1a2c3df802316462e3c2cc80e10e061d0480586690eb2014c16f913c81c3188c52c87930f7e1d2c01180bf0322297a05fc60d01322d2c8d5801481771b9c52f4079804619543df8a4d12a6188c3d286b10e46297c02388fc80b329743df8a4d123a241c3458c9b05d61f6448b8b9911a2254c326865304821dcc25d8b5b14bd008e52e87bf00b201e41ad82b11aa206e401187b51e3501e652a87bb14b6297c373801914ba1efc5268a570cf238244a98623161e0e146158917123a17742ef88d11732241c46f899d0c961e7c77e909b07960d1c182872b017602fc15b8079149216940a78a50817f254c3df8a4d14ba295c52a86790f76296c00c8a5f0dce38246158623070a17742ef8b0f122e2e6448e890711a2192c46f8efd0f3e0f2c05d88e3196e16942428a510c1a166205dc5c911222d6c23b800b056d01663df8a4d0c4602fc3dd8a590f26297452b8a550cf238244a98a5b1b5a2e4c587902f1856245c48e8915038623444748907133a2cbc02c8d8716c209b461881eb09ca))) (q (ReplayFast.packedGroup 6 0xa843398215074e091c3668a8b053e0984722428d8d963c0404b914b04b909be1fc8e44825b1a041378117056206f40ea80ab15f200645588af300722974185897f082e08ac21781d70dce04b466a875706520c9c1e783d1120a240c480890711a612dc24b8b7f1dba11d43bc86350f521eac4e585c90b6e0cf43f6878a825b2be437385db00322ac44bf85570ab2156c096828d07a20d1c14784b909790a3e2da87a90fca1eaa146c79f19ae24945bf85b50f560bcc2008b7c825b2be400c8e1f025a2492137c1d501562be400c8ab115e600e452e830b12fe105c11582b1085e09bc2ac855b03ae1874373879d17d224ac49683ff0802234c42a8907010a1b943ac884b05da016c14283cf051e0c8c19a846f018a2de2137c0ab15f20064579868108c6334a12dc9cd002a109421c42159d06277436583bb07620e9c2b380151f8a2cd20ecc711112d068639b828c81db17cc21c40ab81da076401c83630342292c13780ab076a105c08b82b106b606f410a845305f20fac07685a503b10856195856681db00e41b181a11496105c13780ab076a045c158835b00961a9426781bd19b20abc78f9031075e00c412d821508e603b423e84d0855f012c2678d6b1e3d06861f1803906260d8c0298a6107f2297c00c826f00e2045c1578d2513821c0c6df85f305fa29440d08ed910d60f7c2198da50d990bf604c85990b3a129c07a836b13610abe08b803906c60ac40de80ab082e09bc1da835b1272068404c846d04b90686430811700720d8c15881bd0626105c0298a6107f209bc1ad8a510b4a07640258cd91e3e03640d0834903f21432137c03906c6014c1f18f72844f1b2c8c283a700e502ae13780ab082e00e41b1805314c2045c158835b037a1f046e08227009606dc66c84cf00af3c7c0d0819f19c201cc02b8d5e844f105c01c836300a6298415880ab04de1f046df8dc1022e07642d2822701323c0412e426f85621f040eb80ab00720d8c4a9841700a629840388117142636fc6e087110e1e1a940ec801914be1b9c3cf892b124a2dfc43385a5044e026412e8e8317aa292c1fc8c57138206260c4872b0c8204cc2df87d10efd09763aa8d4881571e041f18a13082e00e41b1805314be006408b82b106b606f4055825d03b2012c66c81d71ee61b9c2678cd51e3e155c3b4425d86b60ac420b803906c6297c08b81bd01560f8c50980190b4a089c137825d0ea902ae0298a611f420bf4055426f822e0ac40de862d0aae335437381d68157176c7d087dd0156292c1f283d708a5097608b82b1037a00e41b1805314c2297c1ad826f0bb63e843ee825d149509be01c836300a6298452f8117056206f41f18a130032075c373879f19aa24942ab812d96fe2e7c31640718562045c3e0807080f701ec56040f18df203c42ce41178072045c1378a5c80e31bf4158841708f610a409681d508ee2ac452e81d700720abc23784b9212a2be400c85850d022bcc08386d5045610bc1ad8071013216bc3bc84431172125c4268903126e1d7c1a882f3050a3cea157c47703ae0abc3b987790c5e12d457244b791a212da25ec939126e234c25bcb990dde194a25ac12d0852075423d847714ba075c01c841705620d6c038caf9037a1ac40388af2855f04b4214847b0d0211dc01c8a5d06162bcc0eb86d5082e0ac41ad81bd00322be484a8c690132110c1574351813206f40da862d0b0600542f982f904321eb429d83e5043e0342157c7790eea192c63188d50bb624b40da90bf0f3e005454583b505f2159c22940718132110c0388f3b0e0206d428f8525002a0d442c180d11f9646ca038c6d5050a01c417e82af08a60a7c2b38a8b00fe0efc85f8cdf1c8a24dc584892b096a2ea40c48c51141609a225ac0190b69039607280e3135512be2ac870f18ce2e92096c2b108ee10a40ea842f082e08ac01c81d714ba11ec560868115620c2c579897f0daa006457c86fd09660a842578b7f165e22b46628ba50b6a1b94389872b108a20bc096832703c207a467d820d05e624ac4968cd7120e1d7c25a877f0ae615d44d544b58ef21f4407183490f4e12da096c01915e62e9437288450e562be43408ab112fe1b540968dc30ca60f3c1e888d105e60d1c481855b0ebd04b637288bf15f21a0455886d508de11d423884b500b6178409644b58dca25fc18283d119f624ac46988550c9a0cd431a80c992fe1b944d580c9060904b600c86d515f21e744958855050a0f3c79d812c895f233c4928b77193a1e7c193865308ea272a256c71105d90a8657c801906162bcc4bf833b0bba177c25688cf124a24045bb879f064e194c150871111c212e43af44ad8bea15c45bf88ad1db233145d28f23067a1b942ca8305096a0f3c0f48dc2867717d42b886b115f20064579879d1eee3d5c19889250e061c44387863309ae2dfc4b68cc50a0a0cea23dc2b10f7e105c23b82b106b611ec84a44a98c5e1c246b64461913611842ca449791a22e643a9447780720ac420b835b06c6014c23b8f7308f7133c02581bd19b23c7c6b581a108f63c246af8f3a88f71a9431680570ad2357c380447786b60ac420b8a1300720d8c0298a6114be08bc00c81bd08f6125c7b984770f521eac2ae85f307ca292c31685210e023f146af447780720d8c15884170daa076400c8a5f06b624dc49d8b99120e) (q (ReplayFast.packedGroup 6 0x7541c286e7161e245c5cc879f02ca2474483868b0e96088c52786af046a017c706870f038908d61c28165161e247444e89070dce1a2c4e589a30a2611cc4d0833d046a1c0c67584be8447006452f895303aa1b9c587891717321e7c1c28165122a2dfc2818a51174a0944111805f0389088e5878a5f070a05941da891d120e1b9c345895313461d7c16f8ecb1f39075600c83850dce2c3c48b8b990f3e059448a8b7f0d160c043fb85dd038a227c18281c7a08a0b1c37241c5961e24743ec8907122e2344345829505ce194c3af82d709763802093ca5514b6049c3498691145a293c26181712181049e00c8f85149a296c5308a5512a6297c3c18917122a23445cc88e9235a049c1158c0914b212940b689c31e62306c7098165060a0adc1ee800b038e07143fe81d50b721afa093c0190f0624743ec89171732234448a8f8514b6298452a895314be15f462d879f0bb6426c1118569094a1c941288f15230a0ab409380148447059452f909b145a29348d68b7f14b6254c2ee8047068e0c144188431149e16945288099054e1cc400a82b3044610641ab90051dd2007c52c44318fbe2dfc19c86550962130c5288ed907ea10c46bb85a9004915f600c8a5f14c229547c28a4d0f06245c5cc91ad122a296c4a986d502da1b7437887250b1e06842bf857d0f922e748b383b5025a0eb22bec01914be05443e582270af90bde2b686a105ed163e00c8b7f149a296c5308655058e15ec52785a514a20264153801505663a0c42e857d87da292a2bdc7250ada1a84442456982ca193470982950f91159600c8dfb047e1ff22aec0190dc5156e1e781e91cad156600c872b03b22ed44d0455793be13a42aac0b10bf6171a041c01901063c44082455380321e622a8c03904e20eca286c50d144d08fe186823e8a9b0f3c0f488c08a8f006438f8b8489f300640a883b907a2328c20a8b9d025a13e22a0c5a9000223d222fc019113220cc5cc8b77234601fc42785f507723b6418289990fd61d2422f8f648a67014c8a7830d007a2a0a297c4330a4f050c651812c8a4b10542b6862d08661f048cd45238032292401c856d0b0a298420a87c1024a379c65187ab0c821c0c757822717a914863e0803486cb29d457d8af912fe38dc1b28a9e8077086c0bb8ef31ea21c0c01d417f80320d9c0bf8a2e8a3f2a4c28cc32d14d114463e0837082e30e1c3e081708a1b0dbc6e24503882a2c8a280c019152e2b740b68b2489ff18d432644fd8fa20d1c06381e9066513ee208890e8387070c18d44f98bb610ca18dc31b0866052400a44f7a23a010a27aca7314b62b8c1858d5689e712f434041eb985a07ac2b540d781322c8c06b44f1826a171a276ccbd0c7621a2015c1e9078a27e2014c02b004e00a4795895289cf19d45df891289c30c341db89791819136e8a88a8514ae21743d584d9857607c2269cab90f2a25c2268c35b006a35447ec80f302ed133e742885c855718c432282ab150d13361548ab889971eac1f9808e899313944d544c7882a362200dc01b230511967d3841908c904e654f836f1c52289c09c8a42898b00d409c8d50896b10542cc44a1894212d439c8754896b12842bd8bae894312846f884b4897b19d44ba8b00887f19d45dd8b00814b10fc052843c89730b8c75c83c70209113e54f836f212638a425c8a26820b041422744b982ce290a1b6c36d03ce245c48e88990fb2083c3474087961e245c42988d10dca0e6424988e3010e3b1a1f1c59107c512de20f8014847b128411e84b58eaa2c8a23dc30f092511de1338ee088e7156c28b875e88db050c039446382020052229c4250029113e455875c88572b546f7867304361aba088c1110e410c8e54b8ad715be2b641918a6c88530fb41db830d065e2edc42882df16fe3a443b8415f861a0ef40af424f861e093a20bcae923162fd2098c797026240da1f4c3e91c790ffe75c89fa84e72a241398aea810f0f1c04343f180a60d6c01c836d167227b21f7c6e9183d0fae3c687eb0e321ada1f1c89906d10f5e004845f0fd50ebe6d98a9286fb07843f44033874e00cc096c12d02921ca201ac03506fa17b20b3c38702cd0e5616e8b0f04a9069620d81a486e30dc401a422f94b236fc5268a49045e2e021b5c4a518a629421a8cde70aa907960f28cd086932bdc1f68a888543465c57b41a9887610f40d482a0867b2754329432b8066367421943298eee1df42e24075885601d2191c3f31c1d07ae2f981ea8613373c6568ae485fb234c3eb877f0c9a0c843c142f99a422c9457e42af95f6113c19b8c3701f20c2c0ee8a47163e29e2150c1ab11750a361f783f084c72c8c7f687410611091e3be83950b8508263c986b1238a25fc35b82630d71075e5f990a512b501be0198b55075d007e00f8d3516c601bc22241d58d7e1ae438c84e6825b050c08b8d35029500e615887c10071045e1d886ca81570ffc38f82090e5d01c603f8f78807302ac01c842915f500e60558039022e105c158835b0f4a425402bc1b7099e1a9402581bd00ae336201cc42901562be400c8af300722974185897f00e2045c20b82b103aa06f4096870304fe1c24388870f15ca1a040eb86e7051a091c2c28099053e2a2c1fc807f077e42fc66f893716120624495429f9d060972123c22b15622be457986e70d9610bc1ad8ac11c76) (ReplayFast.packedGroup 6 0x24743ec884f10a6079c6db81431ab61de441a88a317a21cac05885f91d6231020bfc155000a2bd40d18a4521fe0b343c1833d0ef21dec67986310c6a18cc48b846f13be1c94427898b018a07540bf8aa1013646145bc417f818a068c3c1891516fe245c4218a45085e05fc0ad41d58032144c28384750b822acc2fa8e7f158505fe1428b7882b700640b089830ce20c1442088750e920f5405881d107421eac160826882ab001436a817f02aa05b40ad89130af609120adc0190de21bcc32a8783122e245448f87d711a22e64429884f00fe2dfc3ed83b9005219c41a383051096206c407815b07920a4c163832d07ca0fd4395852b0bf2310429c81d5145e251c0d681071c7e0e3c09a83730b8e15c451b41d58032079c61b832f16921df42e3415b80321bcc3788783122e2e641dc85c9112219c44258831122a2cbc5bf891d0fb2214c4688a3302860d9c0fa415582fe00144c18af50346291487f8aa10f06026c48b891d123e0e444688853109e1f643ed815b01662a8479a81551ecd056e00c805d0a2a145c285864f1e561de431a86331d56171440980b10f1505565508a4503461b5414286e11e6a3bbc0fb8aef07ca07e446587250ce63c9477440b380321e0c48a8b7f058e247c3ed8917109e214c4688983039a07541e38e6b186e0cbc32780b302aa056c3be830f065210f42e1845907ea17e44d941d580320b1c4c188cd060a20948208356839b260c02885e282ff001432a842f03aa1e0c0e68917123a245446888530fb22dfc5978029024e05fc0be81f580321bcc3c1891717320ee4378867110960bc42e4889110620d1c36e8915165e2dfc48e87d910a623440f381430476255445181fb0f361cac3f485f90fdd07563e08912839b006419c842f000a19543c18917123a24544688b9910a61f645bf8029024e0ee437986f10ce21724418884b1122050c0bec7c11481050e0f38d5b05e208ec107800b000218d46468b1a824f1f0457a40638d4239ea028c16302ca0cda002c0190caa297c4a98a5514c2049c52481d5045600143a586e7070a2c3c2ed8917122a2e645bf879f02fa014421783f317ca08bc84d87ab0be61c0c21c843306360e9c1d88143029604f4031807280a300640be83850dce2c3c48b8b990f3e24545bf8f43165e2474483884311a21a2c028417d80320e143738b0f122e2e643cf8165122a2dfc7a1891d120e1a2c18085dd02fa0d1c11182c70ab105f600c83850bba2c3c48a8b7f1e862cbc48e8907122e213c46886e70d160a541488f3118561d643bc877b0c663abc2ac871310ee1f4441784e91d4a0d041a287a71ac100160ea822b024e298452a8a5b000a3e146f3817d0d22293c2818a511f3a04962b686a30096028c50284d5090201cc0928021190612aa0bec019149a296c5248a5512a6297c3c18917122a1f2c4688b9916fe2cbc8d68be50f562ea42f9870304a2316c62f8b370bb6292c21981430566384c15b864c800b006452d81d50456049c5248a6114aa254c52f87c1149a379c0e68691149e0b1416b8939126e24f44308be31732213c47487db235a011c59b88411096292c0be80050f3905f6351856d19561c9473f918514a215c42fa85a91422012c502827709aa121400f84810b2a034403980d913cd001600c8a5f0bbe254c2ee85c9060a08ac52c84a5000a1c0c412871b047a17ec0528a5106d605f42b88317062a07d2002c0190d721adc72d84e5000a3a0216bc019149a2924530835121422f92162ca550d22293c09387c11bce07543518a6114be1b540b686430e4a39fc5288c530b522f5450889dd1d06012c13b80150ada32ac5eb41cd8032379c5268a4914c2254c52f86550f06245c48a8b9916fe2cbc8d6835117ca1eac02385f31062167406c8f4706860b140e6820c846b2dc407d8730844700643c18915165e2dfc48b88d1068e227c416831307f228047428c5f0419075600c81271492298452a895314be28b43498e0b122e24745cc8907046a1b9c1c281d50f3e0594111801914be0e145168e0b122e2e64373879f12a629840ea891516fe3d0c597891d120e210c468869300a300640b286e70ad21dec31886351d5e1564408883d10e2221c2f0805f04d20f4c1fc80511add08d600c8a55145a382c48a8b7f122e2e644688693024e2924530895314be296c11a8f85149a379c8d68be50f562ea43e585f30e06094462d879f0bb6426c21981430ad20ace2528ca30279094600c8703165e2dfc32a86d502da1b74378830511f21c841598e8517aa089c206831a846b006452d8a55145a382c48a8b7f122e2e644688693024e29844a98a5f0caa3e1452683511bce03748d682c701322ea43e58ff304ba293c159885d0dca18c477f8304838b03442c141278032298452a8a5f024e1b9c1c28b0f0bb6245c48e891511a22e64474890716fe1e7c1da8165038a086c11a82d7213607ac52c8251075a0eac341827b03850b5e00c8a5f0dce1e7c3458019005a292c7168a5f078210bc11581650dce254c4d1875f04e211345274235803224545bf891d120e245c5cc868b12a6297c3fb85dd149600b452691ad208a0b1c1a38558838b006452f8a55024e0e143738b0f122e2e643cf8165123a241c3458a6112a628b40ea81c5149a088e8d689a31935071653081270032297c4a98a55145a))))) (q (q (q (ReplayFast.packedGroup 6 0x244c57a897b1efe29043c181e7122e23445cc885306fe2ddc7568aeb004e1b5464e80a380a21f22013c2151d0618a4212831a803f001400f802715be028c00c8a9715b2034c05880a9155214045cc85ab169a287c07b8a6c81a72b748328a9715b22ae42b885f501a61e0c12a80d50b4a2aa206acad915ba25bc115865509621a7c4728171104629b48a783f311862c240e4898e81a7006448b891517322dfc2808c091791028e013817e811b006456e8917122a2e645bf8b2f07721e7443983671146177487c85f90e321ea2013c019003e00140138af7001e076c5788a790c620c2c3e08aa305f224ac3eb877f0f0615c43488ac501622ad2013c0e7004e1e0c051801f000a023434084f300322a741e48abf05ba15c42fa81671cce29cc58486431ab1023600c80e7004e1e0c34880a3003e08ac002808d016202a4548816d155a0f24592808f828624ac469885503a9023607380270f061a44051801f000a023455289631522169c2b885f50792023c58483e507e62c1c1c38cce811f05b43218c0911862c1a046c01901ce009c3c186910cea028c00f822b000a15b406a8cab079203c4592892b124a24c4469885516fe1f6c0ea82c7028605f46048725011e1bec6518fa10996006432a808d1d7a0aec42e408d8caa0f9469183f51a56023408886ff01a6030c295827b0ed200520bec019157a17d42d4824b02e2288a0a1c019164a24945bf82c7079224ac42a845d12621f6c40f892d11da18c40a18819108a05f44a3805d09ba06b45af86bf021e1c6c38c89e500260bbc1338ebc81e300640518005004e1e0c33a80e7003e03541e48cab0daa05b436e86f30de21924604872517b60b7c047892510fe21441dc844108ba0cbc19b85c90622043c6ff408f803219545bf8b2f058e023c76c885d06ce29a2047c65507ca348c1f983f5027a023c08883ad0d9614ac68f844481cf009c00f87830cea1f04340805712ea0e5202bc389036e336402580571ae603cc0918014804f028c00f8005122e24543eb8b9900fe2dfc073802700322ddc1dc897b15122a741e48d2705260b1c84c86d50de20f941fa8e671d060d1c667872b04360e1c2958359002a03fc16e40279732009c05880a902da349c4af8a9115361a441bf40a98d46286c3928d9b1e02321c7f7875501f61672013c07f109e214c5cc81f50d22009c4b18a9103c60f246048fe8804f0064351819b02da1b7460480f1004e257c054895683eb01fc427885317322344014837f01e207d46048a9b02da349a0fac1e30b4a147a0f1ca91065a299a078c0190d462ddc1dc8b7f0ada32ac078819b964a0352078c65502da1bc460486710d1223f440a80f10be617d428c8de481e300643d4809113920ebc82f80810e4215c4056853909e1039e0518005003e245c03f80f10f822a24340802d097a039a078c019122e2e645bb83b9122a2cbc5bf807f10a6234432a802906fe1f045448aeb005a29cc1b388a310ba0f94073809901e21e743cf85db0bba0ed41a3872b0bf23104381823d13123c541d6825d122103c600c86d50de23a0c1a380150eaa1cac2cc859d0bf2129c82f80fa81cf2afc2d28aaf05ba0e2402b40a3803e001457a81271542039c3c186911566006435180b1158617d42d48a2902e2012c0518a7700c63a8c24080d9004201ca073caa115ea24540788ac301ce1a440588ab281cf1a8c07340f1915a2dfc2b885f512e23b6438183e51ece086c3598359090a423a073c0b11566039c2f980f12205039e00c8783122a2dfc6208be50e063bcc53b40b18d4615b46558767046a08f200fc00501622b7456f8a3b033605fc54b90651a4e24ac3eb8783048a2b7454b8d2712561f5c3c18675124a2dfc16389310fb6207c5f1885517322b6432a856d1956039c2b885f50b52054c00f85dd066213743f7415380b6078c1728b67066e110418881ad10060332073c01915722d3412c401f80321e0c54b8add12de15c42fa8ed90b52442400f85df16ea170c11b81530881007e00c89710e0617d40488be50ae20b1c56e896f068e0c1487c880b028614ac29e8ad7003e039a0cdc01915b22b744b786550daa05b4358819b0cea091473f8ab90ae217d43e0856d152e41940fb81f50a2e142c723838283ef2f6c54b8a3b050a078c18184291d062a0a0fac0190bea15c44d286f50772177c47889250d8223e404087ee83372b6456e816d0e4a1b5451d896f0f06102c48b87d715062e6409e86cd0d9605fc54b83830526176c1f282f71d661db20bfc7c115b102c600280b1033605fa0d5c46f1826277a0bfcafd148e382c48b8b9911a2214c0f381ed02ab276c55140b1800a05540bf80b10cea244c3498691048a253c2b687c1195628cc1e48d271256249449888d310aa2f8c3eb8b7f103e1f6c16381ab103221140ea894702fa01740d685a9021e133401f825883ab0a140f48ef11f42394c06281590ca106ae00c8a33058e195440488f9028645ec3928e7f146e15c42fa89711db216a47b08be501221c841f28a310a7a34ac073c595015a039a0bec019108a22d418289470bbe06ac0a985ad0ae217d42e14143858e0d5c41283f51a4902c600c86550f06245c5cc8b25016205f451940b18032316c2ef8783122e234476b85dd17322ddc2e488910ce2212c4188305068e2c9448a8b2f16fe) (ReplayFast.packedGroup 6 0x16a44ba8ab8804b1a2c0124063803e1a940078add161e24545bf806700c625c476c870308463d9a033c01f0d4a015c51485a900c725d4561401f803212c4007874b000a23cc05b87830602245c48a891f17322dfc3ed801f0772387c0128a3b00c6114402a8a9720ca06042ee904521f1018e00c8a8312de1e0c48b8b991c3e0ee448a8b2f16fe24744838301096210bc031806718b61e7c2ee83b5068e22a40248e5f0ebe076416f88a314da101c2508ecb04a9019e00c896f0e961b543768e83060a0d1c45480491ad21b940bd88a30c5200545368e71027a13bc86f406392de24545bf891d120e1d2c56b908d1b4e30b4707808d010617ec4cd402580321e0c48b8b991c3e0ee448e890711a20c0481186e7070a3b5c2ee8671068e172442588a91122012466889a10ebe079c256401f8032003c4798783122a2dfc48e87d9122e214c18084b1000a19544c18add148a43fc00f904505d60b1c38982410dca1cac3f0882f004a27d43e883990efa0c2c1b6401f80322b7400788f30f06245c4688005148a1fe457790ff122a2dfc427884310a61d2c05b801f059a367c4c587790ef618d4319846f13be03140b085830bb63e8414283d502b621bc283880f1d55007e00c898309621ba43758299039a1dec3be830b001a193c53b8459094214742e0400f8032018c4c38adf15ee2bf400f800507be019c55a86910f06245c4688b9900fe0dfc5bb8a8f15e2039c00786d5148e1e7c0a18c5a80cf007c0318af70a062b140338125088d019e00f806315be2bdc57e8005148e1f04551806713b1018e00f806f00c6025c56c8add20ca02a455486a30b4a16ac55c8a1f089609b2054c141026d025e04b801915ea00140378a9d0792007c1ef80a90d021e0c48b8b9900fe1e7c84c8a890daa03a615680af83422e2a054c01f07be01bc54e8063000a19542818abf01521ac405780b1855a0612057c01915ea2a241a4807f056a31e45d488811986136408840a980322afc57a800500de2a741e48063213224ac49282dd10c22dfc0b384c10b1a3a7204bc06300de007c05886a3000a0f7c0bb82ad0e62050409380af01ce02a46518097079502be0b6811300322c1c2d3830b020e43241e48b2519263ad44958925015e21845bf801907e62f943d58ba9031a1634074414187be0ab439886a3024a15b40a4841f002a086417d8771024e05045ff912882ef1a8c002909b026e05dc60487251a4602a412b85f3084a107c584859f002905de00c816d0f3e24ac49289310fae2dfc3ed87830d2229f45489159155a279466f8c7920122ea438d810f121504de35181250ada04dc69181490be6109420f8b09002a1b544c6816c82930f7c316919b086504de2b683df043605dc21281948163001400f806f00c608ac08b86a307be0ab4398813715661a443c18917122a2dfc59780b10227105404c826d1436044a058c019154219545618ef30162330c53b8f670c620d9c42e4137824a0de4613412787be0ab40bb411780322a844c18a8d220a0c341db82b518f234fc5d4813703e2157421e82bb0a7e2114177805b00be25646ec8286816300645508ac31de602c2031c01900de007c002865500c625bc56e8ad914762a5c08b8b25125624c442a87d70fb61e0c33a8245029205c4536811d87be15b4655804d024e04720b8c3f304bd04761ef811d0099052654b8a83221207c411b8c0c822f2b740b686d514760f7c2bd80e7048a102c541406380de0014031891315ea290454e878303ce245c4688b9910a6276a031c06f003e00140318503082a026412285990b3a129c089809b00ce051a04dc09b1541044e1ef8361086610e40a48e1b1802160c48881130ed5018e002806300ce051c3498245146628dc08b83c9145e0fcc71a8c92828f00643c18c5b122e23445cc8ed71a4e2ddc3cf8a3302873ab44e5411787be1a842b68cab009a045c093c7251b2a3dac2bd858104422fdc0208ca2822f11bc08b811d865605240a587311eb1045e00c909b0f3e24ac49288d310aa1f5c5bf825304720aa48bd82ab146628c461c85871a7d019e1ef86d502da1c9407386cd05ee0914033817880c70f7c00281a3148a43fc56180630fe20b32078c77b0355018e00c8aa103461e0c48a8b7f165e001404d891707be1b540738cf300c602c653b8f6706162f9488888dc80c71b540d18783122e234487f80630161039e39281a1022e3a0c4ee845306c102c687f81a30f06245c4688ab31dba2a84429898319e62bbc32786df08de160c06283330622205a031c1a3009a11bc327857b19e50136350856d1956018c2c1804d023a051c068406f82fe02c400f806f0009034e00c83f914022ea462f8c6080df0f7c09387c112f601bc2818415013212d434084a70f06245c03f837f15122bac2b38361233e070a037c0190f8225ec09383df157e035448b891511a22e64474807f16fe2cbc5bb8a89005a034c5398c9d0f3e0c2c74288a313961414284851300de19d43408057144a2d0c1f280e715d6009c868870081cf00643188b5f0ca21afc38c81e104cd01be00c8b9916ee25ec03f8a8901a632743cf89cb0a0a0ed432a837f15d6217401383e513761c041568cdd00de0a8c314814b07621b4a06ac783072a19d402b8680816302c40bf40d38daa009c0b640b18f82006400f83df000a)) (q (ReplayFast.packedGroup 6 0x3c0008afd15be408c34586e7070a2c3c5518917123a24544688b9900fe241c5978e1f0f3e2a3c1e880630a1e144c7568e1313421d7c3298a470ef60aec116802d05da29e44228341124e21b40c5840480c7006457e8b0f122e01fc5478b991c3e2454597891d120e23444c3868b06fe0e142ed902315461b9c32a801f148e00b453c80278616009c29a8758804f19c447e8d0711c233bc391401f9b3e03c46db4001804e007c000800f000a019c05b80630c3a02c4541807f01ce24dc05740b187be02c2073c00f0e96018c279861d016e25bc013801f000a195403f89e11102245c12a892b01aa059c42a8a9702e208c2057c0190c3a0f7c36a874d0f5603a488482712285018e00c80b712de019c00083df004e08ac00f800f000a1e0c48b891d122a2e6403f890716fe2cbc70f8a83055a02bc36a8c5b164a1e7c54b83d1005a268c536914f1cbe018c3af40b78032000403380270456007c007874b000a408c34586e7070a2c3c48b891d122a23445cc890716fe2cbc3158e1f0f3e15a41e889cb1346141428989a10ebe194c38187110e1e0b7c17981dd12da21141d883bb0dca20d40bd88a3015a00548c6821f2136103c62c4067804e007c000800f0e960014033896f1b4e02dc30e850301ce24e449b87d71732035428040e7803200140078001003e009c033896f0e96369c05b861d0a062ae456b908d07be30b47078ba50be617fc07383910872135c0778917173223a435b86bb0c7e387c13340ef801e1d2c1ca80d502ce0c8a073d10904e2378a05bc0190e9642343c18c5b1cbe245c2878b991c3e272c84c406780321d2c846822b20461a2c1c28b0f122e247448a88d1173201fc4838b7f165e18ac70f90990ad2272c1bf877b0a1e2a6c4d0875f00ce018e388870f05e63abc5be4027803e0004007800507be018c00c88f30f06245c5cc8e1f0e9602dc013896f15060ab431480af0daa2c9462d879f152e272c28280e6804f00644798783122e2e6470f88d10e9602dc37383851dae051c3cf89cb0a0a143c7568e5f14621c0c01380e792da1c041dd856721a1018e00c88f30f06245c5cc8e1f11a21d2c8469099138618ac1e889cb1346144c72f82531b4d007e007800115ba2c3c48b88d111d224545bf80630e96007c25885a507be2b0c20a826d087210cc1d38e1b1222150c31c408d9c7619ca031cadd0e962bbc18c82cb0ad630b470782bf0a6e3da40c7816e803f006400f800107be003c56e8b0f122a2cbc5bf891711d2210c42988d1000a2acc2818ac3174a018c358808d154241146618085108202c406bc01915422a3488284e0811b1a9428183df04e2015c87580b12225018e56e874b15de0c64446856a803f00041ef800f15ba2c3c48b88d10e9608740028a45219e1fe41568aef015e1b545228add059a03c46cf40018032003c3a58005003e1a043c18301122e247448a8b99120e2dfc000807f0772387c04b806301ae25bc5548a83068e0c1404685a51572039c0e38a9681cf0064423822b0e961a04217802d00f20bcc5368703051e1d7206bc01900c608ac007874b003e1a040008097000a1e0c48b8b991c3e0ee403f8915165e2dfc48e890711a2408c37380251dae1e7c1bf85a5068e0ed442382f30eb21c0c0ec817b114617ec3d683e501ae29ec54d8a9314ca34ac04c866f04f60a9206bc0670152028403c8a62815329fc0168a6880cf2a1c0168a7080c70064000800f0e96007c34080050d5e018c811806680c70064007874b003e1abc3408001012e00143c189171732387c1dc8915165e2dfc180896f14762aa404683050b4a2ae404c876f00c629b48a781ff1d5e1b9204bc0190dda177462d408d803225bc48a8b7f123a241c48b8b990e962b5c8468da7213202346168e0f0db645542fd8f110805019e00c8783122e2e6470f83b9122a2cbc5bf891d120e234418086e7070a009476b85dd06fe0d1c182884700ce169404482f3146e1d6404c876f03b2018c4518a2e811300641ee8783122e234476b891516fe24743ec884f03ce36dc6ad8edd0ef21dec41a85570dc9019e00c8783122e2e641dc88d11dae0c141ee891516fe24743ec884f147e094c0f38db708e2356c3bc877b106a13a44bb855513bd000600c800f0e96007c3408783122a2cbc5bf8005156600040338aa10b4a2b0c04483f317ca2e4446e4089958629dc07b910280cf003c3a5801f0d021e0c5598067000224542d28ac30132028453b8b57151a01bc03c87390cca020e3aa859880f302644c480790886159c78a80ef036a005203cc0991d060a7c366875501ae09d45bc406f94363c043aa80150b3a03ec13e903280cf2b7448b88d10e962bbc18c870700f1000600c801f15662b74007874b0d021e0c48a8b7f123a1f64483891710a623443eb8301000a19543578a4521fe433c3fc8aef00ce0d34550810705d60b4482282c701121a3c0ae87130dd20fcc4178001041d019e2d28ac30132286c3b7856700c629dc4aa83b5075a0eac66e814504f63fba031c2a70c52191a00fc00f000a12c400f86a500c6009403389750032419454b896f001e1d2c0028655157217d4037839502ce29b45e4832d07e624f442a87db04bd01be00c85f5122e24545cc8b7f0772387c3cf8ba504520d72033c005001e12c40318025003e1a9402b8a1f0d4a) (q (ReplayFast.packedGroup 6 0x245c5cc8b771f7223445ee891516fe247446f8853003e1ac401980890966151c8d18a4103ce003c6668e7d00ce028a007c0011f72001400f86b1004e064c48b88d11732214c5ee8033011212cc520807f224e24544568b2f16fe247446f800f1a7202bc1ef80b3882a070c21c827b08120e9c8b940af803212cc52088d103ce376c237862f1b6e1b5403f912717322ddc7dc8bdd0772154c0bd88a30bf6445c2b08ecf03e60a9408d838b1f422442007c019234618bc034807f224e23445ee885300520f7c0f38ddb08de18bc6db86d517ba160c06289df17a20cdc0079117076a1c0c09e9000811300645bb8ae3147a1b9c1c281e71d5a01443e48305060202240124033803200040c9891717322ddc7dc88d117ba247c3ed8915115a2cbc5bf891d11be01fc3e08033015e02cc5188a3309f20f242ae8552816700645cc8b7700fe214c46881e716ca276c36a8a7b09f2154c0bd88a30e522994058c9dd20b60a92057c0190c5e01a42a3874b015e00645cc8b77146e28cc6618e7d13321b946118baa815f01fc4298b9911a2079c5b289db0daa29ec549802907be0ab4096843320b612da019ca99147a2e5473e4029803218bc2b888690622117a013c01f000a00047dc8f7312a629847048a57145a1e0c48b891d122a23448d188df16fe322c4198027149600a452887c1149a00cc03383df082a418421c406780321e0c48a8b7f05b60c141e68bb8806700645268a610f06247446f891516fe01a44198a2d122e23446458b2f120e254c35880311492379c06e916917ca1f2c29185fb129900c6153839d002a106482c40298032292c5308783123a237c48a8b7f00d228b448b88d11916254c3e08a4d198626640a883cd0f96328c5ce83e50bb6177c0968033124601ca013c019000a29840008e091f72295c3c1891d11be24545bf8069106628b448b88d11916247c3ed890712a63dcc00f86b107221f04526909b22be0fb42ae87cb1299007e0028001003e05b46548fb9032636dc48b894f06fe28fa00fc01902da00047dc8a6114ae29645168f810f0640bc62080fd122e245410081fd11a22e644748b7f1f5e24d467d8b5f18fe0e4c1ec400f8c5e09e4640800c800b00640008ae70c5e2bf487f8a4514be260c7dc8193059a245c48e8915123e234442987d911be2dfc3ed8ddb0a8e01a4002800f15ea00dc3108f1d17062f0c5d18c4108ae063c45e80871335003e00c86b115ce291487f8ddb0a2a18bc03485470daa297c3a5800f151a1f04550801f19860b1c56183df082a04b4219401f8d6a23dc37b83c505ca029c7788153021a0902007c983001e3664466400580322b9c4688ddb0a2a18bc57e80690a8e260c85e83a915de31043d58c4d1c3a2ff436b818f03a2266c1b480b30c0100060028add0002014c00f87bb0f7e1cd456c9065004e00a43c186750c3a10fc12a8c870cd60614025849b17ad00a600c8add0f7e419439a87bb00a6195448b8915173201fc597879f15061b547388059017e3a0c71d811f188a10ac1f281f914da453c1a0402780322a5c3dd8ad915ba23cc51d87830816245c48f8a8317321f6c3cf8d7f0daa0f94741811e803f00640028add0002014c311853302da2b5c3dd8ad9004e007c42f89170f0619d430e85b115720e5406a85710096059c54b90650a0208c475d8eb5125624b406288550efe23b4197863f0052321c58c866d0936127c10c8435002900a611586230caa1c0c39f8741002a06cc0b480d9068a390415e820d0d7620c42718084804f23cc3c18917003f2e643df8500800b006400080530c4600143458b0f122e23445cc8853005200c481186e7070a025c03f8e1f07721e7c2ed837f076a2c3c48a8b2f123a241c48b88d10d161e9432a80670f7e1cd453d80bf003e28cc04f802714c9027e10d89ed070e0a2a02cc6a5030a108402c40678f7e2a6a018c0050d162c3c48b88d110a600a448a8b2f123a1f643a5800100a6019c018809f0f7e1cd455080af214e2e3c05f834f01b22f3c66d40af8e6a1a94211805914ee0f941858b50813f08ac48a8b2f122e210c42988d10c4619546798aef0c9a31d40f080630efa15c42bc85770fd22b0c04c8b8f0b62036455983ef0b92027c546803d14ee249c72089fa813f00643068623107e0ef4608839b14520f94796825c80c700640318aee8063014c36a908d027e1efc39a8aa10d9a00c448d80af013e38ec05f8b8f069e2a3406c89b514ed027e62281bb03f2086c08f809f14ed02be35285b108462c6424d849f17b219b40fc824280cf1d2c0298a4521fe1fe457787bf0e6a2a8404d868f03f2311433686af093e3614644400580ce001400080530c4602bc33a80b10d0202dc2d88abf0ae2039c39a8f01030a01643358611012a065c24d8ce10905039e00c8aeb0c62039c01e87bf14e62a741858e6d1649039e544827308cd02de31186d502da04fc39a8f01030a452c02c866b0c22065c24d8ce1088902c63dd8000815f006402986230f06245c4688b9910a601fc014837f0f762bac54487bf0e6a2a7405f83c9164a2afc73586d50ae23a0c4348611061641a2033c00100ce1eec4894067800a00040298783122e23445cc88530f761efc52089f31539018e48b891510d230e4185839e800b0014000400f877a216a002c7bb15e9000600c8655000a) (ReplayFast.packedGroup 6 0x2c9441886f10b92018c0438abf029e276c1be802480c719e44f94027803200040028053001e19e400f80330f06245c4688bdd122a2cbc48e88df0fb2210c317862315422bd403480270c1a2e3c2cc80d9090a42245e387af1f2e1c2c1f2819f11ba29dc0a78bb321162a3416781c10f6e3a52013c019045619e43c1891711a2214c5508af505a22f7448f87db123a237c483862f0c462b0c2b88e9510d2018c44c8a8d061629dc20e80810c22048467288a1195a05ac1d2817b092212e40134081883a05d475f406995ea2a843178053148a43fc166809b0d1e236484681f9040611bc53b841d13da04641ac838f01e6160c45086250f7100ce3df8004805319e4468807f17ba2a2433c802e804b006427a86e71865007e3dd8004801f006457387bb15c6408c80d400580020014115800f003e2c047b98783122e23445ee8025005e2bdc0418029199900be00c862f0f06245c5cc8b7711a21b9c1c28c33174e1e7c70981e102ca05344e54029804a2c043c1891711a22f741bf807f224e24544568b2f16fe247446f84b315d600a41ef80b300322c043c1891700fe449c4688bdd06fe12cc5758853173234e401783d10b9e2e7467d911700a21b540ee82dd0b4a2c7c0de8e07162a46441d8807504b500be00c8783122e468c3178b9916ee24544568b7f123a237c4298553060a17242a088691eca123c127402980322c04317806900fe449c5cc8b7711a22f7401483b9085a00bc2a9402580322c043c1891711a22f741bf807f224e2e645bb891516fe2474483822b15c62ba457090230dce0e14666879f02ca00943e48569134614144d0875f0e060bcc4b6884507620eec41a85671a5602b2012c01915c60e145808783122e2e64373879f02ca2ba48118ccd00fe449c5bb88d117ba24545978b7f123a241c1158025012e169433883471576212c179875903b200be0bd85fb1146158488b83db0549007e00c800f000a00043e080810cf218bc3c1891711a22e644298bdd0066007c5308aa300fe0be45928383151e1bc42ed808f0a4e1f2415684330b9e1ca420f8a79005e0052047c0190cf21e0c48b8b99164a1bc403f8a8f079218bc468803310a608ac1dc80470b9220c40438ac513b607843f4886906160c9453c82af054e0a94044c729005d021e00c86790f06247446f89170c5e15c444c88690616093c2478cb70f5e082a00fc0190cf21e0c48a8b7f122e1d2c115801f07be020c526807f06fe29ec54d82ad0a4e10cc2f9841f0f5a2d3c00a4083803219e43c1891516fe247446f8547122e468c31788d1173200cc48f87db0106060c1fb87cb13c60292041c0190cf218bc03485470aa602141e6884b13522e7200fc0190cf21e0c48a8b7f123a237c31780690a8e245c8d188d1173200cc4568b2f003e019c5268a7b06fe00a41dc8a9b152626640bd85fb11461ca482f8a65005e0a92040c7c1001e00140008a5715d22a640408881122e1e0c33a852d0ada020c1ef8087082a18b40d3900923163624292408787be15b454c824d00d6107c234862d2316069c8044083803200043e0800f15d2020448b87830a5a1a4433a8a991102295c1e489370aba217c3a580050456020c04386b109b600c4537918b0616133a043c3c902da2b840478d26810715b45748abb049a17d4025806b082e048c2a285f11ba5020600c800114ae2a641e48973173201fc60d8b771a4e39f45428ae10daa1bc42ed80810f920ab40a88729044d02060008a5715320f245cc8c1b15c201fc5428d2710a625cc3a58083157602042968649006227f4537408180322e645bb89731a4e1bc41dc8689102a011c47e85c9068e214c1e48e6b183601fc42788d10f06276c48a891f0fae07845bf87db10b21fa42ae83f510d23634188824f0bf20202041c01917322ddc69386f107721a244038815008e23f42e4834710a60f247358c1b00fe213c2fa857110d20c4412780810c920cdc2d480cc810300643c18c41122a02045bf813506ba137c2e3403380321bcc3cf82950c99007e00c86790f0624545bf891d11be245c00f83c31771007e00c8b99209619e43178069234626643e68eea80270a0c041400f80320004573862f0cf22bf452f8983000a08ac3c1891d122a237c5bf854700d2003c00f8aa100262bd43108b83178631040c783f308f6021a009caa10d6219e43c1891516fe247446f891710a6234452f89830e96004c0198ac301120f7c20a852f022d022600c8aa10d6218bc33c80690a8e210c4298a5f13060b1c38980850fd2210443480d706160c4453b8bcb091200c45594033803218bc33c8783122a2dfc48e88df00d2151c6618026802718bc33c8983061e07840098437065e2da432781610639009e00c86790f062454597891d11be245c3178369196e2f2c185835f10d1007e00c8ae70cf21e0c57e891d11be007c3e08af50c42248462084850d39007e00c8ae70cf218bc3c1891516fe2bf448e88df0a8e245c4c18ac30f822bd43108921170631040c783e2801f00645738afd0f0624545bf891d11be245c4c190bd15de0ea462087ab090a17cc0c787e310ee003c2cc8ac2801f00640348713105e23a44b8820506d10016013800500023ee40c9891711a22e64429800f148e079c0aa8193122e23445748a4703ce2e9c0f6400f8032001401380010326)))) (q (q (ReplayFast.packedGroup 6 0x40041d5812904ea055c03b8ecb144e0114282896d00e604ec31440458dce23041e885710a9a0d1c18285c9015a018c41a80db018e011419940639b5e018a056c5710bea1b9c3bd824f0c9a233c4688b7f115a207c48181111db202442ac8137015d029e57c8adb15e61b9c2a684b3085e25fc115802d14ea0c2c19d85dd0bbe0d1c4168051127224ec4698861120e051a028c97100a20762050cb7f115a04446fb407987be0ab40758629002a159c78a403780022be456d8a5d15f600843e08af30dce153425990950d622b044bf8a8b21ae0c3485f807f077e00dc495892510be24dc46088d310ce044471681e100f229d403e85711db2016c3e787d1107a025e09980b680fb0f7c075807c80f3025c0694021885e000457d8a5d15b62be44bf8021238a2bb42a6837f120624dc3e08af3212a09fc6168e0f0eb226842f98531031e0ae43f28b230dca2ac442286db021a0d1c0f383d1118100860008afb14ba2b6c57c897f02aa15343e08af3212a02640ad80a10722159c0378a4303ce23041da8cdd00f229d41858113015a0f44010892b125a2494469885510c2241c5bf881f0c9a367c19980970ef2156440883470a0e029a056c0790722056c35885dd0bbe19c418285c9108209ac0a18835015a286c29d86671e2a08920a1c30b03ce193407488d70fd207ec0e94079854e0a943148f1480df02640a1806f0eaa1a942cc866500f102865798afb14ba2be454590d7217e02844928b5714e9056e04c83df082a11ac281826d08660e9c70d856f0b0644bc488415580022b6c57c86e7030d054e2fd812a829b19d45df414987b214a20a3c847028e1d6467b82ec828f1c440ec8c5d08020d020a1c2190e72102413d8e8a8283398c14190e08157234c77f864d0c9617240f084710fd2093c02d4019803202aa09fc019048d04de00c83d6826b0064254412d80320622092c01905f9047e00c849682370064257407b803201ea08cc0190771045e00c8560822700640ff411180322e92087c0191699043600c82f281fb006461940fb803222da078c019179903be00c899681db00645b740e9803236c2073c01912c1024600c809081bb006431e40d78032434a06ac0191c9102f600c9192816f006489d40b380324262057c0191ec9029e00c8eaa814b00647ab40a380321faa04ec0191e21026e00c8eb4812f006475740938032387a047c01918a1021e00c8b76810700646fc406980322c92033c0191921018e00c87fa80b700643bf405580321ff2029c01910d1014600c8cc4808f00643d4403380321eaa018c0190b8500be00c85c0805300643d6402780322d82010c0190f39001600c879e80071bcc3ff400180320004002896f15ba295456a802115b22c045888917123a247c5cc885311be1f6c70f80030c46025c1dc85c90d120d1c40e8025152e4194592874f004e2ae42b88c81049e3a5c19784ed04223e941758181172d009e00c8001000a2b5456e802115b22c4448f87db14aa245c5cc8e1f12de2c040018623012e0ee41a38025152e2c94832874f00fe2a0c48a8b2f10a62e3c306814f0b320364536914f090a0d144fe8b3104060842012c7bf000700640028add14aa000456a802115b22c4448b807f15062e6470f891f0fb624545bf8853160225bc56f8f5b00061ea456b85f3004a2a5c02a90451a4e176c376806708d61f2418d843307622eac028814b08a20774049402580322b5456c8adf1eb62b74588891516fe1ea42f9800315ae2e0c1f2891700fe2a0c0138ab91baa0092013c01915aa2b645808adf1eb62e0c56e8b11122a2dfc3d4818f0be6000c56b83e5122e01fc5418b991c3e247446f8025012e0ee418090f90586323c330402587be11ac18d83a704f645ca010c7bb003200040028ad514aa2b7456f87c1004a00843ca8ca915ae05b4280892d124a23b45bf86b709a614a426b83df01d9008600c8005004a2ae43e08adf00022b5401388af122e24dc3c1809d176209542b68a05009601ac24280950a9e152423585f50ae22f242ca855f01b20082013c6b1000a009455c87c1152e2b7456f874b00022b5452a8b991a4e1b540138783013a19d45d882550ada2814025806b05fe1524365402780322e641c18d270a2e245448f8b7f0fb63b9466190630e561b9444488190dea016c05385a90359009600c800515ba1f048328a9715be000456a8a5512de1614012879519522b5c0b68501125a249449888ed16fe1f6c35b90630a52157429b87130c0213942de824f0ff9009600c8585000a2b743e09065152e2b7c0008ad514aa25bc0128881122e24dc3c190630aba2ec4124802705b622d42d68029006229b41f98b730cae1eaa014ca9715ba25bc5419109061a252c0879008804f00642c283df082a190421985272211009635880050f822a5c56f874b00022b5452a8add12de2e64429807f0706349c5418517004a2ec40188a6d017a27f40b18297134900960028add14aa01fc54187c1152e2e641c18adf1a4e145c36a85db10a61ac4832874b12de1e0c27c87d7134a0cb414b8a6d066e0a9c01880c50e52160c70d86ca803f00640b68b9911d20ee44e188730d6e17742e484e50b72093c434400f9d9e28aa002c019000200143118053001e19e400f80330f06245c4688b9910a62f7401383b9005e00a45bb8a9d008e) (q (ReplayFast.packedGroup 6 0x860108039007619543e0817300ce297454f80e11c520dbc38187250e5a1cc45218b39144e471457d8f5108363db4545406780421f0401c84d10075013688e81b914b900ee3dd802100d22974286806914ba00843e08e29148601345608ae515f625fc57c803915b600ec558867b00ce2bb4184837f11b5019e0348ae5009a2b04010803914ba1f047148a4300762ac42458adb0cf618bc57c8e59153e2bec19c806b151601d42b885f50146019c04486d51a4e047c584892b11b60fd41fb808f09262f12035c62f07da0c3403f862718a6236c2f985ff0bfa0f7c2358bcb1c360ec40e081c480d3008429080210f823544034804d14a200e4824803b80761a9c09185f1015d01a62888020809b008401c804d14ba1f0409c404d80421f042628038808b00e41d9848d06e1004624c849d08220042020c0e508c21c4a01fc101002a10940d980f3034900ee2b6806a80431eec010400786161b9c85f807f04de01c400383f91256217c49b82c10e1e337c8ae812c804300843a580190cea000457d8a5d15b62be44bf87c1153e39640228a8b007e029c01d8ac11486079c34a8ab1023a17d402091c51bf601a4495892511a621545bf881f0ca230dc4f58b74808315b465587251b2a3dac8c2857b04422fdc7d08ca3009a1604020403f92fe2be457d8a9f14ea38dc1858091052647146fd805b00d2324c5848b990b26043c560403b800225fc57c8adb14ba1f0454f874b1cb201145458c09014e049c8e28ac100d217d44928b7f008e1c0c0a6402180022b9400c8afb14ba2b6c57c897f004229d418587c1153e38dc5b9898f0cae19240198be700d10086000801915b62b9433d8ab10cfa2bec52e8af900421f0454f8e59007647145768dcf019e01a45ae892b124a24c4469885516fe1f6c0ea855d008e3b8429b8267061e27da01dcaf91cb22a7c52e8afb148600845458ae50c5e1d2c4bf807700ea2b042b885f5014602bc513809500d22c24495892512620fd41fb88d310aa2f8c0478b7f0fb60b6c0ea8fa5108a1f544a3810b0b2900863a58af912fe0efc0228dc4803300843e1802100022be472c8a9f15f6297456d897f0032195401d8a751c6e0d941858b73007e0a4c521898f11a6218435181e105d202448e28aed1bf6192c1bf88c31102116c1ff409192fe2be45b981f91b2900ee00c800112fe2be456d8a5d15f6008454f8e590e960114545803b1486039c36a91c50e4a1b2c8c2813d0af6386c7d08583018a3acc61b83e510aa0a4a01dc001004225fc57c8adb14ba2bec54f8e590e9601145458019014e2b0460491c515da37ec03488c106fe24ac496892503c2220449b885511da207c2ae803b144e3e9409385f50ae23b644b880910e3213241f540a78132075c15390a506e60054641838e803300040108a9f15f6297456d8af912fe2b9431780191582029c53a8e3706160dec149857310c2311c8da88fa814f000457d802112fe2be456d8a5d153e39643a58045014e00645608ae50c5e2a2c03a85f50ae2028c0588a4303ce039c07d8f270de202b42ef80030b920c1c4028939127a2154623805b0fb630dc8da8311019a0b5439540a395162bec57c85db1f420e5c30f86fb04ea24ac49287030e3a1c7c367805b16fe207c26b8311014600a2058c001158225fc57c8adb14ba2a7c72c874b008a2a2c05380750bea2b9431780b5016202542d340b180d22c2449583e511a611e40ac864a812b15b403a86d50162025420d876908f2160c23e8481088a3c5c0a280c281631a9c2b686d5131a1bcc115874b0e52005405886cb02a2152c001862d108e0c1c0d38d71128d02d6000897f15f22b6c52e8a9f1cb21d2c0228a8b014e01d4572862f015e2ac404486d5194601a42a68151015624aa044c089083603cc0d98fff1d66067409e87630c5902263948089002a1b2c0588e1b0c1d02c68c2851a815f15b4353804b00d6048c2a28dd2815b0e5c078892b124a0c3c18888551e0a207c077833680eb0f7c03a40a780022b9457c8e59153e297456d897f238a2bb46e781030a9a23041bf8b5d019e078444088db126e07bc0a44075855a149c075846280330004572897f15f22b6c52e8afb00422a7c72c874b008a2a2c00c82a700ea290c07386d5238a1ca4058407592fe2be456d874b008a2a2c03a8ae508ca289c03b91c515da373c2a688c106fe1d845ae80cf03c224dc271847680ef0a9c39480890eaa422c00a85990a922d8a03ac3df082a12d46c484390a4a019200cca9f15f62be44bf8a751c6e0d94185801916e600fc1bd8293131e081c05a886103d2305c06c826d0aee1fa43a4884905de3af44408b99000a04643788304808b0c3403f83ed110224dc0958ebd0066263c2ae853f0576079c0f48c228027004c20381410946004201bc2ad042e084c00a8f4100ea052a010c42f00022bec52e8adb15f225fc0108ac1006e4714576854d06fe240c49b87c115e609fc77a8c2d02221d641ef85ff013a1b94422810d0ff2233c47381ea806f00040108ac115f6297456d8af912fe1f0457990950dce153401b80790ae2029c52181e711820f440228a750616044c074833b0c6a18cc2ee8347060a01840288835112a24e407188d310aa218466883330686046c20080c8808b2be456d8af30dce029c52181e711820ed41c8897f080e) (ReplayFast.packedGroup 6 0xc57d8a5d12fe2be400c86810016001c576827f1bf6007c49b8971008e428456040078016000c4bf8af900422bcc00c88f315f6001452e868104e229d456d867500ae289c0038a8b06161b9c4d6806f15820cec06f85710bbe1774006897112722154430805b170e249c27e829c801b17d42b8830b0d1a19544bf8af90e061c443878751001a24e44308be300b6023c7538633008100362fa86e7005201441f283470dfe021c1e781e904c20a6c498400b800625fc57c802115e600644798afb000a2974340827114ea2b6c33a8057144e001c545830b135a195428183df00f22b04576827f1bf6037c005804703d623ac2c3805a80170c2c49c893710c2016c47480dd170e249c2ba8027039627ea002c00300424252001c7bf0006001452f802506b600e42a8800b214d0016001800d004a00145308ac50aa244aa002c025001a003c52880112092295427b81bd0086008452d8953000600e41ad800514962f047e08281069608847e29191090213ac636400580060d6c01c80130bea15c425886e70d320b8400b8903126e04440338ed90ab2223c002892b124a234c40f802f003a177c0978030805f017c0f2401d868e1774041813f014a1124017400580420b6400285dd05e9005e001835b0072004c25886e70d3200844688b9920960b642ef85dd068e018427d88a9112a14ac0248cd10f9a08cc76c89330ebd004e1ef84fb083e158c84b401194a2412400186a500ae3e72007c0250072003401080030aa20ecc016800f0022004c03e85f50b4a00b45548a7d0dce0efc58483e517c1004e2d28021211a2aa453e89d7155a01fc18689250c6224dc02a8587185900460108003005a003c340833912ce02a408a8aa5157201fc1df86e7217e240c49b892b124a38b4469885510ce0044358807d0026156441e801b002e04bc05b81e109fd006e14281e91f420cd42098652802f20f446983bf01560d5431a809680270ff40a94011957a30643838cba801f2afc2d28aae801b00941ad80390017000c004c09908220dca001c00314be00245148377000100260018a5f0016000c52f8001008a2b0c701800300422bd452f8001008a2b0c00487bf0c422bf40078add07122b9c33f8983001a236c49b83a50b16011a006c4b10c5e00e401088d100a60c84326908d0dd20194006848f090d00260018a8d0006002456187bf15ce2b743178a5f061a008457a862115fa003c09a82890b16236c490400f95ba2b9c2c485871242312402340098042000c57a8ae7091a00e453b8b11122a2dfc6cb87bf15f9000e0078b7b001e000401c8a5707660ddc510848d15760d6c001802116022b5437380090022004c2d28aaa8027101c2468abb037a295c4b9802119b2012c4dc81b7036200ec5cc837f000a2b841da8cdd200200740684011880e123419c842f07be006c1ef82ad07221b9c55d897315c243dc1bf8903126e1d64088806901ae02742ff899a8013000c0078ad50dce000452b83771442008458080390766123455d81bd06ea10bc5428427061a01fc85f8903126e24ac49285a5022238b403388d310aa219c0d786e5010a1c4c3958cd913722114453884111360364062833503d20784086875f0eb20124383805d016e077c1aa80b918de00243d380a0801f008400780231ee5003e001800100720ddc00880370026003c3df8ac50ae22b7c33f862f0dce04944958005063e0c9c031400f8f7e003a009c0030cfe00041d98377002200dc00984b30e1200e42038021224a413c4b789710bea15c42d28939126e24ec7038be31732241c66c804b0126046406c8595090a124400b81051f8a0b7c76540138002004c01c40378006000401c8037007e0044010806b0ae21efc54780f915be18bc373805508cd01ae3df8d38807f0ecc24683770f7e28aa01bc001000612cc3d2837706ea00e419c8021143e011401f4011800200e400883b3080e0d6c1ef8065006e3f02032c3df003742b400d40118c4600041bb8375000619fc01c833900222a3c07c8987145601fc46d84c7158a2fb431786e713c224ac49688d300b626745d385890ae615d40f0819917890046311800106ea000c01c83390042004401fc7090cfe35e469c807f11b624dc02383fb00ce04442c586610cb6073c2494011876600e420a84b500220194235401b855a03ac00a40038042296c001800b87660002001c7bf0042000401c8a5b06ee28940228abf0b4a2abc0db81bd137206c466c804b15c62b64317878112f62bdc005857100063474203803b00a60c8418f801a807715c42fa80d9115e24dc2ca8117090a022c00b801d21bd006e01088d11732468c059800d08aa006c8c840038ae217d4317830d07c2314c02d871d0f9e24ac4f081190005002e0108af714b600041bb8a25037a00e40228abf0b4a2abc4dc80c5036e06c4025878106c60d6c0058407007e17cc6708fc51abe00ea01fc0010072101c0108a5b06ee28940228abf0b4a2abc1ef81b115b21e04034803f126d01a61ef80bd008e03ac3818f15002900fe010897b14b60dfc57580eb222a00fa005c02115ee2abc5718ad90c5e296c89386bd061a01fc46d8937236a20cc0338713112201a400581e1066a215c46a864d092a193a034c3df04562b8c5e58493090a0a8400b80eb05a601ca033c5ff07fa04aa01dc46d21bd))) (q (ReplayFast.packedGroup 5 0x24c4062885510c21f6c4fe81e100162a2c0068ac10ae2159402d873500b2262431986850f720f946c2843b182e14ac17180e4801b00040058a8b00062a7c52e802115e62be456d80ed1486001c0048afb000a2e3c2d8860d013202fc7f1859901ea1994334838d009d002e0008af9000e29d40018a9f14ba00845798adb074624ac42a89fd01da290c373830b00122bec31180051cde002c340864504c601ec2dd805a801700040048afb0c462be40108af315b61b9c0018a9f000e29d4737813314ba0e8c495885512621f6c607815f1cb20fa4492886702620f9c015886111a60c2c04d80ed000a19541aa881b105a06b462e8109067d001e0018001153e00845798a5d15f22b6c1d1892510ce24ac002865501da2ce452186e700122bec311897f000e2b042b88565011e1cd462284e7084638ec2ad896d0da6141468f8261013e2a2c1868f9500da016a003c00100122bec1a78004800300140108003000e000401c8d51006a059c0c840098042000c7a740078006001a002c02116020014011800b001229d41858ae500422bcc0018a9f15f2188c0078ac10ae22b6c317800d0745003e00280230016002453a830b15ca00845798af90006396454f897f0562188c56d8b8f0c5e1b9c1d180d9125624b44308c471cae016c4838c1703c215e42bb8efd0f8a0a32005c00500460024005801300220d6c0018e2914862a7c1b78a27001e10740408353024203cc450401180422c040088013800a188c004800b158215c4572802300422bb411f803d214618dc0064011800a188c004800b158215c4572802115e62be40018e59153e25fc011800f083a2b6c31786e701da0e8c06a80fd148624ac42f88db0102016c72b855b02420c4438182c8801f002457c8003153e00845798ae5001600143118ac10ae22a2c011830d15b618bc0df800d80aa2492005c00300122a7c0028023001638a41b78a430182289a005c00915ca00845798af90006396454f897f000a008c311814f0c1a2a2c6c4807f144e220400580bb15da28d48518c350c6e1c14132892d018e032c4768208801718342cc8b8f01fe00845d988a1002a1ee4295854907ca06a4282896c8013000c0028023000f0dc40004005800600843e140038f7e000c0048007000a00e4005804d148609c42d3400b8042001401c800706b6000c08381bd0016435c1a582811f822f047e28221232211fc27591788017000c57c802115e62b6c373800915822bec003800500720ce452e842f045600b4138838115162ac4340886500fe046c49b8e2d00ce1b92004c0050072001c1ad8008800f000c01087bf212900163df80050042) (q (ReplayFast.packedGroup 3 0x38a41b78a43144e03dc560800907e2333c57d83e5214a2b6c37383a3161224942fa8b7f07be00cc075827e801300045458003004200140008a5d000e113c00486231c52290c01c8a9f06de289c07b8af915e62b6c3738681061a0e8c495885511a6396400d892510ce2b042b88655167225fc02d808f0aca18cc39a8c451c7625b4369850504c220fc7ca40098002297457c807f126e000c0038e29148600e40028a9f06de289c07b8ac10caa2ce4010844f15f60fb43138c791db217cc381808d08d5001e0008a5d000e29d4185800500122bec311802115e62be40018e59153e2b6c37380ed0746026c521892b124a) (ReplayFast.packedGroup 0 0x42000c002865500022be452e8a9f1cb22bcc003835b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h58 h59 h105 h106 h112 h122 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z4008,Z905,Z905⟩,Z1553,(R Z2404 u48 48)⟩,⟨⟨(R u7 Z296 7),Z3615,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u106 Z1730 106),Z2653⟩,⟨⟨Z521,Z3826,Z521,Z521⟩,Z1207,(R Z1901 u69 69),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u7 Z694 7),(R Z3934 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1400,(R u122 (R u106 Z2163 106) 122),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z4026,Z939,Z939⟩,Z1576,Z2427⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3663,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4100 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2679⟩,⟨⟨(R Z576 u108 108),Z3866,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1271,(R u70 Z1947 70),Z2829⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1454,(R (R Z2221 u108 108) u123 123),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4044,Z977,Z977⟩,(R Z1613 u64 64),Z2511⟩,⟨⟨(R u65 Z405 65),Z3743,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),(R Z4129 u124 124),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1828,Z2726⟩,⟨⟨Z613,Z3896,Z613,Z613⟩,(R Z1344 u59 59),(R u71 Z1988 71),Z2850⟩,⟨⟨Z792,Z3972,Z792,Z792⟩,Z1490,Z2297,(R u128 (R u112 Z3310 112) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3575,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,(R Z4062 u90 90),Z1004,Z1004⟩,(R u1 Z1656 1),(R Z2619 u59 59)⟩,⟨⟨Z486,Z3791,Z486,Z486⟩,⟨Z1170,Z4153,Z1170,Z1170⟩,Z1864,Z2760⟩,⟨⟨(R u6 Z650 6),Z3914,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u112 Z2039 112),(R u128 Z2890 128)⟩,⟨⟨Z854,Z3988,Z854,Z854⟩,(R (R Z1532 u90 90) u126 126),(R (R Z2351 u42 42) u48 48),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R Z4012 u126 126),Z916,Z916⟩,Z1562,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z302 71),Z3629,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,Z2657⟩,⟨⟨Z528,Z3830,Z528,Z528⟩,Z1214,(R u6 Z1914 6),Z2811⟩,⟨⟨(R u7 Z701 7),Z3938,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,(R u44 Z2172 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3496,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,(R Z4030 u126 126),Z950,Z950⟩,Z1584,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3690,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4106 u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1281,Z1952,Z2835⟩,⟨⟨Z745,Z3956,Z745,Z745⟩,Z1468,(R u44 Z2233 44),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3547,Z163,Z163⟩,⟨Z987,(R Z4048 u90 90),Z987,Z987⟩,(R u128 Z1626 128),Z2554⟩,⟨⟨Z427,Z3757,Z427,Z427⟩,⟨(R u71 Z1139 71),Z4134,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1841,Z2742⟩,⟨⟨Z622,Z3901,Z622,Z622⟩,(R Z1348 u59 59),(R u71 Z1997 71),Z2858⟩,⟨⟨(R u1 Z802 1),(R Z3976 u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2304,Z3319⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3591,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z4067,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2639⟩,⟨⟨Z496,Z3803,Z496,Z496⟩,⟨Z1178,Z4157,Z1178,Z1178⟩,(R Z1875 u5 5),Z2765⟩,⟨⟨(R u70 Z664 70),Z3920,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R u112 Z2048 112),(R u128 Z2900 128)⟩,⟨⟨Z863,Z3992,Z863,Z863⟩,Z1536,(R u112 Z2359 112),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z4016 u90 90),Z925,Z925⟩,Z1566,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4090,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2661⟩,⟨⟨(R u44 Z543 44),Z3839,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2815⟩,⟨⟨Z709,Z3944,Z709,Z709⟩,Z1428,Z2181,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3505,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z4034,Z958,Z958⟩,Z1589,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z373 1),Z3719,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,(R Z4110 u124 124),Z1105,Z1105⟩,Z1799,Z2700⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,(R Z1292 u58 58),(R u7 Z1967 7),Z2839⟩,⟨⟨Z771,Z3962,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),(R (R u44 (R Z2249 u42 42) 44) u48 48),(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z190,Z3563,Z190,Z190⟩,⟨Z993,(R Z4053 u90 90),Z993,Z993⟩,(R u128 Z1633 128),(R Z2566 u58 58)⟩,⟨⟨(R u106 Z451 106),Z3776,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1148 71),(R Z4138 u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1849 u108 108),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z3906,Z633,Z633⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2003 71),Z2866⟩,⟨⟨(R u1 Z811 1),Z3980,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R (R Z2323 u105 105) u125 125),Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3599,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4072,Z1035,Z1035⟩,Z1696,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z504,Z3810,Z504,Z504⟩,⟨Z1187,Z4161,Z1187,Z1187⟩,Z1883,Z2770⟩,⟨⟨(R u70 Z673 70),(R Z3926 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,(R u57 Z2076 57),Z2908⟩,⟨⟨(R Z892 u90 90),Z3998,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1540,(R u112 (R u106 Z2368 106) 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z4020,Z931,Z931⟩,Z1571,Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4096,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2665⟩,⟨⟨Z561,Z3860,Z561,Z561⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2820⟩,⟨⟨(R u71 Z723 71),(R Z3948 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1450,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3168⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4039,Z972,Z972⟩,Z1604,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z386 1),Z3732,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),(R Z4125 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u44 Z1810 44),Z2722⟩,⟨⟨Z607,Z3883,Z607,Z607⟩,Z1322,(R u7 Z1974 7),Z2845⟩,⟨⟨(R u112 Z778 112),Z3968,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1485,Z2281,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3569,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1000,(R Z4058 u90 90),Z1000,Z1000⟩,(R u1 Z1647 1),Z2607⟩,⟨⟨Z474,Z3784,Z474,Z474⟩,⟨(R u71 Z1155 71),(R Z4149 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1854,Z2755⟩,⟨⟨(R u6 Z642 6),Z3910,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1374 u89 89) u123 123),Z2017,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z3984 u90 90),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R (R Z2328 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3608,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4076,Z1043,Z1043⟩,(R Z1719 u42 42),Z2649⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,⟨Z1194,(R (R Z4165 u124 124) u126 126),Z1194,Z1194⟩,Z1890,Z2782⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,Z1392,(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨Z898,Z4004,Z898,Z898⟩,Z1547,Z2396,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R Z4009 u124 124),Z907,Z907⟩,Z1555,(R u112 Z2409 112)⟩,⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1056 u69 69),(R Z4083 u114 114),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1742 u114 114),Z2654⟩,⟨⟨Z522,Z3827,Z522,Z522⟩,Z1210,(R Z1902 u69 69),Z2806⟩,⟨⟨(R u7 Z695 7),(R Z3935 u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z942,Z4027,Z942,Z942⟩,Z1578,Z2434⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3668,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,Z2680⟩,⟨⟨(R Z577 u108 108),Z3868,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1274,(R u70 Z1949 70),Z2832⟩,⟨⟨(R u71 Z732 71),Z3953,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,(R (R Z2222 u105 105) u123 123),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3534,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,(R Z4045 u124 124),Z981,Z981⟩,(R u128 Z1617 128),Z2542⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3746,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),(R Z4130 u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1832,Z2729⟩,⟨⟨Z616,Z3897,Z616,Z616⟩,(R Z1345 u59 59),(R u71 Z1991 71),Z2855⟩,⟨⟨(R u1 Z795 1),(R Z3973 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2299,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z4063,Z1013,Z1013⟩,(R u1 Z1659 1),(R Z2620 u59 59)⟩,⟨⟨Z490,Z3792,Z490,Z490⟩,⟨Z1172,Z4154,Z1172,Z1172⟩,Z1866,Z2761⟩,⟨⟨(R u6 Z651 6),Z3915,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R u112 Z2042 112),(R u128 Z2893 128)⟩,⟨⟨Z856,Z3989,Z856,Z856⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2355 u42 42) u48 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z4013,Z919,Z919⟩,Z1563,(R u112 Z2413 112)⟩,⟨⟨(R u71 Z303 71),Z3631,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),(R Z4087 u124 124),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2658⟩,⟨⟨(R u44 Z534 44),Z3833,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u57 Z1220 57),(R u6 Z1915 6),Z2812⟩,⟨⟨(R u7 Z703 7),Z3940,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1423 u90 90) u124 124),(R u44 Z2175 44),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3498,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4031,Z951,Z951⟩,Z1585,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4107,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z583,Z3876,Z583,Z583⟩,Z1283,Z1958,Z2836⟩,⟨⟨Z751,Z3959,Z751,Z751⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2243 44),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3550,Z187,Z187⟩,⟨Z990,(R Z4049 u90 90),Z990,Z990⟩,(R u128 Z1628 128),(R Z2562 u58 58)⟩,⟨⟨Z433,Z3763,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4135,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1846 u108 108),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,Z1353,(R u71 Z1999 71),Z2859⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2306,Z3320⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3593,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1028 u5 5),Z4068,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1679 65),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z499,Z3805,Z499,Z499⟩,⟨Z1181,Z4158,Z1181,Z1181⟩,Z1879,Z2766⟩,⟨⟨(R u70 Z667 70),Z3921,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,(R u112 Z2051 112),(R u128 Z2902 128)⟩,⟨⟨Z866,Z3995,Z866,Z866⟩,Z1537,(R u106 Z2360 106),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4017,Z926,Z926⟩,Z1567,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z311 71),Z3639,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4092,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,Z2662⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2817⟩,⟨⟨(R u71 Z714 71),Z3945,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2183,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3508,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z4035,Z962,Z962⟩,Z1592,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z376 1),Z3722,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,(R Z4111 u126 126),Z1110,Z1110⟩,Z1800,Z2704⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,(R Z1293 u58 58),(R u7 Z1968 7),Z2840⟩,⟨⟨(R u112 Z772 112),(R Z3965 u114 114),(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1480 u89 89) u125 125),Z2276,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3564,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,(R Z4054 u90 90),Z995,Z995⟩,Z1634,(R Z2567 u58 58)⟩,⟨⟨(R u106 Z454 106),Z3778,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1150 71),Z4139,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1850 u108 108),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),(R Z3907 u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2004 71),Z2869⟩,⟨⟨Z814,Z3981,Z814,Z814⟩,Z1502,(R Z2324 u105 105),Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4073,Z1037,Z1037⟩,Z1699,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,⟨Z1189,(R Z4162 u124 124),Z1189,Z1189⟩,Z1884,Z2771⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u57 Z2078 57),(R u57 Z2923 57)⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4001 u114 114),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1541,Z2382,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,Z4022,Z933,Z933⟩,Z1572,Z2422⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨Z1079,Z4097,Z1079,Z1079⟩,Z1775,Z2666⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2821⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1451,(R (R Z2218 u105 105) u108 108),Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4041 u114 114),Z973,Z973⟩,(R Z1609 u64 64),(R u57 Z2503 57)⟩,⟨⟨Z391,Z3733,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4126,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1812,Z2723⟩,⟨⟨Z609,Z3884,Z609,Z609⟩,Z1327,(R u7 Z1976 7),Z2846⟩,⟨⟨(R u112 Z781 112),Z3969,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1486,Z2283,(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3570,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,(R Z4059 u90 90),Z1001,Z1001⟩,(R u1 Z1649 1),(R Z2615 u59 59)⟩,⟨⟨Z478,Z3786,Z478,Z478⟩,⟨(R u71 Z1156 71),(R (R Z4150 u114 114) u124 124),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1857,Z2756⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2023,(R Z2883 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3985,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1529 u90 90) u126 126),Z2329,Z3339⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3610,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z4077,Z1045,Z1045⟩,Z1720,Z2650⟩,⟨⟨Z513,Z3823,Z513,Z513⟩,⟨Z1196,(R Z4166 u124 124),Z1196,Z1196⟩,Z1892,Z2783⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,Z1393,(R u122 (R u106 Z2160 106) 122),(R u57 Z2927 57)⟩,⟨⟨Z900,Z4005,Z900,Z900⟩,Z1549,Z2398,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,(R Z4010 u124 124),Z911,Z911⟩,Z1558,(R u112 Z2410 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3619,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,Z1746,Z2655⟩,⟨⟨Z526,Z3828,Z526,Z526⟩,Z1212,Z1905,Z2807⟩,⟨⟨(R u7 Z697 7),(R Z3936 u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,Z2170,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z4028,Z945,Z945⟩,Z1579,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3670,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2683⟩,⟨⟨(R Z578 u108 108),Z3873,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1277,(R u70 Z1950 70),Z2833⟩,⟨⟨Z735,Z3954,Z735,Z735⟩,Z1457,(R u44 Z2231 44),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z4046 u126 126),Z983,Z983⟩,(R u128 Z1620 128),Z2545⟩,⟨⟨Z421,Z3749,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,Z2730⟩,⟨⟨Z618,Z3898,Z618,Z618⟩,(R Z1346 u59 59),(R u71 Z1993 71),Z2856⟩,⟨⟨(R u1 Z798 1),(R Z3974 u124 124),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2301,Z3317⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3581,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4064,Z1022,Z1022⟩,Z1661,Z2626⟩,⟨⟨Z493,Z3794,Z493,Z493⟩,⟨Z1174,(R Z4155 u124 124),Z1174,Z1174⟩,Z1869,Z2762⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,Z2043,(R u128 Z2896 128)⟩,⟨⟨Z858,Z3990,Z858,Z858⟩,Z1534,(R u112 (R u106 Z2356 106) 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z4014,Z921,Z921⟩,Z1564,(R u112 Z2414 112)⟩,⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),(R Z4088 u126 126),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1758,Z2659⟩,⟨⟨Z538,Z3835,Z538,Z538⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2813⟩,⟨⟨(R u7 Z704 7),Z3941,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1424 u90 90) u124 124),(R u44 Z2177 44),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3500,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,(R Z4032 u90 90),Z952,Z952⟩,Z1586,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z368,Z3716,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4108,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z587,Z3877,Z587,Z587⟩,Z1286,(R u7 Z1962 7),Z2837⟩,⟨⟨(R Z761 u48 48),Z3960,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1477 u89 89) u125 125),(R (R u44 (R Z2245 u42 42) 44) u48 48),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3551,Z188,Z188⟩,⟨Z991,(R Z4050 u90 90),Z991,Z991⟩,(R u128 Z1629 128),(R Z2563 u58 58)⟩,⟨⟨(R Z443 u42 42),Z3767,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1144 71),Z4136,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1847 u108 108),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1356,(R u71 Z2000 71),Z2860⟩,⟨⟨(R u1 Z806 1),Z3978,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,Z2311,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,(R Z4070 u114 114),Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,⟨Z1184,(R Z4159 u124 124),Z1184,Z1184⟩,Z1880,Z2767⟩,⟨⟨(R u70 Z668 70),Z3922,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1386,(R u112 Z2054 112),(R u128 Z2903 128)⟩,⟨⟨Z868,Z3996,Z868,Z868⟩,Z1538,(R u106 Z2362 106),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z4018,Z928,Z928⟩,Z1569,Z2419⟩,⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,Z2663⟩,⟨⟨Z555,Z3858,Z555,Z555⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2818⟩,⟨⟨(R u71 Z717 71),Z3946,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,(R Z2196 u59 59),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z88,Z3509,Z88,Z88⟩,⟨Z963,Z4036,Z963,Z963⟩,Z1598,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z377 1),Z3725,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z4112,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u44 Z1801 44),Z2707⟩,⟨⟨(R Z601 u5 5),Z3881,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1294 u58 58),(R u7 Z1971 7),Z2843⟩,⟨⟨(R u112 Z775 112),(R Z3966 u114 114),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1481,Z2278,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3566,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,(R (R Z4056 u90 90) u114 114),Z998,Z998⟩,Z1640,Z2594⟩,⟨⟨(R u106 Z460 106),Z3780,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1152 71),(R Z4147 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1851 u108 108),Z2753⟩,⟨⟨(R u6 Z638 6),(R Z3908 u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1372 u89 89) u123 123),Z2005,Z2872⟩,⟨⟨(R u65 Z821 65),Z3982,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,(R (R Z2325 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3603,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,(R Z4074 u124 124),Z1039,Z1039⟩,Z1705,Z2647⟩,⟨⟨Z507,Z3816,Z507,Z507⟩,⟨Z1191,(R Z4163 u126 126),Z1191,Z1191⟩,Z1886,Z2776⟩,⟨⟨(R u70 Z677 70),Z3928,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨(R (R Z896 u90 90) u114 114),(R Z4002 u114 114),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1543,Z2394,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4023,Z935,Z935⟩,Z1573,Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3656,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4098,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,Z2667⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,Z1237,(R u70 Z1940 70),Z2823⟩,⟨⟨(R u71 Z727 71),Z3950,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1452,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z4042,Z975,Z975⟩,(R Z1610 u64 64),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3735,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z4127,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u44 Z1817 44),Z2724⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,Z1328,(R u7 Z1977 7),Z2847⟩,⟨⟨(R u112 Z784 112),Z3970,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1487,Z2287,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3572,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,(R (R Z4060 u90 90) u124 124),Z1002,Z1002⟩,(R u1 Z1650 1),(R Z2616 u59 59)⟩,⟨⟨Z480,Z3787,Z480,Z480⟩,⟨Z1158,(R (R Z4151 u114 114) u126 126),Z1158,Z1158⟩,Z1860,Z2758⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1376,(R Z2033 u48 48),(R Z2884 u64 64)⟩,⟨⟨Z845,Z3986,Z845,Z845⟩,(R (R Z1530 u90 90) u126 126),Z2337,Z3341⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3613,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,(R u106 Z1721 106),Z2651⟩,⟨⟨Z516,Z3824,Z516,Z516⟩,⟨Z1200,(R Z4167 u126 126),Z1200,Z1200⟩,Z1895,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u7 Z688 7),Z3932,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R u106 Z2161 106),(R u57 Z2928 57)⟩,⟨⟨Z902,Z4006,Z902,Z902⟩,Z1550,Z2399,Z3407⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,(R Z4011 u126 126),Z913,Z913⟩,Z1561,(R u112 Z2411 112)⟩,⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4085,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,Z2656⟩,⟨⟨Z527,Z3829,Z527,Z527⟩,Z1213,(R u6 Z1912 6),Z2808⟩,⟨⟨(R u7 Z700 7),Z3937,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R u44 Z2171 44),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,(R Z4029 u124 124),Z947,Z947⟩,Z1581,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3689,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2692⟩,⟨⟨(R Z579 u108 108),Z3874,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1280,(R u70 Z1951 70),Z2834⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,Z1462,(R u44 Z2232 44),Z3231⟩⟩,⟨⟨⟨Z161,Z3546,Z161,Z161⟩,⟨Z984,Z4047,Z984,Z984⟩,(R u128 Z1623 128),Z2548⟩,⟨⟨Z424,Z3756,Z424,Z424⟩,⟨(R u7 Z1130 7),(R Z4133 u114 114),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1838,Z2736⟩,⟨⟨Z619,Z3900,Z619,Z619⟩,(R Z1347 u59 59),(R u71 Z1994 71),Z2857⟩,⟨⟨(R u1 Z800 1),(R Z3975 u126 126),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,Z2302,Z3318⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4065,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2627⟩,⟨⟨Z495,Z3801,Z495,Z495⟩,⟨Z1176,(R Z4156 u126 126),Z1176,Z1176⟩,(R Z1874 u5 5),Z2764⟩,⟨⟨(R u70 Z661 70),Z3919,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u112 Z2045 112),(R u128 Z2899 128)⟩,⟨⟨Z860,Z3991,Z860,Z860⟩,Z1535,(R u112 Z2357 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4015,Z924,Z924⟩,Z1565,(R u112 Z2415 112)⟩,⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2660⟩,⟨⟨(R u44 Z540 44),Z3837,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 Z1225 57),(R u6 Z1920 6),Z2814⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1427 u90 90) u124 124),(R u44 Z2179 44),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z4033,Z956,Z956⟩,Z1587,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z370 1),Z3718,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4109,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z590,Z3878,Z590,Z590⟩,(R Z1291 u58 58),(R u7 Z1965 7),Z2838⟩,⟨⟨(R u112 Z769 112),Z3961,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1478 u125 125),(R (R u44 (R Z2246 u42 42) 44) u48 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3560,Z189,Z189⟩,⟨Z992,(R Z4051 u90 90),Z992,Z992⟩,(R u128 Z1632 128),(R Z2565 u58 58)⟩,⟨⟨Z448,Z3775,Z448,Z448⟩,⟨(R u71 Z1146 71),(R Z4137 u124 124),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u71 Z2002 71),Z2863⟩,⟨⟨(R u1 Z808 1),Z3979,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2317,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4071,Z1034,Z1034⟩,Z1693,(R Z2643 u113 113)⟩,⟨⟨Z503,Z3808,Z503,Z503⟩,⟨Z1186,(R Z4160 u126 126),Z1186,Z1186⟩,Z1881,Z2768⟩,⟨⟨(R u70 Z670 70),(R Z3925 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,Z2060,(R u128 Z2905 128)⟩,⟨⟨Z872,Z3997,Z872,Z872⟩,Z1539,(R u112 (R u106 Z2366 106) 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z4019,Z929,Z929⟩,Z1570,Z2420⟩,⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),(R Z4095 u114 114),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2664⟩,⟨⟨Z556,Z3859,Z556,Z556⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2819⟩,⟨⟨(R u71 Z720 71),(R Z3947 u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1445,Z2214,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4038,Z964,Z964⟩,Z1601,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z379 1),Z3727,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u44 Z1804 44),Z2721⟩,⟨⟨(R Z602 u5 5),Z3882,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1295 u58 58),(R u7 Z1973 7),Z2844⟩,⟨⟨Z777,Z3967,Z777,Z777⟩,Z1482,Z2280,Z3257⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3568,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,(R Z4057 u90 90),Z999,Z999⟩,(R u1 Z1644 1),Z2601⟩,⟨⟨(R Z468 u90 90),Z3783,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1153 71),(R Z4148 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2754⟩,⟨⟨(R u6 Z641 6),Z3909,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1373 u123 123),Z2011,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z3983 u90 90),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R (R Z2327 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3606,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,(R Z4075 u126 126),Z1041,Z1041⟩,(R Z1715 u42 42),Z2648⟩,⟨⟨Z510,Z3817,Z510,Z510⟩,⟨Z1193,Z4164,Z1193,Z1193⟩,Z1889,Z2777⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u57 Z2081 57),(R u57 Z2925 57)⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4003,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1544,Z2395,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3486,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z4025 u114 114),Z937,Z937⟩,Z1575,Z2425⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3661,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4099 u124 124),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2670⟩,⟨⟨(R Z575 u108 108),Z3864,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1270,(R u70 Z1941 70),Z2824⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1453,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4043,Z976,Z976⟩,(R Z1612 u64 64),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z399 65),Z3742,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4128,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1822,Z2725⟩,⟨⟨Z612,Z3895,Z612,Z612⟩,Z1343,(R u7 Z1978 7),Z2849⟩,⟨⟨Z786,Z3971,Z786,Z786⟩,Z1488,Z2289,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3574,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,(R (R Z4061 u90 90) u126 126),Z1003,Z1003⟩,(R u1 Z1653 1),(R Z2618 u59 59)⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,⟨Z1163,(R Z4152 u114 114),Z1163,Z1163⟩,Z1863,Z2759⟩,⟨⟨(R u6 Z648 6),Z3913,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,Z2038,(R Z2885 u64 64)⟩,⟨⟨Z847,Z3987,Z847,Z847⟩,(R Z1531 u126 126),Z2339,Z3352⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4080,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 Z1724 106),Z2652⟩,⟨⟨Z519,Z3825,Z519,Z519⟩,Z1202,(R Z1900 u69 69),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u7 Z691 7),(R Z3933 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,(R u122 (R u106 Z2162 106) 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z903,Z4007,Z903,Z903⟩,Z1552,Z2401,Z3408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
