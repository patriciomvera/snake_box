import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2476860 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14228267092) (lf 155655) (lf 155655)) (lf 95669055742114) (lf 7449862223) (lf 17249050813)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 6241869853) (lf 3195163)) (node (lf 6107160603) (lf 1414164371881738282) (lf 16712016101) (lf 3277139)) (node (lf 93469629776035) (lf 106115691421881) (lf 69826572574767) (lf 1187845))) (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 114912791199888) (lf 17114718399)) (node (node (lf 10134659219) (lf 128657088397396) (lf 10134659219) (lf 10134659219)) (lf 101167217803412) (lf 1135028616763637916) (lf 3408169)) (node (lf 14832345243) (lf 68723839311925) (lf 61030076801067) (lf 3342691)) (node (lf 125905692598437) (lf 13624729795) (lf 1657386792662171728) (lf 14630469637))) (node (node (node (lf 6198790635083801870468) (lf 116559507521576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 14966907031) (lf 3187075)) (node (node (lf 117108525670547) (lf 131957099724906) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 778321) (lf 3424565)) (node (lf 6375858207) (lf 4362592311) (lf 59930565189677) (lf 3441009)) (node (lf 11745435815) (lf 1026937276964839556) (lf 811091) (lf 11275395112))) (node (node (node (lf 918828892453732484) (lf 136351522422836) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 1794139) (lf 3260685)) (node (lf 100615985488019) (lf 136901614280873) (lf 128108474179749) (lf 3408193)) (node (lf 106113677910169) (lf 106115691372719) (lf 132507057823949) (lf 3219847)) (node (lf 97318121824421) (lf 5436448843) (lf 2089213) (lf 16912539772)))) (node (node (node (node (lf 548883) (lf 15302008932) (lf 548883) (lf 548883)) (lf 3020251173) (lf 16040730831) (lf 1153060608667254972)) (node (node (lf 663569) (lf 138551351017536) (lf 663569) (lf 663569)) (lf 417827) (lf 8389369933) (lf 3277089)) (node (lf 120407060603027) (lf 1414164371210584090) (lf 16712016041) (lf 3277145)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 140203907735787) (lf 10201636888))) (node (node (node (lf 1122437) (lf 116558433779736) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 6107586627) (lf 141304358969585)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 11437260579116744491030) (lf 8523604047) (lf 3162411)) (node (lf 12684861589) (lf 68723570810909) (lf 13355938164705535279146) (lf 3457381)) (node (lf 8412490009117514285188) (lf 55530236715075) (lf 1657386792661942320) (lf 16107044869))) (node (node (node (lf 368657) (lf 131952670539816) (lf 368657) (lf 368657)) (lf 16040452267) (lf 14899789974) (lf 3260675)) (node (node (lf 117110136348821) (lf 136355548954736) (lf 117110136348821) (lf 117110136348821)) (lf 101717107974297) (lf 6778806339) (lf 3408183)) (node (lf 10671579287) (lf 35738356211759) (lf 62129722662989) (lf 3359091)) (node (lf 12282355879) (lf 1630403) (lf 8523817079) (lf 12885426183))) (node (node (node (lf 253959) (lf 12214403126) (lf 253959) (lf 253959)) (lf 91882494649641645491191824) (lf 50033349713947) (lf 3211535)) (node (lf 6715326495144419672198) (lf 136902151184537) (lf 127558718357668) (lf 3522881)) (node (lf 1335331) (lf 140200686117023) (lf 139104127590605) (lf 3441021)) (node (lf 128105521160357) (lf 100344827939109294114947140) (lf 2089179) (lf 10201735192)))) (node (node (node (node (lf 1335429) (lf 16107315312) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 14966972615) (lf 1720444884563640414)) (node (node (lf 1712273) (lf 15301640264) (lf 1712273) (lf 1712273)) (lf 1387141674136125460) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 1946378261) (lf 4362575901) (lf 136905372803241) (lf 3490139)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 140203907735759) (lf 12080685108))) (node (node (node (lf 73735) (lf 131951596797976) (lf 73735) (lf 73735)) (lf 7449485359) (lf 5704933397) (lf 141304224751809)) (node (node (lf 29139004497941) (lf 136354072559706) (lf 29139004497941) (lf 29139004497941)) (lf 11437512784544503480342) (lf 17114587355) (lf 3309867)) (node (lf 2214846491) (lf 139101174472877) (lf 1071986469458493610) (lf 3391851)) (node (lf 1368103) (lf 117111747289283) (lf 9445818464107210014896) (lf 16912523388))) (node (node (node (lf 1286289) (lf 100067638165556) (lf 1286289) (lf 1286289)) (lf 8781505959783715651750) (lf 8120868937) (lf 3449251)) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 13060772240729089523746) (lf 3359035)) (node (lf 14966579351) (lf 69823350956063) (lf 68726792429645) (lf 3252619)) (node (lf 22542605918217) (lf 58829040083011) (lf 25233924214) (lf 14630469639))) (node (node (node (lf 1433745) (lf 128655075131446) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 12765570287405265141786) (lf 3178773)) (node (lf 101715631349909) (lf 9150449853405433495704) (lf 15637995687) (lf 3424585)) (node (lf 2886000675) (lf 1144019871287656606) (lf 8855504637150434525356) (lf 3359103)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 68726792364093) (lf 12080783412)))) (node (node (node (node (lf 1597575) (lf 16912621692) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 7583965263) (lf 14093884494345342271550)) (node (node (lf 5570207763) (lf 16912449608) (lf 5570207763) (lf 5570207763)) (lf 103916265447573) (lf 139103053766861) (lf 3227943)) (node (lf 4093911069) (lf 8389107765) (lf 61030211084331) (lf 3375457)) (node (lf 99517413499043) (lf 6644392003) (lf 17114718415) (lf 12885991488))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 14765695172) (lf 1157564759124410560)) (node (node (lf 86321931657363) (lf 131956697071716) (lf 86321931657363) (lf 86321931657363)) (lf 105015642742935) (lf 1144036915530023070) (lf 3211569)) (node (lf 4228112411) (lf 1135012671898681516) (lf 62129722712141) (lf 3309933)) (node (lf 10846892702916925472774) (lf 954875284410613892) (lf 9445818463007429755056) (lf 1187975))) (node (node (node (lf 1679493) (lf 119858847760436) (lf 1679493) (lf 1679493)) (lf 62125695688745) (lf 598041) (lf 3383707)) (node (lf 10268893331) (lf 106115288703145) (lf 1603340847750594596) (lf 3506491)) (node (lf 35736342732825) (lf 8523341871) (lf 132507057873101) (lf 3449251)) (node (lf 10920688686960707141640) (lf 58829979607107) (lf 17181909176) (lf 16107044871))) (node (node (node (lf 1433759) (lf 139650191573046) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 1810525) (lf 3162391)) (node (lf 828746454143238280) (lf 4093992987) (lf 15570878630) (lf 3490125)) (node (lf 87650737709102135901454371) (lf 1441187619047702576) (lf 69826572574827) (lf 3473791)) (node (lf 7181033515) (lf 15906480325) (lf 1711436585126035516) (lf 12886089792))))) (node (node (node (node (node (lf 286727) (lf 14630469649) (lf 286727) (lf 286727)) (lf 128654538801323) (lf 100949364644900102929465414) (lf 16980484285)) (node (node (lf 139273) (lf 128655746220096) (lf 139273) (lf 139273)) (lf 3557187603) (lf 68725718605909) (lf 3244315)) (node (lf 6107127827) (lf 1414164371881738266) (lf 15638241449) (lf 3342675)) (node (lf 1351717) (lf 141300197744829) (lf 69826438324303) (lf 1089553))) (node (node (node (lf 172037) (lf 100065759117336) (lf 172037) (lf 172037)) (lf 12684992677) (lf 6107603027) (lf 17114587327)) (node (node (lf 10403094675) (lf 131955623329876) (lf 10403094675) (lf 10403094675)) (lf 103366241058964) (lf 1135028616360984732) (lf 3424553)) (node (lf 10805813397) (lf 68723839311917) (lf 61030076604459) (lf 3375461)) (node (lf 125906229469349) (lf 111063963566275) (lf 1657386792662171696) (lf 14630821978))) (node (node (node (lf 684626317392527492) (lf 119858042454056) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040468655) (lf 1818822) (lf 3195139)) (node (node (lf 117110136283283) (lf 136355146301546) (lf 117110136283283) (lf 117110136283283)) (lf 104465886920854) (lf 761889) (lf 3473717)) (node (lf 10805829783) (lf 4362592303) (lf 68726792478797) (lf 3457393)) (node (lf 12282306727) (lf 1630279) (lf 811059) (lf 12080021511))) (node (node (node (lf 253969) (lf 138550545711156) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 52233044189211) (lf 3293453)) (node (lf 10671546515) (lf 136901614280857) (lf 130307497435301) (lf 3440961)) (node (lf 106113677893785) (lf 106115691372703) (lf 132507057823917) (lf 3375485)) (node (lf 101716168335525) (lf 7315497035) (lf 2072811) (lf 17046683655)))) (node (node (node (node (lf 548899) (lf 15704342545) (lf 548899) (lf 548899)) (lf 4094009387) (lf 13893198023) (lf 2089087)) (node (node (lf 1187977) (lf 139650862661696) (lf 1187977) (lf 1187977)) (lf 417811) (lf 8389369885) (lf 3391779)) (node (lf 86871888846994) (lf 1548349) (lf 136905372803301) (lf 3359067)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 17114734831) (lf 11274616837))) (node (node (node (lf 1220741) (lf 119856968712216) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 6107586579) (lf 141304358969537)) (node (node (lf 29138736029715) (lf 125358956118106) (lf 29138736029715) (lf 29138736029715)) (lf 11437512784544503578662) (lf 8523603999) (lf 3195179)) (node (lf 14832345237) (lf 106115557138605) (lf 13355929156955920744490) (lf 3506533)) (node (lf 8412526037914533249156) (lf 55530505150531) (lf 1657386792527724592) (lf 16643981317))) (node (node (node (lf 630801) (lf 136350717116456) (lf 630801) (lf 630801)) (lf 12819226791) (lf 696393) (lf 3293443)) (node (node (lf 6641530511650192507012) (lf 138554572243056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297269) (lf 6778806307) (lf 3424567)) (node (lf 12819095707) (lf 35738356211743) (lf 62129722662957) (lf 3391859)) (node (lf 6715398561535624495238) (lf 1695943) (lf 8121147447) (lf 589831))) (node (node (node (lf 385055) (lf 116560447045686) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 12765570287955625001034) (lf 3244303)) (node (lf 1253401) (lf 136901614182553) (lf 129757741613220) (lf 3547567)) (node (lf 2617548835) (lf 140200551833775) (lf 139104127590573) (lf 3473789)) (node (lf 6789194545579406164104) (lf 14027432139) (lf 1925339) (lf 11274616849)))) (node (node (node (node (lf 1597573) (lf 16643981329) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 16040714439) (lf 1720444884563640382)) (node (node (lf 1543675923) (lf 15704342600) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 121510733455565) (lf 3309861)) (node (lf 4093878299) (lf 8389140541) (lf 1117024664621449384) (lf 3539291)) (node (lf 88255274378863047984037892) (lf 9445602263833815416992) (lf 17114718443) (lf 12214255621))) (node (node (node (lf 188423) (lf 136349643374616) (lf 188423) (lf 188423)) (lf 3154468903) (lf 51132995624981) (lf 141304224686273)) (node (node (lf 46732801155093) (lf 138553095848026) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730988573316399126) (lf 14967070879) (lf 3457325)) (node (lf 4228128799) (lf 139101174472861) (lf 1941613) (lf 3441003)) (node (lf 25841275035683) (lf 125907840311491) (lf 8892402629997261095088) (lf 17046683653))) (node (node (node (lf 1417361) (lf 105565196386356) (lf 1417361) (lf 1417361)) (lf 1450033) (lf 5704851481) (lf 3482023)) (node (node (lf 30238247673875) (lf 139654889193596) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 1876069) (lf 3391803)) (node (lf 14966841503) (lf 4228309039) (lf 68726792429613) (lf 3375481)) (node (lf 26940786647049) (lf 58829979623499) (lf 141303956185273) (lf 14630838362))) (node (node (node (lf 1695889) (lf 131953610063926) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 14967087323) (lf 3195157)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 16040648871) (lf 3490121)) (node (lf 3422871587) (lf 1144019871287591070) (lf 9298240007368015970476) (lf 3383707)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 208915598770268) (lf 12214255633)))) (node (node (node (node (lf 1335443) (lf 17046683665) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 62127843418185) (lf 17249067231)) (node (node (lf 1812127763) (lf 17046683720) (lf 1812127763) (lf 1812127763)) (lf 101716973625493) (lf 139103053766813) (lf 3309863)) (node (lf 6241394717) (lf 8389107757) (lf 59930565173323) (lf 3473761)) (node (lf 125905692565667) (lf 97322144410151951708749891) (lf 17114718383) (lf 589829))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 14765695124) (lf 1157564759124345024)) (node (node (lf 99516071190675) (lf 136354743648356) (lf 99516071190675) (lf 99516071190675)) (lf 104465954168998) (lf 778333) (lf 3309873)) (node (lf 6375596059) (lf 1135012671898681500) (lf 62129722712109) (lf 3285391)) (node (lf 10846928735012479320070) (lf 1026932878448541828) (lf 974947) (lf 10200743943))) (node (node (node (lf 1417373) (lf 125356405981236) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 991257) (lf 3178765)) (node (lf 100615985504407) (lf 106115288703129) (lf 1603336999258325028) (lf 3522875)) (node (lf 4362346525) (lf 8523341855) (lf 132507057873069) (lf 3473785)) (node (lf 1333088032240467976) (lf 12175328513094859710530) (lf 16712007864) (lf 16643981319))) (node (node (node (lf 1695903) (lf 12885491776) (lf 1695903) (lf 1695903)) (lf 8855301943827497320592) (lf 6241869909) (lf 3211543)) (node (lf 828750302635278472) (lf 4228276251) (lf 130857454583974) (lf 3457359)) (node (lf 11208532131) (lf 1441187619047702560) (lf 62129856929871) (lf 3506559)) (node (lf 7181000739) (lf 15906611405) (lf 1711436585126035516) (lf 589841))))) (node (node (node (node (node (lf 548871) (lf 14630920282) (lf 548871) (lf 548871)) (lf 128654538793122) (lf 14027448523) (lf 16980353213)) (node (node (lf 270353) (lf 131954281152576) (lf 270353) (lf 270353)) (lf 450611) (lf 68725718605853) (lf 3277083)) (node (lf 10404368998033204142098) (lf 1414164371881672730) (lf 16712081641) (lf 3424597)) (node (lf 29139809902627) (lf 141300197744801) (lf 69826438324271) (lf 1187973))) (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (lf 15906218149) (lf 5704933443) (lf 1153061708313116862)) (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 1826911) (lf 3457321)) (node (lf 12684894365) (lf 68723839311901) (lf 13355938164705535475786) (lf 3391845)) (node (lf 125906229502117) (lf 1613893) (lf 13577312605488510795824) (lf 15301640197))) (node (node (node (lf 756683911430455428) (lf 125355600674856) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745452199) (lf 1818774) (lf 3219847)) (node (node (lf 117108525703317) (lf 138554169589866) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719541) (lf 1585318752055590944) (lf 3522869)) (node (lf 12819112095) (lf 4362592287) (lf 68726792478765) (lf 3482023)) (node (lf 11745419427) (lf 43435608825923) (lf 679987) (lf 12080701492))) (node (node (node (lf 385041) (lf 139650057355316) (lf 385041) (lf 385041)) (lf 91880723694654925561987088) (lf 51133398278171) (lf 3326221)) (node (lf 12282159251) (lf 106115288604825) (lf 129757943210180) (lf 3473729)) (node (lf 725166411895472272) (lf 140200686117047) (lf 139104396091597) (lf 3391869)) (node (lf 128105521160359) (lf 6241755205) (lf 2072795) (lf 17046757502)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704662122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 14966972619) (lf 69826975227967)) (node (node (lf 1319057) (lf 14227767368) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 68725718556749) (lf 3424547)) (node (lf 1286173) (lf 4362575925) (lf 132506789388457) (lf 3391835)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 16175194319) (lf 11275378728))) (node (node (node (lf 1351813) (lf 125354526933016) (lf 1351813) (lf 1351813)) (lf 3288719399) (lf 12470404363979179180050) (lf 141304358904001)) (node (node (lf 29139004465171) (lf 128657491050586) (lf 29139004465171) (lf 29139004465171)) (lf 11437512784544503578646) (lf 69825364451359) (lf 3244331)) (node (lf 14832607389) (lf 106115557138589) (lf 13355938164155175485482) (lf 3539301)) (node (lf 8412526040113556504708) (lf 55531042054213) (lf 141303419363565) (lf 16644087928))) (node (node (node (lf 368669) (lf 138549740404776) (lf 368669) (lf 368669)) (lf 16040452263) (lf 991317) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 139654083887216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719529) (lf 7181459523) (lf 3473719)) (node (lf 14966579355) (lf 69823350956087) (lf 68727060930637) (lf 3424627)) (node (lf 1384489) (lf 12101424440460528091144) (lf 8523800631) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 119858981978166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 12765570287955625000986) (lf 3260687)) (node (lf 88520954929301) (lf 7084382990303170461848) (lf 1062977070777794724) (lf 3424579)) (node (lf 2885984291) (lf 140200551833759) (lf 9298240007368016167116) (lf 3506557)) (node (lf 8560118009301034123428) (lf 13758980293) (lf 139654890078426) (lf 11275477032)))) (node (node (node (node (lf 1204359) (lf 16644186232) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 16040845519) (lf 1720444884563509310)) (node (node (lf 1812111379) (lf 16107044936) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 139103053766869) (lf 3162407)) (node (lf 6241361947) (lf 4094074925) (lf 1925227) (lf 3342685)) (node (lf 99517145063587) (lf 5033730115) (lf 16040943823) (lf 12214902838))) (node (node (node (lf 319495) (lf 138548666662936) (lf 319495) (lf 319495)) (lf 4228243499) (lf 12544200348022960848916) (lf 141303956250817)) (node (node (lf 46732801187861) (lf 139652607492186) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091735) (lf 17114587343) (lf 3522861)) (node (lf 6375612447) (lf 139100905971885) (lf 62129722712165) (lf 3457387)) (node (lf 30239321546787) (lf 125908377182403) (lf 9445818464107209818288) (lf 17046741118))) (node (node (node (lf 1679505) (lf 12080185396) (lf 1679505) (lf 1679505)) (lf 26941189365801) (lf 8120868889) (lf 3514795)) (node (lf 30238650343447) (lf 136901614297257) (lf 59930162520101) (lf 3440955)) (node (lf 1318945) (lf 4228309023) (lf 110016382146554406048989228) (lf 3408249)) (node (lf 10920688686960707141640) (lf 58829174300739) (lf 17181909224) (lf 15301640199))) (node (node (node (lf 1302663) (lf 136351656640566) (lf 1302663) (lf 1302663)) (lf 132504104607913) (lf 14967070875) (lf 3227925)) (node (lf 720660063086346376) (lf 4228358187) (lf 15973810374) (lf 3342667)) (node (lf 6644097059) (lf 1144019320927797406) (lf 9298226494919463764140) (lf 3408255)) (node (lf 1400875) (lf 15906513101) (lf 208915598770236) (lf 12215001142)))) (node (node (node (node (lf 1597587) (lf 17046839422) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 7583965261) (lf 17249067199)) (node (node (lf 5570224147) (lf 119860995244116) (lf 5570224147) (lf 5570224147)) (lf 103366442524836) (lf 139103053717709) (lf 3326247)) (node (lf 6241361941) (lf 8389107741) (lf 59930565173291) (lf 3490145)) (node (lf 125906229436579) (lf 13356277955) (lf 9372026984762365821102) (lf 14227767301))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 14295793812) (lf 1157564758855909568)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 104465954168982) (lf 6376104017) (lf 3375413)) (node (lf 4228112407) (lf 1135012671898615964) (lf 68726792478821) (lf 3375473)) (node (lf 100616656707747) (lf 1026937276495052932) (lf 974931) (lf 10201653272))) (node (node (node (lf 1679517) (lf 128654940913716) (lf 1679517) (lf 1679517)) (lf 35737416605737) (lf 8120770585) (lf 3195149)) (node (lf 10671562903) (lf 136902151184565) (lf 1603340847750348836) (lf 3350935)) (node (lf 4362346521) (lf 69823216672815) (lf 139104127639781) (lf 3539321)) (node (lf 1333091880732508168) (lf 981897982156300482) (lf 140754200363192) (lf 16644104312))) (node (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 6241869901) (lf 3227927)) (node (lf 828750302635262088) (lf 4228210715) (lf 15973531814) (lf 3162451)) (node (lf 11476967587) (lf 1441187619047604256) (lf 62129856929839) (lf 3539327)) (node (lf 10994736874783114616866) (lf 5436465227) (lf 17249050861) (lf 1187912))))) (node (node (node (node (node (lf 286739) (lf 15301640209) (lf 286739) (lf 286739)) (lf 1417261) (lf 14027448519) (lf 141304224653533)) (node (node (lf 401425) (lf 136352327729216) (lf 401425) (lf 401425)) (lf 3691405347) (lf 8389369941) (lf 3211553)) (node (lf 87421711769747) (lf 1414163271698956314) (lf 16175145129) (lf 3178841)) (node (lf 55528088969251) (lf 141300197728417) (lf 16175194347) (lf 10200743941))) (node (node (node (lf 565253) (lf 10201137176) (lf 565253) (lf 565253)) (lf 15906349229) (lf 5704933395) (lf 141304359002361)) (node (node (lf 84672462880915) (lf 138552693194836) (lf 84672462880915) (lf 84672462880915)) (lf 1499191) (lf 8523604059) (lf 3522857)) (node (lf 14832378013) (lf 68723570810925) (lf 13355938164705535475754) (lf 3424613)) (node (lf 6641602578041397330052) (lf 42336097181763) (lf 13577312605488510795824) (lf 15704342533))) (node (node (node (lf 237585) (lf 128654135607336) (lf 237585) (lf 237585)) (lf 12819226795) (lf 1622166) (lf 3227907)) (node (node (lf 117110136316053) (lf 139653681234026) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974313) (lf 7181475939) (lf 3359031)) (node (lf 14966595743) (lf 8523358271) (lf 68727060930661) (lf 3539313)) (node (lf 12282290339) (lf 13893165251) (lf 1666396739890462770) (lf 12214255623))) (node (node (node (lf 647185) (lf 105565330604086) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 51133398212635) (lf 3162383)) (node (lf 12282224791) (lf 136902151184553) (lf 129757943210148) (lf 3506497)) (node (lf 864779649745649808) (lf 140200686117039) (lf 139104396091565) (lf 3416479)) (node (lf 128104984289445) (lf 7315628109) (lf 2089195) (lf 10200743953)))) (node (node (node (node (lf 1204357) (lf 16107044881) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 16040714443) (lf 69826438225983)) (node (node (lf 1450129) (lf 14630469704) (lf 1450129) (lf 1450129)) (lf 1387141674136125476) (lf 68725718556701) (lf 3178789)) (node (lf 2214830107) (lf 4362575917) (lf 136904835899561) (lf 3440987)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 16175194287) (lf 12080021509))) (node (node (node (lf 1613957) (lf 128653061865496) (lf 1613957) (lf 1613957)) (lf 4228259887) (lf 1744981) (lf 141304224751857)) (node (node (lf 46732801122323) (lf 131956025983066) (lf 46732801122323) (lf 46732801122323)) (lf 11437512780695877238806) (lf 14967070927) (lf 3260715)) (node (lf 1302559) (lf 139101174472885) (lf 15906726059) (lf 3359083)) (node (lf 8412526040113757855876) (lf 97926090784102505085681668) (lf 9445818464107210014928) (lf 16912449541))) (node (node (node (lf 9887797121271134814212) (lf 139649252048936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040583343) (lf 696345) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 138555109113976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288719513) (lf 7181459491) (lf 3522871)) (node (lf 12819095703) (lf 69823350956079) (lf 68727060930605) (lf 3506547)) (node (lf 26940786663461) (lf 1663051) (lf 2039929) (lf 14228185172))) (node (node (node (lf 1302673) (lf 125356540198966) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 12765570287955624935450) (lf 3293455)) (node (lf 101715094462613) (lf 9150449853405433594024) (lf 16040927431) (lf 3227973)) (node (lf 6644080675) (lf 1144019871287656622) (lf 9298240007368016167084) (lf 3539325)) (node (lf 8560081976655523119240) (lf 14832738507) (lf 2072701) (lf 12080021521)))) (node (node (node (node (lf 1335431) (lf 16912449553) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651620) (lf 5436465229) (lf 1720444884026638398)) (node (node (lf 3422724115) (lf 16643981384) (lf 3422724115) (lf 3422724115)) (lf 1387141674136010772) (lf 121510733455517) (lf 3211559)) (node (lf 2214830101) (lf 4094074909) (lf 61030211084363) (lf 3318163)) (node (lf 125905424130211) (lf 5570601027) (lf 16040943791) (lf 12885426181))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 121510330671253) (lf 1157564759124410608)) (node (node (lf 83418980732527781374738436) (lf 128658162139236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107859607) (lf 17114587295) (lf 3178801)) (node (lf 2080595991) (lf 139100905971869) (lf 68727060930667) (lf 3506539)) (node (lf 30239724216359) (lf 125908377247941) (lf 9445818464106941382832) (lf 1187847))) (node (node (node (lf 1286277) (lf 116560312827956) (lf 1286277) (lf 1286277)) (lf 35737416622121) (lf 991305) (lf 3547567)) (node (lf 10256524826167014998022) (lf 136901614297241) (lf 1603340847750594628) (lf 3473723)) (node (lf 4362346527) (lf 8523341879) (lf 132507057873125) (lf 3424633)) (node (lf 1333091880732508196) (lf 58829979639883) (lf 140754200363192) (lf 15704342535))) (node (node (node (lf 1433735) (lf 138550679928886) (lf 1433735) (lf 1433735)) (lf 7084346957107568115856) (lf 999920078253801626) (lf 3277077)) (node (lf 828750302635278484) (lf 4228358171) (lf 15973810342) (lf 3457357)) (node (lf 6644129827) (lf 1581121) (lf 1957999) (lf 3441023)) (node (lf 7181017131) (lf 14832738501) (lf 208915598639164) (lf 12885426193)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 7583965257) (lf 17114718431)) (node (node (lf 5570256915) (lf 125358553464916) (lf 5570256915) (lf 5570256915)) (lf 103366442524820) (lf 139103053717661) (lf 3375401)) (node (lf 10537361557) (lf 35738221977645) (lf 59930564976683) (lf 3514795)) (node (lf 99517413531813) (lf 13624713411) (lf 1974385) (lf 14228168788))) (node (node (node (lf 40134926082057) (lf 11274879016) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 120960574849172) (lf 3162371)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 6376103969) (lf 3391797)) (node (lf 6375596055) (lf 1564735) (lf 59930565189709) (lf 3408241)) (node (lf 11342766243) (lf 8412670172895966150788) (lf 974899) (lf 11274616839))) (node (node (node (lf 1679533) (lf 131953475846196) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 1549304248150851608) (lf 3244301)) (node (lf 12282175639) (lf 101716973658265) (lf 130307766132933) (lf 3375425)) (node (lf 87045020344130017658339344) (lf 69823216672799) (lf 139104396091621) (lf 3187075)) (node (lf 1333091880732491784) (lf 1053955576194228418) (lf 140754200363192) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 119859653066816) (lf 927837191354318982) (lf 927837191354318982)) (lf 434227) (lf 8389369947) (lf 3162395)) (node (lf 6107144219) (lf 3422904347) (lf 16175145189) (lf 3227987)) (node (lf 11476983971) (lf 1441187618913386528) (lf 69826572574799) (lf 1089543)) (node (lf 129204361715875) (lf 7449731147) (lf 17249050845) (lf 14227767313))))))
set_option maxRecDepth 524288 in
private def p2476860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e425385e3101a131c4ab88110a6a15e43fe841f0b421cfc39e87670ee61c3439887710a4e18442de89a2949f03442224a1994321fa2526c5ff1491292e048808f0a6614f42d985871019292602880550941291e0df84f6946f014402a8a37094129163b387650d49290e28084f6948302942224a3f88ae205251bca37141128f62bc8a2913c528de2808a3694771de42d48a398e8a1d0a51bc5ff0ba928d62af8091011e18bc519c50b0b7128c60d1850309d128b61a38612945714d44ed4907811e023416e89068cd719ac0364a2789fe139238ec71f0e39287603787b9018e030c0744a178a6e17ca50ac08d01160b8c51149fd8fd2031c16d80fc8b1320342c485b493f327e44fe8a270bb220524fec9f914361fd450e8a15142e206440e84a508f228ac4fe881494571fd42ea8a2b0cb225c451687f905ba1fc232cc7710cb21d8c2f985470a0a2042517c06f0f7203bc05080e8945b09f4047808d0c2a25c419f87f9071e0b9c18587ed0bee063c3b786c5051d27e650d8a15142e28742528479144e27e440a4a298b42287e3b887730e7927e63fa881d103228a431a89f905ba1fc450f896f0fe927e640e88190bb628b42f989f90ec528b64088547145714044044a298fea20743fc89710ee219643b186a4944f285450d87f5143a207425289fd93fa1742512c33f06160e22511c0c701f928864ba85f69437286c5044a1f8ee219643b189aa943b285440e85c90b9a20543fa8a1b8ffa284450cc08d0116037c16b80fa942f27fc039806f092a12e250ac05100aa12c42f084a0942709f41474a1188b21fa2507c0a91415283622c87fc94170e9421e4a09902a281e22b87fc940b113440a4a038122023c31785050b6d2806317895693ff27ec40049fd93f21d4a4fdc44b0ff927e632c877112dd27de059829293eb0d344b882ab13e71ddc365c7590d9527c62e485d093df037c16780fa92fb25f432c877113d527b606f80fa93d70d1c30a44a380aa014425149e984c607724f3c2630b452796047808b05aa07c24f1c5790c2125ae26385350af225ac26c49e185c2175a4efc1c709f927760e384f893b7131c26c49d98bca20144ebc347125927561a386e982ba0dea32bc6570dd1236e46d872693a70b2c14e49d18a121fb24e7c41f0b41273613189cb883e16aa4e4c08f0116070c0f549c787b211c24e2c3410559270e29e89c1890e17ca4dfc53d0be926f6282862f0bad26ee3bb86129373131c29a84d68c871d8432148ed91da01b2109c213041e0dfa4dbc27d055926d60ab834b06f926ce17081f2936302c414849af861a0dea4d6c27f061a0a3a4d4c5351351196e32d804e93570c642fb49978386265a4d4c3ad09ad190618c85f48c7f190431f49a7864217da4d2c0b30521237626b88dd0e4d268e0fb81fb08da11ac07f810307b20f4c47549a1923613624cfc3470c2d0efe0c7829286770e7c1f683be86730cec02d8338933b17dc3b186590ee2239a199c2cd03e3070c0f8433186660cc24cdc3f507e613924ccc58f038a13da4cbc2cd057526161e58984932b0fdc1dc49938792264427a84490b1e1634073807e9323007c1e484f509f2163c0e5498f8b1e16da4c6c5e10bca23444c5c4a71161126624d849893130cbc14f498784ea0e2a4c2c58d09e9260e2bb89818c2225fe3b8865912fb1d4c2e8497b836213f24bcc2e30bb125de17185d692eb24643b1497389ca181c21c49718b9a0d3430a492785b2249a4b7c3570c2925b618c830292d7259430849698596176a4b3c56100c11a9e32b86a68d471d64351496592321c8a4b1c95d0bed2586284891c8eaf15943ab495f86ca24aa4aec8db0d81256e0e184f69243070c49047198c22246438c4959849601fa327c64f0dc20dea4abc5050ba9255616585d892a71b8435fc7670d7d25264a486bc92a30b742ec47258ece1c923abc56700c11a7e474869e8d8f1b1c3b986de8ca319443ab467f8ebe19fa4a7c7570eb21b8a4a6c6150802184a4a5c06d020a19a4340c7610d01252632c87710c29251e1db8060928b0b2c15e46a5862617da329c6530d49250e2e386bd0ee61d224a0c56b00c124fe315850905ce175a49ec6810ec219ea49dc3c9089124e62fb8755126f1d9c3b249358a0213d2479c8f30ee124ce28085da92630b742eb492f91d21af2496c4a70c2924ae16282bc92530a141554915922a1a92493c275072524962bb84f692470a4c362c6570d890cc6198806092430b1c15f491f8c62176248ec2e10bb5246e39486c292331dcc3b8491788fe17da48ac7450eb51a663a8869892270b442eb491186021b4632c86d0921f00940118292921b18c4485c2d10bb11bce28085d48cab1954379490985ba18d42eb48f191e21afa483c32f0725241616582be92071a14357c73b0d5d240613f8319051d23fe195806091fb13a427383f90ac6018247dc4e909ce0fe41dc48f7882623da47cc5c90c251cbe3b9872e91ef093c03f48f5898e14b2479c7730d3d23c63b3875491c3238400648ef81520a4a394c6530e51126624c806091db19a4322c04f0c8a197231fc63f001923ae006804f0c7e1d7c32d48e98ee61b1a473c5cd06ae184a472c54711c70c842fa48e180da190c3b0866891bf19a403648dd8be6236e328876891b3037c22348d7838613e246ac0c70879) (q (ReplayFast.packedGroup 6 0x11fc4584ac186820c4c1bc4abf883a10644764abd81920cb414f4abb955220da55cc8710a7a21ba55bc457107d2ad601f81de95671f4c4344ab188fe22d2124c249049a0602557c1c509f92ab643a87d311a11036208840d0745016602c80570942296a555c03d0072111a554c7d310452a9e23f88ac954b0d1c1ab886694eb18543e98a74953b2a74551c8c70a7a22fa550c7d3153f21cc4f18870953b231c4b788be952314f426b4a67918e22fc4458313137d25be26384d68f471e8c460853d11711f960168a668fc3208c3eec45910d11f4e2e6896e8f9f20dc3e2c45911351f0620a84b902a213bc22347b98f721ef622b845b104d1ee64198459112d00de04580368f6300dc07e47a38a6e151c45b47738ec21dcc2a3847f11551d9e3b385f28f1b10f409584388f0b039415e47738ec21d9e2fa831908fe21623b0c9ab0be6151c42d475f8632151c3a6895d0be91d6602e810a8ea300f401d84fc8e2f05f438b474f90420b5c428474d831e24023a5c86f05ae20b23a4c2a1053e088c0d44745877610e239dc27f0e43063c147471f86820de238dc15d06fd1c5e10c81a68e23131438d85aa80431e7c010470d8f621c42385c7ad0e191c0e3da870a8e031e4438146ff8f121c0237ec78d0dfd1b763d186fc80ff1e1436e4037805200da020c0290081010e01480428033006403f4017802e01fa00ac01500fd00863e780208e231f84010470d8fba0082385c7e500411c0e3e280208e031ef401046ff8f82008237ec7d300411b763dc802080ef01dc010407580ea008201ec03d004100ee01d8020807300e4010404f8dba013a006c6dd00191a7636e869c80db1c5c036464b8e2e192a330c73b0cc1193639d864c8c931cec324468b8ea21a2a323c7510c8d1a463a886908cfb1d4433e46758ea219d2355c7610d5519ce3b086728d671d7c35946a98ebe1aa234ac75f0d2919e63af86788ddb1d64376439b8eb20e6a332c7590cc91bee3b3874a82f31d9c0bc46f98ece1c32369c7670da51ad63b986b48dd71dcc38542178dd6085a36dc6eb0db519be38f866e8def1c7c38844038e8a100a1f4c74507d119b63a2866c8b8f1d3c2e346ed8e9a171a35ac7490b8d134639084d0885b1c0421646b38dfa10b2346c70308591a2e37f842c88071bec20143e98dee0fa2337c6f907d10e6e376839a842f1ad410b466d8d66085a0bcc68b02f11996346817880db19bc03646618cda01b2027c665009d197e32f804e8c9b1984027400d8c9a0032325c64b00191926324800c8c8f191c00647278a8e1c9a4fac5cd13e9264e00c8992932300644c84a6b8b9a2a424f2c2cf14d5035e01980d684d3021c1344267810e099a0afc08502bd02de01180b684cb021c1324193804a064a0dcc035037106ee01a81ba875f009c1d749078c62241a1fac09107e926560178994877b14244f24045805e0ef201bc037008910860488420819700ac06540cd80560332067c02b019d09e6047827884ef023c13b4041806e0102021c03700850596046816491ef00f447b40e9807203a20e5c03b03950ee601783b884f7023c13d41af805a06ba0b3c08d02cd0eee01783ba878300bc1e041ad805a06b20d4c02d035106ae01681aa834f00b40d34a5d87da297219dc02f06752a6e28785da95330f2c27e4a97943e184a204c5b1081216e254ac39d09f11cd63a28734952712ec3084731834207ca360c28f0cd31d64360465d8ece1cc211ec3290b0601b433487610cba08f42a28543009d156e2ac855b00c1199e333806c8653122c19485f6847b17d42f98329064e1224027423b847a08ec1554a9186be2a3e2558614951b02c41948290951704741484663809e1c5c3314a898a6e17d23a1c47f11391c6e3a187450e35190e321800c8ddf1d443774a87845e08b41554a8581520a42541c53511412a0623f85f294ff0c2c2fa45a38b4617d453ec9370e7d259e29985aa8adf158c4b3456d8ada017c2b74a7b83860aea53cc28506ae0c0a53bc8e70c2629d61a3886694e7071c1614371829e054c222436f86e201e41b74a299452239a478c8f1051d29c624f849d00c129be0a9837294db18a42ea4a6b86c6036c15e4a698626220a47dc8fb14cf00bc27443f587ea10823a5c74b0b8d29960cb84e694c718a44ab495980762562530c02b005e10f252fc14f0891199e3af866694bb0e7c1ef4a5b805600bc21f4a5984fe0a3a51bc53d0be527e613185aa8e0b1d6438247278be6236c26c46c78eb21c9a251ca37094612544ff44a394361fd440c8a07102a28dc4fc8479088a034425186c70fe1295631585d8943b0d5c15646c78bd6203436383190b9a26741ab8579149220443fc87658c6a255a32cc7670eca26aa251ca370946281c40a89f9088a286c23c8a15143a1fa421e86590d8f17a440e46598fea0d5c22280d10fea206432c86c70ee318d44a846c78fea17343fc815d06260a141bd86c7055919662e688191022295430987710ee61b7c32c82dd05c21fe43f68a5782ba098c1be46598bb60a8432c84e11011295640885790bd62032524c27d1492269a327c64f0ec91bc63ac86f094a7024404785330b6a16e42c384ff101a14f44044a498ed21b2c15646cf8dd61b3a51bca09149228dc528c5e11039293651c86e4946f29345248a37101220143db80810f02) (ReplayFast.packedGroup 6 0x63c3bb866904fe0a4c2ec83af0166170417486b38896209a2e0c44b10f50ebe43e82e91052116444642fb90820bec226884a85f7210c420847b08460bec41e85d905d2113c40f42fb894e1efc3c5827f068e0c3430a87770eea1df436586ed0da61be432b8303060211ac3748103020205dc1cc881f0c8619ec2ec80d705ae0ab441d425d894a293a0bcc7e51416170442d886310b205e40c3c5e310b905e6253883904ba21842e8897d10a6131c3f787c30f1e10bc3aa875b0ea61c94329891913c618543e98611067e0d6c1ac88510b0619ac03686ef0d760bec0058289030e07ec0bc84d909b606c429f854105760ebc13482cf156a208217dc6f90d66171414582fb138e191a359cb190df6100e215864684bb129c3f787c30f1e17642ea8ad50eee1dd43bc86cb0d66061c12e885315960b444108851050a0d5c15689291632034406a80d3036e191c223866b0786255c1eb85830806215420f885e8d6717544b58ad284bb129c56a877904ba0d1c3be86570eee1dd435982850e9e05741be826315a51ace0c386cb098e1fbc3e1878f0dda2c6421586470d660de41bd81cf02ba0aac3a746b38cba1be426383110cbe14fc23e83d30a560be423745c194161f943598adf0f822cac593818f04fe17443aa86bf051e1d4c48c861505ee2c9445986bf052602a437c843b141e11e42e0846c964b063c35f829301521be421d8a0f08f217042368b248f831f04595c8bd0bc622da594c1cf12511f063e08b27894e22cc592c5e311591f064a487c1119e2bae4448acb15d32264566c45910691f0656d8949031e09fc2ea85d915d21f043ba8615159a116433647c18d7e0a4c054843b087a12741dd801f073a2b1422181510f8212e427e807d056e072a56fc6b3109a178c42346b394161f9435988451086129c55b884b12ae20fc4248a3d8a6a107c51e46b394161f9435988b3117a129c0c787af102e1f7c4b588cb13ca255c46749e5831e131c2e887550ea61c9435f891909b22b7c52c46b384fe1acc4f284a7115622c4263818f141e1cfc4ab888f115e14d4570c41f0af216824f2c6b315c2063c4b58b250d421dd44a486110b0618541ac835b0fa6063c263851515d61b0c39484d90a822792575c61506b20d6c3e98a59062a27964f285d912ae2baa4f2c7db1026225c4f2806d007e1aec13481de964b1acc5928ae093cb221c43a883301be2c6c223841113ca12e2592c18f098e09fc5074ae191762b843bc8a391122255c45c841f0af216a4131888116432b2c567c45910591ace13f842f159e129c45587a11006131c0c785d10eaa1c9435f86fb09b2136c1478293013214fc2a08397062e1acc32d4acf84fe10bc2e887550ea61c9435f89190c2a18441ad83590b062b3c45587d11006223c263818f0cc21ad426d829301320ea42164acf8ba21d5435f86f90e4a2b3c22b8890959f09fc263818f09b20a3c299851706160bdc304847908dd282e3f2886511a6213c45f8a0b11a22c845674b238e361c7c41b82d710f12c8644d818f04fe17542638a0f0e7e14144668535083e16ac131888b15962c7e22c8836941f1c9435f84db141e0a4a505c27f117e213c0c785d10eaa1c9435f8293159e02a42638a0b09b52c6e06f84448fcb1f943798b1b094e22c458ec457111d2c6e3798b169633133421486fa8fcb1bcc3f28b179626234258ac30d05212c4e22b889a8fcb1bcc3f28b11919e2c3e22b88988fcb1f94580c86108ae2152477c0df01951f9647787e5068e18543bb877d0cd2194432b85d1061a2c042af8ae794b2060c27347e591de2b9c3bb87790ef6194451c871d14c200dc3dc85d1102a225c4438adb0fca23242bc841f0b4214cc27284e7076a0edc198860908f229c421b84c50336055438580d901e92b9e57384570ffa21ec57487e513c622523f2c7e50abe2614272899b076e16e4198827314e21822586c4e909ca08940d3499b93361082477c8ef068e0c3430a87770efa194432b84ff0ba22c064258af3119123be4778ae908ae2b6a477c27f161a1ddc3bc877b0cd21b2c3288a390e3a13fc01b87b90ba2212c44b88871192107c2bc85a904a620545308b0108f21274262833102aa0e4c1c782cf067e21d415682ab01a2073c47780f4961b2b9c4f1845709fe2252580cb0108752c2e1678b0981be0af2583c31503160a3a582c87b05a221a2581c8c1083e224a580c4390152137c148830b0c112bfe435887d1146157c2d884f709ce09cc0e381a695fb22844f188a295f718543e9834710a2244c4294af9868e21fa57bc6570ef92bd628584e695e7098c1bc45df85d2177a578c29106061ba41bd810f012a04c4577c105016e19d43414aed8eea1842575caa105a22212574c5e311252b9e308857715b6278c464855f09fe13942d784f5076e2b96203842095c709642d44ae18c2a1f4c1a3886f11020b442f185d7116e278c28288b895bf185430885830a7e150418b8add86b60d644764adb8bc6230a56cc5050bad19b62ec82d105ae209212ec18d061e09740fb866c95af0b5c2ec4ad593c62b4e282885e95a3040c4754acf8bc6231a566c357100b178c43846dd900a006400a80170db92b2e17485d88cdb1504336467d8cfa19aa564c7d30df61dd2563c15f0c9a1a224a4c34712921cee186873a958b10f41ce84469587))) (q (ReplayFast.packedGroup 6 0x183c33588df0c8e191457783d10a8613342924b6f87d610825a3c86b163620a24a1c0a908761f32004c31904fe00243b48669052202a4328834706ae27c43dec875110e00dc3dc82cf0d3b037c07c46978cc2237c33b8aef016e026404a86ed0a420c1a004c27f063226ac23c866d001219a43288291015227c421d88a48cdb204c268c4570ff50026004842d81d61ee2004c0090f7a20ca11eca5907b606ee0c288ea80130d1c1ab833f037600243e481d796161f1a0ddc79716161e4a0bbc3b5087100263bb86d51356122418c85f506520d641ad846104fe10b425d8611047a0024183820d0c8a198c46f86b10e7215fc0fe855502ee250c3a640098c220d1c1ac835706b609fc18c84310d861af432986b50cda062c2a9821103760414003800909a21a745a341bb8d061a640eb8175037519b632286630c9a1a5c35c88df0e721a142bf810504d21554003818f168d10c613f83db0522193404a8685020910b63bb86d51356122418c85f506520d641ad827f0976184411e8431060e0834331864d0d6207f4003800b085910c61ac835706b6027c08286830d0a1a64345864d0016062c1ed821103761b0c32981d687fb05e4218884f090e26ac3b48669089a1d341fe88d0886305e43368430891f09fc3b487630cd21bb43688303060205dc29081fd009a062c08280af0529123613f83190cc2199c3428b6f135617d4246848f0cb624461ed820d12221af25b7c27f0ed21d8c33486d116ce0c0a218c27f0632121c4d587630da2246418183010c261854255844b107e1da42308319046e19a413f8a5907b60a445b3818508621a1437686af16db14840fe4b6b816a0a525b4c4a90956121c4d587690cd2118418c844d0fb6204c46f868116cf09fc5838291015e0412336c1791696121c4d587690cd20d1c1ab827f06320a44059849189222b2c3368aa4892319b4411417982f212442f2886296cb131c42e4b6390ba15e442f4409881210825b0c1b114852d4e1a388511216214a4a5c4cb0992190a248c49116a6234c4a58b5f889e20d2212c425084e190a5aec93516af0f2447d420182fe08024a5c84d04fe11344678b5711120d1c5ad873b12952d6e35e86bf12321854252844516aa2d6606f887696af113456588ce96ab1b243ba82ad04ba18525a9c5e502f12c9e1868b2696a3222c1a08878969f2d340e38449095e2bfa5a6c1c707962bfa5a5c44d16892d26041808703bd2d1e0dd81d6968b112c44b4b438cfa026c181467d855a08ec33e80d696830e942754b3f8d061a1432386af165607f250cca190fe92cf6565844f0f11244e2808912967719a452c4903820a240c0fe4b39889e209259bc8b90af222da59ac8830af22212599c2e905a2208a598cacb0f112cbe28088fc965b063c26c4b2b884a13343764b2781661ba4592c95305212c46186815706f52c1e13f8317016a0a42248c179092217945884aff8032005401d4afd852204441814af18a4e0f8c2964aef8d021aac0fe8307012a0412575c55715bf13fc2734ad5879213f2343c27f068e0c343434abb831e1372556c777141719a44f2c291138f02a421d449182f211842f288a7109a234c24884a5095612a42ea84450bb203444e389e50a0222f24f2c5d90f5e205c3ef827f031e27944448acb05a220d443b835711ce0ab436486bf141e0a4c26484cb0156190c46f85050b02232a4f2c27f068e1cec18686bd0d7e23a437082ad0dd221dc16b8834938f09fc3bb87150d9622241688a1d10ed1246248894b8de622f238ac77d0cae1dd436987770cd209fc1a3830d15e112464a5884c809f013c38a84909297252457546f588b22262377c23712951a1e148830306f21ba41bd8095021e095c05b86750cd5085e04a8aee82f305e410b88570a37112c42a42558b0e13d210bc179042e22a412a844d11a10956454884f04aa0ff637988be85f7113c41b4255889e20dc2ea85d905ae0ba443c888b06821cec18686bf0dc20de413185051199085e0bc82fb042e0954253844d11390f6e13f8b0684ab113417d88a70ba21d4c48c86150fa618441a383db04aa227a1edc5770bc6228457e89e309fe2bfa12ac7cd0ffe1e744f285e31141085e10b88a71166233c25382550c2a1f4c1a388771216222212ac4a708f6108c3d787df04fe1ddc3ba877b0efa1bb437c871d0cae113c235846d01fe040c08083db117a17543a5850b068e0c341bc82631195085e10b8255094e2274458896b094e129413f844f1056176422282d705d20344436887f154a0ab4497873a87c3246c14943af90da242c43f42558c2a0d1c19f8255114a2ab4443844f161620ca12ac615068e09542ec844f0cda2aec1748a7484ab18541a387d310fa242c43542178eea1be43bb827f075e22943d587db102622c4211847b094e1bb4236846b01fe040c0808adb07321dd437c877d1346133c1e983d70a36190c31f865b11be0c540c58255042d0f6e1cc8949098e132c321800d0d0e1bd40af84c507c20ff41ed43af875e129c44e896b0eee19a439d86ee92d71bcc45546ef90fe113c565882a875f0ebc377474b8baa25ac2ec46ef8dde17542ec874b089e25ae3e082e90fcb140441647c18a0222023a5c501113d1bbe3be86570eee1b2c334827f068e0c34374837914b2073c15585d50bb214043a543af9292) (q (ReplayFast.packedGroup 6 0x26c613f89b095a72c6c3e34a8b963621ca377c27f05220c0c18080af02761bba4d8c317151512461f3864487ab1b7c1bd43af84fe0c5c4d841b584fe2c9a0bcc457111900160bc800510ca06d442c847f16020ebc5698774875f21642538afa836f12443bb41b5800a05e443287ef0f861e3c41c846116f20ebc3bb87750efa1b2c49b86d30cba2b4c244848b16a621441428357041a191432d867f0d522e74156892901aa034c09b81b5036e0c0c184863f11be17c40fe84cd0b060f542924b9d891612245ce8820841b0c6c2fa820d06012e761ab82850fde1e3c2ea8acb173a214c32d8313055a19fc09b8a7896a7195c56b882116a61762571c58115c52e7e1ad835911bd2e7618d85f50aa6153c42d850b10bd2d4e168891310a52b4e49b85d512ae14043b0885e875f00140bc886516f20ebc25d8afa875f2e7441083af0ed21dbc365865715a62bee3e98b530c292b4e25284450bb20344489885305a2214450ec2851439244e1a38b70875f1a9442983af0fa62bec42889130ec22b4a1d7c6a510a60ebc473890b10a12e7656b885106ae1f4c47384a5075e24dc4b54b8193e221825bcc00516010ebe2fb85f306360c741d74b7186261ba24b5cb1b10a20a145aa474b8fe2005400c80170e010ebe25484ab0fde1f0c3c7874b11be19142a183ae8e9716141d7c5eb10b900160bc8005075e213c55889ab0ed21944334874d117e174437988d08e87121c3a143af800a05e41d7884317360d5c1a38b7887fb108c05786ed08d605bc1fe448d8eaa1d4c36989190606118c30a43af800a05e41d78afd17361e843e8880316f627c4458848d0d7a1b1448c876f17021852246cb9b0e9a25aa1d7c357068e12343a586c50ede26ac23f83ae8e9712341a3835716e21d343a5448d868e0d5c246827f063217bc5c7847f13561da43348651052202a44f8842d110e21d4585c833059e10ec21e83f7094200dc09380fc95671ee45598b0b10f52e3e458834710fe0d5c436833f08b62c2c415448d84fe0c645c78b9b0f421f44401889d090e26ac3b186d112320c043098615129a08dc255848c973711fc25389ab12ea18524c5c48713561d8c48c844d131618525c7c357068e0ffc5c7889d10d621f423f89ab0ed219a43a68913113d2e3e13f8319090e26ac3b4866905221d3405983470e950ffe1ff889d114a1a0e23f868313550ffe1ac835b04fe0c6424389ab089a1da43b188b10f561f6c40986690dd62464253842314b20a44308846b0dda061405783fd87fe0e64470400587fa001440d87b308c209fc0bc8319171e2bf458988d117361af436288e90da21dbc1818301135617d410684890c9a1a1409b82ad10f22b5c3e74137826e026c0824b9b91522c4c4688afd04fe0c641488b990ed21d8c36586d106061f1404a8837016e2b5c33888790cfe0ab409b810497330c6413f8b97852202a45cac9ab172711e421d4b8f800a2e3a5c8c2af10f12e3e58988d10f9e2b5c43c83411596222a5c6c13908612dfe08a83028d071da4248c65113e100161fe846102f21244002878b0fd609fc18c8afd0d0618543bb87750cd224dc3698a59052226ac1818301041205b404a84890cbe198c32686910d621a140c98105137e1a2e03581fc8d072bf43df87eb04fe0c6425584a917121da43b186690da2246414883030602184c04a86ee8ceb005c385452190ea2dcc419400596fe118413f831915fa1ef455687690ec619a43688919121e29641ed82910e9a0c0c18086130c2a061404a82370956041434186850cea1abc05b81fd0a421bb4345800517061bcc4034aad84fe0c644d5847917122ab430a491189560c642fa89111356122457e827f1702193400080330f8e1a1415681050d922e2e369830295fb09fc18c8afc8f7b118413f83190f7a2e2c230827f063226ac2fa8489122219b45c486150eee1dd433486cb0da6243c14883030cbe02542188675026e02dc156845b10e91ef6230827f06321ef45c5c7690ec619a43688919121e29641ed829106060c043098615030a025411b84ab020a1a0c34286750d5e02dc0fe85210dda1a2c0028b8308b6204a3dec2a708c209fc18c89ab0bea1224488866d171218543bb87750e2a19a4369890f05220c0c32680a9012a19dc05b845b0f792e2625d89aa96ff2df413f831916fe21ac5c38afd86521da43b186690da22bf25c3c7ff0f3a118413f8319170e18543bb87750cd21b2c49b86d3055a26ac1818137091210c25c3c7cd0ffe1e74230827f17022e1649b8b5496ff1f343ff879d08c209fc5c2861516fe2a345c14b858e2a242c43e4a8d865225745464b83895212ac13f831917021da43b186690da2246414883030602184c05586ee970312a4255827f063226ac2fa84891222191433188df0e722e0430987770eea19a4369843106052e0613f83190b0a08dc2c083010aaa1b54334874c922309fc4884b7f90520a9c2308b47094a2b2c30a871510f92df63ff879d08c222944f88b7b84fe0c643aa8753126e1afc369891913560ca41818615091212ac218449186ae0d1c2488b79907620f455b890b109512461fe849102f12dde05482948d2f198434b8677000e02da5bac18b05292dce2528b1a892300241a3835709222dc622c8b7089230d1c1ab849096e32c142ec43d186b20d6c13f83190952) (ReplayFast.packedGroup 6 0xc543224b3f8bb60c642fa85470a0220b4584886e964f1e4c58487869617185419f87d310e62c244184903809e0c6413f890315f71ddc3ba8669126e2e5a559c0a91725240e004804f000a18d448185eb1541240e1df875f05a21bbe22c85db0d53140444843bf88b22252027c04f077e19c6420844b107d0efe027884d077e129c2f28842877f10bc027800500122134318883d068e1efc3c586150eee1dd43be86690cae2eb440f83bf108619c441d82d716362c2406f844706e22ea2338c27f061a0d1c3698303020603fc18089f514b20a441198171041219c21dfc42f08c21c52027c009000a013c1df842d885a229a344c2d70bb510b62258898877f09fc318862f077e10b42e08347061a098c1bc86e30dc21b7c33486d312320a4452c83db06061854309894d0222061409d84a70b0215e43e8880315de237a216c27f114622bc3ec87a9101e221421684a7084611ec1a3830d0eea1b4c37c83011346178c46043bf88c20efc34487770eea1df436986570d522adc2e046a98cd209fc45187d90f5222141a3830d16220de41488a5906060c041ed8257012a061459f8b668d13118413f86a90d1212ac2e08347061a098c30983790b0215e437186e10cd21b4c1ed829114b20c0c18080950222061448145c18b8221f2344c61514ea0cfc1a3868910491aa6230827f11461f64407888510620d1c18686150c2625342528b1b10e62d5435f86d3160e1bba1dfc3bf0efa195c3544797883e16a21dfc3bf0c2615dc3cb8669070a0c340da873b14b2227c0c187af8a022d723cbc6e30d532eb41c243bf868e0e16227887c809f09fc217804f077e1f7c3d788b3094e0e144448347061a18543bb87750efa19a4369865714b20a441ed830106062eb41bc818501fe040c12b8670870b013c1df88b3094e002421780050c6a232c37a883505d21aa43bb877b0cd21b2c38e80371132107c1c285db10ee0d5c2808b27106a1ebc40b827f07b60a4c55980a9055a2d6407c46a98012013c1df88b30dea20d417484a717491a1e1d783db0c890efe2178009000a18c431783bf0d0e1ddc3ba877d0cd2195c3548797156f0d1c3dec30d15e51e5e21786310c5e1dd43bb86690efa195c354877b0e3a1de451c86cb04fe21fc3cb87f7104a129c3de8aa510ce0ab415583db036200dc43d841f1566063c0e787c1124a16a2559c0d104fe0a4c52c80a901260c5c07a80b702aa19dc262847d0c991ef631882d70bb61ef443d841f0b42178c44185350f811ef62bc85e311051aa6369827f115e1f643d48885068e0c341bd837905222964181830107b6056c12b8095030a19c605b86710d5218fc58c81fc8d0f0efc00280090c5e18c413f842d0d0e0d1c18682630c2a0de425284a70dc620ac22286cb16360344156886c8d0f00140048631077e21fc41284a70c2a29d419f8688885b22bc4eb8884877f00140048631077e1df432b8bad13150efe3178631077e09fc30a8613129a129c25587d1100621fc457830d175a2d4c2c086e30cc219a434283af052202ac08243bf8c6206de1a3898a809f0024217827f000a11840db85e50d0e1ddc3ba87790ef61c5433486cb14721c7444486350dea20d4174804f10ee0ab406885db006e140407c83bf1179013e46586d30f5e205c230842f04fe2dcc21687bd006e226420f8ab30b42013c18b8b7e885b232c2bc842c9567107c262815513d91a1e3d788170fbe10bc13f86150c26253425284ab088a034437a8835163621dc1568b5516b623a436983db0dbe1a1c444863505d2232c2ed85810af2140446f88bd0d56063c50782930996252c0fe80950611262e22c887a8f7b097c2d4841f11310c5613f831516e906de0028009068e0d5c2f28889036e1bd441a8357156621da344c2d716111a0e21d843916f2032c1ce847700ba17ac20583de885b17ac46241b785a218c443b4009800a1a242f78639036e00221ffc55709c90026425831904fe10b400488a51316121c4d587630da2246418183010c260ffc30a442d90960c642f7827f0f7a22c45618b9b13560d5c3b488750cd20a44054842d16150ffe11b8b68836f06dc55b8689089a1a0c0048b9b16fa2272004c3ff16960022341c6890d06129c3de8b8f13e21e844018b7a8f7b10bc0048afd085e00243de4683885e18540048683171d25265a288a48d131a242538ba7119e179445846898d122bec5d38949119d2d0635481fc9293212c3bb8669000a2d043198887061a252452c88bb03062ec627f855f09cd2d06216883310961de451c87770de21b2c334827f000a18f44648037112e107c1c2887506ae0aac15680d1088a111c1e184110972051c07a80a90526060c0c781cf03a222ec2d583cd0a662d021c2c2cf01be2c241c280fa95b7120456d4baf9186131c45d43bf81520efa5d6c34717570c343744ba9882212e25d3c97f0d112bee34487770ca217942e888ce809f0f9c027441b883614e42d04adb81fe11b2344cafb0d12233c0028615068e221c31988c913c62b6a5d2c7d310ee1854559c33f161105360a680a68d132bec22b8615068e0cfc55941d783ae1eea0afc15f0cc21a225d1cb1b10d12e863f38b1b0fe52e7656987ba96f3047c05180ca95f72bec4c688ce96a709fc18686e906061b4c3704b27831e22f257dc4571132115c25385e5111d)))) (q (q (ReplayFast.packedGroup 6 0x110c0758b7102be1b8423c865884cb18d441e842f0e2902d65cd884304ca184c2bc80b484cb1e2c3f5831904fe1ddc3ba8669126e1b4c4d583290bea0c0c180820d08f2122429b85470cbe193433186910d0a1ac41328105000e02540c9829484cb01ac0fe843b02da2dda08bc009009a1efc3f5804f063200141ad835706b20d1c41d883d05a218d442483db103e2dcc2ed811713561da43b587630cd228e448c86110afe199c35b8501107e2114480841f0a8e064413285aa87b701340dbc459107d045e424834706b20d6c3df878b0fd61224245847f1086045c3ba8779126e28e42fa854f15ba2afc331857f0d7609942d441179092278c05ac5eb108d01360278319001209fc002804d016a2e6c08b8635036e0f6c24389ab0ed21d8c3b786cb0da2246432b83030c2a2534309813b094a109c21280870fee1c7c5d043db836e2e6c43e889d0e2a2bf430a8b87094a2d1a0dbc31904fe0ff45cd887d036e1c5430a411797360c6413f811707b6129425584a90862121c4d587690ec624dc36589190c26109c2128b551741109e01980350f760acc569442584fe1d8c3688301046e0c0c3b486690dde01b433088df0d621a142478427084a04140c28b6a8863045c1ed84a5173622745a38afd170d0f6e18c86150eea24dc4d585f5090e1d0c45185370bd6228208bcb9b063209fc08b861507fa06da1e8c95d135506de0db827f151a2e6c3ce87cd1705045e0db827f151a0c643bb87750cd224dc36986ef134a24041ed89ab0bea0c0c18088a3030a122429b866308621ac434540b5868e17041ab8635016a129408b845f168e2e845ce89ab0ed219a43b186d10ed61cd413f83190dde129c480829107b62c1c0c280af07a1117e2438b46822f0c6413f81b7022e1f341fec4870166097e4d581d792ba0a420dbc44f0ffd045e13f8a8d094e0c6408b89ab0ed21dac3b186690e6a1b44377890105220f6c0eb411784fe2a3430784a90912121c25e879d08be228a05ac357036e2ccc343876d0e3a045c3b189190c2209fc18c87690cd21bbc37586d106b20d6c3a6890105220f6c0c28697016a11fc1fe825e8d2f1f3422587ca822f1ffc2438b4a816b0c6413f866905221a5c24580b5022e228c446841f09891a5e308827f063219a4377835906b61a5c057844b0d5e2e7c5778b2b0c851abe2bf88948d2f0d641ad88a30afe1a5a343c319135617d424388a30a8e097e499889e836f0d5c18c827f036e1da4334874d052202cc4358217913e0b4449941b784fe2a341ac8319135617d4244848708fe1e743ff87cd114614dc2a78add0cc615fc35886110eee1dd433486d312022e345a9404d809e0c642f7800904fe0014217804d0c7606dc25284a70956097c3438afd155a1da43b186690da20a4410b83028d0f2ab413f8a8d094e0c643b4876f0cd2195c3778b710fee1f245c1425f868e2a943cc87f910fe2c6c221815f08f2125c4d587690cd21d34480888103062cba0dbc1b704be0d1c5528825062b0b5c08741b7836e097e30a8775126e2ab2087c5050bb50136004804f000a043c25584a70c6a0c6413f868704be1abc0268b8915fa1da43b186690d961b4414882ad0606025406b893d026d013625484ab094e129418c827f17422e7425d89ab0ed21d8c33486d112320c0c18086130b0215e403686610d621a1418a8105009a04440fe818505290c560038095062a07f2383c66905211abe25384a504fe1ea440788310d5e2c6c5c2891084bf12941ab860f16661abc5ce825f13561dac51c87070a8e176c384850110dd1c262ed844501be1f92383c4a50b42107c5d188268ddf008c012829484bf0d5c19f8b27097a122c24484a51742183c2548b9f15ba097c5a246af951620c2343c4ab094e18d418c827f151a0efc3438b890ed21d8c33486d1052224041ed8303060202ac0c281050d0a1abc48c86130b0215e40fe468784fe2a3418c84bb13561da43b587630cd228e439a86d1121e0a4448083db0156061434386ab88b21f2a343c60f06b212ac2538abf07a21a0e04385a888bf2e7c56e868704bf097c2a786c31472169a0ebc0ab030a0f420afc44508760284341410f809e002400287070dde240c585810f0eea24dc4998772821f0014004804f0dde18543e9833f03ae240c308857f0c2a0d641ad89e30fa600240278707000a1bbc5858377085e0c642e787670ed21d8c3b686690da21c7459f8b4b0cc22e7c38486ab08be043c0af4b4b811202142624b3f867e11fc4158b0910d91d9e4d583290ece122423f854f0f42200c56e4b0b96660ba41ab8b9b1055240e0028009009e1c1c3778635106222bc1748b9b067e0d5c58488728ddf18d41df89030ebe1bba57dc47f1355240e1bb831904fe2bec3e9845916091c1e00480050c6a013c18c89030e0e1ddc3ba8669126e26ac23c8b0b16962ab419f8357167d2afe0448abe96972ccc1ab8aac961709fc41882e9087602a414a818f126622e2383c6150fa60cfc59987070f762c243e347078fa62ccc30a833f0c2218d41bb85cf1616278c2bf8b3f0ed21d8c3b686690da21c7438387e716121fca383c35906b60cfc2178319173e199c35587071696122c22f810f809a09fc08b810f052a2d4e183818503f92d2e3338707085e057c5a2845f898a107c22f4b4588f2122421d8b270152) (q (ReplayFast.packedGroup 6 0xdec0aa80f502ba1bfa107c2630f2d015e18f828f041e0de2017c4871355008601089470f120374014802b01ea015c11b802e8dfb03d4017c715088900860098011001e00840078011002600bc4818237128e1e243d887b50f2a173414682eb001101663488192805f08dc02b8167128e1e243ca827d0f3200ac01480130022003c2f085e900b21c343cf8321090e24f401789a70f5a1da43b786690d96195c3d880f5051e0de417580d10dfa073c1544a498dc224dc4d34a3b8d3206e2513c1cf03770c841bc418b831606ea4f6c15501e926be1a089ae930f15e43094947927a29843cf8237036a1e6249ec2370f320d043ca48ff831e1c9a0ebc1d70be90ff62c1866686bf17341af82ad027e1852193c32707f91e0e2e6835f01aa0ab23bfc633130d08de11b80130022003c4a347018022003c0098020846f003c0088013046e113c010ca61004108de0078011002608dc3868631166108de49e87b50f2a0d5c14285cd0f061dfc0098011001e27b43808b9b063223fc4d5899d0ed21d8c33486cb12321b44535894d06060c0411b88df0d02289a515c5090bb5289e14882ad022204da4f6c02b00260044007802d13da0a8438582db08b61bfa1c0c2a107020a8a49ec0130022003c2f08a270e1617a402c893c944f18ac2f48059167a1e7a4f6c02b005a0b7415049db848609e21a2c3451621271e1ad8a8e93730df408c837892d70c3c1bc435d86ba08ec47c4947805e1c2a4a0c34d055500be017802b087a24f6226879e922317443854903889a1c2a47fc47914b6121c3cf47e589ea13e42c781ca8f63015c015802902851ea606e81668f3b1324265863e8ee7113c3cf476785d6176234ec02b00521a7238fc2630e3d050e07e80f90286059a35ac6b50ec51c560a381668e2306444ed470985c61c0e063829e866f0cd419b80608ddf068c27346e78642063c34b46bb898e15e426b86af93ce0c96392873e82b30c940ac837e8d2f1b1c33484d90b87170c147468b864e154c2fa468785960aea341c62b159519c605582830521198621d843d025a251a32ccabd11fd192600b80190071183e2c384f68b830edc51343d5874a0f522b4c18315bd153e211846c897f05b410481fc82df05bc0c944bd8dc22ada25dc5470b5512ae2a385a0891f1b6c3b74489873a0eea22fc18f1455109e4dc841d92ca278a1edc031006a1f540edc18f03b509a6044868284b30d642c0861283bf15a44a041879692063c40340ad83be076c1168268800b00140278865030e02b412c863510a60d1c20e84a5094e216421386a50ede24dc32b891307b5109e23c848710ae10ec222844302be03bc087441d8c6a214c1a383130c2a1dd43be89370cae1a94261837a84b3061c02788650fde1f0c3c7883910be107425284ab0952215420f845f04b2199c213893708b20f6e4b5882084b3160412c83da88bf12941ab885116361092213c419084e196c244854d0be5109e245831d0bed107600281870bde18ec027885f015a219442a841f083a18543bc8a39084e16842a3885b08b22084218c2e91265109e42f86150eea24dc42a857910ba116441082e90bb614042f58772883b013c432835710a20cfc0c380ad000a17bc31d8855083a109622c8820883b0b44584441986360ff62a785f4830f013c432800510c602b4318862f10be061c25385e510b10f6e51d8612830f214c1a386150ef228e441c826310aa107c2d48579030d0e660ae837c83a310e405ac39f07da0eea056cb01009f0014004804f109e2c4c46880ad117e1d7c3a688cd0d8a18d43b789ab14ce17ac55840ad9626234418c881d0f6a02b4362876f135617d423c84870a6622a444d843b08b210e441b80bd018a0ed41db870300c2066c1f140ad87b60c6413f829101522404427889b015a129426084bb08b210f44d58837074a1da458d84450d961bc4221887901a20f0c15781d1079902b64278b1311a2240418c827f052202a444d80370bde02b4445863b0a1611645c988371356176c3b4876f05ae1b2c32b887907320d0459440ad9626234418c827f052202a444d8635119a107c22c8b93106e26ac17480fd0eda055438e84c4809f002400288d3009e213c318888b0c5e2334131830d016a02b44278631111618bc4668263061a09fc1488a59015213041cc86e30d961bc41ed84a5109e10f41d28443088a226c1e180d1079a1f3c0e88b1b17210f8e28084e6815b02b41edc8a9047b112c44d40ad909e18c4445862f119a098c18680ad016b1afc370871f0e360dfc5918879106e055401b89ec815b213c318888b0c5e2334131830d10361f8c3d9827f052229640548185016a22d421d847907321b8436f86e70da61be438e823d02b603fc0568adb098a0c0c214841906860d14470423d861a29640c2827f052210bc40d87e30f660f6c11e4399903a1c6c1bf8b23106e05543d8423d861a29640c2827f0522098c37586b508da11ac0818399047a192420e83e30cee1c440ae80b687b710bc3f187b3085610a432486771136116405b43d5815210fa132c09301ad013e004804f11a1045e0c789c7052502d624a843a809f0024589404d818a10ea004c04d0ce201340278319001209fc00281171736210c05a88490c6a20f41328615094a111406883db103e2dcc41d82ad149223a425f83d487b7) (ReplayFast.packedGroup 6 0x2bf2067c6350bbd013e039807100de28543a5801310121ff420f804f08621fe2027c9f90e7e24dc471401380e201bc039804f103a28343f48a09075a1c34313862b10321fe40098a150e96033c3b48745141228343f4858985d628aa067c07300e201bc50687e91412004c50a874b009e2074386862b0b121fe2009ca09141a1fa400982e30bb62744504804f103a1c3431388191002121c1d680cf0e7e24dc2f940cf9412013c40e870d0c561fe4314881104c60eb45984013809e2074504870d0c4e206440084870c561fe41d68a0d0fd201c403780730e96033c00982eb0ed21d1637387ec8e1b01cc038806f0e1a1d2c3a28819075a28242518a0d0fd21e0456b8acb0fea10ec3fc827d015229823c0c74510322824039807100de1c343a583ad141a1fa440080cf090e0ba417587f90fda0c84009818f0d2e1da23a2c04f14a11c365048a0d12f21fa21d6c04f103a1c341d6808c8e1b2824027881d0c4e18a453888188bf7063c55d891b14b1162631386291032239440844cb831e1c320bec17d03511326063843e87c306f415d43ad809e20742a38589102108be1bd837f045e099a199c27d055d08ee1d6848711b9045e31385d481f7132c0b584d8811b178440c4081873a13f2027c3e1102a01cc038806f0e8a1d2c2e4860b009e27643fc83e1102a17244fd8753123203ec04687e90eaa1afc039807100de1d143a583af138e09fc0e688e90da61edc04081170fea0d5c3e988e7055a24a4253823b11be19ac3408699026e17ea08bc9d90ff20f8440a85c913f61d4c48c80fb138e01cc038806f0e8a1d2c13f808d0fd21d5435f872509a61edc047808b0102014c3c082cd066627242838183035a1ff44088293099205a412c80ab11c103ee047808b09521f4c30887f50afe0ccc2838810811b27ec3a988e90eaa1afc039807100de1d143a583e1102a17244ec87f9011a022c22684a3100227bc3fa827d01f60b9408b87ec81f7023c046808b01f603f40688afd144a0ab24fdc3e114d51d161f0881513b21fe43a28801011a022c22d89fc8e8b28141f0c9fb1002128c4ec87f909a6014402a87450876286c3188a971032292c039807100de1d2c02a84d309461d14046808b00a210ec21c80a901960e9407589ef14322bfc13e87ed031e0f8455d4a978ffa27ec4008a151421286e565895101951d1600e874493b3286c4ec4a4b8a8e20442828a4a940714f426389bf09b20c2c0c1829c93b31fd42e689d914062c2a2a5c54b0cb5280e4ec8b2f16021fb43fa85cd069a280440885e3152e14d440649d9965e1fd42e6857713b21ddc32885d1102a280c40885790bc62032598c9cb0ff927663fa8b2f0b9a2762597c3770c160244047881916622cbc2a3853d10222d144064b2f9662206458087ed0fea17341a68377165e20345a58811167e184c5a6c775126e2a3259fc60b0122023c2bb8b3e969715e454b4b2f80de01c403987f5165e206254bca9713cd2d162c38b3f8b662cf62da85050c712cc640c84d300a601542ba87f500de01c40398533165f2ca42f586dc965311fc59389750be52c9e2538970961720544bf8b0a9647144448e4b1188962002580cb0114112c2e3fa85cd14592c062698aff16021fa41758961019d2c062698aff089e200257fc4a300aa10e421d83bb073a111c5178a2a95fb02a414880c70fe12bbe50a87e895a70c8432cc27d0521033e046808b00a203f407d80a1019d096e12d8658956f14042eb4aad833a0a8a555c16d060d2a3618985f491af140c46b41e58586079415e4a8b8a7a1362538c547102129ae4f88814884f172421348dd8a8e2372533c41f075a168419284d68b13024404785330a7a1622530c32103ad296e063843a935b06fc0f749a1831e268439d493d85420a74094893c928f0a8414e84e709d204a41fc893d844e0182488c24f06ea01ec2ce44038852100a481c609087e138c15145c38d8e19a42e184da8463141c0e084f68267184c4a681330462237a47ec027004a1372478c27d0555196613088ec801f003c32c4337801e0cda324c00f0c91077e00781de8cc3003c33047b5801e2d323d8c00f15fd1eb60078b4e80ef003c03b4075801e01d201cc00f007100ee007803a807b003c01e479f801e29c22b7c00f0add156e007855a8eaf003c3ab4331801e0cc224cc00f09311e6600788fc80c3003c030479787f20eea3a8c00f0ea11e56091838e8f23049c0b247898b9609f447885d08ee70a7c15182e103511c0620f8a288d3b003c55545fb861200860b881b880270c842fd40118a221772007c0130022003c38089030e020084227878905ae1a721e8c3d112011c3635f89ac8dff141c4ad46cf81ce0b0a264c3a90992136a34ec69d004104d60e182be826704cc09a86148473098c19085a2846f0de40b9c5f5005b24dc3704029847200a2015c17302d60a3a014c22d06f100860108791005600b43ca80290b961eb40098011001e1bfa014c795050a08dc3cc8795068200843c882370f3200ac0098011001e00b401486cb0d9e1b8c3ae85d10e1900a60098011001e00a43718651122200843c8802b00260044007802d0dff0a8417186ff14c21dca38ac4830bed1c363d682a105460b8c18586e90dfd00a63ca82ad01a200843c882370f3200ac01480130022003c01682a30616))) (q (ReplayFast.packedGroup 6 0xe2228c45508a2209a367c36d0d9d29ee169803701e917262e48b1294e313f42c6858f002d29ae07383630585292e1e5836306c2292a529c1c3059a141c35d899694a30d8c02982c506c2192415f4a4b802e1c62522c2b909fa16342c78648947f039c2224a358b6e16bc110827694671a4432f4a2f896e039c2798448944b15bc2d94a1b8b1618b43124a19858e29ea2d1c2630b451c661e483cb002a00f2248c1c7002e166454c43fd88920f2c039432d83921ed4224432b86262dc43708937122d08ce3aa8209926e2a020b5c5990b361922099c16b0466082409943238e32131213cc23f04f1073e2c283fc80af0cb4195806080530c840148379051e015c0e7813383720c8c0c9411b86421b8c3b4877703760dec47189a7042204cc08d8490942b0de44a9828e94230b542ed4a0d88be246c3a64a098436080a503c36b140b072415d42238682088a0ffc1ff002d251e1e988ec8027004c4a3433780260cda0efc01303bd198600986608f6b004c3da47ad80261eb200bc013002d005600980148033004c00c479f80261e7a2b7c0130add156e009855a9327004c4c9475780261d5a198c0130661126600984988f33004c3cc404180260102021c013008523de00988f680c3004c03044938026125c249806093ff0494381400f818e003a4fec4c715151c862df87208ceb004c00c867493f7104420a89de93df004c3cf8572927b004c0d186ef09d20fe449e4419919a0d3444242238b9610642e8400f80261c0c150800f044604b419e42a5844e089415249d9922627460168a8c8d77004c15f84f90d7613da4e4ca7d0b4123864708b7093530284074497d849a072a339c01b120a0b2c050874887bb19cc33d401185ce18d400843a188160e841ee495981ca0b0a4a0c197049102960a480a4924b14dc42e49078a06001234ac4ff09ed0c8e34a868e84c30c8c130837888331d7432b875311d21d54369893706260a143528a8d083224a4181830107ce045429b865b005205c45a0407581c601d2470c02d0d4910162028b6e903b1dd447342b386ae0a14159481982ae2afa40acb4d1459204636384d6901b072427b48098df61dd430c48018822014a3feca8d0ff325d44f547f583920b4415d47b1898e2a423a5c28510a11ad635a85f2814b0294085471190a62144410870d86822dc2324c013002a192236ec0dd08891aee0a788f680a3093400980508be31d0c2f94245839a09122e0c5350d75002614680088ac3150438844df839a0012122c60b000908c614680048013182c00442018b9a2502048c5610b81023e26389a8811b163c118407f848a0802039c013002a006400b875080e3070c425406f817a029a029c01312b1014600b87b08027004c3fe404f86ae24a2009c013011a205422c8a188027023440a8053124a241c314881d0026202428584e7030601fc40c80510ff201c403780730b9a023c3bb8669009e1d2c1908a12809f013c046881500a624944838629103a173404784df0ee9013e02887f9011a20540298925120e18a440e85cd011e1df432b834d00fe206402785f1090e0dec400815d15dd023e046881500a624944838629103a023c04880131012142c2d9857700a228b43fc44df80fe20640288a450ff10236029892500262024048808f011a13fc2d9408d811a162c02944a388fe1a92046c05100fe20642e7804f00a618e4529407f80a21fe4009880900a628d440a807100de01cc2f085e5103a1b742e484a712f9015628686ee80a7115c40a801310121c3458883b500aa014c028807100de01cc251850109ce023431d85e30bca167425c84f702f61e0403f408d80261bcc404405580aa179c4064055902223840464053947e014c02a87f50ae617f400988090e1a137c2ea40518e1a004c404805300aa28fc02889250fea137c2b989b38c621752028ca3f00262024048808f00a2142c31a85b880a328fc4088051101a238440c863115962842470c537009d0146386805513660ee40098809147e140427388e10026202428084a300a201fc0ce843b0bb60ba406548e191c21c3402a89b30772128c03780730bd612e43c049b38026202438683b51621241e00988090122023c51948e1947e18ac47085d48fdb18ac4a8470d947e014c02a80131012238427289250fea15cc274807100e61c343f685e10b3a13dc0f185da8fdb014c02a80131012139449287f50ae613a40388073161a05ec27b81170b391c3602980550026202447084e5124a1fd42b988110a6613a40c18a31120e1fb43fc826313961d043518ab50e191fd600988090a6615743fa49ad81be0b2415f492580262024299855f0fe92386009880908ae140440a47f5809e20623f8c50b14d9013e02789fe8fd30c640eb47b786261c7a386c7e9077b0b8c2ed408b8a1e1d12027c0131012013c1da84a30871013e02783bd011601fc00988090a06128c50487810c361752045c0131012140c047808b032e26b21dec81d009e004c4048503011e022c5038815077a1fd438687d30eea24dc32087f1034626ca3c0c43b014211123a2c2eb0bb51c3625184a50876176c5178444809f013c50445df83622492027c7fd0fda013c50843ad8b9a0012027c4a300262024038806f00e628543a5804f1022142c06787f911c60c843b486690bb60b5c3fa843b04fa) (q (ReplayFast.packedGroup 6 0xe06454800910ad04b62f48449029e04b4488814b00a613f2096c5b5089104ae095812d05450dbe244802b16a617a4280836e829701ec0a5436f886e13842818b4d06de2b441c08004969b13842218445079613c40a780e500722d343244b5989fe12225a9c99500552c2e2478300920f0c6418988528e031a9444044898e02054c01583f7091212bc02984470c92093c24484fc8e0300ac1fb848908850f1e31d895486eb0b1414f414b80fa0dd208fc3f70775042e3188aca80df09cc08f402b8bd601ba014c02b005101de46188cf11921c04430406f80de14042f483c700de01dc568890680ef042c03780770bd20f1c0a583750496093c27084fd15220e0405d87b895ff232429b8ae095a305ac5b488d0878f01dc0a5810b15a20f1a530c59d00e529065b18864878f01dc0858361078d0e7e1f6839f077116d6072803908eb0e7422143c782962bfa19cc8d3119e21340b5824485e723440048860856b015c15140778bca01da040c86104fe0c0a03bc14b0bd20dcc0858241048e01bc2708081076a0edc03b843b0186030419c822900c102060378501078e17a4040810b02960dcc120824f00fa01bc58586390b6a0ad45b788ce856b052c1b9824b049e0dbc15a87b901be0afa15ac36f056a11d417982d309fa2a4405380a913f6230c44388611192298400249fb82d60012179c50305e50f1e2f4814b06e6092c1e345c1817e029a1e3c36f135a1ee2040c081029701ec52e8b52810317a4085837300fa297423b8a410101028e13f830d060502061b9824b049e020403b406f8bca052c5ac810b0bd217044fd83c706ea2ddc5ac83c716fe0dd41258911067e0e9421d80a3094a1e2428484fd167a1104548806f0f9e0e0c0028b838b76173426b886e96ff12941e383a5067e2c5c5b4833a967b296c21d89a901862a4422343c7878e2d6456844dd89ba224445b8ae111712b461b08a44878f0d845ac83c693f717042f4814b16b2042c4fd837500fa093c1208b77161616d431a8b5906ea092c127843b014613f41ce803d088201bc3dc49fb8b822d64085836113f6291625787190c92111a4fdcb5906c227ea1e3c4450886192407283c7007927ee38c8a45089117062f4814b16b2042c19f837306de093c1258b77167a18ec25283a515a210ec4aa8509015227ec45e88c51112234c42685c1119527ee4fd80050f4616ec2df8b7d16fe135c3f4885a96ff1c8c39489190ed6185c5ba857914d12df63f4885e95a30e942528ad10f4612941d284fd08760e7401e80a901860cec2df816b0fd2218259ecb590bd20dcc120824f00fa2c2c59e41e9910222fc41681e913d52d6603d8b5896ef052c03e807914ba2dae23b80a308752d6e16f829e96170fcc2104759835608a219dcb5b153a18543bb86510ba22c2a0a5c33b02961d6219dcb6b06762ddc23b4b7b917e22a4463889b11a62334263823a96ef054c25780190089047e31985b48147028c08f4aef84fe2bba5b5c24b049e2dac27e4b758f4617d25b9c5e50bd2234c4458aa3153a236c5464b6f889a229a54eca9d11a51d6602283c1003a1d6219ec05d00be0cf25b5c39d008927ee45f8865119a222c54e88db11c9042e4fd8b59002e091c029810b16cf13840c04b5982a6052c23b85eb14b9042e2f5810a969f098c44047018a6e19020f4caf71225042e4fd8a5d0bd2092c127807916b2007c00d833f074a0eec02e805f07e62d3c085818308ee17942528aaf088210ec0f485050a1206bc48280c70f9e1c043c4c7a316ce22f2380c38309ba22e443788b71122109e2bc870087071c8c39289190e7e18542e6886910e22b8443941e98bca060c125833f0706144c0ca81e9057e1e245b486150eee1dd4363893716d6233c45e88c5084e232a5b5c7a309ba17d418c885a8f131794468887911a6219418c87888707090412785070b6a06bc31c838316021ee25b4c16b0b9a21d25b3c8c50a6a232a5acc9fb16b12d7629b87fc96b71c8c39489190eb618542e888d096b3007c02283b909c20fb45a7cb4f16a7054c0a58476969f005c0298b4d848e06025a2c36d06d6005a08fc11f021527ee03d807d0bd20dd45a284e113bd057e0af844293bf01f403d801b0bd6071c0c089fb0406016c08584770816103c4ef4b4580f6007c00d83bb00ba0fb408584af08ed25b613f896c9683230445c88cb109214f42fdc3190bf52cfe442885f036a20c2598c057165f0b1414e4b2d803e006c23b810b00ba0ee2588c487113d2c2e46188bb0f62233a580c2db0e052b4646588d3119e231421388bc856717341594355892e10ea1a9c35306aa237a54bc0e3089128fe221844507960374324481990320df2357c50309ed188e07f8ad08c430f2c22145cb8496072a0b5c16b0b96115c434461f8b762cb22e4c45f0a6a1aba1fec02d0f7905ae2e48a3f08aa05ac1b5836d0c420ff424882b9152d05ae312816b058628bc1964455896e12d4311861f08aa01ca51fc5c90b9e187451f8b0103920b0c06f87b8947f172430d8a3e9603172430d849115ff1c64221445583920b0c22a8441155d2bf600a81c912b12bbe18c8641156b123c18142c181be0b3c160478d887a1e340654a978d9e11541b586210e3213f2530c5bf0a6e2982548c3c900792a2e29a8a6682d7039c0b544558d9e0b0c4ac816b15aa) (ReplayFast.packedGroup 6 0x158446d868a8913116c3f34475810a021c1be444d889a1ffa10cc3e709ad05f610c817c88a3063c4fe43c188a20e3e414845d11190e2652882bc867721cc41d8af310cd0b0e18985a2856b0c6413f830084f313744684179802a19d2022c44d02f100ae015847500890926443832110c1086e5528b5081e700dc07941a9883e2232094c457112503361c785d3071100ae239802a814b1b9c3b4402b808a179423a84b1056a129402285eb02520e7400f801d0056122410d8501074a0f042848b7b0676017c02e87890352092419e80a5019a0b0c00281c90b7613f42bb861716c609e439187290e5e1dac29382f516e909265bd833b0f121fd406680a505ba0c2c124433b8f120cec465424984922dd455087690d8e2e0a31bc2dd0539086e24484a5073a007c1d283b50a1210ec05484470f1201e410d80df039228143e784fd0d0e0b442bb82c30c22185c2df8b6f16c60e7c5be827909c31c9439f89ce84372cf4066c78904360332244c4af0966006220ec4150b390ece5af88a68677231444c88a70caa22f2161c7890eee1dd43638937058622f419d88b885870b0c4b7885c867722dc42d814911010b0e4b78abb108d0ad62828129808a04a423a427996ee1ec45b741298bca011401585e90bd60cec09483a5094a0e742898b17095e12cc00c81c109fa15dc20e87890b7605ac56888bb1432135c46d8076825317ac2f484a5073a13841da83b30a0609e458b8129095e12cc00c82b5119e230c4648b5d110d0ad658b82b50392260c27e42b5962e25fc0f4412984f22c5c1ce812884f305ac4a4412982522cc400241298c6e122416182b500b609e4094433b808a13fc1d285eb0bd22c5c252839d095e12cc00c858f09fa072419d441d874a260420e427993b609e427e4655898e15e453345fb90ae063c420441d918622ec4648535118622ec464841d12dd07a630a841913c607a226ec875069a221a20cc88312e221c21c1c871069a220a19cc411082a13f2160c1c5002d087e465857911a507a620c887282930c84544412d910214f44414073890e2282022c5e5025a17a4039802b074a01142828509016a0eec02e83f703d210ec2f587890292087c0668b53094a086e10d85cd170621dc08f8850843f0b4415e82bb038e2e3a0a4c43b0bd618ec0a480050b9a0b0410f883b10ee21bc4288a0d10e10b0656b80cb16f211dc25984af15f907a605a83bb00ba0fdc2828509074a10ec52d80c30bd61e245a984b3095e1a742528a61038a1a1c0748447078607a416e87cf06721ddc12486f11132232c42682c110690ce65548aa117061734395883b10d221cc32a82c1883e00fc1e642498eee1dd43bc86c7126e28e426e818314fe0a720f4c5eb0f12052416081e904910b065c18aa507050926465884d11122e1c5a588c483d31e2455081e90eee1df4363865712de1eb210fcb4110bd086e5508ba70eee1b1c4b7800910b505262f58b72819b22fc46988cd109e03344324045808a04b62808072819b151c2fd40a585460a7417180cc80e705240398495132901ce0a483f7014a138401584ff0a06265421b84930bd201cc468812d056a00145b487b9059e0b02096c8c911a2212c4678479110e0d1c10d812d07fa218210dc2a30542086c2f5870b049101ce2f480a50292265421b850307ee1384015816b00e60ad4002407382d6140c23c833909260a8c10f821b08e6111422184f109de0f2c12889650ea2038c039470b88e6111407282b703021c2a3fcc7f90d490b06160878517410ce62e88755126e0ce452ec9070bed277e2fb85f314d214dc35288848293179405284ff02911eb64628883122620ba1cfc34710f505262f585e9014a05241cf850317110e7e1dc805d15a22c5c161c2c3094a2a843bb87790ca228e42e888c3112e2bfc46742c3873e2d4a124cad11186212c46788d11192221c43a8579145a2bdc3db4149829217ac2f480a509c200ac16180e50072277c52e8a6104922e442208b6b16590b0e5d287ad05852ea6004885e974f002442e4925924a217a5d2c1c9058505262f5807b14ba12cc23b814908892e8e4d889aa9743071c01d4b9d858e0a723cac30105df04e408242118b5208442d041fd860e0c0c11a81fc81e70bbc079412982521e525cbc885068221ca5accb5910d52d3e5a7884497270a1443a4b9180e62abc3a84b8f814200e25acc34110f902962f285eb014923be2a38640823f236c32040a580562d6408f80a483cb067c14e40a5808a17a41d283bb014a2c5c21d84a500ba12cc25781e506772b4419d41e59432079457e88ee96b32d6428949658332060410d82a286770cec4b24b8582d626025bfc319060d1d2e13f874a92cb22ec46188cf10ea14f43e9896512dd0cee19d85d1170e1d543928b7e96b317a45ac802b17092e36419844f11492e16283804508e62e145c4cad10f72296c0024b8786ae21da5bfc35716fd2e1625784b315fa1a740e38a73088229c254ec8bf118e234c54e88db146d029605a83bb08ee01740524b7f90de21c455c896e96ef0d1c4404b6f868e22225b1c34711052d6605a83bb00ba0fdc5a9c477014b02942224b4d8e0217dc51b8a68961722244318bab106916d60a78648805717ac015448995a200121b7c907161626aa096c9ab10c100ae015847306de007c1ce8b590259))))) (q (q (q (ReplayFast.packedGroup 6 0x90c5e3414d81c6053422241e984fa0c3460340cb92e20d344db877681430284252844501a2032c52e84790876057c054825d03d209ee253886c84bb3014497825c81971da420c876e814309ec054843b08f229745fa876f0b9a195c601405d80ba007621d843d07ee0eec00e839d158a03a40a8844280bb126c2528443088a02843c680cb073a01741dd449b832e176c17380a90e9609ec445883710ca2d444698321164a2dc213dc74b04f61b8c0f4866910a22c54433427b9806173453a87770cd209745b78b0a84bb1d2c38883190521065e5ff85ff032d07a636f89190dc61b2c2e68a75035b097450e4197832e14243a28bff0c4e176c16a8043123a18c4408843908760e942f281ad09360e741e583bb00ba017c0658781094a12e403c827b03de06c42f181e9111622fc41b886510f2231c0ae89af0a961b8a0f4c74b03d21ddc3be86cb0cae300c2e68357055510663658657180907a60f484190b9a21cc4338579133d126e223844302a226a20d6c1e3035a2a541dd41ad80ba017c065801b0359065e2848bff09360edc1da8c090876302c0d0819700c20306060869c981717f42734c098f3e181c5ac449b8a122ffc21c879f0c0e126a603cb25135d301650e8c0390a2208c5d68866980311e421c41e583ca01825ffc5090ba926a64d480e90876007424e83ba9023144431785d48a97233429a84c7102115262a4854a97fb15bc0cd806097f727ec4684707831e151c34b440b8e8622cc23d88a687bf0c84383439988160f7a1a1c95b11ae0d8c47b425784ae0d0c1cc4bf985ba2af24ffc0c905c627fc07e4bf79456280e17582e705aa0b845014bf594ea25d452e4bf38642098c5248378944f0c841a689a702361dbc33486cb0cae0a3c513820097e31b2c08d4bef8c8221625f6c64110a11fa63f4886097d71ddc5f4c6510ba12f9e08281fc97cb1d542e84b078a061bba1c8c1a10f3102be1868b07015d05860b0839097c7229c43588a310822f8618987b7005a17e25efc50913c127760e389dd0ba60aea5eec34105512f6e45181a90f5914a632e85288ac7158c2d94bd989fe13d24b5c96b11bd2aae0828aaa97af21f442b8bab105120664dc881892d726e44b54bd583861aba5e9c34110e12f463cc81a100c12cf620d8b3c92d711d412d896b0c892f3e1878644979b0c944e54bcb88be22020d4c1a91145061e3f781870fd52d3e45c882d169e1c6c44042ef85de0c1a5e4c5c506052f1e4cd85b28e6309bc398419b8336139a5e2c87b10d21c7c41f4bc3939621525e0c8c3117614f446741c183821aba3acc02b0bca15b2102c2050eb12efe0c7830d04fe28525dec321170d048e0b38123024e10ea152ca5b018e0b8c15282e311aa00ac2ed4bbb8e961da43b786690cae1c44190828e877323ec58681a700be0ee2545c4c715152ee653e89f8976f08ec43749b78d9626da5dac999002d28865108610882b104420a84f48487090c11f84f697232e444514bb3912a15e44494ba5966e22fa5d0c40f00a623dc27b403d849e167201dc03b007a13e25c8c5791141103e27c805109e9102e207840b09e9104e27b841309f107ce02181f2971309f44d24b8784fa097a5c1c0b3052923b63d387d7101623b25bfc7a50faa201c4764b5581be0b5c5aa8b0896f314443a245b98b7216bc121827696ef14f442e464981ce19225bac5f70bea1c8c29e8b1096e724dc55a4b6396c622345b5c44f104d2d8e22584591051280e5a88a0311512d7e482805312892d764498459105d291625784b3002e29124bfc53513cd13b64bf885e893706842764499893612640ef8b598342139a5aac053057d15ce02e805b0ae52d2e02d81a50f312d0628782e112792cfe275802b09cd2cf620f825b0b512b261428ac88abb22fc2ae88c68bbb14442ee4b2d934a20b257fc5b707eb0fd42d84afd92ea1f4a579c30d04fe269439d881e815f196c31f80af052126062e6898086df0a341b74a458966291255dc59b101924b60b5892c956b17345aa4981869a26020f4c60b03d10dbe13f836e955305ac0044245851a091253dca7b01ed1fa613f87e880df159c0374aa584fe2dfa4f7c3fb13dd28762e68a1c8f6b07243da45d182d6174253fc2c5131129a6042808706fd0e7e04a81fc836b0e7c43d8855036a209a533c3f10ae129861a38964940720dc43281b5111527de2278830881310242dc49138d4a00b448942fb85f622a24edc19d0025177617585dc939308742dc46a78d4e1d1a4e2c8250682208a4c0c2851301175e16585d69387227c42b88a30ebe2102386c76f0cae1c324cac87d16b22dc24c1c28510ce2dc4411498182361b2c4e247078e0e046a4bfc85b0a6a21724b2cb3f1145246e57b8bac91b700ac21c47f5914e234c41a888910c62dbc0da47b1971e1d223d6c9c90be51dfe392893714051d463b485f48e5f007407443678e5e1cf20bcc36706d205e2395c28506262a341a08ab487cb21f442989f7104908661f28218833f067c5ce47018e021ca62f985f70a8e0c4c442472380e62312385cb4d162201cc29e8a8d138621f21c8c2e507211b9e48385f48d17036401c42a5854a124a092c123024a0a7a33ac8250d4a20d232ac099016d168e31986090726058c3ab456189b6246c50944dd867e0d1c1ab888710ea0cc4166877e8963) (q (ReplayFast.packedGroup 6 0x1da2192c32509b12c260c188fa95fb0b9c5154af386ae2e6a560cbab157b1ef440f41b5836a223255cc1970a1e1d145b1494787ae251a2e3c27f0b8d2a8e253889c9533223c211888c952f22ac211889e952b20ac227889c92a71cec4a98bac814f029c34e4a8396ca216a070c27f10c900e6070803894ff2ccc227886a94cf21c44418b2711590936126823f0b61297e1318bc292d7211c29e88448f5f1ebc27a49679472259a366c3410d9a1b2c51c86e3139626d429c896a94bb1bdc39b4a358a020ef24f0c2770b6502fe05f869c93a3155c57a4989908224e61078a1f145924c637b86d8924f10440a8801492231444508455d805a0dfa218c89b09a614542ea89110aba155c31d8431163d244648885e311a524462f784e703060f442f582988757190c1d586448f4b165454c441587961054221407b80f601f41b945978896225225bc4b700290596410845910a90496092816484a317ac1d0853083ff00540e281ff0b2e09423abc4471272110a2d1c4e709ca06941db80608b3b20dc2bc882e867300540e583388ae3105420743c1894e2bf21c6c8bf094e22aa0f3c8fd0f49049e2ca8597002903b61e081270bc603b2093c32f05b209d43198757124e049c2d140ed8bfa03b20a5ca9109fa24c402940ed85b20f0419785e10296070c4908a1914fe2e7407686bb03ce0e4a0a5c14b0a060b641e0832f13120a7405d8225032a1a742b88a6707f227420a5c14b065e0b6414e414b865e0b641c6814b071609ac0f0852f89ee104c2ce414b828a052c5d0438d87260e340f0891109ed0f061f8852f07822e32498c15314bd14be284893087e30b640f283f907e20fec51a852f065e0a740ca89e0926318c44984a258af22322297c1e507f20fec51a8a3105b228940df8195030207b4297856c83db141c13a81ec946b030c21f4a2583ca0fe41f889e193a21a720f2c2d9157a015c0f249d195220e8a4dec3eb0b0e16cc2accae509e90fae2c3805f0ab216cc1f5853100fe183a2c7c1c30a0e183a2c6c58f0b1a00524ddc2c9161108ce11985d0936f2fa43b440d9930a110c22280d901ba2ed454849af882a24e24d4c45710f501562af805491ef05ec0e546b588461ad2007ca5b11aa0fdc00748d797aa00ec0e188d711ee053c15f4333806600d419987c6933b14240044995883e11fc3d6436d86da00522fdc28d061a0a3c4ca8af30bf52656596889e93270b7448f499187f210e24c7c5471501006644885351125005e541889e802b005400b80190d39260e1a6827d07bd25f621e83f7087525c631a85d4928322a424388d287eb037406c8bb5007105360a682430b1e0fd249cc44102a2103a470c415081e054422348298b9a00220dac1b5113504fe08782cb027d1ea617189ff018e19d407c80fd0c621ea2408c50914211f964e88ac08f8b24d43d7c97d09f100ee46b83c90386140c2098bd512b200ec53989410c911e5e16a8a9a8f0324e42e847738c6a2b2a3a8c8030bd2206a34bc43b087a0edc250415b82b6044c1bf467593fe0a9446a8a5b07ee1282317c6970ea10ee649a83c90a021ebc0bd81e30771180e51a8aff0842017c13b40b5816a180c53187c48c0702d408782e30a0a29b441b40b5821e0b2c17185051212180c31780b500a2141448485eb169918be305821b0ede24dc32b89830c5e2ad4411462f8c16086c5b88ab510cd180e08782cb0a0a242417180b50c0619d4412460388b2244c43d456783f20c0214dc311179d02d6282896901690a6655888d2816b141448e850514da11e414d8299021e0b8c05a8ae887e7246459340b588f20a6c23f850512120a640288991087610e406180c9074a1a744cc8797016a0eec4c2805f07e62ed413b85b30aee161c2b3886d1156152c553896f0d8e22d420c85cd1375159e2598b528acb1ddc3658a1c87670e743f2429980a2141448489bd0c5e0ecc19a82990c060cdc2dc83f3087d0ece31786090ace1d5c2b280c9087e1dcc00f83ba853704fc2f485e1081504fe5008505077a04fc1d982fb0a0a0ef4484829b070b0e14412429b881614141de829b0ceb208c41585cd0937129c3fc429b8816244a09fc505121201441de87810bd604fc3b48675169a204209fc3b3093620a43658b3904360c4c352829b122626743b185cd050a28743dd87e712321b443fc813f129a2d0a414c87d1052244c45447818a0a242402883bd11c2121c3c0887d0dc20c4c49b892f8bd62dd2470c505077a0eca408c44f114d1e062438995105117e6433831310ed175e55c88768b832a8c469454b915622cc29e88ac883321b41a6887e80a3255c028819d15be14143cc812b0b5a1ebc064843a80a3014420c83c9126910662a580510b5a10622a5c0510a0a175c4f08990829b090c4c740e380fa09da028c505007626140a680e3002a01441218bc70abe15bc2ab8aff0c52141405f83bd0bda0d545b144f3862617e224dc88b106e2d4447042b38b9a29dc3bb86cb05650a6e433887910ee244c41140e38a0a26145a08b4b121201e407182770536126c4cd8a24829b141401d84f709f2163c38c80e3093615bc0a6449b820e17020a6c505029a043a14dc0e309e6072c14d8a9688331414272858f0b1a1bbc1ce801909f2072c4c980e70537054c4a2414d95be26140ce829b0076053400a858f04bb) (ReplayFast.packedGroup 6 0xb4423c847f0dde21640af84af148a0d8c502448f8c161102227c48f13550c563b28315021e12dc22745458e4a24dc26b85f309fb0e9460044b7821e219c18a88230f8e1e4c3f9887110de167c05781cd05c22144190815d0962238c3b4876f0d8e19a432b8671045e1ae41d783aa862b0c544378871098e03ac057810f05d20bac1718867107626843a744b5912220fc43d80a510a90ee634586fc871b0d4454741b585921c0a0c2c64f0bed04b625a84b6815f17bc0da8bc1030a175c3d180af0b820e3431a812d0772152c23f8b270eea24dc4d380b50c250ee63d185ef036a2f04282838d0c6a06141dc85db00ba113e05a82ec877317bc0da8bc10f4602bc2e081850bae173428285890bb60b8c002438d8bde1e8c0da8957178102be3d185ef036a2f0428285e90c52152c057861312ee0ee43d185ef036a2f0428281850bae02bc30989090f0a04b215cc2b909f906162f78185178206d622b86ba830b1e8c38a8613015f1e8c28280af025a25c43d140af8bde06d44b5831904fe1e8c227854b08fe245c33987690ec6009410a818f030a19a437588b70faa201c2a188190bba1c242a280af07b211ac536838c8bbb20643d18a6d0bb9206628287a2889f06d414687a30bde17a42e080050b9a175c22785050bb9113e384844f065a0ee22eec5ef0b8206d414680050b9a175c18c827f0bb60b5c1dc8bad12261b8c23c8a0a836b1e8c2f78511103217042ee854b036a284405048198bde17a42a585dd8d76177422c83b88bbb1e8c2f7832d0bba175c314869d0b811c56165810e8a8b1e8c2de8a970bd204fc0da800486d30da450d42d385a615121fac3c907960fd22a2c0df026914f62a2853d16fd1c26450853d113d1aee449853d11210d8e1b0836300291a6e31a8ad88c272ddc42d43b9905e14f441643878d760aea1aec16b06b9059e190871481f30ee452140db8596162456b80c70e1200dc07c89ff1446036c1c38166834f05ec0d340a194022de459180110141029605288e289b316041a786128687140c1a1899683731a6c0dc43ab9296136426b81890755191e13189b513722064333854913f1159e06281df09ca0edc1da82b3856601820a0c4e70b460694064843b093e124c2f6408182760504040448f891e0ad21a9c2850c8e190c33583530acd0ace0cd80bc807300e4074c0e9014d04460118110815f09fc05742a7854e0aca4aec5cd13050ece00f83b292b3173456444dd9402137234ec5cd15e5041e13f8bdc8187030c34e40e9820e1a72072c0e50d3902e605c869c817b02f434e40bb81761a7200dc01b01d123ae4188abd104922e60298830909320ec4e688688feb29f44e547c58c56242a3d4c9cf13ce21ea3c8c0c501e91e365f1887c8f0b0d041954729919620c44428b97065622ba390c19d03011c46253882a8ddf19044e08856837728ac0dd86f28213042434e46c593b602fc14f443188622192076c50301da1bba1aac0c506a91b0601b86978f5225e22d0cbf111e10e5613e85a0822311b42358111072a23aa2d0c18f0b41014e02985e9115e1a5c28085091172212401b86c111961b14315888508fe1ca43b486690b2e1cec45187a910bd1b1636088cb0d2e142442485011172014c4bc85e710be2304228c18f08a21cb436289008d831784029469780a6045c2ea8745077a217c196887304fa232c02985e9115e18ac442847f064219cc0c18b87015221240c788b907ca139c47d86970bce15ca029c05312f2258401b87a916a519ce4b1828e80a7233402985891751168608d83210d8113e64d38ab3130511060298ba887cb007c1e487c480a705ac46488cd0b9a21cc029832d85ae2c6c46c832d02971e140a5432d91b20f2c58d815316a9091e525836309f215c415c832c839313c4343405380a627dc4514053919a014c2e6887316361c42029c8cd0b9a21cc44a8053079623642d04053919a1c84339816b1192140428485cd10e6014c0a5844701ce05ac46488cd0b7e1c8428088b90a1221242e688730ce6014c00a81c90d0e217c0c7814b11b216ec3c683a509b61cb43628293015210ec23984b882972a442208a7280a7054c0298015049e091c27e814b079211045af818116aa0f943c6467382d6232428088b90a1221242e688730b7e16ec072844709e219cc4ac82bf10be292c16b818f141e221441886e117591c8646685cd10e605ac46485db05ae1c4644a85a188b220c21f2c3bb00be06ba1c9c47f07170c844d3895d0e410bee2f5805c85ab065c1294143818e050a129c5d50bb606ee173863a80bb06d451582d512c2162428485e900b906d62c481b5002217a44b088110436179417d82530fea1c2c3b786570e2206ec1c242fb80860bec2f4896110221d2c28485e503de060c3fa870b0ed22eec33483e485f717a44b0881104361d2c2f281b105f61fd438587690ede1b2c32b8c030b9a0aaa0dacafd12c217943c485e907160bec3fa870b0ed628e40da841f0b422e44227859c8717221453088cc828b0e4c1c581450f212d96526820e96a7165c4514b518896224a5a6c3c909e9032e2e680ca9687098c29a8bcd08bd27b605489ec9673112c4474b33889621a2596c5bb0b9a21a44398bb710ed2c960c7830d04362852513c27d0b9a289a58ac27d069a2852585c5cd13391c1e47283210e0e))) (q (ReplayFast.packedGroup 6 0x174466823d01de234c46385370b12213c49982e905c6222c11c886481df22a444d80fd119a03bc44d8501117e142401b884f118e222c5a1886502861f3a077c5e5118e01744d982d501de1a243e740ef919a175407783bd0f9d03be2ed884f1116219417685c9117e00dc1f2841501ea1a2c077843b0c0e066c3cf40f5888a12e40a3856701e901ce274817b16190176098805d00e606de17485da80e7017409880730baa18ac3e7413180ba176c0db813116c506de02e85d50582175c02e8577169a13dc0d88131077e0e0c2bd857d01a20adc0f18b8f037e0d4c4c581b70fba0aa61a0828505521b2c3718a5686a71f9c41287870f76209c411881f138a0a1413186cd0551078e160805d0aee2d3427b83530bd204c41c183bf087610f423c83f709420eec2b984e703c60dbc41a88251046207c29b8be086df262c37a8537062613cc3b7865708b22f121a9c05d022e0b0603987cf02630e0c02e8577169a0efc039832d05d60b8c09885e5022e1754432888b1136213c5a188bf126a13dc1e582c100f223dc60542c18972005412dc445038a1a2a098c2e305d601cc09888650b8218ec37941318aee0bac171838300ba2d341df85e90262222441e853704b612d2098c57705d60b8c1c1805d169a0efc098889910c621345a188bd04b724d427b83cb0bba0374160868a82630e0c1df85370bd20b8c175832d0af6241c22983790f161fac3df8843107e20ec41c847f083e05241b78aef030a1f943b587630a4607ec098810301fe096c3688353074e0fa21bcc53704c60ff41bc8a4d14bd114e1a0883b17da13044344383877e01cc02e88c7110617a45ae832d05d60b8c423885d022e23145538bd317e50c7e4d38149154d01ce03983be82b3246c4eb40738c16017403981590bb6175416bc2e90c750a4e34f89e884770b742ed421f8c761752039c07302b3182c11d859c80e7179410f860b00ba129c0398b350afe16042bc85770bb6162416b82e3108e21c4520831f04fa2cdc5b089f480e726cc02ec073052615e402e807302b22cd448688710b9a1bba0acc07308a601cc0ac85cd10e20cb45ae415980e614241bb8159006e2d740a18ba6863f063c131880b0f4e1f5c1bb8a6710e20e0c3bc877d162a28e432b831f0c8d1bbe2848993174d114e5d9857908b222e2149c073117208ee22c8bb2843f22bc2bc88ac82b301cc5c8821f02b2224c229882e82b301cc5c8857902b1087e03980530af22d420acc05313ed01ce03985e100b905561868a1480e7231c4668501174a226c284805d089622a444d884f00e621945a1888b01fb042c58f4073913600dc34b8b1e80bb140407e805d0e0603f42f48501174a231428488930ada00ac3c4815508f210e40394155918217a40aa84590b39055622588a10be61da436385e9118e211c152885d0c3e2e9a07ec5010f1214240ac821f118a1bbc417868305d222dc4568847112600dc4638aa7160617cc25387690ec61db433489190e3a112c26288a102aa0cb434b80fd10ba02a4149421f82b208ec44c821f0d062b3211dc1590a1208ec38a883f0d061c2238ac159047618ac2808715098e2c84448471582b208ec2808715112a223c448898f0ed21b1c22f87ed10a91c560ac823b0a02116445c87150e361a0c416471b88fe1c9c0c786830fda208238ac683105508ee11d87038af20efa11dc501174a131c28488cd109e226c5588b7b153a1c9c1d2818f1482235458f41598a021e2428481591182231445b8893108e22b4381888282b314043c48509077e056425a884d108620fc422883d107211fc54084c7047623743b58841074a28e422c881f065a10f442480a9177912d638a87430e3612d423f88ab168621623a1c87f08fe222238ac7151102222442984c711fd1c5613187150e3722f444c8b4310c51c5625a87f5142d056628085090afa00dc0ac884d107e2114263823b1082050c384c459103d05663c4803702b2226422588a702862ba20acc03702b21d0c23f8143031b223c0adc4591055056601b815910f6112c43e814308b220920acc26302b61c2422c87cb111e1e6c448898f0ed21dac3b786c71472195c4fe89f914ae1c6c0ac8183031a0c2c55f89d306962122384c82d1056209c381c98f0983107c5dc415b84c600dc0a185f10ed21dac3b1876f0d8e28e4375865703ce272c4478891153227f40c6826313961f2c4fc84c1065a11b442489b502b62afa0a1c2e313fe050a02ec05d0bca15b401584390e0501762f488cd11362e9446384c700ba213c2f288d308f21c0c393818f14820a9458f47038bd217945bd43e58a020f9237ec31917110b3e28084e482970b3c46c8b1b08220d8c0a543bf877e22e2377c4591125198615081a50cc20a7a1cfc0b7000e0e7a373c5cd10ce0cb435dc98b1049194658684e909ca05ec2d68a428c9f1afc48044eb8f3e0cd43cf81a505461e7c0d2849f03be10dc2754613907621a410788668bbb1bcc2ebc61b088907be28080910f222ff405e41a1834207ba2e0c8d3111622fc4668707109d0a4e0c782930b7e09f454f402d805a1eda2dac4850cbd152e12785b4896f151c54643fd87fa05220afc60b10b6217c2a384b70a96057c1d68bec8a97182c4fd8860896f1da43288b810c1612dc1d68850896f0cb40b2415f865a216c2a386e70ec2) (q (ReplayFast.packedGroup 6 0x4468816b0c9e00940f186d3126e0c6413f89170c8217dc10a83e70c9a0d4c34286fb00b2000c003816d05dd002635f8937174500060008aa90011000649b83190bee1afc0e689b1001205ac49b80010c820c642fb83e70c9e085401281e30da609fc32683530d0a1bec02c835b068e1f240b78003000e2aaa02cc937063217dc32786d3056a25b40b684650005002649b820d0002190418c85f707ce193c10a802500b2078c369827f110e0d1c15a896d02da04543318739001201a437d8465048a000a034c069041a0164464893706de1904299864f0bde2b442c6823510962f542c78bc080d3193c49b820d0002190418c85f707ce1b4c4438347042a078c012896d022a193434286bf025e01a44198671020a1184561406980b2193c49b820d0002190418c85f707ce1b4c4438347042a078c012896d022a193434288c90fb614cc5618461026e260411a887505a6212a004c21509aa14742aa40018c9e009449b8641063217dc1f3821503c601dc00080090c9a19dc299820d00b22324075818306de1afc13f823510960d4c0f682910df610cc32a40098d7e26c2000c6bf126e0c642fb89b1126e190418c85f707ce193c10a816b004a078c369827f0c9a197c33186850d221ac400481cd06a61bec000816f0006001c0b68301060e0d6c08240038c9e24dc3208215063217dc1f381e3004a198c358865f0d22193434286d304fe064c4df81fd013e041403581390715000600080690006064c48b89bf17cd01de02c820d00ee232422d883080ef24dc32085330c9e060c56f8077126e0c642fb8081090e0e3a040c9370c8202bc28a8077063217dc1f3864f042a00940f186d30d7e09fc21782911362193433186770d62116c1cf4077926e083432083190bee0f9c3278533004a060c1b781e304fe2b0c2308077065208d4425835304ea07b437d808110ea0b340f940818c9e009449b8641063217dc1f3821503c61934342820d0da60a3453c809f020a04dc040823e83db2b4416681c303d908d60c1818f15be22ea0b7c64f126e190410a83190bee0f9c01281e306f216d203bc0770a0e212a03bc18f09fe22ea02cc6bf0632296402c8461126e0c6410685f700ee05ac561407780b21b4c49b831906de2a2419385f70c820f9c0f18485004a198c358823508ca1a4c13f828d0df6137c0b74059926e08341b785ef0b3e0a3403b84df0c9e0a342f78937041a167c3208547063217dc03b832715121b4c02c407782d622c42f5807680b30e0c08a8aa5046a05b402c86ac8707009449b86410a8e0c642fb83e7064e2a240f186d304fe193433183530d0a1a4c35886fb032608d404f816d0f290de649b83190bee121432083e703c61b4c13f837907050e2e25f82b4846b0c6413f8303154a08d425f438386a61bea1b7c5e9126e0c642fb836f041a2c74561437988ca100c0b68aa486df24dc57d4353842a28cc0b7427785ce2a6a106c20d0d7e24dc5cc423f8aca1f4a106c937005e083449b83190bde08fc269892e847f24dc18c86410a661afc44f850115cd083649b85ef081626aa0a4c6d3126e238c1a389a70a660ad40fa8149041a134c05783770bde14142c3860f04aa17ac128805f07d608fc13b858f0142102a106c1490b3e24dc4d386d3068e25b408a88e307ce14cc13f820d03c61afc48789010cc6060c39c85550a2a2bd40574149926e269c369834712da045447183e7056a09fc10681e30d7e0c641488023012a198c32d86930d6219fc1a9836f11ca29640b6814903250dbe45189a5117105264d38115068e0a340e6848f02921ef425f86df00d6160448c810508c6267a1a9c6bf126e0c6413f89a708f2279215bc319122e2a2440185eb1015078e35f831904fe2a140f187ff126e2e520f1c937005d05be26a816e8377142416a40b3816617a417d80ee816717a405981e30f2e03ba070c9b70be502ce2f4887901662c5c2f4888b01de143c24c88d3056e2194190827d08f206ec1a9836f0ce603840c188fb0b5a13a41ce84f486df124c24b839086a717a4077850f0ba906ee2f480ef0a1e12640dd42b78bd203bc287849917be014431d40b38bd202cc0f18b4101dd078e2f48b16816717a40f180b309262c5c077850f05ce010c39840b38bd2219443c827d03c620dc23c88a9016617942f482b683c717a41a985e90b122c5a070c5e911522cfc0c1886501c20c640f187690cd22e0c2c4883686a703bc5fd42c189d613220efc609120603240ef423d853217dc46942399086091442c40e98e0225d453a407580ea03a20f7c4cb0d4103f63b486c70c3d03c6063866081df1f3c19680370f9e08f445480f111a6213c085888b1402233413180ef0d2e219443c827d164a03f2078c0370f9e08f4454869710ca213c078888b05d21dcc49988cd0ebe22fa078c0370f9e08f4454869710ca21e413e884f064200142dd80f1117e063c1c584fd0ac103c61bb821b0bde24cc28086f307ca18ec20a875707ea08e423c843b01e207ba11cc321047227b40c242b791a608e618c825e83c726ac432413185ba18ea07ec8bf0a0210c207ac199030103be07788c7119a234c29b80f50ed628e402e889b139e2332077c23d01dd03d63e788c7119a08f407788d30a6e22a402e8589109e226c4e787410d8e03d445f8a3708be11e452d886481eb) (ReplayFast.packedGroup 6 0x1efc03987d10f961f7c28480670faa151c2cf899500ba179c12940738bd22bf431d40698fbe073403487c90c561f8c3e580370d561eec03987d10bd6019c3ea85470b3e1f5c02e8ae1098e2a2c39f85450f9901ce03387d50a8e2a0422587690f9a1a8c34b83db0f8501a603387d50fbe151c2cf803500620ddc31d85e90fa22a043b486a313d1019e033832d0109019e37980730fbe019c3e887c70066189c31887e30f9201a425380cb0f8501ce03387d10f8e24cc03987c301021f8c2e683330d9224dc35f80830f920ba4042c6ab0f75020e4d3816715a611e44a140818a0229b403387d10fb2179c3eb805d0f9601de29b899480e724cc01a803300a20b8c16e82e10fb21eec3e482a90f7d01a649982e10f7e01443ec82dd0f9200d401880330b9a0d3414982b080cf1f1c4998035006617a43f1806905ba019c15340698bca1f7c3e385e90fc617343e18333041a1b22033c05100cb17ac02e4063915e2804458405995fe101c2db404b931e2242020c12d147d004e268881300261fac0208afd0fed01060258059102e004c3f584d1102614240428811123a1fcc3f7827d069a010419086e3030a19a423c848713ca1ffa02cc0130fd613444098a2b00261fac268881305d6065c5b1404b80261fac26888130a12206c0258117102d012e02587f70ea211fc02c84d11026004c3f582e10fde2924020405989a2204c0098a2b0fd5012e40d84d11026004c49f87ea80930b1c46b4047865e2cba020c32114d1004e00980691025004e02c80490096018c0328067008e01045bf801303060124033804b00ca011c03188ed010e02245a486a10d461c943a089fd102e2804407805d0a6a1692020c01303060164034881300e6203c02e8041169101ce03488130026060c02887ef00e61fc440d8087010607540d88a430aee01443f78a01102e1d943fb832114d21b8c37086df0cd224dc48c828f134e16fc54940739402205c10686a080d303bc00940418d4e09a2009c66d0082205c500880f00b2004c3f7804900ce012c032804700c623b403b87410d8e117c403850109ce14042fe85d48083016400987ef0092019c0258065008e018c476804100d21fdc3b28059010e0224407805d025e169a034c32102e629a2020c06700ca018c02580470a660f8c29e401380b201a4409801305420a8c16e830b0fee29a403986e5102e28e405a8077101d004e0348813039a004c0208073013e1fea039c069102601645008081101e1fdc03b87470cae11d403980b281030cbc31b40778b3e0174134401380b201a4409804900ce012c032804700c623b4043808905c6031c08787fb0ffe203c02e85a90e821b1c04788070a02004a039c30b065e29a43fb406980d20164039881705460c2c19780810fed01ce024806700960194023806311da17443aa893705460c2c4df85f51512201c2998adf101d01ae05780e080b30164039806b047619b2035c05900ee204c0358807022a203c2ab8adf01df060c0774115810e022407785d103061d6c4b384e680d701dc40985e3102e021c04485d10eb628e403584bb101d01ae04380771026020c02c806a80ef178c40b8073016a203c3fb8077062629a2039c5e3102e021c033806500c6012c023808900920454407807316fe151c2d585e3102e1fbc097c1e30e7d01ce08a880f00e61fbc2f1881700b2021c04484e70a66000439f85aa822b01cc08a8aeb100d04563f785e3102e04540d8812f03c61a82097c18f010e020c0ec411580b2183a039c7ef00b20734033806500c6012c023804903061c5c0398b7f035606bc0bd805f044a0454407858704a213ea08ac5e3102e016404380890a8e03bc0978812820b155c08283fe80e7073438b87ef00b2045403983ff101d01ce3f781cd0e2e04540c185e3102e0164043808901de204c16780730a6604be27b85770b4e083439f41158306138c2f1881700b2041440789010cd21da415b41058b0e17ac29883ed07420952077c5d1122a2d2203bc059010e020c37186e50d4628e403b40b3868202ca03bc2690bbe0772035c5d10eb6194c0ee81b10c1d01660e6806b10261fec01b805900ee027a059c9d30fe5027e22584590ffe19d43f340779326112c22c87ff02861f9a02cc1cd0092012c031806500ce011c02c8b7f0fde061c35086bf0e9a178c40b406b80b2073404380830ba21d6c329818703ba01ac0d887f30ff611744d687e680d701640e681871692060c03582a3061601da040c5d1129e29a203bc16b0bce17ac2f1881b050a200c40b835713e212343c0406b80b207340c38069889a031c24440598ff6140422b8812804b000c58b400980022f92001c0ef000606ec5fb80ee8007000c07785111406176a001c0ef0b1203bc4b080ef0022222c41b815d10ca0024059843b0152000a004c0ef106e244443c827d1402234c008888b0642057400488c70b3e07343d987e3103622d414c8059004a08f40c2867301621db43b783490696195c1bf8213087a099c4a383a50d6e1ae43338645082e150c337400981de00444458a0111a617ac14c8069106e00240ae886512220c8410d818480d31624077405981520096500829901de004444588d3001221944888bbd10f1002659180ee800703bc48881e910f10006106828d06de0004468816b000a00240e6836f041a)))) (q (q (ReplayFast.packedGroup 6 0x12c30a844b06ae21a2025c775126e165c225804a805f000c2178239005e04fc2f5805d11ce2cca017c237085e146c00185ef04a22cb44ce8b33005e1da433486fd036e1aca128c00300221a6c00285cd14fd08e62438775126e17ac0404237890e08dc49b844b0436000c4348285156908de21785f7120e04fc38041e390a2269c43341db863a04da0e2c42f16c506360c6842c824b142412940cd85a209440738125038a110c0668361057229442ca841c819b039c0e2844317f20b442ed890b140a277400a80e5081a0ec4598805700c2087406641c594961ed4343418d831a2ba200dc443088e054400d418d8b120cb443b86c1031906e62ed82d70de506360c683ad11a5006e00d872f0f6106365318899159a06343418888831b232c1bb8899085a16240c6884d006e22f40a188631686179c462418d8a0210543ab83c915d21774020868b038a166c5214113822606e202cc2750a0e016427a415b8f52273c41f411f95a20f2446c406380c6047c2f088b2823f018c2f3815b115e076c455854704ce210c02e811f058621fa08fc063023e1fb442c411f82b622b445781db1156151c1338843023e117a0adc15b10b2099c4218a011166018c0ed88ab0bce1144456415b940202d445940db8a8e098c11b40638006099c42181db1156173c06d80631166078c42c818d10fe056c4a9829a83c7173c06d8063116602d4457418d81b61d94457415b90fe076c455826710861e8443684190b9a078a06dc1db1156036c45985470006099c421815b10b208e407e8bee82b7223c13380371672227434b815a81b7167c06d86310bc622b402e895104ce210c0ed88ab10b209a444740db854221b40018af904ce210c43f826303b622ac06d8bbf10b1036e59c889d01b60632150c2670006210c43f85cd069a2ce444e82a114ae20ac360823885431b8c36f86cb1232095214dc32d105509de2f3805c84cf16240c6423d95c6287c12c41db8a021bcc0ed887f0c56000c13b85db05ba0b4413341db911e076c42c829b047a056a14dc44b1139076e37981db000618a4457829b1056022c4218263054221b431388b3054e0d045f942a78642130c2ae85e7063d0a86196818c853711644474293836215dc34a41dd8b9a07720edc1db0526182c1bb86f30c7601442ab85ec80a3014456f8717020a17b20edc50f0e8a2a542878a11052622cc0ed896110b1076e43685cd06ee10643d0827d16e6076a149c37715f228042e780631572210c44782930533178c02e4293841e24e439e87470b9a246432b886d133e295c196871084d314d4270845e84cf21b42e68238820b13fc082406f95ca13bc03740338abe00ca0fbc1f903ee00c2098c93302621bca12ac1ad0fa509462228905128a111c0a98800847b0b8c078423b80fa16444f04235912222045b2871e844b17540cb85db0c620bb2111c1fb030d08861a38bad11d5031e06382df03460a82071c5b90812038c2104201964e27cc10041a18442068202dc05b0ac608743cc42158b161a52109c0c705921982108c36b06d908362758a5a835f26142c6880d002904e602e8a251185046631683650c49038601c87b4802708342f088d1131a22c43d586d30df219742938af10a5a225c29d83d907ae038409c82890ef21dec51c871d0026120423381370611004e20f8459098a046408080ff035e004a08cc3070612046409b420d8bc223444c685bb099a133c4f187750df2038444b41398cba1be430886170b7616f41ad83590a5a2b6c01840e19162107c09c88cf0bc2234410680e1083614e41e985290e7d083629d82110e7e1cf432e89190a4e16ec30841398a6e2b0c3d640e18f561784468818704160f5c070848115b616f42e2842b13c60c8c0778775023204e45c540e1810e04dc070861705161dd43698308841711c423781490902026a0fec0e1010d07ce04e80868027004c5634031802600c44a341ef802600c41d541118062004c08841e3802600c41ca41dd8062004c2d041db8062004c27c41d980260a6a0eac0130a91062e00980310315073e018801312b906ee018801307bd06be01880131679061e01880130c45046e0098031023505ce018879c82df00c400981ce82cf004c11141498062100a09cc03100262e7a09bc01300622b72097c031157d045601880130cf9044e018864a801b00c400640ef8062190a070c0310c7d02ce018801311bd027e01880130cd5027600980310ccd026e009865e8113004c32240878026196a042c0310026268a041c0130062215444c879b107e21ec5138868810302bc2f94073968a0aea036c86b15461f4a034c01300621b4c0b5828511ce1f4c1ab8a1d06ba0d7c200867d00da027404d86b10df629e4184820b16d9019e0a986dc806b0c041848113026d00ce319809109fe0cc4204860904e61e7a018c0310fb6115c3e54031810a00c43b3803315961f22019c03112f21f0c03387d50f7e07bc1ed4031806600c42f287d080631f2c01986310f92189c3f18a010fb200d401884590f760cb42c487c70f7e2c9c47989e88067019c3ef80690fb218a431a80b50fc61f243e180330fa201cc17d87be80e718a43f186350f92019c3ea80b50f8600d401881db02921a82019c0670faa00d4018803308fe129c4d380cb0ed21f1c351881103b61efa034c59f00d2) (q (ReplayFast.packedGroup 6 0x50c0b9884502b60a4405480d10039056e0258095004e173c36186bd14722464474825502fe179c02e88470a6a056a068c04b012a173c21d897d087a11e41dd83c9158a110c06884a5019605fc045c5e1011606320b9c04b012a0d0400b874b0b9e065c0c68001156a05fc2f4806308fe2ef405485890039050e0258095004e050a0a0c04b012a009c0a0814380a622e400e815d015207a20a0c04b012a0c341a080270b9e1ef437186df0cd21b2c48c873b04aa08d4041c27702fd01ce02580950682009c00b801108fe228c42b8bf31081012e0a084550106110c222804b0c4a0f2c1e480e701ca12443da80730ba62aea0a0c1410006009c00b8811065a050c0c6863b120e1bcc13380010dc22d3c110875f1079050e013832d1022005c2f285e300ba05940018063094e1aec001802704422bdc4cf4141804e0efa028c1870045009e5318017004e00140018a01031a004400b85cd012a014442b887d00020d1c19686e117ad014600185cd012a009c2828a01031a005c34480510282214c4108347065602844ec4141802e009c00185cd012a28040c685050d12014437380010dc22eb40a0881e80a314142ea8a010ca206bc12883b500f2039c2228a73148a08c4028855b0bd905062dd882d07262684050c0630bd602ba013c003004e17344088094804f000c500818d0022005c050885710fa00043708775175a27ac2528027168d02864088003140202840c640e980ba06343c48011132a223205ac36700c900b62f480628033025414281f502fa0c04185829c802f00b400b8a010531005e01680170a020ef400c8b628047082c23e846e803314042f185d50bc217f40a04017805a28041df802d016a03a44bc8589065a189c04a80030b9a239c3bb87750ef21c1437c8a3902b6005c2f58063004611ec00c402390fa26244464019894e108c225854f12b2008c56d8891020605cc0ea4017802e112c00c40e996c602d601685e3005a03a43138003032e0a042f28063094e02d439e8919133e1aea074c02d032e0a042f18955012a178400188e70ef228e405ac15b16ba14d4567801880cb149c0fb8524805b087c01682cb00ca11542ec84430c3a0722032c0b5078e00b610f8501016a0634016800301d201943808479028617ac38541438a0210e42f5875880cb02542e687631232019453b40e9812a000c2e6806308fe129c074402d843e142401b8501016a063400885e900c611fc016814300a6227c2a3878c805b17a410f850900c602d4016818c843f25a448e83bd016a063410f85e900c600b6016813f8bce01de442805d00ed00b60c6847f012a1ca409f802d0d490a0e2f4878500c50a062c486c0816b02d40c6427b875a000a134c1010609099e41c885310b60d1c06d425b80021b22129c789081600445ed4251882a0dc45d0424d907a2f2c4414239894e0824576423790f626544424231818201d206bc3dd01ad07f61fd899083c70fec1f7853083bb055c1a8837a82ff000c468409787b20f4c0fe4069812e05fa01ac1c70e9224ec05d400782d625341428069000e0452010c021006907160e187a506c6265a0dcc97b055500a619081dd04fa00a20aac5510111044651d809e81f703ec14382aa80c7223c0318457116103be26780ee819f0b6449e40958fc2055404a85d3145605540888851019e219c31a88730d0602542e9891f10ee20ec280886f0a8e08c407e8bec822304443608155012a174c51540cf82aa02542e98a2b02aa02542e989331076025443780cf10ee1c1c2828872812b044404a85da819f20ec0aa8a0110de0a341bb887304c6189c067415590d22b2c4bc88510ece20ec43385d502aa21dc50088730a0221bc5a1880482ab25e4428876710762b2c43385d50a0a014c280870710dd0446599886a819f063c433885104361d2c0aa409585d217540dc8877012a17a431d811108f2033c171885106aa15bc2b483d0812b0bac171885105d2219c0dc8877012a21b419085d50c7611fc2fb876b147221cc13b8612837306e408b88790b9e0b8c42882e910ce0bac41d8a0110de178c4398871027217220dcc5d50bfe062e2b3843a8223175417485e906aa10ec21c85e50c76033c0bb856f076e0aca067c11110dd0256500887716f220ec43680cf0bb629b4171887910a209ec23f81e30ec61bac1e88095031e21ba04ac183140221dc43383210f2627444388adf0f3214cc08687fd0b7a16fc0eb846d08d602541ec83d3031504465008877019e219c2ed82e310a20c84536887916f220ec0c7862f0aa615440dc886d04f611fc0f186730ed21d8c2e28281050619a42e186eb02220a5a0dcca0110ee134c2f58314836f0edc160417f81260ab2013c27d069a2ad2011c027004610d209fc81f0f0a20f2008c011038901de43d807711050046008813f14c6014a09fc011090e022e2f3859f0d060104045859b0baa13dc5a6861b04b5022e284850100ba020453e8501015e056a041c5990b36005451786ce80970844017c3cb05721122008c011085e0cb45b14011802217bc2178501005e06e45b1402f8022000c243842f0bde142c2258b63011606dc1de80828023000c0178063094e08dc243804b00221d8c48c87d31665004631a85050be6020429980110b0e183c2d7824d080a072c0bf85308097000c25385ef165a) (ReplayFast.packedGroup 6 0xa2404b852d05fe11c2051c53f0a82026c04484c706020c0c28f81f903f604040c3814901660ea41e2839a810b09fc1a380850eea275c30b85bd0a32145c180893108d5021613f86d30df20c04051808503f610a40c341f789a6178409841ef8896014a0f6c289002100be0ea802f137603d20f1c59917b210442038a1b03c500be108859908aa00ba0f4c095010614d400e41e3960e13fc5a5823a83bf025429b808283b702bc54641d590aa115c01541d1838e0e1a0e4c9ad049626ea070c1c701c106a623084a0833711842f6410988c212e2031c10900c5066624b8062832f125403141938966018a0c6c4af00c506162f2806282fb17ac031401f803e0f243d7406f820e2fd2009c5e50025017e02f806e81c30f24070414d91fa07ba03ec07d029905e618d81da82e7042c550416d8a1a2f420b2c10b14e9057e0858a76809f1734027415b858a0e22094c1290129055e4d480b8828b11dc031411f8b6616bc136806c802f1a2c00b40038006047a009c0030025050e00181ec8283000c5c9413f80062eba099c0030fd104c60018bc0824b000c0bc40f3800603ca08bc00304f1043e00182488217000c5b4410780062b4207ec00305e501c6001807081f3000c29040f580061ee2074c0031319037600182f081a3000c42540cd80061eaa05cc003110d02d6001863c812b000c461408b800621d2041c003119101b6001863880bb000c46740538006225a01bc003114900ae0018860804f000c419401d800622ea00dc0030a2500660018948802f02e4053401180061eac461810301fe025a001c017004e00443f6800305ba264c2ed802b006e0a044998961019a025400e801b06ae1f4c06484ef079213c43ba80c30da600640c0819900c207f402985ed03c6074429840538022009c00b82dd12660a043f6803712c2033400e80c900360f2406185db09e2000c04a835700561f4c3ba86d3003206040cc806103fa124c46d402b806e004400b802705ba12942ed8443088a1fb44c98003094e140403182a512c20f2427880cd0bd61ec404a805d0ada0d5c473802b0eea10e43698493003203d2025c4eb03bd00de3b280168023005c01382dd021e2d8c00b810b16c6014c0c680370022227c2a381a9002e1a0c001832d012a28a402e85eb0be225d4036403796c628d4013c027002e00dc0858b62806f009c041804b004e063400888a310ae00dc0018017070221042e68095016a085a01bc04b004e005c2f4893f011617840c6840b0022215c01b80d107a1022e00b862b0bd2012c1688ab70bce09dc0a0804b004e17bc129404b94c6009c500818d0022005c31a885700062b6400b82d1009501de0a2860880e70c944e74027802e009c0c68197121a02542f0827a804f01cc00b876500ee17a403186830bce1f1400e80af00ba1d2c0548027132a2df203bc00300e6009c00b87650bde01dc00285cd012a0cb40af844101162b3c05ac8ef0a8e03f2045c709004d01de00b8765024901ce00b85010de618d4315800312660b5416883ad0129009e013888d0022063400b863115962daa01bc18d0022270a013c017004e18ac4ab8017004e2954173883f0bce224c31585d50fda22542f08855031a2834354402780ee005c001807305ba176c3b88993031a22540988509004e22440668547012a0a141ab8037156901de00b800300e61dc42e68095065a0332039c01710aa01cc3188635031a225403b85db16160254280881111221d7c41f407790aa005c0398631031a00043ba86c906ee0954582407390aa005c48585d9009702541738828806f08243bf80630bd6224a013c0170d060a040024017806e009c00b808b016a014c02585e900c603742808933022e03e40c6859300e601da025c04b012a005c13d40dd8bce17a40318037004e178407440b5802e022c0258165006e1d2c04a8027016a0d04186896515821b8c33485fb1426034628083e5161102d601b8384811700dc041c58916c500de0138037110a020c0cb85090b12063416a85e900c6179c02e8b5d0a6e08da041c037004e020c2f48063011604fc0c6408b8106012c00b803710a620f401388850e96189c08b85d90de6179c3e082ed049a063c045872d0152248a041c04b012a005c01b88531052000a01bc0b50106134c02580170de6140420a87570792034403180dd031a065c1128973031600dc21b879f093e181c0cd83b881bb012c04a830d0682005c3a58027000211fc3c281850d921b845de8673089e22e40ab871f04c205b40998193020e1a3c33c826481a3009c2f485e50c7502d60418027002e217c42a86f3016a20e406e863b01a200b206ec04b012a009c2f1862700ba000c2e6893881a3005c28080b51072012c0b284150eae0f2412886f3004e217c04a818d0c7611fc02085dd17c201e4121868b03fe249205ac01710aa1624212408380960254013801701a2020c0cb85090b12063416a82831041020e00b885b10aa009c42f804b012a0d0441c826301ba063404189b51372179403185e3002e009c42f878f00ba21742768a83016a083a041c04b012a009c2e786e30dca1b7c3658a391232083c12a808281bb012c04a8341002e241c06d408b809610ec4be843d08f20eec00f83c9158a110c06e8473067201f404584b8828317840c640d1802e012c3a5830d0282))) (q (q (ReplayFast.packedGroup 6 0x1ebc20780e702b5002e00580188027070c297400b80220074299804d001601740ef805d012213fc009805103ca09d40b68a6500560304000877509fe29944c2808d133600542d980390aee239c045405195be13fc3058051033a05ec0028107082629ac5da40518c1613fc009805109fe26144cd8013020e1ebc00280330462168a028c4ff035e039403c819b00be1112019c58d023e1c62009c3b509c9002e02680950c16004400e8033010604e40c284a70016004c3ba81030c21004e29c853b0026147c028400b802200742998095009a02240198139010614ec21c83b7074a06142538053019a002c21484cd07b203fc068834300ce05cc03087770eea04341cd86f90026025c1e2802303f2040404e40ff80a6182c06680ff0207021407a40ff87b21334214800b094e107c29d8611047a1ddc3ba839b0df20f140118adb0202027404b4051819a1be4028801281130134008801d0112028c01340898f3e13ac015860b0a66019c0688245010b052c08340678a062d62026c0a3004e013402e8011003a022404a820d005602e40668533061a019c23c879f093a065c10384a7010a14e40418bb109fe08742ff840880cf182c0c2806701fd01460fd805080cf10ec46c8b1b01be05dc05e83cb14e6019c08440ff830a03a405c820d00560c341a3808b02ca08043ba81b10da60c040fa843b02ee10e40c58b670179028e22c8052809b004429981df014611e402680eb01e9013600e80270c1617bc036809109fe2b7c204821d009a0182051c1df002200740448533014600ac08785690ce5028e30585ef00da026e5838adf012213fc0d280e2812f14ec29c80868113006407a8011003a050413f8213005500460f7801080ef28644908507038601ec073854b176a2b54072405f8326063400a4035859226ec0e489ad01be29bc01a40598306063c0a180d0802307dc26981e9026202542998037014618cc02c86090f3e09cc008814104fe00ac58082c500ed004626981e9014600dc09886330a6602540fb80590c121e7c1398479030a03a40bf85410a7e131c066801100562c0403b82c5020e022c1ab805f0c321ddc3ba86d30df2197410b86ed0a3e087a02fc35704e618cc2998577011216c4364805f0371004626981e90262028c3198533012a07dc02c860908f200dc0c280e902fe150429f80cd01fe0c5c04380110b061464108816f026e1c4c08086db0611004631986090f3e09cc24e80110a0e1022008c0cd062e026c043828d0c6618243cf827308f20614074809502fe131c26980d1031e040c04b86d50dae1b6436987350dee1dd429683d7026e18642de846d0202004404e81b30cc9040e31986090f3e09cc24e818503ea07ec17a8229029206ac0bd8809020e29ac204805f14e1025e04a809707ae23d439b87350dee1de4235846f0b7a0bdc30c4097819a026c043809509a604dc184810302020274115820502d2052404b88f514ba11aa07fc6330a66182424e8479030a03a40bf85410a7e131c06681ed03b203440c7828f0d861af439a86d10dd6085c1eb851f01fd07660bf80cd14a6137408381d883db160c28c8211126203fa02cc037030a03a4319817f0a8214fc066830b0c0a0cbc015827f03da15dc2c1851901fe1b6437b81ff00b2034207fc307060203fc09b41ff831e160c13f85410a7e131c1088481010e04dc0ff820f0da907b613f803702fe150429f84c7019a08242de81d906b20d5c1ad808b14a603440c7820f04161b5438781ec841309fc01b817f0a8214fc26380cd0412041c52980d1031e083c36a870f04421ddc30b810106b2082a110c3070a3e11c2107c6c70cd2136c1ea8294841703fc17e80310a5a2cec399420984fe131c0ec85c70dda0d641ad86f70e662b6c018852d05fa11c20f6c3070a3e07ec01141d98c3220243ba84290da60c0c11183008147134c09880a30309061e01586590115028e01b81f702fe129c05c80950a8214fc066834701461dd44eb86170b7a16fc2c185850a32145c10583010612076410440a383ee05fc05c8347012a150429f80cd0146022637c86d3094e160c2c285190a2e084424080890166040423885c50611028e32e86f90da607dc0bf80b9068e129c04a85410a7e131c06686170eee061c296821703f6120401182ff05f2028c029418789a604c40c386010df21b4c0fb817f01720d1c25380950a82131c066851f043e2b6c0f6846706120a2c144809683db05fc25380b9068e1b4c10f895901161be423681ed06020c34015819f836a03d20c3c0b9012a07dc0bf84d303d204c42a0853f098e033429980e9030a0d1c0c3860908f21e7c10786d30df2197410886170efa195c10b851f043e25642368adb011604040f6803106020c34015819f036a034412b8026843f17142348308842f14b423581fb08520142108c5830b0a145c237810101fe07ca107c17f01720d1c3ba89d702ca185c2de85770a2e11ac37f870f01a203d433481b50e7600aa0c3c17f01720d1c0c280e90a8214fc066830b030e1dd44eb86170b7a16fc2c185850a32145c180820b8db21bdc56d84710112082608080b2830f0d1c2a0853f019a1b4c0fe808703fe061c30b41ff8a3209a40b741878eee03341a381fd030e014a0fec6f90da62b6c07f8bc8830f197437c86d30a82131c05185c50516) (ReplayFast.packedGroup 6 0xfc02e817f00b211fc25380050ff202e2002c005007e01640bf802b00ba294c019403f808a2c4c03380130122016401f806d09fe261403e842100b6180c2bb82390a6603042dc405b88fe129c27f890700de28842bb895a80b3001400984ff011a017c06c80f4807f0014022801309fe02440b680f502620b940b180c507ea03da009c00900ba0034016847f003a011c2f3813f01021da436385e70016135c1d2805d00f604ca006c0090056007402e80cd02fe003405c810f007e020c2a388e50e0e1da43b5876f01a219a451c865703ba004c2df810703ae0a3c1698191004e1ba4058860d069e04bc255401380120074006803f017200ac041805d02fe23943b18919002500fe2cf800d0012017408780b90056007402c86e10eea00fc2df810700b607342c782d30016025401388e303ae12c40ae80ab0ed202c411786c7029a1ae202dc0b9003a017406883930142029202cc00100b900fe004800d017205fc0158013871a0174066827f000228b41a389eb0d921b842008bab037603e40348114801b002400e800d00560174041854702fe23bc000875f0ed21b2439f877501a21b1c00981c502720432009c17f00ba151c083808b138e0964038400d8012004c0058095027e00240bf802b003a01740668047085e04cc13f83190c8218bc3b4805903121b1c376800512de02641cb8a53001a1a34019c69d0115004e004801d02fe00ac02e800106321b24019862f00b200142838a530c1e004c04540338012017401580010d42014c00e859f06ee154c01980d1000a063c042802700b600fa019c2750a0e0192001c00300650146001805081a7000c0cd40cb800606a2007c003001d02de00185f8816b000c4a040ad800615ca051c0030e45027e001833c80db000c036405d8006017204ec0030ae9016e001805d00560c64066805b013a17d4099862f0ed202ac0c886c7029902762a9815480b70c6413f848b0162097a01fc03f00b5002600481d480f702a421e407391d224641ab81ad0c2900a61a6802880130024033407186ae013c4a680fb0221019e0018b0e80cb14cc4de80ae802706c40274003802617840018085002605ac013801302d6028a009c00300260cbc0238b0101e9016e35c80ac808f011400c403d8952160c5c240138bc2001402d8047007a000c2f08107038a004a02dc03d000609d402d850700cd011e01e816b003a16ec00180830bc20194083817f008e071409c8183001601cc029403d800600f413a86330a0e02344c2801501ea03640a9816080cf0b34169804303e100f6033807b007a178c04a85e1016a05fa033c5e100cb178c01e817f00e20194009810a80cb01c42f18013013e01c42f1850300ca019c0c5856b13dd019601e817f0bc600ac0c2803d004e020c029841f011609f40e68139012a002c06684a713c61ddc3ba877906ae08fc33486cb0cba2c6451c892901a603541d785a7045a01940ba811280e300f400e85e3027e07340bf80950272002c0418003016e042c03882cd05a604d4029804300e6273c0c187410e7e07ac363865d04de09ac4b7852504060e941e7809d0302039205bc03d02fe178c04a803d016b0074041805301d228f2059c42700a5027e00c803d8bc200f4589409b86c603fa01ec003007a0cbc04d80f5036a011201ec0f5013605ac01e409b8ba21d4c48c85e302e6129c0c240218166027c3408699009e28741428357004101ee076800380060064001804480ab161c34a403d85a60012012c91911d2057c14982aa804701ec01e40138a062f5401d824f0025000e2f08025030a026c011802b04fe02e4186842f00aa03d446c80df16361044084814702a629ec05482910d7a24644eb800314e602f202ac4a701720d1c015830d020e0594045805502b21ddc3ba877d01961b2c0fe8657012602dc1a280d68137055c0118185013605ac22b88551552056416988268137129c5f5816480ab02e40c3808b07e61af2026c57702bd008e0118337093a012a011c5e10096065c01180f5036a174410d8753123224b458940238046012c3cf8335033d012e52d80f48047178c01185e102fd008e0118197011602e459387770d8e012c0058095003a03d446a8031874a25ba011c023011602e41a6810b01d205040b287770d96293c1564023812a022c05c834d0216012c09f800b019a129430a87770eea1df436586f90cba195c0c281410402296c013815d0f0627541be830f06222a1c018852b02e20be4011404b8bc205fc2f18095009a020c04580b902160d344c3877d0cae182c05c80b500960c2c19b89d5036e009a026c55f00aa13fc106809b009a168c06e86010d8904de0ca81bd07c20afc0f5814f04820dca05bc069016d030e0648b070a0628c41db83b500c2030c0df81a082632384221412b89061ad208fc0011039019e03385030f3e062a086c9cf00a504062cd81c081ff281432482bc818313fc4e48ade813b0f241d1409789fe06ba02dc5e1020d014646a83b511aa296c1fb81a9025604840ce801680230a7c15181a301b9002e008801d001605fc299809700a213fc56f82150b162f6402d84071335016e02d85b303c2069a04bc011003a002c0bf8533051a00bc0288089960e13fc56f82150b1606742e581cb03c60972028c00b02fe077c2f0805c809b13fc1d984e48073)) (q (ReplayFast.packedGroup 6 0xfa009c007001a014c031803e8003012423f8000801b002c002800700920004009800d006e00742418017010100360038013001e00543b486c7003a25bc1d2800c802b001c00280490002263c00e4001805a001c0098005001e05fc00080b3011500060058007000600040bf8139000e003c0248005132a014a000c00b000a003c0248007000605fc09c80150002034400c803b013606343104019858602e200bc7690d8e023c02940158092004c00280070006002c00e817f0272005405c84b70ed628e44bf80d10082008c00b40158016001c00180050026012401d801d02fe04e4029841f0956015c39f4013801604a2007c00b0092000c00381de8017001c005817d00a6112c22c803700a2009a005c5e700920014003817f003a002c0688013000e000c0be817f003a006c007401381720d1c18980da8017179c005400d808603d2005c049000e003400080590172022c0bf800b1652001c0248005001a016405c83130002041c045817f001607342fa88150e561ff43b487630b0215fc09d86cb0da20082006c00702fa00740bf800d001f022c00280490782263a006c04f0082053c09380170006006a005c0050092001c299854700b60072002c003000e020a001c0070032012400380030172003c04884ff0066018401c800b005a162c002821508fe2f64070808b00a20174013400b800e0124001800d022e041c045817f0172003c009800b028200943b18a8c8027004c007400d8006003c27f803301220004025855701a600340074003801e13fc01c8091008a01940158067007a01540198061130a007c014899b0462000c2ab80d2801f03d40248007001e179c0058095005a007454087690d8e00c4021400f800e01240bf800f01720054083802f08fe126a017c049000e003c00a8107011605fc05c80a1151a01cc3b14015801e00d40038049001e02e418980150eea24dc0ed891702f90056003817f00da00bc026801480bb012438684f28093001c02e4039807215bc02f40018092000201ac03500010146028800080cf0dd40004065955a0002031c2130001017e2d1800080b72c1c00040578efe0002027c9210001011602b80008087235400040419432000201dc2c5000100e60648000802b00042838b4d148e02ec00a809f16b5005628385590b6e16bc1388015013900be03b80008023000458383f10021006e02081c50035005e00082c7038624841698ad5008604dc072400d8002004c27f8033012201840648199087e0ed402d81c7155a26645048720800f019c0228001000e00b4006805101e9001600280010a6600bc0444007800e0112008c00100922c1c51880c7015a0fe402180610186089c0084007800e17443aa8937150200ea003c00100be00342998b070ba21d7432b875311d224643aa803b009e03d407580f10592086c00b803902be0594256800680bf003401d801301a5012e03680e2807726dc0be803b009e277c23c804b000100ee000803b0019016e03180a7073226bc0a240598002140c067404f808a003400480f48057015427f862d042a00ac0274055800213fc067404f80fa072a01ec0010077024427f803300c203240cc843a802713fc019810500fe0152006c00d002600b2006c03b009e01ac05785d10eaa24dc2fa831b063a1c940f38753123205ac05a8b110146131c10c803d138e003404340138076004a027c9b7000200ec0408479009500ee01d817d0ba21d5449b84a302ad010600082c503a2091c49580ff01ca16545a640158002156c2c38507011a26145238b4d002a02fc03a403b808a003c07a4017802e222a01cc0b7067500ce5a58000805700042c582c512be04645038151124e15c2014c001130a00e2009c0af0465003e00082db001d00360bc816f11f1002600082db01e10016146800180260024014817f001a02e4015805d00021b8400280830066022c1a087bd01a2040402080f480670024014817f00b203d2014c60b000a0024041800d017200ac066805d0066042c0458117002609f40e7811b09a619a436580290dc21b7c49b891911c6269c19384d9129a0d7c2a6811d03e500ce00480130066034400280090106003405c802b00ba000425e4033801a002405c802b00ba0b4c01d8027067e00043708b70802f23343d9816710f100360048019000a002402e800d005a00cc0ef8a810ed628e43b486f108fe004c041802b00a6107c09983d10152273c4e58577002e00fe22c8026802f014c016843d087601041d283b7076a040406580d10242074c00b83cd07862aba019c5e7001b040c00480fd00120034015817f00ba0d0c045811f00ba15dc35781b104b6013a002c0f5002600cc002858b17b213fc0b5805d0b7e0754016847f007e043c339818300b2016c5ab403f930a18b401f403381ea03ac0098005042a06c402f805d0066043c05c85e7001602540ea827f019a00b447181d70ed21b2c02c808b00b623c41578037027a024c132812b165603bc33d405f81ea00cc0028059008a016e00980050b162f6427f83f5169a010403c81011332048c05e80f280b3115458d403f80fa04940968a1a8067004c002862d09fe261403e812d06d20052002c013000a16fc0b5805d005600cc23f803f021e19cc0c18aeb01a500fe0818004806700140838013012e039c0c98444800b) (ReplayFast.packedGroup 1 0x8e002c0078003000e0014024800100a6003400880d10026022c5f080b90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476860 : (runProg 6 (evenMask 217) (s2476860,get4 s2476860 0) p2476860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h44 h48 h52 h58 h64 h100 h107 h112 h115 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476860 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3994,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1051 u69 69) u93 93),(R u7 Z1978 7),(R u125 Z3188 125)⟩,⟨⟨Z315,Z4095,Z315,Z315⟩,(R u57 Z1225 57),(R u48 Z2333 48),Z3443⟩,⟨(R u29 Z596 29),(R (R u29 Z1450 29) u61 61),(R u115 Z2675 115),Z3703⟩,⟨(R (R Z840 u89 89) u113 113),Z1614,Z2815,Z3900⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1099 70),(R (R Z2059 u100 100) u112 112),(R u125 Z3252 125)⟩,⟨⟨(R u65 Z396 65),Z4118,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1319 u89 89) u122 122),(R Z2379 u112 112),Z3509⟩,⟨(R u70 Z668 70),Z1494,Z2713,Z3774⟩,⟨Z884,(R u65 Z1679 65),(R (R Z2880 u52 52) u64 64),Z3921⟩⟩,⟨⟨⟨Z188,Z4037,Z188,Z188⟩,(R u71 Z1144 71),(R u107 Z2214 107),Z3318⟩,⟨⟨Z454,Z4158,Z454,Z454⟩,(R Z1373 u123 123),(R u48 (R u44 Z2440 44) 48),Z3566⟩,⟨(R u7 Z706 7),(R u29 Z1535 29),Z2760,Z3828⟩,⟨(R u115 Z931 115),(R Z1745 u100 100),(R u57 Z2926 57),Z3946⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4060,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,Z2276,Z3376⟩,⟨Z512,Z1416,Z2583,Z3615⟩,⟨Z771,Z1565,Z2791,Z3868⟩,⟨Z978,(R u6 Z1909 6),(R u125 (R u121 Z3132 121) 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),(R u71 Z1994 71),(R Z3210 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4100,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u29 Z1234 29) 57),(R u48 Z2343 48),Z3472⟩,⟨Z613,(R (R u29 Z1454 29) u61 61),(R u115 Z2682 115),Z3729⟩,⟨Z854,Z1634,Z2834,Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4021,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,(R u57 Z2081 57),Z3295⟩,⟨⟨Z421,Z4122,Z421,Z421⟩,(R Z1343 u28 28),(R u48 Z2390 48),Z3517⟩,⟨(R u70 Z676 70),Z1500,(R Z2724 u61 61),Z3780⟩,⟨Z894,Z1696,(R (R Z2884 u52 52) u64 64),Z3931⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4044,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3323⟩,⟨⟨Z466,Z4162,Z466,Z466⟩,Z1404,(R u57 Z2496 57),Z3574⟩,⟨(R u71 Z723 71),Z1539,Z2765,Z3833⟩,⟨(R u115 Z942 115),(R u115 (R u107 Z1786 107) 115),(R u57 Z3000 57),Z3953⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4065 u100 100),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1187,Z2294,Z3384⟩,⟨Z521,Z1420,(R (R Z2591 u113 113) u122 122),Z3619⟩,⟨Z792,Z1570,Z2796,Z3876⟩,⟨Z992,Z1926,(R u125 (R u121 Z3143 121) 125),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),(R u71 Z2002 71),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4106 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1292 u28 28) u58 58),Z2354,Z3491⟩,⟨(R u6 Z638 6),(R u29 Z1484 29),Z2691,Z3739⟩,⟨Z863,Z1638,Z2840,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u44 Z2121 44),Z3303⟩,⟨⟨Z433,Z4137,Z433,Z433⟩,(R Z1347 u28 28),(R u107 Z2420 107),Z3524⟩,⟨(R u7 Z688 7),Z1522,(R Z2749 u113 113),Z3803⟩,⟨Z898,Z1724,Z2907,Z3936⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4048,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1158,(R u44 Z2237 44),Z3333⟩,⟨⟨Z474,Z4166,Z474,Z474⟩,Z1408,(R Z2511 u51 51),Z3589⟩,⟨(R u71 Z730 71),Z1544,Z2770,Z3854⟩,⟨Z954,Z1858,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3961⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4072,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1202,(R Z2302 u61 61),Z3412⟩,⟨Z565,Z1426,(R u115 Z2630 115),Z3654⟩,⟨(R u1 Z804 1),(R Z1583 u93 93),Z2802,Z3880⟩,⟨Z1002,(R u70 Z1941 70),Z3178,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u48 Z2019 48),(R Z3237 u61 61)⟩,⟨⟨(R u1 Z377 1),(R Z4111 u100 100),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1307,Z2363,Z3501⟩,⟨(R u6 Z647 6),(R u29 Z1488 29),Z2704,Z3758⟩,⟨Z876,(R u1 Z1659 1),(R u115 Z2849 115),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4032,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3313 u112 112)⟩,⟨⟨Z448,Z4149,Z448,Z448⟩,Z1365,(R Z2432 u112 112),Z3546⟩,⟨(R u7 Z700 7),(R Z1529 u93 93),Z2756,Z3816⟩,⟨(R Z921 u51 51),(R Z1741 u100 100),Z2911,Z3942⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4054,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1170,(R u48 (R u44 Z2241 44) 48),Z3341⟩,⟨(R u107 Z504 107),Z1412,(R (R Z2563 u52 52) u58 58),Z3595⟩,⟨Z751,(R u29 Z1549 29),Z2782,Z3861⟩,⟨(R Z974 u52 52),Z1869,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4076,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1212,Z2329,Z3422⟩,⟨(R Z577 u108 108),(R u29 Z1436 29),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3677⟩,⟨Z814,(R (R Z1609 u28 28) u64 64),Z2808,Z3884⟩,⟨(R u29 Z1019 29),(R u70 Z1950 70),(R (R Z3182 u61 61) u64 64),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1054 u69 69) u93 93),Z1979,(R u125 Z3193 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4097,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1226 57),Z2335,Z3445⟩,⟨(R u29 Z599 29),(R (R u29 Z1451 29) u61 61),(R u115 Z2677 115),Z3706⟩,⟨Z845,Z1617,Z2820,Z3901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4017,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R u57 Z2070 57),(R u125 Z3253 125)⟩,⟨⟨(R u65 Z399 65),Z4119,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1320 u89 89) u122 122),(R Z2381 u112 112),Z3510⟩,⟨(R u70 Z670 70),Z1496,Z2716,Z3775⟩,⟨Z886,(R (R Z1687 u105 105) u113 113),(R (R Z2881 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4039,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1146 71),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3319⟩,⟨⟨Z457,Z4159,Z457,Z457⟩,(R (R Z1374 u89 89) u123 123),(R u48 (R u44 Z2448 44) 48),Z3568⟩,⟨(R u71 Z717 71),(R u29 Z1536 29),Z2761,Z3829⟩,⟨(R u115 Z933 115),Z1746,(R u57 Z2927 57),Z3947⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4061,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1181,Z2280,Z3378⟩,⟨(R u107 Z513 107),Z1417,Z2586,Z3616⟩,⟨Z777,Z1566,Z2792,Z3873⟩,⟨Z979,(R u6 Z1915 6),(R u125 (R u121 Z3136 121) 125),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4005,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1065 6),(R u71 Z1997 71),Z3211⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4101,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u29 Z1235 29) 57),(R u48 Z2345 48),Z3479⟩,⟨(R (R Z627 u69 69) u93 93),Z1481,Z2684,Z3733⟩,⟨Z856,Z1635,(R u115 Z2837 115),Z3905⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4023,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u57 Z2083 57),Z3297⟩,⟨⟨Z424,Z4133,Z424,Z424⟩,(R Z1344 u28 28),(R u48 Z2392 48),Z3519⟩,⟨(R u70 Z677 70),Z1518,(R Z2725 u61 61),Z3782⟩,⟨Z895,Z1699,(R (R Z2885 u52 52) u64 64),Z3933⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4045,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R u48 (R u44 Z2234 44) 48),Z3325⟩,⟨⟨Z468,Z4163,Z468,Z468⟩,Z1405,(R u57 Z2497 57),Z3575⟩,⟨(R u71 Z726 71),Z1540,Z2766,Z3835⟩,⟨Z945,(R u115 (R u107 Z1789 107) 115),(R u57 Z3003 57),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4066,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1194,(R Z2297 u61 61),Z3385⟩,⟨Z527,Z1421,(R (R Z2592 u113 113) u122 122),Z3620⟩,⟨(R u1 Z795 1),Z1578,Z2797,Z3877⟩,⟨Z998,(R u70 Z1935 70),(R u125 (R u121 Z3148 121) 125),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R u71 Z2003 71),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z370 1),(R Z4108 u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1293 u28 28) u58 58),Z2360,Z3495⟩,⟨(R u6 Z641 6),(R u29 Z1485 29),(R Z2699 u100 100),Z3741⟩,⟨Z868,Z1639,(R u115 Z2843 115),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4029,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1122 7),Z2124,Z3305⟩,⟨⟨Z437,Z4138,Z437,Z437⟩,Z1348,(R u107 Z2421 107),Z3531⟩,⟨(R u7 Z694 7),Z1523,Z2753,Z3805⟩,⟨Z899,Z1725,Z2908,Z3937⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4050,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1163,(R u44 Z2238 44),Z3335⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,Z1409,Z2541,Z3591⟩,⟨(R u71 Z732 71),(R u29 Z1545 29),Z2771,Z3858⟩,⟨Z963,Z1860,Z3096,Z3962⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4073,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1204,(R u125 Z2305 125),Z3413⟩,⟨Z574,Z1427,(R u115 Z2639 115),Z3658⟩,⟨(R u1 Z806 1),(R Z1584 u93 93),Z2803,Z3881⟩,⟨Z1003,(R u70 Z1944 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z2023,(R u125 Z3240 125)⟩,⟨⟨(R u1 Z379 1),(R Z4112 u100 100),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1309,Z2365,Z3505⟩,⟨(R u6 Z648 6),(R u29 Z1490 29),Z2706,Z3761⟩,⟨Z878,Z1661,(R u115 Z2850 115),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4033,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z3314 u112 112)⟩,⟨⟨Z450,Z4150,Z450,Z450⟩,(R (R Z1370 u89 89) u123 123),(R u48 (R u44 Z2436 44) 48),Z3550⟩,⟨(R u7 Z701 7),(R Z1530 u93 93),Z2757,Z3823⟩,⟨(R Z924 u51 51),(R Z1742 u100 100),(R u57 Z2920 57),Z3943⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4056,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,(R u48 (R u44 Z2242 44) 48),Z3372⟩,⟨Z506,Z1413,(R (R Z2565 u52 52) u58 58),Z3596⟩,⟨(R u48 Z755 48),(R u29 Z1550 29),Z2783,Z3862⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1875 u5 5),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4090 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1213,(R u48 Z2330 48),Z3424⟩,⟨(R Z578 u108 108),(R u29 Z1440 29),(R (R u115 Z2645 115) u123 123),Z3684⟩,⟨(R u65 Z821 65),(R (R Z1610 u28 28) u64 64),Z2809,Z3885⟩,⟨(R u29 Z1022 29),(R u70 Z1951 70),(R (R Z3184 u58 58) u64 64),(R Z3991 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1056 u69 69) u93 93),(R u71 Z1988 71),(R u125 Z3194 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4098,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u29 Z1229 29) 57),Z2339,Z3446⟩,⟨(R Z602 u5 5),(R (R u29 Z1452 29) u61 61),(R u115 Z2678 115),Z3710⟩,⟨Z847,Z1623,Z2821,Z3902⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4019,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R u57 Z2072 57),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z405 65),Z4120,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1321 u122 122),Z2382,Z3512⟩,⟨(R u70 Z673 70),Z1497,(R Z2721 u61 61),Z3776⟩,⟨Z889,Z1693,(R Z2882 u52 52),Z3925⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4041,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1148 71),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3320⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,Z1402,(R (R u48 Z2459 48) u64 64),Z3570⟩,⟨(R u71 Z720 71),(R u29 Z1537 29),Z2762,Z3830⟩,⟨(R u115 Z937 115),Z1747,(R u57 Z2928 57),Z3948⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4062,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1184,Z2283,Z3380⟩,⟨(R u107 Z516 107),Z1418,(R (R Z2588 u113 113) u122 122),Z3617⟩,⟨(R Z787 u112 112),Z1567,Z2793,Z3874⟩,⟨Z986,(R u6 Z1923 6),(R u125 (R u121 Z3137 121) 125),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),(R u71 Z1999 71),Z3229⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4102 u100 100),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,Z2346,Z3481⟩,⟨Z633,(R u29 Z1482 29),Z2686,Z3735⟩,⟨Z858,Z1636,(R u115 Z2838 115),Z3906⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4025,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1116 7),(R Z2086 u43 43),Z3299⟩,⟨⟨Z427,Z4135,Z427,Z427⟩,(R Z1345 u28 28),Z2398,Z3521⟩,⟨(R u70 Z679 70),Z1519,(R Z2726 u61 61),Z3783⟩,⟨Z896,Z1707,Z2887,Z3934⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4046,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1155 71),(R u48 (R u44 Z2235 44) 48),Z3327⟩,⟨⟨Z469,Z4164,Z469,Z469⟩,Z1406,(R u57 Z2505 57),Z3577⟩,⟨(R u71 Z727 71),Z1541,Z2767,Z3837⟩,⟨Z951,(R Z1822 u52 52),(R u57 Z3012 57),Z3957⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4068,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1198,(R Z2299 u61 61),Z3386⟩,⟨Z554,Z1422,(R Z2593 u122 122),Z3625⟩,⟨(R u1 Z798 1),Z1579,Z2800,Z3878⟩,⟨Z999,(R u70 Z1938 70),(R u125 (R Z3155 u93 93) 125),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),(R u71 Z2004 71),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z373 1),(R Z4109 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1294 u58 58),Z2361,Z3498⟩,⟨(R u6 Z642 6),(R u29 Z1486 29),Z2700,Z3749⟩,⟨Z873,(R u1 Z1647 1),(R u115 Z2844 115),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4030,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R Z2142 u58 58),Z3308⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,Z1354,(R u107 Z2425 107),Z3534⟩,⟨(R u7 Z695 7),Z1525,Z2754,Z3806⟩,⟨Z900,Z1727,Z2909,Z3938⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4051 u100 100),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1164,(R u44 Z2239 44),Z3337⟩,⟨Z480,Z1410,Z2548,Z3593⟩,⟨Z739,(R u29 Z1546 29),Z2776,Z3859⟩,⟨(R Z972 u28 28),Z1864,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3965⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4074,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1207,(R u125 Z2318 125),Z3415⟩,⟨(R Z575 u108 108),(R u29 Z1430 29),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3670⟩,⟨(R u1 Z808 1),(R Z1586 u93 93),Z2804,Z3882⟩,⟨Z1004,(R u70 Z1947 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),(R u48 Z2025 48),(R u125 Z3241 125)⟩,⟨⟨(R u1 Z383 1),Z4114,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1317 u89 89) u122 122),Z2372,Z3506⟩,⟨(R u6 Z651 6),(R u29 Z1491 29),Z2707,Z3762⟩,⟨Z880,(R u65 Z1670 65),Z2856,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4035,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z3315 u112 112)⟩,⟨⟨Z451,Z4151,Z451,Z451⟩,(R (R Z1371 u89 89) u123 123),(R u48 Z2437 48),Z3563⟩,⟨(R u7 Z703 7),(R Z1531 u93 93),Z2758,Z3826⟩,⟨Z926,(R Z1743 u100 100),(R u57 Z2921 57),Z3944⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4058,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1174,(R u44 Z2243 44),Z3373⟩,⟨(R u107 Z507 107),Z1414,(R (R Z2567 u52 52) u58 58),Z3613⟩,⟨(R u48 Z758 48),Z1552,Z2784,Z3864⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1900 u69 69),(R (R Z3103 u108 108) u123 123),Z3974⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4091,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),(R u48 Z2331 48),Z3425⟩,⟨(R Z579 u108 108),(R u29 Z1442 29),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3697⟩,⟨(R u65 Z824 65),(R (R Z1612 u28 28) u64 64),Z2810,Z3886⟩,⟨(R Z1027 u5 5),(R u7 Z1962 7),(R u125 Z3186 125),(R Z3992 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R u71 Z1991 71),Z3198⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4099,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1231 57),(R u48 Z2341 48),Z3470⟩,⟨Z607,(R (R u29 Z1453 29) u61 61),(R u115 Z2680 115),Z3725⟩,⟨Z849,Z1629,(R u115 Z2833 115),Z3903⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4020 u100 100),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R u57 Z2074 57),Z3291⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4121,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1322,(R u48 Z2385 48),Z3515⟩,⟨(R u70 Z674 70),Z1499,(R Z2722 u61 61),Z3778⟩,⟨Z892,Z1694,(R Z2883 u64 64),Z3929⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4043,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3321⟩,⟨⟨Z463,Z4161,Z463,Z463⟩,Z1403,(R u57 Z2493 57),Z3572⟩,⟨(R u71 Z721 71),(R u29 Z1538 29),Z2764,Z3832⟩,⟨(R u115 Z939 115),(R u107 Z1783 107),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3949⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4064,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1186,Z2285,Z3382⟩,⟨(R u107 Z519 107),Z1419,(R (R Z2589 u113 113) u122 122),Z3618⟩,⟨(R Z789 u112 112),Z1569,Z2794,Z3875⟩,⟨Z990,(R u6 Z1925 6),(R u125 (R u121 Z3142 121) 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),(R u71 Z2000 71),Z3231⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4104 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1291 u28 28) u58 58),Z2348,Z3488⟩,⟨(R u6 Z635 6),(R u29 Z1483 29),Z2688,Z3737⟩,⟨Z860,Z1637,(R u115 Z2839 115),Z3907⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4027,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1118 7),Z2117,Z3301⟩,⟨⟨Z431,Z4136,Z431,Z431⟩,(R Z1346 u28 28),(R u107 Z2419 107),Z3522⟩,⟨Z686,Z1520,(R u125 Z2735 125),Z3801⟩,⟨Z897,Z1715,Z2906,Z3935⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4047,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1156 71),(R u48 (R u44 Z2236 44) 48),Z3331⟩,⟨⟨Z472,Z4165,Z472,Z472⟩,Z1407,(R u57 Z2506 57),Z3579⟩,⟨(R u71 Z729 71),Z1543,Z2768,Z3840⟩,⟨Z952,Z1852,Z3052,Z3958⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4070,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1200,(R Z2300 u61 61),Z3388⟩,⟨Z556,Z1423,(R u115 Z2626 115),Z3635⟩,⟨(R u1 Z802 1),(R Z1582 u93 93),Z2801,Z3879⟩,⟨Z1000,(R u70 Z1940 70),Z3158,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1079,(R u48 Z2013 48),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z376 1),(R Z4110 u100 100),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1295 u28 28) u58 58),Z2362,Z3500⟩,⟨(R u6 Z644 6),(R u29 Z1487 29),Z2703,Z3756⟩,⟨Z875,(R u1 Z1649 1),(R u115 Z2845 115),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4031,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),Z2161,(R Z3311 u112 112)⟩,⟨⟨Z443,Z4148,Z443,Z443⟩,Z1356,(R u107 Z2427 107),Z3545⟩,⟨(R u7 Z697 7),Z1526,Z2755,Z3808⟩,⟨Z903,Z1736,Z2910,Z3940⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4052,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1168,(R u48 (R u44 Z2240 44) 48),Z3339⟩,⟨(R Z496 u43 43),Z1411,(R (R Z2562 u52 52) u58 58),Z3594⟩,⟨(R u48 Z749 48),(R u29 Z1547 29),Z2780,Z3860⟩,⟨(R (R Z973 u28 28) u52 52),Z1866,(R (R Z3100 u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4075,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1210,(R Z2324 u105 105),Z3417⟩,⟨(R Z576 u108 108),(R u29 Z1431 29),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3675⟩,⟨(R u1 Z811 1),Z1587,Z2806,Z3883⟩,⟨(R u29 Z1013 29),(R u70 Z1949 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),(R u48 Z2028 48),(R u125 Z3251 125)⟩,⟨⟨(R u1 Z386 1),Z4116,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1318 u89 89) u122 122),Z2374,Z3508⟩,⟨(R u70 Z664 70),Z1492,Z2710,Z3763⟩,⟨Z882,(R u65 Z1673 65),Z2859,Z3918⟩⟩,⟨⟨⟨Z161,(R Z4036 u100 100),Z161,Z161⟩,(R u71 Z1142 71),(R (R Z2168 u105 105) u122 122),Z3317⟩,⟨⟨Z453,Z4152,Z453,Z453⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2439 48),Z3564⟩,⟨(R u7 Z704 7),Z1534,Z2759,Z3827⟩,⟨(R u115 Z928 115),Z1744,(R u57 Z2922 57),Z3945⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4059,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,(R u44 (R Z2247 u43 43) 44),Z3375⟩,⟨(R u107 Z510 107),Z1415,Z2579,Z3614⟩,⟨Z760,Z1553,Z2790,Z3866⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1901 u69 69),(R (R Z3104 u108 108) u122 122),Z3975⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4093,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u29 Z1223 29) 57),(R u48 Z2332 48),Z3441⟩,⟨(R u29 Z590 29),(R u29 Z1445 29),(R u115 Z2674 115),Z3701⟩,⟨(R u65 Z830 65),(R (R Z1613 u28 28) u64 64),Z2814,Z3897⟩,⟨Z1043,(R u7 Z1974 7),(R u125 Z3187 125),Z3993⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476860 ok2476860)
