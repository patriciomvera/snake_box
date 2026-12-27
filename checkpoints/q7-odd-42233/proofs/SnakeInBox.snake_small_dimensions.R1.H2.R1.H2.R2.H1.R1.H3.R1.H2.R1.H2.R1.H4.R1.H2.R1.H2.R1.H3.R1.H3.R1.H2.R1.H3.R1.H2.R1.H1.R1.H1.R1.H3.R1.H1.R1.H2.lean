import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2476895 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (lf 7315234859) (lf 14027448523) (lf 132507057873069)) (node (node (lf 927837191354318982) (lf 15033171973) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 14967005335) (lf 974947)) (node (node (lf 120407194820755) (lf 16912621692) (lf 120407194820755) (lf 120407194820755)) (lf 17114325175) (lf 121510733455565) (lf 17249067257)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 1695943) (lf 9445746396616225063072) (lf 3244331))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 101553310987325458780586000) (lf 9298240007368015970476)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 104465887019158) (lf 66526963769369) (lf 2097401)) (node (node (lf 12684894365) (lf 98967321215016) (lf 12684894365) (lf 12684894365)) (lf 1153025970829394080) (lf 9298154428528259072156) (lf 3227907)) (node (node (lf 8412526040113556504708) (lf 131956697071716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 58829040083011) (lf 130307497435301) (lf 3391803))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819226791) (lf 6107586579) (lf 17114734831)) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228358171) (lf 52232909905947) (lf 1711436586065690684)) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (lf 46734412128323) (lf 123710025195679) (lf 3162383)) (node (lf 6715398561535624495238) (lf 1053962173398221003) (lf 59930565173291) (lf 3457353))) (node (node (node (lf 918828892453732484) (lf 1187845) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855234388183685070992) (lf 12544182333624451366932) (lf 1657386792662171696)) (node (node (lf 12282224791) (lf 13422960712) (lf 12282224791) (lf 12282224791)) (lf 12685058221) (lf 68725718605909) (lf 14093884496544902398014)) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (lf 125908377215173) (lf 53332689952801) (lf 3277083)) (node (lf 1400875) (lf 15906480331) (lf 68726792478821) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 13893198023) (lf 139104127639757)) (node (node (lf 401425) (lf 15704342533) (lf 401425) (lf 401425)) (lf 99517816152213) (lf 118761350283414) (lf 811091)) (node (node (lf 2214830107) (lf 12080021528) (lf 2214830107) (lf 2214830107)) (lf 140200551833759) (lf 139103053766813) (lf 17249050873)) (node (node (lf 88253503491431971867082756) (lf 128657491050586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 99135164195684672269221896) (lf 7181459523) (lf 3522863))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (lf 7449485359) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 12013723795) (lf 12214255623) (lf 12013723795) (lf 12013723795)) (lf 3691421737) (lf 14564368585) (lf 8389615723)) (node (node (lf 14832607389) (lf 119858042454056) (lf 14832607389) (lf 14832607389)) (lf 5033730115) (lf 69825498701915) (lf 3449251)) (node (node (lf 30239724216359) (lf 131957099724906) (lf 30239724216359) (lf 30239724216359)) (lf 12175256455500821782594) (lf 129757741613220) (lf 3350935))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (lf 26941189365801) (lf 14295916691) (lf 140203907735727)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 11585104751533025017898) (lf 122610379350219) (lf 141304224653533)) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (lf 55531042054213) (lf 140202833862863) (lf 3293455)) (node (lf 26940786647049) (lf 6241755211) (lf 109412288176133265261609002) (lf 3244363))) (node (node (node (lf 385055) (lf 11274616837) (lf 385055) (lf 385055)) (lf 3557187619) (lf 121510599237829) (lf 141303419363565)) (node (node (lf 2214797333) (lf 14630920282) (lf 2214797333) (lf 2214797333)) (lf 16980091037) (lf 53332555767885) (lf 141304358887615)) (node (node (lf 87650737709102135901454371) (lf 125357748158536) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670170696942895236) (lf 12986944728738332016672) (lf 3277089)) (node (lf 7181033515) (lf 14832738501) (lf 68726792478765) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 16040845519) (lf 132507057823917)) (node (node (lf 1450129) (lf 16644087928) (lf 1450129) (lf 1450129)) (lf 99517749035156) (lf 53332287332425) (lf 1728691)) (node (node (lf 4093911069) (lf 14630469656) (lf 4093911069) (lf 4093911069)) (lf 17248542897) (lf 139103322218701) (lf 17249018097)) (node (node (lf 125906229436579) (lf 139652607492186) (lf 125906229436579) (lf 125906229436579)) (lf 114912455614661) (lf 59930162520101) (lf 3424565))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 8120623145) (lf 16711885001) (lf 8523833435)) (node (node (lf 6375612447) (lf 131952670539816) (lf 6375612447) (lf 6375612447)) (lf 13356277955) (lf 69825364451407) (lf 3383707)) (node (node (lf 100616656707747) (lf 136355548954736) (lf 100616656707747) (lf 100616656707747)) (lf 120410416455883) (lf 1949862) (lf 3227973))) (node (node (node (lf 1286289) (lf 3539325) (lf 1286289) (lf 1286289)) (lf 11879702701) (lf 14698569923) (lf 140203773485263)) (node (node (lf 1237015) (lf 1187864) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 999920078253801626) (lf 140754468700348)) (node (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (lf 112713432342723) (lf 14967070879) (lf 3227925)) (node (lf 92919941079177) (lf 7315529805) (lf 130857723322538) (lf 3211601))) (node (node (node (lf 1433745) (lf 12214255621) (lf 1433745) (lf 1433745)) (lf 417827) (lf 990910679573217476) (lf 132507057660081)) (node (node (lf 1946378259) (lf 15302008932) (lf 1946378259) (lf 1946378259)) (lf 1564735) (lf 68725987057693) (lf 140754602934462)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 1468216364241534982) (lf 141302345490593) (lf 3309861)) (node (lf 129204227498147) (lf 1695823) (lf 68727060930637) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 5570207763) (lf 1187847) (lf 5570207763) (lf 5570207763)) (lf 93696104730988573316399126) (lf 48933972287513) (lf 8523800631)) (node (node (lf 10537361557) (lf 16107044888) (lf 10537361557) (lf 10537361557)) (lf 17248428193) (lf 9298167940976811344076) (lf 3162371)) (node (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (lf 936859236700815496) (lf 1603340847750594596) (lf 3473719))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 6107603027) (lf 13503584176538449985582)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (lf 8120606745) (lf 1117015867454554312) (lf 1007707)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (lf 945866985711370435) (lf 12913288357382577569822) (lf 3244301)) (node (node (lf 12282306727) (lf 139654620758136) (lf 12282306727) (lf 12282306727)) (lf 129207314800843) (lf 1925227) (lf 3342663))) (node (node (node (lf 1679493) (lf 3441023) (lf 1679493) (lf 1679493)) (lf 11879686313) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 10256632915856606773254) (lf 12080783412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8389107757) (lf 53332555817045) (lf 69826975096895)) (node (node (lf 15100813471) (lf 128655075131446) (lf 15100813471) (lf 15100813471)) (lf 125907840311491) (lf 17114587295) (lf 3424537)) (node (lf 792726454291169416) (lf 100344827939109294114947140) (lf 1941613) (lf 3424597))) (node (node (node (lf 1695879) (lf 14227767301) (lf 1695879) (lf 1695879)) (lf 12148170899) (lf 14564352199) (lf 9445818464107209818288)) (node (node (lf 10404368998033204142098) (lf 16107315312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216672815) (lf 123709890978005) (lf 141304359002353)) (node (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 13893181639) (lf 8302034753247350751392) (lf 3424553)) (node (lf 128654538793122) (lf 5302214727) (lf 110016382146554406048989228) (lf 3490145))))) (node (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (lf 3288703013) (lf 14027448519) (lf 139104127639781)) (node (node (lf 1187857) (lf 15033475168) (lf 1187857) (lf 1187857)) (lf 33538661834773) (lf 14966907031) (lf 974931)) (node (node (lf 86871888846994) (lf 17046683665) (lf 86871888846994) (lf 86871888846994)) (lf 17114325167) (lf 139103053766869) (lf 17249067249)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 1646665) (lf 7181475939) (lf 3309867))) (node (node (node (lf 1122437) (lf 3506545) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 101553901283135817486237712) (lf 9298226494919463764140)) (node (node (lf 12013707411) (lf 11275395112) (lf 12013707411) (lf 12013707411)) (lf 100617260679318) (lf 66526426767385) (lf 17181909208)) (node (node (lf 14832378013) (lf 100066832859176) (lf 14832378013) (lf 14832378013)) (lf 140750240481440) (lf 9298167940976408625308) (lf 3326211)) (node (node (lf 8412526040113757855876) (lf 136354743648356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 58829979623499) (lf 15839568068) (lf 3440955))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (lf 16040452263) (lf 1745107) (lf 16175194319)) (node (node (lf 99516339626131) (lf 16643981319) (lf 99516339626131) (lf 99516339626131)) (lf 4094058539) (lf 104576584825608357357961290) (lf 1711436586065559612)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 55531042021443) (lf 15101321423) (lf 3211535)) (node (lf 1384489) (lf 1679437) (lf 61030076801099) (lf 3490121))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 1466419) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 819742003734659206) (lf 14227767313) (lf 819742003734659206) (lf 819742003734659206)) (lf 12685058205) (lf 51133398294557) (lf 14093884496544365527102)) (node (node (lf 6644080675) (lf 116561655005256) (lf 6644080675) (lf 6644080675)) (lf 125908377247941) (lf 12986944728738600517712) (lf 3490077)) (node (lf 58827026571307) (lf 14027432133) (lf 59930565189709) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 16040714443) (lf 139104127639725)) (node (node (lf 663569) (lf 16107044869) (lf 663569) (lf 663569)) (lf 103915996881045) (lf 122060287819926) (lf 811059)) (node (node (lf 4093878299) (lf 12214255640) (lf 4093878299) (lf 4093878299)) (lf 1144019320927797406) (lf 123709890928845) (lf 141304224686305)) (node (node (lf 88255274378863047984037892) (lf 131956025983066) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12101460469257547055112) (lf 7181459491) (lf 3211569))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 4228243499) (lf 132506252353741) (lf 62129856929871)) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (lf 3691421721) (lf 16711885013) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 123156577386536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6644342851) (lf 53332690034719) (lf 3482023)) (node (node (lf 10846892702916925472774) (lf 136355146301546) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12175328513094859710530) (lf 129757741613220) (lf 3547567))) (node (node (node (lf 630813) (lf 3441021) (lf 630813) (lf 630813)) (lf 62125695688745) (lf 1794259) (lf 17114718443)) (node (node (lf 810733704834072708) (lf 17046683655) (lf 810733704834072708) (lf 810733704834072708)) (lf 11585104751533025017882) (lf 120410684874907) (lf 139104127525053)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 55531042086981) (lf 140202833862815) (lf 3326223)) (node (lf 2751766537) (lf 7315497035) (lf 109412288176132714901618730) (lf 3342667))) (node (node (node (lf 647199) (lf 11275378728) (lf 647199) (lf 647199)) (lf 450611) (lf 121510599237781) (lf 132507192107217)) (node (node (lf 84628054144109948558278664) (lf 15033171985) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100905971885) (lf 68725987057749) (lf 141304358756543)) (node (node (lf 11208532131) (lf 128656283091016) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 12986944727638820388896) (lf 3391779)) (node (lf 7181000739) (lf 15906480325) (lf 68727060930661) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 1712209) (lf 139104396091597)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 846776247694688404) (lf 66526963769429) (lf 1720498)) (node (node (lf 4093878293) (lf 15033171992) (lf 4093878293) (lf 4093878293)) (lf 12685025441) (lf 139103322218653) (lf 17249018081)) (node (node (lf 99517413531813) (lf 125359358771296) (lf 99517413531813) (lf 99517413531813)) (lf 119310502125765) (lf 55531981545509) (lf 3506485))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 8855446076609906966672) (lf 69826438324303)) (node (node (lf 46730922074131) (lf 14630469639) (lf 46730922074131) (lf 46730922074131)) (lf 8120623129) (lf 123709622493385) (lf 1040507)) (node (node (lf 4228112411) (lf 136350717116456) (lf 4228112411) (lf 4228112411)) (lf 13624713411) (lf 69825364451359) (lf 3227913)) (node (node (lf 11342766243) (lf 138554572243056) (lf 11342766243) (lf 11342766243)) (lf 120410282221763) (lf 1622182) (lf 3342661))) (node (node (node (lf 1417361) (lf 3359103) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 14698569875) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 11274616849) (lf 30238650343447) (lf 30238650343447)) (lf 4094074925) (lf 990912328639266970) (lf 139104060407996)) (node (node (lf 53328528777241) (lf 119858981978166) (lf 53328528777241) (lf 53328528777241)) (lf 117111478853827) (lf 140202699612367) (lf 3277077)) (node (lf 97318121824393) (lf 6241755205) (lf 1071986469458493610) (lf 3342673))) (node (node (node (lf 1695889) (lf 12214902838) (lf 1695889) (lf 1695889)) (lf 417811) (lf 990910679573217428) (lf 1153054011731837136)) (node (node (lf 6107144219) (lf 15704342545) (lf 6107144219) (lf 6107144219)) (lf 8523341879) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 12013854883) (lf 139651399532616) (lf 12013854883) (lf 12013854883)) (lf 13490512067) (lf 123709890961617) (lf 3211559)) (node (lf 129204361715875) (lf 5436465227) (lf 68727060930605) (lf 3408225)))) (node (node (node (node (lf 73733) (lf 3408241) (lf 73733) (lf 73733)) (lf 12684992677) (lf 53331750395977) (lf 9298240007368016167116)) (node (node (lf 5570256915) (lf 1187975) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 66526426865689) (lf 2039929)) (node (node (lf 12684861595) (lf 16643981336) (lf 12684861595) (lf 12684861595)) (lf 104466222547104) (lf 8265136760400524181660) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 138553498501216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 972888033719779464) (lf 1603336999258325028) (lf 3178809))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 5704933443) (lf 16175194347)) (node (node (lf 46732801155093) (lf 15301640199) (lf 46732801155093) (lf 46732801155093)) (lf 8120508441) (lf 1794139) (lf 2072701)) (node (node (lf 10805829783) (lf 109963242962996) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 15101321435) (lf 3260685)) (node (node (lf 11745419427) (lf 139654889193596) (lf 11745419427) (lf 11745419427)) (lf 129207314768067) (lf 61030211084387) (lf 3375433))) (node (node (node (lf 1417373) (lf 3473791) (lf 1417373) (lf 1417373)) (lf 132503030833321) (lf 46734814781461) (lf 1974385)) (node (node (lf 100615985488019) (lf 12214255633) (lf 100615985488019) (lf 100615985488019)) (lf 8389107741) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 15100813469) (lf 131953610063926) (lf 15100813469) (lf 15100813469)) (lf 125908377182403) (lf 9371954918371161129118) (lf 3162395)) (node (lf 92919873962120) (lf 14027432139) (lf 62129722712165) (lf 3473749))) (node (node (node (lf 1433759) (lf 14228168788) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 14564352151) (lf 1153054011731607728)) (node (node (lf 87421711769747) (lf 16643981329) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672799) (lf 123709890977997) (lf 17249067261)) (node (node (lf 29139809902627) (lf 128657088397396) (lf 29139809902627) (lf 29139809902627)) (lf 1646791) (lf 9445746397716005191840) (lf 3522857)) (node (lf 1417261) (lf 7449731147) (lf 132507057873125) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 14966989007) (lf 130307900350669)) (node (node (lf 139273) (lf 15301640197) (lf 139273) (lf 139273)) (lf 11363464594523139899412) (lf 122060287918278) (lf 1007715)) (node (node (lf 119857371906203) (lf 17046839422) (lf 119857371906203) (lf 119857371906203)) (lf 17114325151) (lf 121510733455517) (lf 17249067233)) (node (node (lf 55528894308389) (lf 123159932829786) (lf 55528894308389) (lf 55528894308389)) (lf 44535120437257) (lf 6778806339) (lf 3457325))) (node (node (node (lf 1220741) (lf 3539313) (lf 1220741) (lf 1220741)) (lf 3288719403) (lf 132505178595529) (lf 9298240007367613317292)) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (lf 104465886920854) (lf 12691900403601361141784) (lf 2040024)) (node (node (lf 12684861589) (lf 109962437656616) (lf 12684861589) (lf 12684861589)) (lf 140750106263712) (lf 1826911) (lf 3350935)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 58829979639883) (lf 15839568036) (lf 3506491))) (node (node (node (lf 368657) (lf 3375485) (lf 368657) (lf 368657)) (lf 16040583343) (lf 14698586323) (lf 16175194287)) (node (node (lf 117108525670547) (lf 16644104312) (lf 117108525670547) (lf 117108525670547)) (lf 4228276267) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 128654940913716) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 17114603743) (lf 3244303)) (node (lf 3288670247) (lf 5436448843) (lf 61030076801067) (lf 3162443))) (node (node (node (lf 385041) (lf 196613) (lf 385041) (lf 385041)) (lf 3691421747) (lf 12544200349672429617172) (lf 1657386792661942320)) (node (node (lf 2214797335) (lf 14228267092) (lf 2214797335) (lf 2214797335)) (lf 16980091061) (lf 68725718605901) (lf 14093884494345342271550)) (node (node (lf 2886000675) (lf 119860189937736) (lf 2886000675) (lf 2886000675)) (lf 7822338331541218279556) (lf 12986944728738600517664) (lf 3178785)) (node (lf 3020251171) (lf 14832771277) (lf 59930565189677) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 14966972615) (lf 139104396091621)) (node (node (lf 1187977) (lf 16107217008) (lf 1187977) (lf 1187977)) (lf 103366241173668) (lf 122059885166742) (lf 679987)) (node (node (lf 6241361947) (lf 13422362648) (lf 6241361947) (lf 6241361947)) (lf 12819341473) (lf 139103322218709) (lf 17249050865)) (node (node (lf 99517145063587) (lf 136354072559706) (lf 99517145063587) (lf 99517145063587)) (lf 12101460473106039095304) (lf 1876069) (lf 3375413))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (lf 7449468971) (lf 132506252353737) (lf 62129856929839)) (node (node (lf 7748434236364146507923) (lf 13422362631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120623157) (lf 15101272265) (lf 1024123)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 5570650179) (lf 69825498701903) (lf 3514795)) (node (node (lf 10846928735012546469894) (lf 138554169589866) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12175328519692063694914) (lf 16040648871) (lf 3178821))) (node (node (node (lf 630829) (lf 3473789) (lf 630829) (lf 630829)) (lf 62125695672361) (lf 1728707) (lf 16040943823)) (node (node (lf 954848892909928580) (lf 17046757502) (lf 954848892909928580) (lf 954848892909928580)) (lf 11585104750432842235930) (lf 999920078253867210) (lf 140754468831452)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 97926681079912863791333380) (lf 14967070927) (lf 3522835)) (node (lf 10920688686960707141640) (lf 5436448837) (lf 131407546245323) (lf 3457357))) (node (node (node (lf 9961593105864873607174) (lf 12080021509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 1269787) (lf 15033573472) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 53332555767837) (lf 140754603065566)) (node (node (lf 11476967587) (lf 131954818023496) (lf 11476967587) (lf 11476967587)) (lf 8412670172896167501956) (lf 123710025212121) (lf 3457315)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 62129722662989) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 1812111379) (lf 17046683653) (lf 1812111379) (lf 1812111379)) (lf 103366241058964) (lf 53332287332377) (lf 8523817079)) (node (node (lf 6241361941) (lf 15301640216) (lf 6241361941) (lf 6241361941)) (lf 17248526513) (lf 139103053717709) (lf 17248952545)) (node (node (lf 125905692598437) (lf 128657893703776) (lf 125905692598437) (lf 125905692598437)) (lf 119311039013063) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 8855446076609772716176) (lf 69826438324271)) (node (node (lf 46731190509587) (lf 14630838362) (lf 46731190509587) (lf 46731190509587)) (lf 3557105689) (lf 136904298930389) (lf 8255266907)) (node (node (lf 6375596059) (lf 138549740404776) (lf 6375596059) (lf 6375596059)) (lf 14161584323) (lf 12913153249393756454942) (lf 3178765)) (node (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (lf 129207314784459) (lf 15973531814) (lf 3162439))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (lf 132503030849705) (lf 1744981) (lf 17114718415)) (node (node (lf 30238650327059) (lf 11275477032) (lf 30238650327059) (lf 30238650327059)) (lf 4094074909) (lf 999919527894007962) (lf 1153060608667254972)) (node (node (lf 10625473221738958618640) (lf 123157516910646) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 125907571876035) (lf 140202699612319) (lf 3211543)) (node (lf 792726454291169416) (lf 7315497029) (lf 129758144315562) (lf 3375445))) (node (node (node (lf 1302663) (lf 13422362629) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 972894631594852500) (lf 1153054011731837104)) (node (node (lf 6107160603) (lf 15704662122) (lf 6107160603) (lf 6107160603)) (lf 8523341871) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (lf 13490512067) (lf 141302345474265) (lf 3227943)) (node (lf 95669055742114) (lf 6376005711) (lf 68726792429645) (lf 3440993)))) (node (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (lf 15906218149) (lf 62128917192781) (lf 9298240007368016167084)) (node (node (lf 82814444134824463330082835) (lf 196615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 66526963769417) (lf 206716307161176)) (node (node (lf 14832345243) (lf 16912449560) (lf 14832345243) (lf 14832345243)) (lf 140750240579760) (lf 9298167940976811344028) (lf 3195139)) (node (node (lf 8412490009117514285188) (lf 139653010145376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 972891882211819656) (lf 13134568224772871192612) (lf 3227961))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 5704933395) (lf 132507192090831)) (node (node (lf 46732801187861) (lf 15704342535) (lf 46732801187861) (lf 46732801187861)) (lf 1405189058061467672) (lf 51133398278171) (lf 68726792364093)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 46734143692867) (lf 123710025195727) (lf 3293453)) (node (lf 12282290339) (lf 981897982156300482) (lf 61030211084331) (lf 3408201))) (node (node (node (lf 1679517) (lf 3506559) (lf 1679517) (lf 1679517)) (lf 16174686381) (lf 12544200349672429731908) (lf 62129856946257)) (node (node (lf 10671546515) (lf 12215001142) (lf 10671546515) (lf 10671546515)) (lf 68723570810925) (lf 53332555816989) (lf 14093884496544902529118)) (node (node (lf 1008894837821505680) (lf 136351656640566) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 117111747322053) (lf 1843297) (lf 3195163)) (node (lf 96768366002312) (lf 13758980293) (lf 68727060930667) (lf 3490133))) (node (node (node (lf 1695903) (lf 14630469637) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 14967054535) (lf 1153054011597390000)) (node (node (lf 120407194837147) (lf 16644186232) (lf 120407194837147) (lf 120407194837147)) (lf 12819292335) (lf 139103322218715) (lf 141304358969585)) (node (node (lf 55528088969251) (lf 131955623329876) (lf 55528088969251) (lf 55528088969251)) (lf 13893165251) (lf 9445746397716005126304) (lf 3162411)) (node (lf 3288703019) (lf 7449731143) (lf 139104396091627) (lf 3375461))))) (node (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 16040730831) (lf 130307900350637)) (node (node (lf 270353) (lf 15301910628) (lf 270353) (lf 270353)) (lf 103915996995749) (lf 122060287918230) (lf 1007699)) (node (node (lf 1286173) (lf 11274616856) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 139103053766861) (lf 141304224751857)) (node (node (lf 55528894341157) (lf 125358956118106) (lf 55528894341157) (lf 55528894341157)) (lf 12101460473106039095364) (lf 6778806307) (lf 3522861))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 132506252353743) (lf 1957999)) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 15101272277) (lf 8523849851)) (node (node (lf 14832345237) (lf 116559507521576) (lf 14832345237) (lf 14832345237)) (lf 4765294659) (lf 53332690034767) (lf 3416479)) (node (node (lf 30239321546787) (lf 139653278580836) (lf 30239321546787) (lf 30239321546787)) (lf 58829979607107) (lf 15369535652) (lf 3522875))) (node (node (node (lf 630801) (lf 3391869) (lf 630801) (lf 630801)) (lf 1450033) (lf 14295916739) (lf 140203907735759)) (node (node (lf 117110136283283) (lf 16912449543) (lf 117110136283283) (lf 117110136283283)) (lf 4228276251) (lf 104576584816600607743361050) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 131953475846196) (lf 12819095703) (lf 12819095703)) (lf 55530505183301) (lf 15101321375) (lf 3260687)) (node (lf 3288670245) (lf 5167996997) (lf 109412288176133265261609034) (lf 3195211))) (node (node (node (lf 647185) (lf 1089560) (lf 647185) (lf 647185)) (lf 434227) (lf 121510330785941) (lf 1657386792527724592)) (node (node (lf 18143619751945) (lf 14630469649) (lf 18143619751945) (lf 18143619751945)) (lf 16980091053) (lf 68725718605853) (lf 115457101795695841518534718)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 8412634141899923931268) (lf 12986944728738600452128) (lf 3211553)) (node (lf 7181017131) (lf 15906513101) (lf 68726792478797) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651620) (lf 16040714439) (lf 132507057823949)) (node (node (lf 1319057) (lf 16643981317) (lf 1319057) (lf 1319057)) (lf 103366241173652) (lf 1777753) (lf 13651140118577370775602)) (node (node (lf 2214830101) (lf 14227767320) (lf 2214830101) (lf 2214830101)) (lf 17248542909) (lf 123709890928797) (lf 17249050849)) (node (node (lf 125905424130211) (lf 138553095848026) (lf 125905424130211) (lf 125905424130211)) (lf 12101460473106039078920) (lf 59930162520133) (lf 3391797))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (lf 7449600047) (lf 8265082710607389065360) (lf 69826572574799)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 3691323417) (lf 16711950553) (lf 8523833451)) (node (node (lf 4228128799) (lf 128654135607336) (lf 4228128799) (lf 4228128799)) (lf 6644392003) (lf 69825498701855) (lf 3547567)) (node (node (lf 10846928735012479320070) (lf 139653681234026) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 113813212455107) (lf 1949894) (lf 3195205))) (node (node (node (lf 9887797121271134814212) (lf 3506557) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11215841098488869093392) (lf 1728659) (lf 16040943791)) (node (node (lf 954862087519248516) (lf 196625) (lf 954862087519248516) (lf 954862087519248516)) (lf 11585104751532353863706) (lf 999920078253867162) (lf 140754468831420)) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (lf 97926681115943859833552900) (lf 17114587355) (lf 3178773)) (node (lf 97318121824421) (lf 6241787981) (lf 130857723322570) (lf 3178833))) (node (node (node (lf 1302673) (lf 12080685108) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 121510330671253) (lf 141303419363537)) (node (node (lf 2080612379) (lf 15301640209) (lf 2080612379) (lf 2080612379)) (lf 1135011022027194524) (lf 68725987057741) (lf 140754603065534)) (node (node (lf 12013838499) (lf 136352864600136) (lf 12013838499) (lf 12013838499)) (lf 1630279) (lf 141302345490653) (lf 3227941)) (node (lf 129204361732267) (lf 8707854109071898132676) (lf 62129722662957) (lf 3342687)))) (node (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 3422724115) (lf 17046741118) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 66526426865737) (lf 8121147447)) (node (node (lf 85837127663781805736280084) (lf 15704342552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17248526497) (lf 139103053717661) (lf 9482770506747171700960)) (node (node (lf 125906229469349) (lf 131956428636256) (lf 125906229469349) (lf 125906229469349)) (lf 7969930299079227113608) (lf 1603340847750594628) (lf 3424567))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 1728595) (lf 13503521126143666798638)) (node (node (lf 46732801122323) (lf 15033171975) (lf 46732801122323) (lf 46732801122323)) (lf 8120606761) (lf 136903762026697) (lf 1007723)) (node (node (lf 6375596055) (lf 139649252048936) (lf 6375596055) (lf 6375596055)) (lf 13624729795) (lf 12913288357932668928030) (lf 3195149)) (node (node (lf 11745435815) (lf 138555109113976) (lf 11745435815) (lf 11745435815)) (lf 120410416439491) (lf 15973531814) (lf 3227975))) (node (node (node (lf 1286277) (lf 3408255) (lf 1286277) (lf 1286277)) (lf 16174686383) (lf 48933972369429) (lf 17114718383)) (node (node (lf 10256524826167014998022) (lf 12080021521) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8389107765) (lf 1810525) (lf 2089087)) (node (node (lf 10805829789) (lf 125356540198966) (lf 10805829789) (lf 10805829789)) (lf 117111747289283) (lf 17114587343) (lf 3227927)) (node (lf 96768366002340) (lf 7315628109) (lf 130857655943338) (lf 3391829))) (node (node (node (lf 1433735) (lf 13422862408) (lf 1433735) (lf 1433735)) (lf 12148170915) (lf 990909030104334484) (lf 1085498367919390896)) (node (node (lf 6107127827) (lf 16107044881) (lf 6107127827) (lf 6107127827)) (lf 8523341855) (lf 105180088500219139439820828) (lf 141304359002361)) (node (node (lf 801734203301724323) (lf 123159530176596) (lf 801734203301724323) (lf 801734203301724323)) (lf 13893181639) (lf 9445746397716005191888) (lf 3408169)) (node (lf 128654538801323) (lf 7449747535) (lf 68726792429613) (lf 3473761)))) (node (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (lf 15906349229) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 10134659219) (lf 1105944) (lf 10134659219) (lf 10134659219)) (lf 104465887019174) (lf 53332287234073) (lf 17181909208)) (node (node (lf 10805813397) (lf 17046683672) (lf 10805813397) (lf 10805813397)) (lf 140750240579744) (lf 9298167940976811278492) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 128658162139236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1663051) (lf 1603340847750348836) (lf 3359035))) (node (node (node (lf 756683911430455428) (lf 3506553) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452267) (lf 6107586627) (lf 132507192090799)) (node (node (lf 83417800140907063963435012) (lf 16107044871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228358187) (lf 52232909905995) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (lf 55530236715075) (lf 140202833862875) (lf 3326221)) (node (lf 12282355879) (lf 1053955576194228418) (lf 59930565173323) (lf 3424585))) (node (node (node (lf 1679533) (lf 3539327) (lf 1679533) (lf 1679533)) (lf 16174686377) (lf 12544200349672429731860) (lf 1657386792662171728)) (node (node (lf 12282159251) (lf 13422362641) (lf 12282159251) (lf 12282159251)) (lf 68723570810909) (lf 51133398294605) (lf 14093884496544902529086)) (node (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (lf 125907840344261) (lf 53332690018385) (lf 3244315)) (node (lf 96768365985928) (lf 14832738507) (lf 62129722712109) (lf 3277145))) (node (node (node (lf 1695919) (lf 14630821978) (lf 1695919) (lf 1695919)) (lf 819754100241744018) (lf 14564253847) (lf 1007735)) (node (node (lf 120407060603027) (lf 16912449553) (lf 120407060603027) (lf 120407060603027)) (lf 12819292319) (lf 123709890977949) (lf 141304358969569)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (lf 1630403) (lf 9445746397715736690848) (lf 3195179)) (node (lf 3020251173) (lf 7449862223) (lf 132507057873101) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2476895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180c2ea869304f607d25a0c90511ca14945a086b312091ede3db806c96831a645a188fd09261a745a088348e531ca434e4b438d322cfc470856f0fe22d06398885315152cfe049808d06f612c41ce4b3d89621a922b7c491083e158a2b6c56d0ade2cf435188fc8f2f20ec3cb4b3d967a236415c88d0967b15bc59d89ff8122023c4ff4b3b80aa0144291853b0a412ce60fa85d6966f014c431816f033520e636583208e531ca441c4b3586921172599c091011a2b62598c6290db92cbe2298102950b160c2ed8629150a1662580c5e116021c1c4804b2d8d061a72553caa70b312cae25588fc96532aac47e4b27837a16da592c1bd0b652c8e42987310ffa1662590c5830b312c7e1df84d4963b1be43674a2595ce0d245124af591ea2bec3938af511fa206c35087130e0223b44828b1d0e2223e258ec5db0c52197c20f8b1c9387270c4004b1d8962238258dc27505192c6620f865e962f107c3334af5891e2bec393883702f22bd4587cb0f11a92bd6048808d0d3a1a5c57a4347868e165a58ac70b0da92c4e35485e10d812c461bf8338961f0aec4684afb95f62342583c43b087a275257dcafb11aa2c1c15d88fc961b09dc13c80189617160c2f1834b0b2d2c260288863051a0a5413c80cc960f1ffc47a858315f2165c2ec85e10bb6240457e88f8960b1c1c3504b0389562392580c093012217642ed8ae495ff22644308083016602e44ea4afd81260244383867c95f705e4048808d03bd2be625884ab11c20d244724af78b06176c2cb4af591ba06e40ea471d90861c723a1c2b311a1172e3a1806c8797172c2e483cb07512bce2ed8ae68e6b1cd40274af1855a23724e2c9c510712bbe16b86c295db07740dc88dc95d706e414f4ae98176117a573c3490b2d1c6e16b86c08e331c6c38c4ae58cfa23e2571c301064529262cb89c5100120562258a488c6f01b431b87490fda2052570c1e703d6131426180f301ee0e9c1d189d48f8b21043e24adf86660f741b54add888a133a520c70d15ba1f743098a4095bb1b44367851714d929be2158a6e95b702a40714ad9837207723eec2e90fb92b5e1f383e30b452b5622584430a412b4e32281bb0b612b3e5678ad18a22185c3664acf948a1b3436785130fb92b364f083bc95971bb4378830513c52a761c08a9c95930fb403085130c452b1e1f48364958b11341bf8ac50b5e1234322864301c20202562c01706fe16bc2d9864503812b0e2578992958312c42578966957f191433d4abb811e024c47684af0afd186655b86170c322aea55ecab70c2a184c55dc9d900c22ae617486d0956f1b3436782e713b12ad62558982956704ec0a3832093b314244ec4ab186021bc2557c2e5051d2ab61bc85ae95571a5434e4a5582460fb452a4aa984be0c72553c9df0d392a9612c81de954720dc34e4aa190b22a7e527869c8f8320843e04a9d8c8616ba54dc5d90b452a660de82a2952f288441b4a9584360182549c73110a61b9a548c6bf151f287442243f787ea0fda546c253063529f6010801d14f92a2e17986e08e97097c18d472580da1c943a54a8985ae0b2a543c41f0ad12a1653b86dc950721543dd4a5988962962540c2770d2529fe3eb88490fe529f6275846494f7183c030477b85ca1b42397c72f0ef529e62fd86768ef320ec3bc4a77943a1ff253aca2513e929ce1b085a294e3184c33e4a6f8c1e19f2536c61314a929ae4e187d894d306e42d84a678aae299632a86ec94c70dec2d74a61837227f252fc6dd14bb28743f84a5b84820202394c7290fe90fde1fb86dc8f1f21243c74a598a76121a52bc8490ffd295630a806094a70dec2454a518a160d742384a4f8e5220e23adc8410eb5293637083ff0dbd1d76421875c9497097c1914a498a9a0ee426a4a478a76133a1abc35708e1291630c806094871c043504a418a2a1b3251fc837147b21244234a3b895e1c4c34f4a03804200745014a3989561a9251bc5290dc128d613a82a094670c041524a318886129c2a28486945f15442464a2d84be0c92515c6270b6128a61dd84d4944f183433e47dd85ce0182396c72d0fb928962308803900620843ed4a238f7a288642487d6943f20d450ec85510a5286e41c883b103928662a7848c942f136c3614a1584fa09ec00c477590661dd2509c7090d411e7e398879e94231bec3664a0f86f62802506c4ab0d3d1f0e39687c29417180c3674a098e221a82503c37b0b65281603683710f6f1d1441987b6940710e42304a01888612a424449ff85ca0c924fec275054527ee37d89f985ca1b3a4fbc3e900c127d61a4859a88db0d8c236829305c60b8403049e187be27824f9c4430956121a4f8c7c510821eb24f7c5a70b4a0fac308806093db169c2d283eb06c9278e20789e293d7160c2ed85c893d318ec2eb49e78d2a1b7a4f2c5830bc2171a403c855100d278e122808093c30f8436646478c8e1be437649df8ffe212441b49dd922602ec4a049c9939200124edc0af08bd1cae395880293b3141c03047438e861cde027871f8e3e1cda38cc7190009275e1dd85d493ab0014027871910821cd23cac8550f29274e305860900c127461dc85530999273e34c82f30dbd27361bd848493970d244b349c980da1c744218742938f1d0c03649c58d7e270e394884a93830ccc2e749bf836616ca4dec1b90b65) (q (ReplayFast.packedGroup 6 0x2f660ad832497af17f436744078cea101c33e4bd588961212406c82110191e4641d8790901321244044bd3885615f252ac6cf14aa1b425e8c5ff0c0201823a0c74100d92f3e2a286f0979b0e341c78327069d2f2e27882df0d852f2617d8bc78a5e1b8239ec04f0fda1cf25e2c6890b2d2f0e3548bc18bba1b025dfc4db12e92ef633a83e70cf5207e40f88210fed2e7e5cf865e8f17056c190471f8d4e1b0238ec71d0009093e127804f0e3e1e2a3d8c8330f611ebe42187ae977702943494bb98bb625ea5dbc627176b0dbc2d74bb3968e19825d8c6ab09b61afa5d7c64b0de92eb631386f4943f14a450f4bab8a4a1b725d4c37309092e9e2a786f4974b112c3494ba385a21b025d0c715085a19ea5cfc6c114f728f440d461d8c2229ea30dc61b00be18725cec6a913d51ed642087b4973709ac17982ca973306f41534b9780ba016c30f4b95899a087c08d89e100c12e4e42587f509e21b0c088856496972d2c4e74b918a2e14540304b8f8a22144c0304b8d85220a3409280cc93db27b45c5c0290b4d2e261f3842e905320a43474b87831e16925c2ca230715296e01b8a5a97070094014847496fb124421c8b3496cf12c434f4b0d828e12323a0c8410e812bee19983be95f300940148476902321044084abb88ba200c2cd4a838d52178435f4a798d4e1afa50ac86311362c324f9c093012218ec53c48538bd60d24400c6bf14d611723ecc83b0fb10a6e41d880082eb1484264806f1136112c0ba848d0d262b6c14d85b282eb148422584c90d2605d45bb84d482eb1324290844b13e62bec47e8693142a237455d84b109fa23b42818091011e01c4037805310c601cc02a8337077e0d945be885302ea1b2c364857506160c82429c4b111c223e420f8073066e01541df836f091e189c32585cd120a168c35988f1139e2be44298a83070d2aee290844b0992121455d8a150d251d6641d8758942b2d9c5c18a1495771324290844b1576121a5c1c33709a927ce4f98afb11fa014402a84ab095e148a5bdc2ab11a1211e424884715dd27ce29084c90896121c4f98abb80de226c56d869293e72bec47e84c913e615743898aba93e72bec47e852108961324028886300aa148c25589f3090a037c5c180cb08ea0cc45bd4b838a422e062258b488f7f20ec3df4b5189522d425bfc0930122176433e417582ea1a4a5bec52108961324038805300e601541bf869316ee13541df85fd0c7605d62e8817503e92dee50a869296f31abc36f4b7780de01445bac0ab02052856431889b14292d9e037805104fa040a57dc5210896234457d82b9169223625b0c2b311b92d5e00a837f01c612325a9c86311362c34349483986160c6a2bac64b0dd914862648093011e014402a85751072146c5b0852090732dd426b84c911d215d428688ed16ce23f441c88f916ae2d4c4824b578a521a543938b5111c120e65b388fd16ea1434476857511d213245ab89050d621a542948a9f06f6238424e883896af1be45ab4a1f8d621a7450f86dc96eb15d42648093011e014402a851f0afe1d0c38988fc8e870244046874311ba234415d8ad911a92dce04980910bb2178433b863b11e92dc60d985b096df0bc414f4b6d8c522d2c5984b6b90b619945b4c821103d2d9e2ba86a496cb107c1c34b6383ea17525b0c70f0afd2a5e34e8a9708b92bf63068afc96bf024c048870d0cf92a7e22184848aeb13240288055153e15742ba8abb094e23f45aa852096bb065c2d347458e8a01b24e2c9c50d392d6e5a78b2b947e1a7254fc8e900a2015428d851f153e2caa5acc60d16392a7e54f890509922d4a5abc6410dd92a7e476848f0952238434a85290d6220e654f86950126024404784d70fea216438386dd0dc223e431382f10e1a20e25aac8d1057227fc46c4839907219e252eca5d0ac92d4e3a188dd0df62ac23fcc7fb0ff12d4622189cc969f1aa42ee86be95c71c04048808f15c52d3635686c295df1ab4577456d81a202b2264c4c90ada2d125a5c65f168f214c42a88188adb15b457d4b3b951e1b0a398c8ed094223422b6c56d120a2cec5a384c90886149426b8731169309d4349473192021a9c46c8b4910a61cc44228aee969324043538091011e014c02886e105e20bbc18d4b478ada24142648695168b28e447e4b41947a1fca59dc4c900e601bc281850d0ab515b602880550a8a153c28f84c90ada2c0647e8a27944e2bee3a188dc944f024404786fb15c51ca613d86928e4f12743948707883e12742b1456d8dee2832264c05500a213242a2854f0a35132659d88e50a4a15b447684c911f21c1c31d87268fff065c0ef4707920a1ffc38388f48fff1a5458288fc8e0f241435787070dba189c393c093012219ec36486768e0f024c048885310ae1cc439387fd106a1f5c47e87070ffe289c47847ff8b0616e4580869f15f62be42ce47d789261a72264c905167615b4476805500a2146c22584c909ae2d0446e852511ca1f5c4708b3f11fa1a54249869d106a1cc44298b310ffe23d25a1c6b30db92cc63578b308fff2414292807100a61a4c13d81f50d66175c31386dc8faf12442b787f10fe61cc439388530fae1ffc5a188f50d5e18a436e868308ba0cec1a488f10d262ccc2d38275166d2d0e3598b4311e20d2422e86830d121b742cb86270bb2173a5a1c07100a6) (ReplayFast.packedGroup 6 0x6b439fca0d12650a5e2ed841f16d906b6450886911a62fb414b8c37143e1a7461a86350eea06b441b858304ce1e9c61684410e4205fc0f5873e986f12844834c358a52287c34e86350c6620d43a28a1d05ee1b82619c41f0c52197a60dc2b7056a283448d488d941a223460d4c31856e2662446c88d141a307c2948929127e0adc4c64c1f941a307a616c589087e1e9a613c1550ad52236506888d183f26e44a682b7126d2236506888d183724ac4cc82b712812236506888d1296303e49a82b7136d106e20d8562911b22342ad889a911b223442c885b10ba293c5b487f9181e156e5a88a0f14c610440a4855a981f22ac34e88fd12de224460789b10c52107c32f85630bb2135c61385a2981f22ac3068a9d0b462b5c1b1867d0fba09745c886d4911b300c37086dd1836189c53185af115616c41b7838106fe2b5c6148c2d111a307c607841f037a1a7441e87c1070e0cec617c5a70b4608740cd4c2d98061b7431386e105e216e446081bd106230ae13e8842985318343394ad795ae10ba613c6d506c61f72612c9a9083e25aa611c6030b9e1b3436789e10252146a610c8570db9307e4b5887711c2302a446c9a911f222346054c1d888e0d6c19c4c1b8dba189c4488b31136218342d186730b5e0d841b18c19880610ba60bc24b0cc9305617b82f50b95224644888fd181626aa609c0f713a9304620f838c981f0bcc4ac887311ba302a606c08b010e15a2605cc010a2e1454604c9d30fba1b3a474c8e90022003400787a8980f160c325897a980b1e1c4038ae10b91300e35986b91321300636686d105d2274a5ffc8a70f4e215a5fec9e106720fac1f486cc97f70554391876889d313a41a5845c97f32274467891317ee24423b2c76502a92fde21c84d90ac615941fb873b0ed20554084810f098a117c5fac7d90fc92fce450886911a61a5437082f705ea1a745f8c4d9106e20fc51087a10f4e1fe422f84c5098616142c38563012a0fcc4e44bef8f560eaa5f6cbed05620adc49c4bed92420ab44914beb9332136c4c64be98aae15640084be7883a10642e54be581920b8c1474be397c6248c15d890a97c70acc158890697c325642f0895697bf1a7434a869712c12f264ce84db13212e2e1b185a896af08fc1218176837706ec2db4acf97a2173a545c5d7042a07d2466c039006a1222464c8a7121522d645a88c5935e17844d348c1914e256c59889589173051408148b5935e269c458c5830b2d21fe43f89a90bc22682455c0271715229e34c8a8a9147107c01d838c804b009c0128290913f111c349489b9136227c24e84a31225227e4b384a11219226e4cc891b093e25ba449c28f052a09dc0ce487f8bba17ac4cf485588ea049c238484984f21124349484381be0a82417c01304f220ba420c6ad15de1afc2f58942907709fc01a8037054920ce0138025052920c601c80370b6d20ae0b6882a905f031c416c291051e086c0ce44b7896e1a9210ac5cf042a175a415c211033520a63878ace904f11345ab4019911a0062410c87b104d204e43988208ff7224c40947ed91061fea3f3c8910fd91f8e44b87e68fc321bc3f147cd90ce1f823e3c86b0f991ea643f87c68103218c3d44033804600ca020c0230081006e042802b003500460088080801f003c040400d801a020200cc8c10031209e4588018904322ac00c4813919200623fdc8b900311fb646280188fcf233400c47e3914e00623f0c89f00311f3645180188f8f22d400c47a99136006203bc077003101d603a8018807300e400c4037806e006203cc079003100d601a8018809f1ea402740058f520012036c7ed00d91cee409873a8e47204c391472190661c823cec8330f391dbe419876e8eaf20cc3ab475190661d42399c8330e651eae42187c68eff210c3bf477d90821df23b1c83b0ec51e9e42488288e7f212439f47a190921f8a3c4c8490f411d3642a874c8f0f21543f042318f5608c2107c7ab041d02763d5809c8f0b1eac3d341178ff6045a3b6c7fb0fcd0f6641083d88e8f20843a34169904205a2347c8310d1d1dae417868e8ec720ac347474d904e1a3a3a4c82d0d1d0f663e683d884631e24118420f8f0e083a3a3c785041d05a63b681688e7f1dac0b441178ec6045a04ec74d013901b63a4806c8e771d1c036404f8e7e013a39cc739009d1c8e39d804e800b1c8c00247218e420012570c6b715c12a163578a8488db00a42364ac580222b1252ac08f14a9287e34a8a1e96af00445ab4acb80722b2a55ec70d15792e6634c8bc8939f09ec5cc40d7805a035a0aac08702a9030600e80c088431acc4e74189803e06220c5c01f0315036601680d8835700bc0d541ad805e06b20d7c02f035d0dc60188370869b00841a6434f80420d3a01ec08b0841006e00d803c8847022c21140bf803a02fa5eec6a713cd279635489e497131c244ff4adb81262e22563c029158d10d601a8ada86d300a41b44433812610d2217c093085d10c6049843284c3024c21840cb804a032a066c025019900fe0488260806700cc01f4041806601020aec08f02b9278e01c89e281c700d407141c1806e07021b2c02906c9033e01280ce8347009c0d1436b80520daa1b3c02906cd0db6014836c8343009c0d0419d804e06720cfc027033d066e013819a95f70f7457d4adf80522b7a5edc3810b6d))) (q (q (ReplayFast.packedGroup 6 0x5142694c5b82aa1cec3b44c59837e16da608c1190142032a018c03b071a2db41c7402b806200ac60888ac98af0adc5424c558c061b4a629c15517ce15a2622cc45056a0ae44994c45988a241a613cbe7184d314616c86c104020b2260bc631182d310617b82f5138d06b60d68c4087ef0fdc1fe838c989f2d9c4a443d18dc20bd417b86c30d7e158c0fe82d907a2172a3a3c1e50e8d31361ed842e989723640068011001e1f82624c4b113992efe2758bbe8ecb30340fe85650e82043c3b247e989b614a45778a8f0dc113de27b87230fd1311e142809501811cfe00787e6835b06b46238927150a1cfa20dc4ef0835311e0d6832f141a30a2622c2b71235310e12e867c9807060414243a185ea0bdc13382d70a5a1b6c3a289c70e421cdc60183a10bce16242e34bfb8a5a07f41fb84ef17f615a260fc5c103d91e6e1c788de8eaf0d8423845c584ce212c42287910ec61e7c16582c902ce17140f68049030203e405b8284870b02f414242bd887a02dc22f41ad835a1a8460f40d9914221a4469869b04ce07f43a089c70e8a1e6c3ae8757057a02ec574828508ca10f445c80d902c20b3407c8b3d02a624942b5838501d5307e197892b126613ac5778c1f109507f629681fc95fb1d0457e89c6835b06b4620cb670d42252261fc583128930f64a28629128d2d9e446892095fb1cd41a0871c8fdf161c2c2871c835b06b45fc45358e4a1fbc29a4af9932e18a44ca41ad835a2af61248934917310ec21e871c841f16bc1bf89ec838f05c40fa41ad841e06b40e386b30d6e26bc48288970b85071e3b381c7117224cc542c2b9120d22e60e3832f856e0cba365c1bd070230221a0c43b068211720fec3f70ac5071e0fe82b511a2099c0fe81c7056a1b2c5428867157a30f2365c6cf0d9a0b9c61f41c7950a0ad462081c70a4a234457c818516ce1ff450e86df05e2219c4e989170b061d3421b88b90d96276410c831c838f0ad462085d90dba216442d829b16d2071c4688c42838f0ad40c281c70cc22be44788afd11f1310e57c8b678bb22a142cf85990692160c43389d316ce25aa620c6cf0d9a0b9c0ba8c3f90ce27625bbc4cf16ee1a4a61ec9190c52274c48b4c0f8692167a5cac9a10c52267a57cc91510ce1862542c509157121ae330865f04962f9a3cec1850b31164e21d85890ec507f646a886b03fa149422588b909ae141c351848f0962241c49280bb0c322af42c987dd125a24c43678349083e1764232865f16d21f6a0f8c1f10ba107f60fe859390d6235455e89310c522be20fec86b11aa099c36e88570f1207f417b859303f60b4c4ec82c903ce300449741fd8dba216c5b488570f1221643c8886b11aa1a6c13384bb0b2601240fd82d313b21b345428285016e02ec0fe82cd059203e4179875f0f3a0af20fec5d903fa079c330892f0bfa24c2542c86b11aa061c30c892c8b271b7442e87f910d623542c984ed157a24c42b78b671249164e43588d50b26186455e892d12622a1457cc5c3125d164e36e885b16d2216413387d9114221ac43488d511a6186455e892d126205fc57c87350e7230d43b185850b06164c390892f016e300426b8462841f06b45ca820f181d308e09f832098130044006803698071d743bf81ed059a025407c4bf38bf616925f8c03b071d22461bf85b6841f083c5f98936841f083c448897e95f317b420e865e91230adc493420f888a140c57c820f056e23f444888b90c322af429289a313620614542420f8a061b44366844515f2235445c82e90fba27841f584d3041e11da5caca0d1852249a45cc6d10d9a2e5426745c39802141c2848c08858f274c367420f814222e20d6cc03035a083c4a6893d128221b445288d7129624fc350894917e2250c3eb893d128224fc26c84390a5220dc41a87a1143a131426186e10dba0b1c31387a71846170c4a24bf18926136421c85290fae20dc41a87a1143a131437080f505ea0b1c5f84bab8c4e2eaa61dc37b187318ec2d7420f841e2fe65fc892a986f18a42104bf9856a244a107c20f0ecd2fce15b89b88ecf24dc2cdc2b5123d083e0d68c0317e60adc107445b8d12116c2cd420f841e092615a891c841f300c1078c3904910f16195834c849330dc124832f856a246a124cc030dba189c37082f505ee099c614843909b2092415a86a3091e24545fc8c230fea1fcc48b87630f42170c26142498d46123c25882b517f224343fa83490fb21172107c85d0ff2215c3d088590fb2099c350897f111e230c47d898d08721364294876315d2131426180f301ee03d41cf83c51346083c4d58c230c061b3c36685d50252084c11f851b03ea0fa40b685a8841f0cbc42b87a110be2b842c583a3074a16fc38e87190e6a271c16981810492083a1e2c32f0b06161c38e80050ece1f2c0aa8567078a0fcc1d54c398a5230de15a8910986b10ec21e8718986315bc48c4c2d883e127c2b14c29856a243a5f9c267126a249c49485290d4224cc61686dd0c4e2fcc4968c23125e2cc44988a63153a2b5c6144bf38a52124c21c8bf2985b216460fca4f0fad2ba624a8ae8835b06b44958941141a30c20d6c1ad1242283460dc949111b0aec484444188821c820d6c1ad111a0adc60d8a0d136d306e506889096db0c9c1b8488d835a24d446a886b181624ba0d6cc1f111a300c60d892d1252) (ReplayFast.packedGroup 6 0x2e0a22bc4a708ad061e0c38b20991f181c3028060991b017402d862299170bac176806093ef1b3c36682eb05da27da54ac6cf0d9a16940948a949913065c2d24c8794ae206a642c34908721d763ae85969907065c3038605051a0a44092806099030b742fb86c098ff161c13487a698fb155c63dc6550de931d63828bce98e705040714c538372076a623c35d009931160078011006930a61b285aa984f18ec2d844b5896a1a8a60fc33b08e1300e1b185a28f37022c042879a97f710e42624bf9813e032a5fbc25d0cf12db60b081ff03d9058e0b1818a865f042451d832e96d717ac32f4a7789ca139c60a4a45908a1e1c26149cd8f0a21423b5c72d0ed51fa628986d08fbf311451d81088f5f12bc1c240298052180c0ba86cc8ef312bc35142e79802144c17347758a8e150c604476595ee29dc598475d8e561d223a2cb690cbd129604584a48e67023c04981750af91b6e35982f50b8b18c436f41af8c2e2912014c1af0c06009c01485a8870b0e140478093099216022afc50d08af110c23942e798020b1c1738b8e870b023c049857e8397099c16a8384835f282c1748828835b137c22e417b895a2732084c1ad02f61c440bd81e50212253435988d7114a21b44a08921128e06bc29285290a5e14b449f844b189224ec20f845703961d0439283c50f72212c3df89090063127c01841cb8c62092c0e54457883e14b429786b311ae229443682f50db61d04484849f078a212c42687bf16d22fc432f833b0bb217ac2d18942878b0b4c116873509de17c435f422d89e20b6c36141af83ca04244a3817b129a1acc46b886d12822484116841f035e1b8442c885710b621743df8a3d16d21fe416983c50d66251c3708857147a0b4c42e87f9128208b446b88a510da18c43178909083e127c616841b0ad213c460141af82122534490894103ca05ec4a3822d083e1acc46b886d035e1b7442c885710b621743df8a3d16d21fe416983c58cbe17c42f58909083e127c01d8bf1185a0e3419384f109d60cae1a787b10e7106be084894d05ea0bdc490894103ca05ec4a3822d083e235c452862f0e4a1ee4484849f00760cac0d7884a86571acc16982f5114a235c17b862f0e8221b424f83c50f7e0caa1fbc24d0ccd0f16313841f00760e865da838c86571fd45c9841b0e690b4e16c82498be61b02116cb3d1275079608481ad12961c240bd41cb96d61b7a0d7c7bf16d9060619983dd06cd05ee0848c4e82cf304423b410980361d9a06cc43908b901b61b0804d888612a4238404b82ce307a00dc01b17f1012615a892a803731143598267035a092435d82d70036234c4508c73124e13ac577884b108a213c3ec87590f221e7c50e87f900921fa416582c90dc2293436f8135045a14944e3875d1252112c31380ed124e298c26784d5124a0f7c2918491020e0af407c40498d660bdc17982f50e2224c40248529120e125406c40498dba15bc3138a631249006e1248c45035a31cc00d87110d661fa416b82b5009214bc2968c2909d62bbc4228a1d0dbe22744678267108a1e7c164822d0596212c3c887df00da1cec4e387830ec2171421e88b901f205ec1c2404985ae1acc13386e110b2215c42e8791147a1e243fc87df15de2f2c36082cb18a231d427784eb0bb21ce44be87510bd625e42d28179188d006e388801b056a072c48788cf113a14a448c826705ae2bbc42587910fbe21143cf884d16d21f6436d852d05ea0bdc3598c410e8a1d7402480b7017a03e4166804b0be609340f2866311721c842af876306561172025c26715de21143cf86b305ae0bdc05e852d18821d7429480b701f20b3417a873b0ed2212c3c887df109e1fe4426880d0742309c0b384570ec501263ef828502f622e463c845e80370b5c35982b518a621144278a1d0ff21b743138c750036136c02488af117e15bc53188ac80931acc4228a1d1096213c3fc879f05ea0bdc34d804918f22fda024c6b30dba1e4417a82f712fa2cc4317810880372274629884f0ff231d43598845143a1b743cf884b0f221de417a82f305ee0b5c133804b009201340c082d303961d9448780b709220f1462087250e8a316c3ae87d30e661dd42b380f90036108c166824d03ca06bc0e643c58c5e24620e5c4eb121d012e629884f0ff231d43598845143a1b7413382d710961e443ef87bf0fb231ec4878bfb009602f414281cb02f606141fb83c5188231e40fe43c58fb21ebc45c8763078a118a1fbc6b309220fdc22f88b918812fee359826705ae1e443ef82f505ee31e45fd8c5b0ac931ee2788c7a98eb238c2758c7498f713bc2758c150c5e25f2629c2f505ee0b5c3598aef17961b0427784eb10f2238c457897d0be63054391862f0ed21b7442e87f918a631e624786a498ef09342f986608fbf007400f8284894b022433241098e7631043ef877f094a042462d4c758116021c2b34c73947231125f3c08b17cd04260248267021e042414282cd02f607b2252c5670aca107c2524249849206b46228709126931c601d8bf1071a0cf41b84c0382a2172a124c249188a1c240d642d384ce0b4c6014c6f88120efa62ecc5d099931b62fd85a298d716a441585d498d3114c13e869298cf107c5f84c658c1a1692630c4dd18c1318e4d585831345318607984c496db0e345b68bf098bf0dbc01d838a98bb)) (q (ReplayFast.packedGroup 6 0x2cfc470484390b2215c3ec8a3d08ba1afc19d8a9a8b0b29ac652423191a2126c42188f10462241434a8585154508c638282308b0b28f45108a57093605d43d789010126024404786950d4e2bfc47085850d3a17642f5883511f2287438a857d175619e257fc7af12021a9c0ba808f00e201bc03984ad0b0233fc47c88e90bd633ba2c2c34915ce32a436086bf0b3e16142c384f304122bfa421c4551612234424d81750f5e2404049808f00e201bc03982d11a0611544214d05889605d42ee88f5099a2d4e1dd8b529087234415c82bb0566236446a88dd032e0c3c13a88431719340e2be82310a76241447486951656329a584c8d105720aec46c88d5032e2c221ffc3f507fe197a3d7c70f0f5d2d561dd84cc8f5f1ebc5aa88fc9a0318c44e34cff8126023c29d857899fb1a5443b4cfb8522027c5c64cf982a2159267bc7d9149e2cb6596845e99eb17842cc4cf389462342678c0e90ac929262f58a48900317744004cef89c21afa676c4eb169d1cce20f83490cbe321c2cb42318a8a1cca0d4c2f90c62092c0d4823099d706cc0ec4ce984be19d2673c2e913a533962ed85c699c71a1c24b8b3499c3049c5638cdf802a033266dc291051a049466d4cdd84ee0a4414685a50b4e04941f58cdb843e018240bc725102d089e11385c499b31afc36185f105b61cd266bc76d10b9334e2218cd299ab114c2a88101099d334e255847099a30fb40948060888310fc220441b93a60bb43684415836e16c21a3c5f5068d044620d85630aca105408885ca999f1bec5338ccb198a1564666c3050de1332e37d8cc98cae331e18186ee980b1ad46024cc591ba003c00680111025330e13c827710622a2c660c3370b5d32a624b8ca88b0310b438a8580997f008400f859e997b013c40785f88f9b23440078011001a1f3265dc64b14c527de32585ae800f001c4fb4c8b800e322a3bac0070ee931160038c44835f001c0d74c8f800e323a163c007058d302e0038c0a9907001c6414a95800e2a522e1c0070b852ade0038ab68d97001c3654c09800e3022600c00718012b3e0038ace80eb001c03a4035800e00d241dc007107501e60038078919b001c4664039800e00e252ac00714a92e460038b908c3b001c30e4b8f800e2e3a5e8c00717a12e360038b8c9593001c5644a6d800e29b2520c0071481186600386189053001c41447dd800e1f724ecc00713b127be00389ee80c3001c03049d3800e274a01bc007006e00e42d94cb987d60d9a3a2c745107927f61ee83bc8f53001c01b803513fa1ea2418c007106122ae10881f48f531ea438487e710260acc3e64077800e00dc01c807700f219642db47a9800e22ac3d482e500ee02043bd86cf0c1608641f6803f00c2187c0938acd832e0a52455c2e50da2001c1728325010222ac16387a900ea1b3c0d783ed0c3e087414a815d0a1a0332455c2e5064a0b9409186d09127047c19047ed824605723d4c0810e1a0b943d4825f04ba1b3c0038a6d0c1a224c09386d08f53001c38682e514aa0c92305c00719721f9c04089d305da182c36886fb1155182e003808113a6182c03b80790d92145c5c789d910421fb43d48acd09262a2c3138a1f0c961f8a65cc0070102274c176860b00ee01e465c86f70da22764566864b151532e6003808113a622ae00382ed0fc601d401b803500ee22ac3f389fd0e121b44091830b063d22ae003808105ce00dc01a88ab197227f440948ab800e1a543f6869d1156123c34888cc9973001c01b8039106a287421089d58c4e16da455c7d717ca2082173c0070e1e0b9a0c1c18302fa275225ac71309691f8632586ee8f8f1be437740278cd615f2012c70d0d9d008e07082a68033110c349400b884e19ca004c6f90de1001e0048007001600643f0802311561f1a011c0250046009c6294cb783720a8a65ac4cd0822173a097c12f02621b82659c29d091932c635686c0995f05642bc4cad84de10f43d34cab867a2752654c34915ce1a242304ca789c21aac3614ca58872138422f4ca389d62bba650c76f0315327e3148b78993b1b845268534993718a45ce4c99838216da16ec6330e81092616e8248978f111423b4aa98e1a2aa2590c4f30d7d21ce19483a8804b21cc004800700160092565c837147a163a433c55509990096433801905561f8200cc0190049225e24e8b5a910f1acc17b8bc6910710e422f487b86f612e243bc6b30dc1218e2a783bc80330024005800700321f9c43b881304ea218c3f048778012002c00380190fce0acc433486f8e1e1b42431c2b910cd20ce20f856a8ff706d417e82a48b1f1ab435f4059947a1afc51087a70b1e117202bc1530ad50066504888710de20cc1688275164221ec348886300160024003801905ca1fec3568a3b110613ac361884f0ff2015c44b87010d4612c443b856f0a4a2b2c378848d060a10d202bc88710de001c004800b10660b943fd86ad05a22c8443d8a3b110613ac36188450f3e287402c80570a4609d44398691114e2e6c292852901da133c3d44c978b5e16cc32281c0992b16142c38718910f001c004800b110e284c3fd48ab856a219a443cb2110f60a040058009000e22ac44386a50d42123c25884af10ee1f344418349017613ac23287110fb20064425884099270d2c1a189d499231d344224b838c9a2a2a590c6910956) (ReplayFast.packedGroup 6 0x15a234fc07300aa1a5c46e83010c961bd42e789c110c515a61c3836f13ed148611888ed11fa023424e88990106218448286950d4e1a7441b883d106a293c51e8b69143a2f2c34f88f9083e17c42f988e10ad21cd42978741044e148234fc23111fa241434a8281003608c4476849d120a1a5434e8835143a02342ec8093012219dc3138b331789132604088f100a601542d185d915da2a8c47c88f50c421a7c47e88d511a220f45b484c891ab020447885a315da23e434f88fd046223b420f805300aa2a8c31085d90b4e01c403780731896235441e8b690cbe189c2d8816b185e29a457848d5846223b424e8aab11a91a7e038806f00e62c3c625869f16662d8234fc05300aa020447885a315da2a8c31085a700e201cc6178b3702d616cc2d886590dee1a4c23c869e961f014c02a808111e2168c5768aa317121882264c23111da107c32f8c330c4e241458186fb09921bb2551c08111e217643018aa295db020447885d90c1a2a8e046890091a308c4476849d0d3a2aac34b890511ba2a8c4684a2b8be217cc0ba823111da01c403780730ad214942948b7711d115a611888ed10b21a9c47086950fea22640418861172615a436e8737025e3402470c6950a5a18bc36e405182ea2844482823111da01c4037805100e6015447a8b310a521494474844b099e133459483be91ab289c48247ff82d6169a046c08d046223b45a288e509d622640418a2b11fa1ffc46a8b3d11c21244576884b109a213c3df8b690ff2282447c841f162e15bc2b5865f049a08a41ff8131138e2c3c01d88d0961f08c44768491010621841c783450e6e054c4684a2b811a28ac5a288e5046223b4275849315da212c3ec8a4f161e02bc5964b0f810223c41488197161d2bb6515823111da01c4037807317622e94474408d95da0234039807100de312c5958b6196f62372595c23115c62ccc0844aed811a01cc038806f18962d14472823111da23f42498b2b046223b45a28ca311c90236039807100de312c048808d16c223f415b82ad15da23525b0c68300e601c40378c4b168a239411888ed09d6234457482ab0fb223744258b4511ca08c447684eb15c629e44824a2b945623f446882b911b209d45b04a2b846223b45a288e509d6343435686bf108a287413a88dd1a1601c413b81c10d421c044828a2b0841343668588d511a201cc038806f056a312a685cb4511ca08c447684eb01220234038806f00e61ffc62586ad03be05e435f884b0f2223441318d0381760b5c14247ff810223c4048808d0ffd33ae04088f1012202340c78cea968b2d14681808111e20244046807100de01cc0ef81dd032e06e45788c4a9a0728e458788fc983f05cc0e04bc5884223725ddc6990211020604088d096e705b40ce4b53815e0a5250cc44b14312cfe0d8829e96071bec3bd430b869213ac524408181022414581830b11b9205e40b8638960702044828b0315c623f2581c0811546241257ac0af05a20a3a551c2bb0572235446c883986021cc613a8aea86170acc52188fc811f160c2ed8aa681032c0c47e88d100e601c403780810572312a040cb0311fa1a543988aa3107223940408901046223b4038806f00e6023c26d88e9088a0c2c5a488dc86170c2c040890111ea17842c1883911ca01bc0388073046223b404784db11d2111426b8a57160623f43988695154e165c57a8c1e86172c0c47e87310d2a1a7441a8a1d0616189c210430b846223b441c88e500de01c403980811202023c26d88e9088a135c18585d7167e134a594c01502050c2e11888ed0102240441c88e500de01c4039808f09b623a42228b52811f28f458188fd0e62020448086a70d860b445948835143a2c0c47e883911ca020448086a70d2a08c447686d70122023c038806f00a201cc18d82f106161b8414781750a4a14a422180c711d2040c2674839960623f434a823111da124c550823100aa014404084550a46240447684eb160623f424986a70d2a02440478b730c4e1b7c178883896e72c0c47e823111da1a543538899010601c4037886100e62ca441b883f147a1fe453c8a83045a176447a83d10a5223a42258d030ba12ca65818b2890730c6c1688b2b0d850206048808f05ca0c6c04082e50dae0144185828f17760332185c07100de09d4185408185ca1b5c42488390102110c54048398122023c038806f113e09d441c4b038d4a2dcc58140cb802a032a5b9c23111da284c4808b7309d629e4425829b0fb22bfc11888ed09220d245e2845c9a132cec36f4d0789d629e2681c23111da01c403780730a4a14a44748b3f099d1cc6118873099ff09d414f4b738bd62dcc47c4b138bc2160c589859905a205e41464cf382d606722f7c5ef0e692dde2258b76967f01bc0288cef0f5f01c402981f48a4318c43324231846223843a18b3f11f90e1604980910bb219da118c3850e2623f4679823089cb139c272873684630e1438289050e2a23e438988fd0d2a1ebc48086a7155620d450e808f0a42024c11888e5094e15e429286dd0dc218c4317806f00e201cc67f88e9106e28f417b87af12020e1438289050d4e1c5447c8899010621843a082d314ee3362677c01302050e1611888e5094e0e12290c23111ca13e42904ca989ea1b0a5d5c4f3068a1172584c191052527162f589c4846308c451d88fc95ff)))) (q (q (ReplayFast.packedGroup 6 0x24dc4a68b5d134d297e253895481e31504078456794be159a638c27904ee1f8a630c235007d0b7631a82dc98b713842634c5185c60b840304c4b8bae08540494c4589562a7a109c21303ed302e1838a2a981306341464b8b8da21b343098bc494ef176458c469f832216a2161c85910ae20243b182c30b91139634a86b9106e20d451e8a1d0db6139453b862f0a621a7a53bc2f705a61ae453b874119b1139641a8a1d0db620dc51e82d30d721b8452685330e82271c2728cd883e707cc007446788ce0bac1768b8a88cf1a441498c0908ce06bc3694c098d2203241494c018746172a5c5c061035e2e2a50bc6ad142d2fa64cc84d9131901460288ce697bb01446684bd180a2336a5e5c05119b90b9e02882e6800f01440034bc580a2322a3bac0510ee92efe0288c44835f01440d74b9d80a2323a163c051058d2e6e0288c0a972301446414a9580a22a522e1c0510b852ade0288ab68d9701443654b8f80a23002567c051159d003e028800e801b0144006401180a200425c4c05117d12e160288b908c3b014430e4b7f80a22e3a5bdc05117a12b160288ac4959301445644a6d80a229b2520c0511481186602886189053014441447dd80a21f724ecc05113b111b6028846c93df01444f7403380a200ca020c0510081278e02889e280c3014403049d380a2274a5bbc64306f216d25b2c0510a0a14040304b638b0633d25b0c21b03412d7e02881d5140e010239fc05100221cfa3f3c0510fce15642ab800c8fcf01442ac8557001e2fa43f34b4580a22e443104b3787d60fb423b4b3380a2065c64485a707d6336a596c21f043a0a52595c4eb15052ca602880330731009e334802690c7014415185b310c616c2587c5dd169e29ee53d865e9607102c580c44b09aa28642668aff823a2372579c09f01c52bc62d985af04860702576c0510a16143c0304ae595ca26ec355899095cb1a9c358898e83eb17542e7823f03e92b8e11e81f495bf09d4147441b80a2106c366475780a20d843ab85a30b4e21541f6821d00c10ef62048337077903c602883b500c213fc07e84ce813b1cdc38e80b501e20272551c0df054d296e0c78b569457195c37a48dd82822372513c4e114f10dde1bb8484942b06f403c4a11856624e2506c71519d127fe12e832493ef014433a867304ba10ac5c787dd0da927ce06e807493830bcc1358298920b00ec5c2490181ba040405648fd895e121247cc1bf0b61158617981ff8f4e215c373411789d62a0c426880d173a2794422878716d2212c14d884f0bc2160c3548a491616166432f8661068605840ff8419044a2f9c4e387ab11721c741d480f7016a132416d8561022d18de50e87870dc21b74261822f07f618da47ac1bf053d23c61ef83be91db324435f48e989aa133408e810291cb016c29148dd814e040a46cc0510de2218c37648d5869212445b248d180a2003462248c1977e25dc27089848803100426a84cd023a0f94291440188020f6c21848ab95be135426688a7823a0fa42914899836a0a7a329c3070ca61bba1b5c39b073a0f8c1b54863828e278a430c24300dd1f7e070848680df014403743c58d5a0f12197c1c3065d147636b87de80370a0400d41878bca061a28cc51900ba1472418c49918e10cbe36b832e90031aa44004183803e060a3efc2810fbd1ebe3568c5080371b5c00d47438d66230238dc08718b5083e531820e8d3f1a5436e45698b063392116c6ad0459157e3078c0285a71ab416944c98d7231821c2c6ad0e350cd62c18af28463191420a41e58d66229a0e3c6b3173505d6253855e8097080402540938476071a048c16d115502360538c7281072ab4040c051001a0044007883080e706e4499407180a2296a037c00f181101463a188fd00a22bfa02ac01303222e32029c0af08c9014626480550706014c1b28a3900a1014e02884c900e2014c00b833300de020c388870911f2240404685dd16c623d2037c4c9066201bc038807315da2a8c04040838d420142040c6590b5d01be02884c900de005400b833506661a4c571817500a601543d7808115da2a8c3108b0304fd020638081750126024450885d5120223d404685dd15c901be0288701099201541c18a0d06c90146264808111e2079446c805106b6285400c405181062404046805110c6020c480823111da2394275808d0bb223f402881e511b21274264833b00e201bc03985dd11ea1a7c54b87270872149468288e881072c04028c8fd120a15a448281e511b2014447c80830e1a27fa041c90500a223e447e8695046223b424e889901062184480808d0d4e1a7441b8835147a287446888f50bce17a41c28bdd0dba14b41168c14870b0234313838491a3241402888f9010227cc47845218a52136c2b1405191fa1a5411888ed03ca236424e841f155620d45278a1d02ea01444808a2b0119014604088f105ca315402841e5846223b447e849d050214844808a27120a15a446888f903ca2aaa468cb5f1201079641a8a1d1202289c48285690d2a08c4038805300a2234431385d103ea33ac0f248d1906a28744808a27120a1a5448282310842079459988dc8ad308c4476849d0bb22bb455188f911ea107c55586290e89148647e808d0a4215a4431c8f90e062dfa2b4c23111da107c24e84c9067602342ec85dd11ea1a7c34e883d0f82) (q (ReplayFast.packedGroup 6 0x182466c27704f223326bcc9830a3a24f26bbcaef1aeb251c5a78944959b31445664b8984ea2e226b9c275105935c6628828e9adf09746a44a9395261ff26b6c957056624526a0c9ab136e26c46a089489ad702342464d69937625346aa83849acf17746194d6581ba34f44dc4d63937614744a54c3d987a25326b0c3dd06660d924e6c9ab1362252413385dd1399357e46e84d09abb26ec4db8935129603741974d5b937214744a44d5998a20a4a6abc0dd021135564d785dd1369354e69284889aa32efc46884889a9f067c1104d4d84ea2aba6a5c9a7130626bc4b989bb136a26742c1830a9a931c3433c4d478d661adc4d74ccf8142333a6a2c6ad0d6e26b26a1c87f0d8135062ee83849a6321fc69889a49a7f2584156894c9a7b037434c895c9a6326b42ed89b2961f2c3c6984d3b848a08f42e84d3196aa26ea433c867130534be0a5814309a133de1848307001d333e08c8102998b10242058b2698eb269463a89b29513099c5444c7595ee26b25d6c7dd0da52e26628828c94bf297c4bc4b558d4e1abc4d64b0f8d4e1aa44d74aa195421b82567c1b102ed297e275899289ef25044a58949128e251449e893b09d6225a1e7c3cf09ed28c603083b5159d270634c89c091b3017402f82ee90cf124c29d899c905311445aa47e98e1e1fa441447e3801e1f8a409c0dd0bd62a9a34bc25f03b91a5617586150d9d06ee638829281bb06ec34b80dc89170f8c13041e387d2314206ecd2f12b6078c4af869512c234c4245881311b20c145d789590bba03744a88b51129e110c340867f14622c3c37a8bb1169e206c313895309ae20242e3839f10cd2366698869512c2122c06e88d912a128c64098d2f12b634c434a8961091603744a88b51129e21345b48b0f11b3255452f8a310e0a2362587c41f060a2eb432f48138d2a2584698848b01ba254466283810886123421a86928917155c2ac8cc481bb34c406e8381198a1a544b0830509151ffe349827704f200e2245c0dd06f6253c697895b0d2a25840f1895f0dea31d4313864b12aa2564275841f161d078e34a8ccf12c1037634a8961199e257c06e84850896254c270844f0916113401a815f1a5e256c34186810cfe22a446d88711216038c24d812d060a1bd4313864b12b217745a7884b109a1f64406845f0b92171c05980b9074a0e8c1d3871d0e32271c0f1873481bb34bc4ad869512c2333c4af84550d0219fc24780dd12ae17ac48587ff143212344a98691089e138435f884b053633dc2cc80bb02f22e3449c47ff88f634bc4ad869512c2333c4af80dd12ae123c341867f1152236c438808d0ffe214c4a784ad12aa32ec4ac85af0c4e320c09681168fff135c27084cf12a5037634a89610ffe204c06e8b89137e2f8a5c4c69512c2333c4af8813060a11ec697895b08aa1a0433f869b006a16bc313864b12b2177463a8955097213ac1aa8b4f067221341cf880d0b8d204e64185ae8fff34bc4ad869512c234c4341869b199e257c50c895309c212342278b89102611543ff8305198a19545338a630e0a12e23ffc48f199e257c37a864b12b220042d9833b0ffd34e605d893894bf06ec34a869712c225542a28a5f153d037622780dd091934de0c789ec9a6b09e413b8d249a67064c14a4d31837634c40db86950d2e258432b85b09a6306ec5f14c1381e6304a697c69703761a544b087030c821bb434b81bb0d2a25843208a63129e1c0c29285450ab2155c2a78955198a254c24e82230606095c11887e1124634bc56b8abe9a5f06ec34b89590d2a2584667895f09b622a446d88710d061a0433f895717c22a0c422884f0f0e30143fc84c3099213141fd8565057603d438d424184820702037c55900dd34665a88a0f0ab2155c4684d0b8d062cd23cec6810f392d9e13e827b006d0a9e48e89b31146266a0ddcd0b1a322d9c68c8c56804715642ab8d2f037e008c13d8d250b6d008e0df82a70046120c0dd4d2f84fa00340df8aa2939b0b5c1c289cd059534b613d80749a57136457447c78c921f1a1bbc4a906ed346668c8d0b03720c0414f8c2b04f626f41bf883a9a53094c0ea4d278372281a692c37f0071348e0708c828047008c1538aa31906224401a4d218936125c48640238612008a68fc0e105fe0a9a686c38105fe0bf46864d1d9a2a253268dc03b1799346634a891f0d2a342c68bc2b91299345615c891e9a2706e44318aea9a0b341448f47e3801a00443f14d0b8dd61a5468582bb123d344606f844f0919342e375869504ea342c49b81b910c5343e17f807104ea0bf446882a29a1b003c5df4d0b8d2a1bac48f87311a0b0aec49b4d018c9e193446846eb84ea1bac18480e105411dbe3b7873899eb1564070830900f6273c2d68b89091a113c03a4ceb8c821c0c3794c7b877607d25dfc37f0702003401c4a15837a003c32a8bda8dd731ec1838bbf19d61ba4375808107022e24246844f142a16da675cbbf18f609d41518a6700e131ee13a8bbf054e31ec0df806f8aae01ba63dc275177e0a9c0df8c7b00dd339e0df86cb0919339609380cc99bb00cc1ce489984ea22625dfcc83177e16dc1c084831816234266dc06106c611c2668c05d023e09842bc4bbf81be0a740df8c7d177d32465c680cd00b60672647ca3d1761322e10b803e9907195432b88d097132e24226848c98e7) (ReplayFast.packedGroup 6 0x10c273dc993132e259c19a899491e3135447884ce9cf3102426a4e77832a169273ac05d00b61882739c05b033227ba738c4ed02a61592737c6ad0d6626ea5ffc6b304d62ffa0b2c1651381374638a82570bf618fc33a4adb95b619d269dca8f03c933660068011001e208213fc015002e09fa1f3c3e70861316e406874894e310a45384c59817a13b422f4c0d817a117a161c5dd05852e2e1698cd880470c1c0114ad18cae316251bc0dd146d2a8e21c8c5a8fc30eec6e8470b84fa2a8a11ec64b1c421f8453386ed0ab208f234ac70b0d2a2dfc5c547e98e1e1fa456887dc847b01c42db8081047a175c69d83e107790f4660683d08c6f1ac431b4111981a044204ec8b9013921ae252886a85871adc1614cd98d5a33624e6c6ad1399352e5878d4a96971acc5a54e0381ba380a011c657004533460938cd0954f0374553432f85020cba54bc0dd152d39b600b8d36946f1ac451b4c5b8d56316a735c01715e12c062a78b0093ef1c544fb408f81ba023a4e2c0dd1389225e06e88968e4f03743934b5b81ba2d6a466c691119938ce2a58e329c33096470c4d6f8c2a35ba6ccc2671b31367e2538d9e95131ab45444d2b84ee30225a2c4391a550dde221837690e70fb45a246cb837e1b2a3ebc0dd0fad1a7606e869c878f0f1c4394ce188de3382014c70f005127f619989fc97bb087c5ee4e698c0616926f6c5fb1bd9399e04a8db89c0b180c70285a49ccb0ad44984e638bb61cca730c75b01f1397e18a81de9cbb065c58d4bcb83222f2a412c3e90b451cbe39788249cb706444f64e599b5e02442ea4e5786161a244294e5584360182050c0a1023203324edc2630d1a276c1474e538a0e27645e2821d0d9d39463b3894c8b871c242e1476b8ed611725c6c18d1719208e411838c9c0f0fb43124de99c0e09e40638de916c936ae6d589a680ab09dc02a4e4f869225ca53dca7b0d7d29d61a4828f051a02bc0bc8a749627295c51e8b129c9b0d24725cb2b138622c2724c17916c52cbe00a80e2876301f402e84fb07622cba723c21704360c82722c2a912912bfe2668aff09a9390e03a84ce9c830c0c182873e9c7f102c1df4e3d8a06389a71dc6b70ad1040e03e8015076e040c26a4e398236018271bc95512a224e4574890a9c6b064c58d4079881e102c19c80789c671c146664b03881e2c0a718c21113ad37e61dd88291bf231ea717c3b9042938b60c682949c57096418d4e2980ba0fb45974afd83d62bf26fac6ad1be92f1e56e8bc70286333a713cadd199e2f1a70ec6b71c3936066e789ac963f36040088b1e9c4b0c1c3774e2382b615f26f8c05b1be138862a786ec9b2b36545e34e1f8942126c4bb47a985ca0a3414a827705ca1b4c4e980c31b2a0eec3d44ba9823e048414748cd97522332611c14b18453876133874c965f133459784d09c37004c0664e1983260752554c2f11551385e04580870ad52aa63ee8aa8967f09ec59f4e1584be1c54628831c9c2713bc2fa8a78960f119422e80bd160d17de2fb82d90e3d3846640873496a705e45a94c7b802e31ea707caef128138361dd82149c172f143694ca98bb216625e0c2df19512dce1088b7295070d2c2fa85968af3202451e8a8317822792161c857058615e2690cd21121e128c4b14e099a1e0a82703c0c7178d3816702819913b23152702c21b0c0606445e283b503e9380e6e9869c9c0326a44ca8c250cbd37fe210895a9bfb203442d4dfb89ea13cc39a4df989aa04745ce41679be62d940b34df7927a0ab44a84df1888a03246f84df585ae099c164488d856e22326f9cb6515b92a4654886de9be32d9423b4def86e60ce25e0c4d7073e13322bcca3d17810c5e2bb83170af11cfe006873e9af713ec6bd4ded877218f42e74dd9876e0042472c05f11c9374e6ec84931ba537ae4bb841f12c537a60c982909bcf266c6f2c41f12e1372e4b48dcb13252ade3848ab69bc708fc11d85b6957b2af44a54dd59a6237544d94de18a9a15440084c45895631126efc4110cb1377629e85410021376e4aa84eb12a137564d68971130226946ea899a9b9f373c4ca4dd992c612744bb4dd78bb637562c186290e65374e24b89669ba3114462e8cb51b5e00426e4cdc912f9373e275897a9b9b11146ca84729b9730cc4cf4dc9936613ac4cb4dc78d22134c62e8b749b8b112c29d84cc9b872d9c3494dc18bba19826dfc51d128d029e053803490471f0c4114a2f889628ba6dec141091932d61dc8cb484a307bc12882209b770b2409980f8840f1994103865e9b730b34165822b03d936de07e80609b331ab46cc4893824a224a6dacc0d11d506263b781889b6709ac4ae4db1813e00d26d7c5cf047e17526d6c2ad0572242a6d5c42112ad36a6577894680eb040403a4d2d84fa34b26d3c5eb0709369632b8da3836e16da6d0c1930519367e29d8a9e9b3b0e144a04d9b88162bea2c0c1590b01366616b82cc9b2f07cc2e84d9381fa04046c980609b2b13346c784d29b2707c403a4d9185e625426c7c145199d36364cc891b092a25fa6c5c2f312bd29662538a589b1306041b383e9099936060068102988b11146228d810911361e4ab82ad128536164b58bf1122d360e4d78973133a26d44dc8897137536062a688d097ab153c5ea4d7f92b217744ad4d7d8d262a0413c80748c331c2430c4d7b89fe))) (q (q (ReplayFast.packedGroup 6 0x2c045ad854f163d2d6e1c08b018a9e28ac0a0873f11e22e9c313803912fe225c5ad8b01073e26ac4cc89b7100626c4676884d101a279457d89a296b7153c51581410e7e23c45d386271356266401c897f112e26dc27586ad10060dec4d8896f0bba3ada44bcb5b112e2d6c0a0854f1c822eba5adc54f16b62c0c37d86ec96b705042a78a2b0e7e23c46f44a338c2219da0a0c54f1466050458fcb030b5d28ce1c08140912f0ee41c08b008af30a742db44f79c3e243c249891288032394156ce0718f505062a78a2b0282112c6e98305175d05062a78a2b0896374c4788ba70282348c67a8a328283112c2a780391456374c4788deb19d610045d38b1f055a2c0451784851b36050476184b9099e005c4728e850b660e645e385aa855b153c5ea8a2b0896374c4788deb007215e467580dd06fe0dec3ff84f716b636f444b82ad12b536f61568958912f351427582ad112e253a6a2c2ad12bd2c7e2a78bd51456112c6e988f11bd600e42bc8ceb1a8a2e9c3138de506f62c04517839f0282133c26b8b1f1b7937966988de51366265c4d489a11c9a25b26f2cd310d3a20dc41e8a57147a2da464c8e010cbe33b46f24579807225446fb826b0af123c62258147028623c450c4deb8a9e37a637d86f09ba7003474149e9877227a47178cd9812616c25c5c2d31bf62e2a603c0dd0b06374a5adc955055a2502585c0f9059915e601c898112f6153c401897d1456336418286f50af225e45ad84d715f631745e58eae8d533b4435f45798c4e1aa406e8039180e1a7441b8579086e1e9a401c6410e061bb2274c4e910062c2a6e9c7a71b7b20dc34e4db783663a626cfc96f0692268a4e5c9771396264a515c54f1455364e25c848697ab112c01c848f1ba62f5424383731d8521ee43d84869b1327bc0ca806085df0ed42e74121863a0c8c628821f02420bba6a7c5831c3933366f5897c993339ec4bb48f191e2135260fcdb71be523a603e83b911d12f9e6d68a1112112f1e0e881c091e3102419b88f0963f34c451e88090d7e3b2a01ccec5007129664d982d7128d27360a88be687a70f4c1e68562846708cc048482f9052133426783b501fa2dec6c945538e820f121bec25b02cf064c0ef40398072153c6a78baf088a274426781431d5900e62a78445007219045d38a9d139a3ab201cc0390a9e11140b3837d16ca140c57d8e9115fe11a4243437d888a1a4c26684cf1b363b540558e271a4a36f20b3c4450d26153c5d381670a0a140460f8a2b0b6206cc1828bbf0b5d059e5d384450a9e13342678ed302863a6c0404039807219043818e208073059c2818d450aa62964698844506fa195c2a786550a0a140458f84d70c4e326428184d7088a0dfc4788ec30202121c01c848f0d2609dc417416786fa153c22284cd099e06047138cd5028228bc1bf80391c7e017c0b3482f999a3b220b3c4450d2609dc0b3437d8a9e11145d389cd1b3e0e041be84851b12123c5e38e3d09ae20bc5b24d9f888a153c4e68a2b010129662a7844514b2367c1c0837f1d853266242848f1931353e3258baf16ca38bc515830501012bee74d8afb0b4639d474a4ccd9a621a7441b883d147a2da46bb8ece939b01f46a7482f8dea0bc43768553088a186c5158305061e0c4404089cd105e3a6c474482f802620bc66649cd9d36186c22284d511d203b40098de903f208840bc89cd1d9a35dc768c84b1cf3293c34e4c9999321a744b7899913623adc4db4c99906e20f451e8b691da1307e51584450dea0c0464c8c1f163e2dd473c85b69dab005c0b78e3f07c216a2769c445099a01fc03d8afb1c4d326603e8143061223c426a8017066e3262768c6bf1d9f26cc4cd8b1912e13b364d989ad011e2692515c30314553b2e4d989ad0ad226923a2c5db0e8a1a724e6c9cd136d3b26698896f135626644d889b70d523ada763c9ab134617844db4ec58a9e2d42761caff077e23c402e88dc9a9f1bd40a188f11982135237ec6fd0d4133360fc8d4e82cf11140b34c458302175a2a9c701188a154c5324c458e0233242aa800f0022003401c8c448aab1c042aa8ccc9d8309e434944158c9e105275fce9b066e3a72648cc9110593af62ec85a31a61047632785d682071354266811d0205398e2c18e6286fb19541be85ae9d770c2c4ab4ad395a6003a59dc6a716761b7275cc3e906d93ade20f8a7a9d6b103420885ae9d6708e411a85b0847708ec11f85b09d433a844be48fd870223f2758c96d0c5225aa5cacb95134d3abe2288453006d3ab674e807113c616c26fec6af1bf93aae31486af0bb6160c6fec5c71bfa2de274fc99513523a7c4cf4ea986f22ca2753c1b704a6075a71bcddb1c6d3a0e008800f1d053a963448a48848716cc2d782430cb13a8e0db85b29cd70dd47354ea18c5225ea57ccaf913393a7e46a896a9d3b16cc43085ae9d37102c20485ae9d3316c420785b29a131a9c6844e978082077a74ace910b460f840304e938d4e2a42748c5a7043a168a747c8411b513a3605d82849d17017402d86249d13090c2eb45cb911222f447985ca9d0f221445d88ef0b953a161f686209d0700e401a848c84ab252c4af82ab123906d612a81b503b9234607088d09d031b0c38f8d810bc2297a73fc25503b916764e1859c9cfb39f44b18495121939f6248849f121d0e6e1ce839b07c6) (ReplayFast.packedGroup 6 0x274c0ab80c3023e0a34349818d089a182a08fc9d30d92055c08f80c3015e105430186090e1e1c3437d8a1305ca01442ec869104ee09d4144860b1a4a35943d48b370b5e16cc03e86270b9a0ce419d836d161a0c6c12381d30736123c5c1881d10b22fa45de86b30dbe0bcc6fb4be98c4e2d0c5dec66113692e0e3ec8e7917d211944bf4b0d82962c320abc41513a60b9414a828f1c5a09e43058d25166e16cc0ab81cf17792cde0408ebf170501de13b827900ed19a631489b080a3014400c461f84be075a30dce5f0d4117be687873087832f9462885ee80a309dc13c803700a20f0430d835b07d632345e382891889186e1e0805104f209dc01b869116ba186c12f861f07c20fb46f7847705123a5a30fc3c100a22d7430d825f191a09e413b80370d223144030837d00820dd46f785af1d7e19a459b43c180a209e413b80370d2229046b88b5d19c6187c10e83c099c70f8467143c18c3e09640ef81d7008206dc1ba8def0b5e3a6c32c8039078135c61ad83eb172e187c10e8c4499c709e413b869119b300dc6928338966f0c9409e812080a3014414482770d2203240638037188a2cdc030825903be01041ba8def189b17342d74c4587d60d4c030804115492cde20a869107c2330c19c8def0b5a01040ed4051988a10540288b3710c131163488449088e307e148818d006d21865968acd1ae2189431d8cc280a32cb430189d300a22e1455782951c5a1a4413c8037012211dc1a98331188a16cc32681cf10c2055c5dec12b0287050c18d49e9888611da217c63b085e17f42e88c2713d2017c04949e9885e17f431d85d10b9e309c74d89e9177a018412d867714c631324f4c05b012510be4dd8bbd085e17ec30085d904be17fc4ce863b137208c461385af036630ec4b98d95106e28f45d8899113d226744d389731b2a20dc51e8bb1132228840408d250aa2335460f84d71306338c35f442f84be17fc5de863b0cee16bc2018a63085d17fe31d805f0bfe19dc1ed8cd8977b1c545de4cd99d4a174a5dec25f0c7619d45de867b084e08c40408cd9184e06cc300863b0bae3b0c61c4cd98c7619d43008cd89d870ef475780f107793a960498c269d1306e46134e8392fe13844c64e7b8c8a190c04047758eea12326d2c37b1b4a3462727c70f0fba0c7a664c705199139362ab855906f638f66d180809c6303240304111845e0442717c64114c537ae0b581c091db10e44764dcd8126175a4f1ca6913c601626cac49d0d3926f64de8d1304fa09ec6924d5196ca3652117c6dd045e1b82635c41f09b629ea54ac6cd0b460fa454a4309861202025ebc3eb08e11b961a4890c8cff1b9433f86e2977313646168a7f94fe2df211ec70104792b6e2f58bb0957f2ee44bc48218c0631aa3e6c9d30da51cfe0fe871b0ac9004612f8ba0801f1a6428e400d8022003c006873f157e110c410849b0f992afe247800f1aa12a8e3868bd694a712b45294a5b930613ac4dd480f84ea2cca3d9ce1901b2263a385cabf1d66191456d46f78906052474e45df9d6a3a740a4848887ef177c1fb45f98172117a1eac275050733fc51a81bd105909a613a8277086a34946f540978d4a2cf4504848f095e12ac4b2898b012e284c089c975130a263c6f28ae51cad025e3508b3d12ca28244c586a5095e12ac24786f7012d02fe13a8d12812f25d41a4898f1bca1ab4752885280b326f41bf81b91d3229a4385803704f6273c52d88d0804b0b943068024800728f451086ab0872329c35f845d041a044c1ea87350e46013c3a987b3101e17e400180bf050609a46e687a68007000c04b8059069917e6510843908ba0f5435587a106920cf42fc8269017e025c04a87a70b7e2a8a134ca2108ba0f5415e82690e3138ae21c8e249c5326ec294898e97932f244dd482d905a027c6484c978662325a713c7bf17e138964bb89cb1ba61172710c5d90e3d2f865f0895e918b23144dd4e1f930e263c2f089889c3b32942308e1992e20d244d24e0186fe16ba55fceb3157d37ee2d786431d3915de2a285769bef255429489529bd7052424240e388861224242814901c517be6d0806081c72bcc0718473002a14541b345ed8bda17ba6f4c19900c12fa65f4897e9bcb23044c7899b09b226026e9ce7d12ce12644894dcd992a16242fc426998fe09a42fc858b0f4d36ae5ca8daa9b7b3a6c1df4d9381263a22699ca6913c726f417f89e299a738640304bd598a238ac0304bcf836e094c0ee4bc798a234cc0304ba7887226425adc51117892c8610e8060963f12ac66981811b992c0e1c2893882e705cc3488e990b62193c2e68c5d001d2c065ce85a9033206440fa83df00c128ae7188c7a943300e42a6847d04852746159891291d339e442c457592c20acc48f45559306393c4d3453f9b3e25fa01cc0390a7e23a42aa857491e306642d248e9807214fc2aa88e916061bb2474c555145600e429f844b179e23c46e948978be22c822aac7050071153e3248e24807300e42aa854e902b06f414f4651930225f46668a7a8a9f00e438086510a9e299475646519456153c37a81418caa02060068011001e00da01cc54f112e2c04515814100721cfc0408a19028e2eba01cc44b007201f432883b9102a274447480ff0a4638a42e74081960200e42258a2b0a9e2ebc325838106f602040a38d929603)) (q (ReplayFast.packedGroup 6 0x2d1451087f31aa625cc4da841f0ac61f644258a1315de38a2103c44f0896110c5048e7d14761a4410383f70c4e3a8430b84d71bca1c245c7461792ea1ac45de84370d0e1fcc3d084c3073e312c2d843f792ea1ac45de8e7d07ee1a1c3f88a1d0dba1b8c34c82f1102a25421fbca131bc90af66438598840f10dc227844d0896110c5218a0910da39f451d82bd131624444b2820709ae37943848b8f0da21b344c487dd0c52185c67b4207889625944c58437040e11e44944207883e2ba451087f30ad6054c2b1852d0a5e1f6c3e08b6911ce22cc43e8bf1068a081c3dc8830840f013c3928631040d0af621b844f089a112c2218a43141221b423c852909b21ac473e815f124a2ee444e88cf10ca2464483856f083e1fd43f987f70fb21e845b48c5908ba0af4261833d068a001438c87cb07ee1cd25dcc52909b22d1451087f30ade3992492c90d056a2492436ce7d02be235c452886d128e242449f893d1276253420f86b109b214a46168bb90fea1fcc3fb89430fb21e845b4845d08be130c19e8345017202cc00287190f961cd41fb8d3712410fde1fb82070c5e0eaa760c911056a24a275ace7d15d21174372891499ef398c4c34c6b8d5631aa23cc44f137e11e43524b2799ee0e045934d539aa6260a413c1b3140d01be037865900fa209a6efc2ab12a501be0378dde9d2f09d413c8d2515e1076e0d9816f03b530061d28c0097eb2fd42614e5f8a221f726a4c2571a912ef65de89749cb7259421c89629c5b24a421c89269b23243c21c891081c7121424480e302922bcc23a4c3f9b22260a056c0ad006d1f1e3e385490011036e61f8942806b036c01a46b78d6e1ae44c44ba7974e260a713c4b106f631242088c4495270bcc549462387da08745bd861d0c452c562a78b149c4724bc2f0892c950b2a144904e1d81ba147258ac54915611b96372890e939b143458a476d8c522d2a11bc277046d131e167876d098d23262b289cd0ac51826172821b8e1e1b52107c6090435040e52180411602113c0cb8c8916ba2f3c46489ed041e35846ef81030cb137de1bf87fe9603005c72d49fd9cb23a6c4fe4a0b84ee208613c80368ef314a459840078c06106c505800702522c02061c0c3006d15262a48df68dff1bfc3bc423784f207d41998036807f0c7c1928237007d086e3018a0b0d9a04a4030821b0b49182630486cd13c20fa44104df78a9602023d2ce270fe91db63b687a49bcf0aac48f42338ce619d421389fd0466174a62ec63d0c7e0202078c0f118b936362278692948b291435f4d718ba2102c2ea4bdb8c9a2f6a227c44f089a00da6a9c4d9132121ee51c89828d0f21ec4bb430b8d0e1a2421c89851316263c4b2830b130d2bd63fa87f30fb228f470e8af5194d34ee4c58113130d34ae4b68b7d134115662ac80809a431fe46164d0f818a00da2a9c52f0aa5338e4c1897712ea333429045858b0a289a66dc27517a3169c2d283eb17a13186630832282bb2ea40ae4cab88721264652845d175602e40598caa945311445144cd983ca255265fc7151c4532be2a38cae989b0dfc2428543188b122437b848497d32bb466d4b9186d6123c134c44304d12ce62d285a303320d8c0304a8b8192143c23942698d262124134436b891e2a2c40f836b16712e3648f8629122d0dae227844d006e01541b54a9185e62a421b5c44f089a00dc1b585b3036600ca27bc4f71b192ce62478a8b0bbf177c2424b35843a06721cdceb51d3909a6134839a95170dec40fcd21123625fc24c896e8f6737fc4da43bd80fe193459c40978f6634ac464809707c20ef462640978f6634ac46486a5091e1a843898701023e014440f83eb012e1a4413c8cd8812f18145728de50bb20a3c68980af012e25d44c0898312ee254435f88618a5234ea04bcae51bca025c21c845f0faa1f6450e884b166e29e44cd895f0a52079204bc097130d207e3d98d2b11921a843898701082a047c0288861103e0a345c8821d0c49207e0578ae51bca1a9424784150bb209d413c8a8b051200dc066862700b618945ae8355067601040ef8247103e11943ea87db0fb228745b4884b166e37fc59a866312ca107c4c24b378d7e26ea59acdff144e379c331481f891e25f44ba8981156a33344bb8521103e198a464c415023e01447578ec1006e2cdc1dd8c5d07da339443047b3823e01442ec82e318a22f745ce83e10f66371c3498453171a3aba3d9c6a1061e1cc416886a5091e1c4c3808de50962010430d81790f662cd404b8b8311922ad45dec52912ed2e0e4b3852912e52cd64d389930a52261a464c097069210e422e87db0e56303a3d9cae50f6626d448f8991130625cc4ce8bb9134d1ece6f287b311922e0c658884b109e1f643fc81e512a6255c4a78b350872254259ace250ac62cd46664b83936625c44d2898f13022ee44cd47b390b2215c3ec8a3d19621ecc4c04885997e221243dcccd0ac51ea6326864f01011b2669285af00f2090a305c5b11d32196208fc60b023e0b94028877b07da339414a8e2d178e349409185b3039e0c92305c11f05ca09e4557828d0186087403083ed0ef50e6e34882771aa5055e4ad82b31231047e38686fb00a2047c0ab8a810d2609d413c80771a4a090c03e8eb5104d0db62ba89b883a721ec24641578d22113c5998aaf172e033208fc6c905ca) (ReplayFast.packedGroup 6 0x33c070848108a2320c37a4451889e0c1c50a43bd923e2434489811d186108ee73e8dd312ed05ce0c88176829b212444f8036823b244c294891081ff296c4ce40a9847600e44ce80a90c0e2e7430184d714b6111413e8df1019231c42d0846d08e503160548607089603141dd8df906fe37846f1811c818b2e9454088208153181c0548b65088a03140b98692818b181c054827d16ca11145ce83bd006e03fc0628df308e611f466a8e9c824731a4394803681531144054894912360ad41558933137a2572054c0390c0608ec30385d9099602a40728c6908962e940d08729107634946fc85511d39041e1c28d07127903f63138e0081cb03947288bbb1606042442587d90ad903964dd8d630d32257a054c5d90c0608ec01c85fb0a3a181c2658e6f173a041c20a808101fa1a942478b3d1cda112c5d2855104c637e426a84cf13da00dc69685cd09ae048c0bc80a90b6205340d282f104aa1afc42587910c36039448f82ab1299039635f884f0ff221143cf884d16d2212c3cb87d90ada0a6401680e512122464486847f121d039615580e5128e20cc49d461b9272242c68189508adb1a0c34c8e368a3b250448982b5055624ac4f1895489970ee43268dcd1d310ef61dc83bc81071054041447f89d6124420f856f0ad614bc296871b0c620bd433182251be9114601c860304761764228894d1296250449e8d07109611ee52787d688a300e4301869b08a235744f18d4488a70ae448e44518bb208ec1c2884b149e1a6c27b869c877f30ac59f803681e335ec078424b8db6092c5d9431981fe00da188c0c3051d0a2e28e890884fb11141dd835b1aa108ee3038d7b173a08ec22980ff148d08ee3038d7b04fa00dc41483bb1bba08ec08e427d84fa181c6bd8b9d01fa05cc34984cb03e619346258e9884fb112c13e41f3810207cc08e427d8c0e35ec523408381021934041426b84ce251c172827d10de099c4a38263155e02bc4d88997062225f418c883714420a2c26c898b04d62e044ad4319932e26c418887d712f90c464cb89b104ce251c17282631232128455780c904fa0a340bc868b0da617640d78aa7134109f61318267128e0b944d8827d06222e146d0831592320aec498427d955e0b94146870f04f90c464be826304ce251c55784d7015e26c44cb828b053b288441b87d685171a34249845e84fb0b943bd86cf024e394c0d7821d13a60fb456488730a3509e6172811f0d9d08e608f8c88840f1b4428b82c683bb01e46df4101802e0dfc57840cf9532113a03cc9b50d32256c08080dd136201e406782070343343417f85b307360772067c9b50d32256c03c82ff1a1a06844be810112da246424c80cf00aa16cc1cd844f03bb0a7467340cf81ba26c44da8a3b0d32256c13a81a112fa04044b686830d02268453a82d105ca26cc6e480cf14d6342a067c9b50d32256c13a81a112fa329c5d2898a80f306844da869912b603744d8823903ba12bc0678275017e28d467f8c2b19f623d423d80e1037a00dc645808102ba32442d7819900f20d64030824385c60c6a067c0dd136207742578997034224644a380cf1cc908e60ee89b50d32256c23f89cf185634920eec0dd0d4a26c20d0c0dd147226c2080c0dd167a26c2067c28112fa157448c8a131366372459e804114b236a4133884b0f220aac746895b02f2314a066ca390025027e56c83110e6101de7138a6280272824009406f967a1ca400ac04118a62b6410b81a0802701bc229809f1476033400981df1d4e010404085511891004e2298015002601dc30c81a100be016c47283bf019e371c59e8041179e240404040cd80de114c2a68381189223f468880cc813f094c350871306320c4403784530072027c3528b3d14320334121808108fe04040a640cd807218646a587b90d323754698861707023a6c2d78d6b0c4e134426b8a90813f09f4689406f8072027c00b8d251c023a8c2d981b900dd027e01b89bf06f600e46db81b30b62196411c804103b901de50486a51432027c066803905161344672807708a21352066ca0900721a1c13c805d019a01da145c039013e028403b8451002e28ec504861911561b2203bca0900ee307a13cc03907661a1a04fc6a5095e18645048039013e2cf46a5409f84f20a2c147809f14c20c545048b3d0f710c5613c828b051e027c53080af08a61a945048b3d091e186469886171baa0c5442588590d7e10846e486291b9d0c5630c8dd51a6200e430b829b19320c5442b8a3d0d7e341c35b8dc8862b0a6c64c87d905e61a646d5874308421494750848d09d611941b783490dc625b2145c6190072282435082790c36114c698861705a20a2c18a830f0e622cf46a580411baa077436081a5109621143cb879f0f72071c4e080ed0ad9186e146861b167a0102418c2771d2d186630c850709fa276455b87090fba08643f6c325063a04f43f647b98f72256235bcabf0d6d205613587b992ae25444ad89551bae253a371c29b0f7e326474f88d5193e1a644a746b792fa260c66689511d422d2a30ccb050d6e186455b8b971b8e2e9235bcab7160a00e41f086878d0e33046de46878816196471f807b1d7d185e35b80391a8d0fde3408699129e256c75d895e840f28ec1038913128211e40244207888639f45218207130610dc227844d089628244368991123e))))) (q (q (q (ReplayFast.packedGroup 6 0xef414d815f075616643e5858700090ef63f2884b169e2b6c0af434d8d762b9415688ad12da2e0c43a88df12e6396c4b1845d0faa28843ec8a1d0f0e1fcc4258b930986158c36186bf112e0fcc32e820d182a19fa156c2ad121e333449387a519c50ab635d8ae5087211743ea87db14421f6450e87c10fe6212c1de86c30d7e0834088893718ce26d2088c6b70a5230b445f888b00f20442083c1db095e12c41de848f0126385c494898b132221f44598965083e15bc296810717e21ef43df8a3d103a305c2a94107895e12c424789650d7612ac69d833b0d762b940ed85a30bb21afc356809303b612ac25784b1091e212c4268845109e1f643df8a1d0ff2385c6718a7d077a041c341843b087a38b45d384391cb6221c0fe898b1166107c36d847f0ad61d044e3833b068a054c2d385a30e6a1c740bc85d9049a0b643a34107891e12c425784ab03b6024c42587d9109e1fe467183bd020e117c22e80af08f9057e29484c30a4230b41e9832907e60d344f883aa820f04240ec868315d2253449f893b083e1482081c4af0956041c09188e510ce0ab2049c4af1256244c08184ab095e265c0af85dd132a17ac56185d909620154227827517a2168c0cc8d61034233fc51a809301c2174a0afc4af133a12ac0ed84b1091e057c57c87df0cbe26123efc92b0fbe244a0afc4af0956076c4958913133a12c4247815f0cbe26143efc8fd0205197e35686bf10961f644bb84390b0a117471280af13ba11f619d8adf0b460b8c5ce415f895e265c35684ab03b61afc4268b69158224ac330824718ee212c3ec829b116e22044758913133a25dc35d84b1091e326423e89850b0a1f7c4ee815f0a3b09d46c6447d895e12ac225851d10622f2c0d08cdb13aa28d40cc8e8501c2037c2d1815d06b2090c29141db8d7612ac25784b109ae23040558a0903b611f432f89131256040c4eac9d500fa296e070892493ab09d40ae89d5127223d404049d584ea112c03f854d0702123467d8c8b13aa15e420584d113b3028446e82e315bd27561ea824315f6357a23ec0ab13b109fe157892a83b71aec25784ab096202ac46080ff09ae041c6ed869913a9041e22581070c9e19d44148122820f112c2d88e010b5e06f423e8e430d95040e15a89408157282435d84d71182040c07f89bd1bb60bcc34c80411b9202ac46080cd1b9e177464f851d151e041a055c8c10896135c20a8ba50cea133c13f81db0155040e0208a09179e040c33a8013105228ae5058ba493b31aec07f8ddb0d3223044eac10911fb20c45d2465f895e12ac460844b137a2d2432f48d585a22b7a32fc4eb124e243c15a893c8ad31abc31485688b53197c33382030452093a237c0c10002399a175cb8505d6145c5c281af033211bc1498a0b06b616a2237cb850332145c0d7846f0b5123162928bae83b3262c48c8b45128d06560ca81d8841f139c39c4007800e083a420c2b5125d1f7e2708caa896f251c3ef84b7189d1f7e4a186d710961f6452787df091e1a744a484ab096212bc49e893b021225042758d0a8fbf24843528c1a896f250c2f5884109ae28ec4a084db020e24fc25b8b1e83bb1b5c0ee400389c2000a2acc5470fbd155e2ab855890ff1c5412f842d0cf916b635d887f0b5a2352455c5490dd9152e2a58a5a8b5b1aec2d68be1056622aa2dac425010110262068409099916b635d85ad037223f22d6c5ad070216d404080e106fe2d9c15145b58b5a0dfc5b3887f037e28ac15145ad8b5a1aec47e81b90b6916b6462837f16ce16b2462c87f1cf623144ec854701c227541c1848d089e06f453a45ad90fe39ec07085ad0545231635d887f0c8223145438ec71cf6189c4ea8a9101c22d9c1bf8a2f14c2387a548c9d50d762a1c763849d10fe39ec0708641118a189c68f85ad145e287c70f4a87941221fa4eac9d50d76349c47e4a758d7623f443f869780821a5a530c49d143d19d62a8854d0101002e38a8e7b001619d252dc30519d5296638a85430a8e19d673d808104ae19d2515c37f0702038456980de8c3f063430f49bf937e113a4ecc9930bc226524eac96b0bc225a249cc2fd05fe0202492c2751c1123f647e88ab1c460aec480cec7141234c247ecd31126a247415d88d594123b1a455c9170bc22452439c71518a20c7c18e815b04ba0182436c4430a86129c1c0848487d30fa41b3486390c60a7a433c0c5024628ac2d240159a26349c13d8275002921262488e5690770cec1c745d39a02174a419c16b0335208622580768f732d9c689477b94161a4a3bace590b491b8e50582928023097c21680110cfa17f4306861514da2b2465f815b0822308c19082450101119e2338191018d1b260de80348907149424189d50db904be297812f0ac91ade2978cf8800728840018ca48d1b0fac310468b82b215f2343c051191103ee01a80fb0159098613084030a862a7a32cc99b083e26ca1e8c6a707a1186e5aa8e808c0f113c3ba45c3802e325a2b6c69917fd025e5048096899712745434495892a39c20b9c27702e512062268c4c889300e443344478b861862063c447089100de063803681f703ec01b40df81be00da055c0ab006d028e0518036814b029401b4449889200da23cc0bf00df11e44f1806e88ff38b472d8bf11b2111b615080e118160202228c90f1222329c48e40cf8d22) (q (ReplayFast.packedGroup 6 0x1a941af85a301fa0e541f3864d0b5d0d7e5e5835f06aa314403080c315bd01de03b837b164a113a1a7ca8f144d001e59e8006869b09d47358a0a86570f941cb410390960a6c3ce400792e628ec4ce8937123e127c51c898302062c142238709136a04c44c88d53000e107c4d3855516fa288c5f841038656040a188c605173a3144188432b937624dc504859b129a23f4194c0050d490c9e577894c826304c44268b69135e00c459e8973142626d44dd85dd14760ab64da8b19133904c6098887a844f0e144a64131935e28ec509813083fb117419d85a2826326744da8ced1375039e24c80e681fb2ca4754837512722d9c47a829f05421b24040409f8b4e05ac6174031967a28ec51c8a13013e00c45218d4a813f28e43138a131476298c2c6809f006208ec52189af11962254481897315f226ec07f891f130618b4315841f169e212c426884f0fb22da43fc856f0ad604c40a987410e761fac29c8439168a20045d5833b0e6a039463940e781762892052ce4d16a1027e0188a43136900c6018809f142626ca04fc0310dae027c61e80a512b60aac48c40a580621b5c04f80790c4e29a46df409f814a00c404f895b123203f45058b33055e24c2052c03113521b5c5ca8583013e28e475080791232185c59e8eb109320d2405280cd0d4a07f425781db087220543b540a58dae2e5451c8ea100622cf47588349123212644d485830d7634c431389310076165c40287c3176a0e2a04fca390dae1a9404f80fd096202fc1b480e6813f2f2c13a86a101fa027c147830f01be28d204fcdb1014a068451a40318c5200c451d8994806318a436b8031187a2e3404f84790556256204fc6290dae2e340188841187900c63148a13135a189c352848f167a3094018892f013e14844c480cd16ba16bc0cb83310d0e27b204fc62911e618c445e862f142626b430b8b3d00821a84018892f013e25643f88a1d17321d043f98a3d11120f12018c1c30dae2e34352848f0c52284c4d68eb1184a00ec11387bd0f761f0451e8a1d0fee14844c48a390061039612685f3162d00c6758855d0c52284c4d686d70c2e3a846c08849006203946d542278c52309475886a5091e189c1d041fd931618a44c441e385ca2c6a0eec4d91a550766665855682bf136c53c85291a42213a08ec03b083e136c5a7884b109e1efc3fc838d17e200ac6168e17064e0dc429587b68223270c53c4103923e2584157893681cb024c01c81db1432123c410844b0c322bec30b81010222168c75e8e911d0a188435f84d10786212c4268845109e03b46b587bf16d228743cf87f902060dbc08380e5160201d45df8223023a247c4b988a3126d047608e89591866253a08ec69905e62e640e381fd193e0b6416d85ca8223024c0808a191042112c30c8afb158e1332083c955133a2be4210410392622464157895a812700e40ed848f1042186430b89bd0126039c018833b10962134422884f0fb21efc5b4880d143a1fe40888d550206041a073c1db000a12ac3568031109e1fe44228a1d109a20345b4884b0f7e1f6414d84af01261aec258848f023a039c50c85a315f63a4473a8e8513aa134461788dd139e34bc67740e79c2e1aec6a585ad1b96221401580e70dca1adc0af8ea10ca1057e1a4896b0c52045a08ec6bb136a25f44b681dd135227544728e850b4616b44d083491161044635686bb0676039c4da810792fa077423280af13aa078c56f40e79c2e041c07388ad10ea25cc4b1890d0d6e18a422e84650d121a0c21e80b90b9207f436d81e715f9039e70b841f0ac615ac0988111114224dc48389270c5214b422e84650cc61a0c21d80e7044e28141c44111883e30cc5f8891e820f24bc6128d8482071aec2ec85dd1a6224bc612896b122e00ec41d85a2806312ac25786bb09621b0c35f82d10bb200c46bb8d3113aa2b7c67085a28063112c081400583b612ac0028975131604445a7803113121fd40834111896200144b28991131612ac4ba8093109a213c5b487f9020e359c4c44031891e00144c584b112ca24a4049841f122200ec3df838f067612bc35d84ab1a762b940ed832a800b1aec572809303b612ac25784b1091e0014156833b0062247c08e86e51232243c2b789150fe628f41954031891e12ac25884af03b6024c00286bb15ca00c44da897d0a5204443ec8ca503b202bc56f82d1194e213c3fc8cf082231fd442588590d861afc10681108063123c25584b1095e076c0498005055a0cec35d8ae50062260c2aa8ba7068a0d240af85250652212c195ca9b0d7d0ca649b803b0956260c20f848f0fb21efc5a28ca5071a2534057836f00aa2b7c227848d01be0ce41718e9482bf30b43fa87f30fb21efc51e87a10d861afc5a7820d02bd00c620f85290a421fd43f987f10fb21efc51e87a1143a1b0c35f8b4f15b608342f8815f0d0610fc71684390dba0d3c31787ad0f6a00c20afc2d100421314261810b0652057c471832a82bf107c5a28ca5015e2b7c46b8921009e00ec3e5838d07f20eaa002c6bb0a322b944b68b8312e6396c4b1890d069a00143fa87f30fb228f45a28ca50d8624ec05788d4800b158c20c841d0826237c43a88ad06760ef43ec8b45194a24ec05780b304ea2b7c14882d118a205e46538845143a1e1c261839f07de1764002862916621a0460240058652) (ReplayFast.packedGroup 6 0x35044d187e10b4a05e414281150e461cf43a9878308de0aac4ae8b671749043606e8d65131a35042258388816f28f435682d703c21b0c26b8bc306e21e243c78267081202dc447898d12fe328c5c589990efa112c29d84cf123603b41158e8c816f102451e83bd070a17ac356824905ae2f0c361878901ba012c2208983065e026e04d810d1b3208ac0b08ca10f01026e00f8a3d070a17ac35682d70d860f5c1248bc306e21e2413387230e7a0e843b087710f061e9c0c5822b013602da220c04b003e28f41c285eb0d5a0b5c36183d704922f0c1b8878904ce2f045c5873d0eb61df43b8822b056e062c00080b782c236ea034ca3d0d5a2f0416b86c3070a1e241338459016e1e9c07c813300d1012e06e8a3d0d5a0b5c1de86bb0cb61b0c26b838507ae17641248bc306e21e243c7826705020a1415b82b9003a045454287230e7a1d843a9878308de116405b87a700d20bc40258d69132234fc3f083be80970bd417b804b161501a66fa8a8900d2012a204ca3d0d5a0b5c0f083bd0d860e141eb824917860dc43c4878f04ce12ec65384e71d06260c43c88af0e461cf439c80dd0ea61e0c19783e7050a0ae423743e7947a1ab416b86c309ce0e141eb83710f12099c1f3840884571ab416b8267059636641158b6c88130e843d343bd83c2102422083bd147a1ab416b89b10e0a00e42a284471356177436284d71d06129c22184850aee11c41c88403091511ee26b84571d05111e382864b07f111061de84410e0a0ae42238549122e194c6d644478e0a2ac46d64441881228f416b8bc3087f0ae448c4409947a0e142ec840882430c7446c81208827230c44789c887f30fe43774409877a0ff62a5800a87f30c0c45543e7897a11040b08d98877b0b5c51e83bd142e1ab4361803903c22fac1e9c2b912250ef601c8a3d0d5a0b5c36181e117d60eae15c89108743082c3b7816286bf115455a41e18d4a078401c81db108d078616b83a10d4a078437f86bb108e12ac6f241e1947a1aec257835e82e307840b88b6f059101a603480f887431b5c51e86ad05ae1b0c0ed86a4871718ec2e8437186e2238c19f88fb147a282447b838b11b60aac467438b8d5a0b5c25a88eb142e0e143618bc311ce176426b88f3088a0e263f08dc286e328f457784eb11d60cfc51d88fa867f0ae446741638b22058a177c70f17350b7e225853b02f6125c4b94247807217640628b0f0d7d055601c8155129a091c156cde712c1091e0aa8039129a278c3b34155807205544dc8007141204c664480970261055601c8155032e34120aac03902aa2f742d242278832149c2b141c99a2a26e20aacb1b0ae902a64da89bb015217ac1238837147a055407f86ad166d05564da80a9048e20fc3fc883d16d220dc51e8a57137617ac4dc899d120622541138973093a107c15681c9129a0b7c0aa8813056e0d1c2d441558bd62c5c114849d0d0a160c4e2824909de1cd439188110ed218e415c806b07fe055426541c9937626d405485eb048e20f45b489b9044e25cc156899d162e08a424e8837147a2ec44c884450f82295c481889503921a144e286c109e213bc102824f150205340e18830839308a44da841f093a26ec2f58903112a204c2cb834704060cfc11683c5049e1ed40e4838d07fa0dc2113c9bb136a02a42f5899d048e20dc51e8bb11322295c4dc8227071211144dd85eb09520bbc2cb833b08e2135c1c3c6ad13890bbe25484450d0a271426b8a0f009a11cc54083531b61089e0548247044e20da16fc2df09e21b1a113c9bb136a17ac51e8226848f26e41c5899c8153269c05485d9048e29cc177432b818e12a4026847510aa00cc01b806106e60caa177c247134e02a44dc898301fe0bbc4258387133a260c24985d90b460cec1aa8a9714162e945d34387937603fc19342ef88f62672123c0a9133a26d44dc89731b2a269c123849d107a1f0420f833b071e176448f803b126e322468b42478bb2168c4d340a9933a02a41238983137626e456587d6848f02a44d38247137626e44ce82ef13222ec44258a4f1b2a25cc1d0848f0886013442a851f070e29ca1d0c99d137226ec17789911da22ec21c3c05d137203745ce83ed009a360a177c9a70152091c4dc80dd070e03141778d830a0201321c3c2470b450bbe12380c5070d02a607f89a7048e135c054804d12e505b634e8a1b0ccd02a64d380ff048e135c5e4844508e2123c4dd899d09de13c42758717137226d44818895083e1a7441b883d147a2da43e08b17055a08a4313816d01522c3c36082050756093a054c0a905dd05b64da89b9134e135c1d080a90fc205b21d0c3a1134d0eae39c87b1179a00ec48f43a18b460e1e7488620848f26e44da899d06760e8407f836112e6127420f869d107a2da43e082ad176e0e1a0b6c9bb093a1a7441e8b69162e091c41f87f9106e28f426b80a90b4a17440b6821115c60184449831915ba1494265814f025639bc5d143a1937626e41d0884b0b1d0e864ce8a4f07420d846ca89728743293c1cac99d0fae260a1c4c9b9071226721c9c0c9035d0e2e34e83898942247a138c58704e21d321b4c1b903ad0d7e5728bc90d8626ea188c7fb054219d449c8409091907be31f85d103de28c2088c5f502222a0a07ecbcb069a1a9407e8af106ea0e4c18885a281fb0d345e881991476))) (q (q (ReplayFast.packedGroup 6 0x1f8c6d783b518a20a5412880c300c104860868007085d03c6086809b01221aec003842f031a1f845058007015203c4090813081e31f845058c0905c2112c07841319b2e2d5c3f141218fc2282c1dc853d09a20ec46678e591ab1043604d80910fc2001c4dc8937056e28ac4a640b780ea1504267409181361ab405b810d09f214145b28501000e26e406e842f0c7604242e881ef03e238346288091006e06ea08aca0b078104360aa89a7000e26e435680b709ae260c086869d106e295c5108a3d0d860c9c16881151876155208ac00713722a5c2328b5308b504364c18007137203b624d891e816f05544d384d70d76001c07689b881371ab400389b90d76176406289a70136135c35f884b149e02dc076c9b50152271427c82df130502de00389b916f613fc2828394814f267424989828137001c4dc809b014e253415b842f126d029e225809b16f60b8c00389b90c02176435686bb014e02dc2e683b901da1f8c41780f1089203fc35440ed93060b8c00389b904ae04343eb80ed1339043612b82e30d5a1aec41b8a3d0d7e03fc076c71517b102de04d8b7b05c6029c00389b90bb21ab435d84cd08921a7441b8a3d0d7e371407f40a7818a269c00389b90c022dec2ec8df101920cec239848f0d3a20dc52b859f02f218ec14981bb19860eec1988d930b6d026e00386bb0152026c2258a468137001c06286bb0152026c31283b51b89026e04d80070d7602a410c82e1165a333c0ac81428137001c68e89b880d30964030400794761a941af84b11426001c4c18e6f01fe026c0348a090262253204dc9bb12e626744d38a09109226d2034c9bd0559012e253857a806b0ef401a81e1039100d602581e1016e28f416b806901da037400d81c3006a0eac50b88b7014d00d651e83850bb200d40bc85a501da28f435682d700d21b0c04d80c109d60f4a060c2b9121d026e0768dad088a28f403483850bb21ab416b86c309ae16b43f080ed01ba006c12f803502f22d9c0eb81b101be0c4204cc09b1ac901a60f0810d12360ad40f0810d1236026435d82811266030438a8068821b026435d82b70e2a0a046d680691509029e01a8a3d070a082c35682d70d860f5c00f837107ce083a04cc42700fa1c5401a8179147a1ab416b80ed070a1b0c2ec84d7080e19cc12e863d0822102c20785ad197e02642d5806106b20434268844b19de029c246410d947a0b5c35d82b908a103b601a817903c2246c15a82ab1266026c4ae40c185562572058ce7b0cf5026621387150132101c2d5825d06c62bb465f80608137097c1b440998c2218745768cbe80d3097c49c83230242056443f8081008206d201ac78f04ce0b5c142801d00960dc43c48a3d0d5a0e1436183d7022a01a42c68099006a1c8c65e87610ea6026c06e82b90f4e170416482cd026602540b080f881370dc40258a3d0d5a0b5c361838507ae1e3c1338285003a01a42c68115006a32f404c83bd03c21e244dc80b11a7a25743d382f3013502c613381e1147a0b5c1c2878f050a01a42ec810d123602ec15a897f126601cc5398696813717046fa40358f1e099c16b8a3d0d5a1b0c1c280351d1a13ac22a85e903f601a408686bb1226245c2288ded089637440788080806b1e3c13382d7050a1ab43c48a3d070a0804166809501da1ebc09985e900d21b0c08a85d9021a02bc14080b1056e0ae454280c10e9e1d6c07c84bb142e36b4487809b0b4a168c0c7835b16ce02b401a8913122e317438a82328163078448d810d147a0e140f085e91356099c3c487af077a26e41798170813301a43c7826705ae0a1451e86ad0d8604541c281e106e21e2421b8459013202c40fd85e904021ebc1668133097a03e43af875101820ae415589ab12fe26344ae827d024502c604c8459086e045426b83d7015e0074391875301820ae415582b512fe2574499847706b61ee2034c78f04ce0b5c1428a3d0d5a1b0c08a8385021a00740f085ad016201a422c809902c6030415c82ab02e30ad44ae8e891265058e51e86ad05ae1b0c1c283d7077a0dc43c482670e9e1d4c3ad8723190208043d789a7059a0bdc25e80f8816328f41c285ad0b721e3c13382d7050a1ab4361811507ae043400e83bd03c20dc43c48a570d0203746b289a31d1230ec640893312de1c8c39e82b50ea61e0c4fa846e80d31e3c13382d7050a28f435686c3022a0e141eb801d03c20dc43d38069057202c446189a3192a3842034c267147a0e142d685b90f1e0b5c142810d03c20a0403489a3056e361c7448a8482c3329c0604069947a1ab416b86c3022a0e141eb801d06e21e241338c8118fe1c8c39e87610ea61e0c2378db909c201a2086c04b03c202de21f89b081371a44063818f02e22b3a025c1e106e21e243c78a3d0d5a0b5c13383850d862f0c12483d7016e115402584bb09ce026c142801d015e1c8c39e87530f0611bc15c847b17d5026e51e81e1070a17ac2ec8179013603742d289a28137012c3c48a3d05ae0ef45e186ad04921b0c1c283d706e2139c00f873d0f0608ac25e877104ce1e9c0b181c3065e1d9a025c161056e058402582810d7628f40f083bd0cb60e142ec85eb0d5a0b5c36184d7021a09245e187890135058614086bb147a078432d83850bb217ac35682d70d86135c05b845507ae09245e183710f121e3c133888f131a) (ReplayFast.packedGroup 6 0xac40b427d805600346494189801a0622128c00d1715093e006824e849300340158534846700340158b06845f00ac0068c12845700ac64a420f8056003416e420b801a00ac2724117801a00ac08b409d8056003404e42018056003431b41fb805600346024183805600340c141f1801a0f120f7c02b1171075e0158c34839b00ac3f741c9805621aa0ddc02b001a31020dac00d005630520d8c02b0e35068e01583d0833f00ac38e419b80561c820c7c02b0e31062e015800d138d05c6006802b0e81058e015800d0e490586015800d0e7505560068722809f0034027414f801a1ce20a1c00d0e6d04ce0068734826300ac0068ae0825716b435f412392a22ef40f240ff99be36c207ec02b045e2e4c39f40f18a86151c04040eb91ca31ea061cc230afd02de6ca809b806a20da031c44300c502262538be8805700ac461809b0112228204dc89d0056230c15982b9115202fc452409186f6298c32a85b319ea3a72045c54506f605ec5298ad1089e038450a402f86f626fc0bd402b8d421c2438988b7005622ec46386a5091e12ac25888af115a13ac01780390dfa22cc18588bf0d56214a017c8c7115e13ac73788490e2222fa016c5dd18d500ae017802d167a1a9424784af116e022c45980391196282445f8091115227043cc87c1005502465048a39011622cc22586a5095e219c0498619118d022e51c88af0d4a12bc45b84d9087222742478b3d011622a404887bd14422d1422e88a506762d7415788a0812322dc352848f0121022e35284af116e123c59e808b012300ac50488be811726f451c88af0d4a12bc45b84d9087212ec44e848f0f7a28845a2845f114a02bc5048a4304ea2abc00288c681130aec44e4087898a0b0437040858d5a1ae44c740778e1a03c2032c849129d003e56d8968801b003447d800f147623aa007c06500ee23fc35386d7001e234c00688fb0aba11e451c88db11c613ac042809109621fcc46788df147a341c2ec8a0911ee21244778c890556235a042c00d0d4a23ea03bc00d01fd0196481800d148623ea031c4a90ead011e2138080808b0bac23b836306b62f14371401190fe004430987dc801b019447b800d008a011c0314067832e078a006c00d025623aa023cb69008e1292032c065067e235a032c00f11a6097c46782b311b606e42f78ad916ee0102006c045001a022404588cf0572235c023806511ee199473c881c80cb011c06e800f11a61c5458a8065120623fc033869d0d4e1c5412f8837106a28f450e86df05e2292c439831d02b20b4462e871f14de16b2033c715001e234c58a890300ca23fc353825f008e037434e8837106a28f450e86df05e221cc18e842b05a2388433c40658e2a097c0f182e503260c945bf815b14da1822031c83d0d39011e313800f14d2234a006c133001a011646d82b3119d003600688cf091e003c46982b90936235c471811508862942006c48f0d36003c469844d06e6156424288cf0a860ae400689391132235a021c43915e9003e00780c311ae09d446782af11b5003e05b8179001e0224042808b0086237c04d88fb008a23dc01880eb039a069435285b3091e0dbc41184a4808b026c50488fa8087070c00780b706f603f403b804500ce011c032804300c6172c2d785b30c4e39ec320864502d6240c6f586af010d0436723819a810f23ec06e808701160384517844f0c0e28040e988e711d6238c29284d90acd01de6fd85b300f601da07ec17901f901de03b8dea81fb23dc04480850b6616bc0d28627039a03ae39784a4816f02dc06188d6816f0a4404d88fb18f2026c47d800f016e03ac50488f681d7196c01884a4816f233c057809b11f60214043881d0eb203ac15780d1051a236c51a830f0d41003e08688ff0386003c07e88fb010a022c09181310d3a20f45b487c1016e0dbc1c6837b11bd02de61c85af016e23da098c8fb026204ce46f84a3119d04c6247836b09020dec2218b511afa0e6a091c8eb024604ae25088ce824723ac34e883f0ff236d470b852509ae136c27588e711c61114414877a81fb02240458a43141228ec35288f7091e02443fa87f70f7e2da433385d90bd623bc07e85a306761e6a048c48f11d6076c70b400f821a23fc044806700ca018c02380430116011404888f7001e3a1c2f58667021a23fc46b83711035003e04888f7001e235c08688ff0112022c2d285d9006a206c3334091801e02445f988ee8123235c08688ff184e069404883710eed02460c28089010a0732007c8d70386019c0328063008e010c022882b001e3a1c0cf81a302d60874048838b11ed024608688ff0112022c2f582b7012223ea04fc5fb0715003e0e1882b11ae003c04f8c6d11ed027e46b81c31056003c08688ff0112022c15b88fb0b46027c2ec80918b62189c33181e11035003e2d0810d11fe0e2c15b88fb0386003c15486a51486001446d400f807202444eb85d5001e111459e8d60801f048c00788da8243180c2d18e691c0a27f2086c09b01ff284c47d40f18c7617f42e7867307b61f7455140c3856a233a05bc6270949026e15d88ce8123001c4dc8d1d021a026c04887e1000e26e435d80f11d5e02dc0c98e59076a314408a806101860c64267812b0a4a11240a7815b133a03fc2b28e790fe902de048809b01e23abc65a87e10d76001c09080a9016e)) (q (ReplayFast.packedGroup 6 0x1f6451e8d7514f20d644188ebd051e0cec029408780ca2cf402486bb08aa39bc2758439010e39f4421408780922cf403280870872115427580c50bb2168c19d8e7d08b90316003852909d62ec442787f903ca001c29480c4810f001c29484390d7639bc27587d514421f643c387f310961b0c0438699018b253c2b78a0912b50196024806501ca2cf400385290d7639bc2758a0907ee003c3708153018a213c3fc856f05e6253a062cadb0189054e29481dd12b61f6416640c5800e1aec73785290dc20bcc4ab400f89d6216442b885d0fb228f43fc81dd0ade003a032cb3d0092001c35d84551cde13ac062815303b6282407580311bfe108403240eb91fa112c04b8693141603ac3f041db818a076c59e80490d7639bc2758a0903c2253c424895a83c3012435d8e6f09d60aac48c88491219076e59e80490d7639bc275893b109228244a3415388aa2cf402486bb1cde13ac42b8a3d0256054c5048e8e82a728240208272818b115459e80490d7639bc275896902a6215c42e8a3d03c21fe40958943141226842b785250189054e4ab84550d76054c4a182ab1229054e003895703ca14945048dab018b0e745154049967a0122055c0c5075a35842d1404988aa1aec0208049128228244cb823701ca00e400380ab0d0609cc01889950bba054c352825503b6255413fc2f31d25054e5048049128208dc072845501561aec0208273019a24ac4ca86830d1210dc01c8007132e08ec48989670d5a264c4e58c9914921d9440281db0a4a1f0c62f8484819b1a840a980cc84e723f45d286a102a62f3c505867506f102ae22a823701ca28244cb8049128208ec4b386ad04e6264c4298039015623f2139c23701ca01244a086a102a623f211bca09132e08dc521899c8093244c155895508f2012211bc4e108721154139823710961f644898e250d4209540a9827f12a909ce270843908aa08ec4ee845f0fb2212c707423789c21ab435f85eb13262d3c4ca85d90d860b4436b84390976196c4b38455191224ac48980550d4a168c4788005067608dc578828f06de02bc1e8425584aa26f4495425588aa196c0e1809394861a9400280930896219a0ddc2db0369067e2948a5d03c9032e0658cb880771acc2e385c9074a0e9c1d181e903d6079c01d874d0faa067c0a184e30bf1067e35981bb031614cc0ff403b8d6609cc162819f0dce14cc0c540158872039a009cb3d12e228e4521801301ca00ec4d28a0914760952009c03b0026005455e8b8100271a94257895f002624d4154894b11fa266c01d89a512e228e44c08013126a2474352848f1c3203946f28b7d0fb61f045f88a090cb1004e4b88a39007626945218a3b002603945048255853e26ca009ca39147600ec009844b082a19d451c803b00261a4c504839d1416095214fc9811336379453f83d683fb2a0401b403b941200ec4de86a102a6095201dc9b3167a25c449a8a39130228ec4cd84910cb2247401d81fd16d21f04153838f06de0cec2d785a30c4e29da0fec9b3147228ec5218b3d12e21fdc1eb844b053e257c43381fd15f6135c1e9429f948626ec34c88fd1ac507f63fb8a43167a25c44d98a3914760f5c14f844b10b61f6c4c0899b092226ec43389ad15f6327c1e9868311ca3a140fe43d7933626046f28e290add0a7e17889b3147228ec521899b13022cf44b889bb0896362c4338afb07a6135c2b786d9053e358a1e9c6a50896219c50c84cc87a312644828460879f155c376427784ee2c221dec60f10490eb6062877486b32bec6448b3316ba39d450583590a46371a1cec379145220a406288a70b450de6200882886832d441bd855107350ca6172811f0da50be61bc84250739092e318824a83e3206c40c8a3d143a07c44438170822718bc0c540e581ca28e44ba40e581ca284c4c740e5877a0394504898a81cb03944c38c790d4a1aec22a84af1486044a148c2f90b8903963508709131e1c040038711078a054c07286990652254a0a9cb3d0e221c240cb804103be09645ae8c89012e1a32072c6a10e2626143808007079e14bc2968a3912ea2cf44b284910e22262c20f87091bca263c43e892907a20a440b8818b1096213442787ab0fb22da43fc856b06820394099815312210d065b48491083e17c41a0834507b230cc1d643d1982e2d1c36d43cf947225d43508713130a0f1459e89650e123794388898b131e1c04003856f0fe61fc451e8a1d169a079416889531636065c19443c5927e0f14760893e878b26f46ef8910877b2cf44b242ed8df6332c53387e71c821bc2093c12705da0a3a163c41b16b60b1a10dc7dd04350ec65318b51141e190c37b43ab83d2079c15b43a188862d221cac03708e50e3632685d687170b94437438986fe30721c2c48719a22fe20cac21903290dc602d8a33042e27ba1b4c6410b610d7e6f48b8886130c1c184433f953a39ec47c80808293052421a40238046155a192c03106490cbe03f893915190c9e1ba85ae864b19a44d5429f84ea112c51a829f11ea03840de867501be376457f43198d7e08b4188c5e90bce04ca185c4c9056d0b7e5f689331c8a257216ece61026503f63fa80fc859b21640f2400d801a104a015c00d079d000e015800d00050b06015800d19390ade006802b18010ab600685ec852700ac4644291805600342a94285801a) (ReplayFast.packedGroup 6 0x41203cc4d300f111462668078889b133c03c407580ea01e21dbc3b700f1112e28080788893141403c44458a1201e2220c50300f10ece1d980788867141c03c442f8aa201e220ac53d00f1104e29d8078882313fc03c440f89fa01e2205c4fb00f10ee61dc80788813153403c43bb877601e21dac3b500f1101e75780788803112c03c43f9888a01e218dc6b506350fde3558a4487d301fc38543e78d76186a18cc6ab063106ee16c81ba86830d042ad426184c210ca13dc5e11c9506261b78742808b0bac022406f887201ba07dcb6701f5007e00f8188814709ec05140118e1e00421edc64315590f6626c8b7c87af145462343d594da188a1e9ca8506ad0f4673d8a68878b134403c414b837232dc1528b6706fe22440a5848c8787135403c42df89d62122002c00505bd0bb600282ec8133001404c40a9800a02a21d6c0051b65074e00281d2801b001400643ab800a318a135c00504d50dae002836a873b001440f4395800a2e421c7c0050a7d0de60028d9e86e70014720436f800a34f21b6c0051ac90d960028d5a80e700140394359800a226a1abc00512650d560028998857b0014447427d800a26aa11ec00512b908ee00289b08347001438b415f800a26da091c00512dd040600284b881f300144bf40eb800a2522066c005123502e600289a28147038454c40939296136c4a04085818e00dc0d183e908e900e600284f68063155c2278cb30de900b605186928027021401c8e6e800f126c22e845f017209f2002ca3906ae282451d897706b21a6c4be800504b600e403c823d006225ec01682bc800b03e451d86d706b20e0c666897d121e25dc43c823b000a001c03c8ce302be1fd43f987f10bd617cc2f887bf147a28744bc822d0246053c13a8b330f62346c493400792fa001c42d8b690d7628ec4bb800506b203ac6b3897a800f1aec51d8359070633344be8977000a0d5407580cd006225ec21085dd020230cc53d82750126206c5898a5e800b28ec50980131472001449e800708f2243c1558100800f282451c8013000a25f449e8a43000e35e449386990202040c0498978857b076400942a7857a2c620ecc1d9054d040e6d385eb02050d6651c8b3d12c60d5e00280f99426004a035c06b01f10d5634d86b90d6601e401c825a866700e403c4149941623341b9814914010c86242814909110c6e2e483ab0b8d0c662948c8f18410c4e1f68bd684b7001c4dc422184b60882022c477008a0d8c2d08e0a804300841d442a78df6332c153430f83722f6c49c8aeb054a2d9c0708d01112105860b087ea860b083c21042cd8e06200c2ab8649198d0a9e378830514ca0202109c1910b4d05ce0c8817304260a3214fc275146a0c6c070815c84e70b9455142559a6a12120adc66b0cda1c543098a6d0fba144c0ad83210afa052e122814b08220202123c71517a6086a11bc715046e1f74288842b0c2615f41898678846f1c5411189f714da19c43c542238e2a012436a8cbf14d901a638787dd1c9e0c740ad806882831c141fc8cc91c66050210ec70f05ce27e41c5821d159108365a88a0f08ae151c57941f184ea24e418d815d02762492072c0c706ae068a03cc0e5131a01e41e280e5131a09d448882bb1a2624a2050c6db014101e603c895280131be42a785570012191c18441e1904e0dec227848c83bb0dec22780e101be0d5475f833883b718ec33b41a3818e0e5207eca4f00ca03f20a9c25f0c7617fc1938114827b097c18e8a2d19d204f473d414d89b61c9a097ca0b0299040651c8951000a284c4af40ab8d4e1fd442588591726068a038c42708561c5470a8c51145a04f40ad807119a5025e2568096814305c4128409786f62c94240844f01be1222043c1971912203c59985a70bb20fac3488a0b159a0d541ad8cdf06660cc405780a1008233840ef84d3065216bc12f8e750c96025c055808712fe03164a882b3121d02ae4af891d056626da043c81f06da16144a9898d00f30acc488406f8746137c2614065907e1fe441a8a1d025d014e2158427127221ca024cd6f16fd00860cd87c8800b28ec002401d80420074231400594860012021cb270702113c2bc848c800b2824002400f943a19fa002c05300ca09d402480070d76115473784eb017e2cf411d806f010e039400280930d46003c021856307aa0bc418786e10cfe2b7c03c865d015e1612043cb8100a501be02980650092001c2948b8101c90196029800708aa0194037884b0fb204243418087012612da043c05308aa2cf402484eb01263ad2037c06500a6012422a84eb01263a3a032c06f00a7012400386bb08aa39bc2758b3d00ca021c07280ab00a61a644a78a0900f200c46bf8eb680a7282422a8b3d00ca012404380e50156001c27586bb0062014c2d18ebd048e3a4c42682f316d2253c4ad8c3312b1014e22a8b3d00ca012404380e5015600c473e800709d60cec0298d77109621143ec8a1d08ca108469c890a80a7012400380530a5a149422a8b3d00ca021c07280ab00621aec57d8e7d1cde0d64580810115e20d9456383810786134403a8081044603143d9842110e2253c4ac8d7f03e230ca062c52f0a5a05c4275885910ae1f6451e8a7d14f21b0c1168319041a172a029c455167a0194024808701ca02ac0188e7d000e1aec27587431676216442b82d105ae)))) (q (q (ReplayFast.packedGroup 6 0x25609485a5077a395203dc0010bb2296202ec159063d00c600085d9039e0ff413e824102be179c2f483ad0c2e00c407c823d057a096c1b682f300ba1384079885900f60b6c21081e5149a0c4431a853302e101761b6825b0482057c48081cf075a185c018823d000209f42ec805d001604b42c4858b0b761704179842101f20af42ec885910ae1f643c482cf0592042c35e85a306220cec0c7809508c504b609682bd0d1e1d8c3c28859045e0bcc16782c902160c14188405d800208f40e785d90556104c21b871500ba0f0c226840b08220184141825d091a12145598573165e38fc5fb405d882610dc11e817f00ba104422882831ad50aae20984370556046c0bfc8dd091a05fc6fb80ea8557104c226840b18a20a660bf80ea85070cdc63742418002073c38a83ad0c2e00c407c823d04fa176412080b907560aa406b829908720a0a154c2cd06d90a6617882f30f8e096a141c76310b21a3c3c285e50bc60af42ec8283059e0b2408580f505a204cc58e830504b50a0e11782cd04b508be3b18859045d09063f48000847f0abc1ab422f8b7a10820e7c00101f703ec18040f38872164c3b1858b0b8216fc11784c680f71e8c42c82cb059203d407985bd03d204cc373853102e100c6018800100f603ee0fc87e902bd01ee2ec80310b46000425380010bb201ec38a800b02b203ec4ff8aec81f7002c0ac871514b215ea03dc03106c631440d580ea806300042ec8901060214344e6821b0856129c18b80f10c8a3522000c001017201ec12d85d9006203ec2d283690c82168c2d781cf08060a0a0e7c3710cee073c41941c1808608fa07dc07b04b607e4176815e8063000405c807b04b61764140803101f632242d283690c82168c0c88241038216bc1838eb30cee0a0e1c88ad681f701ec12d85d903f227ec0af407b800202e42ec80fb01d601ec6c681910b4901ee07d80eb00f620c2119c5c30b4507fe5788a5b1d3907be0c88d8c83af2d1406640fb800a01ee07d85d9000202e464480eb03ae01fc03d80cd055608f4756805883af1b5c0b581ab847a05fe15580cc82d706e430540fb800202e436b817f01f605ac178805905e608f20bfc36d02df34cc0dc817f067d05ae2ec80f902de05aa0bfc0e1054905be1aa84eb04be02e42ec8c8901d62a740b786270cee298c56b416f85ae34220b5c0b902be1c3454a40fb800202e42ec817f02be07e40af80630abe06ac0b581150886097c6c48b8701d6343c01a8857170e2a741188ad7010219dc07d8627084208f20b5c5a50dae075c0c8816f02d604241b68e991a3e2b4a0ebc6d70356075c06381ab06da2bc43ff810883af031c6e141ab86b6168a0bfc0010bb205fc0d541cb88fa03aa0d5c0b90da6300c3ee417f800202e42ec80cd170a0bac0758e77035502ee22280ba82ab110c2548361009a1a7c42a82eb0656017c22c40ef8846158a055c529015502f61cf8450817710cc03040018b1a0c2412d830112020d542ec80010a5203ba04cc27508f100062ec827d0b1a24041808309081a11d4000847280d710bc2048080801f09d417887310505000600086270bb21204002c47d06ad000604c800104b61abc2f285e30b060af405e81d7001e1a0c21e843b000a1b9c0bf885910ae1e443c4880903960b3c02781550f961d8403583ca801f096c00787d50b1a115406680390176118415a83791a4e0d5a0ebc355019a2d1400787d4817b1abc2f28355057a176417a82f701de10e426c80cd017a2d1415b8bf4817b136421c80bd0fca132204cc25b0bca160c1aa82bd0b7a026418585d901df1c3406bc6cf0d9a10cc3ee409981de0afc341809906aa17640668e8d01ae136423d81ab856a0d5a077c1eb0b7a096c35785e50bc6160c2ec800501de0b4438686d5019a0ad41ab825f0fd903be12d80ef01323a3406640ef801e1e3206bc7930e5a2ba4066409982f2061404c8356817b02f43ec879108c616540e5400588aa0d5415e81ff0dce075c42c81330fb21e4427681cb0b2a00e4119400184b61abc2f285e30b060af42ec836d047a0bcc23f80eb000200140f485bd03fe1b9c21e81ef03ae216442b87550ee604cc3cb878905aa071c15582a901de06ac06b8298800b0004075823d05e61abc2c182bd05ba1b9c313800485bb216442b85930f1232b40c782c905aa04ca000c0eb047a0bcc3578583057a00040f5817f0ada10e416e8005800a12063868ce885bb189c73d86e7025a216442b87910f12072c16e82ce88ff1764237447d856a033223dc70d155210cc366430b8d5e10e426c876303fe1f9417a82f70616130a23cc4010d2511d6133847381d611be38689f8881b1634180840d120107f646e848d18220dfc0fe446d88a2363c03c440d948203e2184c58d059a0c02183c6550b5e10346754043861219540118042860309f411d85db017100c60498275006208fc533830880630c04374830706120e0459380308603024c13a823f804631f423641f984fa177411d4031806216da0a6c23f03f1024e48480eb1422050404982cd128d024e04980911275024e07589410602196c1998d95106e076451e894b012605344628d7488cf0ae401a891c88cb06f4431445b81ba2a8208ec49f0239038e22180e2829312a40a4404588ce0112037c6b500dd116625d851e88af12ec28d41058976) (q (ReplayFast.packedGroup 6 0xefc06e84831122189c50f8124840b0afc64f4201861e041a0c7c1070096037418781088273244c15c8940820f041c5f1411f880220c43494107823e012c09c80390d3a20d450e8189020e14a42928129031e03fe2008329104e074c222843301fe2f1a08fc04b031e047c09c803917be20d450e8201011a04a2100c52912aa07860c08420823f012c09c803904022f7a046c11f0106193c03540838802209c0f08083011a27cc1dd83c2840320d450e818f01ba1acc0c086dc831f012c09c80390d3a20dc41a8a57143a080464c8129031214942948401065211142198bc719be386c6d881d2823f0b9408f8329040a11145058da1031d0806100812902720b7620083291d721a4c16a8a0a840304a42dc804b027200e434e820109ae0ca2100c837144220fc3fc8835143a00e406e82ef146e14a461f82dd04010bbe715897685bb33640f28707129d0b5620083bb16210b16349828b86fe0c82135c9190942265a09cc139025208761eb81490781059e0c48529020d04e6094804106522e1412c8166824b1104092404b8fd204e4025821d01da260a131c97d092e25b209cc7e90096087409c826306d603746bc849b0515098e0258d270739092644683d2843b032c09cc04b05aa0dac094406985622582025c7e905ce012c13180bd1a39012e0258139128626844cf82630e1e037434e8835143a327c1788e1d15d60efc034869106fe2ff209cc263017b08740f1404b84c60b74135855d009604e434e8835143a20dc40480dd049210dc21c840f017a0a0a124c69d106a287441b880904920a0e14189448493037431486af193e27ac1628c0682731a7441a8a1d106e202406e897b1d420bbc3a28569193e2cc41fa84bf02720bd4124404b8d3a20dc5108d4d03c602bc0bc808f12f6012c3048b97023e386c59a426b84c60b744d485830d5e25f406e826b051b10fc4a3426b85ee35340f18439015e05e4135874d0ffa1f542cc804b0bb21822131c26312c204a438782b104f224da131c12904c623a46d5426385ba0bdc18080dd17be20dc41a8a1d060a10e417b86b101ba098c2c189590566245a131ca2114ae0b943d3826313b60a3426b817919521822182c97b187e327a180c95b02521c3c158827912610bde207838a817b2cc42b4852501790bbe41a897b1a9e24f2174c46516690b763f480cb05b9086e25381750886143430481e301920c4c59040cb894e110c2ac81750a1a0bbc4368939010206fc67f80cb07ae283c10d8b9717f1032e4368939094e110c2ac8081037e33fc286847102ea1c3c06586cc85bb1fa416ac0e302510b2e43684a708862d441c240e3894e110c2868609062611c410680e2850b316c2e440cf8252008e0678022845308a414242c7858e144c20d42c99d120422100c52908721ac441a806504010b0661d812284ab2544249895481df20fc3fc88371442136424983d901dd091622781bd0b6109064048a5715ee0f1c2b441ad928a1de44a04187848206b40c38132848310e42718c0c840f103c2008413048105ee200817a83831a4412a41ad88720d2c0d6418f93a6063a02cca6900b209140b540438826103c200845080470704011804316ce1bd41bf8d230919015e26e805682c3058429b41818c4e298a092c44d08a230440c089e88197032c4e98125040d032e5cb80ca855733141c642a18952110c1bd85de81c7038c1b3426187c60982022c3930089038e19880e281cb0394030429d876600da082c10501590a662d18e7706c62e145d642838572245a123c23d0dae0db41d6856083fb0dec2568645085a368c66e41af81ba28dc1fc8441035e1f7417486b30dc21494228844d07ba07f20d7ccfd146e110436983f90a4a11442268b5107c2091c1418299035e046423b8d9b0b5d0a6622083f9089a11445cb818103fb07f423b424788820fe43e68c550232060423b42418d9a1b4410f8451089a278471c4195819232245ae836306b6018401b81b3032908de1bd8af0845f39642368294828b1a4460480c680f301e4228814516e9082627088ec840b0eec2e741db987217fc60c81da83e704341da81f500f211440a281f2839f12443588529087213642b787f50fe61fc43ec87a1143a11742618b310dba073c1a2833d07f62fba089c6310225073e1488b9902261b72086c64d0219063e2e783b500c105fe09a818b058203dc26081cd0ec5007e2cb859f0b0e082400f412982522f9c14c412d883e04b424e8d9502da18c44e2883709e213bc51e824f040a1b02096cd9514362c62094cbe7047904361dc85ce81fb042c20383b9082a114207dc835143a14a426d80fc81e70ed422840958872124c26c829d08bd0136254804d06f62d44019839707ca1014218407b802628f423386bf129501762038b488097135c441840e806323d401840018002002c07d403191a20a8200bc01706fe113c19c400b806200042ec805d01f2012c287850b0a1a2b5425385590015012e000804b02b21764005404b80ba03e403d80010e2a012a02ec09500021c5401885d901e6002c49c805c8217102c2088060812b042c0008e5f1202176404a410b8062115403d80010e2a17640858097067e0bfc0ac80e100b215f451a89cf158a10ac0868c28821701ec00085d91202091c0ac830d1cf608da079c001084e1c542ec86430ce5) (ReplayFast.packedGroup 6 0x2411e82bd04b614a4034823b02ce01bc2b6885710be03dc07a85890b161e842618131074a06a4006406980120084034802880df1abc26c852917f6335c598402180ca03e41aa801106ae002411e82bd005202e4010807704760bb412d806f0022047a037c6b309b210e4294856d03ca215c42d87a116d2132426280f701ea07341158113055a198412681c88043076403283ab04fa000405c80f906aa00441ab8009047a0af412d86af00de08ec1928073075a0bcc3b68c371d56106420e885910ae2c8c2c98cad02fa0082039c0650d5e03e41aa8009087214a4123406f8d5e019407c835500220d5c004823d057a019c26c84390a520eb412387630e9218d431987e500de132409884c3098a0e9c07b80f5001a060c0d3816880cb01141668065001200a402280698e1a0b9430686d50022319411985a3032208dc5634065801200a4022827300ce196c0088065125a24ac49b892f1246249c2948583087215b2032c06905621ac44aa895904aa255c4a8852909b210e43eb8a1f09d20194319820f0f9e03ba014c07305da00a2039c045059a00a200bc1e305ca1c340088cff063a09746794009802e00240128017001201660f1827500220ba42374009802e0024014c0110211005e014801703c6064428e4017808a0bb400b402983b2011405c801104b6005c17281e302f200a4192800104fa0eac5918b7905e20a7c0c38cfe8053005c00881e305ca05c200bc04500220d9200ac04505d9004600b8015002207641b6830f00b1005e008825f0552349c02140158022037405c8681047600541aa81d9002e0db412d81e3061e349c192817900020a9c09140158022037405c86830d0207641b6830f1a4e032c0148001024603e406680e701d5004600a80110e1a0b9452a8a2c8097056417f8322802300545208011002a097c386804b104e0dec538844f0fba01cc73d867b1b4616d2039cab31846074a025c01504be012a033c70d01ae185453680bb1571004600a825f0022012e094804380822b6200ac0150472019c022804b04fa010c1aa801505da096c039808d1a4e0872046c0b904760a5c091407386aa14a40a24067808a0054025800107560bb40218355047602e412d832501f21ccc0918039019a09f435782bd1a4e08f41d68c3710b2215c42e876310121fe421c89eb01fe07a40f383290a4a135c24a829280970054025830f020d012e02280f9002a0bb4021835504b60c3c194823d09ae012c0468a63019a00e435885290872189c36e88590fb2067c074845e80970114187823d01f2010c1aa801505da096c11d8123039e0b72021c01500531c3c13c40158096005401481d900cd005602582e7008a02e402581d904b6000413e83250d5e005407c850d094e05d422180cb08e20b2c11e833b0a4a2a4c4584015808a0eac13e80010172012c0ec825b01d608ec0398d270246033419a8015008501ce022804b03b2096c13e86af07560c9400080b901d608ec11e826500e6048c19a8c8500871ff40218807073e15a2039c073005e10e4292824680e71c3c103404b83b2005e00b804b00cf01640944017808a08ec05c825b00960c9413e8355002e03e473181231a4e04a200bc0450172012c1d581c304b609f4357832500020d5411d844300ce0dbc0398d270296048c02082a7163205e440e881b03aa0a6c404825904a622c42e381f706760e7c00b8b6702ee037a033c04504b6012c13e80671a4e110c02280b906aa08ec09182970a4a14a40924067808a03ac02281aa8097012c022805d800a03aa025c30f025101160ec804b00ce267405f808f008a260c09c8d4d03c602bc0c8809500b901160478045017d023e05f82e50096019c4ce89b5134e04e46a681e3015e05e40d68983014e025404789af02e20b9471a80bb065106b60f181791a9a0b944ce80c9123e128404789af13a61f345c28211042e35c40f8414588820ca209cc0670ae9049e101824e820f0b940a28a8106521a4c09785150a2e0dfc5e3846b064102fe0338d1c8107020c1bd842f0735019e09c80bf035a078c0c8805d0272041c0d68d4d017e078c0cc8191015e019c13a804b0072049c0d78a1f012a3a820d7c913057624aa093c2e50c0631540fa812707be115a0d6c04b01ba042405f813900b2012c06e8109061e04e2083c139017e041c13a8d4d03c62f940c8835f031f00dc1c483af02d724e401841078492041c09c80bf00c601045e7816a820f02fc0838045049104e609c8be2808b0bac17280450da504e605f82390251041e3018298817f04e418a8107017e0a3409cc18f0272067648a82bb1259061e11a8c8a8273041c09c827508ca041c0c7813903c60b94025819d042e07c41c0818700720a841ac4187820e012c09c82e503c6063c0ce8217053e0bc4227818704ea185c0bc808f0d3a116c4ca88350a4a287424681af1059063e08380bf0271061e083813903c60b94025820102e309d40b8893903e223d4645417196e635c41558b348147113c12280a30f5104e6177804b057e063c09c80390d3a20d450e88371442295c06e861711c21b6c443818b02e21eac0d682f50572219448b8187048106b606e8945035a090217ac90f057224f2177c9150572250a15fc04b01ba042402586b30272041c0dc804b0886349c0a583590d3a20d450e81af05e2))) (q (q (ReplayFast.packedGroup 6 0xbe01781fd01e10056000801500a221fa072c9131a0e243a070c40100b9033e0008adf015e03b465240b780020eec11740b380fa105467783c481572554438801080db0fbc14e847680b7000413a803f06be017c67f8a3501c233ec0ae819718c100fe000827500b60b8c5d48e5d007d01a6000806d07da055202ecb49000100de27a82db1699001e24d80dd0872138465280f70166001a01ac0010326063457680e48027112c623401189b602aa007c00104ea1ca444f80371ae500161408001800a0504094800100ba003c000825b02520014075806f0022129c221886d0ab224e4018808116ce06fc1bf82a5006a1214009885701dd00160008005025201764f1805c800b033c000825b00de003c11d80b90bd60d5409480eb000a048c20f812d06ae0c3c19282d701c5001609480010009004e0df80b9047601bc0818da706ae212c187825316be0a6c724827c800304a4124800113c606e400884a710da110c2ac893901020efc59f825306fe2d7c54f8b61065e15c418e40018002004c0344001800204a2011cbb10b1e13844bb400180460374084800f015203740948d27061e278c1ac8283017a1a7441b883514ae28f401a8001143a221405d8d9d128e13bc05b81bb193d03ce313808c81271004079400f812604a400783d3025b22340e54093825205bc1e981cb025205bc62b8093025205bc6ab412b953a38bc38183e906e6155c675402f885a12b41bd802f19b904961a78b42824306dc73f403384be00ca004c0090521047e004820881f700240bf407b801203ea000c00100f50446004812c820f000474540ff801204aa07bc00904e102a600080a881eb002416f40ef8012120a074c0011c31039e004889681c700245cf40db8002240206bc0011ce9032e0008e068187002453d40c18002372205fc00118e902f60008d30817700246a140b78012238205ac0091491029e0008c8c813700242c940998012293204ac0091731023e0048852811b00244f340778002068a039c00112bd01be000815e80d300044a5406780022472032c0011301016600482ce80a700244f5404b80121722024c0090d89011e0008934803719042a5825f0cf608c40234015896610b400a801b15da087c10c867b1cf6056406140458a8a2d42021c6410e0633a201dc44310da0dec62240338bb2076c2d640298bb216b431d8a0c80371c5400a842d18862bb200ac4b30b0200cc73d82f91742095c04040118002002400a80b902be004411d85eb01f203ac014835509d61afc42587d90036075c19940298282006e0008129002a02e40af8011047617ac075801b0052212c14d803a8053000400a81290172057c008823b0bd603ac00d884b108a0a6c1b280430d1200a42cb40438012099c3a6830f075500ee05c86810f3a165c1ab80299a4e0e3a00dc0011b4e057a00ac2f505de004400a801b007600d441b80291c0500ee0008011002a114c00dc0010012252c4a0894709d6124c4e2401585ea0504000801b007600544d28969134e125c04d8aaa802b00ec00d812918ae0c3c1ce80148077006c014c1291a4e315a00dc009000200444a58943129a251c2f5801b1276125c5558349138a20dc27984f514ae28f438f801f038612da00dc011128e250c00d849b1211006e000800912962714270802080230b34094802901f202e4008803b071e006a01dc129005200160758d270009006e0008355024612440af84eb01d600ec1ab801b030a1a043418aba8037006c12d402980020044014804312ee24f44c080b712c5010e0148129008601144a14043802204a40148043008b00ec62b404380020374049894b128224ec1a4827b0592251201dc25f008500a60948d270491009627981108007037434e8003106d00460948011019a03ac15a800f06ad004600881288043104c0bd4011812e0e7400880c100423a241244021812e005415c8914802b004c2d682b9122e24342c18ae713be1a72009c00108a5004604b839d127a242449d869d106e295c0088e8905762482008c0011286252c2d680db15cd003e38a825f00960f42004c013000300240128021002a0db413a81e303de00840048025002a0db413a8019005200240128021002a0db400881e3001e0b9401d8171004a002406e80b9004200541b681e302f2096c3408001064a2c8c33f403b801203741aa80250042005412d836d0a520262014c009004a008400a80bd06d90096010802500120aa402c8020802f0abc11e4009802e1fa400440178012008400b821b01c5005e00b802900121c3c01082c7002a096c19282f704fa1ad41d5800101720af407c843900760eb4123874d0ec61d7414285330a621f54405834303d607a418d836b001a138c05a845e8077002401082f7002e03e421c8029002a1c3c163825b064a0eac13e800101720af40f181790b322c8c3fe80cd100e0dac01d402980121a54010401780120084022801117c600a400b815b0c11005e172801700a60bf407882228053005c02989390c860122010c02101d60044002402180220922004c02114820114066802114820114004823d002208fa010c029004204840328029004201bc12d83550022002411e800104fa01a4033823b186e216c5b48c3302460d3423c406f85ca2d6400a406980ca03e421c835509b2185c13e801106ae) (ReplayFast.packedGroup 6 0xaf2037c00300dd028e01a861d014501a622184a7014e01a200fc53305f621da002c005003d00060e08000810b0214000407180e20002062c213000103060b98000817f2a0400040bd86be000205bcadf000102ce13b8000815720c400040a994160002053ca8b0001028e59c8000812f2c04000408d86d60002028c05100010226644800081030f04000407d8bde000203bc37d000101ae589800080cf3144000405580aa000202dccfb0001011e5f2800080872d7400040358192000200ec2890001006e13a800080270a54000400f83320002001c0010006003c3758be2801f021c00080030666003c0338013018a13846b6801b02ae0dac1c3401b80060074382801a803b003c6b680030666019c00980c509c200e41c382cd02ad004e0008687001e35b4001804302ae019c1998da502820d640a584db070d003e00088390007000401a8be300060e540098275001e0154023806b02b6025c22783810a86123434e8cfb01be00740cc83b7021627641e2401380d600d45f18003001e01dc000805500b6113c0d040038002003c01a80131a0a011c5f1819d06d601ec035869d106e28f4510883501da289c2fb8a030bd6000a03dc00102b6150c13a8401016d01d607783b900ea041c06580b301f901d632683b90429004e0358035001e0374054804717c606bc01c869d106e20d40848a3d1012287406080ef0bb2039468382bb124d003e000803517c609d45f2800f06be017c009806988860222009c00f006a341400081af17c609d45f2835f008e004c1ac869d02aa0382009c0690025003e01a8be300d6003c032c86d02b5003e5f18d05008e06bc0078359035e06745f180471a0a0374007826b028a17ac0c08318806b000403580dd038601d42ae803500ca15d403380c502ae0dac0438d6d0d3a01f42f58387106e20f441a838300f613d42798a5716d2287416c88850db6093c0a1866102da1f44317803c80fb00140ab80c500ce35b434e85eb070e20dc03d84f509e6295c00f834900fa1b92032c03500ea01ac03280078002110c253800715da142c1708da105160452032c03500ea00040a4820d0a160f0201ac00100d6278c046836b1a4e1a7441b8a57006a01940748031017d00d6000808d06d6349c34e8835143a20dc52b80010e620bc413a8cb713c60c3c04080f30069023600085ef10da01d203dc69d147e32c203ac08700e901e6000805102060f045e3844900f101d6046806b0152070c053835900ce052c6b6869d106e20d452b8a3d143a028c03d8075018a13ac1c3815680eb0004028807480f7293c06e807b056602aa051c06b0152384c06e80bd0312221411685f7110e14b406b80a2814f023403580a901ba019c1a080390d3a042441b8835010628f44048a1d01810236000806b015209d43988cb705e2349c1ac869d106a28740468627010334342bc407d8566253a036c00102be097c043805102a616b40368c51022a04f41ba832706a619bc2d98399029a07441108e31052901b600080c708520d7433b86270632112c036406b82ba2f8c000808704be01ac38a802f008201c409081df0cf619f4078863b1cf6029c1ea868a80d705740af825f00d601ce020812103be00040398d8d050e10d40a3813b0e9501ce000844f1b1a282c1438a9d06fe02042468b0d027e1d2a035c00102ba019c0438d6d0aea057c227825f01ba0dec61d83b10b5a00e40628073141608c45318a9d1d3a189c586806b03a604ec121874b17aa0b441a883e71bde21341cf83b3101a279418c899480d71494092806a80e700040628c3b06f6019c0438d6d02be113c12f807301a20f6c082814713e604ec70082430e96281c3138bd505a206941a883e71bde212c426839f0f2e20344f289c112b101ce227807d03a5019e03982b300cd01f62928c3b06f603742d6807d020a10bc0c08124820b39ec71e407d987616b4227807d0c8610942048e010cee161405380af0209057e00081b30c3d05760ad807d067d056e000827502d5011e02382bb00cd003e34e800f02ab0374527807b00220aec434414b93a225520a4c1490001051600082750072004c5f28c511712018410b81f108120dda09ccb33000100c60008275006104c61fc805c81af04cc0da820f16f1005638a8014819f00046448b5d01ae0fac1ad804100c2282c0ca821f051d00760008837147a288407684e10872329c00e82d1019e2b7c0578ca50416098a084c837144203b45018108825f00042538268807f0004199807707f209d401f835f0896063c23b412d8002021c2278df703fd021e043800082230e54000409f9d4a027a021c00100a2010a05bc465105a02b60008275054628d424682ff0d95028e2d6899f135225ac0888994806b155445a40318002119405181a1146a00c406f864d1c01001e0008443094e2a2c01a886d08e201041308caf010206dc6944003800e000a03cc00114160eec05b82e300f101d600080ef0802040c3498c51022a0dfc16a80b708d20c82016c001080218ec1188b71187238045df8a0b13e601d401680ac8253000432585af16e20dd409740c181fe02ec52f80c11b9e081464d410d87420002084ca4f01ba02a4008820b132d00ee259803a82070fe402f844b03e503be0008275021a05aa007c3f9001d03b643c8983041625f2075ce730001)) (q (ReplayFast.packedGroup 6 0x3400480a7000602e400b80f909c203fc425829b16c6004c4268b691b82080c4068053044a0eac05a834301860f34428884508720e0c0fd83ff03d6006c1aa803d02c21f4409b808b075a027200dc00700de029c008800f0a56045a00bc0091a32195c00b401982820d52009c001001e01bc00880070006004c07c80b909c203fc425829b066a0604091401780020024001801100de003c1d580b9002e011419d835509b602d2009c0010012000c003806f0022001400780a70026213c3fc884d16d2212c14d862d0c56189c1d580b916c622c419d8017019a048c0a0834706aa0d6420f811d162e015c09340178012002c02280a50099004e001801100de003c05c8adb06aa0504004400f86660022006c6d7001300040058003000a01bc12d8325001208f41b6800d001e03e4270827e801f01bc002800b0002000c004836d04b60c940068319025e0d52006c00b0002000c0378011000a001c053800d00120db411e825b064a0eb461b82f310b2215c42d8e930f2e28f45b482d317860b6c00780f90192026c2798251029e1f1404383570026048c5a5824b1b82105c1d4818b1bfa162c0cd80d5038a2702009c06f000a000c000800b00120db412d8325047a0bcc749800f01f213ac0108354801f002c000806f0006001c0538011000a096c1928009047a0bcc61b8857147a2f0c16d82d310b62da41b68e93001a11540318123186600ac5a5400d800201bc05380050022000c003800b075602e4004836d047a096c1928c3705e6215c1618e931d5628f419683c9017617dc16d804f0f960ea41f98b4a801300240868055001900260008003000e029c005800500de004400483ab0172096c192815b021a0fc407c843909c2289c425884d108a0a6c40681fb066a012c71d85330a5207a40f383a3056e058c16d87d3007a038a004c0090026006c200815b08120e04056848500aa016c0ee80df001e04041db810b078a237408c811b016d004e00580010036011c05e805f06c601a40ad803f00fe06f40604009801200040018005001601bc0088007014e03e41d580b904b60c94200815b08120e042428013024604041c78335004a02d43fe872b14ae13d4403884d1036012c03d85f71b8207a40e1824e80270004001800b014e0044003806f0802056c20480cd0702121424780b904b60c940108355022e33b42758b410d6d0026000800300160044003806f0172006c12d832500ca056c1aa840916a2048c20f8b6b00d6206a003c001000609f2002c00100de002c00181f88003000c00083570062009a000c08700de004400180b9000a000407c8007024603d42238354800f32ec0024001800a001c2a28019094e0002003c00300de00440028129024602e419986d7002e16e41aa8adb083e31ac26d884d109e03341ac8b690ff215ac58b822702a208a2002c08700060044053806f000a02e412d80170b72001c07c843909c2289c4258845143a1e7c009823d06da0eb4179801d001210840f280f7003e026408980fb0efe071c02c82d903d9004e008806f000603e46938123011a023a003c00b0006001405c825b006208f4009801d000e0d5200ec01100de218456d401380760d02002c0030046096c014823d06da0eb400e80f9071e004c001806f05e602e400b81c31d26108427984f510b2215c14d8a3d000a1c7a009c003002201bc09180b901f203d41aa838f002e18c43178413019a0e74016829b0fb2303c2cb81790d12023c23084d7015e024c0338012805b000c008806f014e0bcc05c8017038616e43d1884b10b2039c06380370bee1c7c05081e50efa001406981350ffa01643ca816503d900761fc805100f2010408180350102018400e8aa48053004403780030046048c05c813101f203d41aa800b00ea01f2011cd270105005e008806f000617642f58089017100562b5810f0a5606c2008c00b000608ea006c44f00b9002e005800d010e005401780ab012e3632005c0030256000c037825b002a03e41aa84eb001a021c0558011002e002c683884b0fb2036419d80c51b19002e001800d01d6027c0054017802a00e2008c00d010e02ac23c400d80de000c014801501f2005c270800d005e0e3c06c80110fb2212c02482d1005a1c5412f8a2d0082056403880b0801b01bc0018011002e02e400a80f906aa00340118122801b01bc00183550022057411e801501f2005c2708439017230ec717827d0756096c1b68b2b023e14a418c884504de09b41fb86350c6628741d38095001900a600a808c8023000c0378011005200b61ab815d004f08f415780cc8023000c0ae80db059a0db412d801501f2005c1aa80110581008e0118a6b07b1005e001802d019a009c1ab815d002d009e017804108261c5412f807100ee19f433d810b1cf60564013402d800603340ae823d047e01bc001806d008200541c783550666096c05c80f904be00cc01681df1a0e0eac0bc859c80db01bc001833302ba096c00a80f906aa13ac61d80ff108a28740f0823c802b0054051855f00ce02cc54e812c802b0b340ae806d002a110c25380bf058a0212036c06d021a000c066801706ad01b6001806f06aa096c12f816f02be0db40368072819301bc05384f309ea050a008c00300de029c05c83d909221f6400840c7800601bc05380b9006e17dc09940a78006) (ReplayFast.packedGroup 3 0xf0012000c002806f0022004c0918017000e0044313862b0c5a00040018009003200340058357002a151438286f306060f3a00ac003000e0044037800f01f22d3c42787f910961f64009812306aa00e420f856f023a0054652400b827238040544001800200240058003000e003c008806f0c5a18ac0098123001a033c1ab814106aa0474066401980de003c001800909b60062009c003001e0024003801100de003403180f909c210e40488a6306f6044432b85b310020cec0218deb0b4d0036002806f0022000c007800900260034091801798d60062006c00100de003c0088005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476895 : (runProg 6 (evenMask 217) (s2476895,get4 s2476895 0) p2476895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h96 h107 h113 h115 h116 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476895 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),(R u71 Z1988 71),Z2783⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3923,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u107 Z2209 107),(R u57 Z2920 57)⟩,⟨⟨Z619,Z4012,Z619,Z619⟩,(R u96 Z1567 96),Z2360,(R u96 Z3297 96)⟩,⟨⟨Z856,Z4121,Z856,Z856⟩,(R u115 (R u107 Z1789 107) 115),Z2487,Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3830,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,Z2033,Z2803⟩,⟨⟨(R u65 Z399 65),Z3945,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u92 92) u123 123),Z2242,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4032,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1637 96),Z2380,Z3321⟩,⟨⟨Z896,Z4149,Z896,Z896⟩,Z1858,Z2586,Z3591⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3866,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1153 71),(R u57 Z2083 57),(R u115 Z2837 115)⟩,⟨⟨Z443,Z3972,Z443,Z443⟩,(R u29 Z1431 29),Z2289,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4055,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1698,Z2412,Z3382⟩,⟨Z945,(R Z1902 u69 69),Z2707,Z3656⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1212,(R Z2141 u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u107 Z519 107),Z3992,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u96 Z1518 96),Z2335,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4076,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1733,Z2444,Z3446⟩,⟨Z1004,(R u70 Z1941 70),Z2758,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),(R u71 Z1997 71),Z2787⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3929,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1303,(R (R u107 Z2220 107) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z635 6),(R Z4016 u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1579,Z2365,(R u96 Z3303 96)⟩,⟨⟨Z866,Z4135,Z866,Z866⟩,Z1821,(R u57 Z2505 57),Z3543⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3835,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1120 7),Z2049,Z2808⟩,⟨⟨(R u65 Z408 65),Z3949,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u28 Z1377 28),(R u107 Z2251 107),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z679 70),Z4039,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1647 1),Z2385,Z3333⟩,⟨⟨Z903,Z4158,Z903,Z903⟩,(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122),Z3613⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3875,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1164,(R u121 Z2100 121),Z2841⟩,⟨⟨Z466,Z3976,Z466,Z466⟩,(R u29 Z1450 29),Z2304,Z3198⟩,⟨⟨(R u71 Z730 71),Z4060,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1707,Z2416,Z3388⟩,⟨Z963,(R u6 Z1914 6),Z2722,Z3665⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3905,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1225 57),Z2154,Z2887⟩,⟨⟨(R u28 Z539 28),Z3998,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u96 Z1523 96),Z2340,Z3246⟩,⟨⟨Z814,Z4106,Z814,Z814⟩,Z1743,(R Z2460 u64 64),Z3472⟩,⟨(R u29 Z1019 29),(R u70 Z1949 70),Z2762,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u71 Z2004 71),Z2792⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3934,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1319 u92 92) u122 122),Z2234,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z647 6),(R Z4023 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1622 96),Z2369,(R u96 Z3308 96)⟩,⟨⟨Z880,Z4139,Z880,Z880⟩,Z1826,Z2548,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1132,Z2060,Z2815⟩,⟨⟨Z424,Z3958,Z424,Z424⟩,(R u28 Z1384 28),(R u107 Z2257 107),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z695 7),Z4044,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1670 65),Z2396,Z3341⟩,⟨⟨Z926,Z4162,Z926,Z926⟩,Z1880,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3635⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3879,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u96 Z1191 96),(R u121 Z2107 121),Z2846⟩,⟨⟨Z474,(R Z3980 u76 76),Z474,Z474⟩,Z1481,(R Z2326 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z746,Z4066,Z746,Z746⟩,Z1720,(R u107 Z2421 107),Z3415⟩,⟨Z980,(R u6 Z1921 6),(R (R Z2748 u113 113) u125 125),Z3690⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3909,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 (R u29 Z1234 29) 57),(R Z2164 u122 122),Z2901⟩,⟨⟨(R u29 Z586 29),Z4002,(R u29 Z586 29),(R u29 Z586 29)⟩,Z1534,Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4111,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1772 u43 43) u51 51),Z2471,Z3495⟩,⟨Z1037,Z1958,Z2767,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1099 70),Z2019,Z2797⟩,⟨⟨(R u1 Z377 1),Z3940,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1348,Z2238,(R u57 Z3012 57)⟩,⟨⟨(R u70 Z664 70),(R Z4028 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1633 96),Z2376,Z3317⟩,⟨⟨Z889,Z4144,Z889,Z889⟩,(R Z1848 u116 116),(R (R Z2563 u52 52) u58 58),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),(R u57 Z2070 57),(R Z2832 u51 51)⟩,⟨⟨Z434,Z3964,Z434,Z434⟩,(R u28 Z1391 28),(R Z2275 u76 76),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u7 Z706 7),Z4048,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1687 u113 113),(R Z2408 u43 43),Z3375⟩,⟨⟨(R u115 Z933 115),Z4166,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1892,Z2700,Z3651⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3883,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1200 96),Z2124,Z2856⟩,⟨⟨(R Z500 u43 43),Z3984,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u29 Z1490 29),Z2330,Z3230⟩,⟨⟨(R u96 Z775 96),Z4072,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1725,(R u107 Z2427 107),Z3434⟩,⟨(R Z1000 u116 116),Z1926,Z2753,Z3710⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3917,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1252 121),(R u107 Z2198 107),Z2909⟩,⟨⟨(R Z602 u5 5),Z4008,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1552,Z2356,Z3292⟩,⟨⟨Z845,Z4116,Z845,Z845⟩,(R u115 Z1778 115),Z2483,Z3510⟩,⟨(R (R Z1056 u69 69) u93 93),(R u7 Z1971 7),Z2776,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1069 6),(R u71 Z1991 71),Z2784⟩,⟨⟨Z315,Z3924,Z315,Z315⟩,Z1275,(R u107 Z2214 107),(R u57 Z2921 57)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4013,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u96 Z1569 96),Z2361,(R u96 Z3299 96)⟩,⟨⟨Z858,Z4122,Z858,Z858⟩,Z1799,(R u57 Z2493 57),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3831,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1110,Z2034,Z2804⟩,⟨⟨(R u65 Z402 65),Z3946,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1372 u92 92) u123 123),Z2243,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4033,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R Z1638 u92 92) 96),Z2381,Z3327⟩,⟨⟨Z897,Z4150,Z897,Z897⟩,Z1860,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3593⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3868,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),(R u121 (R u107 Z2093 107) 121),(R u115 Z2838 115)⟩,⟨⟨Z453,Z3973,Z453,Z453⟩,(R u29 Z1433 29),Z2297,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1701,(R u107 Z2413 107),Z3384⟩,⟨Z951,Z1905,Z2712,Z3658⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1216,(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z521 u76 76),Z3993,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u96 Z1519 96),Z2336,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4102,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1736,(R Z2456 u64 64),Z3456⟩,⟨Z1008,(R u70 Z1944 70),Z2759,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),(R u71 Z2000 71),Z2788⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3931,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1312,(R (R u107 Z2221 107) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z641 6),(R Z4017 u76 76),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1586 u93 93),Z2366,Z3304⟩,⟨⟨Z868,Z4136,Z868,Z868⟩,(R Z1823 u52 52),(R u57 Z2506 57),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1124 7),Z2051,Z2809⟩,⟨⟨(R u65 Z411 65),Z3950,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 Z1378 28),(R u107 Z2252 107),(R u57 Z3111 57)⟩,⟨⟨Z682,Z4040,Z682,Z682⟩,(R u1 Z1650 1),Z2386,Z3335⟩,⟨⟨(R Z921 u51 51),Z4159,(R Z921 u51 51),(R Z921 u51 51)⟩,(R Z1875 u5 5),(R (R Z2593 u116 116) u122 122),Z3620⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3876,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1170,(R u121 (R u107 Z2102 107) 121),(R u115 Z2843 115)⟩,⟨⟨(R Z468 u76 76),Z3977,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u29 Z1451 29),Z2320,Z3204⟩,⟨⟨(R u71 Z732 71),Z4061,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1710,Z2418,Z3390⟩,⟨(R u28 Z965 28),(R u6 Z1915 6),Z2726,Z3670⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3906,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 (R u29 Z1229 29) 57),Z2156,Z2888⟩,⟨⟨Z549,Z3999,Z549,Z549⟩,Z1525,Z2341,Z3247⟩,⟨⟨(R u65 Z821 65),Z4108,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1744,(R Z2461 u64 64),Z3479⟩,⟨(R u29 Z1022 29),(R u70 Z1950 70),Z2764,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z2011,Z2793⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1320 u122 122),Z2235,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),(R Z4024 u76 76),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1627 96),Z2371,(R u96 Z3309 96)⟩,⟨⟨Z882,Z4140,Z882,Z882⟩,Z1827,Z2551,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),Z2061,Z2820⟩,⟨⟨Z425,Z3961,Z425,Z425⟩,(R u28 Z1385 28),Z2260,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u7 Z700 7),Z4045,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1673 65),Z2398,Z3353⟩,⟨⟨(R u115 Z928 115),Z4163,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1883,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3641⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3880,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1194 96),(R u121 Z2109 121),Z2847⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,(R u29 Z1486 29),(R Z2327 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z752,Z4068,Z752,Z752⟩,Z1721,Z2422,Z3417⟩,⟨Z983,(R u6 Z1923 6),(R Z2749 u113 113),Z3696⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3910,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 (R u29 Z1235 29) 57),(R Z2166 u122 122),(R Z2906 u116 116)⟩,⟨⟨(R u29 Z590 29),Z4005,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u29 Z1547 29),Z2346,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z832 65),Z4112,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u107 Z1774 107),Z2472,Z3500⟩,⟨Z1043,(R u7 Z1962 7),Z2768,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3827,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),Z2022,Z2800⟩,⟨⟨(R u1 Z386 1),Z3942,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1362,Z2239,Z3052⟩,⟨⟨(R u70 Z667 70),(R Z4029 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R Z1634 u92 92) 96),Z2377,Z3318⟩,⟨⟨Z892,Z4145,Z892,Z892⟩,(R Z1849 u116 116),(R (R Z2565 u52 52) u58 58),Z3581⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,(R u71 Z1148 71),(R u57 Z2072 57),(R u115 Z2833 115)⟩,⟨⟨Z437,Z3965,Z437,Z437⟩,(R u28 Z1395 28),Z2276,Z3158⟩,⟨⟨(R u71 Z717 71),Z4051,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1693,(R u107 Z2409 107),Z3376⟩,⟨⟨(R u115 Z937 115),Z4167,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1895,Z2701,Z3652⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3884,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1202,Z2126,Z2859⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,(R u29 Z1491 29),Z2332,Z3231⟩,⟨⟨(R u96 Z781 96),Z4073,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1727,Z2432,Z3441⟩,⟨(R (R Z1001 u92 92) u116 116),(R u70 Z1935 70),Z2754,Z3712⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3918,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1257 121),(R u107 Z2200 107),(R Z2910 u116 116)⟩,⟨⟨Z607,Z4009,Z607,Z607⟩,Z1553,Z2357,(R u96 Z3294 96)⟩,⟨⟨Z847,Z4118,Z847,Z847⟩,(R u115 (R u107 Z1780 107) 115),Z2484,Z3515⟩,⟨Z1057,(R u7 Z1974 7),Z2780,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1071 6),(R u71 Z1993 71),Z2785⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3925,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1294 u58 58),(R (R u107 Z2217 107) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4014,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u96 Z1570 96),Z2362,(R u96 Z3300 96)⟩,⟨⟨Z860,Z4132,Z860,Z860⟩,Z1812,(R u57 Z2496 57),Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3832,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1113 7),Z2043,Z2805⟩,⟨⟨(R u65 Z403 65),Z3947,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1373 u92 92) u123 123),(R Z2247 u43 43),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4036,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R Z1639 u92 92) 96),Z2382,Z3328⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,Z1866,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3595⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3873,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),(R u121 Z2096 121),(R u115 Z2839 115)⟩,⟨⟨Z454,Z3974,Z454,Z454⟩,(R u29 Z1439 29),Z2299,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z727 71),Z4058,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1704,(R u107 Z2414 107),Z3385⟩,⟨(R u28 Z956 28),(R u6 Z1909 6),Z2713,Z3661⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3903 u76 76),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1220 57),(R Z2143 u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u28 Z533 28),Z3994,(R u28 Z533 28),(R u28 Z533 28)⟩,(R u96 Z1520 96),Z2337,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z804 1),Z4104,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1741,(R Z2458 u64 64),Z3469⟩,⟨(R u29 Z1009 29),(R u70 Z1946 70),Z2760,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),(R u71 Z2002 71),Z2790⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3932,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1317 u92 92) u122 122),(R (R u107 Z2222 107) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z642 6),(R Z4020 u76 76),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1616 96),Z2367,(R u96 Z3305 96)⟩,⟨⟨Z873,Z4137,Z873,Z873⟩,(R Z1824 u52 52),Z2541,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1126 7),Z2054,Z2810⟩,⟨⟨Z417,Z3955,Z417,Z417⟩,(R u28 Z1379 28),(R u107 Z2254 107),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,(R u1 Z1658 1),Z2390,Z3337⟩,⟨⟨(R Z923 u51 51),Z4160,(R Z923 u51 51),(R Z923 u51 51)⟩,(R Z1878 u5 5),(R u115 Z2639 115),Z3632⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3877,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1176,(R u121 (R u107 Z2104 107) 121),(R u115 Z2844 115)⟩,⟨⟨(R Z469 u76 76),Z3978,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u29 Z1453 29),(R Z2323 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z735,Z4062,Z735,Z735⟩,Z1716,(R u107 Z2419 107),Z3410⟩,⟨(R Z974 u52 52),(R u6 Z1918 6),Z2729,Z3675⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3907,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1231 57),Z2158,Z2889⟩,⟨⟨Z580,Z4000,Z580,Z580⟩,Z1526,Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4109,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1745,Z2462,Z3483⟩,⟨(R Z1027 u5 5),(R u70 Z1951 70),Z2765,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z2016,Z2794⟩,⟨⟨(R u1 Z373 1),Z3937,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1321 u92 92) u122 122),Z2236,(R u57 Z3000 57)⟩,⟨⟨(R u6 Z651 6),(R Z4025 u76 76),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1628 96),Z2372,(R u96 Z3310 96)⟩,⟨⟨Z884,Z4142,Z884,Z884⟩,Z1830,Z2560,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1142 71),Z2063,Z2821⟩,⟨⟨Z428,Z3962,Z428,Z428⟩,(R u28 Z1389 28),Z2261,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z701 7),Z4046,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u65 Z1675 65),(R Z2404 u43 43),Z3372⟩,⟨⟨Z929,Z4164,Z929,Z929⟩,Z1886,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3642⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3881,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1196,Z2117,(R u115 Z2849 115)⟩,⟨⟨Z486,Z3982,Z486,Z486⟩,(R u29 Z1487 29),(R Z2328 u125 125),(R Z3210 u122 122)⟩,⟨⟨(R Z760 u32 32),Z4069,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1722,Z2424,Z3424⟩,⟨(R Z998 u92 92),(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125),Z3707⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3915,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1246 121),(R Z2167 u122 122),(R Z2907 u116 116)⟩,⟨⟨(R u29 Z596 29),Z4006,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u29 Z1549 29),Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4114,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u115 Z1775 115),Z2473,Z3501⟩,⟨(R (R Z1051 u69 69) u93 93),(R u7 Z1967 7),Z2770,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3828,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),Z2025,Z2801⟩,⟨⟨Z391,(R Z3943 u76 76),Z391,Z391⟩,Z1365,Z2240,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4030 u76 76),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 (R Z1635 u92 92) 96),Z2378,Z3319⟩,⟨⟨Z894,Z4146,Z894,Z894⟩,(R Z1850 u116 116),(R Z2566 u58 58),Z3583⟩⟩,⟨⟨⟨Z163,Z3862,Z163,Z163⟩,(R u71 Z1150 71),(R u57 Z2074 57),Z2835⟩,⟨⟨Z440,Z3969,Z440,Z440⟩,(R (R u28 Z1400 28) u32 32),Z2283,Z3178⟩,⟨⟨(R u71 Z720 71),Z4052,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1695,Z2410,Z3378⟩,⟨(R u115 Z939 115),(R Z1900 u69 69),Z2704,Z3653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3885,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1204 96),(R Z2138 u58 58),Z2862⟩,⟨⟨(R u107 Z513 107),Z3986,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1499,Z2333,(R Z3232 u64 64)⟩,⟨⟨(R Z787 u76 76),Z4074,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1730,Z2435,Z3443⟩,⟨(R (R Z1002 u92 92) u116 116),(R u70 Z1938 70),Z2755,Z3713⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3921,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1258 121),(R u107 Z2201 107),(R Z2911 u116 116)⟩,⟨⟨Z610,Z4010,Z610,Z610⟩,(R u96 Z1565 96),Z2358,Z3295⟩,⟨⟨Z849,Z4119,Z849,Z849⟩,(R u115 Z1784 115),Z2485,Z3517⟩,⟨(R u6 Z1060 6),(R u7 Z1977 7),Z2781,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1073 6),(R u71 Z1994 71),Z2786⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3926,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1300,(R (R u107 Z2219 107) u123 123),(R u57 Z2924 57)⟩,⟨⟨Z633,(R Z4015 u76 76),Z633,Z633⟩,Z1578,Z2363,Z3301⟩,⟨⟨Z863,Z4133,Z863,Z863⟩,(R Z1820 u52 52),(R u57 Z2497 57),Z3534⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3833,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1118 7),Z2045,Z2806⟩,⟨⟨(R u65 Z405 65),Z3948,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1374 u123 123),(R u107 Z2250 107),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z677 70),Z4037,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1644 1),Z2384,Z3331⟩,⟨⟨Z900,Z4152,Z900,Z900⟩,Z1869,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3596⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3874,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,(R u121 Z2098 121),Z2840⟩,⟨⟨Z457,Z3975,Z457,Z457⟩,(R u29 Z1440 29),Z2301,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4059,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1705,(R u107 Z2415 107),Z3386⟩,⟨(R u28 Z962 28),(R u6 Z1912 6),Z2721,Z3663⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3904 u76 76),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 (R u29 Z1223 29) 57),Z2150,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z538,Z3997,Z538,Z538⟩,(R u96 Z1522 96),Z2339,Z3237⟩,⟨⟨(R u1 Z811 1),Z4105,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1742,(R Z2459 u64 64),Z3470⟩,⟨(R u29 Z1013 29),(R u70 Z1947 70),Z2761,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1079,(R u71 Z2003 71),Z2791⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3933,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1318 u92 92) u122 122),Z2223,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u6 Z644 6),(R Z4021 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1617 96),Z2368,(R u96 Z3306 96)⟩,⟨⟨Z875,Z4138,Z875,Z875⟩,(R Z1825 u52 52),Z2547,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),Z2059,Z2814⟩,⟨⟨Z421,Z3957,Z421,Z421⟩,(R u28 Z1383 28),(R u107 Z2255 107),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z694 7),Z4043,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1659 1),Z2392,Z3339⟩,⟨⟨(R Z924 u51 51),Z4161,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1879,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3633⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3878,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1184 u32 32),(R u121 (R u107 Z2106 107) 121),(R u115 Z2845 115)⟩,⟨⟨(R Z473 u76 76),(R Z3979 u76 76),(R Z473 u76 76),(R Z473 u76 76)⟩,(R u29 Z1454 29),(R Z2325 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z739,Z4065,Z739,Z739⟩,Z1718,(R u107 Z2420 107),Z3412⟩,⟨Z978,(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125),Z3689⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3908,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1232 57),Z2161,Z2893⟩,⟨⟨(R u29 Z583 29),Z4001,(R u29 Z583 29),(R u29 Z583 29)⟩,(R Z1532 u93 93),Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4110,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1746,Z2464,Z3491⟩,⟨Z1034,Z1952,Z2766,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z2017,Z2796⟩,⟨⟨(R u1 Z376 1),Z3938,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1322,Z2237,(R u57 Z3003 57)⟩,⟨⟨Z656,(R Z4027 u76 76),Z656,Z656⟩,(R u96 Z1629 96),Z2374,Z3311⟩,⟨⟨Z886,Z4143,Z886,Z886⟩,Z1847,(R (R Z2562 u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1144 71),Z2064,(R Z2829 u51 51)⟩,⟨⟨Z431,Z3963,Z431,Z431⟩,(R u28 Z1390 28),Z2263,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u7 Z704 7),Z4047,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1679 65),(R Z2407 u43 43),Z3373⟩,⟨⟨(R u115 Z931 115),Z4165,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1889,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3645⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3882,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u96 Z1198 96),Z2121,(R u115 Z2850 115)⟩,⟨⟨(R Z496 u43 43),Z3983,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u29 Z1488 29),Z2329,Z3211⟩,⟨⟨(R u96 Z768 96),Z4070,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1724,(R u107 Z2425 107),Z3425⟩,⟨(R (R Z999 u92 92) u116 116),(R u6 Z1925 6),(R (R Z2752 u113 113) u125 125),Z3708⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3916,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1251 121),(R Z2168 u122 122),(R Z2908 u116 116)⟩,⟨⟨(R u29 Z599 29),Z4007,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u29 Z1550 29),Z2351,Z3291⟩,⟨⟨(R Z840 u113 113),Z4115,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u107 Z1777 107),Z2482,Z3509⟩,⟨(R (R Z1054 u69 69) u93 93),(R u7 Z1968 7),Z2771,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3829,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),Z2028,Z2802⟩,⟨⟨(R u65 Z396 65),(R Z3944 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u92 92) u123 123),Z2241,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),(R Z4031 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 (R Z1636 u92 92) 96),Z2379,Z3320⟩,⟨⟨Z895,Z4148,Z895,Z895⟩,Z1852,(R (R Z2567 u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3863,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1152 71),(R u57 Z2081 57),Z2836⟩,⟨⟨Z442,Z3971,Z442,Z442⟩,(R u29 Z1430 29),Z2287,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4054,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1696,Z2411,Z3380⟩,⟨(R u115 Z942 115),(R Z1901 u69 69),Z2706,Z3654⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3886,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1207 96),(R Z2140 u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u107 Z516 107),Z3991,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1500,Z2334,(R Z3233 u64 64)⟩,⟨⟨Z792,Z4075,Z792,Z792⟩,Z1731,Z2440,Z3445⟩,⟨(R (R Z1003 u92 92) u116 116),(R u70 Z1940 70),Z2757,Z3729⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3922,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1263 u93 93),(R u107 Z2205 107),(R u57 Z2919 57)⟩,⟨⟨Z613,Z4011,Z613,Z613⟩,(R u96 Z1566 96),Z2359,Z3296⟩,⟨⟨Z854,Z4120,Z854,Z854⟩,(R u115 (R u107 Z1786 107) 115),Z2486,Z3519⟩,⟨(R u6 Z1063 6),(R u7 Z1978 7),Z2782,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476895 ok2476895)
