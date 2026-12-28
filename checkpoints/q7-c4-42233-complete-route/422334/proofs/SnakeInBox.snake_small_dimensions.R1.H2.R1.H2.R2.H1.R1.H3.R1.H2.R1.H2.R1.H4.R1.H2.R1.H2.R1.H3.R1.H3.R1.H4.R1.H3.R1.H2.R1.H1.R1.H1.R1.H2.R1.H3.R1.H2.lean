import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1821197 : Store4 := (node (node (node (node (node (lf 286739) (lf 3825639465) (lf 1908841) (lf 286739)) (node (lf 84122774184073) (lf 13356277955) (lf 679987) (lf 84122774184073)) (node (lf 1368227) (lf 14832771277) (lf 3424567) (lf 1368227)) (node (lf 15906218155) (lf 120960977551514) (lf 3539327) (lf 15906218155))) (node (node (lf 1417373) (lf 105016045559963) (lf 1049465172316979368) (lf 1417373)) (node (lf 120407194837147) (lf 125908377247941) (lf 210014640652382) (lf 120407194837147)) (node (lf 810742502202319010) (lf 14966972619) (lf 3490121) (lf 810742502202319010)) (node (lf 11879702695) (lf 778331) (lf 116559507521576) (lf 11879702695))) (node (node (lf 84672462880915) (lf 103916399665309) (lf 15906726117) (lf 84672462880915)) (node (lf 12684861589) (lf 128107668906181) (lf 3178761) (lf 12684861589)) (node (lf 1035927981531652258) (lf 5704933395) (lf 3424613) (lf 1035927981531652258)) (node (lf 3557187603) (lf 1585317652275527712) (lf 109963377180726) (lf 3557187603))) (node (node (lf 954848893111279762) (lf 4228309023) (lf 131407344877774) (lf 954848893111279762)) (node (lf 8191210140627843104918) (lf 129206509478091) (lf 3195163) (lf 8191210140627843104918)) (node (lf 129204361732267) (lf 1777753) (lf 3359091) (lf 129204361732267)) (node (lf 846777897163456660) (lf 13134604255219358924836) (lf 128656283091016) (lf 846777897163456660)))) (node (node (node (lf 1597603) (lf 12416639157) (lf 7047274537) (lf 1597603)) (node (lf 101715094446217) (lf 1663171) (lf 7852433461) (lf 101715094446217)) (node (lf 55528894275619) (lf 15906611405) (lf 3350935) (lf 55528894275619)) (node (lf 12684992677) (lf 6241869853) (lf 102264782405656) (lf 12684992677))) (node (node (lf 148439304618014) (lf 104466222637210) (lf 1630363545428901930) (lf 148439304618014)) (node (lf 120409073901723) (lf 1026937276964839618) (lf 1720439936224313406) (lf 120409073901723)) (node (lf 1368103) (lf 8781650092566125297862) (lf 3424597) (lf 1368103)) (node (lf 16040452267) (lf 6376087583) (lf 126455112319016) (lf 16040452267))) (node (node (lf 46732801155093) (lf 12685058221) (lf 15906676909) (lf 46732801155093)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 3244301) (lf 2080595991)) (node (lf 6789194545579406164104) (lf 102762974726248130400632900) (lf 3424615) (lf 6789194545579406164104)) (node (lf 31339638579221) (lf 1876131) (lf 126456051843126) (lf 31339638579221))) (node (node (lf 30238650343447) (lf 105015575691422) (lf 7315529777) (lf 30238650343447)) (node (lf 270361) (lf 129207314768067) (lf 3227943) (lf 270361)) (node (lf 129205167055019) (lf 14564368585) (lf 3506547) (lf 129205167055019)) (node (lf 105015777091751) (lf 15906676933) (lf 128657088397396) (lf 105015777091751)))) (node (node (node (lf 145138219417609) (lf 12416622761) (lf 7047028777) (lf 145138219417609)) (node (lf 7969822186296669536392) (lf 55531042054213) (lf 1908953) (lf 7969822186296669536392)) (node (lf 10773132750418941878306) (lf 5302214727) (lf 3473729) (lf 10773132750418941878306)) (node (lf 3288719403) (lf 14832853205) (lf 119856968712216) (lf 3288719403))) (node (node (lf 13825851550) (lf 1548349) (lf 15772246187) (lf 13825851550)) (node (lf 981886983818403986) (lf 56630151028807) (lf 3219847) (lf 981886983818403986)) (node (lf 56628540137507) (lf 663629) (lf 3375457) (lf 56628540137507)) (node (lf 401455) (lf 6376104017) (lf 109963242962996) (lf 401455))) (node (node (lf 117108257235091) (lf 4228341815) (lf 909419) (lf 117108257235091)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 3211535) (lf 12819112095)) (node (lf 8560118009301034123400) (lf 102762974726248130400518164) (lf 3457387) (lf 8560118009301034123400)) (node (lf 93091568007182266614972436) (lf 1925315) (lf 1523770) (lf 93091568007182266614972436))) (node (node (lf 100615985504407) (lf 1441185969646010416) (lf 1657385143260282928) (lf 100615985504407)) (node (lf 1335331) (lf 7315497035) (lf 3195179) (lf 1335331)) (node (lf 1417261) (lf 1794139) (lf 3219847) (lf 1417261)) (node (lf 101167352037526) (lf 1062977070777794724) (lf 1917034) (lf 101167352037526)))) (node (node (node (lf 11275534473) (lf 11584834534455804051498) (lf 15638241481) (lf 11275534473)) (node (lf 50031738724379) (lf 125908377182403) (lf 1941725) (lf 50031738724379)) (node (lf 99517413531813) (lf 14027448523) (lf 3178821) (lf 99517413531813)) (node (lf 4228243495) (lf 14832804045) (lf 98967321215016) (lf 4228243495))) (node (node (lf 1812127763) (lf 33539064504365) (lf 7315742797) (lf 1812127763)) (node (lf 12684861595) (lf 1646665) (lf 3482023) (lf 12684861595)) (node (lf 100617059377319) (lf 14027440328) (lf 3490145) (lf 100617059377319)) (node (lf 11879694504) (lf 1585318752055656528) (lf 125356405981236) (lf 11879694504))) (node (node (lf 117108525703317) (lf 516151) (lf 7449927727) (lf 117108525703317)) (node (lf 14966579355) (lf 58829979607107) (lf 3227927) (lf 14966579355)) (node (lf 58827831894059) (lf 120960776315028) (lf 3441009) (lf 58827831894059)) (node (lf 103366442524836) (lf 59930162274341) (lf 116561655005256) (lf 103366442524836))) (node (node (lf 1253401) (lf 1441184869865881632) (lf 958547) (lf 1253401)) (node (lf 11208532131) (lf 13758980293) (lf 3424565) (lf 11208532131)) (node (lf 7315234853) (lf 122610245001371) (lf 3408255) (lf 7315234853)) (node (lf 31339772813353) (lf 13208400242012120989734) (lf 126459138850916) (lf 31339772813353))))) (node (node (node (node (lf 141841429446674) (lf 3825639449) (lf 7047274597) (lf 141841429446674)) (node (lf 101715094462613) (lf 13624713411) (lf 1666396741098422322) (lf 101715094462613)) (node (lf 1400995) (lf 15906513101) (lf 3473719) (lf 1400995)) (node (lf 11879686309) (lf 122060489179290) (lf 92369177608216) (lf 11879686309))) (node (node (lf 1679517) (lf 103916399583387) (lf 1925227) (lf 1679517)) (node (lf 102814874558611) (lf 954875284611965122) (lf 210014640652350) (lf 102814874558611)) (node (lf 1026915284316102818) (lf 16040714443) (lf 3162443) (lf 1026915284316102818)) (node (lf 12819243183) (lf 6376087583) (lf 1376296) (lf 12819243183))) (node (node (lf 1220629) (lf 12685107381) (lf 15906726093) (lf 1220629)) (node (lf 14832345237) (lf 119310502109321) (lf 3211529) (lf 14832345237)) (node (lf 1384489) (lf 6107586627) (lf 3457381) (lf 1384489)) (node (lf 3959873587) (lf 1892581) (lf 116560447045686) (lf 3959873587))) (node (node (lf 954862087519248530) (lf 105015911309487) (lf 131407344877742) (lf 954862087519248530)) (node (lf 1318945) (lf 120410282221763) (lf 3178789) (lf 1318945)) (node (lf 102815948431523) (lf 5973385289) (lf 3391859) (lf 102815948431523)) (node (lf 1499191) (lf 13134604257418382180388) (lf 1736788) (lf 1499191)))) (node (node (node (lf 13020446866) (lf 12416639145) (lf 7047258185) (lf 13020446866)) (node (lf 119307280490633) (lf 1613893) (lf 974951) (lf 119307280490633)) (node (lf 29140078370853) (lf 8707854109071898132676) (lf 3375425) (lf 29140078370853)) (node (lf 15906218149) (lf 6241820749) (lf 109961363914776) (lf 15906218149))) (node (node (lf 1433759) (lf 855787295844155546) (lf 15906726059) (lf 1433759)) (node (lf 120409073868947) (lf 1026937276964864197) (lf 3162371) (lf 120409073868947)) (node (lf 56627600613411) (lf 1712209) (lf 3490133) (lf 56627600613411)) (node (lf 12819226791) (lf 14967062734) (lf 128654135607336) (lf 12819226791))) (node (node (lf 46732801187861) (lf 12685058205) (lf 1067481769849749676) (lf 46732801187861)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 3260685) (lf 6375596059)) (node (lf 8560118009301034123428) (lf 102762089264516544363790356) (lf 3457383) (lf 8560118009301034123428)) (node (lf 93089501971846011145191444) (lf 1925351) (lf 128655075131446) (lf 93089501971846011145191444))) (node (node (lf 1252017190694215698) (lf 4228358193) (lf 7047094321) (lf 1252017190694215698)) (node (lf 10805821596) (lf 981897982156300482) (lf 3424553) (lf 10805821596)) (node (lf 129205167022243) (lf 14564368537) (lf 3252619) (lf 129205167022243)) (node (lf 105015642742935) (lf 15906676901) (lf 1785946) (lf 105015642742935)))) (node (node (node (lf 145140366901257) (lf 12416622745) (lf 15638257893) (lf 145140366901257)) (node (lf 7969822190145161576584) (lf 55531042086981) (lf 1908921) (lf 7969822190145161576584)) (node (lf 10773348923201055662114) (lf 6375989323) (lf 3506497) (lf 10773348923201055662114)) (node (lf 3288719399) (lf 121510733455517) (lf 125354526933016) (lf 3288719399))) (node (node (lf 1543675923) (lf 4094124085) (lf 1071986469458493610) (lf 1543675923)) (node (lf 1946378261) (lf 1468216364308684866) (lf 3227907) (lf 1946378261)) (node (lf 56628540203047) (lf 663625) (lf 3408225) (lf 56628540203047)) (node (lf 401453) (lf 6376103969) (lf 116560312827956) (lf 401453))) (node (node (lf 117108525670547) (lf 4228341791) (lf 7449960495) (lf 117108525670547)) (node (lf 14966595743) (lf 1663051) (lf 3244303) (lf 14966595743)) (node (lf 8560118009301034107016) (lf 121510599237829) (lf 3285391) (lf 8560118009301034107016)) (node (lf 93091568025196665124454420) (lf 1925283) (lf 125356808634426) (lf 93091568025196665124454420))) (node (node (lf 100615985488019) (lf 1441185969646010400) (lf 1657385142991847472) (lf 100615985488019)) (node (lf 2617548835) (lf 6241787981) (lf 3244331) (lf 2617548835)) (node (lf 3288703019) (lf 52232909840411) (lf 3416479) (lf 3288703019)) (node (lf 104465886920854) (lf 1892455) (lf 125358956118106) (lf 104465886920854)))) (node (node (node (lf 13423018121) (lf 11584834534455804051482) (lf 15638241449) (lf 13423018121)) (node (lf 50031738740763) (lf 117111747322053) (lf 1941693) (lf 50031738740763)) (node (lf 125905692598437) (lf 14027448519) (lf 3342661) (lf 125905692598437)) (node (lf 7449468967) (lf 14832803997) (lf 100066832859176) (lf 7449468967))) (node (node (lf 10134659219) (lf 4094074925) (lf 7315742765) (lf 10134659219)) (node (lf 14832345243) (lf 99135754527527676485877828) (lf 3514795) (lf 14832345243)) (node (lf 127005875314855) (lf 14027423944) (lf 3514795) (lf 127005875314855)) (node (lf 3691421747) (lf 1585318752055656480) (lf 126455917625396) (lf 3691421747))) (node (node (lf 117110136316053) (lf 516143) (lf 909359) (lf 117110136316053)) (node (lf 12819095703) (lf 12175256455500821782594) (lf 3408153) (lf 12819095703)) (node (lf 10994520702001000833058) (lf 118761551593620) (lf 3457393) (lf 10994520702001000833058)) (node (lf 103366442524820) (lf 13134604257418583777348) (lf 1638472) (lf 103366442524820))) (node (node (lf 18143619768341) (lf 4765294659) (lf 958515) (lf 18143619768341)) (node (lf 11476967587) (lf 14832738507) (lf 3506485) (lf 11476967587)) (node (lf 11879686315) (lf 122060556427466) (lf 3441023) (lf 11879686315)) (node (lf 31339772813337) (lf 15638257831) (lf 128658162139236) (lf 31339772813337))))) (node (node (node (node (lf 1335443) (lf 3825541145) (lf 57731273498665) (lf 1335443)) (node (lf 119307280507029) (lf 1614019) (lf 7852564565) (lf 119307280507029)) (node (lf 1351717) (lf 14832738501) (lf 3391803) (lf 1351717)) (node (lf 12685025453) (lf 1810525) (lf 98966247473176) (lf 12685025453))) (node (node (lf 1679533) (lf 105015911211163) (lf 1630363545496281162) (lf 1679533)) (node (lf 120409073885339) (lf 1026932878649893058) (lf 210014640521278) (lf 120409073885339)) (node (lf 1026919682362613922) (lf 14966972615) (lf 3195211) (lf 1026919682362613922)) (node (lf 11745452199) (lf 778319) (lf 119858042454056) (lf 11745452199))) (node (node (lf 29138736029715) (lf 12685107373) (lf 15906726061) (lf 29138736029715)) (node (lf 14832607389) (lf 128106595131529) (lf 3178765) (lf 14832607389)) (node (lf 89464347826477860678582308) (lf 6107586579) (lf 3539301) (lf 89464347826477860678582308)) (node (lf 3691405331) (lf 1925349) (lf 1490998) (lf 3691405331))) (node (node (lf 1237015) (lf 105015911309471) (lf 131407344681134) (lf 1237015)) (node (lf 270367) (lf 129206375243971) (lf 3227941) (lf 270367)) (node (lf 129205167038635) (lf 5973385241) (lf 3424627) (lf 129205167038635)) (node (lf 93696104730989123407855654) (lf 15638241477) (lf 125358553464916) (lf 93696104730989123407855654)))) (node (node (node (lf 1122313) (lf 12416639129) (lf 7047258153) (lf 1122313)) (node (lf 6789122479188201341064) (lf 55530505150531) (lf 974903) (lf 6789122479188201341064)) (node (lf 55528894308389) (lf 5436465223) (lf 3408193) (lf 55528894308389)) (node (lf 15906349229) (lf 6241820701) (lf 116558433779736) (lf 15906349229))) (node (node (lf 1695903) (lf 103366643761306) (lf 130307900137643) (lf 1695903)) (node (lf 837756402579759250) (lf 1630279) (lf 3187075) (lf 837756402579759250)) (node (lf 56628003282983) (lf 663631) (lf 3391835) (lf 56628003282983)) (node (lf 16040583343) (lf 14967062686) (lf 100067638165556) (lf 16040583343))) (node (node (lf 10182981046451145187346) (lf 851282596235411612) (lf 1957999) (lf 10182981046451145187346)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 3326221) (lf 6375596055)) (node (lf 8560081976655523119240) (lf 102762974726248130400632852) (lf 3359083) (lf 8560081976655523119240)) (node (lf 93091568025198314593337380) (lf 1892547) (lf 109963645616186) (lf 93091568025198314593337380))) (node (node (lf 1252030385236402194) (lf 4228259873) (lf 1657385143260479568) (lf 1252030385236402194)) (node (lf 10805821592) (lf 1053955576194228418) (lf 3522857) (lf 10805821592)) (node (lf 837765199746654370) (lf 14564270233) (lf 3449251) (lf 837765199746654370)) (node (lf 104465954168998) (lf 15369543845) (lf 1867876) (lf 104465954168998)))) (node (node (node (lf 145140367032329) (lf 12416524441) (lf 15638257865) (lf 145140367032329)) (node (lf 7969822190145161560200) (lf 11953868503918762827842) (lf 1777849) (lf 7969822190145161560200)) (node (lf 99517413499043) (lf 6375989319) (lf 3522881) (lf 99517413499043)) (node (lf 3154468903) (lf 14832853197) (lf 126454038577176) (lf 3154468903))) (node (node (lf 1812111379) (lf 4094124077) (lf 1941613) (lf 1812111379)) (node (lf 4093911069) (lf 126457260597442) (lf 3326211) (lf 4093911069)) (node (lf 10846928735012546469922) (lf 114912858317001) (lf 3440993) (lf 10846928735012546469922)) (node (lf 401449) (lf 6376005665) (lf 1474612) (lf 401449))) (node (node (lf 117110136283283) (lf 516155) (lf 909415) (lf 117110136283283)) (node (lf 10671579287) (lf 58829979623499) (lf 3277077) (lf 10671579287)) (node (lf 1400875) (lf 121510330671253) (lf 3375473) (lf 1400875)) (node (lf 93091568025198314593222676) (lf 1053968771944300706) (lf 126456320278586) (lf 93091568025198314593222676))) (node (node (lf 86871620378770) (lf 1441185969645944864) (lf 1657384043480219696) (lf 86871620378770)) (node (lf 2886000675) (lf 7315628109) (lf 3375413) (lf 2886000675)) (node (lf 3288703013) (lf 12765570287955625000986) (lf 3359103) (lf 3288703013)) (node (lf 1515577) (lf 13208400242012188368966) (lf 126458467762266) (lf 1515577)))) (node (node (node (lf 13423149193) (lf 11584825526706189451290) (lf 128108474212521) (lf 13423149193)) (node (lf 50031738707987) (lf 125907840344261) (lf 1810621) (lf 50031738707987)) (node (lf 125906229469349) (lf 14966989007) (lf 3342663) (lf 125906229469349)) (node (lf 7449600047) (lf 995415378645057692) (lf 102265856147496) (lf 7449600047))) (node (node (lf 10403094675) (lf 4094074909) (lf 7315693645) (lf 10403094675)) (node (lf 10805813397) (lf 99135754527527676485861384) (lf 3547567) (lf 10805813397)) (node (lf 127005875298467) (lf 6107603027) (lf 3375461) (lf 127005875298467)) (node (lf 3959857203) (lf 1585318752055590944) (lf 128654940913716) (lf 3959857203))) (node (node (lf 117110136348821) (lf 516127) (lf 7449960551) (lf 117110136348821)) (node (lf 14966579351) (lf 12175328513094859710530) (lf 3424537) (lf 14966579351)) (node (lf 10994736874783114616866) (lf 120960574849172) (lf 3482023) (lf 10994736874783114616866)) (node (lf 101167217803412) (lf 13134604257418583777316) (lf 125357748158536) (lf 101167217803412))) (node (node (lf 84628054252200188107210772) (lf 5033730115) (lf 974931) (lf 84628054252200188107210772)) (node (lf 1351843) (lf 15906480331) (lf 3522869) (lf 1351843)) (node (lf 11611234469) (lf 122060556427418) (lf 3473791) (lf 11611234469)) (node (lf 3825655849) (lf 15503777959) (lf 128658296356966) (lf 3825655849))))) (node (node (node (node (lf 1597587) (lf 101717107974313) (lf 7047274569) (lf 1597587)) (node (lf 119307280507017) (lf 1630403) (lf 7852564533) (lf 119307280507017)) (node (lf 29139809902627) (lf 15906480325) (lf 3522875) (lf 29139809902627)) (node (lf 15906250925) (lf 6241869909) (lf 100065759117336) (lf 15906250925))) (node (node (lf 13691617436) (lf 104466222637226) (lf 1630363545496281130) (lf 13691617436)) (node (lf 102815008776339) (lf 1026937276696404162) (lf 210014103650366) (lf 102815008776339)) (node (lf 1026919682631049378) (lf 16040845519) (lf 3391829) (lf 1026919682631049378)) (node (lf 12819226795) (lf 778271) (lf 125355600674856) (lf 12819226795))) (node (node (lf 46732801122323) (lf 12685107357) (lf 15906676941) (lf 46732801122323)) (node (lf 8117414157133615939732) (lf 119311039013001) (lf 3195149) (lf 8117414157133615939732)) (node (lf 89464347826477860678565896) (lf 1744981) (lf 3408231) (lf 89464347826477860678565896)) (node (lf 1482805) (lf 1876163) (lf 125356540198966) (lf 1482805))) (node (node (lf 30238247673875) (lf 105015844126878) (lf 131407076245678) (lf 30238247673875)) (node (lf 270365) (lf 129207314784459) (lf 3162407) (lf 270365)) (node (lf 102816082649251) (lf 5973286937) (lf 3473779) (lf 102816082649251)) (node (lf 93696104730989123407855638) (lf 15638241445) (lf 126458065109076) (lf 93696104730989123407855638)))) (node (node (node (lf 40134926082057) (lf 101716973658265) (lf 57731139051561) (lf 40134926082057)) (node (lf 7969822190145161576596) (lf 55531042021443) (lf 7986798647) (lf 7969822190145161576596)) (node (lf 55528894341157) (lf 6376005711) (lf 3440961) (lf 55528894341157)) (node (lf 8707709976289488486564) (lf 121510733455565) (lf 1245208) (lf 8707709976289488486564))) (node (node (lf 1695919) (lf 104466155389082) (lf 16040943787) (lf 1695919)) (node (lf 981871590655615122) (lf 56629748359235) (lf 3195139) (lf 981871590655615122)) (node (lf 56628540153895) (lf 5436448841) (lf 3490139) (lf 56628540153895)) (node (lf 1450033) (lf 14966964382) (lf 102266661453876) (lf 1450033))) (node (node (lf 99516071190675) (lf 1564735) (lf 7449960551) (lf 99516071190675)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 3162383) (lf 10805829783)) (node (lf 8560118005452542083208) (lf 102762974708232082422267924) (lf 3391851) (lf 8560118005452542083208)) (node (lf 93091568025198314593337364) (lf 1892515) (lf 116560715481146) (lf 93091568025198314593337364))) (node (node (lf 100615582834835) (lf 3825606689) (lf 1657385143260479536) (lf 100615582834835)) (node (lf 10805805208) (lf 5167996997) (lf 3162411) (lf 10805805208)) (node (lf 1053937981860438178) (lf 119311240331416) (lf 3187075) (lf 1053937981860438178)) (node (lf 104465954168982) (lf 130307497435301) (lf 1884262) (lf 104465954168982)))) (node (node (node (lf 110512261243017) (lf 1531963) (lf 15638257833) (lf 110512261243017)) (node (lf 1269787) (lf 117111478853827) (lf 15571026104) (lf 1269787)) (node (lf 125906229436579) (lf 7449862223) (lf 3547567) (lf 125906229436579)) (node (lf 7449468971) (lf 14832853149) (lf 128653061865496) (lf 7449468971))) (node (node (lf 3422724115) (lf 4094124061) (lf 7315742821) (lf 3422724115)) (node (lf 10537361557) (lf 126457663250626) (lf 3449251) (lf 10537361557)) (node (lf 100616656707747) (lf 14027440332) (lf 3473761) (lf 100616656707747)) (node (lf 11879694508) (lf 6241787937) (lf 119858847760436) (lf 11879694508))) (node (node (lf 99516339658901) (lf 4228309039) (lf 7449927759) (lf 99516339658901)) (node (lf 12819095707) (lf 58829979639883) (lf 3211543) (lf 12819095707)) (node (lf 58826892337187) (lf 120960776315076) (lf 3408241) (lf 58826892337187)) (node (lf 103915996881045) (lf 1876069) (lf 128655343566906) (lf 103915996881045))) (node (node (lf 100066162565266) (lf 1441185969377509408) (lf 974965) (lf 100066162565266)) (node (lf 3422871587) (lf 14027432139) (lf 3391797) (lf 3422871587)) (node (lf 7315267629) (lf 122610379350171) (lf 3383707) (lf 7315267629)) (node (lf 3825655861) (lf 13208400242012188368934) (lf 128657491050586) (lf 3825655861)))) (node (node (node (lf 147339658756124) (lf 105016045559979) (lf 15638012073) (lf 147339658756124)) (node (lf 10404368998033204142098) (lf 125908377215173) (lf 15839494332) (lf 10404368998033204142098)) (node (lf 125906229502117) (lf 13893198023) (lf 3424585) (lf 125906229502117)) (node (lf 11879702699) (lf 1826911) (lf 109962437656616) (lf 11879702699))) (node (node (lf 10403111059) (lf 103916399665325) (lf 7315693613) (lf 10403111059)) (node (lf 12684894365) (lf 119310502125705) (lf 3383707) (lf 12684894365)) (node (lf 1035923583082487970) (lf 5704933443) (lf 3391845) (lf 1035923583082487970)) (node (lf 3557187619) (lf 1585318751787155488) (lf 102266795671606) (lf 3557187619))) (node (node (lf 810733705035423890) (lf 4228341815) (lf 7449927759) (lf 810733705035423890)) (node (lf 14966841503) (lf 120410416455883) (lf 3490073) (lf 14966841503)) (node (lf 102816082665643) (lf 990910679573102740) (lf 3539313) (lf 102816082665643)) (node (lf 103366241058964) (lf 13134568226422339960868) (lf 126457259802696) (lf 103366241058964))) (node (node (lf 84628054252200188107194376) (lf 5033746499) (lf 974899) (lf 84628054252200188107194376)) (node (lf 11476983971) (lf 14027432133) (lf 3359031) (lf 11476983971)) (node (lf 12684992683) (lf 999920078253801626) (lf 3506559) (lf 12684992683)) (node (lf 3825655833) (lf 1071984270166769830) (lf 3825655833) (lf 3825655833))))))
set_option maxRecDepth 524288 in
private def p1821197 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x95421cc2330dc90cbe197843908d91cbe04c83748e5b03641c042f3877e0bcc1dd46fd816e00f402f44f1837a13c2064c1c30df9027e07482728073032401c809e8e5710141f0472986d6163a393c29f07e11c9614f835685330a641ab47238682011c1a647218a96132238fc4550b751c7638886630e370cfc1a084ae89e308cc27846f9812e0df20cdc1e703361be4035423988a217c2085c23902161aca38cc33f099513c602486e50c76073a214c23301ca09ca178c04b039d087621382f10851057627084f102ba087401a809e8e2f003c15e4331887a0cc42364715821a0f7a389c3210d69141e28385808e230e341c584b08a57012429586628e1f0cfc1a084aa8cc70d94331470d836a09c2385c1b50a5d1c2609786ec8e0f026c30245238666178216ec2dd0a461312382c53907711c0e22a86410d1d1c0625e85808dff06d410082708dfb097c0f344ff836a13fa37dc1bd0a591be626c84d28def0eb437ac52d0af11476001851c8ac708cc2b146f3874217aa378c1c303c9190e375864282c30584219431d863a0c9416746ef86620cb426346ed8916184a375c25509491b9e22784248db7036405646438c9e16fa1d6c48d04be12921d5c3ad005a0eaa2b9c0dd00e915c607e81d883fb07f42cd81ff0b0507f610281fd0b0d15ae002856a8adf008c056456d880616a22b5c0550ad307740ed81890245159e1b48565882a125a2b1c1bd040204340e6455386d214ee20c849689ff123c27f452f81d2081413c44ff838609440fe812f03ca13fc13845098806190a0cfc19f0dcd007e284801e8007142400144b38aa612ca0fdc56b03f513962b584e489b315ac26c45258ae21492278c57109e113be2b784ee89cf15bc27344cb8ada132a296c5730ac5145e2b9852c8a0b15cc28245078a2e141a266c53b0a5d120e2b484828997159424144c98ace120a00fc4cd003d12d6264801e8967132c00f4003896a000a0fdc4b3000501ee0fd807a8c87122c32146cf88061b3a0c8c2150db505ce0b981908d6b0be435a46e98836125a373c17b036d1b96074820304e515762ba84a28aa315742a8442d885a0e0227cc56d09f1153e2b9854e853b0a741f844cf82ca089a014c4cf005106760c0816e833706740cd81e48dc7029c005455b8ab6157429b44af895e000a370c4370bd11b7e0b782268dbb15d423746db802e0db404946d98252052a36bc17d044d1b56247813107ed1b4e22e84a08da303e409346cf891611541fb46cd827607b2365c40d0d091b260e1825f04351b1e24685c48d8b008c010844a8aef15dc30346c387360e6401346c18046009412646bf81be099a35ec1dd03b2030403046bb83fa070c12881e48ac7158c241468386c60cf434146b9837a06ec2df46b78912121c2f244cf8ade133a35ac28305d91ace0de81cc8d63100c1ed45298ada14a22a0c56d0a8113762b684dc8d5f1abc2be451f8ada147a357c54b07e91ab6218822e8d571a9c28846a98d161282353c55d0ab50aee19982ba8d4b095425146a3886e0f72269c4d3005114e629d85388cf3001c05586788d4304141ee469f86661154250857788da15d62ba85770aa91a7602d80948d3701540ef4699885e08ba34bc3650d2b03a41dd469380920742348c12f07ed1a3e1b1833307711a362bd85018ada1402345c57b0a9315b42a44689800a001c1ea4687821a072a342c1b508dd1a0e14883488d031144250467f8c8e0f7233ec20b03e119ee118849e8a6703a4299467985da0e0a318c2550c6114562c08273097b12f428a467788ba0fd233ac20903b119ce199846c8ce30ccc23a466f870a0a2c1ae466d871a183e19f83410c1d12be2b884ae898f131c014466b8376079a334c0e9077d199e1198272898b131400f4665821a12da331c049069912b614883da895712b4255466185b20b54307465f84aa129a291c56f0a45197614182f90551196e09d81508cb30c141514657860a0aa232ac5ed080617ba30ec3970c39194e0c480268ca310d4238464f891a0964252453386660efa293c5270ae614ca326c48b08be1282325c209092d1926055822e89db12f427644eb8ada13aa323c5210a7919160d582668c8711541fa4641894218fe29085308c7b06ac018463b8a1a13de2b984f68a7f15cc29f44df8a76137a27fc4ff0aee142a31cc41f0c590d46252831709450d2e1a5847906a11346014809f09a213862b884e08c6f090c11446358542009a2b0c20903dd13d624184f50aee1582319c449004d18c61d084a489fb12f427e452b83a213ee295853b09f518be2b985268c5b084424b45218aee15d2274c2b107e907562b584e88397072c23d81d4897712ec29044bf841207c225bc48505220f8203dc1bb0aea15ec25f84b709ea142c28081cf04e601ec0f341918322056a315c437084d15362bb854c8c5306b4018462783ca0fdc312c5030a9715742a54623826204cc302c6050005188606f837c8a8702ac1be44b98972150a30fc12f03c91836001810f0c1918761ca80268c37091c3044619848e185e12280268c2b0b9c01344c789a212c600f84b1098d184e22783f6895712ac00146118096183e001860d803e12ac2b784c48c1715dc27f4609888a110c0134607891a097c2514605805212bc2b884d08c071344014460180b60d6a2ffc0b7004d) (q (ReplayFast.packedGroup 6 0xbc1d742ab854e0aac003856e8db70f4c36d87f90fdd1b6e40187cf00620f241e9802b0db6002400287ef015a2034011880b05491b6e1e487fb0db520562d385f90bf6171c3c0868b0e11204e3a885fc8db7002400283e50552197401186db06f520463ee84a2901f037c06b837e901b02dc056480b85820d62404c5a90baa1cd42dd40638122024c05e8062900f1cf42e8480390062016017802d04cd200e3fc875c900308440ec4145837605123ffc7010ef91fee32e87fa8ffb122c2f747fb87021fe6110849e8fef191c1ed47f58bc60d942c747f38b8a123c2f747f1848e009a3e6c2410f990c6625b872306960c641a447ef8eba1ad41c047ed867a17aa0f0c11903c11f2e3e5827685971974165474f8d4610dc3a747eb870e198a0cec103033918a619380df0c511f263e482268fd3081c36644c1840e1f9200ac029098200523f3c151029e060c0db46bd85420d5a320c6bd00c2008409143bd8c820ef23f2c13b03e118561be837b014a18523f1c20d04160062267c245099d1f8620f83690416125a3efc2070f251aa622e86a90dd91f7622a85ee8fb710dc2f847d98b461df60da873a89eb158c24384f48c4708b406b80ae898f186424f42d585aa131a305c0af004e035c122854582c6089a27ec22d044e035c3be4341867e0d0431144ed844e08a40b28405814a009a1c7c393071e009a135c0bf0ead07e60c48126808b080c02241cd860e0c241ae418d831a062c0f0414583f204bc2478405090e04341f0853d0a8a182c27684fd03ca051413581cc8faf001425f8209007615a2207c48b08aa103c367416d88660f4c0d3816c8fab08240ed47d38316009a3e8c00700e91f3e06f80d706f91f36052822c8f97039437747c982aa109a192c325075d1f1e22e87b28f8b16bc0e185ac8e430bec176461183ee08042cd42bb88160a441b182ba86330cfc084861085ef0c6417b83368cef1c8433b476186ca03a43b086628f8704e40f6407d8092080c03e47b781d603b405e8017012114ae086852a8e9b12143a64751886e1d42351c4870d45118e245867688c3118401784628e9b102c3a6452b891214aa3cbc4850f6d042e244810a8d27122434944e3891a138a38ac40d0e29198e24486628f0311743cb472389121c8a2b1c4870ac50a5613e829487d30fa43c0477b807e1dea3e0c20d06a11efe002805e8f7b1af43d4800503551eee07d81228f73090c24f47b78a7e0f6a338c13703d903e600280f90d7914de003805e881f1a2c25443d9881e003c10280e9036a0ccc1df85350a6e13ac28f86a7028e1c5c1ec86708f6b10fc26247b3891a0964202812f07ee152c2be84a28abb11442ae86ca8da3054c36881508f630e8432747af8376073a38ec20d092d0c5e0d8871c861f0c3c18b846c8f5b0ba41bd47ab836a09e23d4c1dd00761af23d3c287056d1e96055822c8f470a1415444ad890a102c25647a181560e023a6c333052211b43a683da8f3f0a141524781850a1e023cec05b06b11e6e12182268f3310dc21241ab83e206ac0f747978916128a3c9c1dd03b203043c9479583b2090611f8241004d1e4e0c680268f23105c316478f8422084c00c478d86de006416544ad886e12b23c5c3c70792002a3c4c05500ba02ba3aec75d06f91e1e0dd81f703c91e16073838d07751e0e06d80748ef3030402f44ff8b3216ec2d684ff0b5d1abe2f785d1091e1aba38ec1b3098d074602480e903a21de403f871d0986005205dc0c5017608aa3c0c30705491dfe0c281b6817302e4056477d817602ba306c1db03be0844091429385260a3c30641d1821206fc0e8477b81aa01d23bcc23b021e072a3bbc1af04e101f6074807c8e87105c3a14775834606da0d5c1ab027d06660cc877481ef03dc07981cc8eeb064c13841c5838a0d04296446988d209e23b9c24303bd1dc60da876f866611ca0bac23b039a05d4138476d82d208ba3b5c1ad04d11da60b7822c85e3122411e82f08ccf07dc12886668ecf11442514765819e01da387c417092d0986246826100d2079a214c27d05b5094e1298428816b09dc05a82708cf710d433d44e384b20792088c70f09c604423b1c0950122033c07547618a4e0eea3afc41f092d1d7619083808eb7043c1ee475984261d5e02d81da8eab0924125802685030a0415b417f845205fc1174753845208b40d3819c8ea3103422883db0e9f1b2c3a6c53f0aad1d2e32f85750d951d2610484bf03da00ec1328074852b0bbc14a44b989720f6a306c1090c191d1e10481ec89f7073c27d834c8e8b0f341e7800a8e8704ec105814e808b01140e081ce8c6b0d641ad80c50c691a8e20686a28c0f181c2e2470d84021c32351c10d0d451d06250868108aa17f225cc4b9099118ce22386328e2b0a4c21e87148e7f10dc1ed470d84aa1c3438084a48e1b08cc386473d820e16d239dc2050e7303a413b46af825e1bc2095c12b07ed193614182f9054914ee37e835c813f095404f406b806601aa278c39106b10d461b6853a85630ccc2cf415d88be0ac4357864c8217080c27841078b4606f412a8233040206d4138850f0a1a142c27c85050a42073c359810b0436129425183510166041c06583a108b611440ae86028acb0db42b2473784aa1cd611986fe8db71b6c1c0473386d21c92396c72d06f51cbe1c4872e8e63) (ReplayFast.packedGroup 6 0x10d422186a10fbd0ab6434886a81031abc40d87fd1016082420085d10f7a10841b6820908021a942bd85790afa15242a786a707ea0fdc1568129097e17c42d18401036a1a142398435065602b4164808103b612743aa830b05a614723dec5d10f7a04143fe87ff0b42169c2d586a5090a10dc33f47ff905620a42c987ff0d49157621b855c90570954352857d0b021a9c25e86850efa10dc2cb481b8de21abe2d185ed10aa171218ac41b04120c52312c7f3108618943574467805a119a345c05507cf0f1c005431587ce0c52309c4bf0ac204a4127868b0c25205641b85688f471524421476580b6084c1b587648de308241e9884d03560f4441b46639056173a317c0e90b2d0b0608e82c08a3b17b43cc844f0bdd1456362849e840f187424e8119040d13de17d838288b3173c40a86f10b850dde1bb87a285db001c17641938a961a9c22c83f7032611ba159c51d0565120628a878085270d94101853f0c5e13dc3cb83dd0cc61c8c149848105e1203e0b287a4829310dc3a086a90cb215ec09481af0a821a840a4442d84b61bba1f0c0a5085a1f3216fc2df05c60ada0c6c49f1036015c30440bf831a0e3a05ec0bd017e076a18cc31907c119b60d382288697057c1134319837a042418c866d0a590d26122816504590c66148853f0c5e0c62025c34b0692012c30747f1847e203a3e6c7cd004d18561c78614861b0c341fa44ed89da133c3f8486b8eaa127a434c2e706151eee0be87ba90cf1c4407383c088530c4c2144865809608f40e5486380aa0d7242fc52308d920862a8857c88c701bc005431583ba0f1c1e48820861f0c3c18a85590a92118a270c85f071e14ea01cc4e10071218625284a108aa172242fc38f06f91c26097870903761894271485d8a4217bc3c085f090b71ee408f861c8f8f0df41bd80a505c6009a3d1c17f071d0f96114822d034e05ba056c7c7015a0c141f287a290b31ff4425c5b50e7e201a421c5a30bde20b634885c490470ccc2ec48158b4204bc2e147c7872202b23e2c8590f571adc2d984850b711cfe24485e28dbb17342cf85df0d761702056c28501591b6e1b5879c8d5b0c9c23245458ffa1d02202c43708a21d32154c68101b3193c2e540ad81b215140568245080902b635680d9055202b41cf87130f42124c1f2800b079e04040f684010fe60a2c2da85f10bda121c40584a10af6150439f85ec8a8b1ab406c80ad0db6208c2a284048db71c4c40c8103044d117622e85f08d5b036435685430f891ab606c83d3103202b406c837986f21ab2202c37b06fa0be420246d784b2172a32cc68108a21b722e4c2590b9113fe3d585aa82d705ac11742a981b202b427f82a9060a0d541c7865784821b5c05c45c78b8e096440a44ff8552195c20c865885531ee406c41458bde168c2f887c70b89036614583e50db6127c24884930462212c36082a9054a13c406c841f082a20bc4168321073e216c3f984ff028a1cf412a86eb090e160442185a6828b174c2ce85d5028a16fa42dc3af07a603740d5484b87ca1b6c248849f0eaa0be442b83e50db6127c3aa82f909260a9c20f882f109521462a4885090b31cf42eb85d30b3a16bc228874e90af20bc1ac485588aa1eca429c0fd024521461fb85ee8ff320bc3f786b5005a1fe2427c5990d7616b2426c2091097077407e856890930f4c40e480d8bc220342cf48478bb60d8c2f1484583be07641098060908712f439a46bb825e1aea420c7010d49175e2eb81070b7920fe01f800a840f081c0ec417788e605dc236483d8f56168a41dc5d10b8a09443574839836a169a41bc03b001520b6416835888cf00ac233480f8232076206cc80f0fde03641ac483584b216fa419c0271063014c005482f86f603641c0482d86fa00f43e2c3d300151ae635c87c49057097c2e140d981b21fe23b2c0950ad61d94048482984aa174a409c64d054a0c141bd480f86f6203c01686b4815b0a1405648039006202e22a84510bf9200e251857d0d4e11ca3b4c26504c600c2056c3e5015a1b6e18283910551068e0d381a3031d18a6131876882db09a406f816c8c2f030c06281de8583081c0ee42ab87a60106020800a82db00b406b86b5070505862d488130bf102b61f280ac817309040ef40ad8c521f3c056880302c2209c05c86db105219340b641618c5202b405c86db035a069c155816101560b9c326822d05820d640298616900702b405c86db0cbb1eb42a1800a8c53200c056416d8c5205862198225070102b61f28161017219743e7880f015a001c018875d064e1fe4405816c815b1b6c05c865d0f9e02b4414c297001502b63268381015a008c3cf416d8c9a05b4152480f86f60df432687f91015058605c865d0f9e00bc0b0864d05820d643fc83af06f9197632e880f02c200c41bd83270f4605b6012816c82c306b40b0816c8d171a2c3c048238a86208c1bd482780620c843d0428385f20a0c151482588aa1752357c5c50d5e168a05cc3e501711fee0de8233043502e605c86db0ff61fba411c283001502e605c87cf0fde1fe424884f09043002c01d81aa903f19341bd481d80aa002a40dc20f03b520661c088178156002a406c12f0c2502e605c88038cba1b6c1c087fb81560aae142800a8173197440782670cba0e0401582ab082a1a2405c849e8ff300f4406456f8056))) (q (ReplayFast.packedGroup 6 0x6d438a812b0e56051c14788650962131426184ab0026070434941d18bb6050c20f88290b1e1fd40e840cd895209b423940158406100c236846f076206c4074804905260eec26d807d00fe033400a41d18a52137427c81d0840f06c423741c786da05e620f87a2820f07bc0f9820b027d03de0e186f681a704741e4806982a6053c0d08140808f17bc2e88069073e011c2b787fd0d7e03dc2da87470ac21bac22a81290af615241fb84070812176c2d180dd0ade00c419080d3040e1dec1c040f7808e1ff4034839f0b6a1714430857b0a0205242d180f70caa041c06982a681ef0844034856f062a04741e4814102961dfc0ec40478bde1ff42e880690bc612240de839f038e1cf427280d3108e176c203833308aa0b2437585cf02f208cc12a857b0afa15fc19f83c509f2152435385390be214741fb832f02ee1e141df826f01ee011a069c36d002e107c18e83af01ba034c0c845cf8df61baa272c1c710d10c0e31d856282270c0c19b40478912131425a84ab09ca011c0e781d30402044a2d7c43f0eb5074624481d08163001405843d986ce0f62155c3d10555074610181d080971224025451d8ffa200a284c48b0c250f861f080268a0f1ff440844598fe6210a058c60b01610576245815c8327100c0c9442989161aa216fc48f0d210a76012865685070d543fc407d86ca01f213ec48b0da5063641385428293123c35d4111867a1faa064c48d019103f61c8835681e70bbc2144085876a09da040c5b10e62162a034c5ef00d203f404083c504fa17440a480f3010a1bc40c6875505ce0dea079c5d108aa071c3fe86a50af615240798407105a0442079c4550b8217743d9840301e5052603480fd078a09f40a4810684fb1ff41644179880605e207ec08101fa20ac03480fd078a05242e88107820e17ba0a4c069078a0824378820706fa0dec3d682e70eaa076a083c4550ffa1a942bd857d0b02152435384bd0bc6171432a85ed0292070c36a8331090a08d411b860f099503f603483c50ffa02044368829020d01a607e8069010209f4106849706da0a7416f83c9050604740d5834180de1e2a16fc80b0bc617c42f6886f0bb50a8e12a86a50a0e1fea13ec5ef01fa0a7413e881b04fa020407e829d042601a4141811d0b3e1a82141c37b05060fc4223879284fb020407e827d053b174440587fd0d4a15e4282825500d216d437c87fa81fb03f40348081053a21b4104849706fa0dec3d682f703ba076c08e83ed0eaa0b7c3c6429d8ba21ff407e82551022160425e858f021605243be82310b46061e08e8800822b126c14e875481fb21b4034811504120df41bd87ad05120f5407e81dc822b1ff443680690102202c2e88115004a21ac0c581870bda1a942bd85490bde051436782110db104563fe880b0d4a160425e8115046205262e2858f03fe027a08ac069093e0dec17e844a80d3020430e849d029201a410980850546047c0ec40858426127430e8207092e07640ed8115010a06aa151c5ef04fb084c3de827d08061f7a13ec2a70d4101a60a48499093a18741ca808100d2047c1f883c7100207640ef82a3003212543d6838305ee1ad418f82ce80d3052424e839704fa174440580690bc509f610481db0d120182034c7fd04aa1a942bd85790a0215242a785ef0caa17c42e2858f0bda0fdc28484370f32070c0ff813103ce01a403381330f2e0c4413e86048293126430e839501020524436834110b105260a4808110da08343fe849706da0b262f7865502f217b20a4c61d09320e5404087f310da05241a0880b08b2175c39e82c90b5e16fc2ce861108121c2222cc4590b9e12242d744598fe60954352857b0b02140425e880908b2122442744598b66184422c4341842a046c1f883c706a20a8a0a4c5d110161fcc3e282150f561ae4352857b0996052400b85d28293202c3528581097a1eac2bc854f0af615242f185ef0caa17c42da85c50bda14741fb814903ee094c18983408ba717bc2f684030ba518962e881fd04aa202c312486f886e1d32436c5d110d30954085459f880e10242cf46258bde168c204862490ab070c2e2484b83ee07fc2c2482b86da084c24b46c98d921712414c36d0f45206e10983508fff08541a847df880e17723dec36d092d1bee37d85788f5b00f405b80608f47085424b408181020e44248835906fa0d5c05b80ad0c121fe2085c5b50ba2178c085858e8e7f17b42da85a30e9e17c235bc5b90d961662040c081062b106c3fe831510951abe39f85b4862b106c2008315078a1a8640587fd0f4615ec35285d08ba71fcc0bc43398ba616e42f285930633095408542ad8e021cc2040c5ed055a107c04085ef0ffa10040bcc179108e11542f185b50672176c21f843d05221744352857b0af2150418c43398bc61d342ed42ad81021ff4083c2ad020d0b2639e85d4820f174c2dc86b7020d0ab64038179890e12142d94081880205e4040841f0bde0a9e0a18110810302042f74179854e17ba088c1c70bda1fcc2e880f388aa1a942bd85490bc60fdc2ed84850a820a4425b85c507b605e407981c30222132a153c081083e0a9c40587fd0bda17c42e886a50af615042f184ad0bb50a9e040841f040e1eb415385ed083e10042e882070ffa1154352857b0a8215242f183f7090a04a425f874701b6099c0178339055a) (q (ReplayFast.packedGroup 6 0x9ac04a446983b61e5402e87d288cb10dc3fb868088bb185c42242178152085a21fc5df0ee216a221dc54b05bd02d605a87ca836706cc21d846e865f03a42c542f7865e012a165c2f7059510b611a84b0885310342d143f9878600421f0c5db095a17b21dbc5930b4e20e429743b58a760df21d9c01d011908fe02a823e87630e441ae427381ce09ca1cbc0550e8908fe05c823f02fa08b21cac40b0bb50e362b587448563217c236846f0d6e20e435182b085030a0413743658402160a193c36b04f10c96028835a817f0dac3ce805b042602fc1b582130c0202b424b432386d218e218fc64d07d210ca16dc2110fe10afe1f480ac83d319042b441a9842615920c6c211057d02f605e80ea80fb004416d83cf079601f405480df062901f603e818d00220f2c1e1838d0e890636008874501560f2c1e782db0ade09a4066407d85b60c9400883c307960f3c1e682db035200bc193800b07fe02ac0c680cd04d204ec03e849d03d106a60d4863d06ca0ffa0d4c1a900620ffc00581a50c9106a635681a90c92002a18ac02b01990b6e16d8011079e0f3400580ab07060c7c19183c30a860bec1e5802f005a0c5430e86190f4a05f413481e9071b105c1fd87d7071907a61ff81e9027607641c6c2390e7d0e2e0b1822c85b700441e5831d05b602ac27b867886cb06b423241c588a207121a7c5f108a210dc19fc4251042128a18ec74500210c5600883cd079e002c055854302fe187216dc0110a861d12167c4510bd10afe24b82bf02a10b2610586cc85771f6c2f642af8062072610581c8854f1024342429383761bd2148c5f1085217ba147c21d08b109e610a86e884ef19b4116427584ea17641b2858a84eb0d8c1b3858c84df0b3c16682ff066d09b620d821101a5096e105875e843b167c2d484110bbd085e1c1872106f907ee3178523077d051e2fd85930bba03a4199814683a310d424d87c88393098c3e141c58b5a172c3a7859a8383127c185861882db07dc335415f82360fc20a3c3bf0c7e09f2023c0f30b9203cc13e86d6808b1a3c40685de802317bc0af85f108ba1ff42f180470022090c02285ed0caa10dc24281470b8a051412c88010f02041433f4147886e090c10481d9020a0f7429e854d028e18ac12781550f35057e008815f008d059e2bd854907ed057e1e983d100d9056e31784fe82af17942f4855d0b41051e29081399016128a095c40b0bbd048e2fc85a70812171a079c80b095101f63dd812303121e92036c24300da203c005406d8c3a1ee422183e0808b090c1e2804500da12641ca83970c3a216c422879501561e94249863702be05b41f8406d84861ee43198447089202943e686370ea6059c3108268808b0f1412182090792076442d8633014a1d4a008c0110ffa178c2da84890bde011c10b8139008a09640dd81f7078a17c43c0857b0af2160427c85010e32153c0e284bd05e21e1c0ba8133026207ec27984b502b60872022c011008e17bc09c85b50b8a075402283c50be201b40d8825b0f0215f42c086a7097a01f42ed87c10b1e080c39c407d880e1dba036c5e30b8a03cc1d283a709a61364095852909ba1524391806d00fa163c3e0820d0bb6101c3768129068207c2095c3a70a1e15642bd8781049e04ac2d18201081206d4237847308760ed4377823d107903ce13e857f0a721a3c1dd85db01d21f042c740458b8a07543fe85ef0bc6011c1b8838507160e341e285f1038201141d383a507620ecc18b80f30c06096c3c0857d0b021a9c25e84710cf609d2079c385073e150c1d983b10a5212241b885250e2205c411d843b0f8e11c400585570abe03c42a784bd0e361b9c13c84cb01e607241a740458bc607042a484dd071a0e2c2e281d504fa0744022857d0b020c5c0ab86a7097a096c0a382010406168c2c787ff0bb6101c02541d5908e1f043fa404584ba039413e8581097a15fc29c83bf0666176c3e0858f002601f43be86ed00ca01142d1415784fa15e42a781c10a920e341c5860309a60c5c292871103aa10ec32c86e7084e102416d827f02ae04d41fc41d184fa15fc29c832d03a2176c3e0858f0fea19a20e8c40702b907061c6838b0ab215ec13e8781074e0e941d8825b0c060c5c388843b08e1051e1c2827104ee08c41db8651093d04e61e2845c8257082c0f78341041607b409c81ef0ce21dec1e280cd845e05fc0b7408584ae06c413b404b86660c5c2394045825219f200ac1bb0995004e10180e9077e11ac13c8277047608f412e842c802316d42f685e30ffa1eac2f7840308aa004c19983630e9a10d421e843f002a15043328010802b14d42ac8473036200541d383a50c06219c18b40158af6156429a80cd077d00461b182910666100c2a0852909f2147c25b82bb057a0424157804b070a0e34388849f098a130c11884ab008a0042009c5ef08aa100c2f187fd0f56011c009850f0ab215ec00a873f0b4608040da847307a204ac1278085095104ae26784ed0c3a0b9c1e98818802b176c00a81c70fe900563d585db002615ec08683a50286156429a850f0bde115409580e7071a08f41e081c70b1e080c234801482570e941d385ef08061154198831708e611bc1da843f0dde071c12d858f040609da086c5ef08aa1ff425040138bde115420187fd0a8213ac27c85490b5e07442d18201021a) (ReplayFast.packedGroup 6 0x20c04987f302460644326837b073e15142bd85410bda04ae243843708ca1ac409541238fe6048c2438437038a058412c86b10c8e04e2049c20d092e024c16282be810713c4036839106ae1fbc37e8083014a09f42288497057e107c39f428187220d5c3f780ab0e8909f61508633098d09e605585430eba15bc1d787cf019902de2de85b7016e16e2137c26f06ca1612137c203040a1662134c3a104f9099e2ca85f50fd616ea131c2d705a906762f685d10b6a06742d1425f898617442c785b50b8a10e432742438ac618ec398423f8bda121c2da42378ec21652039c073001507562f181d50b6a14ac2c741d58b3216742c183190b41056610881da816f10dc20686850aba11dc2ab854f0f321d44177847f0aaa148425383130c5614141b883a906e602dc0ac821b035b08dc30140b7886e103434285590a82157423b83dd020a155c2a7862b02aa06342e882430ee608b401e80b709d906363a785b482931d1c3c184be81a7095431887010e75013e02784d281a310b4375404f809e1aba045c4110319013e045804f03aa178c23b83c3078a004440586f3035a128205ec3870bd5013e04583c9017a013c1f340bd84120f243e082c1003a0d040d58561011a034405e408b8046130c2f184770786004428386f30af615fc28085390116106420d85c50ba21b7434783870b4a05242fa408b8046130c283857b0a9208fc109881b078a202c147811d04f2034c04581dc847f171401185d104be1fd42f183c30022141c37981ad8bd606962bf8387076504861e48120833f10443b8418d8ee215d4352418788ee0cfa0c0c40308ae0c34236402f805a00ba0bec4af051a12c20b1c2930c9d0546131876c827f0dac109805b0121018e1b68017083e018c0c880070f6e00b415b826e822f06a420f84c10fd204ec3d480db0232099c3ba81ad031a0ffa086c5f9090a177c27585f8814f01f40118385096e029c2da85e30de603ee3b0858e814f008c05385b481e717ac3d880b98172176a061c22d044e035c13440b98c7e1a3a053c07d070a029c0e481c70bc602e410a846a81731bcc2ed868f0c7e0432053c5e30b8a01f42f580a70af21ec2053c1bb091201f436384b70a5902862c285b100c30ccc1e0405786b20a644184055841206ac01580db027e1d1a023c0a10701011642a85d08047090c0118005000e03cc1f9804500c2011c02a81db0c1a08243c78493092a00941ad823f054a029c140802f805e09a2023c04500c2093c03680570486030a022c06d0046001405c8045078a03ea022c06d0172015c07983f30ffa1bcc12181870032008c051803d0c66076c3dc8209092612541c2839d06020c1416883c50bc60874023857b0afe152429c80450b8903ee121822d07ca00840128181073a1ee2079c06d0046015c12185ef078601842f6824f018601540ed83cb042208242f885a30d8e1572061c5eb0de61fd425b85e309a60e1c15485350a6214a4290834d094a010c3ea86c68173008c12180550d36076c08f84950d860d62036c023000e001403e81170a861e84431806d0e2501860118005048618dc01e829d0c19008e02b824301861ee407980fb0046076c03087ad0d8a10ac116402381f603cc06187b9048608440a888450046008405c41518316214a07dc0fb01861ee42248441048603cc02b87ad07920f9207dc0c30f720fac3b940f381861ee412180f30c66111c02e84690ee612541f7835e81e7058c06187b901e603ec3dc815108960c1c1ab41518c1201741ac40fb833e015c121849509220da40ec8469003603ec3dd844302de06940a840f382c6030c3dc805704861e6c116824f01ae05f40ed84690f12110c17e830706f603f41cf856f06c20da4134857100161d241e681290ffa202c079885d0af614c42a4835505b6051a1aac5950a66177a16dc40307ed05f6116849506ae0d6418385fe82c7030c3dc805704860094010818108920b6c234879b045a13b400c82090926125405480fd04d21e7c01787450501030e02b82430932045c27e80c30d860b6c0b2817d02c607641aa800b0412124c1f883cd028b051409140c388ba03ec0be800b09ea0f1c06144f5801601841e3860c822f0e4403e40c38042030c30640578486084c0ed804f03b21d5c03e805709da03ec005817d022e13d401584f689eb02bc13b8269045113b612184ec822f090c10981db00ae07643ab807d009e13d40be80fb0016045c3dd81c909ef0f440b744f584861e6c1168265015d045e121821303b6013c0ec811707cd13ce293868e89d713ac34744ed8c461e6a275c5270d050f0607483670781139637085e482f718cc2248441048e1b7a0a6c17b02991376304849e833b06f427a40b9848202e42ff822d04ee10ac0ce4355860a077c30b83550739136e10586e8885b1c142bf4237846e10b226cc63f0f6100ee2b4803b03d104f6104856f0d7e1d1c2b0813d102a001c2b9426b8fca0df41c0832104d5134e2f684850bc5130e12a8834896f1fb42f144b58afe0ece29c82a98d2a163a05ec213035202f41d940d98552036424685bf08a2197a256c487039d10e63808438864b0dac192443d887a1ed20e5c105039512a62f283870be511c63ac805b093a1d5414d835e88d71c3c09d87e5082e021c3f341578cc6055a135c0dd075d025602e821306d6)))) (q (q (ReplayFast.packedGroup 6 0x153c1fa83110dcd00ae0238030801302bc0168009015200ac06e80df01990376054802d05120e0a057c3d10059011e13280cc805b02a4016839106f900b601680df01ba0ddc023872c805b02a4016821701be08bc08180ae808f02a4114817f05ce05ac023802681b3008c2da40638de617ac2f785e30b6a04441c3825902da03642c780f300ca168c10a806282cf08f413941438286087422a812f02ce12820eec85f0bfa101c2f0411383e2044c0f641db8e4e046e08d86c283b30e1c2f140ab805600b405580c283af04740ec41cb803a0252095c29706ad03161cf881f07690306145835e808f0314060804705d20102085c12b094500560e5810b002a075c05ec0bd0bc500561e287c10216072c2f185b5002a17aa0ebc6f3096e178c07dc0fb0b69042e0e5804f00fa174439e82550d8e1f0408541cb839607561e2803e8397008c40d83c507860f1c1e48625041206ac41b86f30ffa163c0ed813f0462160425e870b0b450716361824502ca0f4411683d3007a0d6a09dc0751029047e02d811e80a301441ac400581ae0012055c769044d00561d0833d068e013c11c86c7094215ec00a85c480ff04e422c401f803e0a52007c00f0a2501de0d4807680c302ac09d818306de021c33e400f840a003c20880e906ce0ccc26f84bb0a7201fc38b8061008619ba0c8c20d00b1060e3a1813b0416196c0f681830ee902961568630812b084c1b580950149062e1cb884c83130f441e9865d102e05441c0875d00621f3c1bc418588a21e6208fc1dd023e18d40ed4025853e10641b482d1059a0c6c012417382e605be361824902dd05ce0b9863300bb0174125835d07de077a0b9c08306ba0a84435416f8d86047c04181de82c3166c0cf85c081ab058406a800482c320fc06a800681d7117c2744091841a1592038c2090ace01bc1b5805b003a024404a869d00e203aa090c20903da12fc06d87d08227036c03a40fd86d614da025c40b06660c5c025847508b600a421e4025853e044c19b83f1004a048206cc45508120582056c2c101070f24345405986d6125a00bc36b00b2085401f80d9072203f427888570c12020c12680ad030a0f140a980170c9902fe05f801082c308040dd825902b210ec28141178fc2045a07bc48d01ed0566247861e82af121434140af8dc60c52051c4030b5d002e051800a80a30144005403d807a002a003c007015d001600280ae80eb001403a41498b061cd42c441478aea19ca0a2c7c10bb504fe25086eb104904f613385e6827317bc20485a2825709642e241278baa17d42d4859501a706d40694119893e0fc411881ca819f07c408081aa80b301641c9835880ef016c109801d012a01dc3b282a10eae194c0ee4077827e084c1b5869d019e0c9403b40d986d600fc1c884f100b2137200fc5190a3613bc01484ab003e05cc1d183450e5d029602d876280a7105c10580528127212c2c382030b5901be1b582150e1d014e3a1865b0306049a01fc03f0c3a024c052824900a60464400405380a6024c052806f002201f4095841501b208241e781e907f61f5a095c06f0032014c04980a5002201f43a2812b109a192c09e87d70f5a0dbc1fe82cb070504ae049812a81b31b1c0368156814b0294037805300fa0044085824f0592130a052c03f00de014c03e8339070a09bc3e2847d08fe0752037c0a500a600441e185e300db17c42f684050bb500fe036803f00a6004403e820d0e8a01bc0f780d903e101b601f80a500a601f436384c3012617440a2857b0a8201b41f085f080db176427285e5081601b2052c053002201f402781a90aca071c106805f8d8e201a01fc053002201f402f8093014a00fc26181390d8e051c04b803d029208c40ac414780a601f4008805f0126029401f838105a6051c2f64149828a15e428286c90ba1051e36384c3069d05163b385f08273014c008805f0126029401f812b80a601f426186c7024717b42f8855d0b4500fe002807d0412048c01d803f04d5048e2b084bf01b31f3c32240ab84161c3a052c05300fa21b2049c05307f101b641185c3059e15da02fc31d00a70e4402f806d01fa0ec41b0836b06d220bc16980ab093e10d404986330892017402984e1073e1d1440585450af215fc2a78539084a07ea049c39100be01b41d8882f0156127c17e80fd06d6036437e80930149036603680fd00be0e44055849f076220bc17e844b031612543c940ab80da03f41b5836900360e4402f83b1105e1254248849b01060fc4055886310d60b8c0058101079e053c0a4814481570e4441786fd014a1b04049c75d05d9020e060818903ae0932036c05f07220a0c3f784f1012e0da403682a107861ff40498755010616d2049c39107d2127a041c5d110160a8a036c39100be0a0c27883690c9a0dec39683af100a0e7c3f7836b0ef6125404b828b07d21e7c0f7849f04621b040ee81050be2130c06c85ed0af214142bd8541086e0f8c1ef847b0816086c2e6405f8be201b41c8808306d6024c1d883b50dfa15bc3ae83af0f9e02ac02f8779014a008411583c902dd02ae1c8800504f1029602f87790a29024e041836906d60d841c8806d05161fbc05280ab04fa19341bd839f0e8a1ff42a2857b0afe150429c85b506aa04ac0a34083872201b41ab84f105161fbc05280a90dfa03ac13e82810b6a) (q (ReplayFast.packedGroup 6 0x8c41b8802307961bcc3fe87dd05ea0e242ed81e3068e17bc250857d0d4e0ccc23981770b0212f42bd854909f208fc2da85ed033e06c426284b305b60574273802909aa04d412e8001037e0424372804d03a503061c28371000a0f2c3fe86f30bb61a7c2f7400586e2008c0028153093e091c30c82450472008c2bc857d029a153c35381c910be11b4379877f0656030403787fd0bda16d4212848708ca0b4c145830a8183082c00d80530da21ff409985ed0b6a124424380c108c9001611c837100461b1437981530af215f40a6854f0d4e217c00280530ffa17b42da848708ca0a2c0a740058de6126c3628239004601bc1b587fd0bda16d421381d1090e11940aa8265051608b41af800501cd054e1b886f30472151439f806f04721bcc2a280530e7d053e11c814d00a604cc1ae414d8afa1a9c2bd8541056104ce3df853707a904ae36180828197114c103403783e203e40d54033806e00ca059c435070a127a058c39b0161020e0958082806b08cc0de850f0a1a13e428281cf04321fec0cb80cb006a02cc268408386ae0d6414d8832804b00941b48082803f0b6400f40d18266095c0f240479036011c3fe80110bbe179c2fa8363070e0e8401185d50666034208cc35d00860462019c03303cd0526002822c828f0d1c0a2c7f50551018620b8060828305142c7413b874216142d684d90d2d04e63538239033d04be1e58238825b0bac219412186da1c7208fc48f0806151c2ab83f50daa0604159411b891e100c29684c90cee120c25c85470aae15440c9827b099a1b540c081b3003d03d619185e28027004c0c340b187321b0c1c8861901620e2a073c0070079007e22786e7084e0cc400f846e80a70f3c0294059842a0162069c11d083608440a7815303420f0c3bf867500d102a61cf837f0de502760a085b480ab207402a87d081031f8c14f82cd05a20c6c3d3404786d6084c08f4013808e004c11f805d809e0dac04481cb00b61e72009c047002608fc01182550ba1004e23b808105a602a42f78455094615fc29c80130046013c1c8813906f60d841b4839f0185004e054804700ba020423b85ef08aa128c2bd80130a920fd413f83110afa1a9c2bc85170046174421184790de6034c2c88593013a1cbc198823505b9034e0278081015211dc2f7845509461bcc2bf853901a60c8c2ed80e586ce030a069c47708aa128c2c084bd0fb10276009847b08ee15ec2bc85490a0a0fdc1fa821904360c4413f819501ea027438340b58ab619ca02ec03f0472011c0548013009e11dc379805d0a8a15ec28085490102008c1918089024e0fdc2e88477016a17dc2cb80d30b5502d609480b503fa20ea05ac2090a121d1c09080db027502261b484708103011c11f405d807e08e402380a90bda1f6c00986f302361512023c0a90026013c0ea86f3078a08e42a2857d0d4e011c21a84990e660172023c0e70152075402786f3078a15142c084bd0afa1a9c2bd8549028e011c24f83850d8605c405a849701ca020401280890031039605486f30a8a15f4353857b0a9208e400985db08ee0ccc1de85ef0be203ac07240b58832106c24985b5015208e40098477087e0fdc2d18129025e08040da812d02c211cc0f6824f0169039e0ea80e7078a051e027836906d60d8437980a9019a15120a0c7370b45039e1e280e703aa1bcc02380a9002610642da8239083608c423b84930a8a15ec2be85810a921a9c25e843f07ee168c094812f040206d40b08271049e07b2073c23103aa013c3798047015212741e287330a8a16d4073858109b6064425e80dd0d7a1862073c1d50de602a423b8861092e07d405482390bde171423b80130af615241fa83110afa1a9c12c85f10bb61204072c0e701ca0bda09bc14704d1020620e808080b7016c361849d028102a60548413026e08fa0a0c20f03c104e6027839110ad04de0548417009e04dc209838c826f124c054411b8afa1a9c02e41038b4e121c2cc40a9878608fc02780a904260162054c02301520f0c23b810309860f2c0914103820604461e5803e8207013c1918023015218b41b084770de6190c066c57f0a72030e2c785330bb502a61e1804f032202a40c583230036060a054c3c3047d014e02987e10035017633985da808f011c02740138152013c009804782de017402340138152100402780cd00260da439280818932076a009c0130ba2013c05480cd064e11dc0ea86f30dd615fc2c08539097a020412f804f064e136c1b0840707860d52009c04f080202a40668327003611dc0ea86f3078a08e400984a10392082c26d857b0fce13e42da8137078e015c06f849f0c320a841ae80430232080c39440578c66112424d817b001618a2009c4010152013c06681d5064e006c009804f0792030c319849900ad030e1e4804f01860d5c08d83f081870f0c15083ed0c32127c36180f30282053406140f383460d2a009c0a90de603cc2c084bd0afe14e400985b481e711dc1e1886080271bcc027836100261ca206fc6c306a6057a06ec5d104aa1cc40a44089809e0dac14f802501120d6a066c0a9078604e2054c0a9047d02be206856c8153013c2f680a906d20e52054c5ed080218b42144083853e020c1ad405d809e05bc319805d009d011e027886b0542013c0b7808306b900b622a848b061e12842bd85790a92) (ReplayFast.packedGroup 6 0x12340038239004601f408586f3017a01f425b85eb009e00042e2857f0a72058c2d9813b0d1e071c2d8400781b20024003807d096e013c00085c50d8e058a004c00700fa1bca003c009001610bc113800707321862003c02307a60f440038021007a0d641b4801b102e0024379800b085e089c00083cb0fe60f142e281f9092a12442f780690286168a010c00900161a62004c00b07a60f2c01583d1000e00840b2802d01060ad41ac883710620f141ab879f05fe009c218800902d20eac077832901c200c2016c3d307a200ac0038027004200041e5843106c20da43f980a9019a2182015c02102ca1b0a013c02102ca1b0c01082230856127a004c16902ca002430a838f00620c841e888188043002c1e9802107a200f41174021804e008418482fb08650086005802701760082013c35906ba0da41e2831e8043002c267802680170004010822501ae0f441e98817007a002c1e2876b005618241cc802f025900ae1ac835d06d20c7a010c3d3004100a62d8819f0b3100861e88021049e00a4218822d04620f2c1e280010b8a186424e82f9000e141c1ae8093047e15ec02185b509f21eba014c029000200bc1a486c3005600c406d82ab1062182426e821f086500ae0d382770c3610ca014c3cb0002119c3b5402187a200041e983c51092010406d80210ed600a40b2821f0c1900a61168433039a0902010c431045a090417d82f906b90006039800100420e440c44021807e00060398023005600041e58239000a1cfa003c36b00a100160378052800300ac002807300020d841b586f3000e00841c286c3099e093c25a8506804301cc002802b000e0f44010802909ba127c41883e906b900a60398001000a00ac0108491092a0dac00d86f3012e008c0e48086800f01cc01183d5000e00a41238514800300ac0398005009a01cc00087fd000a00ac010802d07321e7c0e2402d80e60f44105849708020724010835906ae20c441b84dd020e19f4127821f0252141c18f857b089a2142000c0050056008403980230bd6049410e8421032209bc02b83d1005a1b0c1ac800100861bf4418883702a213740838231049e141c2bd857f0b0213e429c84bd01420edc34385a280af01cc026c3d5050a001c1ab402180e6008c3f08369024a04ac010802d07aa001c014402d848a11140b2818f01e606e2015c073078600ac2a9836908320202015c073000a0f141e383c300461bcc2da802b0a8a082c0e483270dd2106c2bd857f00ae006c1b080df09f2152429c849f0fce07ec30c812906aa0a8437681190406101c2c5402b87860f1411c86f30a8a15f4353801f8b46067c2ed400587920f3c0808073016217ac00f87e10416044c0c8840107a601cc15d8004803f008c2f583d30742007c2fc85a9047206342fe401f8202008c2f5848b019e00ac1e980d50af214fc2be86a70a9e145c05580f100e60d1c02685990206169c22a80a30b5610dc3cc802d019604dc00f8464805715f435385790a9e0f4c01540d5848e088406a81f2819f0f4c3a0404d87a6008c11c87410af215f42c0854f0d4e12f40158231048e0134117824f0dfe02da026c04d00e500ae03980b1093e1b1401540c1852202ae05785f90812169a053c3670b1d025e2c785ed0b460f642ed40738bc6025c11c802300e601f42f58387014e1bcc3fe84a101561c0c060807902821cfa060c57f0a720e1c0a240a7812e01f4060409780fa12dc01185eb078a029c04b80cf02421bcc3fe87f50bc60e1c076871f08aa08da076c1a50941039e2bf85390bc60e1c1544097878a01f425b80230bd61bcc0678091012d033e03e80b98bd61bcc2f685e303b2176c2798156814f0f2c03e84b7004601cc2f583d307a2124c37980cf08c6025e07385e2810f09143bf86d080e703fc03e80b9078a021c0e380970ef6029c07f807d0172043424885e30046072410585eb01da093c33884cf045206dc36886190c360b0c1638133038200c4172807281db141c063c57f0a7203f204bc087038e029c07f807d0de602e4086849106c217ac2f1833d00460724105804f0cfa07bc094824f04ca141c15780ed0af615e429485490a2e04f41e281330c12186c0a3834d06ea010c04b80c6828f1b3c2544133893e091430c877f0da20cd417082c30381021e07f807d0de602e408684910bc6008c0e4820b06de021c1e28132810f021c3f381eb099e06dc1a086d0821b03fc2f1807d04161ba412d87fd0de617ac1c3810d026b0e1c38185da826717ac105867d03de04a412785ed070e103c08640ff80fa0f2c06085e281731bcc2a285e30afe14e42f583870172071c0a340fd870e0e840e3825b06c20aa2060c0230bd60cf41a380c101221bcc073c58f0b6a07643b040c1878601b2055c239067a16ec2fe83a1070e1d842ca80ab0f821ff405c84a081570cf41c387610b2a17e4086874f038e16a2026c03f0de61ff43a085790a9e15f43538007004600a41ea802b0462160425e823902aa03fc10f81ed03ea082c10683b70c56056a015c239007e127c21a802b02aa109c2fe82a703ba1f842d5402b8292089a014c28506ae03f41ae4007807e1bcc3fe87410af2153c1d584610472008c24e839b073202c41ea82870512001c13b802b06520cec1b4825b0e7d001e00380ab02aa17c431585ec80030e140608435093e))) (q (ReplayFast.packedGroup 6 0x142e2800703ee000c00086b90a02138c09485d1019201940078487046613e43598109021e0414128848d095a00cc021851f00160eb412f858100f6085425e825302ce199c138819900d61bbc07181af038e135c047808d0296176c0be8361001a100415e400f8bda00142e280010ba200441d6800f0af500460ea86f2801f00142e2800703ee000c00086b90a02138c09484f90ba208cc128800b075a097c2c0800f097a1dda007c41b0002174410a83270296013c08286b28017000c005823f000616d40ea85eb0002174400286c707421c342d1400b800a000c000805e801300d43524005800a178c00587fd001617bc002800b002217ac1c380090de61c0a004c00900f20004002800b002212dc00185db0282071c0ce4009800a1fd40058011096e17ac003804f000217442c785e303b2080c004400b800a003c03080030002174404e85a30bb6002c28883c50271003e00781110bd5003e00281d9000a178c048800506e212dc00186f301f500260de858f009208cc27d4007800616d2002c0030b6a00042e88009000e00143f08003001e016419384010ffa005c2f586f30dd615ec2be85490d4e11542ed85ed054603ac198809b0132012a007c007000a1f8400180010ffa003c2f5803f07220f142ed80c50079003e00085d10ffa0e8401e80a50b15002600385ef000b000c0024007800e000c00085d10bde16d400485a2800f000c00080070026104c0c885b50b1e176c2d1800f01b9004e00085d10006002e2da85a30bda0c0c39b4007800600042e88091078616d42c785a3048617b2002c3c30009000e00180070112000c00f8007038e084c1a880270002174402780110bd6002c19e83a101ee171406087fd02521d1c12781228017007c00885eb0006084c00381c706a2009c11c80010ba2179427285a107421d2a003c01f000e00442f580030bc602e437987fd026a011a003c003012a00bc00e4003804e002c0018239000e176c0538020800f001c001801b0792034a005c03f0de5001e0058027007e007c00080070ffa049a003c027007e17ac0038003003e08740b98012800f009c11c803f0006007c3fe80288007001c00184190422075c08e8114800f006400180250029000e00f85ef003e001c2f58003068e008c104802b006e00ec07c8112805717ac00f80010de61ff4063813e8047009c00385eb000608e41a3804f067a00042e885c50386123c265857b0c0d001e013803e8007000c07a800706d2192c2008013804e08e4104801f00020e84245813f0af615241fb8129097e1d1c06d80750059001e01385e90b1a17942d08239086e1b2c3558022800703d400085d10b8a070c00f8027057207f401585a70b56094411c80af086e001c098801302360d0c1a28003023e146c29f854f07b60a543cc4013886e009c11c85c50002174412880128057171400085d104a207f400085d10b8a070c013801f02b2140c2a5823901560b7a013c001003e009c00885eb00561ff4379813f0fea039a013c0310056009c191800b83fa007c00084c30016141a018c027078a0c8c00f86f0804f007c013802b006200043fe80ad07a2010401e85da80830e7c379881310920ec201ec13f0afe14e401e40318002006c00f85c504da130c2ed85070afa15fc2c086a70a7212f42f78455080e00c401ec0e50b1d00c600085d1074a0e9c2f6858f06620142013c0010ba2007c2ed85a3004e17ba005c68d001500ae1e2801f005602fc0e380b9005f016c36d402b803e1bc400085c5003e174402e802b002212dc37980f6805317ac1d0827500021744250857f0a7200bc1c38028805f176404585a0803f00c42d180010ba2095400f858f02221df4379850b0a4204bc32f401f806200042e8801f0aaa148401783c5007e08e4379865e805f06a401780410bc5007e0d4812f003d00c600085d104221e441b080310352045c2c785c5008a00f4026405183fe03a404281ad013d01360ff80e90c9e15ec2bf85810a0214e425e8261077e0bcc042809f065a06b2018c0310bc60f0c020c3cb00d900c63c88361005e0c8c018803d82221bca018c01b082e00042e880c30a6214841d681830b8900be038806f00ed00b62b48055035500ae04481ca8013122c0048736804f122c22a808a804700042e882550ef9002e000883a801311544204007891e189a000c00700020022003c5e3000300c401583d7000e00bc11c802d0806002c2ed867300021552005c02306d205e401340018002001c11c800b0fe6148408540318056001c3ed402f800e08e401583d700461cfa016c00b0bdd00ae00580010fe6001c2e28259007e008c283857b0a521404031800b000e00042e282590a0e160425e857b0a92140401f86f30bd608e43f980d903761e1c0b681f70bde17b42f8807f01a204c40b383270b1e1b9413080e900ce08c411d86610dde0cfc05983bc80170f0c003823900461cfc011800a80530ee41dd8333065d002e005806f0786009e00085c50126001c11c803f0d8e042c2bd85010b6a06ec2718581097a15e42a784f90bd608fc2f681bb0be2163c315818504b205d40b38261032a098a010c5f10bda176c0618437081602d2005c5e30013002400085c5091a001c11c802300fa17ac19e804f04b2128c2be86a70742058c2cc8029002a02da004c0010b8a) (q (ReplayFast.packedGroup 2 0x171400085d104a21234001857b0a0e04bc3524003800e003c24380050b8a12340fb80010ba208cc128800d07420e94001858f0dca01ec00440038016003437983a7074a0e8400285c5000217441288501000e07dc24680030d72003c11984f9095a00cc0648079002e066c03585e30546135c1788038801b) (ReplayFast.packedGroup 0 0xa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821197 : (runProg 6 (evenMask 217) (s1821197,get4 s1821197 0) p1821197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h43 h60 h61 h107 h113 h120 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u56 := (R (R (R Z4128 u43 43) u107 107) u120 120)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u32 := (R (R (R Z4092 u43 43) u96 96) u107 107)
  have u48 := (R (R (R Z4124 u43 43) u107 107) u112 112)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1821197 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u32 Z1386 32),Z2647,(R u1 Z15 1)⟩,⟨Z555,(R u65 Z1670 65),(R u57 Z2928 57),Z555⟩,⟨(R u113 (R u65 Z834 65) 113),(R u70 Z1946 70),Z3575,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u70 Z1093 70),(R (R Z2327 u105 105) u125 125),Z3886,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z277 70),Z1457,(R Z2696 u120 120),(R u70 Z277 70)⟩,⟨Z610,Z1736,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z610⟩,⟨(R Z892 u66 66),(R u71 Z1999 71),Z3658,(R Z892 u66 66)⟩,⟨(R u71 Z1142 71),(R u63 (R u48 Z2385 48) 63),Z4037,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1513,(R u126 Z2784 126),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z676 70),Z1839,Z3351,(R u70 Z676 70)⟩,⟨(R Z950 u67 67),(R u57 Z2074 57),Z3778,(R Z950 u67 67)⟩,⟨(R u57 Z1226 57),(R (R u48 Z2461 48) u64 64),Z4065,(R u57 Z1226 57)⟩⟩,⟨⟨(R Z469 u66 66),(R u63 Z1553 63),(R (R Z2853 u120 120) u127 127),(R Z469 u66 66)⟩,⟨Z735,Z1881,Z3443,Z735⟩,⟨Z1034,Z2223,Z3833,Z1034⟩,⟨(R Z1321 u122 122),(R Z2565 u49 49),Z4108,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 Z1405 124),(R u56 Z2654 56),(R u65 Z33 65)⟩,⟨Z567,(R u113 (R u65 Z1685 65) 113),(R u57 Z2956 57),Z567⟩,⟨Z854,(R u70 Z1951 70),Z3613,Z854⟩,⟨(R u70 Z1100 70),(R u48 Z2333 48),Z4018,(R u70 Z1100 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1477 u89 89) u125 125),(R (R Z2726 u49 49) u61 61),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z622,(R Z1744 u66 66),(R (R u63 Z3236 63) u64 64),Z622⟩,⟨Z898,Z2005,Z3710,Z898⟩,⟨(R u71 Z1152 71),(R u63 Z2398 63),Z4042,(R u71 Z1152 71)⟩⟩,⟨⟨Z437,(R u126 Z1525 126),(R u126 Z2797 126),Z437⟩,⟨(R u7 Z697 7),Z1847,Z3375,(R u7 Z697 7)⟩,⟨Z998,Z2138,Z3787,Z998⟩,⟨Z1272,(R u121 (R u113 Z2523 113) 121),Z4071,Z1272⟩⟩,⟨⟨Z480,(R (R Z1585 u96 96) u127 127),(R u56 Z2875 56),Z480⟩,⟨(R u48 (R u32 Z758 32) 48),Z1895,Z3501,(R u48 (R u32 Z758 32) 48)⟩,⟨Z1045,(R u124 Z2263 124),Z3840,Z1045⟩,⟨Z1353,(R u113 Z2573 113),Z4118,Z1353⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u124 Z1416 124),(R u56 Z2666 56),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z577,Z1707,(R u128 (R u124 Z3095 124) 128),Z577⟩,⟨(R Z866 u2 2),(R u7 Z1971 7),Z3617,(R Z866 u2 2)⟩,⟨(R u7 Z1113 7),(R u126 Z2361 126),Z4023,(R u7 Z1113 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1481,(R u113 Z2745 113),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z631 u69 69),Z1752,Z3320,(R Z631 u69 69)⟩,⟨Z913,(R u56 (R u48 Z2025 48) 56),Z3758,Z913⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u48 Z2437 48),Z4051,(R u56 (R u32 Z1172 32) 56)⟩⟩,⟨⟨Z451,(R u32 Z1535 32),(R u63 (R u56 Z2808 56) 63),Z451⟩,⟨(R u71 Z720 71),Z1851,Z3384,(R u71 Z720 71)⟩,⟨Z1002,Z2143,Z3806,Z1002⟩,⟨Z1293,(R u121 (R u113 Z2531 113) 121),(R (R Z4080 u43 43) u107 107),Z1293⟩⟩,⟨⟨Z506,(R (R u32 Z1609 32) u64 64),(R (R u56 Z2883 56) u64 64),Z506⟩,⟨Z792,(R u6 Z1915 6),Z3519,Z792⟩,⟨Z1057,Z2276,Z3868,Z1057⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2593 u122 122),(R (R Z4127 u43 43) u107 107),(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1450 u61 61),(R u124 Z2687 124),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z590,Z1727,(R u128 (R u126 Z3198 126) 128),Z590⟩,⟨Z882,(R u71 Z1988 71),Z3632,Z882⟩,⟨(R u7 Z1127 7),(R u126 Z2372 126),Z4032,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z379 1),Z1486,(R u56 Z2756 56),(R u1 Z379 1)⟩,⟨(R u70 Z667 70),Z1799,Z3335,(R u70 Z667 70)⟩,⟨Z929,(R (R (R Z2062 u72 72) u112 112) u120 120),Z3762,Z929⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R u48 Z2456 48) u64 64),Z4056,(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z460,(R u63 (R u32 Z1541 32) 63),(R u56 Z2813 56),Z460⟩,⟨(R u71 Z727 71),Z1869,Z3425,(R u71 Z727 71)⟩,⟨Z1019,(R (R Z2166 u105 105) u122 122),Z3828,Z1019⟩,⟨(R (R Z1317 u89 89) u122 122),Z2560,Z4102,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z527,(R (R u32 Z1613 32) u64 64),(R u57 Z2917 57),Z527⟩,⟨(R u65 Z821 65),(R u70 Z1938 70),Z3566,(R u65 Z821 65)⟩,⟨(R u6 Z1076 6),Z2317,Z3882,(R u6 Z1076 6)⟩,⟨Z1377,(R Z2620 u49 49),Z4147,Z1377⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1387 32),(R u56 Z2648 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z556,(R u65 Z1673 65),(R (R u57 (R Z2929 u49 49) 57) u61 61),Z556⟩,⟨(R u113 (R u65 Z837 65) 113),(R u70 Z1947 70),Z3577,(R u113 (R u65 Z837 65) 113)⟩,⟨(R u70 Z1095 70),(R (R Z2328 u105 105) u125 125),Z4015,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1462,Z2700,(R u70 Z278 70)⟩,⟨Z612,(R Z1741 u66 66),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z612⟩,⟨(R Z894 u66 66),(R u71 Z2000 71),Z3661,(R Z894 u66 66)⟩,⟨(R u71 Z1144 71),(R u48 Z2386 48),(R (R Z4038 u43 43) u107 107),(R u71 Z1144 71)⟩⟩,⟨⟨Z421,(R u126 Z1514 126),(R u126 Z2787 126),Z421⟩,⟨(R u70 Z677 70),Z1840,Z3352,(R u70 Z677 70)⟩,⟨Z951,(R u57 Z2081 57),Z3780,Z951⟩,⟨(R u57 Z1229 57),(R u121 (R u113 Z2516 113) 121),Z4066,(R u57 Z1229 57)⟩⟩,⟨⟨(R Z472 u66 66),Z1571,(R (R Z2854 u120 120) u127 127),(R Z472 u66 66)⟩,⟨Z739,Z1883,Z3488,Z739⟩,⟨Z1035,(R u48 Z2234 48),Z3835,Z1035⟩,⟨Z1322,(R Z2566 u49 49),(R (R Z4113 u43 43) u107 107),Z1322⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u124 Z1410 124),(R u56 Z2659 56),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z568,Z1693,(R u63 (R u57 Z3010 57) 63),Z568⟩,⟨Z856,Z1952,Z3614,Z856⟩,⟨(R u70 Z1102 70),(R u48 Z2340 48),Z4020,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1478 u125 125),(R u113 Z2733 113),(R u71 Z311 71)⟩,⟨Z625,(R Z1745 u66 66),Z3317,Z625⟩,⟨Z902,Z2011,Z3713,Z902⟩,⟨(R u71 Z1153 71),(R (R (R Z2429 u107 107) u112 112) u127 127),Z4043,(R u71 Z1153 71)⟩⟩,⟨⟨Z440,(R u126 Z1526 126),(R Z2802 u120 120),Z440⟩,⟨(R u7 Z701 7),Z1848,Z3376,(R u7 Z701 7)⟩,⟨Z999,Z2139,Z3789,Z999⟩,⟨Z1290,(R u121 (R u113 Z2525 113) 121),Z4072,Z1290⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u32 Z1589 32),(R u56 Z2878 56),(R (R Z496 u3 3) u43 43)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1900 u69 69),Z3510,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1048,(R u124 Z2265 124),Z3854,Z1048⟩,⟨Z1365,(R u113 Z2574 113),(R (R Z4123 u43 43) u107 107),Z1365⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u124 Z1417 124),(R u124 Z2675 124),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z578,Z1710,(R u128 (R u124 Z3096 124) 128),Z578⟩,⟨(R Z868 u2 2),(R u7 Z1973 7),Z3618,(R Z868 u2 2)⟩,⟨(R u7 Z1116 7),Z2362,Z4025,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1482 32),(R Z2750 u125 125),(R u1 Z370 1)⟩,⟨(R u6 Z638 6),(R (R Z1768 u3 3) u43 43),Z3321,(R u6 Z638 6)⟩,⟨Z916,(R u56 (R u48 Z2028 48) 56),Z3759,Z916⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u48 Z2439 48),Z4052,(R u56 (R u32 Z1178 32) 56)⟩⟩,⟨⟨Z454,(R u32 Z1537 32),(R u56 Z2810 56),Z454⟩,⟨(R u71 Z721 71),Z1852,Z3385,(R u71 Z721 71)⟩,⟨Z1003,Z2154,Z3823,Z1003⟩,⟨Z1294,(R u121 (R u113 Z2532 113) 121),Z4083,Z1294⟩⟩,⟨⟨Z512,(R (R u32 Z1610 32) u64 64),(R (R u56 Z2884 56) u64 64),Z512⟩,⟨(R u1 Z795 1),(R u6 Z1920 6),Z3521,(R u1 Z795 1)⟩,⟨(R u6 Z1060 6),Z2291,Z3875,(R u6 Z1060 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2594,Z4133,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1451 u61 61),(R u124 Z2688 124),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z596,Z1730,(R u128 (R u126 Z3199 126) 128),Z596⟩,⟨Z884,(R u71 Z1991 71),Z3641,Z884⟩,⟨(R u7 Z1129 7),(R u126 Z2374 126),Z4033,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1492 32),(R u56 Z2757 56),(R u65 Z396 65)⟩,⟨(R u70 Z668 70),Z1820,Z3337,(R u70 Z668 70)⟩,⟨Z933,(R (R (R Z2063 u72 72) u112 112) u120 120),Z3763,Z933⟩,⟨(R u57 Z1220 57),(R (R u48 Z2458 48) u64 64),Z4057,(R u57 Z1220 57)⟩⟩,⟨⟨Z463,(R u63 (R u32 Z1543 32) 63),(R u63 (R u56 Z2815 56) 63),Z463⟩,⟨(R u71 Z729 71),(R Z1874 u5 5),Z3433,(R u71 Z729 71)⟩,⟨(R Z1025 u5 5),(R (R Z2167 u105 105) u122 122),Z3829,(R Z1025 u5 5)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2562 u49 49),(R (R Z4103 u43 43) u107 107),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z528,(R u1 Z1644 1),(R u57 Z2918 57),Z528⟩,⟨(R u65 Z824 65),(R u70 Z1940 70),Z3569,(R u65 Z824 65)⟩,⟨(R u70 Z1086 70),(R (R Z2323 u105 105) u125 125),Z3883,(R u70 Z1086 70)⟩,⟨Z1378,(R u113 Z2624 113),Z4148,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1392 32),Z2651,(R u65 Z31 65)⟩,⟨Z557,(R u113 (R u65 Z1676 65) 113),(R u57 Z2954 57),Z557⟩,⟨Z845,(R u70 Z1949 70),Z3591,Z845⟩,⟨(R u70 Z1097 70),Z2329,Z4016,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1468,(R (R Z2721 u49 49) u61 61),(R u70 Z279 70)⟩,⟨Z616,(R Z1742 u66 66),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z616⟩,⟨(R Z895 u66 66),(R u71 Z2002 71),Z3663,(R Z895 u66 66)⟩,⟨(R u71 Z1148 71),(R u63 (R u48 Z2390 48) 63),Z4039,(R u71 Z1148 71)⟩⟩,⟨⟨Z424,(R u126 Z1516 126),(R u126 Z2788 126),Z424⟩,⟨(R u70 Z679 70),Z1841,Z3372,(R u70 Z679 70)⟩,⟨Z973,(R u57 Z2083 57),Z3783,Z973⟩,⟨(R u57 Z1232 57),(R u121 (R u113 Z2519 113) 121),(R (R Z4067 u43 43) u107 107),(R u57 Z1232 57)⟩⟩,⟨⟨Z474,Z1572,(R (R Z2856 u120 120) u127 127),Z474⟩,⟨(R u48 (R u32 Z749 32) 48),Z1884,Z3491,(R u48 (R u32 Z749 32) 48)⟩,⟨Z1039,(R u48 Z2236 48),Z3837,Z1039⟩,⟨Z1344,(R u113 Z2570 113),Z4116,Z1344⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z1411 124),(R u56 Z2660 56),Z141⟩,⟨Z574,Z1699,(R u63 (R u57 Z3012 57) 63),Z574⟩,⟨Z860,(R u7 Z1965 7),Z3615,Z860⟩,⟨(R u70 Z1103 70),(R u48 Z2342 48),Z4021,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1479 u89 89) u125 125),Z2736,(R u71 Z312 71)⟩,⟨(R Z627 u69 69),Z1746,Z3318,(R Z627 u69 69)⟩,⟨Z905,(R u56 (R u48 Z2019 48) 56),Z3735,Z905⟩,⟨(R u71 Z1156 71),(R (R (R Z2431 u107 107) u112 112) u127 127),Z4048,(R u71 Z1156 71)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1528 u96 96),Z2806,(R Z443 u2 2)⟩,⟨(R u7 Z704 7),Z1849,Z3380,(R u7 Z704 7)⟩,⟨Z1000,Z2140,Z3801,Z1000⟩,⟨Z1291,(R u121 (R u113 Z2528 113) 121),Z4078,Z1291⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u32 Z1595 32),(R (R u56 Z2880 56) u64 64),(R (R Z500 u3 3) u43 43)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1901 u69 69),Z3515,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R Z1051 u69 69),(R u124 Z2269 124),Z3861,(R Z1051 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u113 Z2577 113),(R (R Z4125 u43 43) u107 107),(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u124 Z1421 124),(R u124 Z2681 124),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z579,(R Z1715 u2 2),(R u128 (R u124 Z3097 124) 128),Z579⟩,⟨Z876,(R u7 Z1976 7),Z3619,Z876⟩,⟨(R u7 Z1122 7),(R u126 Z2363 126),Z4026,(R u7 Z1122 7)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1483 32),Z2753,(R u1 Z373 1)⟩,⟨(R u6 Z647 6),(R (R Z1796 u67 67) u107 107),Z3327,(R u6 Z647 6)⟩,⟨(R Z919 u3 3),Z2038,Z3760,(R Z919 u3 3)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R u48 Z2444 48),(R (R Z4053 u43 43) u107 107),(R u56 (R u32 Z1181 32) 56)⟩⟩,⟨⟨Z457,(R u63 (R u32 Z1538 32) 63),(R u63 (R u56 Z2811 56) 63),Z457⟩,⟨(R u71 Z723 71),Z1860,Z3417,(R u71 Z723 71)⟩,⟨Z1004,Z2161,Z3826,Z1004⟩,⟨Z1295,(R u113 Z2537 113),Z4084,Z1295⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R u32 Z1611 32) u64 64),(R (R u56 Z2885 56) u64 64),(R (R Z522 u67 67) u107 107)⟩,⟨(R u1 Z804 1),(R u6 Z1925 6),Z3563,(R u1 Z804 1)⟩,⟨(R u6 Z1069 6),(R Z2299 u61 61),Z3880,(R u6 Z1069 6)⟩,⟨Z1375,(R Z2615 u49 49),Z4134,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1453 u61 61),Z2689,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z599,Z1731,(R u128 (R u126 Z3200 126) 128),Z599⟩,⟨Z886,(R u71 Z1993 71),Z3651,Z886⟩,⟨(R u7 Z1130 7),(R Z2377 u112 112),Z4034,(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1493 32),(R u56 Z2765 56),(R u65 Z399 65)⟩,⟨(R u70 Z670 70),Z1825,Z3339,(R u70 Z670 70)⟩,⟨Z939,(R u57 Z2070 57),Z3775,Z939⟩,⟨(R u57 Z1223 57),(R (R u48 Z2459 48) u64 64),Z4058,(R u57 Z1223 57)⟩⟩,⟨⟨Z466,(R u63 (R u32 Z1544 32) 63),(R u63 Z2817 63),Z466⟩,⟨(R u71 Z730 71),(R Z1875 u5 5),Z3434,(R u71 Z730 71)⟩,⟨(R Z1027 u5 5),(R (R Z2168 u105 105) u122 122),Z3830,(R Z1027 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2563 u49 49),Z4106,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z550,(R u1 Z1647 1),(R u57 Z2921 57),Z550⟩,⟨(R u113 (R u65 Z828 65) 113),(R u70 Z1941 70),Z3570,(R u113 (R u65 Z828 65) 113)⟩,⟨(R u70 Z1089 70),(R (R Z2325 u105 105) u125 125),Z3884,(R u70 Z1089 70)⟩,⟨(R u32 Z1380 32),(R u113 Z2636 113),Z4153,(R u32 Z1380 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1403,(R u56 Z2653 56),(R u65 Z32 65)⟩,⟨Z562,(R u113 (R u65 Z1682 65) 113),(R u57 Z2955 57),Z562⟩,⟨Z847,(R u70 Z1950 70),Z3596,Z847⟩,⟨(R u70 Z1099 70),(R u48 Z2330 48),Z4017,(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1476 u89 89) u125 125),(R (R Z2722 u49 49) u61 61),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z618,(R Z1743 u66 66),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z618⟩,⟨(R Z896 u66 66),(R u71 Z2004 71),Z3708,(R Z896 u66 66)⟩,⟨(R u71 Z1150 71),(R u63 (R u48 Z2392 48) 63),Z4041,(R u71 Z1150 71)⟩⟩,⟨⟨Z431,(R u126 Z1517 126),(R u126 Z2796 126),Z431⟩,⟨Z682,Z1843,Z3373,Z682⟩,⟨Z977,Z2117,Z3786,Z977⟩,⟨Z1269,(R u121 (R u113 Z2522 113) 121),Z4070,Z1269⟩⟩,⟨⟨Z477,(R (R Z1584 u96 96) u127 127),(R (R Z2857 u120 120) u127 127),Z477⟩,⟨(R u48 (R u32 Z755 32) 48),Z1886,Z3498,(R u48 (R u32 Z755 32) 48)⟩,⟨Z1041,(R u48 Z2241 48),Z3839,Z1041⟩,⟨Z1345,(R u113 Z2571 113),Z4117,Z1345⟩⟩⟩,⟨⟨⟨Z161,Z1415,Z2663,Z161⟩,⟨Z576,Z1701,(R u57 Z3014 57),Z576⟩,⟨Z863,(R u7 Z1967 7),Z3616,Z863⟩,⟨Z1105,Z2360,(R (R Z4022 u43 43) u107 107),Z1105⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1480 u89 89) u125 125),(R u113 Z2739 113),(R u71 Z313 71)⟩,⟨(R Z628 u69 69),Z1749,Z3319,(R Z628 u69 69)⟩,⟨Z907,(R u56 Z2023 56),Z3739,Z907⟩,⟨Z1163,(R (R (R Z2433 u107 107) u112 112) u127 127),Z4049,Z1163⟩⟩,⟨⟨Z450,Z1534,(R u56 Z2807 56),Z450⟩,⟨(R u71 Z717 71),Z1850,Z3382,(R u71 Z717 71)⟩,⟨Z1001,Z2141,Z3803,Z1001⟩,⟨Z1292,(R u121 (R u113 Z2529 113) 121),Z4079,Z1292⟩⟩,⟨⟨Z503,(R u32 Z1604 32),(R (R u56 Z2881 56) u64 64),Z503⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u6 Z1912 6),Z3517,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R Z1053 u69 69),(R (R Z2271 u107 107) u112 112),Z3866,(R Z1053 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2586,(R (R Z4126 u43 43) u107 107),(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z187,Z1428,(R u124 Z2682 124),Z187⟩,⟨Z580,Z1721,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z580⟩,⟨Z880,(R u7 Z1978 7),Z3620,Z880⟩,⟨(R u7 Z1126 7),(R u126 Z2365 126),Z4027,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1484 32),(R u56 Z2754 56),(R u1 Z376 1)⟩,⟨(R u70 Z664 70),(R (R Z1798 u67 67) u107 107),Z3333,(R u70 Z664 70)⟩,⟨Z926,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3761,Z926⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u48 Z2450 48),Z4054,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z459,(R u32 Z1539 32),(R u56 Z2812 56),Z459⟩,⟨(R u71 Z726 71),Z1866,Z3424,(R u71 Z726 71)⟩,⟨Z1011,(R (R Z2164 u105 105) u122 122),Z3827,Z1011⟩,⟨Z1312,Z2541,Z4085,Z1312⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R u32 Z1612 32) u64 64),(R u57 Z2914 57),(R (R Z526 u67 67) u107 107)⟩,⟨(R u1 Z806 1),(R u70 Z1935 70),Z3564,(R u1 Z806 1)⟩,⟨(R u6 Z1073 6),Z2306,Z3881,(R u6 Z1073 6)⟩,⟨(R u32 Z1376 32),(R Z2616 u49 49),Z4135,(R u32 Z1376 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1456,(R u124 Z2693 124),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z602 u5 5),Z1733,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z602 u5 5)⟩,⟨Z889,(R u71 Z1997 71),Z3654,Z889⟩,⟨(R u71 Z1139 71),Z2382,Z4036,(R u71 Z1139 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1512,(R u56 Z2766 56),(R u65 Z405 65)⟩,⟨(R u70 Z673 70),Z1834,Z3341,(R u70 Z673 70)⟩,⟨(R Z947 u67 67),(R u57 Z2072 57),Z3776,(R Z947 u67 67)⟩,⟨(R u57 Z1225 57),(R (R u48 Z2460 48) u64 64),Z4063,(R u57 Z1225 57)⟩⟩,⟨⟨(R Z468 u66 66),(R u63 Z1547 63),(R u63 Z2823 63),(R Z468 u66 66)⟩,⟨(R u71 Z732 71),Z1880,Z3437,(R u71 Z732 71)⟩,⟨Z1032,(R Z2169 u122 122),Z3832,Z1032⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2564 u49 49),Z4107,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z553,(R u1 Z1653 1),(R u57 Z2922 57),Z553⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),Z3572,(R u65 Z830 65)⟩,⟨(R u70 Z1091 70),(R Z2326 u125 125),Z3885,(R u70 Z1091 70)⟩,⟨(R u32 Z1381 32),(R Z2645 u123 123),(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821197 ok1821197)
