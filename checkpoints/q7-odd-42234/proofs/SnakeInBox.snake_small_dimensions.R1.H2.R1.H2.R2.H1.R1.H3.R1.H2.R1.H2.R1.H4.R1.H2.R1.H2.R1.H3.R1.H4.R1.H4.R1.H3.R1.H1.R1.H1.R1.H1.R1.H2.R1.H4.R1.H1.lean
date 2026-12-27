import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 508967238281003056) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 12885426193) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 119311441764553)) (node (node (lf 1302673) (lf 69826438225983) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 117659824472116) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744801) (lf 105785658223678075989245982)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688745) (lf 126458065109076) (lf 62125695688745) (lf 62125695688745)) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 66524279136297) (lf 1941709) (lf 68727060930637))) (node (node (node (lf 303109) (lf 132507057660081) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 15704342545) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971885) (lf 8265118743802991411352)) (node (node (lf 1319057) (lf 1157561459784024256) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 123157516910646) (lf 129204227498147) (lf 129204227498147)) (lf 40686628405315) (lf 53332622835744)) (node (node (lf 252219172996694036) (lf 3227975) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 132504104607913) (lf 125358956118106) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614661) (lf 66527500509225)) (node (node (lf 14966595743) (lf 1032197) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 16040714443) (lf 139104396091621))) (node (node (node (lf 79790579942186610048679940) (lf 1761463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 16980336853)) (node (node (lf 46731190542357) (lf 3293453) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 128655343566906) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262138234951729288) (lf 136905372803273)) (node (node (lf 53330676293657) (lf 13422362631) (lf 53330676293657) (lf 53330676293657)) (lf 7084382990303170461848) (lf 123709085573321) (lf 62129856929871))) (node (node (node (lf 1417361) (lf 1040475) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (lf 860289795624386718) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3162395) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 12885934144) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 61029808136231)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308727) (lf 138555109113976) (lf 12819308727) (lf 12819308727)) (lf 1053962173398221003) (lf 130857723322570)) (node (node (lf 8265006124671490523280) (lf 16643981319) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1548349) (lf 14564368533) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 141303419363565) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 14227767313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 119311441666201)) (node (node (lf 1433735) (lf 141304224751809) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 123710025162959)) (node (node (lf 100615985488019) (lf 3277117) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446957) (lf 138552693194836) (lf 62126769446957) (lf 62126769446957)) (lf 8486430125394151096454) (lf 66527500755017)) (node (node (lf 1548445) (lf 15301640197) (lf 1548445) (lf 1548445)) (lf 66524816023605) (lf 7449747535) (lf 110016382146554406048989228))) (node (node (node (lf 1351813) (lf 141303419117745) (lf 1351813) (lf 1351813)) (node (lf 25841275035683) (lf 16643981329) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808193998979228) (lf 1794139)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 131953610063926) (lf 129205167055019) (lf 129205167055019)) (lf 111063963566275) (lf 123710025179345)) (node (node (lf 88520954929301) (lf 3195211) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 136354072559706) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035271) (lf 128108608659625)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 8781650092566125297862) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 17249018041) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 125354526933016) (lf 127005338443943) (lf 127005338443943)) (lf 96114251522628260181950494) (lf 15101239501)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 12483280954) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 57181383196708)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366241058964) (lf 128658296356966) (lf 103366241058964) (lf 103366241058964)) (lf 12175328513094859710530) (lf 9150666052579048063176)) (node (node (lf 123705863954589) (lf 14362001415) (lf 123705863954589) (lf 123705863954589)) (lf 9150449853405433495704) (lf 132505178579145) (lf 62129856897071))) (node (node (node (lf 1679493) (lf 745531) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750308872) (lf 125355600674856) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738221944865) (lf 53332690034719)) (node (node (lf 47830433718291) (lf 3244321) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (lf 47834057990211) (lf 495453140528185382)) (node (node (lf 981871590655615122) (lf 12080685108) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819292311) (lf 5436448837) (lf 130857655943338)) (node (node (lf 23092294615075) (lf 1032199) (lf 23092294615075) (lf 23092294615075)) (lf 68723839311931) (lf 52232641372183) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 132507192074417) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 14630469649) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 136903762026697)) (node (node (lf 1695919) (lf 141303956250849) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 1008928926708908190)) (node (node (lf 7896026202252887867526) (lf 3309887) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97318524526761) (lf 125358687682646) (lf 97318524526761) (lf 97318524526761)) (lf 1646665) (lf 62129454227529)) (node (node (lf 6375612447) (lf 15704342533) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 7449731143) (lf 139104396091627))) (node (node (node (lf 319495) (lf 9445818464107209818288) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 1032209) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 14698504347)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 105565599039546) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412128323) (lf 15101272273)) (node (node (lf 119307817394327) (lf 3342673) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661720085) (lf 126458870415456) (lf 33538661720085) (lf 33538661720085)) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 1318945) (lf 12080021511) (lf 1318945) (lf 1318945)) (lf 136902151184565) (lf 62128917192783) (lf 9298240007368016167084))) (node (node (node (lf 368657) (lf 141303956185273) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 136349643374616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 16980385949)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 119859653066816) (lf 15906218149) (lf 15906218149)) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 10404224882845128286226) (lf 3309947) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 15436071014) (lf 34638441930775) (lf 34638441930775)) (lf 129206375243971) (lf 9150666052579047833768)) (node (node (lf 106113677893785) (lf 15301640199) (lf 106113677893785) (lf 106113677893785)) (lf 4094124075) (lf 8855446076609906966672) (lf 61030076833871))) (node (node (node (lf 918828892453732484) (lf 8389492796) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 292766964886405152) (lf 69825498701903)) (node (node (lf 30238650327059) (lf 3227941) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226795) (lf 131954818023496) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 16040911015)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 35737953558581) (lf 13758980293) (lf 62129722712141)) (node (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977645) (lf 51682885550102) (lf 1080995317913600174)))) (node (node (node (node (lf 873787397950718084) (lf 132507057856721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 123709622395033)) (node (node (lf 270353) (lf 1157563659344281824) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 109963377180726) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602263833815416992) (lf 53332689952801)) (node (node (lf 18143619768341) (lf 3293509) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (lf 360328107062231048) (lf 57731139051561)) (node (node (lf 3468267126628559306774) (lf 16643981317) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288719541) (lf 14966989007) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 2040023) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 100065759117336) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 15101288653)) (node (node (lf 46730922074131) (lf 3178765) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 17248821409)) (node (node (lf 119307817394325) (lf 3342687) (lf 119307817394325) (lf 119307817394325)) (node (lf 32988905898004) (lf 138553498501216) (lf 32988905898004) (lf 32988905898004)) (lf 119311039013001) (lf 132506789388457)) (node (node (lf 53330676293663) (lf 12482723847) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 62128917192777) (lf 9298240007367613317292))) (node (node (node (lf 630813) (lf 1024107) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299327662) (lf 1008926177527169180)) (node (node (lf 117110136316053) (lf 3162391) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 128655746220096) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 1106053) (lf 102814874558611) (lf 102814874558611)) (node (lf 30790016876566) (lf 15704506474) (lf 30790016876566) (lf 30790016876566)) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 7084274890716363292816) (lf 15704342535) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637210) (lf 696340) (lf 110620845065368920025317422))) (node (node (node (lf 385055) (lf 140754468831420) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 102266661453876) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 52232909938719)) (node (node (lf 84022336846697872777953286) (lf 3227943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 1908841)) (node (node (lf 10537361557) (lf 13422862408) (lf 10537361557) (lf 10537361557)) (lf 35737953558569) (lf 1712333) (lf 59930565189677)) (node (node (lf 29140078338083) (lf 12214255633) (lf 29140078338083) (lf 29140078338083)) (lf 68723839311901) (lf 122609976533143) (lf 62129856946257))))) (node (node (node (node (node (lf 548899) (lf 508967238012370992) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 12886089792) (lf 55528894308389) (lf 55528894308389)) (lf 95509714816837451367415836) (lf 119311441764505)) (node (node (lf 1433745) (lf 69826371108926) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 119858847760436) (lf 128104984289417) (lf 128104984289417)) (lf 141300197728441) (lf 123710025195735)) (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446959) (lf 128657088397396) (lf 62126769446959) (lf 62126769446959)) (lf 118211393151171) (lf 66528037642343)) (node (node (lf 1319069) (lf 14630469637) (lf 1319069) (lf 1319069)) (lf 66524279136281) (lf 1695823) (lf 68727060930605))) (node (node (node (lf 565253) (lf 141303419314385) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 15704662122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971869) (lf 9150593986187843240088)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 13356277955) (lf 6510215200)) (node (node (lf 252215324504653832) (lf 3260743) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 7084346957107568115856) (lf 126458467762266) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147973) (lf 132506789404901)) (node (node (lf 10671579287) (lf 1089662) (lf 10671579287) (lf 10671579287)) (lf 106115288719513) (lf 14966972615) (lf 132507057823949))) (node (node (node (lf 79791760533807327459983364) (lf 136354878636214) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 117657945423896) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672799) (lf 14698586269)) (node (node (lf 46732801155093) (lf 3326221) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 59930162274341)) (node (node (lf 7969714099905612644488) (lf 3211631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442524836) (lf 136354743648356) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769480) (lf 136905372803241)) (node (node (lf 87045020344130017658339344) (lf 13422878792) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433594024) (lf 132505178595529) (lf 62129856929839))) (node (node (node (lf 1679505) (lf 1040443) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325284) (lf 117659019165736) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1581121) (lf 53332690034775)) (node (node (lf 7822230220957885309060) (lf 3277083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 116561655005256) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 60480119693382)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639143) (lf 16644030584) (lf 12416639143) (lf 12416639143)) (lf 1679437) (lf 130857723322538)) (node (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 14295802005) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 132507192107185) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 14228267092) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 136903762043033)) (node (node (lf 1695879) (lf 141304224686305) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 128654940913716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695665) (lf 123710025162911)) (node (node (lf 118208171532435) (lf 3309885) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 14228111444) (lf 62126769446953) (lf 62126769446953)) (lf 8486466154191170060422) (lf 66527500754985)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 5302214727) (lf 110016824881924623630434348))) (node (node (node (lf 1613957) (lf 9445818464107210014928) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 16644186232) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 51683154018330)) (node (node (lf 14295127719955) (lf 3227907) (lf 14295127719955) (lf 14295127719955)) (node (lf 129205167022243) (lf 136351656640566) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 123710025179297)) (node (node (lf 84122774184073) (lf 3342667) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 114912455614601) (lf 136905372803303)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 136901614297241) (lf 1712209) (lf 139104127590605))) (node (node (node (lf 7379382255801213173892) (lf 16712016089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 126454038577176) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 16980386005)) (node (node (lf 86321931657363) (lf 3260687) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 109964048269376) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 486445941139210276)) (node (node (lf 7969822190145161560200) (lf 3162491) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163456660) (lf 131956831289446) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175328519692063703115) (lf 9150666052579048063144)) (node (node (lf 106113677910169) (lf 14362402902) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405299277976) (lf 132506252353741) (lf 69826572574799))) (node (node (node (lf 1417373) (lf 13946306041454304903226) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 292768064666533936) (lf 53332690001999)) (node (node (lf 30238650343447) (lf 3277089) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 125357748158536) (lf 12819243183) (lf 12819243183)) (lf 56630151012419) (lf 16040927463)) (node (node (lf 981886983952629915) (lf 12214255621) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282290327) (lf 7315529805) (lf 1941613)) (node (node (lf 11208532131) (lf 1106046) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 6308945990) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 141303419363537) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 119311307448473)) (node (node (lf 927837191354318982) (lf 141303956250817) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 25841543503907) (lf 12080627764) (lf 25841543503907) (lf 25841543503907)) (lf 9445602264933595545760) (lf 1008928926440472734)) (node (node (lf 7896026205551489900678) (lf 3350935) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 40136939708425) (lf 62129454227497)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 7449862223) (lf 132507057873101))) (node (node (node (lf 581639) (lf 9445818464106941382832) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 1187966) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956091) (lf 122610245001371)) (node (node (lf 84672462880915) (lf 3211529) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 17248821465)) (node (node (lf 101715094462601) (lf 3162463) (lf 101715094462601) (lf 101715094462601)) (node (lf 32989107363876) (lf 128657893703776) (lf 32989107363876) (lf 32989107363876)) (lf 114912455598217) (lf 128108608430249)) (node (node (lf 53328528793629) (lf 12080701492) (lf 53328528793629) (lf 53328528793629)) (lf 101716973658265) (lf 53331750395977) (lf 8855504637150434525356))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 8486322024707362447494) (lf 138548666662936) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372703) (lf 16980287693)) (node (node (lf 117110136283283) (lf 3195157) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 123158187999296) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 10404369013426501156891) (lf 3342715) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638307581975) (lf 131957099724906) (lf 34638307581975) (lf 34638307581975)) (lf 129207314784459) (lf 1925227)) (node (node (lf 123705863938201) (lf 15301927012) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 8855446076609772716176) (lf 61030076833839))) (node (node (node (lf 253969) (lf 17249050861) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 138549740404776) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 69825498701855)) (node (node (lf 47830836371475) (lf 3309861) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 4093878293) (lf 12885426181) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 1679563) (lf 62129722712109)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 51682885550102) (lf 1080995317645164718)))) (node (node (node (node (lf 1089541) (lf 132507057856689) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 15302008932) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 136904298930329)) (node (node (lf 401425) (lf 1157563659344281792) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 116560447045686) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 6510329936)) (node (node (lf 13745439023113) (lf 3342661) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 138552827412566) (lf 106114751766697) (lf 106114751766697)) (lf 468414498119122952) (lf 66528037642313)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 16040730831) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 2039991) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 16980386011)) (node (node (lf 46731190509587) (lf 3195149) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 123157785346106) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 101715094446217) (lf 3178861) (lf 101715094446217) (lf 101715094446217)) (node (lf 270246767524872212) (lf 15033417824) (lf 270246767524872212) (lf 270246767524872212)) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 35736342732825) (lf 12483354682) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184553) (lf 101553310987325458780586000) (lf 1957999))) (node (node (node (lf 630829) (lf 1024091) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299327646) (lf 1135030266031145116)) (node (node (lf 117110136348821) (lf 3211543) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (lf 8412670172896167501956) (lf 127558718357668)) (node (node (lf 120407060603027) (lf 1187845) (lf 120407060603027) (lf 120407060603027)) (node (lf 279253966913847318) (lf 136355548954736) (lf 279253966913847318) (lf 279253966913847318)) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 8264866511433774596240) (lf 15704580202) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 5704810516) (lf 110621361578709332567638062))) (node (node (node (lf 647199) (lf 8523735135) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 105565196386356) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 84023517438318590189256710) (lf 3309863) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007083520195) (lf 62129454243941)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 35737953558553) (lf 15906513101) (lf 68727060930661)) (node (node (lf 55528357404707) (lf 12215001142) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810925) (lf 14430036119) (lf 62129856946225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 508966138500743216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 13422362641) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 123709622509769)) (node (node (lf 1695889) (lf 141304224751857) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 123157382692916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3244337) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416605737) (lf 131955623329876) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 62129454243913)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 5436465223) (lf 68726792429645))) (node (node (node (lf 1122437) (lf 141303419314353) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7084401006900703232156) (lf 9150562459341049888920)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 126456051843126) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 15101321425)) (node (node (lf 252219172996694024) (lf 3342663) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 8855234388183685070992) (lf 128657491050586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 110514274869385) (lf 136904835916005)) (node (node (lf 12819095707) (lf 1187847) (lf 12819095707) (lf 12819095707)) (lf 136902151184567) (lf 16040714439) (lf 132507057823917))) (node (node (node (lf 79791760605864921497911300) (lf 2039929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 119856968712216) (lf 127004935774371) (lf 127004935774371)) (lf 96111964126363120197550110) (lf 16980336845)) (node (node (lf 46732801187861) (lf 3162383) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (lf 117111478853827) (lf 59380608049220)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442524820) (lf 138553766936676) (lf 103366442524820) (lf 103366442524820)) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 87046200935750735069642768) (lf 14227767303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405433594008) (lf 132506252353743) (lf 69826572574823))) (node (node (node (lf 1286277) (lf 876635) (lf 1286277) (lf 1286277)) (node (lf 3837174991453258285064) (lf 119858042454056) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356260897) (lf 53332690034767)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 117661166649416) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 60480119693350)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 16912466044) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 16912449543) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 118761551593620) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 141303419363561) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 14362001425) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 136904298930389)) (node (node (lf 1433759) (lf 141304224686273) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 131953475846196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197630113) (lf 122610245099727)) (node (node (lf 6715326495144419672198) (lf 3211583) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 119861129461846) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489772093574) (lf 57731273269289)) (node (node (lf 2214846487) (lf 15435874309) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 6375989323) (lf 110016824868412175078228012))) (node (node (node (lf 73735) (lf 9445818464107210014896) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244535) (lf 14967070923)) (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 138550679928886) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 3178833) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538930286629) (lf 14630764634) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906183) (lf 132506789404873)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 53331750412365) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 16712016057) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875298467) (lf 128653061865496) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 15101239453)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 116561118134336) (lf 15906250925) (lf 15906250925)) (lf 117111747322053) (lf 130307766132933)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (lf 113813212455107) (lf 8855486620552901755048)) (node (node (lf 123705863954585) (lf 14630838362) (lf 123705863954585) (lf 123705863954585)) (lf 1531963) (lf 132506252353737) (lf 69826572574767))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 292768064666533920) (lf 69825498701911)) (node (node (lf 47830836387863) (lf 3178789) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 126457259802696) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 15638257863)) (node (node (lf 1286173) (lf 12214902838) (lf 1286173) (lf 1286173)) (lf 855785096552431766) (lf 7315497029) (lf 62129722712165)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 6308945942) (lf 1080995317913796814)))) (node (node (node (node (lf 1597587) (lf 132507191877809) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 15033171985) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 136903762026649)) (node (node (lf 1187857) (lf 141303956119745) (lf 1187857) (lf 1187857)) (node (lf 32438747488291) (lf 102266795671606) (lf 32438747488291) (lf 32438747488291)) (lf 9445602264933595480224) (lf 1004422578034032798)) (node (node (lf 7896026205551422750854) (lf 3178821) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783081) (lf 128657222615126) (lf 106114751783081) (lf 106114751783081)) (lf 44535120437257) (lf 66527500738633)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 66524816023577) (lf 14027448523) (lf 132507057873069))) (node (node (node (lf 1122439) (lf 9445818463007429755056) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 92369177608216) (lf 30239724199971) (lf 30239724199971)) (lf 35738356211759) (lf 122060489179290)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 17248821457)) (node (node (lf 88520954912905) (lf 3277151) (lf 88520954912905) (lf 88520954912905)) (node (lf 32989107363860) (lf 131956428636256) (lf 32989107363860) (lf 32989107363860)) (lf 128107668906181) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 12214255623) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 62127843418185) (lf 9298240007368015970476))) (node (node (node (lf 368645) (lf 1153058409375531192) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 10201579544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 16980287645)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 125357211287616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7822338331541218279556) (lf 129757943210180)) (node (node (lf 102815008792731) (lf 1105925) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088619008038) (lf 136355146301546) (lf 34088619008038) (lf 34088619008038)) (lf 120410416439491) (lf 61030211084363)) (node (node (lf 123708011454621) (lf 15435874311) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 385041) (lf 17249050813) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 11275321384) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744829) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3162407) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 15503777959)) (node (node (lf 270233571774644244) (lf 12885991488) (lf 270233571774644244) (lf 270233571774644244)) (lf 31339772813337) (lf 15906480331) (lf 68726792478821)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 14564384919) (lf 1076488969238724782)))) (node (node (node (node (lf 73733) (lf 141303419347153) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 15435874321) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 136903761928345)) (node (node (lf 663569) (lf 1157563659344150720) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 117659958689846) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 6510329888)) (node (node (lf 18143619768329) (lf 3162439) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 14362329174) (lf 132503030833321) (lf 132503030833321)) (lf 468418346611163144) (lf 66528037642281)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 13893198023) (lf 139104127639757))) (node (node (node (lf 1122313) (lf 1892567) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 105563317338136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 15101288605)) (node (node (lf 46732801122323) (lf 3244301) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 125356808634426) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 141302345375905)) (node (node (lf 119309428007061) (lf 3195245) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447589) (lf 126459138850916) (lf 103916265447589) (lf 103916265447589)) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 12885426183) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 101553901283135817486237712) (lf 62129856929895))) (node (node (node (lf 9887797121271134814212) (lf 1024059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299262110) (lf 1135026967093543068)) (node (node (lf 6641530511650192507012) (lf 3227927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 129757741613220)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088551759894) (lf 138554572243056) (lf 34088551759894) (lf 34088551759894)) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 8265006124671624773776) (lf 16107044871) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103366643761306) (lf 5704810516) (lf 110621361574202983892762670))) (node (node (node (lf 647215) (lf 8523735103) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 109963242962996) (lf 128104447385737) (lf 128104447385737)) (lf 106115691323553) (lf 69825364418591)) (node (node (lf 87421443301523) (lf 3195179) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 66527500755045)) (node (node (lf 1286299) (lf 14228168788) (lf 1286299) (lf 1286299)) (lf 66524816023607) (lf 1679557) (lf 62129722662989)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 999917878962077846) (lf 62129722499121))))) (node (node (node (node (node (lf 1204357) (lf 132507192107241) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 13422960712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 123709622509721)) (node (node (lf 1302663) (lf 141304224751841) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 123710025195679)) (node (node (lf 118209782161559) (lf 3309873) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (lf 127008023044291) (lf 62129454243881)) (node (node (lf 1286293) (lf 15033475168) (lf 1286293) (lf 1286293)) (lf 35737953542169) (lf 6376005711) (lf 68726792429613))) (node (node (node (lf 1220741) (lf 132506789224625) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 16107315312) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 9150593986187708924056)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 128655075131446) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 15101321377)) (node (node (lf 252219172996677640) (lf 3162443) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 8855301943827497320592) (lf 131956025983066) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013063) (lf 128108608659657)) (node (node (lf 14966579355) (lf 1105937) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 16040845519) (lf 139104396091597))) (node (node (node (lf 110512261243017) (lf 17249018089) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 123155503644696) (lf 100617059377319) (lf 100617059377319)) (lf 96114251527134608856825886) (lf 16980336797)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 59380608049188)) (node (node (lf 7969822186296669536392) (lf 3342703) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167217803412) (lf 15301853284) (lf 101167217803412) (lf 101167217803412)) (lf 12175256455500821782594) (lf 136904835670185)) (node (node (lf 87046201075363972919820304) (lf 14228185172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9150418326558640242840) (lf 123709085556937) (lf 62129856897103))) (node (node (node (lf 1417349) (lf 876603) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325256) (lf 123156577386536) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356162593) (lf 69825498701915)) (node (node (lf 30238247673875) (lf 3211553) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 57181517430822)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819292327) (lf 7315497035) (lf 129758144315562)) (node (node (lf 2886000675) (lf 16912539772) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 1761367) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 132507192074449) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 14362484822) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 123709622493337)) (node (node (lf 1695903) (lf 141304224555201) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 122610245099679)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 123159664394326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489704943750) (lf 66528037642341)) (node (node (lf 4228128799) (lf 15436128358) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 6375989319) (lf 132507057873125))) (node (node (node (lf 188423) (lf 8892402629997261095088) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244527) (lf 14967070875)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 12214845494) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 141302345490593)) (node (node (lf 88520954929289) (lf 3211601) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638464533) (lf 125359358771296) (lf 31339638464533) (lf 31339638464533)) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 8191210140627843104918) (lf 11275395112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703129) (lf 53331750412361) (lf 9298240007368016167116))) (node (node (node (lf 237585) (lf 16711884985) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405471) (lf 16980385997)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 117660629778496) (lf 12684992677) (lf 12684992677)) (lf 125907840344261) (lf 130307766132901)) (node (node (lf 17044376608787) (lf 3219847) (lf 17044376608787) (lf 17044376608787)) (node (lf 34638441930791) (lf 138553901154406) (lf 34638441930791) (lf 34638441930791)) (lf 129206509478091) (lf 9150634525732254580904)) (node (node (lf 123708011454623) (lf 15033491552) (lf 123708011454623) (lf 123708011454623)) (lf 4228358203) (lf 8265082710607389065360) (lf 69826438324327))) (node (node (node (lf 1679533) (lf 8389500989) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 292768064398032928) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3195173) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 128656283091016) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 14027432139) (lf 68727060930667)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 5839044630) (lf 1080995317913796782)))) (node (node (node (node (lf 1597603) (lf 141303419347177) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 15033573472) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 136904298930377)) (node (node (lf 139273) (lf 141303419248833) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 105565330604086) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 1843297)) (node (node (lf 1253401) (lf 3227973) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 131955757547606) (lf 132503030849705) (lf 132503030849705)) (lf 468418346611163204) (lf 66527500738601)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 14027448519) (lf 139104127639781))) (node (node (node (lf 1237127) (lf 2040039) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211743) (lf 15101288661)) (node (node (lf 29138736029715) (lf 3260681) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 15101206689)) (node (node (lf 101715631349909) (lf 3318163) (lf 101715631349909) (lf 101715631349909)) (node (lf 30789882642452) (lf 136354475212896) (lf 30789882642452) (lf 30789882642452)) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 53328528793625) (lf 12214919222) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 62128917192781) (lf 9298226494919463764140))) (node (node (node (lf 368669) (lf 1040509) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 1135030266031145164)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 120407194837147) (lf 1089543) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088619008022) (lf 138554169589866) (lf 34088619008022) (lf 34088619008022)) (lf 129206509461699) (lf 495455339819909162)) (node (node (lf 123708011454617) (lf 15436144742) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637226) (lf 696388) (lf 69826438291503))) (node (node (node (lf 647185) (lf 16980484285) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 100067638165556) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 69825364451415)) (node (node (lf 47832447049751) (lf 3211559) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 13422805064) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 13422362629) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 14027432133) (lf 59930565189709)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311917) (lf 14967038151) (lf 1974385)))) (node (node (node (node (lf 172037) (lf 141303419347121) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 15436226662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472861) (lf 9150593986187843240136)) (node (node (lf 1187977) (lf 1157563658807279808) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 119858981978166) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 53332622835744)) (node (node (lf 18143619751945) (lf 3211591) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 123159932829786) (lf 132504104607917) (lf 132504104607917)) (lf 468418346611146760) (lf 62129453998121)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 14966972619) (lf 139104127639725))) (node (node (node (lf 40134926082057) (lf 1892535) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 14698586317)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 126456320278586) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 9445746397715736690848)) (node (node (lf 101715631349897) (lf 3309933) (lf 101715631349897) (lf 101715631349897)) (node (lf 103915996881045) (lf 128658162139236) (lf 103915996881045) (lf 103915996881045)) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 53330676293661) (lf 12886007872) (lf 53330676293661) (lf 53330676293661)) (lf 136901614182553) (lf 114912858317001) (lf 69826572574827))) (node (node (node (lf 1286289) (lf 1040491) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 109962437656616) (lf 57727649128487) (lf 57727649128487)) (lf 864796144030826654) (lf 1135030265628426396)) (node (node (lf 7822122132367603810436) (lf 3277079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 138551351017536) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 1892455)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 16107159664) (lf 105015777091735) (lf 105015777091735)) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 8265006124671624741008) (lf 16107233392) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466155389082) (lf 14564368581) (lf 132507192090855))) (node (node (node (lf 9961593105864873607174) (lf 8523604031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 116560312827956) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744817) (lf 105784551419033653416149022)) (node (node (lf 100615582834835) (lf 3309867) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 125358553464916) (lf 35737416622121) (lf 35737416622121)) (lf 127007486189767) (lf 57731273498697)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 15906480325) (lf 62129722662957)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 508967238281003088))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280a696c2030d91337e05180a1110610ac4318cde9a57028c052879110621eec4418439193d34a66948791101a1d82694c791014a028c69387bb106a21d4682c88310c610ac6824d27814a028c4198873105d34866898d0b142e327c5198a0b0cc2348468d4d258ed61b12691c501143d348668e85e7134a02542eb869b0b6220f450f87c50e06220c37286e305c2110c24e84f117cb2f9403f4d1f81860cda68ec5b90d35346e41c8a2a9a33080c1994d178f221fd268ac10707460522689cd0b0d06344650988611465343e05180a106de0df45ef8a029a1b342c031805f0cbe1a0c32e4d0b810a020451986930d2a342631d8d0790ae28ba682c3d913fd340e26e85ea9a0308cc4f94cff83821a7267ec233197d33ee26e853c99f319842f64cf781de17b267ac30b100133ce3dd86e299e31db43634cef8e2a2f62676c4ab0bb533ae5198ce990be288a66accd513f5339e2af863499cb1f3c3714ce38b722012670c42b087e337e24a840b13fd33763e786e499b70e6424c4cd989721b1266bc25b0245335641f8a1e99a710b41ab4cd18d86175a667c2330dcd333605a85da8eef1ddc665c4bd0d89332641b8a1e998f02d41a34cc5907627ea661c0ef024933066518a0a997f10e41aa4cbd8eda32ee38786c4997320fc4fd48a7837602fc0904199929e229a0a7c1bf01ea053c3378437033132de0df88c7918e01fa65ac66d146532ce26e85ee996303bc2f74caf85760ad42384cad81de0d62655c5b90ffd32a621b80f706ad329e0dc843708dd32964f78ca38186176a650c3e308d9327e42089fa993b089c3724c9b871232661f18332992f2f144fd48b99172017264ac0c30bb12e5e38a8c8e914b22945cb4c9389ce17aa648c0c30669323e25d86c4924f25344934c8d894a15c426c4c8b911a32243298bf8991321e432a8c18984b172c6124c878742092c1464bf9883e2fe2642c57b0aee1b52641c64f180e21e43288bf8990315cc2ae4c7f8b0201c432887b698fb15f426a4c7b8afa136263ccb110df62c4a63bcc7118eb1eb45d64c7398e21ea45d64c7190f210745d6471998e22bb438c8a6a98e31bfc3808a5e98df06740d4849498db16842ca883298d70ee40eb814898d3186435f4c6788360d12632c1831831318e190849098c320d462fc2ed10553176120828a98b7198c34e4c59844e0d5262bc2cf00e131563238b8698a71f144414c5187ae0a3c14681ed05de0952627cbf712cd31361678346989701fc222890f919625144874c49844e1ba2623c7a9084221e261dc423084230ea622c7031887139c3714c418046007c4d0885710c226744c185db0c8225ea61fc21b0e721e3c36b4c3d8bc60d22600c3ad180130ee3d38070926725344994c39880a0d0a61bcbef1311233e49c88af80fe22bc4674c3582ca18d2619c44b092530c62dc86610d4130be3d18070985b19c44414c2b88360d0a614c4d10da9309e3d38834984b1e8c41a4c2388960f6260cc7a7183130863e286e2983f139c3734c1d85ea024a60dc4dd0dc530663d48070982f0f841ec48e1929a238260ac3e108d9304e0d6845e982315342544c0f8642125a606c41107b1302e34685590c69302620583d8980f1eb40384c058046007c2ed4c038dfa2fba600c32109312ffe20d8bfd875a0d0a5fdc55b0c692fe620e807097ef008400f833697eb0eb410d828697e7086c1a14bf1898e00625f7c02300421b225f6c4e50dc523e64a488f897d713442a24be98f2e21e25f3c4ef0bd6164c3714be591922f8e4a4892097c319d427785ea97bf106c24c43ef87de0cca5eec373066d2f6e2be807097b312ec3644bd78f021e0c02e4bd58db61b5c2bf87a500e12f3e2d28bce97a70aac3b44bd183e60d225e7c2f901252f362ad82ab003115d62ba82c700e12f2e3de8b30979308cc3724bc785360f6a5cecb9d1666217c59d4bc581ee03d45e1c23904762dfe5bf800497830f5431a4bbf816a17625dec1f30db92eee05a83369773215c59d4bb783120f625dac0ef06ad2ece25d85d6976308cc1aa4baf8b021d825cecb9d05462e8c50b89871676215c59c8bad8c8a191c0384ba58dba1b5439e821e972300141028b90973b2cec5d28a17130e215c59c8bad07ba215c59c841517392eb63b38b87082a0f725d2ca17130e2e940bd8b3b10ae2e7459c8b870ecd2e9e3b1876905a615d40384ba5942e261c5d3816502b22c7c1eb885b174a2ce45c38762974f261c4e78a1707ae06945d287630ed215d45d38019175205742ac807101260b445d5c2f503e12ea60be8168974f156c5d14ba5834a285c4e7898705f2024c2d08b3b0ece215c4308b39163e05745c34ba3963e2e864308b3a973f089c0f981f0973b285c4c3885710c22ce458f84130aa601c2463c8c717370174454c8a911752e663de86e4972f228c0024b958ab61d9a5c9c00517230174451894d11712e3e38786c697172e2c4624b8d89ba12a25c5c94d12592e2616383d6970f1e7c3ce8070970b10141ec4b8389ee2e062aa84a896ff01fc453894f118d2df6463807e96f712943b04b79874e05225bbc0d90bc92dd6544870315192dce1c48a9696e32a5c5b7c39314b12db6580870316092dae5b48a97071229da5b4c37706fa29ea5b3cb6716862d3437d8b5a96cf2d9c59e870316812d9e37e870f1695) (q (ReplayFast.packedGroup 6 0x2bf46ebc88f1b5537562558dd38b5614f26e8c80103e60bf41424dcf880a10240704dcd8aae12a26e5c8970b9a20ca6e4c66d0bd936e6505897d0cda36e457e8dc783aa225c2e68dc58f6220d26e1c4c70a8137061d08dbc979b058c08483df179a18d26dfca7f1b7b086c61c4dbb82b20f626dcca0b12fa19b433b8afd15f6225c2498409080e18e40384db79602282c4be86f916da1bf4385870915fe29845718321091e102420387b11b6b01c46d9c4cf0da936c637285ed044e03941b64daf892e36b64468dab90ae2c226d4c3df07ae05ec5d34da7880a123a6d2c07f187622c2617c76b10091ec63d28c2e8f5f1ebc03787b09b470c3403f8c3b120136862788d9f920224764a6891c9b3b1f14372445b80da01ac3d9445988b6023422c45f189ce17c26cdc6550ca601c26ccc64f0ca201c26cbc66719fd365633586a11b2716142f54d9180da01bc2124d8f8dfa1b9a6c6c3470686061406f4d758af6173a68bc42d06a9341610786d6983b00e460e4cb5804e00ac2f24c3b929a2312490c4a50abd23a64c58c3b150d1bb651982939a0e286c1498cc51a2218ec50f8bdf0c82282c2f380a5013e175c47484ab0976188c503853d0dda1512474cbdf1a221904505863b142e175c25584bd097612d42ec8cb5016a281c08b8a1f134a0294050809f012a256c2f585ed0d361a7426e80e5015216140c6816f0a7e0504279873306de247c49089f3129e252445d88d311d2017406381c319c307fc64bc3f106650a4e5ef8d110c82282c2f38cc50c76285c5158a1b134a02544ad86fd1a0a188c08b82930bae12d42ec86e317ce1b9c2f785eb05c62f14054866f114701fc07c88cb128a237a149cbdf09ba34443208cc50bce18ec50b8d050c3e188c50d8a0b014a027c6708a030bae12ac25e853f0bb228cc05a8a2b143613b427781170dfa1b7c4d280a1013e02544ad866d0bda1a6c34e80e5015206e40df81410526289c3a587c5074e325c37242938a22269404a895b0fee1d142de89f3125a24bc4a6894f1146231445d88d3000a01fc02e80c7045a07f414981e899c334443208cc517be179c31d8a2b142e341430f86230dbe282c05280a1013e28cc33685d70bda12ac072853f0bb202d40a083a3077227ec670874a9a0b282c519866d0bd6354c69f4cdf8df612ec28b4cc5906e34cc68b8ceb0106021451987f3198a21d44398837143e345c51387c51a2234cc31d8a1717be19b468286310ec1331641b8a1f1a2e289c51987c51a2234cc31d8a1717be19b466f8bdf106e287c6998d111466345c31d8a170cda289c3e28cc51105345e6888d33110a2f7c31d8a17106e287c5198d170cda1d046ba4d8b844e1b9a6c4c30b1009361e25586c49a7f029404f84dd09ce34fa6c2c6fb0d8935ae3088d6a9a3719b468e4bdf941e2f7c68d4bdd84062f72691c7011a592f7e5ef8d329a1f10ac69e4d018f9e2f225efca0f146634045138d110106020431d8641142e282c41e8841143e27ec5ef8ce11406117c21c885f14461e44687887506ae344469187bb0ec218c41ec8d8390c627fa691c9a5012a257c4d4895b1106218c33986710bb20d544ff80a907b20f5c5e181650556126c00c4d0f9466338450184391a2218ec50b86411416287c4d2809512b6343a670ca331a2218ec50b86411416287c4d2809512b622346708d0f9a2e349c68786f9110619cc33886e30dca17642eb849d01522f0a5efc0a301420dbc1be8377140627dc4468bde9a1f0d5c1bb8d0e9a03344468086411a65340668087f71a222694050809f012a020c4ad8085141634cc31d8a17108227ec41e85f5143e1fcc51987030f8a217c5118d23110619cc33886e30dca175c2ec849d016a2f0c05480b906ae27bc1b781409a473444215843f087227fc5018ce1081621cc6914d818f761d8a6bec3b9091d34066808d329a471d8431883d89a03348c6858a331a0217f426e883d1842287a680c84101ca28cc68886411416028c05089fb107a287c6c08357085610fc21c89ff1406102c2478d7d077234041ac4d818142027c1b7838313de35fe5df814a9afb02044d4810d1af702c41ec4d798f7a288a6bbc1c10d45348e38d8d23140d35d66498a069ae7029404f89a9010a150c2a284c50a1d349e05280a30f761f3c41887911445345e05280a3010602146938d171069338605180a119c1331621c8cc49ae31bec6104d6f846635b601f82649ad71cec5f54d23814a027c37c87031a46150a6b4c6630bd52fae052809f17d5359e3338d1c9acb1c146214d638b72145a6b0c84710f1357e41b87f29abb19dc2f54d5b8e4e30a26acc6631a39355e3d080a50146221439a88349aab086c39486da9aa712ac2eb4d51814602841d88bde9a9f0f8443c4d4d8e521b52687cd0f13ed2326464807e9a9703bc6a4c4e70bdd351e39186d49a8b03940a04d4381ca17b26a0c6630bd9339e00a816519cd34fe29e8a069a7b03941ab4d3b8ef61b1269cc76b0dad34de4f98c87143d34d611983589a17342c699ca2f1a63215c5194d0b9a16021404086410c961a42697c7bd0dc534ae3b5887899e713746794d13816a344a694c0d3069134861e483469a2712ac2f24d0d84061b1a685cd0d1a161984031805f1466344c32c862d0c5e34845138ceb0f2202940518d2910621eec6958cdf99be) (ReplayFast.packedGroup 6 0x282c4be8dc10f761ef45818da90d8e0aac0f982550515385614185e7179a37d42f887331085384e3b5877b1c232c24707c40b10f135ee5e68df5160e011c2f88a9b0506118c1e68a09138a12441f0840514fe0ddc6bd4df58e8e370e30e88549b7307cc6dc4d7b866607cc14782850e661d141138b01160a0d646ce835501ee37d25e6c5f115360a0c4be8d7b179a123424383d91b8636f47058ddf148203bc5858de51c1b223c6fb4d399a722002705c0af02f203826e1cbcd090e0f5c1908b05091a0c6c17e85f115360a0c7038b070bce35ec2318a09138a25f457f8dc3068a29fc1bb8ddf148203bc1ab835905c2089c585884308861ccc6fd828b007a37a409180bf1bca1a5c44781c7161223943bd894d100223143e5807e9bf707b41124ddf808e05026e1cbcd090e0f5c1ec831b062a17c41418e070bce271c505897d015e05e40708071187208341578dc30986154425484fb10852f362f88a9b0506381c5e68a4101de2c2c6fd8b0b14161fdc6eb8c51081622625e6c2831c0e35ec5e68afd161619b46ef8afd0fee2264205848f1c1306c434e4e07911237da702c1ef07ad370e6e180189c07011c30e81489c0337841474dff81de29026f4c03d008e29040778383024935ee14185e70be2271c6f48b0b138e17c414185e71b56102c2478d7b033a04526fec2c307ad37ee58288971bc937a62438d7b1bd204526f2cdc915f90a0e57c82831bc720f45804bbb844e0d62141caf917760a0c6f18de49be708e43724de3941625f46f1831b161637746fb4de38e7e36f453f85f1153620e458383771be6378a6fcc4cf0db1378e5058de31bef36ac5854df58dca111e3e387c900fe243c2234df38c12011c0a38149016a123419b81f3051d0a0e1418de5961637946f8cb05064237be2488ded881636aa6f2c7c510ae2c24205849105fa34ac40049059b6a0f62141c90517762be46db8283161637946ef4b8b8b7a2e2c03f4de595fe282c4be87c51b3a089c6f282fd063620043bd8ddd1611379657f8a0b050e07cc363877b1612378e205888f18a10a0e505897d0e8a2c1458587c51842137414186051132102c628831b1bbb2eb46e34ddb85560f5a6e3c86115f50a0e5858745160a2bfc4e38a0b12fa215c584840b111e31441ec82fd062a0a0c40088030ed61db42d58b030a7a32342fe81a70ec2169c0494c5187b236d4247490595fe2eec57c897d0c12011c0a481cb120a37745848dc71bc524163048047029217c436f89c7091a1224482874518a124163048047029212342f88a9b08c628244bd8b0516161f1428882571b821df43bf8d9d1842089c11d84dd050a07cc36484ab093a12fc29e89170b56252440189050619370e05783d8977717c454d8af9138e282c4be80e51bb636f453f8b0b10722c1c5dd837706b2089c6e18de49bd70f846f0c1f30665370e39f81050c12011c080828d05160c541078093003213f46e14bbb8e7e17c454d8dbd14fe03945dd8a4106ea0d641138de1138e35ec0868de983460f625ddcdbd14fe1cfc304804710722c1c1bb8359044e0a34145848d03e62eec0a54de7898e1b526f0c3e1090e37826f2cdab0816124c6bd819d0219378e58283210e8a1244147828d080a101c0f582249bbb011c30489c7141625f4205849109260c5418d81d1012601c427e85bf0a7a130c63d4ddb9bb637726f0c33303e60a1a6eecb0b1b56102c2f88d7b138e04340d18dd307b5376e57f8af9138e25f430480470202376c58283210e8a0a3c14681f303d6006427c854109561b226edcaf90202011c0828aff1616282c4be8dc71612102c1eb83d91bb61db4581817d05462eb40b44ddb8f8a37026e9ca0b12fa217c4308b0315f6373e1518bac9b8f2c2c3e2877b1b831b1c40086e503e60bf46dcc227050936de41c8af89b6313746e945f1941625f41d0883f108220ec5808af9160e2c2c2f886f916da1bf43848db706422bfc5718db91b62371c6e04dc58b9a07546e24dc18362282c4be8afd0d4216ac6da83d9081212246e24db5833605dc0ed4db18642011c0e8828f0f6208646da4c9d993a0db26d7c1cf02c606ba5e6c04703ae18640a445f1874217c41b6822710822be441f8b01179a307c5714bcd907e2c041d085f106da089c585884115f2282c4be8d9d0dca2c143dd87cf06421d146e58b0315fa36a433682a31b5e06c435085ab106620bc244879307b205dc03845f1874220ec583883f160203941b585f10df22db437e87091b6e0c8457f8ae303620a346e08047007a29fc520838f024917c61b583a1141625f46ed85f1179a2c141908739092e1244146819d0302101c0978071184a076a2f8cddb06d603941d08b0b10822be441f8b01138e282c4be8bcd160a0c8424b8491033a0604202840700e236c457185f10cda19dc57e863915f536c63a2828d050e011c1128013021d2f3641f8b0107422c2c4208af90f8a2f346e78c4315c52f363e28af9138e25f46d886610cee2bec6ee81a3179a30245818859161137764e3810f1bba02c46048b089b9f376c1d08b0b10822be441f8b0112fa03fc0238db10cda2bf40eb86190926373c0a54ddb9616376c6efcdad160937764e38a0b1bba21645814ddd821e02c41ef8635055215640494bf1841e2fc26edcb0b107e2c043e283a110822be46d8866d1bb3))) (q (ReplayFast.packedGroup 6 0x20b41dd87b108121242482c9051b7f102c6fb4905979a071c37c89c7141625f44828321062a0c6c5828c5107b20f5c41b8b070e1e2bfc71182af048a083c37b86db09fe133c6c3c09302aa01c2628c1c70df2282c5b68b07077637d442a86171b0d24165e681c70df2282c4be8491092a0eec1dc8b07120a372c0ea8b050e1e2bfc7188e3300e12f360e38c5106422c146df8bcd15c61c6c6f84bf1899e1ed25e6cdd3160e31441908b05038e1c3c57f8dbf12fa271c37c848706360c5450583d907ae37b44478e29055e2fc41078bcc9bdb2c2c4e38a0b12fa22647128e189ba720dc6dfcc5106422c2c0e38b6d1c5a2c1a6ddc6d50dae131c1078dbb003131460e38e07160e3144571871b1c2936b61b783771b7d31465858ded161636b47038b0718a238bc0e38b050e1e2bfc4be89c70df2282c1ec8def111e374c7188bf11c67133c2c086d497e301c43da81590daa2fc436b4e3187ae0b1c7154dd387ae0f6415582a90546374c37b826d1c021b6c03884c702b200626f7cb05161637bc70c4c519c0e2c1c0e38b050e1e2bfc2478e2f0d723142715c2190dad31460e386f907ae282c6f78c511c56011c1248245051e08641574e2f9616381c58381c71b5a2db2716c8891b55388e6d482ab06360c546e983d91c461bdc3cc827100e205dc2494e2b851a011c6284e299c461e6403883d907ae0564155875d0032374c713c4c7095138963cb8e2387ae1b5c155826b0dee374e27f84fb1ba538063cc87610ae21b526f8c837160d37be3fb81c7141625f441b8b0711321c3c57f879707ae1d842b982a300e231960be83d88907069c1ec41c7838e2c141908483141625f469c8b090816125445dcc6510f10a0e3c9879500e1071e0e38ae31bde0ee41d68a7f0be22a6c1b78b0b0906095c505897d0506215c584840b11762bf442f8b030ca237a65c388789bc70a8c1eb428396160a0c5838def077229042f88a9b1bd2378a6f7cdf115fa2c2c505897d1bde0c6c42b8e229bdf2c2c2418dee9bc7378c57c4df19616120c7008df0987730ec03f4e01838e2b8c58584830b72380440182fd1bdd38060e38ae30b721a5c5858483141625f43dd87bf1606380417e831b100a1dac3b088571612102c24981830ae62eb432c4e019c02125a708c491077224125ebc2c7055d22ee5208463141225ec2dc87ff10061dac15c8da1061a240c4a788bb1c22386c5eb4e239b322c22710c57d0db9387e2d586a09c3b154c3b04483890638565828de5911a37da6ebc6e106a936e617282e306a9120e2f88a9b1c2a0ee45208b0b09062be46eb80ef1bc9122e3368cf689072c2c14181c715c63854241848b1bae36e270dc0bf07fa0cd26dcc7f7141625f457e88990b72378c43087ff15f61dac6dc8aff175a086416a82a31c33217c5814e159616375c70a4e179bc21b6270acb0b038e2b8c70a8af91a362bf270acb0b038e2b8c69c8b090816223c57e85b91bc638526e9cdd30125385640182fd091e38060d886a29bc71f146f14dd39ba60f62460c05d126e23026f4c0ef0706385a6e9c15f003134e642b8b0a92331aec41a457b905a15ec4194283961625f450583bb1c0e0a0c6d548c581de0dd41ac4283881621e42488493059a16040c18070838f0a0c1dc8a41075a29fc2f88a9b04ae118c288836f161624640778357138a25ec5048441088617b4336867b00fe232c4628945129a23ac45880450246049405f81c692332be46f18af905060ee46e98b0b12322c141908745141625f46f689050b9a20d47008daa923337a412b85f11536144414183b9075a29fc6e98b0b141637b448c8aff0e7e34e424a8e15120934e617e82771a713856505897d03aa384e6418daa923330846ce8e1304761b1424e89189c03102c60c8deb83aa12526f4cdd31616378c3dd87cf0f8a2c0c58283210e8a20b43c88daa921f243c03f419983320012482c905092924662318a0912f6384c36386c5040a20043ff830d0ad2241c25f89371231374e141848307ae2c2c6e98daa91530c3402e88a91205370602e84bf117a245e4a489169af7367411d8d7b184136e64308afb141625f43b68b031b9e0f5a6d0c2db05b20d526bdc6c70d8a20043ff8205093a0c342d88da0850717c454d8a0b12fa35ec39f8dbd14fe36e452083751bd60c6c14183e108120ccc03881f3179b133c36d42838be22a6c1418db9148203bc6bd8dbd14fe0dd45e6873f1bd60c6c6e08b0706b2089c18a8a0b12fa124c1ec83d7036205dc6f480710516133c10786d50f320aba6e0ca0b1b8137ae2f88a9b1af636f453f8db914820dd4141873f179a282c4be8491092e0f842048407036201c42678e011bd22c1c42a86170daa1b6c6da81db0f32083c1ef808d055d36e62f88a9b1af636f453f873f179a282c4be80471bea2c1c1bb8db9062a0c6c6f58071099e1b5436d879903e6083c157833307c20f5a6f5c40903a2124a6dcc4911bd60a3a6bdcbcd15fe0a0c2f88a9b1af629040778e15160e0e0c6dc8321160a384c17e88011616385e2f6888106ad36e62f88a9b0922125c1f08405036229fc6f483331b720d6270acd7b179a282c3a38dc190aa2c2c30b88571612102c6c3c905092535ee57f8bcd0be2011c6bd82fd06420c545828e131c2a370440285ab0d8e07cc14586f51b0e14fa6e0cb01138e) (q (ReplayFast.packedGroup 6 0x26fc00c49b7936e00624d9c9e7003126be4e780189357278c00c49a993d600624d3c9db003125564e1801892a726cc00c4951935600624a7c9d7003125364e98018929726bc00c4949937600624a2c9cd003124f64d48018926f269c00c408981120062043c087003100ee01d8018807300e400c4035806a0062489c9550031022e0458018806f00dc00c405d92260172002c913000901fe49b807e917f251445f48ad928a22b2491c945124522de4a288b69157252445548f1929223c246ec94911b923564a488d4916b252445a4929929e24f247ec94f125123d64a788fc91df253c47748d3929e234a435c94d10d523664a688f4919b253446c486b929621aa465c95310d5230e4a8886a80ff233403f48bf919601fa02ec8c300b922f645e805c915b22fc02e4005915a0012455c8ab0009111e3e284469be31bfc6474bc5805e2f125e1c031178522ee05088ba98e7223463948e98f4223a2453c387114d31163de8c449bdb0efc6fa4de58df636726eec3bf1c052fde3808d0c8b770ddc5fb40fb805e03ea187c09b061d070e04c81c2838b02640e240c9803e0322186c09b0619081e01082068413008410440f9805e03e211fc031047d08f6018823c89e300cc27844f5806613d2279c03309e5130601184c0897f008c25f4043813a16ea00ec01d0085010600e80408b7b02742de4045803a0112063c01f018d37661618dfa9b7f22247074dbd876230e26bdc0a31af536d61d68dbc9aa322246a84d75814a35d263ec02b18f931ee0158c7a8a1f00ec287450b8076142a286c03b0a19142601d8508809b00d402645d3814a174a2e7c0a50b9d174605285d081bb009c06e40df804e037a070c02701c10c9605183248647028c191432981460ca20ecc0a103b1077e05081de809300d402441e181420782025c0350095076e05081da979f00ec5e7410d806e0432087c037021d044e01b8112822300dc08842538072094a127c039049d045601b811489ab00ac26a40e3804e038a193c0a3064d077605081dc84ab00e412a42518072094226cc02b09b1135e01584d689b700ac26d422580520892110c0290441088e0148222843f00a410f4dad814236d26d1c0271c1524862b88920991b00ac6464d7b85820c9a62ac7990dad2fc60e0838708d924160c4865f00de10a20e3c1c71616282c4be890517e211ec69c8b0918e6371a5f8c9050642282c4be8d3916122db64468dec938b011c0a449059b7e2c1c0e3844b15362c2c4e38a0b089a113c049842b120a31541b783b908e6290469c8b0910f21dac4e2883d176a2be24e2cb050b0628244bd89c516022db45f887c515fe1b146108d9d11060d5c24e8de498ab24146df8b07038e2c2c4e38a0b089a113c0498d391612102c43c8d7b141625f462a4d7b8ed62c145808b6d0f8a36b2482cb0b1bb236fc0e38b0b138e282c226844f012625f434b8899120a315642f8b030fd231546e34905838e36fc34b8899160e2c142258a9b1616271c505844d089e024c2c1842b08c6095c50489c51602210c5b68da30f8a179c57f89051be229fc6bd885f0ed621846ee8b0315f60a8c703c5590ecd37c60e38b0b08f630e410b8ddc9bdf16fc29e4ddd941625f46ee4dbf9616282c4be83bb1b7e0c844498dab1bdb102c45d84989b7f2c2c6f68dbf15f937b658281c7161610ac41b8b010f8a20e457c866d110531562ac8c550ec137960ca80e7178536fe42b8dbe9ba71e4443c4dcf83a212626e2c82d0b3620d26dfcb0910c218ec57d4dad941625f4400885f05fa2c0c24c8183170d368e0e38b0b138e282c226844f17e2024a6c3c5590fd21d825f8ca0b12fa217c42b886116062c2457d87970ab2373c3b34bcd8ab216a2482c7c50dfa16e440187ff1b3a220c15c823b0be319cc6d141d586ea2ed20e3c1d515c617c45808905038e20dc5858b070e362c143ef8e188be3071c37c8a0b12fa1c1438486ff160a2c1c57f83210776224c2488409080e01c43d88c85106907566df85f1120a071c37c89c7141625f441b8b071b5a07541908315063609dc582870f15fe2f346cc8bf0979b25f450589c7038e1be448285f11b0e36b40ea8837160e0c84582870f15fe09dc18d8315179a2fc41ec87ab18ee05f432c41d59416071c2f88d87106e2c1c482897d092a374c582870f1b8a2bfc0ea8e131615374e3ef8dcb9c322c2a6e2cd87141638426d6ca0b0be2361c48289c70922124c18a8b0b1b5a073c04987e91c3136b62f88d870926124458581c7106e2c1c1908b050e1e2bfc6d58a0b12fa21e463b87ab030619626c3cdbf1bca38346d64bf1979a2fc43cd875b0f321fa46c383da9b5b36b458381c7160a1c3c57f86f9138e282c4be8b0b11322f343cb8e1897e32f345f886da9b5b20dc2f84c51808e052a2f8cdbf0be22c040e386f9141625f46288b0716da1bf41908aff092a37147084c51877612441908c508be317c454d8b01120a071c37c8a0b12fa381c5838b6d0dfa202457f8dad1b960f842028409080e29fc03884cf1c2d372e58081c71c0e2c1c37e8aff120a2db440486f9138e282c4be8bcc9b7708641474bcd8daa1b5c6dd84cf043201c2482c1c70df22f344828ae31b962c045858837160e1c6c38a8b0515fe0c8441687a11b55372e0e386f9141625f438287090dfe2c145838aff0642) (ReplayFast.packedGroup 6 0x1a6c0c681c30b6e39823b8c4331df116d62da87710ffd3d5601f851a9ea721044fc4f5183863d3e45f88ea81bb05e405780dc9e9b2a5c4468aa89e973ac472a4f4990822b3a7a3c84114193d163cb86dc9e870e341f64ead9c963ab20ffc3cd1c2207fa2d7c5af09c614727a0c78713853cfe2b588c69e7b15bc2e743e987d23cee0e0846c93ef27dc0068011001e254a79cceab0dc93cde41c8e549e6b3ac45864f3396021f145824f31832e19ac5be4f2f8e021b22796c00f12953cae00789a89e5321044e445bb8b7625aa793c0a90bd93c962d786a09e4720ec4fc4f2191d6070a73dc83b1cf53c7e41f8a1c9e3b134436c4f1b820e051a78cc84113693c5e0e18d949e2b20e44e44f138b2217aa788c83b147107fe0ff8f0f90c62a4a786c4bd118d3c2e54687c515113c2654587bf151931d663a88789e0f30ec5be85d90bae12f425a88b901760662782cc3b16fa1764781c0c1017222e4258819883ff07fc4318b3a83ff07fc77dc86316c93bde61d88c9115612c445c4ecf83de0ab20ffcecf1cda218c4338a7516b207fc52a838b01860cd419b83e104062fa45a341ff90c6219c5ac8a751466268c0ff8b631ce62b841c289a3146639cc57083e3079a3bec77e8ef69e03031405e88b9117a229445a822d1dff00741324efd97d21e5c39d86d7059e2eb277dc9a3146639cc2ea8d19168e2fa43cb8d91175a0b141678b9509aa1b720ffc86310ce2d6453a81ff15c2277c64d8b4703e61e5c77241ff90c629d41c681ff07da045c5198a3113d226844d1886718ee2d1c71f82031a321b1c5ec86c9066e0f841e884bd096a02f445c805d117a22944a088b503d21e2c00e822b04d22abc17e87fd07461a8c0d884989df30f8c5f84ef793be2d1a77ac83916393bce570842d155d3bc641d8aae9ddf21045574eed812e026c1344eeb85ba0b8c1314ee99876232445c84b111563b9e05e85d8896312c42eb4e6986ae36e473480fa9dcb175c771c4ab0db93b8625d86ca9dbf1f1456b4edd90762a5a76dc83913013b6641b898e9daf20043ff83011c953b5615087629da706e423643ed87da3b4606283349d9f39b44318b651d9b19045854ecb8022003401c4ec98f361b72763c03f0a3d3b1639186d69d871df42db87fe9d831e5c6744ebf84061b2a739c6450c8e39ca75ec7250e6a2cc43e28b349d770e340ff4eb98f1601744a04eb7943a27544634eb58406344a759c8411545344e3648d13066d3ac641e8b229d5f20f45a84ead83861a8a755c231045a2dfa754cc3b12293a9e4208aac9d4b16cc34d4ea38db61b54168821e9d4332142e743eb861611aa0ffc3eb03fe0cca74fc91d122932066408d9a9d3b2d4c2dc8aee99031eb443c82cf058a1b743b18767099616846404e9b90762ab274cc83f15113a5e41f8a9a9d2b1e5c43c86d50afa062432c4e938f2e1b5c43c82cf1b353a465a88c9315ed3a3e21f8bb09d1b0c2c1c2846a9d170ef442a4e89906e2c8a743ccf715513a1639a86d69d070c2c6714e81907e2c8a73fc301100539f641d8a9c9cf720dc5524e79934628cc5ac8e7515c139de04e80990d4139d632a86531ce72e1c5fc88789427284c008800d001e2512002c4c1000a246a738c4b509e539be41d8a769cdb218c4348b2c9cd720ec54d4e6991ba2322733c83b1545399641d8a589cc7070c730c8ad11d5397e25e85d69cbb0f841994e5b9cb60e4c1c48a569cb729741c68a7a9cb339641c0838d14ed396652b837714b1277e1f189de9caf218c4308ab89cab395472b8b1f0cee2c3a72bc6670cda2c3272acb3b163a198c5964e53853a1d92728c5990b46150a727c42d07d211aa726c2ab1b51392e2db85b1118d39262978535105d391e42c89849c8b036c20c83449c87390c52c83971471390e1c18381146939061cb803f04d138fe5a3871714e938f614187609c7702442cf876913a60ab271cc85d10b22b0271bc5a30b3e12a271ac1ab022538ce219843f152d38c6716877596b21dd45a34e2f90be2a9a716c6c5168d38a63ba86c49c07380c5a987751681389653a8b51199e2aba711c08d0d25385e0148027068d385604580870d25384e40688170ec1384642e8e0d90ae2b225e5cbcb1665382e389871d1685012e04f804a9c071dbc3bd8b3e9bf729140778a9e9a17061c2f249eb9a1618fc4f54df585821d8a6ecc0d90289279e00989e69af71d844e987b899071d8c604c6dd139b07b44e649eb8c5a190c4e9807093cf034c4f1c347068a0b3c11049df870a34624edc42d06f211aa4ebc55b0951274e3b082c70ed1273e0e0839108e12736161821e939710b41bc8bb09387080436349bf911e320a00cc997003126ee4c089c2936f25f44df49b392ea26ea4d7c96d136d267e4cf89b29357261c4d749a9933626aa4d3c9a3135126164c989a692ab25e44aa495392d2254a4a8c96112a1253e4c7894e929b262c4a6494b92ca252a4a4c971129125164c28944938f112c604409392be024a49ec95f127924de4ae8936806b009401a49138036244a4acc0291bb101361738d7a809700940264049804a0122022c0250095007604b801c8083025c020402d812e011200ec02d003901060168040808b00b4022409392b2024a008c0110125003e0078092801b0034049401993be00624e1c9cb003126fe4e380189377)))) (q (q (ReplayFast.packedGroup 6 0x11b480bc16f0bb140560b985d8a027200c23386a2a0230c0c6dc8800a01f091c228836ca01b081464b500b8bca26da804c2a90ec5401e19b86c30bb940160de86a29fff00940148ffe9a1b1c5c6865003835a069c1ed500181ca06c40a04fff86420a3a7fec5ed13013fee033802500520a2c14782e9064d3fe618582629fef08cc1314509811e142278dc027004a3c6a7fac4e71a5d3fce43189709fe31e443b04fef9dce08140fe8fed818a3fae25e84b517250fde3c383f710e13fa610286c69fcf1e6c3cc80709fcb0edc7e8c0d906893ece036806b0f6d3bf61f083489d271d042a24e2d89da13bc5bf4bdb8842108c038429790f210842118bda817f20dc5a8883b155e20e458e884d109228cc4d18297095602fc7168a55077e29d41198e931fa22d1c7f18af7099e3bf462b87a116be1c1c7d94c5790f21b5c0c48c569dfb3bf43cb8be91d2a1b5c1678d989fc7139c7eec70d0dcd3a4e2558a33134619045968fd1168e3a4c7eac86516b138b605f8297106e2d4441d8aaf10722c74424836f1faa2b8407784ab1fba3f8c5a384ab1466268c6698ac91fca21e4644876b16be1bec7164fe58826366a7eec0ef0956328c58584d11a922bda7eac839163a20ec55780ef106e2d441b78fe6817f20ec557883716a220e458e884d06de2d9405f8b471fba1dac36b8fe514aa03bc7ea8fe7877634d453a4fd583e63f527f2c0bf168e21347ee876b0dae07cc5b2836f077a39745704fdd96ca3f847ee8ae09fc7328c5854fe187ea21c27eec839163a20dc5a8883b155e0dbc1de83bb14aa29d47ecc0ef1a6902fe5b28297095620ec557883716a220e458e836f1fa20eec1df8ae114aa0fd47ec80bf066917ce2e685428b1b128c28740bf840a07f41fa80bf016e03bc51889e9134221c43c288bd117222ac27685f3094216347e44fd996ca3f5657083f506de0cca7e8cb511a4629d214bc84d06de0a5c5b28fd1077e0ef453a8ae11faa39761fa8332852f20dc5a8884d10920dbc14b8a751faa3f645648fe10ed639747ee8a33134631d47364fe194ea3f547ef4fd9909a0a5c53a8fd510920dbc7ec8fdf9cba21e27ecc29714ea20dc5a88a3313461dac7ec841517ee1eac5a34fd9852e213441b8fd8852f20ec5578839163a2124427836f07760efc14b8ae09fb31dac1958b511466268c53a8fd91fbb2fdc5a34fd98db61eac4e6817d07b93f560f982031fa90a5e52a80ef19a62b2452a8297065628cc4d1833507c221e47ec8fdb992a2c2a7ecc5e51b3603747ebc2c707b93f5636d8b469fa3213c52a82971fa22d927e9c3d907be0b142144fd1909a0dbc19b833503e60fd436d8ae1168e0eec1018a7485bf0f6416283de852f02d406185e51615079e16f81e7052d3f3e1ec83dd05e22f5a7e6c21b0dad3f2e185871d10053f261ab8fb9086e30ea7e3cb9d15753f1650b800f001a26aa5c8c1fd17213f0e0198b9b1f793f061d78c389f7f068c0864fbd8b1e3eee0cb8b7c9f730d5c17083589f6f02dc19a4fb58e7e011c2a04fb396b22e645a84fb1801e004401b4faf83ae052a7d6c09d012e147c5024fab84060cda7d4c31f10613e9e325863716553e963878a689f471f146034fa1817a22aa7cfc83f0ea13e761c38c909f37148c25184d69f13080c7c448cf8e263e6a33fc8cf0cfd3e6e1018cf09f3324b40214f878ca23e1a7cbc4ab19993e563b687fe980f027404d88028f571eac6034f939dda080c50c4f9190be2d527bfcf7f1f1f1e5c7c6c02900561b727c5c64b12f934560eb86071a293e261c58d1e9f0f37a420e8d989f0b00cc01785ee9f07010c7c0c05d12613afe25e877d1d7d3dfe5f4841f137d3df625b85d69ef30e341c28adc9edb12041b64f59860e2012787c391038211ba0ffc1ff1e1d3d0e3bf88009daf08b43724ebb9eb21d8a3fec4a50ae2135a0ffc85d03fd08a61b98ef083ff218c0ff8b650ffa08a2756c4e70a2d276e45a88bc8ffb29d44448ae107c622145af830b14ea276c778422990c62d9453a8a3113d2268459d81ff16c60e347b68b0b1d763d0c76b8b471c7e080c68c89df066e0f4457080c3017a2f6436386c9111a15b425a8b5f117a22b445a88ab11d600740f4826904521ff47568ee58d3606443514ed790c62d945b18f6d161607fc76b888d0f422b8464d81f31dc938867108f789eef210458e4ed790c62d947b68f770d822cec53a8b6316163d0c75d838d146628c44f489a1134607fc5af871d10e6219c73685d716b22eb42558ec903e627341998763079e1eec7bd88c1127e1e3476b866f032a2c741ab8eee9ef716dc2b687fe9eef218c5b181ff1eee22343d08ae1193607cc4338e6d16b219147bcc6dd0dae203439b8b7b09a93dde59d8a7516c62c2c64a8f431d760e344508b5f1eee118c52a8a3113423474730869d0d362bdc0d885b70c1222b447581c3031e0d5c55783a3020e2efc0a24f779142118c5af8b3b14ea2d8c5858c951e863aec51889a1163a39842f64f758c8239527b9c1bf0d393dc64338b589edf19047364f6d90c621a45b28f6b8c822cb2054c0a901f53da67a781c49ecf02d40a34f658dae1b7439d84d49c9702747254f63828e05240bf81dc9d1b0f8c7464f61907e2b5a7afc78f0da93d7636e8f5b939a1d9a7acc9cd0dad3d5e06285d89df316dc34d4e618d3a) (q (ReplayFast.packedGroup 6 0x25e412b8ee709eb25744ab801b01f6236c46f8b9b116e248c2d98ea5096e12c402081990a3208e42c784f49db3163c37146ef92da024c4ba837106ae1ae63038987012625d44b6837108da06e423585e704e625841958027004a03940a181410c16182430183c312f225f412b8ee701f6236c199835511de0ad40f28bb30411181e4d1809312ea001c004800b0d72267c1fa827312c23b644dd860712da0dc4013802508720d5c0728143036211b235cc9a3000e002c0048ed913761ae434186ee8d73024c4ba896d134610e41398961000e002c0048ed91376181c1b88027004a402c1ab80e50d72050a805c09312ea25b44d1843904e62584003800b00123b644dd860706e2009c012883d129e217c1ab898501ca050c2fe81b109ba11b41f0887917d21e444c58d7100313d3e17c845e9db3268c7a7809312ea25b421c800b0012001c13989610bce186c80583bf12960dc476c83549e9f3d3c4d14ca986e232a2768c3f31da1097e17e8227004a00a437c825f051225927a7c27312c2412c30c8979206a25f44b68697012625d41b8895d12ae10e41ab901901ee413c826846d08d607146d08f4ea09b25b4049897506e2413c21c901906ae03dc4ae895700360fc4826905196fa3df45cd504f8cf6138c2f5504d812625d41f8896d06e210e480c835701ee03d41aa827312ba255c00d8da1046a11bc0e288e511ce22942588b9aa0970cac049827312c2179c80583c304ae40d44be896d0bce09cc4b0809312ea0dc44ae8957004e009400d8007209e41340a180e5022a412c7dc83590bda17bc0c583e10b1e0cd419988c9017a079447c8e2d047d4136049897512da002c004800703623284826894899430dc42168ca0a09b06c44b6809312ea0dc482883e1209941461398961039a0194003905301260194003845f05e241441ee505387b2414631d8168a09f024c4ba896d06e209cc4b0832b00ce0194013802500160024003899f08520fd4825814303624136819846ca09725b42f3809312ea0dc40058009000e039408a81a306ae06a4216904987b2252281ac27312c2183c65a500b804e0094003814702962fc60ce811484e709cc5f8898700160024003900b0c6e2512805c007001600245f889871e7f192c42d899e97e3002c0048007201625b41958093022e0f144ba8371004a00a40e08bf1133e386c1aa846f044e0bf4142894b04ba049c06189b70c82251467f86671345386e4b68093206625d25f8c96d012625d40e0837107ea386c1998bf1195e10d421b81c112ba255c00d8cff10e21a8c2c38f3ea01725b40498975201640ce21c89a2a017024c4ba80070012002c819899f07ea402c4c381c112da0dc423650338016002400390352016261c4b6800b0012001c81989b70c82251481dc66319ed40ce4b680ef012625d40e0837101860482805d00b192a3e2a805c96d012625d41b8800b0012001c4cf83f520161834819500b800e0024005802b004e32548055033992225f276dc77b10e1024e0058009000e00a48188093133636f44a9903f133e3b6c7c59033206f32544a84edb800e002400580931336268c4b68edb206e25444c3800b0012001c24590349db7261c81d8edaa08f030c7d5503b8916258430e903b12f1231611988c4a067186c8194f8d91261d0442a4bdd81862f72049d031004e00a40498969080a0d22049d03112da268c0058009000e024c7c6904590ae267a7c6c00b0012001c4a5904513163e344c5879710be264a822c3cd001600240038857133e102c10183771a1a0cdc1998173000e0024005899f08c6257400d876b057e100448588c10efa265c4468878a0870ee47d74093812640fe42b89a2a07b00ac01487390db1024e4d1800b0012001c4cf809312a2001c004800b1863267c64a89b712131904377c861128917d6200847d915a2422139cc9512f9024e0058009000e0ee481f8019134640f44c39031081625b41bb884512ba019c0328027004a006c01485f50282051c0d881cb0dde0bf423e8315091a0f641eb82af01262fa40b485830ab2262c3878273051630c44a787490f8a37943718609130219b42769041978a17b2618c7330fd225e43b085b9185d09ce17e802b004a002c004800704e609543f487610ed620142d585b912aa13fc29f46ef80160024003903f0032261c818840b12da019c032802500d200a4142828f044e0d5421583d907ae05a417782af012609542ac87330fd21bbc4bc85d3186216a281fd03108160094004802906423ffc63182850e5e113412a4c63911a318a2fac3b9207a261c818840b12da0ddc015802500160024003802901ca0d5c1ac842b044e0f641eb828503460b9c1908115012600642fa81b102621a8c2d585b912aa13f429e45f5804e00942fa814aa07b40c42058027004a001c44781d71f5e124c0a08607089e045281dc66d0016002400388372073324c4a75037804e009400383bd1072052c0a381cb02293b661198ed8a06b20e44dd5033877a3ebe01380251f5d40c67f989a288e70d1c2398348a04f409c4cf502f89de1b8a816c0f70bd940ae42e897087ff22b448483fea05300b4091502790b62512812c40b07ad408e013802908360d22810c2ed06493ff607281071ff930b63e58c2ca03f1f2c33d8882a03b11bc0b8846aa03715a42eb5019a02a) (ReplayFast.packedGroup 6 0x3e3c4c9885f1345024e4af8027001600240038029019225a42ff89970126262c1a4825f12ca40f4474878f12e2267a12fc00b000e002412f894f1c3625b428c8bb084bf024c4c585ff132e00ac01487230db5024e0058009000e17fc4cb8e1b12da14640648969012625d401280291c8e11ac23682fd0b5e2554824898104be1d1477e828f044e0ecc303425f812625d428c8e1b0016002400382731c8e11b42d7895520922604819846b04be0ae44ae89570036252c69082ff12fa248c82589610c32261c0dc88d7119222f4335856b0d35235e0058009000e235c4d4896d0a32024c4ba8e1b1c8e11b412f846b057216bc4aa9033209226044a582ff1a4225f4491904b0e2e03244ab801b116a235400e80c70bb61b0c25a8265045622aa825ce1b12da1464049897512ba255c00d80ef036a33dc1ad85ef0b1e08ac77b504984e6024c4ba800b0012001c304860512a207044c350339c3625b40058009000e09cc28c835701ce03d44b086091375248e28c8e1b012640644ba425f8016001c00485af12aa146404989751c36391c23582fd0bfe265c491822704be3bf44a582590d8d348646b8273019225a404980270052184c6904efd804a00a43a282888b5f002c004800711ae26a438a8efd206633642d750338016002400388d71352391c77e87150a32024c4ba8e1b08d60ad43634efd8a32024c4ba8e1b12da002c004800711ae26a4723846b05721c5423680c912d2009c01489230b5e12e42b5851f04ba25941a383b312a204741ab45af8016002400388d71352391c4918715012625d428c8e1b08da11ac5d985af136d248e4b685191c360d522d7c95d0036248c5cd8903004e00a40648969068e17fc46b8273012625d416c830f04ae0f2430785af0372261a491c273012625d40df81bb130e183c4b045af804e00a40648969068e17fc46b809312ba255c00d88b9173630ec4738903061e095c12e83c9022e248c0e285af1301391e0648969004e00a477e4c158d46161c2de45ff84e614640058009000e024c4ba8c15130e25b406489691c360d5c0138029068e0d241f0846b061625941d9895101de26ec2ff897d08da328608c85d8982b024c4ba8e1b0a3203244b4802700520d1c1a483e108d611b418581c112ca0ecc4b04971801600240038e4691af09cc0648969004e00a442783468c1710441a4460792a203bc1ad4273812625d44b6903304e61466064896906de385a27ac95d12ae006c37386e50b222df472f8b9a84e725b41ab80e5019225a40498975004e00940058009000e00a41a483e108da06c40a18951023232d42ec897c819303244b6809312ea268c21c860a819303244b8809312ea25b44d184390c0e09cc4b0837100ca009c012835701ca05040d8851903b9032627a89810c0e261c4d1866d012625d44b6843906e20cac60a884f0786220c1aa87bb0bd6032426e86e111ae263c14086f6982b268c049897512da10e41b88c5892e3024c4ba896d134610e41b88c59182a067c1398961004a009c0d48141011a024c4ba860709ea26044b689a30872261c336837100ce25c4191828111060d542f587bb0dc2137437b898e92e330540cf827312c2009401381a9028625c40a04c158126181c27a827312c201940138025000e077408a845f0286050417582f512e3235c42780c992f2024c4ba896d134610e427a86070191235e27a89810c0e261c4d1866d012625d44b6843904e625841b8832b004a002c0048007005218741e182890e66253c44183550dc217aa064c0c90c3d234618588b78b72200a305c96d0c0e09cc4b0809312ea0dc40328027004a0d5c072860b02851bbe1f883330d730ad423540ab817a02aa064c96d0c0e261c049897506e209cc4b0832b00ca009c012835701ca137c064825707860504305c1b103ba067c28cc19b2091137e1f981bf08d9032627a898112da024c4ba83710c0e261c1ab80f506aa1754654895d12ae002c004801b000e03241fa83f1133e19044a286631d4a17ac5cd88bd09c6137c5be82351155032627a898112da024c4ba83710c0e261c1ab80f506aa32a4139895d12ae0cd4235825f1b42032446888d7187622dc02085ae89eb024c4ba896d09ea25c421683e3194206c437744f592da024c4ba85190d72066c819827312c2305430580930c0e1464082892312fa25b44ba8371130e3b9c1958027004a05041e182571da218244bc818b0bce0d5c27a83548d73024c4ba896d06e209cc4b086070a320414491897d182a182c4c38ed10c1225e40c585e70656009c012904b0856067c1ab835502820f0c12b8ee709eb1ae41f884f4a097024c4ba896d07b20f84819809312ea25b41b8904906ae06c435c5049812625d44b6837100160024003846d19420f848244c1584e6258428c81050126009401381430336067c0d8897512da0dc40058009000e268c21c8863129230541ec50358c06179228cc27312c2002c00480070a32248c4db45199072024c4ba896d134610e4303898700ca07742f3827312c20dc41958027004a002c004800713523b9c2ec80c506ae0d5435c80e507e2050c0a085190c120f0c234897904ae1a7433984f4a0170aa41ef49238c0632d228cc8450bce181c4c3827312c225b4049897506e20cac013802506ae0d5423780e50372050c0a086090786))) (q (q (ReplayFast.packedGroup 6 0x25444b2839f1352128412e86e5060a268c2a581f704ca046c2ec43058192262c2ff834112ea002c004800712961c04020809312ca0e7c4d4862912a20974182851913021b942508be70bda1d5447e81bb09ea268e3eb89a2860b0c14100826291fb14644c080c91316002c004800712961c041a089750bfe25744ab801b0242049406080b911d211bc13182e503ee38b2474c0c9131625744ab801b060a0bfc1308f0d0d911d5633e89a284bb128428c898100160024003894b068225d42ff8231045a152c2f68755036a065c092825d08dd1d56118822d12ba255c00d8e2d0acf02e42ec454b92ba255c00d88e8894314644c080c91316002c004800712961c045f3895d12ae006c2f78d8f0dc603b407482311d562df425a84a111fa1b142b387550a95266e064898b0bb612d4380895d12ae006c091812701da03a40dd8eab04ca099c10082ff09e925960058007001225444a585ff12a6030c4b249978e02139c25d8f5492e315b44b8496581923eac4c549618a3226ea1a0c9a300160024003804101260e644a983a306822542474c0ed01d238b21a0c00b0012001c42b8c308083024c02089a30682112c7f943418016001c00489a300820d044b088e9132d25861a0800b000e0024049883f129e21044c089a30082215c690899f01ca25822d7ce550bd90d0600580070012024c41f894f107626a470b8953108226044d180410bfe40fc4cf85af12ca0d0400c8d2101ca257c2f689450cda266a2d7c0c91316080c5fb876b1fbd0d06064898b004a00a42d7832112f20a14273834092c3223c6e4898691d3223482245af8e8a3ffa034c493091e209444c4065895e1b22020c00b0012001c4ba88d71352010403280191ff601a44a54341844e363a034c0c91316024c0158025001600240038841107e268c4c0894f0f8a35c42738fcb09ba2554033c5ab0a7d0196033806500d2385c212834080d301a41a0c009000e002c01480270682254c02088d7135203244c585af12fa024c0158025108220fc4c0894f0dfa25844c38d1511d225542a28619206d23a6064898b0b5e25f40058009000e235c4d48093107e253c37e884113020104012802911d2139c4b28d8f1b17089c1454d158192262c2d585cd12f2264e25d8eac92c316bc4be800b0012001c04988411302268c0148027068225844a940698082002c00480070126019c032802b004a00a41f08841107e385c4d18981129e254c21489930f761f3c4c287910ec61d841e982a900d2222c4c3866d1b9217ac64980e509ba25541b6853f04a220a414740698012001c0058e1712a601042d7897d00d220ac2ca89610aba266e31d8986932703244c585ff0016002400388d713521bf4020802500521b94113828b1a32252a4afc6770bd912c62e2882a821f07040904041804e00a44af85ff0016002400386f90192262c2d7897d12ea255c00d810f132e264c4b287450e5e25e44a784bb0d8a2f6415e81fd0bb602f406180c5133615ac258851f114a22c4020499b92ba255c00d8b9b117222cc28dc8a50082138428d49938df203244c5800b0012001c10188e912aa1cb44a78f2f097a25c625a80c91316080c4ae895700360cdc67080c31e0123a6064898b04062f62087c8d70192024c3fb810f0c4b20fc3a5410f8fee002c004800711ae1be4064809300ce00ac01280290c4a253c3a488e91a4203944b8828510820bf419389a31302024404687c51b92143c0878803130e16ac30c853c92e30dac04948e98016001c00487f70c4a253c064898b00ce009401488e91a2a0a124b0c027004a19b464a8dc90d3a40044b045af91ae002c00380090c0e192c0058007001226a42d7895112ea261c28c8981207e267c32089450c1f198c67f45af812625b40048007001617540328027004a16bc0a58147033a07747c58637204d16be064898b004e009430786130c0625e44c084e71b1e089c4b885ae931f03942f749718126019409881dd033e0db22ffc00b0012001c1b788d71352385c4a985ff071225d22ffc00b0012001c312894f0016002400385ff136e235c4d4836f1c2e254c1c78961071a2594064898b004a00a437e89710c26180c4c7897913020c842738d8b050925c6003800b001217fc4db88d713520dbc70b8953071a25941c7896112e2261c0498027004a052c78d81b11302351434e498f8016002400389a90192262c37e86df004a00a4309860312f21d244c084e71b160a2a4b8c60f208517fe04985ff1076266a4b6c83f131d17fe1b78027005225c42ff898712da25841b78093004e002c00480070052264c1a08953071a259470d844b2061386e0058009000e181c00580070012024c41f894f18c6006469081071ffa26046a2c66d13453486064898b01260db468ac2271bca268a4c9c00b0012001c81f899f081640c24b6c36f004e002c004800700520e541c789b312d2408c1a0899f080a40aa2ffc8450baa0dbc013800b0012001c0148625129e25b44d985ff12a20e3c4af496d86de009c014896c92e325d44b6c38912bf0d1c4b445ff8126009468a8faf0c3217fa491c5a70ec123a6175832691af20ec0494625907e024a303d03f133d17fe4bc8027004a2604312861f09ce075c2d7cd450bdd1466420809284e70e6c1a3425f85c20b6423540c98016001c004903f133e) (ReplayFast.packedGroup 6 0x3f9e3208d109fbf052c0a480ad022934260418081010a257c6e48a131a12285a7ddcd110c6e346c50b4fb7872e048e01f81229e733ce43764cb981de32e279cc095143e029404f872717d615146b9cd53141502562f389a5014a027c04a895b1f763edc1498c93140e35cc50585ed0bd6137427684ef1a7e150c255873f0e6e176c4f98a271e4e1f1444181931e7135ce36f85e71ae61cdc2688a271a7e30827ddc6df014a027c04286f90e123ebc5034fb78cda285c0408083010a19dc6848a129f6319b467f4faf8a8616342a24da7814602846d34f8f8f3213243b085a509513e2e2258f8b02f22e127c5c39906893e1e190882c9e7f10441eb4f1b86b203d4077835503261b942738db91c5a30ec0fb88b11dfd1e2642c85d71dce03143c488709e1b2a545648d0115813c0e0c38c7d1e03005406f4efd85561d9a739c347068606147394eeb86863b2e206840f00e139d61a383430dae1b6c0c2857f1ce70b4c0384e4d915e251a5d5c75905a22eac5d64e4785520f5c17c87629c7b0f641ef8189058a01c270fc3b5076e012270dc76d191d385e2c0818900e138563288bd5172237a6209887899b31e1466c4db193f6003c0068011135d36a6446832110691b2e01180210d9525061c483f51fc23b9c42c83330bae3b443c4c2bd068215b402e89410f11366e06980db02d136664f7800f002200344a84d8f86e20d526c6c5b709e9351629a8c7c9a430c244634297893a17aa003c007052d2f6e0038bda9a2b001c7d847ab800e1eaa65ac0071fcd322e0038de89913001c73a4c57800e315a63ac00718e932060038e7298e3001c6384c7f800e3b2a63bc007190131ce0038e4c8113001c0444c31800e385260cc0071c7927ae00389ea810f001c0434037800e00da045c007011500e600380388077001c01d48bb800e22ea5b6c00716d92fe60038d9a8f63001c3d84bd5800e36625d6c0071b510a0e0038282974f001c6c64ba5800e32225c9c00718fd2e460038c18970f001c64549bf800e31da4d1c007137d266e0038bf8932f001c639498b800e2eb22bac0070ae9261e0038bd49303001c5d24071800e01c24bec007174d25e60038b8692eb06240be83da92e33fbc2ec496d8c26050a4b4c5710ab92596165832682f705ec0b3496185620b524aec77b0d8d255e22585668bc3061c32c85e30bc214f2487c2c30559229e45389a708360d1405a8861128a19042ec89b6914f229c4d3841b075e11ec4318949000e3034043893d121e05f40b483d7175a0b0c1a4490f830e242406f48a7883621e445389a691fb05fc24a48e98306076a46bc377066522ce2c38fba914f152c0038797129a24f45c384230f3a1e7c3c8803b006a022c32a8d99030e26dc26c85d1068a0d24110827b0bae14fc25d89548eab061c307c34506920ed41104607830e0d12064c007019117fe21c883f135d159e43189488a97217c4c245198cfa10f444144f58cda1a6a1a0c4bd096a2e4212dc7df0ded010604980410376096a12ec5ef0b1e17b2020c6c71386010212dceab16fa098c15c8b9a837708c477586e481db03b42f68191024103264478f8681270804020c1f7172500ae0fe8336804b0e841b6401b81de0482005c74310a900263f59008800f024c4b68007001600244b080c9131617fc1a089750012001c0058093008200941cd8953075226a41d38951005625f4061825b0dfa095c4ae895700362f9c2ed84bd097612d419b81fd04ba0fcc80c88a703763edc23880ed03320b6c5be425d92ba255c00d88b91736229445980e92051096e1f88205067500ae0058009000e00ac4c3825b128a09744bc851913020c162738d6884bb002c004800704ba26ec3008cb484bb001c005800904b625140208093004a0e9c4a8834112ea00ac307898684b7002c00480070c82181a015c00b0012001c31b864b204d009e70f853c804b14644c0800b0012001c4a5834112ea03244c5802b004a096c4c380270baa235c18289510c4607044cb895504ba17ac6d886a084bb14644c0825b1a8a261a013c8d7000e002c00489b704b6261c28c898112960d044ba80410bfe03244c5809304ba2514320899f004e0e744a9802984063972013c00b0012001c4a58975008217fc049834d12ba255c013802912a20f2c0e086a3069233fc42e858707c219b433789cf08da0bfc487844884bb002c0048007130e25d43318c9312aa32d43098cff12a1096e0058009000e09744a2825b136e002c00480071e7d096e064898b0a3226040058009000e252c380834112ea01042ff8093060a254427a820303ee25a41cf89a917ce128412d8d8f0dca1764064898b0e0225744ab801b017238b417f82e504ce047c237425b8192262c0fb820112ba255c00d823104b62df461d8f03133513d6064898b00160024003894b1e5e12d4380830512a214644c0834112ea17fc5f3854b09ea17622a5c519130203244c584a100160024003894b0e022f9c4ae89570036159c75544a181da128227ac0c104ca098c08d88e9094319e42f643058192262c0058009000e252c380834112ea01042ff830501250976064898b00160024003894b0e020d044ba80410bfe024c31b897d04ba0c161d5839d1352254c68682031e5e2f644b8425d8a322604064898b0c52002c004800712961c0402085ff0126)) (q (ReplayFast.packedGroup 6 0x188c4fb8d3f140e35ac660406380c20a4c50d8d31145e021404180810c4627dc69f8a071ad6282c1b880631a3e27ba031c293143634fc5038d6b0c46187481e83bf13e633241498a1b1aae289c030830b010a020c040862313ee0dc43838ff680c301846628a2a80c334fc50382931436018403189ff13e61cfc5018a0b142e256c8418fe70f69280e1498a1b1a7e281c4ff89f30e7e280c04280830102188c4fb80a3013e327c5178a23144e320c1b78377051a27ec5198227049634dc6ce8a1e9907280c4ff89f30526286c69f8a070e7e327c5178a23144e028c04f8c8313f6321c1d08d37143e0a3451982271b39320e1498a1b1a7e281c39f80850106020431189f70146027c64181f3051e1b6c1dc84ab1949320e04280830102188c4fb8d3f140e028c0508c83066e0ccc4f780b507c20ee46ef8d0f091d344625586d899d30a4c50d8d3f140e1cfc051809f01060a348258254993f3444031805f0baa42024ffc9ff1a65320e04280830102188c68f89f6942f34fc50382931852286a4ffc9ff1406288c50b8a2697bf188c13d8bde94470294051895b111a20d250bca3313fe285c6748293143634fc50390830daa356c6b94a178fee28cc4ff82570c460a4c50d8083010a1fcc42f8a2321063aea4ffc0850106095c69f8a070526286c39b8727146602563f98bdf0526286c69f8a070c46217c04a8a230a6a420c641493d8cd617aa311c623127a28ac50b89f313fe0e4c50149ff927a28ac3118a1713e60e044fd8da713fe218c5194a178c460dbc69f8a070526286c051809f04361cfc147493d9a4e24f2311c6231b0624f65018d511a65188e6c18a03127a0a4c50d8d3f140e1c9c39b873f13e61be4519862310ae3f9c5174623943e289c51987c51456344450b80a30142327c507866d012a215c4418623145e10ac1d7841b091d327e50f8a2714661f145e48c9e927b28ac6c18a031a7e281c1498a1b1a2241e45078a33012a3e5c26884c714163ff4311893d075e085484b4f978526286c7cb86d49ffb28ac5078d831406344450b80a1013e025431183af019a41fc0a04f39887e0d526c1cd331b063f9c5058d530526421c50d4d839b0627ec1498a1b1a7e281c37c873f0e6e1c9c4f98a27143e0c2c11982631af207cc36e84ab09a23ff2693cd8313f620e45078d11142e34c441b8a33145e287c33684391a4e220a6c1cf390526286c69f8a0709a228cc6988a2f1b063e5e8418ce89b070a4c50d8d3f140e1b5439b8d829e7334cc1498a1b1a7e281c79c86f90e7e1cdc39389f3144e287c1858d791b07118c5198d83211135e63b590831af2200279cd055107628ac5058d11142e34fc50380a50142027c2f38a331e7219b46e486230bd603941ce84dd0a7e3e5c0a050978526286c36d8f97068d42563b590939d82175a848c371066534fe69f8d32a11f10e4846c2331b1d422e7f38d32a113344443c8cc5114132de0dc8cb69a7f34fc2558fe71ff902de05b83369cbb0e2472e4d3f8526286c69f90878daa33ae8418cea9feb27341eb4fbb8e0a3fd269fc29314361be483c8a0f1a7e28ac39a8725144e287c5198c2189ce308269fcd1120f2283c28882931436211469f8723144e28cc04a8fbb0c3d42163758762a1070a4c50d87971a6534fe83c8a0f143e28cc6888a17134b19b4649495b8526286c3d08d32922b00540b3427b810a020c04089f71dce21146988a2f192a175c4f78d3f144e28cc25585e70baa0a4c50d8d11142e2694030895b09ea363433685b910be0a5c51184c10f2e245436e827b114a078c10f4d3f9a22175c25585e70baa21141498a1b0f421b543918737143e187c69f427b8526286c68886d50dba1cfc13d861f20794206436865ea0ff03946e44c878526286c051809f0e52321a83ec0c306ea0cd283dc0d907660d1a83cc5e717bd41de10d8bfc85270a4c519447d83da0882201c47d0805306e60d853ca0eb12ec0f985dd016a0d2a839c2ab0ec541c646088c2a0df004c070506d8766184c06c8c50a0d711b423882db061d41a637e86c6a0cf03042ec4caf995e1b1a726c1e50d8d1f7672687dc99e31c3c67850658b621f2c3ff50638ada17d26d3c3991b4d41861d78fd0a0bf3a4c2c68542a0bb0ae415f8470a0b715ac3515059856e0c3a82bc46704c53c963388f24a0ab210450750538efe22e2826c7011791349e3e28a27110a349a825c0a3013e0a3c0f5828ca0930a3c14681eb04490a4e3608292a08709541424bbd8ed62ef281fc3f50669369e2258da69a233444699503d8142027c02f814b029202b4070503786fa0d6a690c3031a4140ce06381c503223c9a69fc0a1013e34fc2ec85ef016a03940a1502b86f640aa69bc0a3013e1be4381871d1a6d3c4e2c98f12a063161c2c987fe9b0710446c1502b88722ed2814c0c313dd344631d8d10a04f1c7467a502389ce35c2648c38f192140060db869c9fff0ae42354ffd8bae282a7fdc16507b93fce1fe83329fdf05bc7c0cf810b79386e49785bc9a131c4470d4cd584aa0a2265cce05049d1bb65198095812a335465c8095143e1bb468480e5013e028407789ef028602d43918a271e72281c7dd85d91415341e22087cd110532e63768cb91a0d3b0625586d499733b0404a8a1f1a121b5425580e50142027c7f38a0b0bb602d40a18cb913dd) (ReplayFast.packedGroup 6 0x43263f18317105d431e2c08889218e12540c18b8900e1431e2c082cd18ca01c2862c3bb0922124c18d818300e1209606a8344902f209440b82d4a187106420b80709e770e5479d43a987560ea40244de38826378a860d0c1147a0df451c50c1872a0e0c54b50bf949a0e5456c50b590ce219455c4ba5974a42d443c865317b51ece20d834310f20b442c087b2a17b083c36d50bb9112322285cc30b1e1d42de1068342a16b1e9c5ed42a7854e003a859c3dd034a05a2858c409080e01c2857c415082601c2856cba52157104c5fc4b9f973e0d5270ac88b1c2942a6273867715cd3ffe15f8ffe8d730aec35c50a78fc21f8c0064e179c2e29a43858b3c9c2f1bf438b8a6a80bf017c70b4e1f80be387a71ec05f1c793bae02f8eea9c2b017c70a4e7580be39d2064c05f0191001e02f800697b7017c5ed47ab80be1eaa65ac05f1969322e02f8c8a9913017c6444f7f80be3dfa62bc05f18ad31d602f8c749903017c6404c7180be31c263bc05f18ed31ce02f8c729833017c60c400f80be003a006c05f0019004602f801096db017c5b64bf980be2fe23d8c05f0f612f5602f8bd4975b017c5d6428380be0a0a5d2c05f17492e4e02f8b929723017c5c84b8780be2e1a4dfc05f137d268e02f89a29337017c4cd499780be265a2bac05f0ae9261e02f89868093017c024404580be01125e7c05f179d01c602f807092fb017c4be497980be25e25d4c3dd07ae06945d450a586660cdc36481730ada22f2851c6fd040a1b1c15f8332a14313fc37b509f80be018c0068011001e00ec37b509d8dfa1b1284dc7910ec9426602f86430c7e01c284bc2cf0449422e02f8bdb10f2422616883489e57017c0088f2aa10f017c5fc87b49ce7017c10d8fcd0db615fc739508396be10e456d4ecb80be3b2a840c2cf0312109a469c0d5075e0d12063c5d90d3a3c9c0b781190386031c46988e69f031a6c7b98f80a0f3017c4bc87629317017c4c5505f80be104c4c54f2d80be00447964483835a120a82ac0150026136403782248c9b017c324864d00e1412e21c8882a07b3ff45b2902990b62cb27fec85710c22caa7cbcb5d1ea3215c5af4d9780be3e3c7fe876b0f2e1e4443b89790f3e05f40c386511f2e3d441ee8b9d06920aac0f982210c1e0eb41d98d971fce2e3c808cb5f10c22c9a7f3cb2910c22d8a6cbcad516422d1c6cb8a489f2f3e5c7f3500f8ece1d8417982ac9ffb3e5c43c84111fcf3e3c7eece5715913d0e1848f429f7f017c007800d002225227dec2f105593e5e7368f8f80be19143238bdb19153d4602f84110c0e322a767c05f1112320275fc3bb152620dc544883915023b3c53e87471d7e21527a0c05f09a21b5436d8d0b0b020b440384ecf9526002c54684e70f8a1c143714ebf9112215c5484ebb84663f72005c3bb1126002a75bc59d094e1572755c0170aae0aba730c05f0aa618f4038410b81ca042c6e48a80998b068c6624e4182ba0f7271dc2a30ec538b63e78a8a9c431d145114da7870629da6cec2330472081a6c1c8b9202230ea6bcc1d70d7d35ce18f84989ad706a4059427fa0be017c13f80489ac70efc628443f8b2a3cf21aec43f06b9355e0ff8a789aa3215c5494d3f905a0b041914d37848a0a2a699c5a301012eae02f855b0aa605740b2807117560222698c7cf2099349e02f87410b9a185c7c683bd0776012474985431a2b128c63d4d0f89ce1bfc3714ceb8cc61a6a674cabd0406296a670c371070a296266ac06b0cbd3326561877b15793316058816687d30dec21683e899831c44652c4bb1ac5327e37f86fb15e1321e02f800d1a29320e60e863502fa31fe2bc865e983b16542b785d097d7323431a817d0afa197a087c0c3070e043a0efc1dd03be05fc5efc047028d28ce02f800f002200344cf4a2f8a1e28ae2a085430aee1362513c047051d288e023828c943f0bdc031c05f00c51e26198878894371dec5fb4a178df625723f7c7791fd11fb602f817900e1196e3f680910fdd195e32b806d0cb51e2600f8788941f39dc7304a0b8e2232aa049c02101250d060108340940f1c2c5e44a03806638b24ffc78f1c4127ee0188eaa8a9b15347c749f381323d424f7c98d1d6d26ce1c28ce092b71c4c75f490f8e02270a459c5a71c751bb63908e408c471c047a04293813a22ca13dc0331f7902961d0900e81470bbc76740a183da243a04fc0b11f7d02562a085970a89021602f800f001a00444a7408380be003c00680111365020602f8c1c80c7003c63f406196ca372458d405f94660a4c50d8d3f140e017c39d8a2b0e6e1c9c39f80850106025202fc061145620ec02f406197be282c6758a1680bf188c0318a2b00be34fc503908b14160184304827b141d0186030862313de0214041808113ee27ec1b882931436030c68f81f319da1b6a02fc063145634fc50380a5013e150c02f85010dda283a02fc0630526286c69f8a0717d6029404f85450956256c4fd8061010a020c040862313ee0dc42a184630146028402f858d19d20f142fd8143016a038419b801303e633524adc061010a020c040862313ee282c23183c30bb640f4814406393f634c451780610c4634fc5038293143635ac6ab8a2700c607cc36b895b13de187481e83bf13e60c2c41b8a1f0e0e35e24adc293143627ec03181f30db612ac04280830102))))) (q (q (q (ReplayFast.packedGroup 6 0x47f68fd885d236147ee7088ac6a3eb1b442be84ab18fa351429187270e7e1cdc8fa8461035247e62fe8842a3eb466c8ae8bcd114247d28fbc381176147d67c7865ea3af00542ad91d6a3e722244df51f183fe2b228f7cb0b23db2a4c8f5cc9514a947a631e8070a3cf217c58551dba37a218c8a951d986920d0c1ce80dea3ab0ebc1a151cb8bae2c225e6c1871799466e0ff91538bae2ad223cc47908f61afa706cab51863218c5854bcd83120d221b3c39d068d0d7e8c48367035a18b48e1835f16f611762d3801086bf46241b3862d238606b45e690991c0e19042f186370c5e47a42be84d70a6e1a4c230845d1862169c3b280b301420b041af83651a520a147064bcd98f6005c459801086cf47a48c4857d1f36476429a85370a62476c31b86430bc6190484c84c506ce2f3484c915323d52f368a9883b1799454e047808d23da475476a4bcd91322f3417c845d1c0e472c0068d870ab21d2c31a831b074233140a38dad09323efe16287669c0f0a84703800e979b45c48f74367a132190431b87410e5a1d144218bcd0fc61f841b384531f7e003c8cd81fe86cf479c0cf91ed234e0a841b3821103fe2adc55d8ab114763ec45644bcd979a3b548f691e708a23ea48a98fbf08ea0d140ff51ed835247b28f7cbcd239947b60d280b3010d47368e68a32a3d346248f481ad0c5a470c4208460a3d346242be8f9b23d214d442085fd035247ae8b88460a3d315f426d87fd0c86177c8f051e788ba2274870c2f921c147968618344a3b315f43fe91d909ad478e4498fa8a3c317f46628634a3bf2b1c5568adf169e272c5394921811e06944908634a3bb175c57f51db991a31ec8ecc01523af18d40be81a502cd475637587f2a3a70df45d851d19d960d228e7d045134d44fe89f8b5ea39b21747df51cb9c22267a8e4c3351525471e5b191c590ae2d828e1c2f90ec147064d789850032252c8c9894ea07326ec81c89549a53430c6944f5595ee29d45a88b1d1eaa29528dfcaef14da2d2458a8f55149946f6564885d16c944b68968b649e1b2afc7868a5aa377174c2d451b9a1be218c7df51b7958a46d64318b629e133c2454951b38ae2129426a51b19df62b1a8d7d0c3069146b64318ab69eab139c7aa51ab96b21dbc5af51a9956e33dc51d51a782860d7c0a551a590be2b621e5c14307953f8e1198fe2a3472274418874899d333a453c4e2d9c5a2a228d0caad233f2a4458d81d514a5467655783771525466e1cc89e2a3332d5c3e78b4ea32f0ecc1a251958a6215dc2e7422384460b528acc85f15de45645a4519384662e628c8ced11d712dce5b98aab06e22b725b9cb6916e5463e1ab8aaea31b2b0455e8ac5197a2b0a8c4d1892317218c42f8ac0a3133dc4564518790821a4a8b4c0af22d138e671c8ac710ce2d5a892d12516c14616298857709b5460636891849c07380c8c08b44a30b0bd48c1c2a503e146065ab876d16b945fe5b1917d968e2d6465e8b5ea2f7217c59f517996062a6c57f8b05160229843df904ca2ef44bc89551759c2245ce4318ac6a2e30be41788762a2df29d45b18a93071a29d45a88bb1155d45b644b8830a2d73e445b14e0d9c1a07fc5634e0d83fe38328b4c17902cd307e58e8b51183e2bda8b3c6c5157945963b78800a2c7051c0a4817f01c145863de8a06a2bf2acc55b8c93157d4576861915b87320d0a8accc931629455e59f8b11167a2bac2738ce49c531b247148a8b22ab080c536515388f611dc4184e31a25238c45b25151967e1f3c59e5129a25e44a2696cd2d1525453e42b8b4ea297452c5b2514d8d922d1a696ca751a5a2d1a1b3c1f106ce210a8a5cb6314ea2d1c3ba8d0d152542de1da90b6a2732bd489c8b5ca2930ed41a14d23968a2d3c5398d231521451e3e78882a28b2d9458d866d1671450e42b913ea24344845885141966219b4589513f94ea2d1c5a88a1b152544f65af8b170cda2cd2748ce91163944ee42f8b48a2732c6c5ab8fbb169d44ce89985eaa26f2cec89acd1d15ed44ce5a584e715e144c641d825303e144be42b912d90b22d62895cb652253217c5ab51278bae2c2a892c85916a9448e18d82d4a24319b4597511f86860d241d980dea23b2bfc5818b05197a2c1a88dc8590d8a2cfa88ccb5d16ae32f45a24415882a01c288bc85721bd44565e18354975f154c5d75113a1be444642b8a32a21f01c42a98c18a21b1d8c3c9828322173b2c72041a38352068c1ef510985ea117a058c1a3016204526bcc8971af1441e37e86e4a20b086c1d6834a934719444d15103836e1a740ca8124a20308c487fc7d30dc9437e00790dea1fb0c84397828c9e37262c20e86470c76271c2258163092212541d181da97cb08cc37285911e360d641aa8db909e2064c5f250fb898614fc2b784a8a1f301c486188249a6f083469b50f78afa430a634c5cd18d143d610b834aa1e70414643491192020c32224c911089143c61c983eaa1df036481a50ed991a14fa0d3c1a707be120c16282aea1d7058c04250e9820e439e1d1836ca1cb241c83550e3862a0a12870c2eb1061437e0068011134d43762d381ad05f2003a86dc0b901254366419882b059a0c8a86bc8f111794356006803aa1a70044006800f13754346458802ca19f061c06f4327851a0a2c16483269adb0e5c6b650cd85920c92865c4fd0bf9) (q (ReplayFast.packedGroup 6 0x474292bc40520c104f61a4813d0685495642b8b44a307460c00752539dfa022c928c76122ce1fca927c161237e47f2926c1ff1de6332455e8a5b119e29e2711c0911c45492e5a78b4516ba29cc55692498f8a41320b0d1fd0c82058439d8c7ca48f08cc374524590c6490e5648b5114ea2b844e58aaea4832cf45358ad713be2a228d7ca6915aa272c5514c3186920d0c1db80de82c3058436891fd0c8231f439f87371861454e4318ac4986318ec32084ab233618ec320857d0956001c4509153235e02d42ee8c30a47f12ac8ed4c1f96a229d45578233183d48f64318aba904f209c24b5039801a40e291dc5db161548e68618bfca46f215c5b15235816a0d228b0cb5f16c62d645a88a7522c22aba779c86315810a067798ac880d301a41408494a4670a74918c31305a93a3e1c08e8ea45f00dc01c802492471564491522d957619b455b522b95260e245704edf9dbe2b6a914c86321bd489e1cd8342a44b2b0c4338b52878b01141e28284a4472c5467b8a4ca443200c15c87fea43f139c37443c38786050290ecb0115f2324c571521b8bda2c6a47ec18511f9486673b8a14a42f217455a52158d921b143bf90d7a1ae081a0b0d1bf02c1484658e9205955e33dc52a51a9a3522a52056c0ad006d46368bf8863231947e61d68346a39b0db442151678ec20bcc3b34d2986ee0e3c51c450990c62af20b0c1610a1133a663787c51993218c5614c6f90c62afa284c4ab0df214248d8496d92da051c1dc81dc8bbf02343f945098a122174664450990ba459a26bc217068505868df816086c72ac421c8a9482c3481411184ab02c215f42ef8c7b2132469c7cd84d70a120c7c3968ce921860d8c694880d092a31bc24881a1073247e2694cce91daa021c69482c30ec50d8e2be90c318f6426418f91a7240a088c1b1880d092a12441d788e886c715f463d90990bc61d8c16191ae854f0a9c3b14161a40a12ac2be8c7b0bc642648d384d70a1214c439691cd011a48440b086310ebe33a41b180870166278c08480fd07910d8e10881f1068e0d8c1294161a426021c0b08635035602ca909c2a10ecd484644e9210a39b227490887e1239948466fa8830a41f41346d84ce983fe33a28e6c7e323991ff63fe874f0fbe1d82674cabd14b633a47978abea2d345a41a4520d96362d3c6498af497e32bd45a78c431635279e0a589e717e2051a905cabd08662b52904cac708662b7a903c2031521481671c91bf8c8231ea8d3c63718f546562eb8b0288bb11743e287bf169111765a587cf16a50d7e330863486530ec41a2422386be0ca41ea822308ba1cc48bb4d618d0a16a2398c4131ac111764c591768653088c1af857d0652117439886d10e4a3d9490190988e6311742be822306520d7c26c84d721321cc4901445d8afa088c22e86d11f623d9222ec57d1f621362194c7350e82135a111c35f0956088c1ea832909962312194c35f04460f547d8832887ab12943b3917116f60f5431a81ad08b90ca619484ab223b175c88e512580221bac2d44329844612941af832921324214892518195460ddc543512586523ec632091768653088c252835f0652262c7d8908585461d9a7d8c4ab11890ca61af8223094a0ca431a83d5172a45da7cfc5a900210ca611181ad22ee45c45bd87e10021088e1af857d0652190484c82230a123ec43948f9e9f630ca42be82230a120d7c26b87330c8242647cfd20322ed142639c874509ad088e194864106be088c284844d089e3e7c268875122ee361c8894625962a19b4599450984460ca484c863706be15f42848f9f09a21d4441e86251f62248622f81ad12413ec6048808d23021a4c67380889f3f0d7c19490990c82088c3a591770c4b0a8c84245098c4a13447cf42238652190484c835f04461b442848407063e0b547aac2a322ed38c65a48a6d17622a9a284c3290c820d7c2f182230e46134431b90990c86177c25586f9113a38c428488430096115c0ee91a71eaa449415187670ab2434c7d88082a24b217c8df450990824494284845e9c6302448ca90e084470ca432090990bc6177c1af857d09561be47cd84d70e5a38c4226844f0896101c18f8223240a210a111cd23240e0a8c7038222a40f452c714917aa40b426420391d120c20b0c1ee862f013e17f2718c57d09ae1cb429885371f360ca484c86410bc6190c31b85df06be12ac37c889d21c24494421845703ba469c71882a30ece1564869808321be3ec67e28fb11b314496420845f035206b42fe511b801a02147968bb11b6144668928e0322364462194c5df06be15f463d8c7d0da2148c393873f0e6e0ca431e807123ea480e8b882a30ec61d9c2ac87f2a3eb18ec8bb51d790ae2c6a194c57d09560ca28c3c5d7136d0ca646291711a8a0ca48c3855917821d9a8c3d171108617f4239c1a9190d0ca622b844b065211cc32f815d0c6a156488948c58bae372a459c98b082631d2239c98b20be0a8c16a435f8afa0d7c368918922e222cc2ef91870e4a1cf439d8f65009618dc2f1883b08b211840d4819f107211cc0a181ff152a296c53c8abf156e231451d48b3802e475c45981ad0021461e8c49171240218dc8fa81ad13d611842d39186a40312ac2eb8e0c9a8b18b43b085a70fe5177e2ef8d44a3eb46241af917123ea19048fe4efb90ba3bea8ffc83d156d) (ReplayFast.packedGroup 6 0x5ec10f433d97e245dc804873902ae302436e821504a243e40d681ab0d1e120c19e91cca1f340247cf91109e570ebc87c4c09a0123e7c60487670c6644440d683de97e345dc8048f9f0e72055c5f88d6d02c63cac36e821d042a18d473090990aa6156c71e865f1352439e0d490e69e573e7c8048d6d02c618d42a986dd139a3cac038818907b93cae16783dc9adb00347954bf1a2ee1cdc39c81570df22fc436e81f3043a08546b6911d02c618d4421855308ae38f288ed0091f3e444a6b6d0091f3e210442b8b4f14e62bd45198aad02c608cc31a8d6d0aa6156c5298071010e0414873c18701652fc68bb87370e72055c37c90e70dba27343b187bb10ae2fc2804c7e32011446631c91e8a1cf453c39c81571f3e210436e8e5903e6273442b876314e62a4455687e30466235c519835507c2058c21583da9f3f15643f087609f37112c8734f55872e294a66ac21d0db9331631f91d092c30b7c84c4817859e42623fecd0113091cc60fa822d03d1174e2aa80108a6301bc66a43cb979a4762158c3d907ba0bc4157426f969e29cc5b08adf23a62ab2111c2cf085105ee16783da82af058441b815682cf00440b1863482af05840bd86410afa055c26d872d0446493c25581672239055e0bd86410c760584111924f2402129431a80150afa12ac36887230e52466c00381571141088e0bd8641131605842be84ab0446323426d90850e5a4472111c17b1316104c320863b0c8e0584900857d0e461c9c63a85d3236613544508635094645a40b1912482f705840bd924f02ce46220bdc223230e4264950918702f64264255826f0df2421488c426f82c205ec3fe917682f7088c95181610e4e48042be84ab236618d40be853123b5059e3758b7a82c305ec13792011eaa15f40b084db09b21d1c94f8c8d0c6a18ec32380150562059c047925124990f0e8bd8b46856309bc0bd8731131509be7aa8161191a15f426c920102f618d43238015095609bc0b3808f0562494488e42b19eaa0584646857d09b248040bd8635002a191c1378167011a18ec4c582b1172a0b1494c42b189b61d1426c801709561be4158919b000e2f6c40b81f30d924772137cf5502c232342be84d9240205ec31a898b230a3e6c1118413210a058c1e1874b0cb616a4008831104dd0f0e7aa8161191a15f426c920102f618d40b1898b082646147cd822310f220347cf419b842e447a0bdcf550956476c2be8f5502c248045f5863d00e2323495741618afa48047aa817b02c212940cd929f002a18d40be8167011e4a3a0cdc17b02c200548ca8647094a480431a8167011e4a3c7aa91950c7605ec0b084c70786187c2be86d1002e12944c580150c8e480431a8167011e02344b0819b198a088c39c804b04a2210c1b691e101c20f2a8f0cbdb23b10f0e2be86d102f6058400b84a5098e46544c580150c8e480431a8167011e02344b0819b198a18ec2518f5523c22104313923f01c20f0a4b0c99713361d44928831b12c10f0e1e18739251f49448c44e339c660a021e1c04b078548fe5ed813ca32b05ec7aa923e9f3f3e7c1eb51878afa088c2559195230e4ad432f51878c7a4a9c038453180e242148ca417b9eaa48042be817b0e7646cc31a817d00e242148bb8413108e31d2291cecb186105ee95886d11eaa48042be8223251e262c323863b082631d4450817b256e148c29892a70cb64aa426384ab19ce461a95bd1b309aa174c84284a30cb618d42d4816300214a3e2be8223251e01c495ac15d1c794aa695085a8a51f088c9545187a30e058c9478086a30f003c8c352b38d6e1252958c6d11eaa48042be873723661354251863502fa058c03892b1082631d4411880d1f3e205a958cf550afa1cdc8d992010c6a05f403892afa10a45da956ca6104662a6a955c5c51ac14aa68bb92a7a54242127cfc29b1f3d4a9601d80370bf93d5632090991eaa45dc252908523f93d5632082231ea94a8e2658f55a49e3d548bb90990ece4a8631882de9eab19047aa9098a53f1cd43a084daa53b42c41ed524da49a211c003524da49a47c2638c88918e14a6e3178e3ca52306e45be4bc788262f1a900d29113164804317822305be4622948d291240212ac8cad19523954a5e71e9188a523480432092911c714a4e67f8a52a52318bc2be82231c794806948862d0afa2e54491916700224a4c94b9200a533384c43c5297854601c494ac18909054a4e9488641172a426415191fca52318bc2be82231c7a493a947c29f07bd4a3606f89e28fe3169c3f8528b8d0a1a1c0085289880a0ec4918528790ae492a942c2cb07ad48c61eb82e70921411e5368a8b1606411c52651698da213240bdd0b1246201c20abd0c302f60d241a18157075e037a0bdc17b22d14a0e54d8cad14814636255918ca50329fc1018a60a4ff217c5b1527da1620f5a93dc40724630a6c9185279955610e456e5277967a2bac6498b1084df0a6c13782d496e32dc41be838114b949d617383d6a4e70b041eb527185360f5a8abd157168d49be0c28fd2a4db0614059526b8cc249a66498b1ca4cf29ac3e78a6ca4cb2a9c21c8ad8a32b21648ca526382c60f7a3fec72d0e5e1ff2930c3731959497e14f81f0a4bb215c5ae42fb9a962952137c26f05f5481e9038a72a107420c554525b95ae10e4552525985560f7a6fececb1bfa))) (q (ReplayFast.packedGroup 6 0x3bb413381f3046627e495b915d14014ade04d8099256e11ba7c5d0c308963e2c1eb92b9854601c295bc09b013210ac219847113fa0f841eb82a322314ad64208a9aa5631be49578bef0ea61fdc954885715222c2462981bb0f7626fc56f52af806600c437352a993ea0e347c94eb380d2231459e8a6924aa18ec89092a7157a265c56a89cb1d654a9e3c8898b0546104c5ca8ffb129a376c7cf900907ba069400750a58c3235e276bcbe324f126fe4df8d258f2a4462462c069214a217c76b8fb11189058637c84ab1a4a0582462ca6d16922cfc4c889d914420cac581917710da18ec4cb8b3315b20e4c4318f7315824a9c44187d50fae23144e78ed2918b12f44624ed39736100c7698b7ca54f104421592651e7e30340ae816523b211f6161847c9daf217c5368b4900d22cfc4c889d914421d3c28886f922ee18ec4cb8b3315b219c433983930c822c0c440887b0dca3b5c1188f07139f3ffc4874881872619cc338888108763b5c94c88c9121e080415c82bf116a09a44e7801ca54708cc373835b09ba03942fe52998ce63c1a93cc003045a13c4373524f897a1e1436251e9837e1a8a8c8c89703ae31a2852c0690fee1be48bb886d10be28844c88b3f151629b468682030d9219042b68b031f520acc4c54fa9871a1e2c49f88c11f43031419b4c5384060e3436484b51a1a3b5c8518c528377080c1c686c91a1a15b40dd8fa10faa3ea421e8fff23213ea61c68c3b1276428c3c54fa184060e3436484b51a1a3b5c4d98c53a14a3e8419b433b818a0fcc19d49bf912e17347d491188aab29a45e48aa282f70e4c1ca8a3480d315540348c5323d226fc44792790f2e05ec36e919b13f647c28f4c55516c601a46298ae124f21e5c0bd86dd159207cc8cd8c9b15251556629806924f21e5c36e89fb18a601a493c87970dba155492786f923d2118c064919b2532262c32082b3199238340ff896f14f22aec4208ab70bb232543368dc9018a283a94cc0c90f2e27343b187bb03fe2afc54a8bc914b547a68f49298a543218c55a529f90c629e294ccc75251f18ec4505279a312493e034817b0c8e1eaa926ca6d154e2f245a4455580d2314c3d0855523361b7291fc66d1e91155603487a102f6314c8c487a10dba155463a91e9859e262a8b0c85d159101a603491612379478634186050bf92dde3098b76a3a703fc01b518f94fa0ddc54c516f94fe0ddc54d437f86fe0d628b0c06922e945661c68397146d3bde52d83811529314e366816080d305ec3b586cf22c245dc3cc8cb50f3605745e68069108230840ae818922320f6421591e110ae453c5ae914518a530868588c2284df308458d406982f645dc65a879b0f324584034873f238e1dac0c49119113209bc77b916f085645644ba82e706493bde42b8b4f14e62ab45ae83fb8f8a281a137d1e110ae2ab4137843915bd01a68e3876b0df247a4858875102da1be40c186432232071c44c80690856113c22691d3146226844f48b5116ca2bdc5498aaf233a2d7c59d90df10e23b9c8c783551a3a160c1fd8195047608e477b51e98ed647a2900cf9710ae2d3c5568adf0f8a412a8f4d11923a647865b291dd95c2476e7f08a92a3a7215c5a78af516ba2ce43e28caaa32b101c5c4516182f61e3c8bb5159892212540e883c6867b49e45b1417b82ae0cf40bd86dd233622cc2aa90e79316480c95345558e7220344e6876282f70cf40ab86dd13f6155419e81570dba466c0bd89cd22c218ec4c582cf18ea0f5c22588a09c63115c22a800e8aab0cf40ab86dd0aaa27ee10c898a9047217c58a4555867a055c36e817b0ea238c436e919b139a087c1678c751ff618ec45085550a9516a642090d28aab273410f82cf1ff62e0c8ca844f089a00420bdc33d02ae1b740bd8e310df20cf470a873902ae1b748cd8a930e6e2bdc59d8a7516a2273410f82cf18ea3fec3208823101a269c5858ee70b5238dc2aa45a9a32a10ac8b7845708aa437a2aac49b134228c42c185550b52137428186e7163a27ec3378c9282f71cdc39c86f902f62d345aa8a7115e61f3c6808aab1082310c58c417b82ae0cf436e817b1c63084c4c54625a2b2217c312417b8e720cf40ab86dd2336265c72d89cd043e0b3c7fd90e70a96400c3178e37002205ec22a842b1c61466e10e898aa1cf055c19e86dd1c2a265c39b87390df2087c1678c75104620342a5821f059e273487391952336473631883dca33710ac72d816708aa38c642f8e30a32b087c1678ff4a1cf15542d484dd0a0645648a08ce50c490cf60ab833d22ee47348ca9187134e466c87351cd9dfa0aac8b485530ab21d8c10980710fe605748b89258a32b45dc19e91952337248c3169250a32b45dc19e81570df23e5c42b8b4f0f8a1b94113918721ce494c4cf85530ab20aac0f882130ec601c43f9917112e9439e0b2911d0c6a480c8b885530ab201c4873800ca30f156c25487610b4a49428b4cefd055607c42ac876305ee1fca892c4f9095144760b282df07b218d484c9119031243e62b9865e97072e0c0454c0982ae1b725f8c4071c0a497a19ec1570e721cdc8bb8f9f20120cf486f8b5115ee2fc4330868f24d12fc67cf900921be058c5f886dd043a085431a85530ab601c471e90e7134d2fc67cf900921be058c604925917e13026215845722dd2fc636e817b939a) (q (ReplayFast.packedGroup 6 0x2f047fd89b6867b0cf48bb447588560db219ec06924aa45d4846833d03761d1437c8857169e058496b920d08ea426c4cf8c7324b2201c0b182a688eb4b5442b833d0df206ec8468b4f02c24b5c21588830f762ce43a2806921321a6c3ca831d05463b542d5899f1062468c23a8ffaa5af190c96752d58c6e4232969c09d012e2834273851ca38b112c852508d80d206ec3a28857211a2d1219ec33d238926a61518ffb259a26a219ec33d22ed4b4620684d6854f3e7c00787e3054d0cf619e9174a59f156c2548cf318314b3610582a105a94b2e1dc81d709314ade2ad89d2867b01a40dd8745067a1dac3ca909910ae2d145a78af5161212ec84e433d80d20cf492a52a98aa63bf2822c553078b061c038433d83761d149548637229e426415192b70cc2426419e831d054601bc964904502ca44747fd8635080e0b3c2ac889d0b9e20c487090a71ad6115c0678255078935ae88e8d6b00194b262ad8f9f2012059a963c0711d96061c1a552c58c0e01c2961c15d0c694b0688585530ecd442e8858070a55306ec3a292a8a56f082c76a81f10f76089c88352a990ae423657a8bb316112f0616a8ffb03e6082c6778954867b103418e82a3042e0b520ddd2a903761ea44c541bb83760cf47c84b4d93160c7c78d48819ee61a6c5cd8585125e3d5219ed2a9132e06ec8a981bb255219144408a8f169a0cf420a81ad08aa3e7c6b64b4d83764aa43228881151e0cf45e08414867b29c456e8b4d15560cf4846488197b621e44c5880d05463b545ca8880a55306ec8e24bc188ae11546b685590fc22f043b2509b82ca447460583df0d1e0aa4006502f9dfa376c2a990b09fdf1f548174f5596fa16f434fc1b90d3d22067fd89a8837706ec320806911024952462c55b224922060dd8641118a06ec4408f2f8f2a4262440d14f118a06ec31b81571fde01a43a7863f0fee426c231917510c6215c4ce8a2d14e622045489207071a343479790a3066e0ccc2b681730be922065bb8f551101482600e8268a14b42c4875509b8ea6215c7e3899d145a29cc56f909b1522481c852509b95be2ddc9494fefa29e06ec31b885710f629cc82692a29e8f0acc0384eb38cda3d1a4b1c099013611ba15cc46f1d9610ac87541bb918a1d4c03487f7037628744c68a6b167a2c048a7886d0c8a218c72f8abf21362a24101838d1a1a0ccc15f8fa883770ae403488c50e9e14443fb86f90376258c4c48a1915fe18ec5978c538bae1a6c2b48eb318a5258e32286f90c763fbc5308a6710c6397c52d909b14ae258c4cb8a5c9e5b0034796496393e226b44b1886d0ea61fdc7b983892146230449f878b213a1b1c8e6cee706813fbe31d864510da1d4c28887f70df2218c7f78a0912f62ad484d8a7f25024b04852cd0d07260ccc4d98f2f07e615b475c509b97b6365c4c5880d0546473484d4fef9f8e1fdc5f78e5f2432314c34d8eb38faa333e2c286e298a7262c2ec869d0d360acc7f748118b0a1a6a20ad0eb1bc610520ddc06924aa336c15c8811243236ac0dd8069118a1d3c37c917510ae2b7c72f8c5306de0e041c68aad15223e2c225840500de376c1108c3898a727944ce87530a221fdc6298405110201bc3c985531dfa08842ec85d7016a12d41a58399155a2f946674c53933a2a449038bf721463ea2440cc531f1610ac5d88aac8377204415c8069118a1d3c37c92191b564aec9578bef07261d4c28887f710ae3f1c0dd8f731cbe220421e887d0dc61a6c2c28b8a9103218c44189cf0faa3b4a408c069118a1d3c4408393071a215c31c8adf10222a42629d0c3214a2e124dfc8571459220603488c50e9e0ae475988811b561be49578bef0c72215c56f8811137e2a443dd8c52a3973b2c875c3d9214b0f5c0ae92b89d6718e437c92b7255122066d584630df24abc5f786390ea61fdc75986231102273a759c6f910c6118c95d92af17de18e43a987f710ae06ec548920911062ec43ea8aad10822c6c8e585ed2032100c5cd846d031a2df2440d20903762a4215cc069118a1d3c75982b9110231bc3c8898b0546104c7cf8e4721d60f72440c881214a4afe4318a5aa14b1e444c582a308263fec7cf8e4707ba058c79648818c7622041c98381132e4292440c63b11024afc960c99715994afe57e866d15f24afc5d892b4a57f10ac21992b11569416e0e0905b0d4615a484e48818c76220495ec09d01323b5e3518a1491031be495d92af0c76144476b82011e5e12d444092bf0cda19c433988c917c613c443d86e29103243c9578bef1ffe220495e4ed78c763b5a95fc99715a53b5e37c85111dae3f1e4318fc6a57b10ac2198abb2563378c4c542b9a29e0ae466dc85714e50ae666d8eb300d21d3c15c838110ae4a8e7539144a47f16f435150a595a648fc54b42b98df2144442b8a2d228a2c2459c8ed7121e080415c826304663a9a76bd2bb255e2fbc33686710ce64a6476b88c899b701a43a78eb30cc2231437c92b10c72429442b92bb10222b7c90483932545204637c8897218626fc3dd88110fc21f8c5e48a33155a073c66d52bb84621f5c37252098856482476583d71bb60f6415182210fda0d22951d2af17de19844e792bb0c0a21049518aaca5772c6c33d8b091636472c33e9019118d472e58484bd239542962e692b707260e5c50090a513d94ade04d80970df2) (ReplayFast.packedGroup 6 0xa431d8b3b14ea0e4c37c8b0b168e2d4443689a114621fdc0ba8a931a5a080c686856d06761d4c9588fa90856273a19dcb6314ea0e4c19d417580522204208898b0c5a05d43d490848053220403481bb168e1be45b280290e8a05843118e11168e2d4457b8bb3161619849348b650d1a1a3c86f844d225e4b5c3f1909b18e6269a311c1bb16ca38440dd8069168e220433080290e8a2bdc3118b6516a218cc44e926910b22d64346868f21be0c5c3f182a91e5e20c479e87648c672c2c25d91268c4700a40dd88810e8a2bdc5a880c78d0649aa014c1bb16ca3844034874f0a2206ec53a8b65110219845a38b5116c6268451886f90052188c59d80c70baa18cc549914b04060e34686863f0ed61e143c390b102ae1b2496b86ab163a0a5c7f98dc08d571a3434792e28c672d1c2028c34818f2204330806903762d1c5a88b630df22c2c0b088590d3a2d640638a93071a417a063c4050906031c0ae816505064b3c15389a6818f1014241832b08c6198461183d9155e10ac22683810466437c1ad868d031a031c58e4623805206ec034874f16ca22043428687112e173486f83190c6629d45a38b510c462fdc549463386321dac3ba87e322d9188e342868721be11345a386f9080a48c4355839909ba3892014c0690e9e14440dd8a7516ca22043308b4716a22d8c3fb86f915c20e4c0b086230c662cec4a08cff14aa2ddc0148a92928319844d08a311616493c7b9869b173624bc2de8589199d18ce5708b650c6e1a1434390df0fee2c2c897863912823b2c319494196c627a44d08a3112822a4a319c63905520f74885863302ba394a440c881132e06ec5e891bca1f31e4c9544bd183762d944408bd11616426489784070f2a4b7a5e8c1bb17a22a4c5b28069168e2d8c82f838d21f229d282fcb4716c62a4c5d98af70e8a29d4686820310de0cca5e8c1bb16ca22040348b47080a2f4461acb510df2190c84c816110b22d6496b828325cd2f460dd8b0b110210145b28069168e2d8c5e8853110b22d6482f8aaf186a0dbc1c08a750e8a2bdc83ad07519dd30d60dd8069168e30d487cc745202930d6440806903761be43a785111869417e202844b1f16308c6ed858102ca4b244d34c3596a22d1c53a862310b22d6492784050656118c4f489a1146230d443885d70ed612d42ec80b51da60d2c1cc8aaf17ca3892769c22103da4b0261ac3cd134228c41ff816d05064b240b68c3500e12f465b292e1225d22060dd8069168e2f444408ed31eab2d8c320864517b643e2769cbd120be22065e8863b1da60f2e0dd8ac916762b840348b4716a22d8c37c864113162c2c15990f907961ddc80a86f913d2268451887f70a221d1453a83932202220491f81bf07ce1a8c7aa846ca47f22e45cd8c3b125e06e491f50f996162b245708a9307c643e21e5cb6316160acc564886d15c22d1c5a883cb202b2ecc57b43cb96761be45858b4713d2268451887f70a221d1453a839313962abc1e584bd20b645342ee8a5503e602d41b343cb87963dcc0df83e70d4611b42c3842f1eab10c45c543cb918224fc3c585d70d8e12d40f98093014e0f2a769cbd103764ba40ba433b96b21be45a3877715261fbc4f489a114621fdc19d417583762d645708069168e2d445b189e9134228c43fb86f90c8219144c586470c762c2c1598b3b0eee05d4549922b06773b9c5d98af70e8a29d46968203220212d4440833b11722e6c020891d114a24bc7aa866f24f105d60dd8b0b10da05d41ee82c3177e47420bac1bb16a201a45a383cd16160acc5b186f90eee0cac80a814d02ca05d40cd874e82eb0cac37c82b3079a27a44d08a310fee14443a28a75072644044408ed3037e05d423680b5085637f2769c8b917363b4c61d892f032e3d52440c7d10dc6163c4405015934228c480a8402a5d31e44964898b25cf4ba49724bd1837601a45a38b5116ca2f4470883e116c64b9c84c82cf05961034549922b16c62d9442c8b5921321e54964806f0c6e227419a8333016a080c53a874525d218d42ac85cf10621eec3f1910721be35ac113925f010d4ba631881652426269a973cb6316162d941f0885916b2062414192c921f23b2c61ac5731dfa30d44d350f9952648ac5d9833315ee080c3a28a7497a301a40dd8b6515c22d1c5b186f9225a21745648b6513d2268451887f721f21dac3ca82832132061c58589410d8e2f4454950f9a5c24b2487c82a725c6269c2ac8c34a1f3058c87c909925cb0a8c1ee50f982c60f641ee81a90556269c0598635030e43e2971c2a721be269c1548ffaa5c318f488c828325bf4b7c15187e10fc6437c0b183dca5bf0a8c9648ed51ff6269a96ec2f107b11aae24a86ab03ae01240b0853c9f8b00447e24e5385061f8c72952a7a162113424a4bc18026037a19ec3ad042e0a120ddc33d00d206ec3a28bc1254d4b6e25d8faca54f19048bd91a310be2ecc58151a390be2bba846c4b50bad2f0619e8bc1211a468c8a9508d83762f0496d833c97830cf40dd80691782423428491a38f22262c3169084a11b1d143c8898b0c8218b484291a297830cf40dd8069254e1d143208863211a1d143208bc0a5b7262c8a9831d0f224b2420989a8a54f4a9c28452d987c60e2423552d595ca19b457451a390c642365598bb315692f063c892c91316104c18e82a3259a)))) (q (q (ReplayFast.packedGroup 6 0x25cc5668ad919d233c2662cac7220e2e3c30480310042331267dc85f151533a64b885d6998b217c61acb33162a19b427a85191ee6220c21d8e4a9847191c4bc4c1b8cda412a5abc06900521d2430c874b008e2b1e3e286f90ffe16ac4edc6f90f8a058460d49b98f0e02ec03480290e921d2c37c8641131618ec1598ac713b6104c1658cc916ae0dbc1d38c4f19d226e25abc04716ae0a125e8cad707122a225abccc918de089c6f249db805202ec31d88a10c8e322a4dccc0710c626e455f8abb15622ad454a86e5087237cc825823b13b50c463cf804d062241e43b385a10fe52b1e01480bb0c7622844c58647059e322a4edcc2d25311e1e05d806900521d2c3c389cf875a106c26b898a928318ec05d49338c320ecc06a81d318a11e1e05d863b0c8202ec01488a11f1e217c58186451316176405a908a81db085c03840c790be2d4a05dc06900521d2c37c91c701762d445a38b5f16ca1dec06380ed152611d45858b8f10ba07cc564816122ee188c3c389a7126618fc85849339ff60a8c84c48b1918a269c0b2909b1816113c22690de8f0f156c25484dd0dc61eec3bac9d32131188e15581f1044e090c3728aaf233a1eec1aa842b175911d63bd895d0bb20cc443840ed96be2d1c5b283ad12ba07cc23a40c7817600a45af8069168e2d943bd8ae123b602ec0638b3b00522d7c0348b4716ca2d448e387490a221d2c12b86f90c4629540e0839512ba07cc0b0885d15921dd458e878716162f9c07680b5198903b64f48a3104ae049c00d80ed005a2abc458922718760f8418184708f0f07043bd8395195e25740f989e9134228c4833924f0bb22f9c76d8cff016a0f84337834b1b060e6c557477583821dec1ca8caf134228c428886290bce1dd458586010bca02d40938edb20b600b41fc89da8eeb0e543bd9067249e33fc45c88bd206224cc45a8681005a440a311c0bb00d22d1c5b2802916be1d243a586f9076625740f9816116ee2c2c76d83e1177e0d2a063c02901762d7c0348b4716ca1dec3a58749018e2a4c8ee87750772075c30c804702962efc311477594aa1aae64a86238c6e2c2a23acc391c21031e034802901762d943a5885d0c6e031c56440bb80d2495403480290e9602ec31184751f2e215c5a7914516361f146f285ed0d56220a23ac0290c4602ec03491c70e921d2c3c387751f2e11d442f8857169e294c5488b570f8a37941c781611106089c8ba88c50856426c4cf8ddb05560f846f081f088eb453c42b8a5315220e3c6b884dd08ea32546d5478780d200a43a58749238e02ec31187751f2e1be43c38857169e1f14023860902c235c444184dd225245d4215853d118a426c2d58c1d239e1ffc3b58efc8f0f210442b899d13ca28b45a78b3915222ab43e2867106ee441c11d8239214635c494c84dd08ea2c223bac7750f0d220626b80708f0f3e5c8a787c510ae0584441912922ea10ac46284052136376c4cf47758eea49748a783ad0656179c28882570df21f1442b899d13ca28b459c8a530ce219cc7618d711bca210455688630f0e2b1c58492d121311e1e6f9823b1e0a232402b8be3242a12d42784775808e1d3c8a786090cc249740b08d71190633ea3a7d0ef21ee4182355c42b044e03941a980251559188e31b86228d0709048714623805236ac42b80bb00d21d243a5862315221a0c64a8a528d070ee40eb8619008e35fa311c3ad10c62b1c0ba8c388a37256414241bb86ee0d5a086c2ab03e102ee0148069238e1d243a581bb017649548a786f910ae2d744ce89e5145a2b7c59c87c5021a2a441c48ec31ae2137485184752402220c21e843b1082475c7f78c3b1ee622e223ac661228a4a8c43f8601079734f42fe410d90ae2d7459c8adf02c235c48b98b7709ba294c894810d0cc233fa086d09900de4b4420682a323960e6c1ee8ffb034a043490091450c0217f205dc06924aa01a4014874b0e92471c0dd83cb229e1be46d5885716ba35c459c87c51d862b7c5488389220e28b44f2899d1da2428c45c80bb228a475c4418fef0a3210ec61d40bb8a22179c05d8841240102ee3e28ec30ce202ea1e5d14f24aa1be46d5885716ba2b7c59c87c51ae2379411383cb00c24514072920111060e6c23a43cb96ba1f147618a2d13ca267428885e70796220c61680bb8ce617642eb84b509e2247c492891d115e0c0c11b880103321dfc05d88b8879710e475341bb8c6e453c0349255037600a403487490df236ac88c82b30796475c2eb8023097a12d42ec92af1fde3e5c42b87c5180e379456f8a910a323b9c06288b9114a08dc61d43cba38e3e5c42b8d7115be2a4426e8389108247849008aad01ca21fc1ab41bb837645d20c0c17f03020d1219dc863147506ee03480290e9636ac31c91190bb23b2c10b9234818f031c8bb4175842e4462063c63d0c724464765821705463fec88f40298052265c014864103762b8419d874515ee095c440866100d22d1c5a88b6313d2268451886f9161612ec0638b3b19de2e5c7b98ea5057a22e445e88b502ea2a4c0fe85db017a030c28d417580d206ec5a38b5106761d1457b8b631616220401480c716762e5c3fb886d0cc23a9467782bd134228c45708f73118224fc3c5875302ea462219dc029132e00a432080290c760cec014806903762d1c7aa83ca867706ec570806916c6) (q (ReplayFast.packedGroup 6 0x2a62716ce2d1525438e57787cf15ed426e58187cf1615417e16482cf092940e63dd8c429fe70dcc5474fa981de0dfa7c8c21905a926e606289b89edb1eb410986dc99ab262c4398cd49eab16842af4273843609ca0bbc17703b93c1e56c837d154d3c162ec8ab49dcb2a6c753ca77192a28e2752c217244d394e2d285a10952022a6f4c8e70389374631e8cb49b8308647644d3d8ab235ea213c97d058a109a697c19f03520522696c3ad23c933a60b983fe99a30c6c2474cc5801e004481c4c5386de0d12611cb01255a4a0a5c5c98b0f5237a23bac5590ee92d5e1418f9e958f28749698a04941f311c4c54961801e00444a6490f8ef2243a481c62f12c124068d78b3c87a30ee424b4207875a30040bf8344829f03548cb40bb820200da034d217161100a65df8348804b00a4012806916a202ec3a582570df2053c23183d11d9a2d7c5ac87bd168e1db45b189e9134233c446c917f10022e6425a82b5061a07944808903114a23bc773820687a302ec61183d091b31f2437282d910010f4605d8641004a23641e891ee92833f6c52a43d191b2053c4a08069004a2d8c05d80290e921d2c5af8b510c8a262c4cd82b306364b344798ac919022cec37c8b0b15263b9c08b8463168e27a44d08a3107a246742eb85d9096a03144208b1d17ce26ec72f833b173622e433789ab114a2df44edc2370dc926ee50785ec93571f243fc8ee516f90f465498b0b1dce2d1c4f489a114620fb419d877d200e22e405a8cd115260ee40238b0b168e27a44d0914d066612d41e888a503d2089c11c8285155e25645ca89a701fe3db46ef48f3854626a4476cb95134d23660a78069017600a44e7874a829f00944a08b3b00d22d1c5a8802916be2d8c05d87490a221d2c12b86f915c222844d58b590eda1ef40a78a93197a2e3c88387ff095607cc0fe8205044e16ac2d888011a5e0bf418184dd1d9a27a44d08a311e0e325452a8047050a14f41d38609155e32a458e414f96be2d643de8b470eda2d8c4f489a114620cac3208b0b19e245fc3bb88010ffe34bc5cc84b506060c242d881e5040e23b447988d9123a229461d88c1047a053c27849ab95c23e3c9158c23135526e605e834093573b345a38f8f152627a4518894f1dce2b241f68c9b0f0f0d042eb4771831a0712012c069004a45ec012806900521d2c05d863b0ee21e1c5248a870c82231664a8afe8f0f3e3c4e788a08ee301a4014874b0e9202ec0128b410c762cbc3b88463022e2624320864513162bfc4cd82b30f3e0c6c9668157198a2c44462894d135214223b8c8a110c62af4013cc23129d00960128f910176308c013433b8d8e0d043624027804a055c01480bb00d21d2c01389410052009405d88a1129e454a012c0bb0f0e009419d864113161e7c3b8433b867600943c380bb0c821dc667d8771192a38623b8c85f14990cee0128787017601a4014874b0c8219144c5833b133633a43b8886314f2254664a8a3a8ee30a8c5ca8950867718ec32088a1129e0cec94f8c9515fa2b343b88ab492a730742e8859b0ec1254618d92cd0546071c4d482d512a2254c0f9838f1a3d26a61518ffa929f191485788788be3262c439831b0921058617781ef04a9009e4318ac50816262c18d91871351009603480290e961d2405d89b9004a44ec31d8b311696118c08b80270c12253c58940278c762cc41dc80470be2450458981610bda03942f5814909ba06c4013494f931a19044c58b01056633122f8cc23008e055c46283b90c8219144c58b0113360c6c966894f02022efc0a3402593562d5c3e2806900521d2c3a480bb137218ec1dc80470df217c45f78c071bca35c411389bb0eda2ccc58a866d1b923fbc276888301ca2f142158025154d17c631d80470c122b1c3e2846304ae1be4322898b0566301c9578de513b616ac2e888030d36160c16c85f0958f2ccc3b68ac693572d5c03480290e961d2405d89b90c76011c3c38c530c2618245c586f91bca089c5f789aa93771f146e886c693570ee4231811713160acc3cf831b259a0a144ac8b95137626ac674c1c7254126ae66289aa937726ec7fd91ac998b19b46e485d90d3a05bc50749ab93563fec91e4c5396ae01a4014874b0e9202ec4dc863b0772011c3c3864513161e7c18d8de513b6089c60e85d1050a166c4ac876496af01a4014874b0e9202ec4dc878716ae031a5c5c64513352d5e4ca8a250c761be45ab8b8b0c1244f458b85ed0dc613b4277886301ca2b0c3728227178a3e6c5544b8b96ae18ec59a83b9008e1be45c5879d12f207440a5814902f203940b086e31b92137458b853d181617425c5c6f902ae19144c5831b0dca1b8c11384dd050a14f44ac8c1d0ba2166c3b24b578c762cd44ca8a250a221be45ab86130c122c1489e8c5296af1f5c3ea87bb0c762cd41dc804713ba2894288864113162c143cf8ed502ae2d5c0728dc9162e2314080801896af051c0a480b50362177434e86a3097a19cc5c549b996ae26e47c84b57937244ec0148b5719d201a43a587490f0e26e405d804708ba031c4318645198a42bc3b68ac096af26e489d806900521d2430c8ce90e9626e4063804701762d5c3b689db10c6171c8578ac099d326e489d802900d21d2c3a480bb0f0e26e44a088a110f21dac063845d008e3316320898b056633ec66289bd1402) (ReplayFast.packedGroup 6 0x46d45624be58e022f927c0c01f1f0125b6023896c834f06b40d3487790ee36fa469c41911a5464e3839192a4831fdc9204c479116311c5ea52e98c9e266a88ac35701ee03d488a4d838d96360a020c70100813e0673b8f80a5bf1c446215131906e44c24b8c02312e1246644b8918a5771bec96f4d6b82ca35aa4b6c61312d948c635992e891b31bec46c4827904e3a2a2f8c05f0be1431e2269230834f02340d3487790ee431a5d5c75d1755422e037908aa51311349444e958e024aea6fec06f1bf92576387895c98ef31dc74a433d86360cf2920c6df2481421e2c090869c670f347194b7386562dca990c39918cd3aae0488eaa9e07178c7814f7f911e3dfa4b4c4a512d1017e169805ea63f2e6c45c8b7d13b62292513c3b9144d4c767bd84c0a637200c34c846ea633026404d8470a62f1e5c36b51b5821646d2989c66f25e706e434e49db8f92276a978c7c904be1b923ebc43b0fae220a92ec6fd1cbe428c5f388b9187645e63e98f9d84761b9272ec7891cb932963c78f9e821747f431d8839021523b63cb86d525e21b5a085d1fd231223b4767810b199220ec4318abf15762adc5588a950f8a306a4fdc3e3212123b68fe918913f63e3c65283b7131621d4439834506860334161821111d9329652a91fd23122c74767883b15c245e456449fba3fa4624767810b0e9a47c47ce831113f61e5c97949fb82162d7c3a691fd23123b3c8f88f9d06222bdc5a8870519490c46188879713f61b5a188c3bf0c3a20ec0238ded1d9e1914323898b10ea21cc18892cd12a649742a28c8d0ecd46fe58e8fbb96a22d645af8fbb15ed019e26e80669d0f2c5c527913d1d0d45e69708aaea14f087436b4f9d96163e745644cdf9616337c5af4f9d94aa2a4c7ce8ae099bf2d1c58e8b51167614e666f8af684eb45e458541338eda282a085d1fd0e9a22148c4931110761e44442887913160b145ca863b262e20e41658dc50a1e20b43f182cf237e042c6f6861d04a621542a0813302761d9c0f88631016600d2085c8850f2221e44c582c5172a46fc507863b262e20e41658dc50a1e0b3c32380e326261d9c31881ff105a20d45ca8539109e150413a81f1006a429c0599319150a042c549531990c6250229cc8550a720a3a98bc6450c8e262c5c8887905964c52698cd3116614c5641a8dc50b9d4c4e55d8ab7159228ec2458a94a62319143d08c569bff37fc57c530fa61e1c343828a6ea61f2bc43838a5ea61b39d410d828f05160c5412a435d956a2c0457c8b0b14822a6c95680ef06b94c2e10d92269ceb085473a53098afa1b52983c47f0519358e30e8d62a60b224c00583210a5e20d297ec61b25f94c0e30d83b710a94c060f99090a5ff031c5af4f5b8f1e1b5436b91b31eb54bf61df8854a5f718d488c91b30f4a1b5297cc857155d4bde44886170b9a215435f827f03a644644c387b1059220d297ac76b0ffd3e761f18f9ca5e71b5436b91b30432083c80752f1a3664bbe8b380a10ecd4bb64318ae098d3224430b885518d209fa745c8950c363a2a974c6b525d21512975ca8914d63e245254c6991221734634813f1d264ba62a184a3234d09fe44885cd0d7e060c88c81d9011e023413f92e7906a20cc3ca87f492330c84146828f03d6425c112849905a2246235dc321051a0a3c0f5825505ee0bd441986bb092d362e0f98d8aa5c310b41bd8bb497732ee459c5299815e05e406f5283977e0d12924caad16364514922ccf714a534c65978b3b14ce2ccc6988aa0a41b16042bc88348c0f106430351dd816a17646fb514d8e1a29a28a5d14524191d368fe86410e99337e27385b919bd3bce5448a7f150e37c453e4d578c8a262c5ed82d110f11d368fe863b23fa00943a688390e6a1cf439d86f91aae4a0c77991f10f8a07fc9704d57908e31d266accd518eb31d43228bda8e9b47f431d80251072009437c874d0e8e1d0c8818ca5a5ce4a0a3a6d1dd194a47f4012874d0e82452c90a8ef31aae3b3c922514ba29a2d2a3a6cca523fa1d348a589972379455e3fb8c71111232043b5845d14153bce0ff8abe9aaf355c5498a75119e2d626abcd5703fe3bcc4678a5aa29b00948a587412505452e8fe863b194a47c40ff914c994b47f401286f90c76455c92487472296440c9748ca4a49349248815157804a4a648fe4ca5994a455a974d2991f1e221c973d215194b4b9c58e8af716162cec2738ca4a5cf1f1443192e1956e310c5595299941e2b0c5079298a5bf1f145658c43159d49269249188a5af283c44483b10f654b3e58a8dc91665492601291fd141e3b3c941883b248b49145648abd14b6492454a4a0f910a283a954d14f16a14a8e1b9838b1471487e119921ea533218c5af528399922d7a93cc2f504a949ae5ae87c516c949a65a087c5168d49764ac829d009a410a2efc08f0bbd09be5ae8af504de2d9292ac5810f71481e5a292070d8d490622e87bd16b148fe08980b2a46b12ec57b52158a122d1a8eec83b004925860068960998f07cc66351c7a27a324a8ded241157d279e06c83b70c2a279a8d7c863156546b65308a9b255a29fc9308a40904f22443a0874300960ef40eb861b02921afc7ef81a9104d45ce0eb861b02923f7c0d48492a2a707ac01c514d956e2acc4d28abaa29720e4012510398de2d42714c4bb1c5143de52f8aef1a02))) (q (q (ReplayFast.packedGroup 6 0x151e29c810f0a8e26545058c1b1fc230d457b49959de2215c74d4547862214e40878547132a306c53a8707183629d457b8cf5186b1dac39d9092932b26543838e64932b21b460386c11cca3bc467a830b0cda217c28c87d71b1a200c2d88f8500fe24fc4c6c9b30f1925fe21a830308dd0c46188892b952619b444184391cdd0c46087853912fe0c4438285471256282c42b8b5f225e354c3ab492b9256324a2a3d31116be44f476d8882862314e44c68539021e151c778885710be3a6c988883b15320c44553497f9886043c29c898d0a8e3bc433685190fae39dc2f58f8509de232448b85d70cda17ac2768857021e1b04255931d132a031c578831116b9151e60d873d15ee18742a38b65262225fa2a3c86d0bae12ac2a34a0b96ca4514825498d992a26324cad3110eae44aa4c6ca550cda412c788497f9aa6011c7da85450b2e32142e8495b89da1b8a495c66d1de1049686881248eaf1cd47af45bd82ba0f7a2a3c73d0c3a37b4023889f0a8a207436a4539821e2c0429c85bd159a2bf42a38b0a8b7b1f1458545478cda24aa29ccb05262237da087c5bd021e27d44d8896715122a045428a7b150e2a345498f0b0cda1d5a087c5bd021e2d1c59e8ad5224249a48258e66821f39ac2de810f15ae2b3c5708ad312e626f45008adb1dbe19b429c8a5d1b1a220c5fb877f1eae19b42f584ef1736151c74a8b7c8a8f064c6e44539821e2b3c56b85bd15b62b4c570866d2576151c42f8ad906223b7451e4385837a1a720f3c6fb2645043e2de810f12fe28344e48b13161e2c7458b86fb0f8a079c2dc8a0b0efa200c18486730ce247a46904309870a1a820f3c5bd021e2c5c5898b1d0f8a39ac2a381e714c6413473e41e7961e2b940f38309037e1a8c2d5838708cf325452143878e8e011c30e8d1486132c3c58e86710ce62c5c58986fb0f8a3b0c4e48a0d12fe348440188010d321db43bf8c351c960c4421d8a43070e11ba0f3cb1716262c743e2904b1cf9043e73585bd0a8e26540f38b31021e29ac389820316a219b47b989d5131a363418487cd0f961b1c3bf87f90d3e27ba184c713061619b428c8883100633d421d877f1c95043e5988b510cda3dcc08785b90e22363435081b9070a1f343e589ef06121dfc67143859106119c401410f96622d44576885f16920c44525810f01de39ea0f3c845236a2e744ca8e6b0a8e21148da8f850a7230140f3866d0f8a3dcc90c8f4283cf3e1443683cd0c5226845188a7503ce1d4c4ad866b0cde0e143e48b7d17ee1df43bf87f916a747a45cd438586160e1437d8bf710061dac34c847108de0f842158ddb11e6262a4adc6fb1f0a3dcc5a987c90f8e2fdc4ad93230ff22e6c94886a096a73dcc37d8bf71d861dfc83845399cd626547c28b530a7219b43e28f73192648644bb8f4296a739ac4ca8f850b7a151c42291b5079a18a40f3831116a619b43e28f73243231047a14b5394aa043c0778ef083cf1bec7c29241180e079c336885f1ee626447a141e78df649046038ec31f0a26845ac876d03cd26562a385bd16a629bc1c28b35227a3dcc512899516be2d2c436885f1db62fdc7ff8eb90ad613d25a9c5bd227a2d7c42f8b53226616f489e8b350a8e0c4467f8a4e86231d1c1884edb9076420a735c5bd15f22c0457e8b0b160a1f143368acd1257412c73548ff860620022a3c7850b7a2ee42a38b1b169e2b7c4ce89e5145a49ac5a28b5d16ca45143abcf731e85151e42b8eda83cf20043ff8309060616c49ad866f1ee617ac460805d09da23fc49585470eae079c372535b9eae392a9acc55b02cd3d0e37d85eb09de36343eb851918763d0c45c4edb95c22d1c5af8d5187ea3b6a5c5c53124a916f642291b50b7a22145c545bd8b7a1e166a88a908b7b1e1458d8b6516722d3c5848adf228a3a6c51689e50fee10e4649869b26261f5c44187d5187624b480d85bc8f0b215c3fb8b5115c22d1c7788b0b16760fd451889e913422c742ec8f57262621c41fb93590f0a22e43358c3b047610d46c7535999261a6c2b58d931f014d5e4dc8332a58715649618b56a1372be45808aff2136343c5714905811a058c31a8573120a14c432f83dd030e35ac9aa855f002e0aba9aac55b0556021a9a9c6170e7621529a8c85715594d3e30d8fdea69b224430b85cd10aa387c7d7534b876a1cf47395349875a39ca9a3c73f1ce50ba6147828b05d2095289bd13716bd4d1667b933314a54b5e67b8a469bcf47cc76792d69297033406a894b0f56379a9a1ca4919ee2a8a9a0c3bb0e8e215299fc6170e764cda630cb470f2e2d6210fc61711221d0442a85cd18c220d436b800f059209dc10f533d90aa20ec1e0533b8c2e1734005933980923eba47ec8951d16075c1de861b26661d0c0258fdf0296052407f8c8701c20c6422888fc92330eec48c800aa66f02fc42a4edd99ee3b72630c8910e8217346305329862e4ca299ac7c5149d35d64198d7510594cce1de861d1f194cbe0068011265d068630e80470e8e394434981ab03423772998c7bd026525560068011001e2552997c00f136d4cb63de8b02a623221439a9310a6573b9c19d53298e8620b2478c31b0432289a19cc4cf00e1082645c88bd114a23c405e833506720e141044d158a8634542a24c278b92309a993ce5f26464c967ab8b9aa6471dfc7f451b58216) (ReplayFast.packedGroup 6 0x43c0d08de71bee09d61d88845236a101494141a1834245dc0d08167021e21148da888918e2102c323898b059a3c6c13a8b31165e2cd45e58d3125be0eec2f88ae90932113c6f681da84eb043c42291b5111231c44c582cd1e3606840b382751602071c57f8b0516062c2c95686fb19b909d60878845236a06840b382751526337c19f83bd23d50cfe4448c7113160b3478d840b058e3fec16884910932113c226811511d2437c30e8ded10aa458c8988537170509d648288768343059c0878ecf1bee09d442b8a93227e337c0d091ea84eb059c5a78b65228a2d749358c9315ea20ec9a88cf714a609d453981a18342320c1c34167821e21148da91f302ce36f420283b1042a08741e287351076224c944833f0562399c0b287a3190a1b5441584c901161fd219fc21d042a32943ab878f07aa151c42b89a7067e4b8a2a3c99f067e28ca1e2c10f23e621148da81671b7a08741d88405068a45dc73283c482cf043c0b391f3108a46d42a39176941f451455693452295151e39a8ca50eae1e3c25590090dae151c7ad89cd1cfa131c8588ffb0bae4cbc4db844f205d151e449873506424c14750883482cf043c8f99177021e47cc9548167108a46d4087883b10ae2abc2a38a750466215c549883b155e29d41b98e65216243ac490c42b06a9151e39e810f108a46d42a382ab041e45a462a8cb5216239022a3c845236a043c41d8857155e47cc73290b121d6113c22690df04aa15642a386610c6a057432f454787761cf489b8cf714aa370c023930682cf043c8f9883b155a49ac5ae827502ce29ca13ac2330e0e1b920b3c10f23e645145b28845236a1cf40b38cb50f321024875842b1105059e36b82191cca42c403890eb1c8e05742278a330ab2248c31a410f82ce043c58a885f1639043e0b38b1d108a46d4087827523ad0f5626483d5239509d650785471d36151c5078d4482cf043c13a8a0f02ce45da13ac167124209d442291b5021e104400986471316084461849058856241213ac16704ea24824f1cd1516a124865dc883b186a44b2482c66d1db509d642291b5021e10440b3827502ca3fec1588fcf05863af443c4275908a46d4087841102ce2484482883b04ea3a540ae8c3104420b4443c8849177e278a76dc45d11053a5615883dd00de01ac23e8522920b21148da84111d2a45220b3c845236a043c48281671c6b0aac769910d0fc2003c0b183dd21f23b2a505c8571415059e42291b5021e2414769883b141e059c0b28edb011e41c48ee8e349db7059422f800d07b2017c7cf433f82ca023c8388e35067e3fec2418eda9c6b05940598e351ad541c606680fd0165059e42291b5021e2414769883b141e059c8e74ed38fc60aa488641678ab6043c4828845236a3b4c04781670cc2120c765857d1a06275a505cadf14162ab2769c01108be2d5c03691ca920b248442291b5021e24141558ed322d207c4838883b04a60bd417b8baca0e3017c8a44ed3908a46d40878921120a3514106821124aa3b4a76ed24b16c93516155801308223cfc85b83dd02ba25e461892031da5241642291b5021e20ec74d89051dba0d0c1a483b725320f741ec82a30552117c6a2808f010e1fcc0688f11975e01c276ececb081a154c6a291cf02ca495431a892324a1241642291b51dba088423e82d1059e241276ec845236a0ed410b8d45239e49549608edb12461a4c92884830aa63b2a76dc165223a18d41e985532589351692a855b230e459c6a28bea9d3710447c78e9b1d7b21241a14e9b9d2a088416892031bc53a5610b898a9cfb1e8c6d94e7b80da01ac3da4e6f80d608744c34e679d9601c40ae82b0934b172429f4921934a21148da810f124245da68acb5f16b22abc8c98a749837464c51a49a5908a46d408789211076269439a8ca50eae1e3c80486d7042a08742be91cb1d9601c41ea845f0906021c0688d6a934b043c42291b52696248441d8d151cca472c2158e67173a26945a8848b1495269660d89a49cd7215c56f4c1b9cd619b460d8cf7266939ae5af8a55217229d2733c3b71c0139963cc855322ce49446a2854d0c6a05949294e019d963bac1a2821d01aa01c26e1c73b1b8534565508aaf186b19b490049958f32442a490cc750822151c41d88730c8a191c4c5919b18623bac0b28ffb10a2303414d89210db1151e3cb919b06231b740ab86d6821f0c4458e91d706222c740878845236a4c442a38822920b4214901863107b522de38288b68623043c1888ad7108a46d45a88905229e1eec988845d0f2e1d8c151898a920b2cc45a88c1b1cf514e614b84f28623043c42291b50622265429c8b3b0f761f1475e87cf166a2ccc3c78ca50dae40243b087631f8a0b0c0b19355221e241424181ab24d914e642291b5021e0c444ca89a50a7221148da810f0622265461a8d1510ae2a4c5af8735212a3f8268ac845236a043c18889950f7649ac5b291450e6a466470087570f1e329480486d716f61d8c51984d5139a20ec4828aad0342491261ac7f70f921f1c3e2926b152628c44f489a126263f845be87830f024c924cad311132a2d7c2a3845c932b4c442a392408623043c42291b5062226544d2cadf10ae2b824cad31115c2217c2a38ad89257324c56545478f2e439a188c311108a2e748da431192560c442a384e7134a29d4778870d248d)) (q (ReplayFast.packedGroup 6 0x3ecc16683d70a172f5c2ba8017001e142c9554b89821e1ede0b18e408d4f198434286871989037e0ba826f021e2244353883b01be117c04781630f6e1fd474a8e35010e18e488c8ecb13511ede86c85cb1d960f7469f82c72231037e087826f11221a9c981883b02ea1a9470a911d174e1edc35491311b8a1f847d9911901be37f23dbc57b105a3b2c8e587b71f660b4461846a782ea1a94137810f1c2a224462f933d10761a9c22f808f02c618d488c86b121b24b9c3fa875f05960f72353d11d174e1a9c3dd86a90ffa2e246e2509596122d145488a731f12294a6d1cd991e5a25849978f8913ed317e0ba826f021e385435288910c3621546388857017d2e9e6d183229713446402f8b888ffb3cb44b0920f01091aa60478e9b0fe91a9e86c857b105a171471e816302ba3cb4008800f12c2021486f8db105061c043fe417584de043c70a88910e864bf402281750d0a1a1c88983170d4e0ed442a828d0d520bdc41946a784de043c70a889110761d0c97e81750cc21a143439113008a1a94353842b18be4842353ce1511221a9a50fc2d104491a9e18b8743143e4ca42bd8ba71fa60f7c1548fb282eb043c13788910e864bf402286a7062e42541da8175051d425613786a7062e023408788910e864bf4022883b212a3d3c884932905120b4488c509584de1a9c08788910e864bf40228e15062e1d0c50f93290af638f45d3c15d00e20b349384a1f811a02441798a1f07be0f5c144815d04451a9e087826f11221d0c97e883b1c2a1a9c1da8855212a117c88e8175174d425604791190d620c7497346a7821e09bc448874325fa20ec70a86a708be343c31e9119063a371416382cd07ad1a9e087826f0d4e10ac04788910e864bf441d8e1522320c7497386b110aa317c05fc0bf1525317e9a88857233d1a9e0b188910e864bf441d8e150393447408881af03923f4a352c10f04de224439a883b0d4e1a1434390950d4a44c487c8c5f1e9e0bac1788c25105a1e948854c5fa26e057494c87b11bfa01c42e58c5f184944de1ec83df1d960b9c61250f98d0e1cd4448933d0d5243e47a7913385d620ca352d095021e1a9c34386850cc220ec137873511224c0c66290f91e9e0bac3528832a1f3385487c815d130e088c7fa50f98c7a3f4a84ac26f021e385441d86a711221cd497e86870d0a343c8bb87578f1e4022353c83b04de1cd408788910d4e1d5c048845f0c7a44643d88dc51b470b049424757821e09bc3538757107643e46d186390c7a44646739094a263434c4aa80851b62352c6cc4da39b461cd470a88911a1e4cf497d815d0f62261c11189cd07ae1ac48704da380961cd470a88910c364c0c97d815d0162368c4c38143044627341eb8f4f08be0bac35b8832a1f3043c39a889125fa01146878317184a18f418b87350f6201c49948219143e0a22687c08321a6437c6d8902b1b311d5e3ab878f259231f2353c735021e058c97d426f8216043c13786850d0e343c44a86a70c7218ec88c911321cf0c4c95350e39d160ef40eb861b1fbe1cf402550d1877a075c9a750b982fe1262838c895077a45ca6bdc2a3196a1d9a687c26f0cc2343c748883b0991343e41d810f04de19846878d3d910e009a687d2011d21136e0ea8a5484df043c31d91771af6043c31d907104de18e485884db089e11348898d3d0f76215c68744dba23226a46ed84daa0e3043c6bd902f9cca18f488c8cb50546480c8428631253935ee087863b205e20ec83891770c72446415190b91e9e117c9018ffb175635ea85cd0eb1c7a017c3188766a0e3043c31d902f107641c48bb5095843a148a838c10f20e2117c6e89170a0e33994087911d21d6472c72991cf24b2057465a82231ec9394e2ad911900be421226dd1cf0ab618e426d8d7b13ae394c2864d0f96a22c7457b8d0f168d40be087863b02c618e488c8e3d22ee3fee90182a31e37017c1ee4c9f8db60b4436a426f969e2d1464f826e9d7b4d44557426f84de2d3a74dce9502c6447492c80869d2b023404793589c830b7c88c4de79322276451088c6931326244e88a19118d370e2c087b49a8b285c5a34d3186ea347a087c839021d348e18b8d15848e0a32680c15d19bf4b741ee4cdd969e2a4456f8a73211e2ab2176c83510560bb41914c7995d62bb48718a5f209a2a62638cb09168a2bd425d8d2298ab030c0934c358a8615042bb85d098472cbc59a8ae91a122cca5e5cacd0be229fa519cab311a2296a507d30f169629ac38f8aec920b0dc41bc8a568be30dc41ab454795462a9c3b68aa88a6f2d445a38b3b16be2bdc9988b5881c7061407144c99db60f5642f9264878b191c4c587ab1c550e1e4369200867f115419342cd85a610a213ac57f09b5043e0b38b1d021e09d44cb91d684eb059c13a8b11163a2c3c589810f108a46d458b91d718f222247678c710816455c58a864513162b941668f1b153a340453183bb218a37b424c844f11d109d60b38b1d021e47cc8eb41a188fa0f5a0b3c10f0342265c6fb816704ea043a0b3c10f0342265c95481a11076043c42291b502ce071c53f8a6115360dcc19f933318450cfe54d8fe315c5059e42291b5173a068441d8167021e265c507833f070e19b45499015192a4ccc52a438799260e1c999885724090e1e42b8af6867f2a8c5a3866d19ee292499992768343) (ReplayFast.packedGroup 6 0x18e48588e3d064e0f5c0ae84c7139a01c48ca8f6481c7043c06f861701c622443a085cd10aa20ec10f8123269a4c0c342827e843f0904343819f0d7d048e08780df01c61d04091874125ee1a1434386a7043d09067a7913308bd048e63486392535038e08780e3024647d40878d3d0b8a16f431c8ecb0f7201ac4d4880e8247048c071810f048215d431c8eca8483038c087863b22ee39948e5412381c6043c06f86170e8e20ec1da88552696221c091824122ed142e94c8344848316f412082f905d60bd417882870ed2085c2a987b88483117c0b18ffb2231048e07180df021e185c3a383b510aa221c8bb86392395038e06f810f01c620ec2e9812304821a9431d861b0a1644fa352c10f01be038c41d81230482174c69e81130c35048e41d80e30856043c31d812309b5186e66e8b648ba7043c31d85d322ed136e58e8aaf09b62a4a2e9c10f01c617166e885bda4064462120c617008e0efc697845f012209022a5c70719e9142e7018857169e2d14548826f97ee29ca071c83b01c6043c31d8df71d7a09bc5708b65152629541fa907c84df043c071863b1076048e75e88570245090630b8747008e4bf41df8faf0d7a3f7a0d0cb51168e2a4c0bacbf714e9048e56f8439233d04462e084f70ba63582071c83b01c6037c087863b02223b74089c857227d04460878747008e48c497e40e3821e037c30b873b0222038c024933d0226024435a8fae8227038c088810f0c76037c39d81131076094c0ba8d0f0d0a44740d041138222043c31d883b0245038e088810f01be1cec41d826f011a044c12081650166038c66f4241811a024428580890482083c8c1450b898e327c88c426f81be043c41d81110c761cec09181751a1e1a1488e81c905e6083c73d826f0db63814267925f00e10bce68281c884df39ec16641c99706131c04541758c761a1c0b181c88247048c1378d0e82471a1c74d4111821e18ec06f873b0222048c0ba81651c8105d617982a507ae0f7c0ba815d059a1b5a179cea3098e0222091c73b107618ec3db825302461a1488e81a10c76399409190eb0d0a1564729805f223a494a137c5590c7a35ec88c41a184de0bcc19384c7099e1b4c0d0808a864f3fd436d42f39fea1b5a137c26f0db61b5473d822284df131c267808b02ea1b5c0d0d25f0f6905d64e685bd0445048e4fb90df010a36c4796808319c233f2088c83b0e76043c30b804725fa0efc4438111011a3f7c357911d022a458a088c32704aa083c7028965051d037e085810f04de224406f81111b7a10141d883450246112c0d082f3008a4a641ee847d0e8605d2179ce8b20e21d0c02541a19b7a087488c4123880a2e1424981d72531044606f826f021e3854088842b089e112c22681230d76012c63888271b46214c0d087e11a4a17120d0c50b183e1aa471687cf162a2a9c0ea8a4c8247043c448873521c601140ba81230c361a9c6e24123a65e3664869895513ee36c479680ef01860dd4091411184de043c70a80df0222024404688fd05e61aec84a883b10a606843dd87e30a161aa460f450b8e32152c57541a184de037c08882f3021e1aec048808d11fa385441d8853212a0c6444886a50df206842858c1f00be12441b789050d521f3e8a887cf25d51aa64258e291231142e18c916d0b96142a352c319112215ec419850b8d6e4a9a179c319021e224439a86a5184a0bcc93e411184de043c70a80df0222142c35d804b1076209c3fe86a91b461f848bb49199622310c59e4905a08e2cfa285c10f112220ec39a8e8b008a05d47ad87f50c3630946e290b11bd61ec2088c26f021e385406f86a50d76012c41d8819104e1ff488e81111b5e368c2e28fb30a1618e493e485395f246b4580484ba1ee2bb22e2c5c523c64462413c8270d0e434240cc63921491ff634286871b451aee448874312324bf402246a5821e224441d87351d1601140ba86a50b9642c43538ff51d091a9e3d291188d4b20cc30dc31f223105d644883bb0d76002a06fc26f021e385406f81751da645da2bac3d907ae05740b2847d1861152e8a68b3c8a470aa45d641a185521d8c2de828282eb05d4137810f1c2a1a9441d8c7110ae241206fc1750d4a09bc0878e150d4e037c2ba883b0a96186c22f911d0c7218f476581a10a45186e4038157011e14343fa8e350c72275c7658087135244622a5c10f04de1a940ba857510761a9c06f861b0b9617143fe845f001a004400790df2396152a3fececb02c60f7431e911908fa0a8c6738c308c37385444887fd0c36117c88e8ba7106218e431e9119101f0b44291461b9122023c3db819f0d7e18e431e91190c36214c673852304224a323fece350c72349476591cb10624b2422f83231352021a2bac10f04de1a9c06f88910aea1ff4407883b08be067c42586be8ffb15d4087826f1c2a1a940ba86a7107631c422f8163033e20643fe911905960b041ee481984de043c70a86a701be206488c8e3b22ed1ff6482810f11221afc418861b0ed6349463c909b22f637c49754575821e09bc70a86a502ea1a9c06f86f90aea1eec354883b18e224143fe87e118f2426c714917a8aeb043c1378e150d4a05d435380df0df22e245d38574920b2b845a38aaf152629d41fa89051a3115d608785750b5617144b090d312aa4cbc4c980848aeb043c44888311a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11745038b4890331fc433086bd13d22d6459d8b0b15ee2f1c40c802516a2281c37287bd14ea089c58e8bf50d1e1a3418a90de903320645854bc795ee49045a888198e4e20623f8ccb90cc21af48c5885f2432102c4c88a8b15de0ddc0e4845d1db62d242158e41162a1a3c3468bc7130907263308727107a388c58a87f10bd6137437b822709060d54349842b1c0a0f640b281c89973198435e846313d22d6459d8b0b233a2a4c57b82f316a245e434d869d0b62325468042f396b21984393883d1c462c743f885eb09ba1bdc11383550856219c564840b09060f5c1ec8cb91c0a1a4c0b28bd705e5367e6388b1c9a03063c4f989d9818a05c419a46bd8a22276442f86bc93b3347459d418f831e06341ab4537a2d644ac4a7863b1c764bfc1e1864116ce009423186610a6e117442f8b03132227645108b33154e382c5a4840b140e39045368b150d1e1a3469f86e51db62614113842b08860c546808a8b075a3034247828d18ce04d46d64d019d864c8c7ab88a91a0114de5b38b5113d22abc5ac8b3b0a6e2c2c9208a070eda144437187bd19e23e542d888d922fe200425a82b5061a367c2784e418dc613bc27690410dc938ee4a7864125fe38ec41e84630cc24864720885f16062ccc5538b3f162a4b3c6838cf701ee488c7328a8b075e39fe5df8c669ccb36344c88f571cca1dfc5cd8de711ce3c5a732d0651bce394e1028b8e9c8327a45578b59168e2c2c58e917f19e217b490281f301ea39045498fc1231139067ab83409c771c3c1e14e3587664d1a716c7290f69253e4a7912a9c53219c564494f8c76253c8c44e0ba3162d624a7c8a1129e18bc4c5805f1fad380e5859235168d37d6320912a9bd70dec5284dd18f2a37d44164dbba0361ffc6d7c56d0bad369e3948fcc9b4708644c349858022003400789849b3b29741cb8a3c9b2740c46c987fe85e71cfc179422f861608bc7b4846e9afb017c18848c786ee428c7ab8e5f11fa31c446343d183960f42618cbcd186135ae3d2882e97972f2c54d4d61a6ae175a69fc7c91f3927ee0f989fa9a7b1a644014d298e061b92692ca271a4707ac12a4ce7953a0ddc5404c7595520ddc5464c45917a22e44558ce701ea3ee249ec85d1529206663a898b10e620642eb491b85860aba47ec4ef127923be11d843506a91ef63de8c0717ce256c5cc8c45180a31c411d8bc516fa17b4477891b0eda33c499388fc9a33354c66a4d11977e182a687cc07180a20043ff901b1a41340672588028f871f0c73f4ce79876229407a825c806700cc01785ef1391338638d871d14bd337625d8cef0bb607cc662c0b50c152e9e25b88c68e331c645ad8ba716811c667058fa514e11b6e36d8b5b16821c5457846db8e321b6c57947198e1e1c6263cc987043201c2638c66f20592dbe1be8b6e923719bc457891b263a175a634cf5724b9307660e90ec98130c2c90441fb8e0634742eb829712ca17642f685eb19ee3c9c34e80f709de05bc4f981fb13b600120fdc0f509de13b407b8bc30e06397c0fd87c90dc9228e01788a294071e5c604931683f713b407b80f5263e280c3bf81fb0d8d1f3e2dc84e319c61f3c3504c23a0361a6a429c85315da1c6c5a54bc7931618bc5e34ae996622ba46498b0e8923308c57e4137892a04dc24848e991d2125262fc047051130f63968024983f0e9c0238d2297e327d47c989f09203240455e4ba78e2e29ba5b9c05f21112dae5b98b6b151d2e2639f90bc970b34a46d38a36970308641434a238e4e327a4e2c3b9138926a693783d8932706dc72549658ad21a6a48cc4fb095123f63de8b9910020ad46ce4877843a3b2216cc5b9244222dc8838ec30dc60b6445c84e51875214e381870915e1212e18d8dba904f0c7410b828e90330874688480f809605023fec2130dad1f3e0dc8d208f6f0c7414782d1105d1ed61d98e728e331c6c57546db8e222d0a366cb5d0e1e2d12136c31b091e09b416a41578d9a055a10fc21f00211b4e0e58d7c8d7b2ccc68e8aee881b474420682c307b907760ee8fde8d77163461a41dd830607721bfc0ef04660dfa357c05f05a230f2356c3b525a11aa656b8acf159629747f18a968d4f15e42e846a595be10e455645d38bd62a722e2c83701c516f609f80488227044c582457585461e543b145058de620ba23cc5590fd22f4a1f5c29f07b90c9e57083eb14e9090666f8d6a843f14145c0412396162a4c53a8a551f122d1a089c7bf160504463a383bf1445042e448874325f9038e41c80df8216043c06f861701c604447c693330e8217341d8933b0d0a349c23c81228223043c071889501be185c9a081111b7a10141d89289219a4d4c24c834508fa075c94c83dc8223043c07188950c76037c30b883b26820444227844d043e444c34285c108f2446442a86f902261dac9018e02843f1134227842b112a185c9a0935306de087c342911a843f113422784790b8240bc008800f001a3cb404280190e0e4702088c10f01c6225406f887702221a143439113043e090442690c70c7242c2120c8950c2e4d047459338843f171c35690b121ce3404038411181c6043c06f8877043e09043d7865b223a18e48588e3d07ae058c0ae895900e22fc493d91cf0222444a13fc85714a50906087881901c5044e0899206843f043c07180df0247185c44a873b2682) (q (ReplayFast.packedGroup 6 0x402174c10f004a31fc7d7419b8bfa13e4952411181fe0184865819b008e0ee4030814701b228bc6358111021e0094174831b00e216fc2be854485d3066c030804718d60ee40a380d9021e00940668a2f051a289c0f58039042e13dc87d8070833728bc023873309fe150c2df8071026f085c18d8a268223029403089c50362011c1dc814701b202d4635810198ba2ee434e85d915f22bec2f48d6881ff029403089c50362011c63586610d3a2ee207ec20d0d06003a052c0fd00c2011c1dc8147019a03645178365114e27140e584f70022029418a84f909f603fc0408111108503fe03089c5008e0ee40a380cd01b228bc1b288a7039613dc00880a5062a13e427d841b026e222442140fd808e0ee40308147019a03645178365114e106c646819b00e101861dc804700c203f4174873f0e8e009407f874f020228bc2bd841b06ca00dc27c8c67068604a410b827900e2123c2618d150ac214f26eac5810cb1345607f8105020203f41748747004a01845178169020e0ee40238d15062a0bd4142833d041a01c401b84c30aa2449268acc8708c213f420283dd05460aac0388037098637ba517c3b901aa1d360e88c508ac34614254856f0b2a15822bdc2e90e8e03f41b4c025207903fe17483b90af6040c07f8d151baa02d406a812906d21d347328a2f0956176c6fb4e658b82171c64384511c9128be02383b900c20ba42bd80ff1a2a375406a812906d2039429e84dd145d0da620d91d904f20da4247474d81fa0ba43a3802501ca1d326eac57b1a2a03f41748747004a018407283b9008e314499081b103ae317268ac0611a2915ee030857b1a2b03642f2857d1a5915ee07e82e90e8e009403080e50772011c2bd8fdf0362075c0948c6718bb2ee462e8bb91a2a2c6c42d8b0c9a2b17bc26e85d71baa1a8a3a6c5af0bf515ee17480fd00c203941dc80470352072c62880b501aa3924037857b09ba1d345ea8a2f8bde17ea3a6c5d915f2071c57e874d145d15ee0d48e490af602b4646c4c3191915ee0d48e490e7e15ec646c5790a79317657c8a2f9a822bea2bdc01718f50d96106841b223d0ba607e80610772011c1b2808f020a040c0e5930d20da0ba400b8a2e85d301841dc83650396314406a810501fa040c023808f1f5e0ba410b857900e10d9609880fd00c20ee402380d9019a0354094857b015a0d942a084f709f2321c08a83151a2915ee00b820d1cea3174007857b09fa28aa1b2c0ad0986430c038831b06c903f603083b9008e1ccc12480fd190e13fc64680cd107e20f408a40fd8e660ee40238d3700c203f40d481cb010e314427d80d50a8615042bb8e49a1863344038424984920c541464e3b89fe04b62df853e80c30184399812c9a8b198c033412d825a04c2030c3b9025a182430c80e51a8a0d2c20d8405177238440304e058772319a6a2c21b03e61824096861901ca0ee46338d450e8a04c26a2c5fb177217b40308dc9227a35145a843659ac60a34247836504a9358e048808d062a0a34040848e991b0ee40238c510a8615040e88577134f430c87a807092db33c491245fba3ae2c722bdc037022a0834121828a82630ee40238345068e34b41068131051a0c5424384851bda050462886090af617ec643884301fe00dc27b90fa8bf7182408188428af70ee41a2804702620a342428141062a0d1c1068d2d18ce15ec64380fd1c0a00da2bdc4ff0dee1fa48bb413187720d1c1068345080a34b4633804704d604c46b1814118a20dac30c857b04921bc437a90fb1c76388c2308063092e16fc44c853f0afe39222bdc3b9068e0834742413187720d1c135820d068a106420b84051a5a319c739804703ae072c2448ded0262051c4b686090af617ec12388428bf7028c03185bf0bf614fc2d28e648bf732342bf900f22ed15ee1dc834518ce10148ba89a68263011c098857b04921bd403185bf0a8515ee1b5825501220bdc2bd8c350bf6143c00a81149d0b0ee41a28417080a028c20c8c67008e05041b5825505ee39964be8e389c770ee4023803722a6377c242828c934f0ee402387331a6e38ec4d384fb21f634b271dc83707721ccc7398b47008e388c6338d2d1c76092486f85bf09fe150c29f86131c8312ac8934e3b96ca2d8c39990fd051a2d7c17e83150ef61c3c40090df0f764282711c0fd0396377a702c4fb21f502de1c780b69beb1c9c36a40678bae35a434d84ab00cd166e2cd85a70d7d34062688d0a99c31cec3088f4099730c8c17382eb07ad2fd634b8e551a392f1e20d888910f1253e44388790c9e2f6a3dec3b5017d059e5af8ae103821a5c5a88aaf06f627a40b38b6311421c0c00d894f1616030c3de8a931f1e2d624a7c0271f61059e34b85e70c82059a4a5c6410b8910b65578ac90bce10b426d48199caa33da3f8ccb50dba087410a900f0d7b15cc03845378c82192c55c866715750bce09585fc839345ac97f8537129e07244d1912a839344ac6fa8537129e1fc435e871b0e3a1c0c37c82f31032106c5e381c920ee29aa0e4c41b1296462c42f81c89297106c1b783831cea39cc51a894b06892f1e37c83c519c1206635e86f90e061c7438d82f32276468c42f8a8b06ee462c20581c885e72d4453a934915ee467417946bd8d7a1fc67178aae8d7b198435e87f1083620648c5885f1b6a2bbc53683810392) (ReplayFast.packedGroup 6 0x118642f8985001a003c0088861128a11848dc9111145f1eec40e898a88c3444423089570909269e208930a890b0044007800d2372220c430885f085612144a249578022003c006866d0cce434c4a2884108be215c4cf886310be2524242d2b113091186230800d0022003c453911288c3284c6b68011001e00344fb846106ee255c4d74461802200340078b7f1f8a437c4d389571b6211844a28485107a122c86944859426437c008800f001a009442b899f13160c6c3208a2f136d11864fb89571b6200340078011006a321c0318d9908c20ee41f08333066a07cc05a8285090a05024abd0df0022003c0068957245d11860078011001a445c4cf8d990772269c4a290df006a018c230886312920f5c608898a9027063c34e4461869a1184215800d001e00444d3894516fe3f1486f885f130a204c441866d21a6262c41e881d132e1fca409d0df10be26143dd881298230c6c1618284979f17343a2854296ff437c0078011001a21844a2863b2221096e397825a945f0044007800d006a018c146828906de0eb41dc81f313ee347c6cc4a2b8c82038a509c00f0022003450990df134e25143209110942720dc0718a13134f218486f496d992a36622f9c6170e8217ca414c011001a003c86f88631292117c42b8861133e10544a248138022003c006885710c6267c4a48813103b01ac151907890270034008800f10ae21844cf898b12891ec64468dd28ee7217c4c246f588720d5c44180e50cc21b8c26e85fc8de718540238ded077e0774047808d1f5e20a471086f19a460a3a341c6050a0217f22dfc959009a0a122bdc7731eb115de2be8349179a178c32c41d99f5e023c72886bf030607622b0c0b501b214d62ec8b0a8a4f017c0c485268a5b017c0c486dd0a4f15f42528fbf00e114163368aae89f72184557436387ba0f5c0d28f4e85030a04719836289cb176c270caf509762d1223fca9f08722b421b2ca43161e33fc567433d9c660d5219ccae1152640fc5b242e995862af46b88abe855b217c4308b2484db275c67992b6848b1df482942258f3e2f520cdcaaf1a6a2d4209ec21d00e104e627084e516fd04de24e84f082631b1c4008e4d056a096486b412d8d12432a088c87908262f52080ccc70bb503f60d58692819723c419c4061808e0ee412480cb0c26186403040cb8a8634bc27d90d480c3018402383b9049200e406580fd00c6072c080831b144e0b3c24c41018072032c02383b9049203f4031844f055a01846f6803b0dea1bc460e853f0ed2463207ec28d05160c6c11240cb91e220fc02383b9049203f484f844f019503f6478883f008e03f429f84ab0196175c0e340fd907e0ee402386f3179e0a34227831b0197011c08083b9049211840e581a90282021c065807101fe133c6fa8cb51c71018601d80470772092401c847f09020a3451380631a5e06a430e86190c26050444c80fd044a03fc0309153020313ec263853e81ff01c43d58db281fb01ac10c80e120aa1bd429f403b808e0ee41248039064243f45138063039600ec03582d105860b3c10c826d093234bc0d4888d0c260504070905501fa1bcc29387b681fb14fc409876322ed00ee023803906420ee487e8a27048a00ec0e58071044a01848a984fb098e14fc07e83d1093206a40c2814081fb20746fa40618772032c711403b80da01bc2e48225099e1ec4282853e80730ee4023806101fe03f439982491a6e0404038803b064243f4513811100c6072c0a080cd007213ec8a941118b9238ec3f2857f105d00ee07e873300760334098403b822203fc080807101fa0ee402387331a6e092409b8e3b007613ec09641378986022c096403b822203fc080807101fa0ee402387331a6e092471d803b025b021c88b899e807700ec02380fd0e66184c30c8d55183a2462088c0ff020201c407e83b9008e1ccc69b85791c0a033445384fb098614fa080c0fd0e6604da07ec0ff0076184c30e83b9008e040420d812d01fa1cfc29a852d0222269c03880cd0272085c19e83651c92489c93c41118772319c20d83b90272044418a848f05ea0be4178844d050a07cc83c819a822303341b288a70272106c1dc8111027a0d0c04787f303e609e4247844f033625e42a887608337382c93f896d242904f609c841b077204f413c848f016a11842ec81c68223476413c848f08a6304400840fd8202106c07f803b0c12184c30e80610772011c07e831b062a01c470280cd06ca229c088813d04d6210c229836c81fb04041dc8c6701fe289c10b8071041a0ee4023828d0202106c01d80cd0272454c6b180fd022104b607f803b0c2618643a28997172236a42bc8658820300ec30e86090c3201841dc8101016a377c0d88131004a2ee472a869c8223130c00884f70259040601d86130202176458441018bb2071c90b40fd84d603f412a40ff80c20ee406a81d11bbd03f622986d2814b0ee40238d25051900e61dc8047104e01c41dc804706421724710853f098600e201dc0610772011c0a38c6b145e271405a80d9019a06c40e580a501fe044407e819b00761584080810f004a0ba22b0c03b022201844e281cb008e0ee40a380d90e6638b4124801114550ba67d78541186a15dc4138070807701844e280470772051c0668c6b145e036405280ff0222072c07e819b007613ec17481b1016a))) (q (ReplayFast.packedGroup 6 0x19c3c88b6505061e4c3b5883f0fbe2b8442d8b2d02ba09dc3b482a910e20fd454991cb08be06b431a42778fbe1e445b2876b0eba40a488691da80cf096c41f8aaf0e5e1f7c5b18f87105620b457082fd06fa019c5b283170d6a09da18bc94515c109de3ef872f04b620b418e807100ce2d9441f8aaf16c63e1c570837d062e0bf4415826b16761d842ca843f001a05545db842b0352067c235846f07ea07045498a55076603546ef40678fbe1cbc12d882d063a20ac135883f0ec215bc21f8071107a019a12dc25b0f221f7c3b0888d04d620fc3978b630ae22bdc21f882f21920bf418e859700da09dc54986bd02fa38f422f808f0c6509de0368bdb179a061c13b83448c6718cc4c58b4712d23d7a35ecae115920a0496c46338caa18ca2cbc25b0f221f7c397826b0ec215c421f882f063a1af22b8c26b107a2c7441f8aaf16c6096c4468ae106fa1e443ef87630e5e019c2cb8a55008e15c418e881d05860a0462c8c5e8ae32c743c8876100e2443c2b8856f1caa207e681853e8b5f40ec59645978f221d842b98071103a4b845644067963a2abc035806714aa03bc4c585ae80cf01ac0238b1d16762fe44c58b0b165a3954033414f80da2f6c0a7425b84d62d9444e825b0ed61e3c14187950b2e1cbc190881f16ca216c59690991616176443880b51c220f84696815d07ba2a4c4ac8a271281148626d885d085614822cbc85b165a4264295ce03224d096e135825b044e0c843ef872f105e20fc5578b63107a1d8458e85951e7a00ec52a8383195914868528ac884b70c843ef872f105e207c12d85970b9e1d8c295852121fa0a247af83ad12b1207e3ef8793105e1ad62b7876084d709ac35a826b1116207c39787df105e1e544b0481f9116207c18e8954928b2abc7278ac884d7253418e87df0e5e09c4135825b128a1d843c88961a23240f2138c7930b9620aa135c83f129a0c8418e827104d62f545b182fd155e2b841be8b651c9e2b244aa876b0f264b1c8ed49558fbe25543b04957907a2c724a6c94d16c52556730903c929b1f7c397882d10661dac2e6878f168e2bdc3ca8b970c9a2c2a4a4d0b1089e12524a2ce611d6d24de0eb861913891bc63a1861510760114378828c92271dac3bd8dbf16c91f9e3f387e50019132657f870f16090e7e1cf84c8921318640238bce849f07ac12748a7805e00c41ac89b490a30ee460748298e7e30a23cfc6510f551e761d88773912a215235dc7970cf71b542be8c568ba31fec23845678ca2322a26bd32d160913269a18b1088c3118436f8bf900de3f942e884c90686135c168804910f2211c7d744c98dbe2fe403785d11c3e21347d744618dbe159c5fc80d30cf6118485b821106860ec43208e550992212443c44c98dbe1e7c26489e28cf71b7c2b380db1fca131427b8bf90cf60d0c26b82d1009221e442385408cf713141b28e1f0a82214464591888acf3f941b28345069219042f28e1f17f21954262908b0422214423086bb011e05ac91f44858122117a1b2c56712962224443848506c917d62fa888286cb20ec41c867b1caa0d923aac861163919ee72a8ba3240a19ec341c861153d19ee245860f90c229122ffca4b16a22c4c552848b166117d643087c5164d159e2fa894b0acd17d620888790b0200d400985a9191601c47e780af211516a603587548acf104443c8581006a2ea41638bf900e230c40c381ed0c1d121620883b71fa20d0c1a285c501aa033420a82c300e212142c08878890b10441db834501aa3f442e280cd082a0d0c0f682c3111220ec242808d055e25e42308071011e22142a88d5f0ec112160b48cdf08be0f62230c08b0112021c5094415882242cc79f42bf90c22b82041ce51186900d6208887917d21eac3d6817d179a0854158401995ca28fc67b8a98801f2bac3b68aee801b437c8888011001e00342b3800d0022003c00c8083114e27dc2308f2d006a25341018a131ada1c5c1c6886d126e244c1e6808482830cdc1998173057e17d2042c3330d8e1b2419b8173057e418a01ac85f130a00342308011001e006404188a713ee00d46438f7f03fe25242058be910c2251495886410c8e11ec24089b701c205044b640198b5202140078011001a118c3b9801912c21e5c24287bb107e1d8c22f8861128a280c3ce8415014112162318011001e0034242886112ae251431d8fc480331dcc006800f0022321c2d480850bfe284c6b684611e5a0e4c231893712261c5c4cf8955121226dc414848510c219844ab89451f8a1a0c86990190cf626bc3ef801919ea3f2c6dd8fff1f0526be242895718223f12414c00f002200342d480850ee6118c3dd883f1051267e006800f00222ecc4db89098022003c00689088b53437c2d4887f133e437c2429110933f16a443e90de8b530044006800f18ba26bc2d4800f0022003486f8863129221844a28857133e217c4c28b7f1f8a19b4517888298bb284c6b684611e5a3174041839319fa437a62ed0df08c23cb45098d6d0e160044007800d222e267c45389f7071a31746d88bc910fa2ec262ec00d001e004486f8861128a317488b899f2452252432291c498bb1dcc86f4c1d8f2e3d72230c46121bd0896112811088c34444007800d002211847e288610c762512414c861128a20a43cec79d1c393046008800f001a218c4a4881d2231) (q (ReplayFast.packedGroup 6 0x216c53941ef9cb220fc1b78e591cb6112c4208a63124e2994177896103de257a4b0ce5b1cb2112c493836f12c10bbe177895e92c329944208a6304a2257e1b680e512be29d2493c94d14ea396472d81ff14b6249c4b08cda92db132c36e44db8b02017c26d4961911a2d32493c94d1cb639641b7896d12c207fc52d892714e64ac453a885f14d925864208a6714ca298c4b6885b14e607fc52d840b14ca198c7048324929b295c1c78e5b1cb20dbc4b0888f12990c96247927324ea0c924b0ca3503ae25844b6849709260bf41658325204229d44b68a6f10c6296c205883f14e629ac29187030f8a4594536496d88964afc53a4961946a075c4a688e391c62f524aac85d14b52536539892790ae29d2471c41d1ae515de7a28a030aed234634e89930d352276842881d0b4225a222dcdd510f1108e211845a8c1b222420d860d191520962b3805f129d2066540866d1525202644392fc8b5f165c2d74807910e253c3cf84230f551fc620d8b91103642e41a247bd81aa0e741a24007806a1e5c5f4800703121fc23cfc79f10f11ee63d690a68f27169c349413d827a0d0a3aac3b710491af6249849905d60c9232bc3b5068918361d886068b5f1e5c5f4818900e20b3c2968f648b2f15cc2be8c1c8ae3183444893368acb25a42d087628a931f843f1800c89f71bec3e38ccf0ffd1216047848482eb2d1c0ba8b5088cf06642598b9a833f1e3c14187910ed61eec3f1875b0fc21f7c4038809101600340d2819f00be119c2a48b45169e159427d8a91169e2d140cf849917ee29cc2b883bb16c115c62158b45169e2ab4548836f17ee29cc1dc8a53037646841aa80e7044e1bf44f28a2d02da4274363833b095607cc5848289008a18046854565955a0f7422c8c01209a29ca2a4c85722c21f8c3ad87e1001a069478d44fb87ba1162233c4572362115c70844618ec616843b3442d88aa402a0efc17113e507764688ae082cf1d1c2308a9308ce077c58588391076184499b88851112152441b8167008e0774047849e82cf077c58586110e8e20dc2308a93266e2224570888510762abc41c8b1d08ce2cec52a84fb02ce10b22a4c461017d13ee59d85af1639077e3de85d50b8a175441c874708c22a4c2338e5503be2b844448ded128111863a383b510722c7423088371bda20ec42a8a55155e184430b80e31031118641c8887110a13ec5858837107618445a8887508c113ee1b28ac9106e17540718e6c83bf1754231883710722c743a38a9308ce47b46f688851a861874023874722c6377400a81df011e143c61a4467910e185c99b41318df64c8c3bf813082ef20e42e286570ae20d9472a817723de119c5668afd19fe2902233c8610d7905de2e2865706ca05dc54182bf90c22a4a0bbc83710760afc2e2865708ce21d44428571174605dc3a9889d12890efe1ee83d7034a117a0bbc3bf0e8e011c30e849f011e024422f8fdf02ee0f6224fc6a71f5d0afe41d85c5057e2bec4308b0a857f171415f84fb153d0afe2e2857108ce195c4428e55057e2b4459684390bea3a2215fc7550ae20afc1e685c508ce195c4428ba30bae12ac7ab8ee7180a395443a887306ca21845188b5f16b2165c1f8849f0c56053418b8d9f02a2238c45685631cbe19645a3806b1301127e2b2849f1172249c2a485b119d5165e51889e906e217646b09091168e07cc39e931688cf165c41d883908ce2a843c98ded106e2ba2233c94d0b8a195c1b28597107220ec4aa8ea70b8a195c1b287b908ce2a023dcc5c50cae0d943dc8a3709162a4a3dcc5c519ee1ee24aac5c50b2e20e46f688371d2221845738b0d19262c8a4a6c597107220ec54d894d1bda20dc90e494d95f233dc520494595ce218457b47b3a6561ecc2ec489d855a2fd45af483390c22d623dcca4510c225023d9c76b1a9e358222dc45b10f11e4e96b8b0e8d7b2a0c64a8a448d6b2a6c67b8af88c672cec5708b5f0b7235da2cbc5c51e6d15c62e286570776102c6df88890b02431441b86590856060c24c83210ae2165c5968f370be9165e5d085c51e6e165c08b85c50cae0d9444488371b7e160420590c508560eec32c818309320c842b885f523dd165e2cb886114a9165e2e28657111220dc6df85810816431421583bb0cb2060c24c83210ae237b441c8e550b2e0c142fa8af68b2f17d458e4571964621845a844e58c86038a26dc3d9232a05f403841db992a2c020c0c18103b50c5e15583dc84d7418406c90c304b713342f2414f85a20882068c26b164101a641b84db080a096c01c80d1029e32d40348e11062d01a63b580690db602d47088af5168a3b840f991f889b703440a78cb517fa0b4492a441995f621a455a431789ca2c22178c44f07ad09de7de82f1040f113c006414f80da01ac20c80d5220a1ee2068c0d1040e09dc0a78978840f106c4468207172109de439827684f309e424c4277875a2ffc10d87b281a3106c1d6887304ee319c1a180d1043625e45c887b284ef106c1d6834504b6433a135c70f164d096e2c0808a81131efc5ad4087810e0222045c3ad1c8a430c440408981160224006406780ce1e445b28e1100ce096c13582770e5e1f7c19088330b561e4c858879116ca0a0c59d883f10b62cb40ae831718da1d7421f803b221a0f6c41e842b09b50c5e5b2885b165a18d4330869a84ef) (ReplayFast.packedGroup 6 0x2a444ce866102da07941b08aad06ee341c34e869b031e16c472583f1057634c44f9436182ba07941f083170cc2167a0f2c66102ba0d840f28aad0b3f167c6058b1b030e17b42eb8d1d01ca12ac57a80b31705079651689e516ca26740b6837703ca3244683869d0d36063c2d889f28b3f05742169295001907961c484392122341c6c78c2d08da1bbc0f281b91dd10d8692c8317055643740d690b10ed22b7c2cf8e310102460c9808aac848332d40ae824103120c5a120ccb502ba2fec3cd87970cf6021c02f81870481093e65a815d0f361aa43ae86350f361aa43ad8cb502ba1e647658cdf0906003460583610b4636d47c58607179a093c1d886cf0dee210a354c99525810d864918799196a3b2c8e58187068a0d84242467b8ab218d40be816500e21534043412d8c0a04b220ac18717f2190406982c30829195e20d8879030e355c3d582d112f216045c990870cb111062208db9110518862f585d70d3a1a6c14b81c30b0a239448e84f28c3b035499045ff85d64332299c1710d3914be5788b4b0d2e179c8e3437386e61c0475a4505880a30e494490cd093101ee7a88b5d106e01ec0719010892b21845af4477a1561954645407b96be21843208b2680f301e403d87d8876b1d0c1dd800b11260c8430886f1012235d21a3c3b501b2465c40b83468833215c7dd43c194f610e454943bd9542141454e439f95c22cec53a8e8315ed0e2e33686a086bb09fc4a5917685eb2b6442f8ae085972a2c157c85f152509fe1568b5910ca2cb213ac2f504a5076e1808ba71d8d068613f8a5482f305541ef4109951a253454340199076068416580190e8619ec3a0804b021220e44f382750e5605e40ed82af05da19dc1cf42cb85960d720d0c35d034200643a0874310722e1c5718a6115363f8c57c435d834200643958b01170e0064395883916a2068400c872b160204240ed87410e86012c33d89e712c209d2084c1a100321cac442810906ba2e94580435d821222145d282cb834200643a0874315c6298454d8fe31b6d04260d080190e561d0c084817914c22c0454d8a4114fe4ab41c58359107237fa084c1db00321cac1658839021225845a842cb8342076c20c82cb00321d04395874310720ef452c8a9506ba29da1dec0190e8220e43a183bd14be298c6a58a34877b00643a0883904660ef45728a7d24c228fa1dec839077a3f8c54043bd80321cac3a0883905961d0c37c820306e635bc51d835d93be2e1c35442cb80321d0439587430cf629a45758b3d154620e47f18b108343076c165835d1c2a06821aec35d1076076c41c8e5502110d7600c82cb110a0d72165c0190e82076c4a282cb17660d9400c872b0e8619ec41d8900859720ec0ed80190e561d0c33d8275073e20e472a8e1505da19dc165439f94ca2a7c5918b2d15a2423c541435d8762106c3f88878855f2b3c54e8a631626272c55b410984ea2e1c08441a181920682084c0190e561d040ed82750212395c748410983b600643a1867b1b7e1e4440d8b6d077a042213ac83900321d043958743055e05e413a42af80321cac3a0921d110a00643a087430df219ec15789c115d629f452f8a0515962a641b98ed10f650abe00c87410e5619ec5d9927684eb19ec8af8275120246f464982ae85db2a4c5a38ac915c2277c53a42cb96222adc157ca81159e277c531427595d629f45598a5f13be2b2a0edc0190e5628aa0bcc8852159048e047808d0fe9045656884331571043e05980868033043c3d48bf9131619ec3c88b93003205dc0d040198cf6043c3c887a91726262c41c8e5517f205e44108b91030e060c0be805f0f4e1dac4428837107604541a28e1f0762213c19180911f5e006208ac1a11c7a32e466f83dd08ee113c157885500260454310861d055a47ba084c2ad024500de0848036834342d45608869164905e60878b91030e1ea45fc898b0cf61e445c9805f0f4e1dac41b883b107239540bc81a10b521d541a286570032005c024884f09b23a4a0d0c10f0f522fe44c5867b0f222e4c3b58275034105e608787a917f2262c41c867b0f222e4c72a883710762e440c3818302fa017c3d3876b110a05e416585cf003209d441d81db09320bb20edc83710723bcc72a883b03b60ef4176c485252d076e05f836f107620dc1e08905092a10ac8a381db149500661b28755068a195c1ae839f0bfe37c400c42cb821e1ea45fc898b107219ec3c88b93106e2e440c3805f0ed6170c13a81a10b521d541a280170092213c2878540834320dc15681a084eb05dc8c4417990722e4c72a883b030e060c0be805f095609d463d852f0a66005400b88550b5202fc0bc82cb02ee395a0bcd33302f2175c35a42cb8782050c08a81a9252d043e44288790cf6043c037864f0c8a194c2bc82cb178e0bb440781670a55257e80a8b0a901f0d943228e568597221441c8e55107619ec1658dbf1cae2d1c585921126664052310c80f0c410b2e0c482ed02ee1092087c88510f206240388bdb215e0b2c41a810f0c761ac44af4961962619dc591410f910a4c5408786590c22257e42a87359cae02fa087c8370c82043a33dc7a10e6a221433d41798bae2902057c4110c160f7405781790829253653e8d0914fd249e0eb889709310bbe39b8e7c83df25340f781ff14b507be4938a651cb6396422581ef204a)))) (q (q (ReplayFast.packedGroup 6 0x8cc26683b7207a0d9468b8984876f0edc071909901b231347e844cd963a0dfc5708a7510762abc5a88a5501de0de469a437f90720dfc1ae860d16ca384492b8b9286ff2c745a88a7514aa20ec1bf8aae8757421484c43a589563d121c3ce470fe502fe05f8225907220ec41b8af7163a2d442738aaf1d7629d205fc837017e221c1d540bf870e02fc3a0835d044a2a4c41283a523fa0ec46de84050a0a11f419483dd05e2075c94c86371b350e9605f874116be0e1c5a3822515260d744128b65106e2d4441d9243142e07cc4268eeb0c921332176c97d062d089605f874106ba0e1c41b8b5105da28ac1128e6d13090bb653a8b5f168e286c5b240bf906e2d4430b80bf0f3a3a2c1d282ed15250e1e30b873b070e4cfc5bf80be870f1cec41b8b5114ea22544488ae116be0d7418587070b461b5c0f9883b155e0de47fb42ed94aa2abc53a86df05da0e1c2878741112215c499f8b0b17ba2d1a287cb6506560d7489f85a30e7630a426642ed8656143c5b2888706ba4cfc06482ec8a1f1b7c921898514ea0cac287933f168e286c5af87410ae2349a287c89503fd13663b187670b42157209dce6d207a25144438476817f185c42a813b08aa04444a7898510c602fa22ac837075740f431b80e287532184591413b8276185c42a83ab260620dc05f83a910ae186a1d4c1d9070f08941ae41d990c626120a7c5a306b904fe1eb845708aa003209dc05f009204fc2e085c70c2e04ec41b933d107620e40ec85410a1e129c0a78c9f0b461e7c6e1414f802e017c2d4814f00e20d241638f010c961ebc4e98363130a21748ef41d9906e017c2e3838703b2196c2d1856709b21abc92a438780be005c26384c50b52053c780834883b320dc0ec864b100e31ea0ecc5c10b8e076467085a301c639ec32e41d98f5e49548d3855d13a504fe30b81d9106e04ec03d861710aa0eac981813f070e186c1ae85a322850e1e09f805f0ca2322c1ae413f8c2e215409f83870d7e060c03885bd0a8616342ce85a513a60d721c3c61710aa0e1c70f83a9106e185c42a859b022218ec39a459b8276185c3308855240202fa1c3c6170b3504fe30b8855027615f42a280491c3e0ea409f86bf0c9e198441b861b070e02fa2cdce510b1b185c41b88391f5d04ee09d801917251336071903c82772e8430b8741112221542e684cd0bca04ec74944cd91221d0441c88371742185c42a85cd098a13342c685f3027e18dc32686bf0b36024404686948b3743642cd855d25ce1fd440582c10ecd16362c680910b4a43625d0c5cd11221d0430b81d9809220dc41c81d89727171481e4b8396be32ac59d499393262c725bfc79d15252de658e8fa9155d040608086c8969b20dc5a64b53a4822d425a6cb4d248211745a84b4d88ba2d7a589d26b169d0ba6712886305d1089644382248c6718cc57b4b0f8fbe1d8a574c6c1108a38fc37e806716a12b8e5748ae315252ba63fb8463108a18ec4c588a1177e422a571c76d146227a41f991cd171d2b064ab8b509533106c249834294d70ebc6ec42b58ffe201415a82dd115129a63368ae094bf139c5654a4197f210845fc821d06922fe410e86550f56178c36e4a3f8efe2e3a2d6c6650b5a1a6a517cb65168e380c69d447385f211ca2d7c0070b5d284e52280c315f5252637382e30dc520561ce8fd0839f073c44b88150b962522501c44f02c60f624fbc08b1a5a061c32f49e58d1e1a3400649e3905a37143fa44b1912e1f9c25887e7001a0c64416445188a2114c00649df8d361a742b58cb6936f1f1c3fc8b53135526be3998024933f1ca4012499d8faa2fb2428c1d7112e21423b9c5d90bae3b9c7f643a5874a1dca4c2c83713091a7e339869e8e231c442dc866d209e17ac18486a10f9e1f340dc8c3b048926564308ac89327395464949859592395c071864123f526060eb83a3092d25168fe894515911bd63e286f492c3395c3209174929b45d44a2c63b1cad24062c98900920b16e465588052062240616e8c3a91270c842e68745106a22163c887a10f522e4a427c7a11d8a208610c8bd490372e6c7dc8b7c902f02d4087480f8efe394a3f8c67320011ece05e833688cf1b1c36281fd08cd0b6637e82d8845f0de4117479ba55e4c7a098c05b02611e6637d93268de74ccc37944758e1e11d219ec34d06791e3e3ef8c1882cb1bec69f40d39d9e0d72043c0d3010d05660ac808682bf057c04340cf819e021a066c0cd010d03860b28086814f029c0434015802a03820b4c01502d1004e009816887230e447fc475d89fa18242fe475b94b62ac48788ac28eab011c5bc472b8cf240b2367c85b0d6b215c59646a58d4a2d921e0c3c114ed1aa605a80e5028d19ee3838d888bff1f145e445a38f2e093c81e4493893217fc249415b82b6021a1b0c8632351093e3cb81e523f9090631b85c483cb1e6c0f281fba13217120f2c79b22320792059c0871a8602ca0f2c1e5246e0d840f2878f049e090465a87990ed634e443881fb0b46181e42b919c8b4705746108857245507ee0ae816d03f6308442b8a9307ea2b820fdcc17035a0f843308cdf001a302c42b8c4f006648645af8a9316762abc58e8d9f1a3a0fd40fd8cf70c41167e92c90dd17a50d863cd909883cb093c3cb878f048232d43cd879916ba2ce45b081e521322c220f2c9e516ca) (q (ReplayFast.packedGroup 6 0xee40238a27050a1ccc11386e716a106de1c781b683bf19045968d69163a18042f241b7934227a409381b70d32392c14b88d9158107765af8b630e1e2e3c0f986c502e2009c59d8a93083607748ad8aaf03be1274830834314aa0eb4712883d19622c720efc1f30836456c55785d50e1e28c44d089e903be0dbc1d683af14ea29541008093117a039c48b8359097e096467141df83e630aa0eec171004e2d7c5b1870f0d8a2c2c25a8a93171e106c58585d903e628c44f480b506960eb41d78a7521b629520b8c02708c62d8c5af8a3113422d940b8870f0ef6077458588710d8e217472f82bb0bb211d467441dd96be009c0b88b650ef62d8c3878463167628c44d081dd15ee16e40ef8a93064e25746868cd90569077e5b28b5f02e21dec0138b630e1e077457b8b3b19c6077c5af8b650ef61c3c4ae86c519b212ac25790ef14aa45840f98a3113d2101461c834906de0eb41cc80b514ea2abc1308fb7024e039c0de809283bf2d945af81710ef6009c5b1870f03ba2bdc5c18b3b19c60b742dc846313d22c744ae8d1d10e21a8c13a90310cde077a0eecb6516be05c4013885b165a2d8c0ee81f10ef61c3c4ae86c509562ddc52a827583e62c74708840518720d241b783ad073202d453a8aaf16f203bc66b41f196ca1dec387895d0d8a07cc255863f21324574708912f054622c48e5883d03e248e413a41dd804e05c459d8b6516be1dec549832716c61c3c363820314ea07741718b1c864f0ff443842e394621c3c3bd86c7040a095c42d8b2d08c627a4362887106620cb417185691d862594402866f12020b7448842e383e6095c28885d508c628c44d089e9117a0ad445a8917005a12fc14b866f0d32426472581270636236452a8327144d07765b28b5f0ef62d8c38791770d8e2d943bd885d1592216c596870f03e61b1425588b10c463aba0b8cb4702e20774171839e8acb02ec08743f99c821b521cfc17103ba2d1c3b5856486d311348b3855321490c0645681911e4107765b2817123562d7c0138b650f061e043b58b3b16c62bdc2dc8b471a3a1a8c5b28e11207a0774585909906220b3c15cc21311e507760c8871b08c628c44d089e90bb202d40b788ad11d6070c061811f1526147420291050692163c53a81f303b61bb20b8cb4716ca2d8c5af8b3b146226844f481dd05722c2c1b48af70e3616e468e8871100a0adc5c190310d460b740c8817120a10ae65b29029168e0ae40ee8b6516c62d7c59d8a3113d20e7c57b871b0b72216468e88050daa00944cf86df14ea2e0c81886a3060206443ee439f873e30a215cc24f22590776255912716ca2d7c5b18027225e216c596824f10e20f8470884d309a243ac57b8e47089e1c6c5c1800d0f761dd2013c02703ba2bdc15c8b4707f216a426891268b532d1c1b4c36916c90fe657b8b4716ca12ac1b4c85b165a44bc1cf824f0da90ae65af802703ba2bdc1b48b6515c22d8c59d870f10ba216c5648b2d0b521b1c7f08871225e07cc54983e107f20ae40148b0a857312ac51889a113d22ddc1a18a5506920dbc0e08cff016a1a8c81881210ad242640ca806f1a420ae22d4ccbb16c50da60ee802716be2d943bd8b470ed62bdc1b48565961640f4849839f8e4e00921b4cb650ef62d1c171c76b1ab60da461441dd804e2b845b18b5f0aca2d1c1cf876b0b7a2a4c2d48b650f061dbc3c08b3b0e3616e45708a31134227a40f9821b14ea0e4c18581dd04c60b8c68e86a3136e06442c987dc8b7b2d8c5b2838907ea37842d4c31120790e7e2b28b4716c6009c5b28ae110b62cb41cf8a9324560fd442c833316b207cc1278310873f15945a38b63004e2d7c38d8511073e2d9442d8b2d133e1ed428885a88acb2d8c0138b5f0e3614445b28ae10d821dec1cf85651c0625746a881f30a222a4c83d85a98c6629522b2c77b0e361b12013c0271592159473645a389e63a7c25f459b8cd24bca2b2c565004e22847c791888acb009c56488a116c62a4c8f8922b0aca3dbc585456595922b841f18b630baa326c19a81f3017a15945a38f710ae32fa435d8f450a5a1cfc63e456595c22b245b183ed193628c44f48786864f1ccc5a8402796c62d7c2b28b47064e2d644508a3113d2009c23b8b0b0bae15c42ec8d97152635844dc858d87c234ac5c7457195c20dbc915839508220d1452a80d508b515961938b5911422d8c5f4800707c242bc549922b0a1f15f46f08f44864f22845b18753064e2d1c459827e864f1d4c5708b5f0d8215945498411084621e42c0807105a22dcc1638eeb015e3cfc1ee836f0c8210ac65e92990a1e0ecc19345658eda1d4c51889e9071232f45c7827f0a1e0cd432089b91615143e5718ecc8a0b080c38e838d147e230445e890b116a302420043ef94ea02fc5648a93236e0e341f744cd802e13621bfc2cf030a01c2114c6170f39089698b8797139a1b542b28766829f07fc4c240a1a62e1e5c97786d512d2133c26380910142136205fc225017e3384585873b2126053c05f4175885a115c00640bf844a02fc3088b47106e2d4453a837f15260dcc77840bf906e02fc5a88a7506fe2a4c2668b6500322d7c11491f102ea2b8441d8a7506162d1c3808a9304063fdc557417580322d7c41b837f15262d1c4898174899b21b45c9437f906e20e41bf8ae114ea20ec557837916a2) (ReplayFast.packedGroup 6 0x261c10c8326808b050c52a8a930d56039c320909902e2338405f873d0776011442540e79526050c52a86ab04ea034c07342758b8a05c20f8d119112e0c7c3d2882d0fbe45da0a1ca93155e09d405f8b6314ea045c2318157134227a4518814316be1c740f88b3b02e247c4320898b0c8e09643d5841d1eda2c2c1598df5062223cc57b81f316b234742dc83370f861a8c062818f13e60c043e085b483e3446431d8b6522c221642038b59049e0ae4188414384ea02fc0f88327223218dc31e889703ae327c18f87a5130e417c41a84b103521734358804b18fa00540a14327932e055c1938ec5065b093c8bb4327a3e22a4c0f9833307c207748bb42b5a132190c64f87a5080e261c26587fd05860a5607083dc84eb1ca414a86412132190c31b883704e90a5641b8729078a2c2c14a806722ed0a560b885d7223212ac64f41838e7a00920abc327049e055c1ae8b6282af0c9c14a8a93056a21144cf919d2456160402f836f078a055c88c90990305055e14a8a93056a21144cf83c502ae327a0c1cb65108a05c432f83210306123c2259160864f0a5454982b5062208644c590990b8a2d8c4cf81570da90ad605f8a75071a2d8a14ac36f056a0c9c10e821b1316446405f817103e2314c14a805f26110c9e6be834a856b0ad45b182e3a69602fa15ac187108a0ad410e898b00e244642c0857d02e207c436a42b586de35f41a1429598a63b2c02f90c321020c420abc157108a0e3453a8d5316164264321863704eb08644c3817084c32f6c666834884b3190472041f18e4600920eecca50eae003422784831d35041e2d886650d35039e29a8b0b01862a4c68c817080930774585802d16c62d7c0b8886d004e0124549919d200e030c52a895f0a22039c083404996161b0402481f083bb2c2c0b886c1004e077402493211c0633320eecb0b005a2d8c54981dd14aa0e3c0fbc0c3200d077658586c103ba07c670185d683bb009c08b8a93161605c45af802d0eda2d643be877f0ed6118c5b18b3b0a22039c4208b1d03e22cec58e8f57146226844dd830103b907c64d08b5f0efe28c43be8b0b1eae017412283a3022e1db4436846313d211441b682270bae26ec3b986c30cc619bc33581e918760a5446541dd8e1e2cec58e8d951eae28c44d08ee70bae1a7425a8e550cde361c3cd8b50820f2c2c549877d08c628c44d0919d020e18240f881410406077453a41f1952607fc0eec3b9008e3d9c803410795262abc8ce811716161df43bf8463167628c44d089e9163a367c7ab82451182401c731890b1b2a30ec2eb8d610ee61b0c2008235052a07a2074c38501d21e6a073caf7009205c40168b6310da009c59d80e501ce041c0728641165a35047bb4107804e118c5af802d0eda05c473c804915262d643b58b630e1e2cec8ce8641165a350458e86011a2607cc1018a7517f221d418d82d5054606ca073cb0b0bae118c5af870f0efe039c0728a9315ee1db45ac877d0ed61b0c08384ab161628c44d089e91dce07740f18f571fd507760db91d3128106de2ad8919230d041e5498a3113422abc8ce88d703760f3c0a040e7961603945498a3113422cb464a8d410bae295458e86c3020e46747368084809305c45af802d004e012407341b39cda2b22073cb0b01ce06465df932081cf2c2c3be877f16c62cec4d089e9155e039c34e8191070a0e0c4688ca11f71064658584631462268452a803914ea0e040c790171cc5039e20d80e714aa0ebc2b0834481cf2abc3be877f16c62cec1c180e7165a273c53a81911b3e06540cb883d06b608cc5a84191955e2c2c3be877f16c61c3c59d8a31134227a40c88b1d107a2d4471281650b1e22bc49c868083230e0c2ec866b01de030440d40e796162d8c3878b3b1462268431486650cd239542eb85d9096a030405c879b1d5d01260b88b5f005a009c5b1870f1676190432980490c021d3c52a80e70cc220f45a8808b14ea0e5c0c885fd09ba2104712419181ca34d477740e78e9e29545af877f134227a41c288d1107a2d440b28eee80932cb43298b3b163a39546b48d410d3a1a6c26e80e5036216ac07392052642022c02485e081cf184c535402d96c62d7c38786c102e2009c59d8b8f0d8a07cc25580e7032216ac2dc85b115ee00b4549841b23aa29540de869d036e3dd430081b2836f009c0b8841b23aa29548338b0a83670d0c1d680490a7a1514280874a805b07cc5b18a3113d2080c4b88a7515ee12ac3878b3b146227a45858f6b0c5206cc30085e517f2194c05a831b036e29540de8385071e20f4334812716a200b446c8da4836f07c402384dd0bc106ce3148059167628c44f48b1d1caa35a414b869d0b4612fc0d988d91d5106465b18b5f0e1e1ffc40282dd00ae2e3c0f98463146227a4351869b037a06cc8188a5500fe241c1868d0d1526106c1d785610695039e5af8b630e1e2e3c0f986c5004e118c59d8a31134227a40db805b0ac612cc2b48ec312ca1a8c402903103220b744f988c900fe241c1868d0d03ee0e5c12c8a931156457455780e706b106de5b18b5f0e1e1b145c781f302e2009c2318b3b146226844f481dd0406081453a82b5117a16e445a802d036e25c458541df8c1214f42a28501004906de2dc8af7134228c445e891709561c3c2ea84bf093a077c05a81b714aa07c418d8bf883e3))) (q (q (ReplayFast.packedGroup 6 0x9d443c42b5872e0e041c689ed13f227d430e841b19150a460f88a01111e4af20f8c84504ee289438986c10036095c04d8097013a118c1c9931907c220146038bf11dda099c3b587bb10f207cc11387610dee15cc41f8343094e3adc1a488a1079207c406642778036095c00c8a2904ee22345188a010726026c04c846f087220fc4fc42778fbe1e443b18761105a20ac6e882e70ade0c8c12cc99b0f6108261628bd480370144029807300ea01dc027820913121be412b809b013a20dc41f86eb107a28a44fc8a0d07020964502872d144a301c4028bf11dda1dec36181f3145a09d41a480b500361774504427581320f8420d85d1140109661c0805100a601cc03a8077009e262412b8097013a2fc4776851f03e612ec504801b0692017c5e6820b8ec21d8c2b982c500e1006e04c80b501b2006c4f642098df21c9439187271452281441f89f90702289404d8097013a3bb428f81f3095630bc36e41f995d21c3c5af41f19daa44620eecc150d39059e1d78926817f113c931404990da3844897903d017e07e402481dd1dfa07c488c404990da384489780bf03f240f40b38209008a2d8c141805f1bb6112c2268aaf21be156423c8bd316a201243dd820a8413017c436903d225e093c70880bf03f20a0c0b38209223201145b1806f256e46548e287bb089a2abc86f87e900922d44105ca0714e9082607083dd058e49520fcc63d207907c620388f282cf1a1c2278e9a8277156c8429118817f02fc585886d1df640f48978e1108c601140b8813b02ce175c25585d9016a01140b88b63207a00145a38ae903ba3bf43c78b510cbe2ebc3dd85490dc6113c0b18e9b035607a626e89d7021d07762a990b100e20da45018e0711e5059e897886d207a01140b88e1116c610240b38ae903ba2d1a0b3ce11081244bc436903d008a05c40ee80bf10da2c2c0228b630bb244bc708903d00da4714557840902ba0c5c03584631df605c409d87f713d228c45a381671526442c8e58f9f04ed059e3c486c710de235a09dc04516c626844f48a310ed6093c1418b4702da2ba436385d710e212f415d83ff03fa1dca05fc86d207a44bc7088045017e04ec7978170827721b409d40bf86d20eac2a985592162280c0064045817e01140b381e8827718dc81e404583e204ec5c980bf0e7a011444386bb06b907c609d8e03168e2c2c57b80bf107220dc58e8b510dfe07c43a18b5f1d5a310c3fc8c8e83e32d1c57b883716a21bfc09d8839163a20ec5578045017e07c40858809145e2d7a0f8c2fb15ed04ee02281f102760d720f8c637008b20dc41c8b51017e07a40b38af7008a264a0f4cb65008a40a20f1c321112e26020e7c7391f0d060e3bd880482eb223c64441438632225c0eb8927092e017c87040dd89823a7c2794049800a2d1c022804916a2095c5af91190c7618dc5b28005168e1dec58582b3008a2d8c37e89a113d228c44ae8e11225e175c151924f0bb221c4255826d13720f840b983dd21ae078c070404982e219040244045800a2d1c0228b5f017e171406e883716a21bec1a38a930c2a19045b2877b0c6e4264159883b14623f84570831b1dea2b845a88b3b16be02fc12b89e90bce055c57b85b90285055e3a38047014a024424f40dd808a00142e2864116ca18dc84c863f017e0d7441d80dd107227dc29041438d361ffc402866f0f92240448840dd968e2d7c52a8b3b16ca2abc570877b017e0fa456486ad23b501162e288370c86011441d90990c6e006405f861100162b8459d8b650e862abc41c8b1d0de62954077837b07d22b24356835708563f4c06e85e5098a03841058bbb24bd01160028b4716a2426400c8b6515ee20e437f8b1d10b245845ac90390ae90016002883b008a2d94002814302e238448978757194a437c22b81631d364964330862d1206279407e8b0b163a449c2ec85eb095602d426e84a9021d050e02291fd008a00148bb863d223235ec15186310ab205d41ef4045800a082441f8142800b01140a1800504122d920a1c025030602fa073c7d11791001600280450286039c071835d2132093c10c831081cf21b40b891190432039a0a1c86d017e05c488c8859065a2d6418887fd03e6087416788f307dd0016436800503e22a4a002c1430656055c0028b0b05720ad48f840058286055c59d8463155e21b40228b510d8226844f48a310baa21747738ac91eae0cb48978757194a00340c5844f1d36198431689e50d361a749088767163a449c80d8117052223f46498297000a398c5e181f903d1055e88c8639112e0c7c3d2882d106a371435b9161039e4a9c006414386561fdc436804502ae28c457083f502862c2c071825916c5050e55786430572261c05f81f311ae2d8a022c15714620114570883716c6050c01387f70e4608245b28275152609641fa8b0b0c8637844c3425995262d9457089e91cba0ce2104c98b04b2327a0a1caaf008a20dc5b18ae102ae1b044d089e91462446431d863702860acc5b28b0b15260b8c53a820915ee354c511420987ea40fc46b80c503ea3df42eb84ad04110b8e31b8b0b22321ca46a98c9e857342643218da2808b011415c82e304e90ae612c8cd484eb050c0b8872303e339bc84c832d07f1050e88c863b043a039e1968310808b01144cb872303e22a4c0a18a551fb6011439190990c86) (ReplayFast.packedGroup 6 0x28144498a01044a089c09389f900d20d6a04cc225044e01a409389f9124208941138069024e27e41aa80990222462204cc069044a089c09389f9013227f479c8a30813301a41128227024e27e4490805100a601cc03a8077009e025c4c48225044e02644f791070f76049c639852304a9026e20587b08133026451287df003627c43978225044e049c4fc8069107a28c4506831f1e720ae450089fd142a0c8444b827121624b2c114409980a2014c039807500ee013c04b898901360274402876b0eda1dec5108a2d01322874518831f140220f406482e714290266028805300e601d403b804f012e262418087bb044a049c36f81e2812f0894093807700ea01cc029804f00a20d1c5128167012e27bc38180991442301c3dd81e382c21d8a04cc347144a01cc03a805100ee013c029809713de1c0c11282271731025e1a38a25012e281438d801b13e2059c3948ec11f59025e00d89f102ce369c4fa8069012e02646ad8a090672049c4fc801b13e208941138069107a283415c8a1506b2039419b4167868e28941128227024e27e4034801b13e2078c50e83670e3628141ac80e5107a283415c8167142a27b419bc937066e28021b3c76b068e289404d809d1009078e3b58347144a026c04e81e286b7345c4fe434794624af41a38a090c9626fa1a3d2bd003627c439c8225044e049c4fc8069012e026419b8a010642225c6128a311e7227f46da90b113ea4b2c19ccc5513d90cde1128227024e27e40348d1712c627f42158110865b180468043279bae220a18fc12713f201a404d8099087211ba180c70f180d0bee1908326844b28c41128300856b1ce49a4422982ce27b2112c01b13e201dc03a807300a6013c028831f08560ad4500844d089e00345188225140a0bec5128229143a1ccc27f86f70fd2217c6f342fb863e10ac15a8a011462215c5168e15132e285450886671ced089621582b5140228c4226844f001a049c42282251086218450882fb144a265c14842fb8136027438d880510be1dac6c38a20844b01dc03a807300a6013c028883d13de08a4512885f144215242ba822510c20bec516432787723882114c09b013a08a218fca3110be288442b8a2d1bc6218417dc98b14210b8e20584db10f10ad6034896284531f143818802841b05640384111822228c20f8c573215d078e381880482cf049c4fc8069012e02646614111a57a049c4fc8439140226fc44784db0221049e034807700ea01cc029804f00a207c44fa812714020bec98c82e307c628b44fe8a31107e38544f78a250e060832093ca3102ce2854093844b0601049e4df81f113ea01a409382291449049e00d89f1012e02640f189ed024e030c5c38a0883e3006c4f8839b056a07c417d42b5856a0bee0b38a1485cf283415cce770cda28c215ac9ed003627c41cd8069012e026409380b5068a01a41f082b90569099e1cd9346845308a4106c267180d059e0b38e768307321498a41679d6628c2034d2bd003627c410689f906ee0e0c1be89f513da2804034832102ce106c14840699462006c4f88039140a289438d807700ea01cc029804f00a20b9c3df87c5144228740648069145a369c0c1898885cf006c4f88039140a1c6c603420d841a27b41c7839513ea280415cc01b13e228c44df832304e7085c5ea420d841a28941148c071462099e3e28f1e841b0dbc0f889f50712280400d89f110a2112c13341f1803627c40f8820d016a176450442298e063c7a106c01b13e22104506807700ea01cc029804f00a209cc4c48229041a0d9a114ca09140a1c5496d420d842e083430c80471266051c03880e523a6171c2618cb30a7907c683d82170c99006e0f88a0d1462026404e801b0716285200dc2291452006c1c98a01072e27b40eb838113f20e344fa836f05ce289444b8267080a30ca133c301146107c61148a2900360e047a9401b94620bec4df831f13ea0ae4039807500a201dc0278053003627bc04d8097045228a43858267046627e477681f301320d0c1a4839d016a07c2191c41b22b50c7e039807500a201dc0278053003627bc1148a290e16095c04c809d06562fc418f888b1dad0c7e518831f142a218c4fe88b31422199c90c431f94623854180c86313f908a611482fb944a0b9e039807500a201dc0278053003627bc383809b013a200c3e28a3085c70fd498c422985c62804039807500a201dc0278053003627bc11489f505ce28143868839158d0b9e039807500a201dc0278053003627bc9998839107627b49518a0d1fb227e2114c2e3140208a4502807300ea014403b804f00a6006c4f7870d05cd08a604c809d0e8208a441c8a15141a0e2c51842e790724b4a171c2e306f23c8a171c963107627e421c8a308037014403b805300ea013c039801b1bce217c51842b987c2106c15ad3191401006e00d8291945a089642b8a3083e3049c4f64183813602740c1401b803607c450c93170f2e1aec0f986d5095608945008889111a28a4512871d052227d41c68eec844b07c450c801b0f2e1b542558463044a0a4652085d7141109de41e8a0c81434c5c8cd87b90f2e1b5497780a117f246ca112c257003607c450c88370d761e5c98b8225139a1d8c3ef928e83e307c413ac837145107c613b8a250e261b0412b809b013a07c45008291056a20146038bf10ed6)) (q (ReplayFast.packedGroup 6 0xcc3a380450de602fa019c839106e037c0438ce1008a20ec3209287107220dc06f909906ba19040ff898505461394005804510760a0c2ba803320122e542a483630c62094c0d1822324be043c06780bf90ae4922005c35d107220dc06f80870c7e02fc0698ce1001607fc4c290b1140643ac226800d0ab2011484c90850f0a1dac42b8b4f04de2d12005c0bf01a620e441b80df010e184431f835d0072011441d800b1d7e17ec84c831b02ae06844318985216243ac21581d4817f20e441b80df0c7e022c069808706ba47f441c883701be18441d88f8d19c210146de832908fa42642f183dd05a208440db80e0813b2b4c5348ace810f0d7441c883701be4264043824f0622086410e82c304260b3c5ca8295029d021e41c883701be20ec04e835d02221f8428681fb00de1e542e780bf210a1d9c909898525de058416282c10256012c0ff89e706923c0c4eb808682571d0c41a8849050d02fe04e835d022215243dd894b008a20e441d875f025602fc505412b83b20112088c35d013a20e441b80df21321e544e98763087e0b044188847105d02764a58839106e17ec04e8419227102764a58bb9107202742fd40b18916068204ec0450cda20e441b80df107618fc431898524024294215888310ae2c4a01cc83b00722ab40228839106e1a0c32080de8073215c02240338ece1da4141819f02f21522005c3b500160eec19087e30c221bc2016c02d168d00c6058883d075e02c401881110066075c01c8845025e009431c90c3028602748f08345068604ac9188492825f00c4019903c822318240884083839604140a24031810600c481e4083810602c4018874f0a623caa04ec0b123fa280c04e4083810600c44228039075e01bc09788990d7a10148fe412f816218244228c3d0b9247f42028a03013a15f429d4083806221140588039075e07440e58083187a06cc09784dd0a0213e40e48135019a39d470b8e2503c617240ef857f054e218c78641e3a18601c4108834283930ebc8f281cb0162211461e83af09fa003418c834509124832097cc3d039618241d7812f063207242e485430a7604d42bf883509120d120e4c1d10e9e197a0d9c1cb013a06cc097c9e5001a170c09741b3880a0ebc2268cdf07ae0a6c15482a51cce0d14070813521f5027620284f909fa00342268cdf07ae0a940704083839602c4018874f075e211444c809d190604bc27e81b301060032097c609107a17f4012812f0a8506ce01891fc813b02c44f28031108a22641d791fd0107101486340318162182401c83af108a106c0d989970062319c09a8129107a009404185fd0686137432b919b090211f470b83d705d1020e30485f7010500c61d78c6701620274018884501aa072420d83af0c120d0c4c582c90422123c066842b09f20f2a0e4c997083621b41d781c913ca25e44c5862d0626470c24741b3883602c43a781b303c6106c058860900720ebc4228c67068604d4094825b09fa1d7472885990a7a1b44114425b83c60ebc633812908360d0c0e581d1007202c43a786090d2217f422d84dd0a0213e424080cd042a07b470b8f3f05d1078e0f18039075e21cc54c41e3807202c43a7841b075e2114633834301aa19642bc857d0ae6078c41e925104fd078e30484fd0a7614f4095875d03c608a641e874a83c7085471b80cc81b303341a240b181b202c484c841720c102c61d781e3016208a4202917484534a0c6d5422582de1882058c0b101b2078c08b84630836265c1128c8110e6262c159822910c63f1c4b78ab7156a19b42ec869d02de26ec56142299f820a8c1088b95052908961d782251cfe2c0a112c85f03c7078c1d7856118cd078e0248b6483672234469845a82cf365c15640d981b2105c830816681b303640b3c3af207a319c05a856102bf17646e3415b9cae06ca0aac8691591036630980d904b63caa058c033207a18ec8fe81d70c3200e431b8639218618ec1d78e0123ba0d2c0a2847d01620f7204ecebd08360ebc6339061016a176454d403182aa00c41c09061013a2a6a0aac0310702106c5568039080a217477b4143875e0d0c1a2821d042a033479584c309f215cc2544127843a0d0a088c5cd1af2050c344868b001900ce0eb8039075e223c4718a98806300e4019803114c202761d79282806700e420d8a73080a2552018c61304d500be01789d5107a00ca017d2af005e049c4d8809d13c21be438187090e161bf44ee89c1135a274410d83ad17e6430c3d18df8805f02744f089bd006200bc08889b5206e10e44f44127813a27847c289c9024e0ddc78c41279f0a272442088a682233e1479440e392fa0aac213409d9f0a3c5204ccf1d04322fe204bc15b021d01de40c8a8480eb1be436a8b6680e70aac151815f02aa15440384069811a023c09f83be80a71e4444688790032102c8db40518e8a3e1a027c3bd0ba5006e51889bf012e006c5148019144a01cc03a805100ee013c029806913de28c404c86fb0e0a28646708a04813301cc03a805100ee013c02980691f4627ba04bc01b145201a40718a1110c228c2034c2750037006c50a805100a601cc03a8077009e025c4c480990dfa287415c827680370a44028805300e601d403b804f012e262404c870f144a3854028805300e601d403b804f012e262404c870f144a222c00d89f10e2a) (ReplayFast.packedGroup 6 0xfbe3c8876307a621e20bdc17b1b390fa621b818f08d90f3e06f8de88777016c2d68ec30efa16dc402869b0d460b7433481c1061a01fc483439f90424c5a1c3c3b91b9d0bce37e8fff03c31ae436341cd85e61d92081c1cd0206052205dc015017505fe0bf81e08487090c08642f38ab2003216cc13512610a1e021805d126109de0f5825083f7129436a41758d3211c2085c0bd018a042a0a2cadb06fa2aa2032c065020b02dc06bc64102b502de644864117f20a8c6f180af08f610546334065a17619047f3806502ea3f1c5c390bb02ea035c644810500ca0514205864117f24044151887310c22b9c5918a45130602dc2dc87c50fe2200c16c82fd164207ec1f782190ea106f644e8dc0828b01943208e56816f190458f8ae7148a16e48024065820a05d485d8b87152629543208b2d02b601943b587970059019685d8b6316a22bdc5c38b5f02ea2cec2dc89a101ae2fe43298d1d020e1a8c15982a30cd206f4032875114ea0fbc7638b47005a12e416c80df04ed01961598b6316a22d7c4d083b503e6086405b8b47005a01943be82a6820b05d45c38083028a041459d8af716a22c741828f6a828b2c5c2978b34820b2e1c04190bb028a0a1c0828aeb10c20fbc0128ae6820b1f146b28104850f05d4143414582ea0514143cb3115da450468e418d831a17b20a2c0d702ea118c3e2814525aa2b944bb85ed10c62f9c6f2895b110602c40b5c2e103260d020a2d023020b21843208b0c81af42ec5c386f907de1b6a041cc8902ea180c43980d717f2194c3208875020a020c8f88cc903fe2acc55d85371a3904161519085103a13642ab883d070d035e644860310e605d406b840b17f2194c32083e90546041406780bb07ae120423d8144820b180c26284f902d640d44a9839f05e614f206bc60301ae19047ee4083877219040ba8c89217619545fc865307d221d418d80830bc6033c0b58105001a1a448b8916719a23adc09485fc820b041436981ad0bfa20f41dd416b8a063732041c31b077240d4041816b0aca132c25288410ece4bbc41e874902c20a1a06bc64102ea0f3c1dc804701ae25e432983e912a60fd481a8147098a02ea1fac0cf09f217821e7c17503fd035e06b83ce87df1e5c98b86d509a6132c32084d905862fe21f4c65317f2190415084cc871b0e347d543cf87721d32145c28b05920a321e5c3a718a10f163e581568777129c2819250876f053c47c823c876b266c89143ab835a34ca1d4c12b127e1e321cfd0030d21026639f865501310cb639f832d01331eac04c4397876643d20fdc2d517f104960fd81248717050c7cc436588de0d7615b825a81132d34044417996aa2a2c1bb8aa682ef2d8c5a3910716a102260448b5481d31f2447f407b859e08441ce80d8807339645388ff31555006644688bb1801002e005903d003220e4005807b1caa00e4022883706ba21845918b2701d242ec0bc40e98032002c0228861164e395c1b28a83107220dc591807b06ba395401c8179111236fc07481770ed62c845fb8a6482f31f148258ad081d331dc39e85ae80f701ec1c580c906b901ee1cb807b001600e4022883901d22b445868455110e05e4541908f14ca37b48158a4482f301140058455110e059a085c17901a501ee0058045106e01ec1d440e990c2011203dc07b01d20114005860f0072002c02288611a962b9a074c83900160eac022407b9072002c02283ab008a002c1cf80e9072e139c085807b008a1f1400583b51aba4b7c59043b580161cf4404903c872f002c0228837075103a60058039008a20e441b839701d10ec60a180d281d301ec50783a90f8a03a45678a5d243e2b2a074c0e90757218458640e981d21f1411986e92152412a1cfc86115cd0e5e00c838b801640f2074c86114c9006e00d80e88707006c731436980361412017c02f0036277a1b3c01b005e1dca1adc02f003624120edc01b005e076a1a5c01b005e1c421a3c01b005e119a1a0c02f0036312a098c01b0261091600d8244867700bc00d932a867300bc4684139805e006c09c40858036021219bc01b005e1f72194c02f00363faa0a0c01b02810b6600d802f05b10c7e00d90d6863300bc00d8c44845f006c017822e8627006c0178d608623006c01787ce860300bc00d88c685d300bc68742e780364452160c01b11450ae600d8798854f006c3cd42a5803622a214ac01b1d710a4e017801b1e850a46017801b18d10a0e017801b1a4109ee00d802f137109de017801b135509d600d802f067509c600d802f0cfd09be017801b17c909ae00d802f1b05096e00d8402812700bc00d809284a700bc00d83408483006c01789708083006c0178040845300bc14941fb803600bc7e441e3803609ea0efc01b1f850766017801b1dd1072601789f2836f00bc72541b3805e006c73441a1805e006c7984199805e06620cfc02f115505e601788a482af00bc00d8b7c829f00bc00d88c88287006c0178c3a826b00bc00d88ae825f00bc00d88be80ff00bc00d807e8257006c460405d80360172088c01b1179037e00d8b9a81a7006c45c40bf805e006c22340b180362f12043c01b1785002e120800a8067152460c400b907220dc06f800b0c82011441d83b7017d002e4a58033001620e40438039008a034c5dc889f0bf637b405840d3906e20ec41c80df010e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc5918b2d153e218c55c8087111a02fc22787e707de0ab2043c11f1506002c59480b1165a021c5868115163e260c5938121029a2c840688377088231c427a869d0b62050c0ac81b7048a3fa20acc53302de0cd20a6c0b100e62c8c08a8b1f07f2347457341218162047c5418073010e2c3408a8b1f18e2118c57d8cf71eae347431040ff836e0e0c35040bf965a04544318ab9170e02fa058c0731646045409040879d6201ce0058b29023e2a0c08a8b1f0d9e2cac226827115f602c42f380730856112c1038b2d153e160c1bb885f03760d54592823b010e19cc0a788dd1dce325407d40878856102c3d885f480e71b3c59580b100162ca408a8b1f04e22bec226840b0dbe047c5418983108202fc1ec83d7153e2cb4593814d0f8a1c0c6f982c710be220c6838b250886376c6f186e30dca2f24039835314ca02ac09c8ae7010e160c2d892f524a1021e4c18157010e0ae424d8b2102b203fa163c00b16521c0c59687c5022a2c7c6f983d9130619cc338827f1bc61b945e4823b14ca055c7ab82b903b22c8491085b902fa2b9c07fc73f01fd02fe446840b18ca116a058c44d0d9e2cac058888d05c6002c5948115089a3954586811f1506260c215844b040e2a7c2c183770bd613b417340b1822a2c9c0588b2d1caa17d2058cb2d161a045458f800b16521c0c2318193089a0f3405f895b11fa260c6e486e505c202c41a042718d9e2cac2268b87164e2cb43e2800b16521c0c1e68463022a260c37286e309ba09c45868e5509da3fbc2f680b102d617d2138c27f0d9e2cac36f8065089a2cb45c3811f1506180411285f5085608be6f18bf8844b002c594866110fe17f442080e503762a7a10bc16506010756340812f126906d6910830c833b20a4590411f88ce047c420811f03aa0e6459681b5164a065c5938115161a3954740815f8f8a17d42f6842b01ca327208fc1b5164a2cb40af80b7023d057e23181b5164a065c5938a9f02be1b7c41e8afb022a2c7c5868e550bb231c467b8d1d044a1a720afca9f165a06d45928197164e2c8c0ce87c502be2f24532415f842e02d40da8b25165a395c05b815e842f0eb463341d5907e067200cc41b003106d642f8b2c833b2c8c0058b29033a1c0c593419d80162ca459186fd0e160674590419788361ec2090c83d1ca9047e4318ab8822b04540908a9e822b2cb408f800b1652109c5688451036a2a0c1c481150bce1fdc34b834d08720d5c0cb8b2308ea23bc2fa8605032a2b9c4ce8270836b04544208451032e2c8c2338b2d084e11d435981668243210408a40eb836a03ac0904197907a045208fc1150892114208ac19715061b3c595811503aa2c8208ac11500162ca424184510e1e1df46654115868e002c5948483161a109c56884510fee08bc0688b21032e1b3c59581150d2e260c80c8bd50bae176415984b501be044447388d5042e2994185846f206602e408f809304d1085e2418b0d0bb202d43678b2b032e2a0c5ea84210c9e109c56882c7042e489c8e88a9f1bf6334c55c434780162ca4241842715a21b3c595819715060e4c1ca8a65148a0b1e5ea85d9084202d41cb422f832e2a0c3678b2b03ab2cb4241885f164a06f65ea85d7095621da0cbc6cf1656065c590864f0379065e0ea8197153e109c568800b16520e24241811508a22c3480c8e6d0d9e17544c1880f01a6175c2ec8c95048212ec05a8a13066633c4573836910d61864532901f074e0f2c02381470362039423785ed0cfa0a0a0eac197153e002c594848308a2158c0de8b210efa12f41e741bd9cda2ae43678b2b215e065c54f8b2d10be2c943cb865117aa111c1518d7b0aae04fa0cbc42715a2002c5948389090604542288b0d20321b3c59586970be232a40ea8d8f01ea1bbc0cb901b037a1dc447288e7058e2cb480f885f045e050c5928a6506061f341cf86f9100506f60058b29084e2b442288e6d15721b3c595819709062c341c481150dde17c407a8ca9203211bc4bf830b14ca2cb480f885f02ae2c941638797037a2f52163c7f700162ca44c18b2101a21df41a341978906002c594842715a211445868389022a1bbc0ea8ca920321a5c4c180df11ce07142378283203e2cb208ac2c708a21fdc0058427022a226a0c9c193032d0456213842b165a04542448bd4858f1b3c59582c717aa104c226431386261762163c6cf165610ac5ea88790ace0b1c59283d7216912266f1827e8907120c59643cfa13a3a0208cc5f107c242bc236833507d2158c08c816f079d120e42b8fa715f5114659386cf08a22caa23ac00b16522b4454f837d0e0611fc3e2904b0dc60d5c20185e91619119e35a8b2a88ab20745ea44519c2a11367368ab88893002c59487031d61109e59684271ff9111e95c84d8884f223c2138bd5083a21e2213c857165619444bc885f16490ad617c81ad0b4e0032106c76100e70aa41518073001a153c755820c840f1134103427780162ca4390870b0e2e2b9c59183f91641067615a8a6483030e64228848f03020674046836d107e09da20cc5d915f5105e21b8156880b39341aa44038e061bd2200c80310020af42b580de87ff002c59486fd1d010ff67898d9281ef03dc1ab8197832e17b21fcc72718520ff465a879707f10ff62688727144630a4843872718521e848bb43f98c8640f21fac07f0891) (q (ReplayFast.packedGroup 6 0x497c067800b044e2dac5b28adf197e2ab2067c00b16d6215c97c8a93173e0cca04bc63523fa025c2d3859f2232426415a83df0552279407e91dd021d025e15183dd05a61d9a019d1fd02ba18c404b803301c102ce36284ab04d9025e31891fd02c605745b282ab17a61d9c2a4858100be093c5ae807121d62d14168925f044e020423c8de5169d01b604891fd00da03843188bd280db47f404880b300da062431e818719be43ac18b8b39012e09fc006848515be302c8e99145252502ce8fe80b305560bb2059c09103d22b7c1868559181618d458d86610d0a2ce467f8a530166033c173430da3fa0034154897d19bd02468fe855b01220574019c1630066002c8fe809103ca18bc186855b16c21b341a091190c6e2c242eb84ab09c209b448c8b4e86832d7458d8b39228a34742f58af509ba275c2628bea81230c3458d855b23fa2fec3308091035a0f642938d03095102465fd801723fa0d0495b89eb2232024434943418f264464945813b05460b4c17c83da861b156c00b91fd061a07a45fd868f13ca0aa421691670ed2017c7a783da861b156c8fe815d02c60794019830c83cb058c0ae855b03ca35ec8b380710a9a0032186c00b16ba156c8fe8b6516c22d14366830d13ae12ac2be86c500e21dac842430d89ba141c6b88b4e83d307a413fc0e523fa09fc1038559181618d467c8b1a84ff47f407283df214a0aa42b986350cc2279490d41e9a3fa09fc173810f23fa02441038bfb03d20f7c15489e483d32c6c8fe810f17f6024410383d90a4e07a2048cbfb01221a14491824f17150b9e5df8b0883d319840f485ea81232d9489487e116ca44a481e91fd01220b9c2ac86350d0a2ce458d89eb20fe2c2481e8b6522522d5c0c385590c6a043c180cd531c6d0b9e4f292c2801f003c57841ed83da246a13cc27909250b1e23b887517f20a8c1ed42ad8b0215cc3b2427f8c7e426485892e484a3062421441a58552094208ac1b9087a11b2043c28306e211c44bf83f1076101ce4c28ac4808b01145b1400984fe1b3c5958009150601cc568800b165204547368ab90712021c59081a511420ab45f441a584fe01cc568800b165200245418e6d1572021c59086cf16560e240d282ad87c2143c85741a584fe00247368ab9010e2c840d282a30d9e2cac3cb8be917f22bec4ff85d7139a12ac39c86d4834b1b3c595827f0f2e0024541800b165201cc5688389022a1d9c3b185a112d23d1436a81f306660f845f4880d1141021e08a807315a2002c594800915061b3c595827f1cda2ae44c18271010e22840d2822508ee2bea112c1fd06cd06960058b2900e604544508b2715a2002454186cf16560e242c6833282b7391c3b38763077e168409f408780162ca40398ad100122a0c3678b2b04e2056c573827f1cda2ae411285631cbe42bc57d8bf905460694043807315a2045458f86010c26395467f8a44810f002454186cf1656002c594807315a20e2413f87911a262c3c0438b22834b09fc0048a831cda2ae415186cf16561e440f98203034909c61c4900c844b1fdc0ad8ae7022a2c7c0398ad100162ca40048a8307121b3c596816710be260c14a80d302563434483822504e20ab421e847f08ca050c4208d9516190ab608a8b1f00e62b440058b2900122a0c1c48b2d02ce260c06987f704e20ab413b869f02850ab65968115163e19c44418f130faa3cd2138cb2d022a01cc5688271153e20fc4208b231caa1f5a138cb2d00122a0c0058b2900e62b441c48115088223bc7a5422594ca1d143fb80091506002c594807315a20e2408a8b1f066641ac0f981c1148a011c112846b05fa0c3c1478da1074e2a7a112c07315a2045458f81b9165a11fc21d883f07fe21040a18b231fde2c320b3c4df10fe3dca0adcb2d10be09fc3678b2b00122a0c0398ad100162ca408a8b1f1cda2ae41c4898317662bec23b88a10fee059c25c8bf9044a0acc0ad422584fe01cc0058b29022a00245418e6d15721b3c5958bb315f611dc450879117f20a8c43a87150d8e34340f981a594ca0c7416a416780e60454005827f0d9e2cac4c18b29163e2b440048a83165a217c5d98afb1cda2ae423b88a10fee1c541c486c90d8a08140ad85b31aee13d434d8517148a2c3426e86030449056e14a878b09be06fc49f843d08763c9403f40af893a175a004c1a50016045458f80af15f61b3c595807315a2260c596815b02ce104430588a1068a1fdc1b785d90bae12ac156847f0012465c10d8a45164207040608cff1766397c351846d08de19c415b8276801301cc596847f153e1b3c595827f0f22056c0058b2914ca47dc5918009077e09c423e42ad822a2c7c0578afb0d9e2cac0ad8073165a2b440d28411068a0dbc2eb85d91cda0cac4c1839b073a299452281c1018233fc351887f0ad23c3c1ae846c834b02d420c80af834a1b3c5958bf902b609fc20a82a3015d06963678b2b17f2194c32a815b04fe37f420682a312f206940b484d884ef037c70d42718e463d7a017c69b0bd61614017419d8dfa0e240fe8e4d21463dcc364856d052905665ed87bd110104f61ce8bdb0f7a04f20a6c71d04d104862c381d4823f0ca42eb40d18372064c236401d9766077400e846904d102fe7b98274810f002c59482770dfa06745324073a07a01cc591883f010d02c61018084810f) (ReplayFast.packedGroup 6 0x18640818ce50bde2b64072875503a630620edc06314f60e3c51e8025056a2da412782ed15ae396c0818ae10e12324c6a4904f032a1b9c4a483b700020b02081c4dd1082242452f8ace804b0ad41768ad7004a2b2c56d870310822b3c62187c515c1009653d838f147a396c15a82ed00c60dbc0ed80251e9218640238103001a090c255820f09a22b342f786a90bb5090e2e085450e7e083e5708ad715aa35c456d41db80c6076c56d82b500c629ec1c78a3d0c320dbc72d804705da2b5c38184dd159a0c1c00292ed15622b8417a8edf0dca089c1ef84ab0bb602d419781470d92474c56a820f04850f7e30c80470a7a3ed42e385c10b7e42bc09f430780c613740ed8acd15c20bd4430836b1aa612a20edcae10c9639aa098c30703b5015e336813080ab015c02a432588960c92024d073009101ae0358d7a87b718a432c40138c52004a0b4c62902d10386314855c8013038400443d38c5a00221e7c64700110f2e3188008879318bc004415d82ba00220b1c16300110f1e3208008877f191400443b58d1e00221ccc63d00110e5e31d800886f7156400443718d1a00221b5c55b00110a4e2a980088523091c14841db8e3e076a098c7c50525015602a81308043008420043698eb601ca192c3a306490186399806086bf092c712435d8e7231e2075c37b01d5042e03783b4803f007c08542f18e423b1a034c2f100d10ca644788e281971cfc065403b8e6600ea011c02306510c7e010831e82b30e740ac4347911e224a1a0c73f11e107a62dd81e8828b05140c241f983f2011207ec4c901f90cfe673813a866b3c1c0d6430da31e05c2180d18101210bae8b780fc85a7467402242cda4560112145d0bf0359092e71f8044848f300c0f441ef83de087a0afcd970009009615a8e5b14f60e3c51e8841159e091c02382ed06de48ac012898f06d90096175828d004a0b32031c2b504960e247b0824b07120ad47a4815f04960e24031892a82bf092c1c482b510820272031c6df04960e2472d82b506de2104567809d00c61be4012874515b6057c5704063856a0a2c1b5828b044e092c1c4830d00c6092c72d82b50b860e241c78a3d10822b3c023836f011e3d8c3098acd013a0c02031c28b1cb60ad41238063044e092c1c482d3061b2b8456d87030dbe3b7c37242d384960b4c00243018bd6137416fcd530a7d0a2e1258389071e28f41b78e5b008e0a2c915885710c22b7c13fc98b0011092e72d82b506de29ec1ca8a37061a2a0403b824b060229f4023922b107e2f4416f8a8d16ea17b40af886301ca09fc53c833f06d90c06186830115010c3642082b486030ad42f3807719263a62125c5e700ee396c15a824b17a20c046498a7c8603396c15a824b17a2089c53d8395146e0b7c5ba922b1e161b92176c83f05690b9e31a800885a70ad41c4808d2456218400488631562217c1698ad885bf00145498cfb056a396c3a28c1f253e218400482d38f223e7c006845725610b36430800882f3218c039400b801605e215ac00b16d500e600580388557002c38c4177801605da13fc00b135d009e0058026805b002c0164075801601d2033c00b00cd09b600586da804b002c0124251801646da127c00b1ef10936005861e8447002c1e4421f801629c2106c00b166d07a6005899883cb002c56e41cd801622820d6c00b16a906ae00583c68347002c555418580162d6a0b8c00b15e504ee0058b18821b002c31340fd80162c1a071c00b151d033e0058a508167002c421409780161d42048c00b168501b60058b6680bf002c8608aab1bd62b72002d177000a40f2024c20d0ec500de3ed8033826a251a008c37d06a900168fe800502c6004407082ab00661da45d69073175615641038e3108bd00ce8fe80050022038415586310ece002c12791fd000a058c2a487bb00220384019805f24aa215c6ed82d100923d3c0868227049a05da008c00b23fa00140b1815d03ca004401b804516ca07e404887bb0a923e5c0b8813b0ef601b43628b5109561fac10f4091a56e3c42036c76b0ab602cc03886e30afe2e3201bc00510ae00ca008cb4510ae2d1a002c011000a024442b855b17f619848fe83df07b20aa429389e50952340c58e4011800a024442b855b17f647f415a81ad0ed227ac1548b0b06020042002d1fd012e00dc1ec83dd062e0a8c067806d10ae012400240cf835a06a431a9045021d001600591fd006e0f74151831722322e7484c83d919be215c002817116162b845a387f70bae12ec25e85d907ee02d408781a9001a160c2ac835f1f0100de04b91fd019e025c01b88570092088c01b8857152647f404b804901c601141f0825100be472415182df016a1d94215810f0ab203940d1800d085a06ec97c40e3806e215c02280e3009248aa071c09723fa033e5d78eca806f033c04b91fd006e3b2c20785530c7e038c584863500da17640d58816819f025c8fe90b10aa62f4c0f44037812e47f4067842d01fa00dc087818513520b341e98457039900de8fe809701fa00dc03640fd97a649642ac8e30819f2b7c548809723fa1a9455680cf01fa088e0c480e281fb043c07285f0819f06144d482cd07a61d8a04bc00b23fa025c2a985590ebe1d641ef83dd22e210ac103847307c23b2c006845716d606241288223019e043c05a91c910ae0cd454840cfa3fa))) (q (ReplayFast.packedGroup 6 0x102c43c848d090231d40da81091bc6002a0dac047107a0a340ed8a88819700541bb8607152205ac175816f0bce31d400a8377152621841cb8a8503863c2c00a837703862a2437c80391526095c15a8463019630b444186731a521b8c11d814f00fe2f8c48381b5015f02bc27841b58b7206d445b41c380721ca4399830103472ecc18640cb802a0ddc01c8a93069e34a4544873301960c320b7c01506ee181c5488a9302d62a044308397150a01dc6e482df06a2220a0b5c039002a0ddc15a836f000a0c845498b6d253d00ee1908b91111a00ea067c015170a033c071412982520b4c002885f10c206b41e7897882530014094801506ee25e415f83ce825300541bb82af0015025604082d28077107c1c34015800a00e401d809515521ce415a8321002a068c5c2846306de3d343d084431b8a04a455092e9124d04a634b8ea0812b005418681291542347401d82b508c629dc0d1838f002a0c3404a812915421fdc1698857155a217c00588610b721b045c2896b00720ef404182eb079e0efc351816b00e205bc6768dc082d719cc616885f0b721c6c35181c3039223943e6835b244236bc1d44129856a00ec4d18004812b00ec15a8005134600541868aa11a3a21fc557403b83462e1415a8095007600e400280bb911e4b2c18d8bd4812b00140d18015061a025463a8aa105a60c045c282b510be002c68e83bd010602ea065c87f1a390256557830103462e141b7803b056a00e41908927154202540d8869d0cce00541868005078e02ee5d982ea812b0dbc01d82b500720c8424c888d0009023e54a8863155d005600a803b85a60ad44318857152a102c5564015834600ec63a8b85002a0b4c01c8047017620f43048aa50e061f14065808f09561b8c26e86a70a79023e01d81a3170a02ec41e8c75056a023c0e581d1154a0b4c3e280951d7a05ac18040cb8076068c5c28039017620f400a8aa118ea0ad404781cb03a22a9416987c5012a0c0438186090bce011c27e820f0a7a16642fe8129206a032a107c03b03462e1405d883d18ea0ad404781cb03a22a9416987c5012a3af418084ab02d705ac0418547213905ae15a81a3170a023c0e8801515420b4c05d883d154a00ec63a81cb0f8a025418087030bce032e19782ea812b1c0c5c286090072011c15a836f0e7e032c7da809509ba003418a8c49051902ee00a83bd011e06c434e8aa0811f068c01d8c75002a0b4c15a8463011e2a9438187c504f20c0405d833f077a17b44318de51fde05ac44140bb9d7a083c0d18b850072011c15a836f0c1227140a5828f20de02ea147c1a300760b4c5c282b50106020213cc20f03462e1401c8047056a0dbc39f80cb1ac609e430489c5012a43ca13cc0390e7e068c5c280151542011c19f83bd0852207a047c015107a023c26e804e811f068c5c28039107a1ccc01d8015008e0dbc13c86131fbe023c61a427983462e1400a8039107a2a84169833f0e66011c1b782eb0852372429f80e5095633346ef420f85a6218442b83cf155907ae1bd87608103217c005403b83462e1401c808106de0ad401d87a1000900ee1a080a50e8a0bec0238321051e07ac0e7882f111a170c2e48aad007601c493c81d1091e102449e4081856a00e40d18b85014a0dbc3a282fb008e0c8414781eb2092425c4ac8a1f0101029617d874506420bdc05287e50075020604082fb008e0c843a2828f03d61edc2e1803b24f22ab41eb893c81030bec02383210e8a0a3c0f587f708c63d34631849900a249e40e587e6802b068c5c2820f002a00e415a836f05a6075c040831b17aa4d42040c497111e4d4200ac61906de00e402382b503ae052c63581a90756005401c82b506de171c2e0800d062a0b4c040828d050a0dfc9a8888f04f1005630c80470a8614f40c385e30e7e005463d43ab8072011c30c836f056a075c63581a91fbe13f42fc800d01020c54169828d0a524d4444786be841f2e1401c82b5041e464448483ab05f50cbe5c2833f0c1200e4023851112d629dc1b781e70892111c35185870b6e1764062832f0676017436487f9124a12d427886e2888f2e141b7844688931a74223c1b11afd110e44683211b521e9c5c8899b070d0b7e5c2803918ea0bac68d830d008e17ac26e84290f8a3c4c3e6842d18e22a9439982de885b17ac0a78be30a72175a214c5ab09ea0b4a00dc6630035026604c8004884f2d4c5af441990c20e5a1bac39d1c01033e1ba80ce84470d141a4821b044507ee39c81fb02ba1b542be835c83f71ce417383cf077e07ec2af8f5500e2165418e8d6a882b38f436b86dd02c600241e5873f094646ec006441390f20efc857440f8e5238aa206c12b21c91006208834506864a640f643ff877e01c20f6c3dd19be07b21dac08d03da01a21cdc4111e7e303494c834506920e6c23e4371876a0dc400643f7911a0fbe43c83bf13350f7e1d8846c876f217c0d643b1837e06e41d8439990c201121bcc1ad060f217c02242ed8172008a160c25f21fd090e3e88bec841f2e14428803883b7089c69441d396de068c1bc821e820720042b58802804b0ad47a48063056a396c1768ad714f60e3c51e802502060dbc2f381db15961d1402389090c3217347d785a50f6e2b842f58a3d121216742d285cd0c32011c3a285450cee0e6403881d3099e1bf456a41d3947a) (q (ReplayFast.packedGroup 6 0xcfc5a882f7005601a458589a1017600e418385110d2e2abc0b282b702ee2f246f9805514ea09cc5498ed107120d3c0a882fd031610dc1ab811901ca03c4096802304ea0034364876b055207cc16a8bd487131b8c6f984fb09d61df400f900684e701a458582731a210ade20c8b4701760bdc015803900d20c1c19f8b51155e059458589a10a221a5c3e3838902a210dc0c783e900220d5c23782b7047203c43fd802321390e260348b0b02da3b444bc83ab15250d46237905908d90cfe41e802a860316142c385ea80571064015833684bb0f9c80b847082a3050c1c5805b067d044e1f1831280571064570804500560b340c3839506fa29541808aae80570f3420c804500d22d1c5af870f163a2c2c57089a105ee1d4c05d85110d2e0e240a88aaf107e2d440bb8be700aa00ac53a830b04620d3c089825c805701143878b1d161601545f38aaf079a2684288869710da095c1e28a9306a2097472f8f5701be034c47b886b047a19e4250802b0bda295405a80e50c320e9c5ef43518606097c1f9834e84bb0fd480c838a82a301a405d82f708322b845af8b4707122c741e6804500d22d7c3878b0b15c2268405d85110d2e0e5c3958e5f07ae0d4433a83fd04ba17ac12280f50b1623840a8862a87af01a4585816d12f217641d580c515250e261e680450e1e2c7458589a10ea6144434b886d1e260e24557883f16a21f241eb8a93072e0f1472f8a75061606340a183f520320cfa1ebc7c9008a1c3c58e8b0b1e2626844078f571cbe0e2c069886b0cf206342f687fb01e609d21e2c41104e6489a0c6c193031a11ba1c4c0450e1e268434b838916a21f2472f80f702860cfc80c842b06fd0d3e081834e8717055c0a180df048a12f46c242d388760c0c978901d0206096a112c2250109005e1bc801716162d7c5a38241952645f41208b8e8227064c80c401790460bd4063851107861c3c0898e1910021ffc28c83032036005a089c70f02263c2436382410d89005e1fe838a802710445ea839716e6004c00b80cd05a50cfe496833e875710445ea82a302b502ee05d81bd8832011205dc06908322c2c2eb80bb05ee0eac3cb84ab0daa20f40de4337959221a41cb420d919a050c21a80f88177106458e806916be2bdc38d82f7075602ec5a88797041a46cc81c8760841b10645af82f7075602ec3cb86d5037b025c6e08bd4817701a458580bb072e175c58e8af703261b7c3cb871b15c21d4c2558f451a9a07cc0c38a75041a0c2c131814d05c2145419b8802817701a45858ae1017623b4564872914ea3a340de8a92817701a45858af70bae1e5c0348b0b15c212ac7a28d4d03e6061c53a830b029a145416f80ba87571064034852a87131d4c36f83970e560e1e6dc833686ff378c5ea437782860a0c122880086b7050c12282e886a30ba4141877f069f0a1c401433f848a0cbe021828310090c5633e902c861b091406f86b9171d032e4bc80ca860f12541cb43018c9e056217dc0f71b7200ce01987d8831b19e40c642f788320bae5ac8865072d0b7e5ea85d9043a3312007c26d0d8e33bc00742d397824a647e742bf87fa1b144b2826a856b0ec435140d7903a2fe2034c06901ad0abe431922c80d3192c08480270ca642bc1e38bf910ca2d64151881d00d21522147c2e102ed083e1078ad2804b0e24012428d9c2a462213cc0df0111083e59d8433157508364308af7163a138c33a85ea83cb10ac79f828080270a7c1f580690025076e59d8ae114aa023467f41d390c205520e1c8611fa9023633186671639005e00b8fcf02d202345eb8068830f2b841c98a74827710847524133a5da2ac2094c8631561033e0e98b7103c902ee0228a75139a36047e54095881e2fe2044c435082d020620d9060802b0a4c3b3400b802a0ad4005809500a60012030c36b0ec1002e0058004807320f4036400b85a6218415a803901120f3c038831b0276266c0678129001602ec023801506de0204966806104a204cc0b8c46103d505be00483dc80c3011c39982490346254c00680610da504ee15a8089002a00e4067800b017608341b7834100e207441e7818718a2377c30480e51a8204ea099c1610a3502260b782d280170054002800b03b60832005c2d3002a06140e1800502e204a401c8d67079e0efc038820f00160224099840f0121083e00a82b5025205c46b383bf079e01c40d1817903d70a8c842820707964a720e1c2d3000a00540b88185056a07ac447820d10c601cc10782eb002a04a401c82b5060e06b468e8667079e0efc03881c317660c02107c2b500ca02020f5c01505a6001415a81eb081605e20f5c12910f200120edc2b5019e00e405dd2e90175070e18d840705463e420dac7cd0789068e3f481ea8197032c3b0416f90c20efa0b5c7610aea032e1498070802b032c00a83771526181c548810990c20f1a024c1630a920122052c0a500a1032e00a837702d62a4c0658f0b107a05ba065c109002a0ddc3038a91152605ac63a82eb019605bc43083bf079e0ad400a837700722a4c4318a79081604a41b781c300e20c0415a801506ee00e4067836f063606d40d141c39a0a0efc038831b19a2103c93c8b80821300541bb8a9310c20ad4067801506ee05ac3038a911526218c53c81d1019605bc1ff8129007238ac15a836f0072033c094801506ee) (ReplayFast.packedGroup 6 0x3fe37186711cbe2ecc0b390a301be0a5448f813721390276582913d162e1f5c7f7809c81e30094013801700861eec07f87c510c2218c0788abe81ff009401387bb002e218443180f11585027689e8b1719263dcc72f90a304ee0472027c025039a057c00b4043802e00940e6802700d2010c02780070d761be4393872903fe021c3dd886100562b0c5198ab0810f1e5c3b18761139a46cc7a2404f907e010c0128069009e2b3456d8ad5002e0734013886d152e021c430886301fa2ac40318a7b013a03c43f587e9001a0dc40b182e7077e1d643af90af02b502763878ec312e602745678d0719ee31c47ab8085040a03fa043c04f152e20f404340f1903a03c2043c04f15b6009401387cd0f96010c0348acd0dbe02745678c711a3610b2027c83d009d016e44183091ee610f421d85b106ed013e027804300b6046441f808682a3005c01281cd004e1c3c43080fd00c605443878ec3180a05ec4418f73087a10ec1bb417b8e1e3b0c6028673103205a60b3887f05064c6a043c025004e021c55191212095021e00b8025039a009c387886101fa018c04381518ce216c418440879d86301404388831ee610f421d835a810f19cc1de88190872021a027c83f009d03c61e780ca809f20f4027405783d2259a027c119004a009c3e687cb0086016c00b81cd009e2a8c588843910c20df46388d8d203203f44c486ef150d013e6028025004e1f343e58043009e1dfc3be87f90569013e3878025004e1f2c02186df002e073436580f1153a013c1de8d8d1ee60d2c0a88a77101e015c362891d1ce1054643080fc81e31c3c36587cd0f9610e41be840510f63dcc5c786c506ae1ae4011805701e2050a07ec3cf077e2f6c645405b8232010c00b8025039a009c0348aff01fa016c41e814592f62be4336851911060c240af843b1d8616c40318a7f02ae203c0b380de827b25ec21c837d209630b4339815f14fe3b0c043c4df010e0a0c69e405b80d203f457f8119004a009c00b8043107a2be402d8e96823b0ec4350405b8f7619b44318ab5103a1f343e5897b087221841be8c71019606d40a1816d061a091402d82be8233009408c883d004e44f4441883f2105046641e80170dbe1d4c012913d162e20fc55481450bd603de2c882fa80af3dcc77c80d2802f005c01283b7004d005e00b8025004e0734430802b2311010e0128fc7004d005e17a9189004a009c02b885f00860094013801708ba01b461b80c700ae179c7e380f710be2cfc5a48d2900aa1b8c08c8a8b1da22ecc15c891f023a10f421d887f036e0c2208ecc2d015d046601281cd0072108c2c080710bb202d45b940f780d2372a02bc025004e005c063806d186e013442f8b15167e2d243368f7300ad013642f8b32802f005c8c4404390820cd200bc83d004a009c43080168073104443c4017804a073400b802b882600a61e787aa802f00940e683cf077e42bc43c802b004a01a43b5801700e20b448578028802f20fc0138cfb00160bd40f483c3104600e400b80c71cbe3d5c407870f10be0ff45538c7104d500e6248826d2346031c72f8f57198219b4188402b804a03dc0134025804a01140158178804b010c01c8025009a2d1c0fc8c4715260b340348b0b15c226843a987f710da00ac56480d987da09c419d8daf052902ee0c983f505ca0a3a02fc7ef01a501361cb8c470f22222c70a8be900be36440268bd480bf222c1048566809b0b3c23087670a5a0382021c28d004900e64a6802b9c2a00960de802b10820092015c039004a0a0441e802b129a2abc5a891f714e900ae05d802b0316462401cc025008600e422a85df06fe21047a74043804a210405d80250c0a00ac026805f0016010c067405f85d60bd4063804d01760094302913b080638ba026c83d0049010e20880690e7e38d410d8223253230341ee8cdf090a304c0268161001a0a240d485fd0a4a2e247e786d8804b036408c80bb0056017c06c8043004a099c0bd864f027900961668025253d0366021802b017603643cb818b075607bc72d824f01c503661bc804300be00ac06c8025059503661b78411134e0d141a1817b01aa07b410a83b501b205a41cb4043837a017c01580bb0a221a5c034841913422b845858b5f163a09cc5648275107e2d44381839717c2054453a830b023a09740c6854b1f96040c1a78fff008610bc16c41518e7e099c98b8a9303e6326208ec7c917c21c0c185825d031a050c472892d02a2016c1f2832f08e20af40e282690722047437085ee82a3034c0a88daf0cf509d68c4827380d210645858b1d16be2b8401586c10176144434b886d072e0bac3a9803905be2d4422a8a930e062f843dd818b14ea0c2c8138fcb0206010c49789291319062e39f839e82a3406c14340f780d2386202fc02b017603dc005805f1c6a033a07bc0f7037904664a6804481ef00ac05d82f701ee04645708aaf025a1c9c39f9242825b2b24050931713f62a4a08cc94d01ef00ac17b87970ea61b0405d85110d2e01a44368397075600e420c8b5115c22c2c5af8b1d155e2a4c3818ed101ee23bc5f08143125a24ec22a87bb05d236bc3c68043244100e60158797075602ec3938df5262e133c857839f139a056a015c1bd023200ac420803906fa106455740398072046620c8ae0807300e419b894d007300ac4208419168e)))) (q (q (ReplayFast.packedGroup 6 0x600080fa811300ac3d081fb06e20f2443a8cde80fb2d44557866100be29d4385819b179206542c981d480bf1e840fd405d802e000c02dc7a1005f0f3c1df8071043a3b8c1304027802e000c3d08d531a8d008e03491e6803f0f3c1df85d70bb201c415982ec80070de402d8b5910ca000a00ec1bf02e60774238846d125a0b6c0a1400380d2016c585802516762d1c5ac8ae11342005c3fb805d1ee6009c0318a9300062d4437e87770fde04ac06f89070046007464a8a551dde29d43fb9179061e329c0ab87d104861b8c6f98af709ba13ac3a28609008e007c676854080472c2c4d08f730dfa017c46687770fde1fdc58e85ed192623f457b82770d4206e40e083b1003a0a4452a87d314ea2abc07c8047220e1d141d38d8b0f65000e41e86df00b6009c549802500c601a45858ae1167601747b98b4713422c7472f85eb04e2034c48e80230e2a00bc00184f306021a6a017c27106cd008e5858b471cbe3dcc4d08b1d04e2034c48e85eb0bda1b7c41f8aaf1b3e33dc011800303fa2f6436384f300fa00ba011cb1d01ea268413880df01a62c2c18c802309d248ec3648157041a0cc412f8d8e804f0174034805b1616009459d8b4716b22b844d080170fee02ac8c488671cbe33740138b510dfa024c58e808903822954075884114ea2abc487910117921f441d84093968e2d4437e8e5f06563dcc4d0886d11fa024c52a80eb14ea243c88080d304b603440a1409396a223f45a38e5f1ee6268467b80bb0139009e034805b1616009459d8b4716b201740558e5f23122b847b989a1107a2c742f685eb107e2abc90280f51b3e03ac057824b14ea13a46ca8093004e0d4c82b40ab80d22c2c5a38ae1002e0dbc0c3839506fa2954557883f02b22d4437e8841163a04042f584ab1c0613743a28047134902261e68b0b168e1bf43bb832b1ee6268443686a10112210405f827701ce2aba02ec06900b62c2c0128b3b168e2d6457089a1002e1fdc02e8b510dfa1ddc8c488670182018c1658f570fde017c095801d120e2ecc0558b1d10822abc8bc830f194e050c3e88ed881571bf47ab805f11c21fbc3bb81110cde03b40a987d31292441c4ad85e9046e02ac0cf40c1804a2cec570801700d203040c3839501d62952060cb0b168e33744338b510dfa1ddc4d087f7018229540758a75121e44040768b1d10822abc1af908d04dd03b633788fd026a0ec449881dc81830cac5858b4716a21bf43bb89a110da070483380c10112096c06f8b1d0582068479d40eb88220ecc8cb834301aa0efc07640c1879a0cac2f38b0b10da21045a38b510dfa0704044877713422abc8bc80c1017e037c12b91f703c60d7a060c1c101821a8c0758120817f096c20640898ef232ba02ec83f0111007672f8f57071a080c02e811101860ccc49888b50039022641e805b15c22abc0348b0b004a2cec5a38e5f2312268458e8d9f0cd602bc03b8f5704e2034c06f81430112363c11a8366815f016c5708aaf06fa01a4585802516762d1c72f8b591342005c3fb8cdd015e092c53a80bf037e40640ee843505b102fe05f8279004d02fe3bc89c2804f0df41ab8355004e03d4115811e815f2bdc3968257015e295402383b3104e34dc07840af838203bc092409d83820d9479d405b90c246948bd802500d2016c04e80170fee02bc420802500b6027403480170fee3864026885f16921f5c37e89911ee621b458a92cf11fa397c07b8a8b04e20a546f380f3017d03de0348025002e1fdc02d809d015e013470c918910be2d243eb92cf162a397c07286fd1ee6218c07b88830dca10ac113839b073a0db207bc32b169221b443e80f707260a2c93380ff877e056207bc8fd13220bcc6f3825b01a102be70c9189173a217c7b98991167e0cd49328aa71692397c44182f308821f548fb812b015d027602d883f107a1b7c00b87f7013903c620882b1077e1fb41a2409d90be2c5419a9265154e17ac07b888280b70bd401086710ce60274034805b1c3221ec42080170fee0f548bd885f13220cd45538b4905e641344778e5f01d301fc057c3b1120e0d4202fc77700bd027641e805b8042010e3368822804f1de40f04021804a3f1a00bc025004e21840108025004e05e41df83cf215e005c01281cd1915008601281cd004e00840218861005604a2021c025039a005c010805b0f761aec37c8069000e018c3cb8be903120f8402180271f8e0454430886300564a84561896f14f210947ab82b3058a0b3c23085710fe60da416b81b72025016e3cb8be90312082a010c043002e00940e6802700d221b4036802112e62b3456d8ad515ae218407e806314f6013e0f3886304490086021806d002e1d4c01281cd004e01a4436804f00c630dc7e380f1013a03fc02d8b3d150e3d5c057888306121f5c21e811d0b62055c0db82830042325a057cf570ce219cc43f86ef015e0c0c0748103075102be0578f7b0bad04762db9012815f2624141922107e205d202dc86d00d2009401380170ea6010c02780631f8e073403680f1013a03fc61b8ec302a2179c02d8ec3186e19c433981690ce619c47618863186e2a248838d7100aa0b4c09a82b5124a16e405740ff95fe051409e92b4813b3f1c0368c37160a2d045a58a8d220e02742f380ff1ee61f5c441819d1cbe10e4851812b052a23ec08ccd0d0479) (q (ReplayFast.packedGroup 6 0x7600587530fee21844d08ae116162d1c54985d903f2031405e83130bae094c1f884bd052a1b1a008c001073200044ca80010006009403484110022001c5708b0b167633fc2ec8a55016a182c8cb847d07ba0d8c0be82ad07b5004600b8003082200043a987f7004a01a4436800713422b845858b3b168e2abc04686650cd20df42eb85d9176620f425e80b516a2182c1a2801d03e641a414a82f320ba07940e0847d07662952003c8610003000c00b802500d2000402e8007004207fc00880728043017439c88ed05de0f3c1ae401180d2005c001800100220174003802500c621045648ab1157629e49168ab7107e4c4c55f87d70041008e4068be880432ad47ab8abf12de2adc8af8c2311fa1cdc0ab931701be07cc64b401180420944034801700060004010800700224bb40348017000600040108007004a00440ff873910c604b45574011804a018c14080030ea6005c3fb806915922a544b78ab1156a2aec53c86ef1da232fc1ab8027156e20f455f91f711de08e452d80790e72220c47687d50a22308c0ec82770d3d001e00380a10e6e384c14991b310ee0042000c001008a05e4010c3bf0006005c3c88049004500060008017000601740994001802e000c02e87530fee0094034886d004226845858b47159207e4000806301b22a4a000c02500422cec0348b0b00062d1c0fc801700020174564883f16a2016c0198431085e01647b9807f00be1a6c2c486e280b30174564842f08622d1c0fc8b510ea61fdc43683cf077e01c415980370dc6163c0f1814300be24a44968059037e1e2c5cb81dc806f164c01b405b804200040c3839501fe2952019c0fd161600cc43a8cff14aa0e749414033968e07e45a882f300ba2b2402d832b13421e443a987f710da01840bb86e30b1e022402f8231046e00ca030c0fd16a21eec03083cf077e21d4038809d05ba11bc0e08a55073a01ec1a1409d8b26029c044c66f1eed008600b80030002017401280690042083c905805d08662ad4219805d107e2afc37e843d0876024c43e86e300ff3dcc408805f879e0efc7a380a68043005c001805d0ea61fdc012805f01120084031886310da2af453c896f00fd0086044805f0042005c0018001004a02741c9839510c6017452d80ff1475027602e886d10c60272053c143048e397c069409d86562af44b782f31cbe024c3eb88831ee61f5412d83de812721049164089802e000c000805d00fb20fc637405f802e000c02e8069254101763c88049077e008e85783dd054600461e780708003000c3a980170fee0094034886d000226845708b0b16762d1c557837d00222d44011828115920bcc19e89cb0472016c08980339cbe00ca02dc1bf07ce11b2019c31f052a41a2011c37d13421d4c43683cd00662a4c7ab90a31186397c09540118006005c0128067004601748f84001804a01a4008805f00020a04950813300c6015c4318a95157a29e455f835505e608e41b3400180be01a4012801100c6015c43683cd00022b3456a8a7b15ae1bf485182248003017c03480250022018c02b80030ea6005c3fb886d173a000443e887f24b610ec21c83c115362a8c7ab90a318461bf488380df052a393447b8118800300945ce8003002e017c008806300ae1d4c3fb886d00b6000403e8aa314ee01fe37e8e5f05e63d5c14a833a80fb000c00b879100921d4c3fb802717620d5c47780e500f2220c3dd806120e62efc08740798ce219cc097807f11be241c1a881c100f9000602b8b3d154a2a2472f802706aa0d5c7ab86ef01be0a5446d88f71286343464a80891106110403c8001047d0226339807d8152176202dc025173a000c00b87910092017c034801100c6015c3fb8aff15362c045e58bb105e623bc02d869d064e220c0dc81c10bd61eec3ea81b300c241cc053405b8cc219c4336867300b604bc2b1905b11be42bc07d82e7062e0dac053405f804a004403180170006017414087530fee3f1c4318a95004e47fa02ec003002e1e443ef83cf02d500460018017006604a400b800300660a0403480250fee008c950832b10da3f1c4318a95157a25bc55f837d23ee004411d8e5f05e6016c4418f730faa0ec405f405b8ce219cc07440338f22012420883dd079e0efc95c4023802e000c3c880250fbe068c7f880610ec60a4c5ed83cf07a60f2c065816b05420b0c14e84590692003406680ad02fe06ba001c379000620cc4328003a31200cc42083cd006600940118b3300d22c0c56c8b591322005c0018b15107e19b45a4805b151617ac7b984ef09ce2bbc3eb931300be055c53688f513660a6439881d880b70efc67f8375149900ce8c48023004a005c3fb8b59166649945538335004e2c54001883d169202248fb8a6c804f19b418a88830bd63c4c6dc83270065008e01388412312217c0118027107e2d4458e802516762b844d080170006016c0318a931eae23f402e8c9315ee017c53a870b22024c4c0ab89b31846037a02fc7370f42341402f81a70d261e4c2e1882f063a09fa02ec8fd1eae2684330866f00be29d4385910102ae053c45a89b301be07642eb8c95096e08b40fa8efe80b7016c00b40278046000c00b802510be2b8459d802700ba2a4c7ab80b32312179c5a88aaf06fa23bc4d0807d011229d4385819b23ee26cc5e484370fa2053c0ec88dd19fe) (ReplayFast.packedGroup 6 0x245417340158002266c20e8487002a0a4c05192ef050900ce0008f4509a220fc0324007800e031c084800700262aa45278e87160a003c01a8a8d006629bc4308071107a2b0c7478b4a806b030c02e8d30800f003c084800700aa21848c48001083600d4200847b07b24a646fe827e80ab0004003841b0026003c430804384fe08742bb40078212017c03180790086042402c805f107a001c04a805514ed02567728c95149a306c5254007800e2a6a03cc85f00f22c0a02fc059002607fc00780010f2e218413f83bf0112017c02c801303fe0004007879710c209fc1df808914b62a5441e808f87f631ba044c1eb06f601aa02ec1f319da3d1202cc00f0066004c02c805d011e3f1c0218088811f01740098059001e0264312800f012a1eb4843405d8026016402e408b8f2e0004414809500c90166430800f00b201fe10c827e80b3004c03f806302120224330883d10c2196c0079189000200ac02c873f10e609fc1df8d05063649ec12a841508f62e0202cc10d10e60efc36e84d52366128c02c40898002462c03c81c680ff003c41e807f043201da03fc00f00fe1e5c0098f45262e1cfc08691b324a21d842d385a510c2016602c85fc80ff00041968064806f07fc058400f806e031c01b800f10c601cc561406f88fa0334110806f0ece0f6c1b5403790c6003c000803706464c8405a807f08fa020443083c71e090206000844b204901fe000841b1d4a01de430827e806f01dc8bd8077001e20fc8c48077006e003c00980011082217c5a492cf1bca03941138f9a80ef01dc2848073001d01de43180770026003c039800108c629e455a896f069a20fc55f87c51bca0ae44868841245a2adc441819305c2111203bc00f12c201ce430805a806f042401b8a49118a2a1a02dc0010896271c6f1805a806f004c387807300fe00dc0ff807680ff004c039800f10c201ee8c480010742102c22589c71b5a057466883fe80b705741ff401f8002112c117400f801e332400f800f0a11007e000801f00b60ebc018841b001e01ec4318ab520ea2aca03dc0810001018e0098fc680b7003c005870f17de018c000846310da218c53c805b1569018e4b0800f801e018c063400f80c645ec031801f0002003c03d80311f82495c0f98cf115de33bc581407b8e1e0f34005807797de0004231886d10be0b2c8aa8084801f018c00f800100ee00c47e0925703e6003c0e3407780c6002c1e680010e1e2fbc43083c7038e118c43682cb00b702140fe820506cd015603f8a56803f01546648055011e007c009805500b60aac4318a5b107a17fc881405580aa38bc02a801f0026217c5998a4d00ee20f42458b1480ef0aac036c45d24990156084805510c201c202ac01f021202740368013003e042402a866d00f601dc8908af914c62f74521407b811201ec5248c95150d01ee00f82ab1c8631041e6800108c621b40458089003e20f403d4089803e0424530883d1e66281c580406d803e0424430807100da2d045548a6f160a2a345ee8a4e80e3000420580fd079e0efc03882a31bc60f7423d850a80db042400f8e43055631041e6800108c621b404e806d0112027c0458a48813f33dc5318a8117ba2c4204ecaa3153629dc51c8a5901860e32044c01f02120aac7218c4100020f34231886d00da20f4044807b011728dc0588a3481132cf43e2855480f701ec5ee807f9e16281c544407b992a295a036cc410002118c4368aff14fe4a040424055965e2a8457e8a47150a2f74533404f907a019200fc04f1992013c009805b0026013c00f8109107a48f4338867300da4a844318c37157a2a5451d8abf0f8a0594372805520ce0e2a00fc04f1992004c027805b009e004c084923d10c24a844318abd152a28ec3878385107a440c3e28df3003d013e000804f075a04240318400809f01cc8c580730212004c00081c71f8e01ec33680c71046042400580730002071c02b885f05962cfc41e870f0002118c4368b3f009e2d2203dc0c700f3015c005885f154e293454584411922347c1c282bb067101ce031810910c601a653c89511569018e430804880c3217c59f8b9715dd017e91691a880bb2184024805b855e0d8202cc09f05cd012600083cf077e25e403882a302e100e60008653011500de8ac81ee802700044d180128067000420d9076802700040648419168e2d7c5ac876d0c962c2c12080131c51009e22582e2804b032400040138ca20004064888f002600e200bc199002d00763348812802f236c0ab80fb1f71004608385d70cc635a46ac829718460372003cb0114c2135c5034003882200e45c88bcd02fa07b2000c001073200740128011002e000c3c8806910da001c58585d70956009c36a8f450e7227348f88c1d08c207c409f402796162a4c2eb85d91eae2b844d087530fee2d1c0fc8e5f04f61b1c1388294804721046a28b1c80430c147bb401d8002001c0aa8069004a001c0008b0b0bb202d40088411068a0e7442081da802300740018011002e01a40038ae116162abc54985d709563d147af81f30e6e1ce4848808707c2008a00ec0170006004461f80cf00021e443a987f7004a01a40038ae116162cec5578a750bae166c2558f451a8e3d7c0f98b510df21cdc1198af704ca098c289851505fe1ba401b869a8023000400b800300d221b400e88690021))) (q (q (ReplayFast.packedGroup 6 0x400a8b5123262d6405b8154802b001c00080090836005c8308a54801f002400083ad000e003c73f8b0a801f00e4004400d955e005452a4009800e004c006800f001247c402d8009001e001c00991f10102273454980010816003400d8b0b192a175c52a84ab064a1b740e887aa803700240078007002647c404089cd001a00cc7ea4009800e0034007801b107e0f1c00e800900b2462200ec03d108246fa00dc00700262cec549800d001e006c57b873f01322c2c64a8a55008e008a00dc00700262cec007883f00422d42007c00d000e004c5af8001155e003c5ac801b003a29d48f8840b23262d4400f8727005237d436b84c704fe2734109816e803f004c003800d001e007c00d801d23e22d7c5ac8a75155e002c54983c71616000438e8117167626842318af70b721f0c2bd80291a3a1a8c0c7802b095612dc36e838303e63e82015c5170bba163c06281c8805321cc015401d8036007c003800f16b22abc0068a9300262cec5af89a10002118c12b801d161600a45a884270e0645e401a805d15ed00d62dc88b70b6a48847ab82a48053003400d8029081e09fa00fc0071526295400d83c71fb500761e3801b800e003c7ea40178026001c59d8aaf002b40ec4ab400f801a001c00980010f2e00548f8805f001e2c2c2eb84ab1e8a30744e6857308c20f6c1038974801f001c5af8013002a29d400691f100be003c5578b3b0002020c06b804d0f760fe45038b50802b003c08b800d0f2e001c5498aaf0016004c59d800108c6022c585801500ba1e5c02f8013000e022c59d8b5f15ee23b4394827f079e34746e08661236631f45bd82e70bbe245200acb5f13423d5c2ec85d7017a041c00e84ab1a9a1b545a880750e7e2bdc2dc84ad1ab21a8c00b89db0391003e0068797000e2abc54980130002295401a8b0b078e022c8f881ab08162fe432982a300d6118410380e1058e25b46d682c9091d00360038b5f168e004c59d800f161600040068015022e2a4c4d08463108220fc58e8b510e1e23f40f38e5f1eae3b9c2eb89bb096a19bc153400f800e2d7c5a38013001e0f1c0038013000200540418b1d001a2cec6a080e5003647c4205844b01023e6c6ed883f0349006e00980071676000441f80650c261d540d88c5a802b004c0038a9314aa006c585838f002a2d1a00dc013000e2d7c5a3800f000e004c59d800d168e2d7c00f91f1078e2a4c52a838f0e1e268412b884107762c742508d691a8220fc5a890a317ce13b400d400d800e2d7c5a38013001a003e5ac876d005900360038b5f168e1c3c549801300162684000846310da003401b8a74801b004c0038b47001e0154585804f022e1d4c5af870f15262abc0058b3b1342000423183b900922b241f68bb315ee011c02b8b1d1b3e085c72f8b510e66092403180690ed61dfc12281a30706401c0068d95016a072c0a18ddf01ca3ee2034c3fd070e2002031c25705fa368482482b30549015e0238ac907da0ee45af8b4716762684304883d16a200b485181650efa037c80380b518a2051c0d880e503761a7411486a280ab0f1c027c013000e2a4c0278a7500162d7c387820303fe2684000846310da0212027c00716be1c3c549800b13420004231886d009e2c2c7ab85d9017a175c12988690109013e00083b9000e004c59d8b5f01062c740468d4101ca013430980471c120522026c08d2269003e009800714aa2d1c549800b001e2c2c00ac1f70059003e1e3800714aa2d1c549801300162abc59d903b192a2c74585800f14ea0054300883d06e62d42007c00700262cec5af8b470e1e268412b83bb005a003c0aa4015809e0002007c76b0002118c43683cd028207cc5fc82a30215001e0038001002a0ebc20d800f10c2049c13f4015801e218400a80c700be332200ac063002a2184003800f00260004026800900aa07fc049807d0f8a0e8c441842b1a52089c874836d20fe2ada02ac00f10c20134003805d0001013600a810910c2003c026805b00d24622026c10900260054430800f007a4624000844b138e20fc0ae80810cb61eac13f83bf0792086493d829f082900f63cb805f107e015200ac015018e0134084803d002a218413f82b310be002c02b8aa7151629b4581871d00f219b458a883d00d901e634d869d0882063c4ec81b6809b0054009804c807b21840038001001e017400a918b0016042402b80630002001c1dc801510c2003c01581c704fe21cc20782190636042c0b08285007a217c5458ee710a611745538aef1d3a2d2468e88030a3a37cc3398da102710056430800f00be3324007886100be1e5c0848007002600540ff8e0d14b62a54034808f1aa637d2034c05f010e23b4375809680bf1e5c000827f077e022200ac0010772005402ec34104fd005602480010f2e0fbc4768729235e48f42dc805d002a09fc10c831b259a48cc821405d8df200f413e83a50a3d016e004805e800f001c007800100b60c8c10e807680b7001c007805b10c201748c580098002271c040816304fe0f2c14d829f001a002427b8e2680bb218402e805b000e003c8c4805f8002271c040815d139a1eac36b883f012d0176430800700b6004c03d405b80260424003800f10c2016c02c81ff00d1016602d883f00b21cfc03f931680b31e5c02ac27f079e0efc6e091b309aa1d8492885df0b4e) (ReplayFast.packedGroup 5 0x74a00ac00f0023001c0228011076d004e46781ac8023001c1288073008900360068011002e00947ea800e8023005c0088b1d0026003400b80191faa00044468011170e065c033879115262cec5a8808d1282324c0528af68027005c0068015001a004c8c4401580020c844468b87032e00545858a930a92114c1e891ea8033003c0064017801a2184007c001111a003a00ac0250f220004190888d1062014421f8ff0802700041d0840b0896318a008c001001a2234190801500221e8439c86bb1b52004c00c8017107a006a00cc001111a1e840c140138002223439c86bb0f42073c4278012802b00640004011801a00045c3800d00022234008803b002a005e42080a4802b14ac006801110c2000401d83f68023005441e800d0022005c00d876b172205b400e804515262d1c5858b510dfa0cea00ec00d107a0054008801700361ea403b401b80020c843a2888d184e266c02889e302460be4474401780020c843a2888d184e0962008c011002e21841bc8e190002003444683ef0ed6018200bc001001a22343c8886107dd0056000800d002e2e1c00a40178002075c1dc8328802b0034000834708320042009c0010642223444289e31b520be42e5899b256500465498b0b1c06328c52a400f87de1ea413f400d800e0de4004c007008a21840248178800f00040038009002a2c2c0c88013000e2d7c0078a75001a0004004841b155e004400b8b512326010c5ac40178022001c00a8013001e2c2c00680010012005c018804b107a093400d87ab005d006e1d781d101aa052a00bc00d0022001c0078a75155e0e0400a801316be2c2c0048b3b1342295441e8b1d1b3e33dc833866b002e2bdc39387b904fd005e38e85b9007e0bc409884ab100a2ef40a64011800e003c53a8aaf070200540098b5f0e3a2c2c00686c1001200042ec85d7095600445a8823323262d646308f450daa07cc04b82650062295408d835880232cec58586c10dbe00444ab4015801a2904004400d80020024009800716be2d1c0069321016a14d4000832303e64c8420d881501b633c45ac897917f204ec16182c908c20602006c00716be2d1c387800900262abc0078a7507020054585800d002e2d440168233140e1fec1df826303e61b0c1304017800e000400480170062295400a8b0b168e2abc0078a7507022d7c4d0883d163a33dc0778bb51cbe419c2f78fb903be080451f4017800e0054295400d8026001c00a8b0b168e2abc0078a7507022d7c0048b3b134200045d985d91cbe2bdc2eb8107006212d452a9067017200345a8802d02ca01043bf8669067100561e38007155e003c53a8b5f0012)) (q (ReplayFast.packedGroup 3 0x2440718007030a0034009821e8013000400180c90386003a001c00900060004082800a80070004004841b0006002c00880428007000c0228179001600240068001002203f4038887304fe0f3c1d78fc1042201bc633401180060e62005c3790007000400480070006065c8c440038002065c44680028013002c000801100a60022008c00b008a0edc005c0070016005c000888d0f4200548c4400b800e00045c38007001e0004008800b001a118c4368861168e26845498a7504962c2c10185d703a612f41e681410d8d005e000888d001a2fa42cb899a802b383c00040118002004444680272312000400880150136) (ReplayFast.packedGroup 1 0x50002000c4d18007037a000a003c0030012311c00340098002000c0648009000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  intro h44 h58 h61 h64 h110 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2881 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3989,Z858,Z858⟩,Z1505,Z2251⟩,⟨⟨(R u71 Z301 71),Z3231,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4053,Z995,Z995⟩,Z1623,Z2408⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,⟨Z1170,Z4117,Z1170,Z1170⟩,Z1780,Z2651⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1384,(R u110 (R u70 Z1951 70) 110),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2901,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z4005,Z894,Z894⟩,Z1525,Z2271⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3315 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4069,Z1037,Z1037⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3645,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1207,Z4133,Z1207,Z1207⟩,Z1826,Z2667⟩,⟨⟨(R u71 Z721 71),(R Z3937 u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,(R u71 Z2000 71),Z2790⟩⟩,⟨⟨⟨Z162,(R u123 (R u121 Z3041 121) 123),Z162,Z162⟩,⟨Z925,Z4021,Z925,Z925⟩,Z1552,(R u110 Z2361 110)⟩,⟨⟨Z434,Z3378,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4085,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2541⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,⟨(R Z1316 u89 89),Z4149,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1849,Z2690⟩,⟨⟨Z758,Z3955,Z758,Z758⟩,Z1422,Z2042,Z2809⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4037,Z963,Z963⟩,(R Z1586 u127 127),Z2382⟩,⟨⟨Z472,Z3441,Z472,Z472⟩,⟨(R u7 Z1127 7),(R Z4101 u127 127),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2613⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,⟨(R u123 Z1355 123),Z4165,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R Z1902 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z791,Z3973,Z791,Z791⟩,Z1481,(R u110 Z2156 110),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2887,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3993,Z868,Z868⟩,Z1510,Z2258⟩,⟨⟨(R u71 Z309 71),Z3303,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,Z1629,Z2413⟩,⟨⟨Z512,Z3602,Z512,Z512⟩,⟨Z1178,Z4121,Z1178,Z1178⟩,Z1795,Z2655⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3925,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1388,(R u7 Z1968 7),Z2776⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2905,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z899,Z4009,Z899,Z899⟩,Z1533,Z2276⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4073,Z1045,Z1045⟩,(R (R Z1687 u105 105) u113 113),Z2466⟩,⟨⟨Z554,Z3663,Z554,Z554⟩,⟨Z1214,Z4137,Z1214,Z1214⟩,Z1831,Z2677⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,Z2005,Z2794⟩⟩,⟨⟨⟨Z188,(R u123 Z3085 123),Z188,Z188⟩,⟨Z931,Z4025,Z931,Z931⟩,Z1560,(R u110 Z2366 110)⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,⟨(R u70 Z1095 70),(R Z4089 u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,⟨(R (R Z1320 u89 89) u122 122),Z4153,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1875 u5 5),Z2694⟩,⟨⟨Z769,Z3959,Z769,Z769⟩,Z1426,Z2049,Z2813⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z977 u148 148),Z4041,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1601,Z2386⟩,⟨⟨Z478,Z3471,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4105,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1757,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3908,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 Z1367 123),(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R Z3977 u127 127),(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1485,Z2188,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2892,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3997,Z876,Z876⟩,Z1514,Z2263⟩,⟨⟨(R u71 Z313 71),Z3307,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,Z1635,(R Z2432 u127 127)⟩,⟨⟨Z524,Z3611,Z524,Z524⟩,⟨Z1190,Z4125,Z1190,Z1190⟩,Z1799,Z2659⟩,⟨⟨(R u7 Z695 7),Z3929,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,(R u7 Z1977 7),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,(R Z4013 u127 127),Z905,Z905⟩,Z1537,(R u110 Z2311 110)⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4077,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1698,(R u110 Z2472 110)⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨Z1286,Z4141,Z1286,Z1286⟩,Z1837,Z2681⟩,⟨⟨Z739,Z3947,Z739,Z739⟩,Z1414,Z2019,Z2801⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3096,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z4029,Z947,Z947⟩,Z1565,(R u110 Z2371 110)⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4093,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1733,Z2583⟩,⟨⟨(R Z601 u5 5),Z3871,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,(R Z4157 u127 127),Z1328,Z1328⟩,Z1884,Z2698⟩,⟨⟨Z777,Z3965,Z777,Z777⟩,(R u61 Z1437 61),Z2061,Z2818⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4045,Z982,Z982⟩,(R (R Z1613 u64 64) u160 160),Z2390⟩,⟨⟨Z486,Z3491,Z486,Z486⟩,⟨(R u71 Z1150 71),Z4109,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,(R u123 Z2638 123)⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1376,(R u70 Z1938 70),Z2756⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1492,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z4001,Z884,Z884⟩,Z1519,Z2267⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3311 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z4065,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1639,Z2444⟩,⟨⟨Z528,Z3639,Z528,Z528⟩,⟨Z1198,Z4129,Z1198,Z1198⟩,(R (R Z1821 u44 44) u164 164),Z2663⟩,⟨⟨(R Z709 u143 143),Z3933,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1402,(R u71 Z1993 71),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4017,Z913,Z913⟩,Z1541,(R u110 Z2357 110)⟩,⟨⟨Z425,Z3372,Z425,Z425⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R u110 Z2477 110)⟩,⟨⟨Z566,Z3757,Z566,Z566⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z4145,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,Z1843,Z2686⟩,⟨⟨Z749,Z3951,Z749,Z749⟩,Z1418,Z2028,Z2805⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u61 (R u57 Z3110 57) 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4033,Z952,Z952⟩,(R Z1582 u127 127),(R u110 Z2377 110)⟩,⟨⟨Z463,Z3422,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4097,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R Z2590 u113 113)⟩,⟨⟨Z612,Z3898,Z612,Z612⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z4161 u127 127),(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,Z1892,Z2729⟩,⟨⟨Z786,Z3969,Z786,Z786⟩,(R (R Z1477 u89 89) u125 125),(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z2829⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3206 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4049,Z990,Z990⟩,Z1619,Z2395⟩,⟨⟨Z495,Z3501,Z495,Z495⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2647⟩,⟨⟨(R u70 Z664 70),Z3916,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1380,(R u110 (R u70 Z1946 70) 110),Z2760⟩,⟨⟨Z850,Z3985,Z850,Z850⟩,Z1497,Z2214,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2884 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3990,Z860,Z860⟩,Z1506,Z2253⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,Z4054,Z996,Z996⟩,Z1626,Z2409⟩,⟨⟨Z506,Z3546,Z506,Z506⟩,⟨Z1172,Z4118,Z1172,Z1172⟩,Z1783,Z2652⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3921,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1385,Z1958,Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2902,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z4006,Z895,Z895⟩,Z1526,Z2272⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,(R u65 Z1670 65),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3647,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1210,Z4134,Z1210,Z1210⟩,Z1828,Z2674⟩,⟨⟨(R u71 Z723 71),(R Z3938 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1407,(R u71 Z2002 71),Z2791⟩⟩,⟨⟨⟨Z163,(R (R u123 Z3050 123) u127 127),Z163,Z163⟩,⟨Z926,Z4022,Z926,Z926⟩,Z1553,(R u110 Z2362 110)⟩,⟨⟨Z437,Z3380,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2560⟩,⟨⟨Z575,Z3820,Z575,Z575⟩,⟨(R (R Z1317 u89 89) u122 122),Z4150,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1850,Z2691⟩,⟨⟨Z760,Z3956,Z760,Z760⟩,Z1423,Z2043,Z2810⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u148 148),Z4038,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1587,Z2383⟩,⟨⟨Z473,Z3446,Z473,Z473⟩,⟨(R u7 Z1129 7),Z4102,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,⟨(R u123 Z1357 123),(R Z4166 u127 127),(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z3974,Z792,Z792⟩,Z1482,(R u110 Z2161 110),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2889,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3994,Z872,Z872⟩,Z1511,Z2259⟩,⟨⟨(R u71 Z310 71),Z3304,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z4058,Z1001,Z1001⟩,Z1631,Z2415⟩,⟨⟨Z513,Z3603,Z513,Z513⟩,⟨Z1181,(R Z4122 u127 127),Z1181,Z1181⟩,Z1796,Z2656⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1389,(R u7 Z1971 7),Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z4010,Z900,Z900⟩,Z1534,(R (R (R Z2298 u41 41) u46 46) u173 173)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3321,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1048,Z4074,Z1048,Z1048⟩,Z1693,Z2468⟩,⟨⟨Z555,Z3670,Z555,Z555⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,Z1832,Z2678⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1411,Z2011,Z2796⟩⟩,⟨⟨⟨Z189,(R u123 Z3086 123),Z189,Z189⟩,⟨Z933,Z4026,Z933,Z933⟩,Z1561,(R u110 Z2367 110)⟩,⟨⟨Z448,Z3386,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4090,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z579,Z3865,Z579,Z579⟩,⟨(R Z1321 u122 122),Z4154,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1876 u5 5),Z2695⟩,⟨⟨Z771,Z3960,Z771,Z771⟩,Z1427,Z2051,Z2814⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 Z3129 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z4042,Z978,Z978⟩,(R (R Z1609 u64 64) u160 160),Z2387⟩,⟨⟨Z480,Z3472,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4106,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1758,(R u123 Z2625 123)⟩,⟨⟨(R Z630 u69 69),Z3909,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u123 Z1368 123),(R u6 Z1921 6),Z2753⟩,⟨⟨(R u65 Z821 65),(R Z3978 u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2893,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3998,Z878,Z878⟩,Z1516,Z2264⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3308,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1005,(R Z4062 u127 127),Z1005,Z1005⟩,Z1636,(R Z2433 u127 127)⟩,⟨⟨Z525,Z3613,Z525,Z525⟩,⟨Z1191,Z4126,Z1191,Z1191⟩,Z1803,Z2660⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u7 Z1978 7),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z4014 u127 127),Z907,Z907⟩,Z1538,Z2317⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3352,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z4078,Z1057,Z1057⟩,Z1699,(R u110 Z2473 110)⟩,⟨⟨Z561,Z3750,Z561,Z561⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4142,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1838,Z2683⟩,⟨⟨Z743,Z3948,Z743,Z743⟩,Z1415,Z2022,Z2802⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z949,Z4030,Z949,Z949⟩,Z1566,(R u110 Z2372 110)⟩,⟨⟨Z457,Z3413,Z457,Z457⟩,⟨(R u70 Z1103 70),Z4094,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,Z2586⟩,⟨⟨(R Z604 u5 5),Z3872,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1339,Z4158,Z1339,Z1339⟩,Z1886,Z2700⟩,⟨⟨Z778,Z3966,Z778,Z778⟩,Z1456,Z2063,Z2819⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u110 Z3198 110),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z984,Z4046,Z984,Z984⟩,Z1614,Z2392⟩,⟨⟨Z487,Z3495,Z487,Z487⟩,⟨(R u71 Z1152 71),Z4110,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,Z2639⟩,⟨⟨(R u6 Z650 6),Z3913,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R u110 (R u70 Z1940 70) 110),Z2757⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,Z1493,(R (R (R Z2196 u41 41) u59 59) u171 171),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2898,Z35,Z35⟩,⟨Z886,Z4002,Z886,Z886⟩,Z1520,Z2268⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3312 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4066,Z1032,Z1032⟩,Z1640,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨Z1200,Z4130,Z1200,Z1200⟩,(R (R Z1823 u44 44) u164 164),Z2664⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1403,(R u71 Z1994 71),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3029 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z4018,Z916,Z916⟩,Z1543,(R u110 Z2358 110)⟩,⟨⟨Z428,Z3373,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4082,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2479⟩,⟨⟨Z567,Z3810,Z567,Z567⟩,⟨(R (R Z1295 u58 58) u154 154),(R Z4146 u127 127),(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1846,Z2687⟩,⟨⟨Z751,Z3952,Z751,Z751⟩,Z1419,Z2033,Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 (R u57 Z3111 57) 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z4034,Z954,Z954⟩,(R Z1583 u127 127),(R u110 Z2378 110)⟩,⟨⟨Z466,Z3424,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4098,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1745,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z613,Z3900,Z613,Z613⟩,⟨(R (R Z1347 u59 59) u155 155),Z4162,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1895,Z2730⟩,⟨⟨Z787,Z3970,Z787,Z787⟩,(R Z1478 u125 125),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2830⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u61 Z3225 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z4050,Z992,Z992⟩,Z1620,Z2399⟩,⟨⟨Z496,Z3505,Z496,Z496⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,Z1775,Z2648⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1381,(R u70 Z1947 70),Z2764⟩,⟨⟨Z852,Z3986,Z852,Z852⟩,Z1499,(R u123 Z2216 123),Z2863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2885 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3991,Z863,Z863⟩,Z1508,Z2254⟩,⟨⟨(R u71 Z303 71),Z3301,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z4055,Z998,Z998⟩,Z1627,Z2410⟩,⟨⟨Z507,Z3547,Z507,Z507⟩,⟨Z1174,Z4119,Z1174,Z1174⟩,Z1784,Z2653⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R u7 Z1965 7),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2903,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4007,Z896,Z896⟩,Z1528,Z2273⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,(R u65 Z1673 65),(R u110 Z2463 110)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3651,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1212,Z4135,Z1212,Z1212⟩,Z1829,Z2675⟩,⟨⟨(R u71 Z726 71),Z3940,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1408,(R u71 Z2003 71),Z2792⟩⟩,⟨⟨⟨Z164,Z3052,Z164,Z164⟩,⟨Z928,Z4023,Z928,Z928⟩,Z1555,(R u110 Z2363 110)⟩,⟨⟨Z440,Z3382,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4087,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1721,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,⟨(R (R Z1318 u89 89) u122 122),Z4151,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1851,Z2692⟩,⟨⟨Z761,Z3957,Z761,Z761⟩,Z1424,Z2045,Z2811⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z975 u148 148),Z4039,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1590,Z2384⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4103,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,⟨Z1365,(R Z4167 u127 127),Z1365,Z1365⟩,(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3975,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,(R (R Z2167 u105 105) u122 122),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3995,Z873,Z873⟩,Z1512,Z2261⟩,⟨⟨(R u71 Z311 71),Z3305,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4059,Z1002,Z1002⟩,Z1633,Z2419⟩,⟨⟨Z521,Z3608,Z521,Z521⟩,⟨Z1184,Z4123,Z1184,Z1184⟩,Z1797,Z2657⟩,⟨⟨(R u7 Z691 7),Z3927,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,(R u7 Z1973 7),Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4011,Z902,Z902⟩,Z1535,(R u110 Z2304 110)⟩,⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4075,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2470⟩,⟨⟨Z557,Z3689,Z557,Z557⟩,⟨Z1280,(R Z4139 u127 127),Z1280,Z1280⟩,Z1833,Z2679⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1412,Z2013,Z2797⟩⟩,⟨⟨⟨Z190,(R u123 Z3087 123),Z190,Z190⟩,⟨Z939,Z4027,Z939,Z939⟩,Z1562,(R u110 Z2368 110)⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4091,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1730,Z2579⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,⟨Z1322,Z4155,Z1322,Z1322⟩,Z1879,Z2696⟩,⟨⟨Z772,Z3962,Z772,Z772⟩,Z1428,Z2054,Z2815⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z4043,Z979,Z979⟩,(R (R Z1610 u64 64) u160 160),Z2388⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4107,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,(R u123 Z2628 123)⟩,⟨⟨Z633,Z3910,Z633,Z633⟩,(R Z1369 u89 89),(R u6 Z1924 6),Z2754⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2895,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3999,Z880,Z880⟩,Z1517,Z2265⟩,⟨⟨Z315,Z3309,Z315,Z315⟩,⟨Z1015,Z4063,Z1015,Z1015⟩,Z1637,(R Z2434 u127 127)⟩,⟨⟨Z526,Z3632,Z526,Z526⟩,⟨Z1194,Z4127,Z1194,Z1194⟩,Z1812,Z2661⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1394,(R u71 Z1988 71),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2911,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4015,Z909,Z909⟩,Z1539,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R u110 Z2475 110)⟩,⟨⟨Z564,Z3754,Z564,Z564⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4143,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1839,Z2684⟩,⟨⟨Z745,Z3949,Z745,Z745⟩,Z1416,Z2023,Z2803⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3104 u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,(R Z4031 u127 127),Z950,Z950⟩,Z1571,(R u110 Z2374 110)⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨Z1105,Z4095,Z1105,Z1105⟩,Z1741,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z609,Z3896,Z609,Z609⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4159,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,Z1889,Z2703⟩,⟨⟨Z781,Z3967,Z781,Z781⟩,Z1468,Z2117,Z2823⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u110 Z3200 110),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,(R Z4047 u127 127),Z985,Z985⟩,Z1617,Z2393⟩,⟨⟨Z490,Z3498,Z490,Z490⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,(R u123 Z2640 123)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3914,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1378,(R u70 Z1941 70),Z2758⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,Z1494,(R u123 Z2206 123),(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2899,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z4003,Z889,Z889⟩,Z1522,Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3313 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4067,Z1034,Z1034⟩,(R u1 Z1644 1),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z532,Z3642,Z532,Z532⟩,⟨Z1202,(R Z4131 u127 127),Z1202,Z1202⟩,(R (R Z1824 u44 44) u164 164),Z2665⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1404,(R u71 Z1997 71),Z2787⟩⟩,⟨⟨⟨Z141,(R u123 (R u121 Z3039 121) 123),Z141,Z141⟩,⟨Z919,Z4019,Z919,Z919⟩,Z1544,(R u110 Z2359 110)⟩,⟨⟨Z431,Z3375,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4083,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2481⟩,⟨⟨Z569,Z3811,Z569,Z569⟩,⟨Z1306,Z4147,Z1306,Z1306⟩,Z1847,Z2688⟩,⟨⟨Z752,Z3953,Z752,Z752⟩,Z1420,Z2034,Z2807⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 (R u57 Z3112 57) 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4035,Z957,Z957⟩,(R Z1584 u127 127),(R u110 Z2380 110)⟩,⟨⟨Z468,Z3425,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4099,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,⟨(R (R (R Z1348 u25 25) u59 59) u155 155),Z4163,(R (R (R Z1348 u25 25) u59 59) u155 155),(R (R (R Z1348 u25 25) u59 59) u155 155)⟩,(R Z1900 u69 69),Z2736⟩,⟨⟨Z789,Z3971,Z789,Z789⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2832⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u61 Z3226 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z4051,Z993,Z993⟩,Z1621,Z2401⟩,⟨⟨Z501,Z3519,Z501,Z501⟩,⟨Z1163,Z4115,Z1163,Z1163⟩,Z1777,Z2649⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3918,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1382,(R u110 (R u70 Z1949 70) 110),Z2765⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,Z1500,(R Z2218 u105 105),Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3992,Z866,Z866⟩,Z1509,Z2256⟩,⟨⟨(R u71 Z308 71),Z3302,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4056,Z999,Z999⟩,Z1628,Z2412⟩,⟨⟨Z510,Z3550,Z510,Z510⟩,⟨Z1176,Z4120,Z1176,Z1176⟩,Z1786,Z2654⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3924,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1387,(R u7 Z1967 7),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2904,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4008,Z898,Z898⟩,Z1531,Z2275⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨Z1043,Z4072,Z1043,Z1043⟩,(R u65 Z1679 65),(R u110 Z2465 110)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3661,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1213,Z4136,Z1213,Z1213⟩,Z1830,Z2676⟩,⟨⟨(R u71 Z727 71),Z3941,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,(R u71 Z2004 71),Z2793⟩⟩,⟨⟨⟨Z187,(R u123 Z3083 123),Z187,Z187⟩,⟨Z929,Z4024,Z929,Z929⟩,Z1558,(R u110 Z2365 110)⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z577,Z3825,Z577,Z577⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4152 u127 127),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1874 u5 5),Z2693⟩,⟨⟨Z763,Z3958,Z763,Z763⟩,Z1425,Z2048,Z2812⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 (R u57 Z3123 57) 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z976 u148 148),Z4040,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1595,Z2385⟩,⟨⟨Z477,Z3470,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 Z1366 123),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3976,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,Z2170,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2891,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3996,Z875,Z875⟩,Z1513,Z2262⟩,⟨⟨(R u71 Z312 71),Z3306,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,Z1634,Z2421⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨Z1186,Z4124,Z1186,Z1186⟩,Z1798,Z2658⟩,⟨⟨(R u7 Z694 7),Z3928,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,(R u7 Z1976 7),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4012,Z903,Z903⟩,Z1536,(R u110 Z2306 110)⟩,⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),(R Z4076 u127 127),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2471⟩,⟨⟨Z558,Z3690,Z558,Z558⟩,⟨Z1283,Z4140,Z1283,Z1283⟩,Z1836,Z2680⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,Z1413,Z2016,Z2800⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3088 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z4028,Z945,Z945⟩,Z1563,(R u110 Z2369 110)⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4092,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1731,Z2580⟩,⟨⟨Z581,Z3868,Z581,Z581⟩,⟨Z1327,Z4156,Z1327,Z1327⟩,Z1881,Z2697⟩,⟨⟨Z775,Z3964,Z775,Z775⟩,(R u61 Z1432 61),Z2059,Z2817⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u61 Z3167 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z4044,Z981,Z981⟩,(R (R Z1612 u64 64) u160 160),Z2389⟩,⟨⟨Z484,Z3489,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4108,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2630⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u70 Z1935 70),Z2755⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2896,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4000,Z882,Z882⟩,Z1518,Z2266⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3310,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4064,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,Z2435⟩,⟨⟨Z527,Z3635,Z527,Z527⟩,⟨Z1196,Z4128,Z1196,Z1196⟩,(R (R Z1820 u44 44) u164 164),Z2662⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u71 Z1991 71),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4016,Z911,Z911⟩,Z1540,(R u110 Z2356 110)⟩,⟨⟨Z424,Z3355,Z424,Z424⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,(R u110 Z2476 110)⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4144,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,Z1841,Z2685⟩,⟨⟨Z746,Z3950,Z746,Z746⟩,Z1417,Z2025,Z2804⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u61 (R u57 Z3106 57) 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4032,Z951,Z951⟩,Z1572,(R u110 Z2376 110)⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨Z1110,Z4096,Z1110,Z1110⟩,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z610,Z3897,Z610,Z610⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4160,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,Z1890,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z784,Z3968,Z784,Z784⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z2824⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u110 Z3204 110),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z4048,Z988,Z988⟩,Z1618,Z2394⟩,⟨⟨Z493,Z3500,Z493,Z493⟩,⟨(R u71 Z1155 71),(R Z4112 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3915,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u70 Z1944 70),Z2759⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,Z1496,(R u123 Z2213 123),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2900,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z4004,Z892,Z892⟩,Z1523,Z2270⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3314 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4068,Z1035,Z1035⟩,(R u1 Z1647 1),(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z538,Z3644,Z538,Z538⟩,⟨Z1204,Z4132,Z1204,Z1204⟩,(R (R Z1825 u44 44) u164 164),Z2666⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u71 Z1999 71),Z2788⟩⟩,⟨⟨⟨Z161,(R u123 (R u121 Z3040 121) 123),Z161,Z161⟩,⟨Z921,Z4020,Z921,Z921⟩,Z1547,(R u110 Z2360 110)⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4084,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2486⟩,⟨⟨Z570,Z3816,Z570,Z570⟩,⟨Z1312,Z4148,Z1312,Z1312⟩,Z1848,Z2689⟩,⟨⟨Z755,Z3954,Z755,Z755⟩,Z1421,Z2038,Z2808⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z4036,Z958,Z958⟩,(R Z1585 u127 127),(R u110 Z2381 110)⟩,⟨⟨Z469,Z3427,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4100,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2594⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,⟨Z1354,(R Z4164 u127 127),Z1354,Z1354⟩,(R Z1901 u69 69),Z2742⟩,⟨⟨Z790,Z3972,Z790,Z790⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2154 110),Z2833⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 Z3227 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z4052,Z994,Z994⟩,Z1622,Z2404⟩,⟨⟨Z503,Z3524,Z503,Z503⟩,⟨Z1168,Z4116,Z1168,Z1168⟩,Z1778,Z2650⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,(R u70 Z1950 70),Z2766⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,Z1502,Z2250,(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
