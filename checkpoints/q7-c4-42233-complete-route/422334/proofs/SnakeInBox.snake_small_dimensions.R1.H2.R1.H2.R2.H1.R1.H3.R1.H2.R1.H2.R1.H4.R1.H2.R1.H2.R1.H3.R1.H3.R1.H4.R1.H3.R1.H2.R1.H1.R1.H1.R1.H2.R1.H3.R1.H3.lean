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
private def s1813304 : Store4 := (node (node (node (node (node (lf 286739) (lf 104466222637210) (lf 1958121) (lf 286739)) (node (lf 84628054252200188107210760) (lf 127007486189767) (lf 3309873) (lf 84628054252200188107210760)) (node (lf 55528894308389) (lf 6107586627) (lf 3506559) (lf 55528894308389)) (node (lf 8781505959783715651750) (lf 1925351) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 1679517) (lf 103916332482716) (lf 7852433461) (lf 1679517)) (node (lf 1286173) (lf 129206509478091) (lf 3522881) (lf 1286173)) (node (lf 100616656707747) (lf 1777753) (lf 125355600674856) (lf 100616656707747)) (node (lf 33538661834773) (lf 13208400242012188368934) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 10134659219) (lf 4228325409) (lf 3187075) (lf 10134659219)) (node (lf 1302559) (lf 14832738507) (lf 3514795) (lf 1302559)) (node (lf 8560118009301034107016) (lf 999920078253801626) (lf 128655075131446) (lf 8560118009301034107016)) (node (lf 105015777091735) (lf 1908937) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 117108525703317) (lf 55530505183301) (lf 3244303) (lf 117108525703317)) (node (lf 270365) (lf 14966972619) (lf 3252619) (lf 270365)) (node (lf 12684992683) (lf 778331) (lf 1867876) (lf 12684992683)) (node (lf 101717107974313) (lf 13429720636300764741676) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 1597587) (lf 1548349) (lf 974965) (lf 1597587)) (node (lf 1269787) (lf 1646665) (lf 3473717) (lf 1269787)) (node (lf 125906229469349) (lf 102762089264516544363790356) (lf 100065759117336) (lf 125906229469349)) (node (lf 11879702697) (lf 1925283) (lf 11879702697) (lf 11879702697))) (node (node (lf 647199) (lf 516155) (lf 1908953) (lf 647199)) (node (lf 6241361947) (lf 129207314800843) (lf 3162443) (lf 6241361947)) (node (lf 127005875314855) (lf 14564368585) (lf 102266661453876) (lf 127005875314855)) (node (lf 93091568025196665124454420) (lf 57731273498697) (lf 93091568025196665124454420) (lf 93091568025196665124454420))) (node (node (lf 1220629) (lf 1441184869865881632) (lf 3449251) (lf 1220629)) (node (lf 2080595991) (lf 15906480325) (lf 3457381) (lf 2080595991)) (node (lf 10994736881380318609451) (lf 761947) (lf 126456320278586) (lf 10994736881380318609451)) (node (lf 101167352037526) (lf 1630363545496281162) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 954848893111279762) (lf 11953940561512800755778) (lf 3227925) (lf 954848893111279762)) (node (lf 10699336765825203077155) (lf 8781650092566125297862) (lf 3375485) (lf 10699336765825203077155)) (node (lf 15906349229) (lf 14967062734) (lf 126459138850916) (lf 15906349229)) (node (lf 12416639129) (lf 15906676909) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 110512261243017) (lf 4094124085) (lf 974899) (lf 110512261243017)) (node (lf 102814874558611) (lf 128107668906181) (lf 3359035) (lf 102814874558611)) (node (lf 1026919682631049378) (lf 121510599237829) (lf 125354526933016) (lf 1026919682631049378)) (node (lf 3959857203) (lf 13134604257418583777316) (lf 3959857203) (lf 3959857203))) (node (node (lf 1695919) (lf 4228309023) (lf 15571026104) (lf 1695919)) (node (lf 4093878293) (lf 5436448843) (lf 3391829) (lf 4093878293)) (node (lf 1384489) (lf 1794139) (lf 126455917625396) (lf 1384489)) (node (lf 103366442524820) (lf 1908967) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 46732801155093) (lf 1614019) (lf 3178765) (lf 46732801155093)) (node (lf 10671579287) (lf 6376005711) (lf 3457387) (lf 10671579287)) (node (lf 129205167055019) (lf 761933) (lf 126457259802696) (lf 129205167055019)) (node (lf 31339772813337) (lf 15772246187) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 100615582834835) (lf 125907840344261) (lf 3162395) (lf 100615582834835)) (node (lf 1368227) (lf 1513254010252525640) (lf 3473789) (lf 1368227)) (node (lf 7449468971) (lf 1585318752055656528) (lf 7449468971) (lf 7449468971)) (node (lf 1531963) (lf 7449960527) (lf 1531963) (lf 1531963)))) (node (node (node (lf 368669) (lf 499741) (lf 958549) (lf 368669)) (node (lf 120409073901723) (lf 8560262142083443753096) (lf 3350935) (lf 120409073901723)) (node (lf 56628003282983) (lf 120960776315076) (lf 100066832859176) (lf 56628003282983)) (node (lf 3691405347) (lf 15906676933) (lf 3691405347) (lf 3691405347))) (node (node (lf 3422724115) (lf 105015844192414) (lf 210014640652382) (lf 3422724115)) (node (lf 12684894365) (lf 7315497029) (lf 3318163) (lf 12684894365)) (node (lf 101716168335497) (lf 122610379350171) (lf 116560447045686) (lf 101716168335497)) (node (lf 1499191) (lf 128108608430249) (lf 1499191) (lf 1499191))) (node (node (lf 99516071190675) (lf 1613893) (lf 3293453) (lf 99516071190675)) (node (lf 14966579351) (lf 14027448523) (lf 3482023) (lf 14966579351)) (node (lf 7315234859) (lf 121510733455517) (lf 125358553464916) (lf 7315234859)) (node (lf 3825639465) (lf 7315742797) (lf 3825639465) (lf 3825639465))) (node (node (lf 100066162573463) (lf 1026937276696404162) (lf 3424547) (lf 100066162573463)) (node (lf 29140078338083) (lf 114912791199944) (lf 3383707) (lf 29140078338083)) (node (lf 11879702695) (lf 1892581) (lf 11879702695) (lf 11879702695)) (node (lf 105016045559979) (lf 16040943823) (lf 105016045559979) (lf 105016045559979))))) (node (node (node (node (lf 548883) (lf 855787295844155546) (lf 1958065) (lf 548883)) (node (lf 119307280507029) (lf 113263121064130) (lf 3375413) (lf 119307280507029)) (node (lf 10773348923201055662114) (lf 6107586579) (lf 3539327) (lf 10773348923201055662114)) (node (lf 1450033) (lf 1892547) (lf 1450033) (lf 1450033))) (node (node (lf 1679533) (lf 103915929829532) (lf 974951) (lf 1679533)) (node (lf 2214830107) (lf 120410282221763) (lf 3547567) (lf 2214830107)) (node (lf 127004935774371) (lf 5973385289) (lf 126455112319016) (lf 127004935774371)) (node (lf 93089501971846011145191444) (lf 13208400242012120989734) (lf 93089501971846011145191444) (lf 93089501971846011145191444))) (node (node (lf 10403094675) (lf 1441185969646010416) (lf 3195139) (lf 10403094675)) (node (lf 2214846491) (lf 14027432133) (lf 3375461) (lf 2214846491)) (node (lf 1400875) (lf 120960977551514) (lf 116560715481146) (lf 1400875)) (node (lf 105015642742935) (lf 1908905) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 117110136316053) (lf 55531042054213) (lf 3260687) (lf 117110136316053)) (node (lf 270361) (lf 16040714443) (lf 3449251) (lf 270361)) (node (lf 11879686309) (lf 778319) (lf 1884262) (lf 11879686309)) (node (lf 101717107974297) (lf 15906726093) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 1597603) (lf 4094124085) (lf 958547) (lf 1597603)) (node (lf 10404224882845128286226) (lf 48933703852101) (lf 3359031) (lf 10404224882845128286226)) (node (lf 125906229502117) (lf 102762974726248130400632852) (lf 102264782405656) (lf 125906229502117)) (node (lf 11879686313) (lf 1053968771944300706) (lf 11879686313) (lf 11879686313))) (node (node (lf 148439304618014) (lf 516151) (lf 1908921) (lf 148439304618014)) (node (lf 2214830101) (lf 129207314768067) (lf 3178833) (lf 2214830101)) (node (lf 127005875364007) (lf 14564368537) (lf 116560312827956) (lf 127005875364007)) (node (lf 93091568025198314593222676) (lf 57731273498665) (lf 93091568025198314593222676) (lf 93091568025198314593222676))) (node (node (lf 29138736029715) (lf 4765294659) (lf 3482023) (lf 29138736029715)) (node (lf 4228112411) (lf 15906611405) (lf 3424615) (lf 4228112411)) (node (lf 129204361732267) (lf 6241869909) (lf 128655343566906) (lf 129204361732267)) (node (lf 104465886920854) (lf 1630363545496281130) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1237015) (lf 117111478853827) (lf 3277077) (lf 1237015)) (node (lf 11208532131) (lf 1712209) (lf 3391869) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 14967062686) (lf 128658162139236) (lf 8707709976289488486564)) (node (lf 12416622761) (lf 1957999) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 11275534473) (lf 4094124077) (lf 679987) (lf 11275534473)) (node (lf 120409073885339) (lf 8560226109437932765320) (lf 3391803) (lf 120409073885339)) (node (lf 1368103) (lf 121510599237781) (lf 126454038577176) (lf 1368103)) (node (lf 3557187619) (lf 13134604255219358924836) (lf 3557187619) (lf 3557187619))) (node (node (lf 13825851550) (lf 105015911309487) (lf 208914994790492) (lf 13825851550)) (node (lf 10537361557) (lf 5167996997) (lf 3424597) (lf 10537361557)) (node (lf 26940786663461) (lf 12765570287955625001034) (lf 128654940913716) (lf 26940786663461)) (node (lf 101167217803412) (lf 15638257865) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 46732801187861) (lf 13624729795) (lf 3195149) (lf 46732801187861)) (node (lf 12819095707) (lf 7449747535) (lf 3309933) (lf 12819095707)) (node (lf 129205167022243) (lf 761885) (lf 128656283091016) (lf 129205167022243)) (node (lf 3825655849) (lf 1071986469458493610) (lf 3825655849) (lf 3825655849))) (node (node (lf 100615985504407) (lf 125908377215173) (lf 3195163) (lf 100615985504407)) (node (lf 1400995) (lf 14027448525) (lf 3506557) (lf 1400995)) (node (lf 7449468967) (lf 1585318752055656480) (lf 7449468967) (lf 7449468967)) (node (lf 33539064487963) (lf 7449960495) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 630813) (lf 4094074909) (lf 958517) (lf 630813)) (node (lf 120409073868947) (lf 1663051) (lf 3375425) (lf 120409073868947)) (node (lf 56628540153895) (lf 120960776315028) (lf 109962437656616) (lf 56628540153895)) (node (lf 3691405331) (lf 15369543845) (lf 3691405331) (lf 3691405331))) (node (node (lf 5570224147) (lf 105015844126878) (lf 210014640652350) (lf 5570224147)) (node (lf 12684861589) (lf 7315628109) (lf 3375457) (lf 12684861589)) (node (lf 8560081976655523119240) (lf 122610245001371) (lf 1490998) (lf 8560081976655523119240)) (node (lf 93696104730989123407855654) (lf 1908965) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 117108257235091) (lf 46734143692867) (lf 3326221) (lf 117108257235091)) (node (lf 14966841503) (lf 14027448519) (lf 3359091) (lf 14966841503)) (node (lf 7315267629) (lf 121510666272924) (lf 126458065109076) (lf 7315267629)) (node (lf 3825639449) (lf 7315742765) (lf 3825639449) (lf 3825639449))) (node (node (lf 100066162565266) (lf 1026937276964839618) (lf 3309861) (lf 100066162565266)) (node (lf 55528894275619) (lf 6107603027) (lf 3408255) (lf 55528894275619)) (node (lf 12819226795) (lf 1925349) (lf 12819226795) (lf 12819226795)) (node (lf 105016045559963) (lf 16040943791) (lf 105016045559963) (lf 105016045559963))))) (node (node (node (node (lf 141841429446674) (lf 103366643761306) (lf 1941737) (lf 141841429446674)) (node (lf 7969822186296669536392) (lf 126457260597442) (lf 3391797) (lf 7969822186296669536392)) (node (lf 99517145063587) (lf 1744981) (lf 92369177608216) (lf 99517145063587)) (node (lf 3288703017) (lf 1892515) (lf 3288703017) (lf 3288703017))) (node (node (lf 13691617436) (lf 1564735) (lf 974903) (lf 13691617436)) (node (lf 1946378261) (lf 129207314784459) (lf 3178821) (lf 1946378261)) (node (lf 100617059377319) (lf 5973385241) (lf 128654135607336) (lf 100617059377319)) (node (lf 93091568025198314593337380) (lf 1071984270166769830) (lf 93091568025198314593337380) (lf 93091568025198314593337380))) (node (node (lf 10403111059) (lf 1441185969646010400) (lf 3219847) (lf 10403111059)) (node (lf 4228128799) (lf 14832771277) (lf 3391845) (lf 4228128799)) (node (lf 58827831894059) (lf 122060489179290) (lf 1523770) (lf 58827831894059)) (node (lf 104465954168998) (lf 15638012073) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 117110136348821) (lf 55531042086981) (lf 3293455) (lf 117110136348821)) (node (lf 10805821596) (lf 14966972615) (lf 3187075) (lf 10805821596)) (node (lf 12684992677) (lf 778271) (lf 1917034) (lf 12684992677)) (node (lf 12416639157) (lf 15906726061) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 13020446866) (lf 499771) (lf 958515) (lf 13020446866)) (node (lf 10404368998033204142098) (lf 57729796874309) (lf 3408183) (lf 10404368998033204142098)) (node (lf 810742502202319010) (lf 102762974726246480931749908) (lf 116558433779736) (lf 810742502202319010)) (node (lf 97318457409704) (lf 1876069) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 1433759) (lf 516127) (lf 1777849) (lf 1433759)) (node (lf 4093911069) (lf 981897982156300482) (lf 3211601) (lf 4093911069)) (node (lf 1035923583082487970) (lf 14564270233) (lf 1474612) (lf 1035923583082487970)) (node (lf 103916265447573) (lf 57731273269289) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 46732801122323) (lf 5033730115) (lf 3547567) (lf 46732801122323)) (node (lf 6375596059) (lf 1695823) (lf 3457383) (lf 6375596059)) (node (lf 102815948431523) (lf 761941) (lf 1638472) (lf 102815948431523)) (node (lf 1515577) (lf 15906726059) (lf 1515577) (lf 1515577))) (node (node (lf 1252017190694215698) (lf 125908377182403) (lf 3227927) (lf 1252017190694215698)) (node (lf 11476967587) (lf 5436465225) (lf 3416479) (lf 11476967587)) (node (lf 4228259887) (lf 14966964382) (lf 128658296356966) (lf 4228259887)) (node (lf 12416622745) (lf 7449960551) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 13423018121) (lf 499765) (lf 1666396741098422322) (lf 13423018121)) (node (lf 102815008776339) (lf 8560262138234951729288) (lf 3440955) (lf 102815008776339)) (node (lf 30239321546787) (lf 119311307415701) (lf 128653061865496) (lf 30239321546787)) (node (lf 3557187603) (lf 13134604257418382180388) (lf 3557187603) (lf 3557187603))) (node (node (lf 1204243) (lf 105015911309471) (lf 208914994790460) (lf 1204243)) (node (lf 12684861595) (lf 7315497035) (lf 3359067) (lf 12684861595)) (node (lf 97318121824421) (lf 12765570287955625000986) (lf 102266795671606) (lf 97318121824421)) (node (lf 103366241058964) (lf 15638257865) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 10182836931263069331474) (lf 1630403) (lf 3244301) (lf 10182836931263069331474)) (node (lf 14966579355) (lf 7449731147) (lf 3342701) (lf 14966579355)) (node (lf 837765199746654370) (lf 6241820701) (lf 1736788) (lf 837765199746654370)) (node (lf 3825655833) (lf 1941613) (lf 3825655833) (lf 3825655833))) (node (node (lf 100615985488019) (lf 125908377247941) (lf 3244315) (lf 100615985488019)) (node (lf 1351717) (lf 14027448521) (lf 3539325) (lf 1351717)) (node (lf 7449600047) (lf 1585318752055590944) (lf 7449600047) (lf 7449600047)) (node (lf 11584834534455804051498) (lf 7449927759) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 147339658756124) (lf 103916399665325) (lf 7852564565) (lf 147339658756124)) (node (lf 837756402579759250) (lf 12175256455500821782594) (lf 3408193) (lf 837756402579759250)) (node (lf 56628540137507) (lf 118761551593620) (lf 116559507521576) (lf 56628540137507)) (node (lf 3959840787) (lf 1062977070777794724) (lf 3959840787) (lf 3959840787))) (node (node (lf 3422773267) (lf 105015575691422) (lf 210014640521278) (lf 3422773267)) (node (lf 14832345237) (lf 14027432139) (lf 3408225) (lf 14832345237)) (node (lf 8560118005452542083208) (lf 122060556427466) (lf 125356540198966) (lf 8560118005452542083208)) (node (lf 93696104730989123407855638) (lf 15638241481) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 117108525670547) (lf 46734412128323) (lf 3162383) (lf 117108525670547)) (node (lf 2214846489) (lf 14966989007) (lf 3391859) (lf 2214846489)) (node (lf 7315365933) (lf 121510263619740) (lf 128657088397396) (lf 7315365933)) (node (lf 31339638497305) (lf 7315693645) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 1253401) (lf 56629748359235) (lf 3162411) (lf 1253401)) (node (lf 29140078370853) (lf 5704933443) (lf 3441023) (lf 29140078370853)) (node (lf 12819226791) (lf 1876163) (lf 12819226791) (lf 12819226791)) (node (lf 105015911211163) (lf 16040911055) (lf 105015911211163) (lf 105015911211163))))) (node (node (node (node (lf 1335443) (lf 104466155389082) (lf 1071986469257216176) (lf 1335443)) (node (lf 7969822190145161560200) (lf 126457663250626) (lf 3424565) (lf 7969822190145161560200)) (node (lf 99517413531813) (lf 102762974726248130400632900) (lf 98966247473176) (lf 99517413531813)) (node (lf 1369121227842879528) (lf 1925315) (lf 1369121227842879528) (lf 1369121227842879528))) (node (node (lf 385055) (lf 4228341815) (lf 7986798647) (lf 385055)) (node (lf 4093878299) (lf 120410416439491) (lf 3342661) (lf 4093878299)) (node (lf 127005338443943) (lf 5973286937) (lf 100067638165556) (lf 127005338443943)) (node (lf 93091568025198314593337364) (lf 1908841) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 84672462880915) (lf 1441185969645944864) (lf 3227907) (lf 84672462880915)) (node (lf 6375612447) (lf 14832738501) (lf 3424613) (lf 6375612447)) (node (lf 58827831861283) (lf 1810525) (lf 125356808634426) (lf 58827831861283)) (node (lf 104465954168982) (lf 1925227) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 810733705035423890) (lf 11953868503918762827842) (lf 3195157) (lf 810733705035423890)) (node (lf 2885984291) (lf 16040845519) (lf 3219847) (lf 2885984291)) (node (lf 15906218149) (lf 6376087583) (lf 125358956118106) (lf 15906218149)) (node (lf 12416639145) (lf 15906676941) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 40134926082057) (lf 33539064504365) (lf 974931) (lf 40134926082057)) (node (lf 120407194837147) (lf 110514274869385) (lf 3424567) (lf 120407194837147)) (node (lf 1026915284316102818) (lf 102762974726248130400518164) (lf 1245208) (lf 1026915284316102818)) (node (lf 3691421747) (lf 13134604257418583777348) (lf 3691421747) (lf 3691421747))) (node (node (lf 1695903) (lf 4228341815) (lf 15638143161) (lf 1695903)) (node (lf 6241394717) (lf 1053955576194228418) (lf 3375445) (lf 6241394717)) (node (lf 1035927981531652258) (lf 119311240331416) (lf 125356405981236) (lf 1035927981531652258)) (node (lf 103366442524836) (lf 57731139051561) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 29139004497941) (lf 13624713411) (lf 3383707) (lf 29139004497941)) (node (lf 10805829783) (lf 5436465227) (lf 3391851) (lf 10805829783)) (node (lf 129205167038635) (lf 6241820701) (lf 125357748158536) (lf 129205167038635)) (node (lf 3825655861) (lf 16040943787) (lf 3825655861) (lf 3825655861))) (node (node (lf 87421443301523) (lf 117111747322053) (lf 3424537) (lf 87421443301523)) (node (lf 1351843) (lf 5436448841) (lf 3441021) (lf 1351843)) (node (lf 7449485359) (lf 6376071201) (lf 7449485359) (lf 7449485359)) (node (lf 12416524441) (lf 61030076833839) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 13423149193) (lf 499757) (lf 958565) (lf 13423149193)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 3522875) (lf 120407194820755)) (node (lf 56627600613411) (lf 121510330671253) (lf 98967321215016) (lf 56627600613411)) (node (lf 3959873587) (lf 15638241477) (lf 3959873587) (lf 3959873587))) (node (node (lf 1812111379) (lf 105015844192430) (lf 208914994659388) (lf 1812111379)) (node (lf 14832345243) (lf 5436448837) (lf 3391835) (lf 14832345243)) (node (lf 92919941079177) (lf 12765570287955624935450) (lf 109963377180726) (lf 92919941079177)) (node (lf 846777897163456660) (lf 15638257833) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 10182981046451145187346) (lf 1663171) (lf 3260685) (lf 10182981046451145187346)) (node (lf 12819095703) (lf 7449862223) (lf 3285391) (lf 12819095703)) (node (lf 1053937981860438178) (lf 121510733455565) (lf 119860995244116) (lf 1053937981860438178)) (node (lf 31339772715033) (lf 7315742821) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 86871620378770) (lf 1026932878649893058) (lf 3277083) (lf 86871620378770)) (node (lf 29139809902627) (lf 14027432137) (lf 3359103) (lf 29139809902627)) (node (lf 11879702699) (lf 1585318751787155488) (lf 11879702699) (lf 11879702699)) (node (lf 11584834534455804051482) (lf 7449927727) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 1417373) (lf 103916399665309) (lf 7852564533) (lf 1417373)) (node (lf 981871590655615122) (lf 120410416455883) (lf 3440961) (lf 981871590655615122)) (node (lf 56628540203047) (lf 120960574849172) (lf 1376296) (lf 56628540203047)) (node (lf 1482805) (lf 13208400242012188368966) (lf 1482805) (lf 1482805))) (node (node (lf 5570256915) (lf 4228358177) (lf 3162371) (lf 5570256915)) (node (lf 14832607389) (lf 13758980293) (lf 3490145) (lf 14832607389)) (node (lf 8560118009301034123400) (lf 122060556427418) (lf 126456051843126) (lf 8560118009301034123400)) (node (lf 93696104730988573316399126) (lf 15638241449) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 117110136283283) (lf 55531042021443) (lf 3211535) (lf 117110136283283)) (node (lf 270367) (lf 13893198023) (lf 3424627) (lf 270367)) (node (lf 11611234469) (lf 1826911) (lf 1785946) (lf 11611234469)) (node (lf 3825541145) (lf 7315693613) (lf 3825541145) (lf 3825541145))) (node (node (lf 18143619768341) (lf 56630151028807) (lf 3178801) (lf 18143619768341)) (node (lf 55528357437477) (lf 5704933395) (lf 3473791) (lf 55528357437477)) (node (lf 16040583343) (lf 1876131) (lf 16040583343) (lf 16040583343)) (node (lf 104466222637226) (lf 16040911023) (lf 104466222637226) (lf 104466222637226))))))
set_option maxRecDepth 524288 in
private def p1813304 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd0a1bbc0b30086019a109c2bb08890566109843502b207d207fc3df01fd0be61148350857b0af417c4351841a086e071824481fb0d3430440c986920d842f280298b5a10f2007c081032208442f28435068e0d44241821b087a13f427d850108de121c23284bf034e07dc024803706360c84222844701fa12b423480290192030c007805684370fcc040c1910422086a007c3770102003c178421b843613bc2748487089e183a027c21b0b36013a025c36306ca064410883f309de13a4243844f09ee069c0fb81f50876012c22f43f386c60d940c882110bca10d41a88483088a11642ba84d307e610ec27e84fb090e119407e81f687e7064410883f302e207d41f08495090e137a241c19109050bbe1a882ee8c5f0cac287426d84da0c6207ec19101fa069c0e8803708ee0232248c191082a13ba241c0fd02b2124424141a980a606a2221c2ff009a0c2a107c363041d097622e857508a20974221462d85fa0bfc221462385c200ca2f9c089067d097617e825d060d05ce0de81730c4601b2107c2d106e103f610780fd0be5183e0d380a503ed082e281844d09f6119427e8487032208a4105860e88bf05c422f4475806e11d2315c2e10be918a613184b3060d189e17e82ff087d1106192844086070c0c00242ef85de0dc22dec11b0b79189622685028c1f069c0fb860f048a028c01b80c308eb023402b846908e9188e23684608c4315d42338054896f082c25b461f86c2157a30ec19703750dae30a836a8297052c1e9461b81b201e230cc0e306e9185e17282868b7b108c2de422f86d6185411784230a7d1856114843c8c27035404e451987ae0e3a1b5c5ab0a6908be212822f08790da61b5802f06d113e607781ae89db139c28c81d50a09139e0ef81d30a1113961a4855e89c713841ad831889c30c7405e831889bb001c26e449781da125a26fc1010951137602f84db836606c40b2810e89af0ca425cc3b5086112de0c884b583b204040d244a3865212661de8430892f057c08640ff81fe0e421d1c4230745007624c801c805712e4015445589ae11520e8c4d703a10016270800488db1384236446989c211a2233c4e708cd11f6272847c882b138c20a40e989c603a2249c4ed09b911e627684b688cb13b4249445789f2115a231c4f90969116e2518496882b137c20a445789b61052074c47901d100ae232802a88ab118c015401d88b60072223c4550039074622b801c800b111c002407f83a201fa027c41b009d08c621282308437106c10d45bb882e16ea2f2c41b0bc912a620d84a88c0f057c30345f5857e17d2308c3bf0861183e07181db04891366011822289a31364268460d834a121e2718486899f13b4267460b81aa08021f1c3e307ca009222ec45d0055086e1a9821b086d05ce0ba8173037508c611883650879013e027821b034d116600e84b908b1025604a800c8c130d242ab444388860012303c0ed022118161a484328c07057c0ff459f87da10e2075c0eb02210fa61f4859e8c0304a40e24239884a14ea11bc239005a08da2ffc20d0a9517f60e98197044e06ea26ec4dd082917ee19182fb0b8d0e761dd839c8bf306440c785348bef108420f855888bb139422e45f5849e0aba2f9c191034917c61eb84328bdf166418344b389c612ca263c4e3098d11be271846e8bdb0eec21845eb87a2081a2f4c215083610da260c22908751186230802a897f130425f45c38012026c2e145e7841210da2f2c211086d178e03180868bc316b421b45df8b5a10e22eec3730bb710dc27584bc8bb3017c0da45d7879e081a2eac3250ba7038c1b945d182360e822e7c1bb0b9b13f4247c4e3091d172e27e84cb89c6132a2e4c00700120e2a2e3c263060d17160f381c88b870abc1a245c18a061286122844d889a12821cfc3ed073d15ce2b984c68b7f07940d745bd87da0e82130c261071d16ee1eb84348afb0bf417f857c8887139c221445388a600aa2dcc18f037916de071837688a3114400e444180a20c2a21fc441087d122624483908b6b093c15f827a8b6704a409f451b8a3615441d785228a370ea41d5851a8b1b0ffc2c645b182ca00922d7c4330b5b13dc27445ab884a16a6115843c85a7017c04d804685a30b4416945a7842207da2d2c42307ea10e22d1c1e50861168604d82068b3f0f9c012459d886e166e2b984868b3315cc25944c589ee12ea169c2d3087112162768484893713b426243a387da0e8a245c48b09f2126a238c4e508e10c3e1e2859085af10f416b843a86130c24205830e88bf00ac046845f08e7139c239459784ea00922cac1e5038d164e106843689d713b427544b189da12c22c8c1eb08611226225848889ef13e427b41ab869210da0d1c1a3081a06aa248c1f5089f113c248458f83ca0722254c19104220692224c41d04c60e4a03fc18f09ee13f422784490906126c24781a7048a01fc0de44a589521394252458d87fa00ca2c5c3d7079116260bf80328af3106c2bc44cd89b2133208fc11d023e15de2bb80048b0f01241854585817e08022c1c20101b60cfa264c09b067d112e22584c88b03046c0dd457f854a0092229c45f088b00742228452887f10fc002457d800a007421f84e508a115ee212822f087515e610a84348aef00ac22184e708bd15d622f802a8ae71124277457180c60c722b7c0b30049) (q (ReplayFast.packedGroup 6 0x32378c6bb04351a7634e85308a671a7c11d85330de11bce02f800c8dd31ba430a46f1806217d419e46ef86861bb604d800c8dd716d420f83430dcb026c128800c8db3010c37245bd805a14ce018836c89f300840118220883f0dfc1c4841f0db21a7c01986cb03f617d419e835f0466089412c838509f20e9c1e183ef087a15ac27e84c70a6513e621584f8883f1b6434f803306fe16f21c9c41f07251ba631284548b7b0e2401685bd0016001c365809d0dca008437182768b7b0dfc0058279878209e22b5c5210ad215ac29e86570b9616f2373c0db01a60d02372c0b301391b8e148831a8b4f06442d346e188520c6a36fc21b0a891b6636c86dd806200bc11d46db869a156236cc37f0016089412c83a707820ec413b82bf067a0d7c36886d901ea1b6c2638561082e0e4a36cc33d06be0e2431681fb0db11b6e27e843c8db30ec436883c3044a0e9c21581af087a13f426385610a671aec1c985190a66040429246d78ad60fb42b446bf83d61afa36ac38f0ac11b4e0f581ae8da3108c2b146cf882e10642ac46cd8aaa0c9428743ef8a76109c2b1411982320fbc1d046cb8c5a17d41a146c9860e1b1e17d855e82470414091419d833a115a2e3c40f0812171a2f7c2630bdd138622d81f680cf0c74270806681070c7c04183188b130b9c06d85888d8b0fa4203463f83c218022f9c59303ee0d1c2f941ab841a0d4424e84eb035515fe0f0868084270e0c006415b82520722062c33f067a024c2bf40af842a127c27784fd0c7e09142bc85e902b6031405782128d8707a40f380128d830f1419481e708611afe08281ae8d7b0fb42b1411583a6066408a8630829b05340ff46bb882e106c29743fb87f20fec019411f85fa0bfc08f46b9812600921d9c3b307fa0a041d246b786b20d5c01240b98172183a25ac411081212d2164c2c905960c7a35ac1650d6702fc11041b782d2059c0db46b1869a17c2357c4190ce51ab608481b28d5702dc343460b81b6182a354c35706851a9e1e9838902f60552352c1e50361117e06c845e8d470b7c12982ac8d43002403b468781a21a1a34fc0db01a60cfa34ec3ed0a650af616c82bc80df01bc006469b88661a662d685aa8d2f13042d6866a8247048c09e46958bbe17c2349c66b0d2316b430a468f87da1332346c529032e149a345c2c1055d1a2600f835c8d0f011404e46858a4e141c294868383aa089c1a84681824a071232fc0bb04450146028850e8cbb104432e444b8752112a320c4250c8111062108440873f108c1cf465b883a124a28cc4170a3118c6212863080a3076c02840ff875603fa2f8c4170be1195e1f6865e8c93106432444438842110a133c24d04cd0e661cc865a81db03b432b467f852a0b6c14c4653808a194a320c41b0c8119f600380668cf70854115807f0b5516961b185a48cf303b40874677824207120b6c245049205b40c346758012019a339c34d086519c619584748883076c220466f882e0f5c2dd8391041203d40d744cd884a08ac1d5811b0742133427f843a8b5f0d242d7866c81d70504075813e8cdb0d842d54355883208641aa84368cd7083421a4243842e090a334c2ab0679037606e837284ab0954143466781360812332c64f048909ee128827a8cc7026c1a1444b869a098c20b838f089613c4219466184a209da32dc2510cb512de031831a89130ebc0808489096d19460e48651038d197e211843a88a706bc1b8c21d043e0092181c3b70b210c060f581ed00250bbe16580bf00490bb6180830284c3105c1ee826081ff105c07f40ad85de0dc41b982ed015a114a0b7c37d06fe0032062c43b05ae03140b785748cbb19340cc800489ab007426a83e08c5b18b419f41bb831e073c0dd434f81c20d3c1b9420b8ac61514213820a840702fc05b82028cb70b2413b4659857e0ab232bc15f02a919560d881b503d6043a040c0810951194e0688076892b0d1c2f44441869a01442098440818f0edc24a40c5818a031c21e465182fa04b2327c4eb093919360cd82ff0925192e20c834b086d192617d834b0615191e1a685e48c8b0544103464382fe08f2320c2150456063c0e784fd0a06121c247844d034a06ec099c1330c7f0854121463d82ae081231dc0cf00f518e61db84308c6f097c0024051842a106c028834d0c6b069c24384ef0bd1013e20d804f086918ce1b0843d066a08940448200853b093414e4631845606ea072c087010a033c072462d85c20d0a307c063036105861008161040d182620b8101098e0e42133c2b304cd165e05d80248af7064c24944df83ca071225cc38309330e1400644958252079c09e449186360c7405f859688b7116c27a44838236158a23bc57b0a7511d61d8843088ab077c17c421b801e14b2105c11b0c39045e08b83a083bb093c15f827683530ddc18f40f78452086a066c487034d03261968498801f147c1088191001e08a40648555069a1794274844f09ee07dc21e82d7087603340c884e9089e07d40b881f709de121c22a857508ee124417f862d011a03dc0d440818b361792027c59b034d012e1a68554801f08440c8830504160d841b2822900960764040800f09de13a4243844f034e11d40fb404b8322077402783610095082e18282290192082c21e446f865a12e21f9c3f30679082e0ec820a88bf035402343f381aa) (ReplayFast.packedGroup 6 0x6cc0d8870f020e02d20cec19d0a8901a602180b300d102f636880bd0ac50a1e0f78430826f104c2c381b0817b02f41a381b5026e05f431d843082fb15143678568826f02f42a2813703da07bc3784137836a10c205ec1b5085a16642a2832f068e15542a480bd00a314b40c88050817b15ac35981b1035e02f4034835d000e002402082c7058a043c2c78595026e05f4149823b005e0a1a2ccc545065a0672245c59908810676367819c88931bfc28e850d0892122c22a45498d9e1b442a4832d0ad118ee0f281e70dbd15a6114853b0b2613d4287844d03aa0d422a4c6cf0ac606762aa82290a9a15841d4820d0339146e28d85608a63017c1be800c8913042c0d941b58ac606d424483c307760f042a28423002e1bc419d85190846147c29d850f08aa122c2fe451980c607b4195863a89130eec2b083c107761b3c1d385450a9a108c1068229033a155219dc1e507121c3c32883870df906d61e183bb07820e9c2148405013a06d42a485230ad215b42a8841707ae0834244866b0a3214c427a8263089a156c22a85710a2506d6202809d08520eec19d8319068e108c2b08417036a13a427b856507da1c0219dc3bb07820e9c2aa854d0ac2098c2b286cf07ae0cec277804b086519e61f685528abb0fb42ae461d867a1aac1a244e1832e0834335822709c11746071851488b7042422d40b5816a0882297c2c1068911262a1852f0c3a14e2132c33f0db20c7a0cec34d086e13bc263826509d2113c259832304c61124225830706120f7c20982fd03ee07d405280e703390ce619c85d08b9306d438286db0b920f5c3354673808201da2fbc01f0bed19be02585930a8917061a885448b17170432b457d829e199a0dbc1b70d6d06762288627033a10fa2b9c17b040112b6365831e80a70c2418380530af905ae1f2816a8957087437c416b843a062c0a7810702d5037e25680de85e3058430940df8aea0bc406f8374842f0f7413285730ce503fe07f8573042d031635b80c486a712ac178421787be085c21a424386c60d942ba844506a6086421b4185830a090a267c15f0cf1099613283dd071d126e24d84eb0cdd0a6e26784eb0be20a6c2c544ff89a213fa0d4c6130d6e06a22fbc0650bed1a26108819103e918ae35b862c8c271adc19f460389ee158c32b85648bef1adc18f45418136150426442a3867e0cf404982a300490a6e1a3829b067917ae04d84c902c208041a286b7017e0b041ae45d182c21ada153c2a7006515ae01186888a830d1416083710a7f0804102817b02ad088e0b282228a7b147c2b185d10a7514be28e811b0a7114ae2fb852b083a14ba04ec09d07760b1c1e0866089331824277409d84a2027219dc4c70da90a46381843882ab16ac29e40d18b56150204ec09d067a0afc31e409d86760554068809d0c560d0c04984d90c7905361eb8564813b0cec0aa809d09321bd40a68290893318ac37780f303fd10be1f685648677055419d84c90d190cee0aa83890dde02740aa8315867617aa148c33d067e0afc35c4279845614fa0a9c153040d03460aa809d04f2034416383170d6e0dc4301814a81a309e40aa839701a20a4418a842f03ba06cc33180ef0019034613c831b00be126413c831b00be00340aa8279072e12dc04e831b0c2607741c483c300be0e9c068859507f214f4115856a8c27017c032826f06e200940a6800c8b930d342ae45198a3215cc2dd43f98ac6147c2b2868f0a7505561cb827902aa0ed43704155872e0f0431e81dd0042008c163833d06860fcc309836d000e172401883f902a91b7e35d86de81ab035418d415582aa0f4a095c12b038909e61cb82788beb035436585f5005e1b62388c41b0435034606880768dc3077413b82c701aa1b82387c1e509b706cc07784da8e1b0e24379470b8a9a0c8c2aa46918d22164a384c5930b5a13022fec11b0bf914a621b820d0bd214a2383c20d042a14a22a5c54b0a4a115428a4703887a17fe2ff83ed0e050116022800c8e0b0d342a1470384521522068c0d901a20d02380c4c10a8907860f081ae8417151429d822704151bfe11385388dfb010400646fb812e003237cc107035d14d611585348dd7009402ec05d0019035619e80d506851a361c4800c8bf317e434640d581aa1b6231dc08709ba18ec04246e783ba09dc163833c8bff08a42a541b5836a10dc2f885fe813b094404e46e3846a08cc019409d813a0b1c31ec3bb078209da2f2c2330c79162617480328a8f00cc1fd82a907a514ce20d852c883f083420f85e488b707840d941e383c606ca20fc45b03e909ee023800c836b164c2a3417f882e158204ec3970139052e1b881b4813b162434f809d0dc6052c3728533083e1b9c0ee827a82970274299817f02960f040ee46e3813a14cc20f86a78cd216d6264800c8b131bac04e427b8b12052e1e981fd068502761cb814b0a6609ec34f85b5013a0024019862d05ce1b6437186a6813b107c299827b0d3e0274373c26b001902760ee8343013a008433046a783ba1a9c13b45b5867a0cfc0ee86d90dc5052e299827b0d3e00c40a581dd05220c6c36c836d067d09ee2da86e7029600cc19e82e704f61a9e01186a6829705fc0a586a68def1bb436545cb8b96195a37ac4c90dea0cf2372c03305c2198a105c53b0416147a299c533083e1b9436546f5849e))) (q (ReplayFast.packedGroup 6 0x147c2a2817303ae15541a6817c82e714ec2aa85450826102c17f834d0cde1c2434881d309de0d8c1b2848f02e50ee61bc83a38d9e1c2c2b0804b0aaa15342f7866e873f08940ff8399845214d21c9c6c70aa90d76112835108790d5621c83518a020cb625f83258ba6143a187c3c30b21013e10a804e8527058432f820084ff0cac149427d84fa09fc2bb40b5842a02d2090c53b09c21512082c0d906d902e636380fd0615021e08281210279019603281ed065602e4043430d86d616b42944133842a106c11585e9015e13d4243848f089a0694099863085fb026403842f7829e0f4a16fc20d0be5099e1bc800482bf0ee40af4253868a0b7c1298070849f099c252824e820f062c083814082cf062c0a08167080d0b9e04b80708507049c14140218c3a0abc03880210d0d057e09383a480bf017c25c414b829608740af820485070e941c1828285cb137425c42dd8ca606f20b5c0f301e205aa16bc1d90a0904d610a8134854f0d1c2f8429f86a2143a149c05b063906de19584b700c607b40db832b03da15c404e8430850f0ca4187427983ba0e641e9427183d612aa0b4c41b0c69055e0f6846e813700140ab83850702026c04c80db0485026e138800507620e041c2838302ae0db42de800d05ca0b74173809b05de0e940de856b025206342f28169080d09c600284b901360e041c281570b7a097e11e81bc849716840064243805a06f2118c5e1087108660f8800c82af00141c283810972026c26481f1068a15ac018829f02ad07c604d81f10991085e01084d882af0d740ab80bf0ccd07c629785c283c70f2427f843a837f00c401782a7067906760f386008337014401941998cf21542028c1e700a1061e333816e82f310f42d6843482d7072c0a4c653040d050e10a852c826b063c0e78634825f15742ad41258312049409f411f8ae6081208ec34d091617a2068c0d104f210f208ac21500fd034617c80d081ff14340ea853881d30efc0f5817880e30d14345833e80db03c40e5405184661a0201dc5cb073d00ae0e785b8804f08d401940118b9e10ea002c5630aaa014401d86d100221594217804b000a158435883d70d2a13c4274844b06be134427b854d079610ec0a18225045617ac103853b013207942ca859900ed00162aa8419009600442b285630da200ec0cf80710a7608ac32b84fd09f612cc24784cb09d61934357843706aa0f641ed8209088e1144234819d0a3e046c08a83a3000a189c125830d060e0c9402a40118da2158c2aa803b00a2012c20c837b0ac20e2409a853b0022147c1d580ff099a074c08d821707ea0fdc01384fd09f6140424784eb097e18c41aa82430826111c222802b0646037a013c22b046216ac2ba8243088a13d407082190941004629d822b0ac615842aa8419078e07c409881eb02d60f0c013844b0d5e1a6c2a684ef09d20d941b184c7091e13dc21d83f708c211b403684150056066c0cc86cd000a004412f812f01ea0e52036c22b08260bfc08f81bf0c620754036402b89661054183819b033218da013c41907ba0f7c01584fd09f612cc275864d086e0d54104844708a219540d7847d009203d4013830d082a097c224402788da123c115841305fa001408e81bf0c6203a40ea8149004e01b2015c22b08760b5c11885ab07ee090c2ba802b09ea1114240844d01c208640c3413587120cec1c38051001a04d41198568826b078c1fd81eb070e00cc17782a9026a1b4c0d981690dfa0f4c0fc8594826b078c019809b05520d1416e83fb078607ac1c382710cce06c41e686fd080e04d42c7427183c600cc04d82a9068a0b7417783fb078605a42a3840703f204d426f41e3846a01d42ca410f899e043c0b28666835b15f400640478a82026c30d853f035a011a09bc4fb0213106409b4071877601440f2837f08620df4038832f03c60424085839b00261944329816f0a7e15041b8861705ee0a4a0f1c45307ce09c41ce407183ca0dfc1be807106fe078c130c059001900ee296856300760144368826106f610ba130c04b0bd213a427b843908760d7c11285eb02dd06f6103816102ad03ee19680cd878a0a1a029c1c70396079c096403b8a5a1b4429585550096158c2b085e909de13a426384b3091e13dc220850f007614ec0f485990e16153413183a9089609841c983df01f6014a01dc18f0456073c0668231037a10ec16b803b02e503360c7822b039e03322ccc32d0b0f0f04218417982120dfc097c141027a05e409740518a8a01442aa457f86f60cea09bc4b109d6124c2f3813688431a0c287405180a21b441af8419084115a62bf833a8a9313ec30a442180961a4210bc417042d03fe20b80fe80a710840294137881a04da29ec3ef0a79107e0c8841e8893103432e4423862e17d217cc4230b3d0bbe37284c88567109c2fe429d85ca0a0a127c2b30539091e127865882d305a41774187830e091a038c1090ca201c40b7419d82121b4a046c471011905f62c9864f05f103260e781d50a0d01462b1854500a20dec2aa84190da20d342178708817b07b4064405180a21b4405e8562819b105405740bd817a15541a686df03ce07bc0be40bd839a07940f581ed02fa1c141a68448816b033405740518ac602d40da84310da215540ce832d00a2151205ac56300961b4405e81b5086216640be833f00d2) (q (ReplayFast.packedGroup 6 0x1bb40be83430c5a00cc34f831484ff09fc08f833f0c460d0a13fc0990b05098e1bb8292821706cc08584910361096e080851e848714ec11dc32b03d210c42cc83c3002e0194296814d0ac20cac0f48431074e062428f40038696000a11bc665086d0396376827a80430794010406580c60cac03280e4829b05342b0422786ce08b421e421383d211ba0fbc1e5038a163c06b86a080ef035c03b41f5865619d20f8c45b03770dfc29841ab83ce043a0c7c32b0861062624c85788303012413d40038962000c3244139883604e205ac425016903461f780d0802310940084135883604d20afc4270b0102c620e85fa813f02541214091824602c2006c0910019016e02d800c8087010c0064035806a0032004c009013d001e003809e80ef001c03b413b844e06aa067c1d10aae150c0d5850c810b0724078865080f7018c0f6801700ca01ec28c82750c1e16c40d9407b810a07b419585e3019e09fc03d40af83a6063c08080ae827316740d240af815e08543064129842a17a42cd84b482231adc18c831b0d9609bc2b740d58652161a064c04f0d79025e20b86d6809f048c0398121009e0ca400a80c9085a0edc04b40c7876e079c06340c980e6048408981290a5a032429d823901aa123c11580ae81ab063c31840c9819214240ed8526812f04fc09e838503160442027c07306061aec02783ff07fa025a027c0730c720c0c35d83b701aa013c04b8281074a04e4093c2f5052d025e04b8032809f035403983b70c72079c0e68303024200c4093815f097216f40c481f1046e013c0c0828f027503561db81bb00e618e40f381cd06061aec09083830972025c11e804f03ba09dc1ab866301a9013e35d8319063a0d1c0248377052614a42fc84f5089a15842b2868507ae013a04bc4b9070a18e40f382390606025c109835f01b607d40de842306320d1c1864121865607bc31c4073800a07dc0f7846f03ee07bc002809b04c6096c09080730476180212dc3b7037700c4141412181360744090835f0472096a090c09b000a0edc09182630242022412981bb0749096e12d836a8377044c11c839903a21724277853b091e06ec296412182421582131c1f7000a026c1f5858d00e6074411c870104b713ec27585c880e707bc039815a818f031c2d98163022107de0fb850f0aaa04742964213801200bc17341f782460012099c18f03b2109409941df83be0b5c28341df83b6077c28b41f588be12e203ac0750019075e0f581b083a310642aa4157805e055a0d0c2c7063905f6119864480c3018405f831a810b0cac0f68063010905d610281ff01a608f2033c359000901060208066825b0794328802d01ae04b426f416f86fe06cc1bc8651008205ba0b9c3610acd023e04783428277181c09d40ad815a05c621c81750879055e018823c816b106c11581cf031e02d2091c1eb0041043e1e18430816300840f281728073079c308400389d612c417d864b08660c1c0ae80b1057211440e8801d08d6129c087800300aa06842494003800600e432d8268821f12c417d830704b6043c02a80390925043e25884430af610fa05cc2c706b5016619684f2808f00840f581e503ae0de40b9804701721582023c1ed03d607940e683610abe143c0be8545070a0e041c1800d00b2087402340b98042079429d81d70d3217c41c0856480fb007c1ad4059821e1762010c0590c3e048c2aa80b900b20de40eb847502461b3c190819f004201f40ab856106ca0d8c2a6866f0a8a0e8c13184ef09d208a4106840f08260bfc25984f7089e13040fb81f5061202940b88620804311d4091832f00b20de40eb80b906be1b3c2a2850f02fa07540ef853b0a3e04a40ad838107060ecc01040b980b2048c04d861e80b3048c2aa80b906f2075c23a81230d9e12cc277843704120c840d884b1097a0c9402c84b881730de40eb847502461b3c19085610426026c36480b904c601242a681b102ae08242ed832484271b3c2a2866f0d2213cc20784bf0746055c1924123853a19c426b80150762084c091810708ea075c1bc82ef06be187c35b85610a7618bc20b81d502fa0a8c2a242ef853a11d4338832103ae14ec172c325098a16aa14ec2130ce2135c00a847507620c840eb83790252056c1c08383027e194c20183a5053a094c30f83250aca12f4275824484e3131433642458be21582109c37905c9075e1bc81d703ca012c17281d703ca012c33884d7002a0ec41a3863f02b60494083812301ae12e411d82ef06d20b4a0ebc1d707621644109832b0095084e29d83b103ae084c1228271013603f2138c1eb050e09c400a812305a70d1c1a4855f05470a8c2da424584260e641bc850f0a8a07540cb85610b82105c1a4849d0abe13ac23282de8427186c0eb835f0b5616f41b483b103d60de427d84eb042614441a6850d050e005409182450a1608342dd83810a2909161b4838305a60032109c503089a08ac1a381d501c609142e082090d7e182c177821283af0d1c0b981d70725048620b81210ac90e4e02f831a82430f5c09041d782e60de421682e482e7075c0b9809b06f203f436783930c3e15842aa850f0a76055c2d5870b0a9a18a427e41d782e6026c07e861f00fa1b3411c80e306e612ec27b85a90a7505ce1bc81730772055c28786cf00961514276817c82e70e6411c840b0a76) (ReplayFast.packedGroup 6 0xb4422e835280770a1c2aa402b8c3e004601585450076004402680470a5a003c27d847707020de40648564809b00441e1803b0a7600ac2a2800502920134296800f093a1082026c011078600140a48131007608e4015854506be07ac14382ab02b2005435b80e9009a0e2433486130dce1bec132404d8aca05340648696802300ac2a2803b0a76065c11c82290a3e074c0258047000a158c0db811b05660044246848f09d6119424f804d07da152a026c22906be042c16f403b80561514026803b0aca0e04368857f00971c44296403b809a147c01585450452083402581b5000a1b442b182a307da195c27e84fb099613ac00785bb0a5a15840f284a306fe1534328812d075a1a8401d8117023200d41b2827c8097013428f802b0a8a08a41d880210a5a012c00781d90546127414f404d80561514114806b000a0e04026406b83ce0f0c015854504520d7c0a486c1002a0494026838907021b441bd83870dce01ac29681070bee1bcc110865480d70f0c0a480150a8a067c00781a909f60f940c5843b02820fac0768167057a0f4a026c565009a013c2b1404d86be0fb432b84fb001e0a6c29680bb0ac100ae1af809b001600ac2b2806b00ee10042c682a300e201342e281e7033603c40e382e3044a0d1419e86030dda0d1c274837d048901361af809b005601dc0358401054601c4005858d0a3e004c04281cd085a079429680b3009901c604d800b0ca61a841a282e300e101de04d806b0056002c0578077085210ac202809d07620eec18e8085047619ca03bc09b005601ac057851f06be0a8c0098077039a10b40f2852d009a044400f82ef01660e1405482188167158c0a98561029a0eac0c4404d8a5a085420d851f0aca15340268379022a038c2874077813601ac151802b015e10c405980f100ed02ce1af80b304a60cfc1a28613068e0b04189825702c209ec0a58225038614b41d285e90c0613a2059c6530dda0e0c32840af81361594005835f0786079c0a486c10336005405786530b8a056c0e380f1044a07ec0fe86ed0c06061c0df84e9054e1582057c3450c260b640b3406b813600ac29d823900d6158c02380af009f0de402740af8a5a147c1bc841b045602bc2b0406b8a7608ac11c809b00561594005835f07da195c27d829b0ac20eec1bf806b019a01e41be81bb01c901ae29d852d016619040c781ef0a3d00ae005835f018a0fec1c4802307ca053c1c386a707020f4c08186ed068e1b44154852d02c217a4019822509de05f4247853b005604d40358180808f0de40bf8046822b0d7c36885630436162c2a2822506fe02ae1be86ed05e101362b0814d075e0622025c1d10a3e026c2a287070452086c20885550a5a012c323836506c6003c0ec8211046e107c277849d030a02ac026836f028a051c259825c816714ec299822b0a5a045428740a98502049a004c13d02c604fa003c1b1035e133c10280a900d202cc003800904c1031e1c280c6829307bc0c740f3877a0ca40a940418a261ba4291402d82fe00b429d837f0081018e0a48594808301040f285328083074402081f10a6501061be80f30ca21bf4020839b036614ca020c0f303a2018c020837b0ca21bf418f83470a66122435b85630642102430f842f06a901060e88431072e194414e8041051d05d61de815282df1bcc09686a082a709cc14a829905b60952016c53302fe00b40bf81530372018c079801501d2147a0acc17f03a200b400a808f0a3d054e07980630372042c273840d0456120c008842f0ac5042e1bd817e80c7018c0e88533019b0cac0f6810a80c71aec0e8806302a60cac066831b063a0b1c330415383a21aec0f6806309b501f6011807c82671bcc18d40f386f205fa016c02d03a1039e216831c81bf10b418d40c7818e1b0400a40db81c618641b982b1059e0c9c22280de8133147c2a683ad0ac5023e0f880e8805b0ca40e8827303760c72005c0e7011e002c04c802d01e6036c0de40f38132023c12b834481cf0e1c047409f829a10ca047c099011e184c0b0809f029e02a410e823501ae0e2413d804901ce14ea047c09f01b6036419c808f07e5027e04c802f05fa036c10380f3013d023e04c820102c20a940a9808f0049040e1c483710359039e05a852c81830ea428940b98a5a147c099853a80ef072403b81c4815300b401782d702e902360f2816e80c309ac18c403f898613a41c8843501ea0824369403983de018c30784b7036e0c7403080b8801f08a4232841b09d615e4007838d029a00e40c882df0b4e02242f483470c5a0cc41c080a905760564368836d0182124c228803f011900e627584e50bd1003e275857908360644232822902b217a415d85a70152121401c845909a60f841e3814d09520de4344847b01ce040c09886d10836003a01cc19f039a076417f80390a3a077c290832b0bd900e627585e905fe076c0e781cd078600e40c7855904ce03f201cc5090a1a1444317803885ff13ac32342ef84d619d418e42ab878606dc00a810681770de40f88004811f02fc05d808f055609ea02dc05b063905960b28596804f0c7414c837705ea0a4c0be80268217018c08542118a8a08440b442e780b60c6a16bc6e303fd057e2e6815e85730de42b042a383d2063a032c1ed00c90a760dd828f872e0c7202fc05f0e1d0a0e1c383890d4e)))) (q (q (ReplayFast.packedGroup 6 0xa14035402380c6009c02e8217006e01c41c48387000200841958369050a0054011831f06ee098c0be8205046a00cc1e883cf00cd008e01b832b00460e1c16282c1062601cc13d842d0ca2071c1e180eb03fa100c1e940738ca601d40be806b87f6162202ec03700c60e2401086d1005601cc01384e3064201dc195801500ba0c7c1a3835b016e02fc1ae820080bb00dc1c3805d0dfa0094328814f03160f0c035814080ef00dc21684e2804f00dc06a8329078207a4361802680e700dc0318071070e000413b863d01aa1b0419482a30d86015411a823307f600cc17a8297080e1a8c17b818c80e3000403186bb0042157c1ea83e30c0a13a427b83870da200ac1c4843d001a08941e6820680c7000401b81e501aa00dc1c3802107121c3419d81d706d20a141b8806300ea066c1fd82a100cf0bcc17440638b2a07ec13d400186f6157c1b08349004200dc03181f103ce184419086d10a5a106c2f4821509d2177427b860304820002031c55f06c20d2401b83bb05460084368806703ca168c1bf83210ca205bc32981b1043e0dc41f48275063e0b141a88439087a0fac112840700c605dc0de406780421b442af8361069200dc1dd82a303be14b400085ad0bd100d63688563085e14b42ef857880430de42af807100421aec30284e9006e0ec415180c70056118c27b81df0d7614b41a4803500cd01c61c0814c80db0c84192406984a20c640fa831e80c30184034406b86ee0594102406986320c6c13786ea8027004c07940678bd2166c10a81390102068c209841103260cd41998231014a0b5403340578786052200dc02b06e500661bf8497021a061c03e4001887a10e42ff80d1044a16ac0cf8001068e0d242af8005009a098c18f82510d961bdc329806c8003185400c80010abd006621e84390bfe034411285ab000a013400d801903ce014433b82dd038d01360028243065607a42f6401b8bd213bc2638439087a17fc11282150836067c131804d07da144c07185dd06420c9c18e855104b2006a026c5e909e612fc27784c7087210f41168171042a106c2e885150bba0dd41938321009a066418e82b7003709cc02b40198a460be429240018bd213d422684f3097e13bc263843907d610f41168171042a106c001806908ba11fc000801900360284070816d0bba0dd412482eb009a0a2c0c1805707761b1202bc41b0dae05340808394800301dc23384730bd213cc25f84e908c613bc243843d045a05c410a841b00ce00040c9808b034e069419b805701f2036a034c5a507e215b2033c5e909d2118c21e822d02e2085403b846108e60bb419a806900cd0156131831b00aa0c72033c169032a022a02ac2c706b602dc2c2404980160e241fd8283070e019c03586b6807b02d4024831a806f000c2aa403584b6158200ec01306021ab2003c13b0a09000e00386d1000600741a680070a5a147c09482b880070d340018007060a10640d583210da20e041bc8073013e157c27784f306c212cc25f8561064a171c109854c803b000c00380210da1001e0018305003a157c00381e5006a0c842c3870a806b067c1b0834d083203b421e8171044e00dc25e8373041e08fc230864b08d200d201bc2fb069a042201ac2fb09de13a427984b308c612fc18583350baa0d3c01b8054800f0d3420c801d0abe0d843488545000e14b200ec419060a001404d80910a8a086c1bc8070800f0d8417d834d083217a410a84e9046213dc231843d02e2089c19983350c66089416a8089042e15d40b08473004a0284045819508ad000e182803d0006099c2af4003807a0de41f780a90a0212fc27e84b309f60bec01e8007069a1064182809d069a1064275843306c20bec23c8333056a10dc0ae8335014e0f541c68259049a114400e839d08e2129c077837d04d2105401a832303e6022c06e800281530d8401e80bd06f200f204ec70b060d01a601b80a5011500f6003854d0ac20d34003809d0abe01a427784b30646171c1828007013a157c04d8399007a028e015843c813b00f41a6841905f60d840aa80a3064602c425784b10966118c25e84ef066a0dcc2198437013a030c0ae83ef0159028e3368536813b0c141a6866d013900f61a684fb09d601a401e855e813b0244059406988320c1421b800501360244383403d869a106427d84eb013e0f1c21b843302ba11e417d836106660cd415a80a709aa0d3427e84b301621532003c34d08320c14057800507de157c1b08691015e0c14002855f06c20bec1f78289069a10642a2800709de13a427984f708c612fc21c843d02e20ccc19a82d5019615d420a8473007a022c00d80a3009a0dd2003c0bb015202bc18280050abe0d34325820900d202e40f6800680d30c1405780050abe192c10480bb069a106404f836107de1b3404e80ed0a5a10f41c48225073e08040a780690ca902ee05480af069a02ec06440ed869a106427d8501097e0dcc071800281930c1436680050abe0d841a880bd86f6034205dc34d017a02e2059c5e90a4d02be0548305069a024405c40a9815203ec04e40a9860a02a400280910a5902a62af80fb069a02a41b085070a4e09c42ea40a98abe0f1418280910b2207ac19083ef05f60d3429d81370cd9027608e850e80ef089c0b8857480e300141c0807280d70f8c0a786ed07a605f41548032809b) (q (ReplayFast.packedGroup 6 0x8e0158047003a15fc00540118abe0d2402386d100021514015801f09f613ac008832108620eec00684170b25004628084bf0021002e00084ed0015007e0008047039a07ac0f2802b0017002c2e6822e803b0dec00e81ed021e000c1958554803b011c19d80010a8a07b4023802b045e13ec275859900f6074400280fd0b25006600180010a8a1bfc067400d8a4214440b986e88017000410540098a1e07540008545041a00ac07b86250c290006001855500160034004800107f2007c02b802b0012002c1c6814d082e0074006800107de14ec1d4822b0032180c01f401f80560024005838d029a105c006800107de14ec115854d02f20a1c0a1401d801a158a005c0010a7608ac00683ef004613ec2758037001614b420d85e9042a0d1c03f862f0079002e00580370012053400680cd003a0a1c009401d80020024005814d001a00dc066801501d2153401184fd001a002c01b8009029a158c2658009003e10bc00e401f875a147a005c0030aaa158401184fb09d615e4005801f09fa132c296801d801a000406681bb003a03a429e400b800600340048001025e1b5c34e81bb019a00d42af800b06fe01e41be80e48047003400080090056034200fc02d0006155427d84eb086a10cc10483470af214b400f8329004606c40dd8560804700340f58098803f1584136837f026500360008037001200342af800b070a007c1b683830431007e01883830dda097a006c001008e007c00680b8803f0cc4272400d8246003200cc52d0cf6143a006c009009e0de400480010a7614cc2af814d0b5d00260018555001a0e240048387012a0fea004c00d0012175a006c0090712007c0a7838706f600341008019004604cc18c8061042e1982011c00907120e1c0068023005209ea011c02b0712007c0008321070e0064011814f00f20364000853b05a60b9200cc009001a0804104838906f60e1c00f8151029e0d1c05f8025058e0064019802f04f60c74037802b0642009a017c009001a0e1c014401980120e2400f814f001a080405f8025070e0004017801900531c341494019803209ea006c01f07120e041e88387005205440a7800d00860254012803300920b1c162831d06520112024c38907020e1c021801f029e00340128151012a00cc1e8802906360c7c19482c3008b0a141b482e8805305440a7800b018a1adc01982e1070e1bba00fc0090712007c1c3824a803f00241c4801f070e010c103401f8052007c16582c107a5007e00480290406007a014c31b063e0ca41bd8278803f0dec1ad831b063e0ca413c4009800200240fe838707121bb4021800d01a6190c1f183d302ae0ab412382c1063d00461a48324801300041c08011001208942af83ef005600a41a485e90a59006603c832b0342008a008c38700020e241bd870d04f6035c00886430032053c0fc8654803308141e982c906e100461e8820506e20b0415f831e80130004005823d001205ec1028371054a1aa2004c00b044a00040ab823d00120cfc005836c8013000429d8425068e0dec08f86bb041210dc27484f70145000601b800100120e040244009800200dc00881e503d20024131801902c21adc2564019800200dc00881e903ca00241318653039603c4376825101cd002600881e50002007c35d801903d2002401b800b046600cc02283770056037c1a38357013e1984279831d097e01b2022c6bb029a18b41a3809f09de147c2b0852d0a9a0ebc304401f80220794000803700160dfc1bc837d0dda007c11282330c0600cc29684e9092a18b200fc37d06fe1bb40de85bd0155006600886c3006e0ca400c837902e9006600f801103d205ac00c401f8002004401b81e503d20ca4088801f003219f435d831b068e027c27484f7070a089436880a2803300440f281e9006e0ca40008111003e0bbc361800b07161bb41da816104660704019827b0c5a0c5c33f4011806e035401b8001001200441bf837906fa02142f686fd00320c4437b4019800200dc1bf837d0dda002418f835706b21adc0a583e9073a088c00c4011800200ac0048037001600441c2838300be1bb435d8045044a08cc019862d068e027c27484f70a3e10f42b081290a59011609581bc802300240008037001602140088225038a03c41c5823b0d41004600080090a36158420b86d10056053401b860302f2130c274820907220e3c04f80f504b20d1c2df831f01060ddc13f4009800200dc00586c103ce066c022822507860a8c218801506420044004815b0c0612ec0268347064901360228225006e1b040f38001078610c4005819b05460054004815b0c0612ec26185c501e21b440088321059a0cc4182862d01261bb40fd837d00d205340f080f502fe01342b0839101820e441ca828d0b6d01360cc854f0aa6078c12783948013070c32980090c55011602881e7000206e40ce8677038e06f40268652804f01640bf843680470cac17340218242031a000c001004200dc0dc8023048605342af802709f600d6275802d0c09009e01586d1029a157c21c8097069210cc27984bf006a079406a8199064a0c9c28740238002008401b838700c60e2402e8217004609bc0ee82c306d20a1401381ff040205440228052804f08d4119806a8047017401b806307120e1c01080270046016c18c8055058a0b0411a823306d2) (ReplayFast.packedGroup 3 0x6400981e50946003200cc047050e0036002800c8027001c023801304ce0062003c01b0abe000c003401b808e001414380d503ca002a003c331000e003419483c10b45001e01d8331008e001a00cc019000603fa004c0470012001400e800d81fa074400180010a8a164c27984bf0a1a038c366801a8013008c0238009003a0a1c005c02b0015001e1f780010732151429d819709da157c0068361082e0104117815f000d008e004837b050e011c19d4009803a011c36880090a7600042a280470da200ac00e80150046023c00f802509f613ac1e1808702fe164c1a383870de60c7c35284f904ed009600086150a89))) (q (ReplayFast.packedGroup 2 0x14032832b0072005a002c005000e0054004804700021514368802b061e0cbc047814d02fe1a4a002c047000e02640238009003e002c368800100560a4427d84fd0996140c226854b0a8a01041f68011000a0e8424d81130ac2163c26f81f70376023432986dd0d4a041435a84f9055e0d02003c047000e) (q (ReplayFast.packedGroup 1 0xa8c296851f0a1e003c24e8454800f00240018005000e109429d855506f20082004c6d1000f0014015852d000215140078548800b00140f68599006e) (ReplayFast.packedGroup 0 0x8545000a001c02580030aaa109429d800700120ec400280010a8a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1813304 : (runProg 5 (evenMask 217) (s1813304,get4 s1813304 0) p1813304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h43 h60 h61 h107 h113 h120 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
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
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u32 := (R (R (R Z4092 u43 43) u96 96) u107 107)
  have u48 := (R (R (R Z4124 u43 43) u107 107) u112 112)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1813304 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1477 u89 89) u125 125),(R u128 (R u120 Z2890 120) 128),(R u1 Z15 1)⟩,⟨Z552,Z1778,Z3550,Z552⟩,⟨Z860,(R u57 Z2081 57),Z3885,Z860⟩,⟨Z1158,(R u121 (R u113 Z2525 113) 121),Z1158,Z1158⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1531 u96 96) u126 126),(R u57 Z2956 57),(R u70 Z278 70)⟩,⟨Z633,Z1881,Z3619,Z633⟩,⟨Z926,Z2223,Z4041,Z926⟩,⟨Z1275,(R Z2616 u49 49),Z1275,Z1275⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1593 32),Z3318,(R u65 Z396 65)⟩,⟨Z686,(R u70 Z1940 70),Z3763,Z686⟩,⟨Z1003,(R Z2326 u125 125),Z4072,Z1003⟩,⟨Z1354,(R u124 (R u120 Z2690 120) 124),Z1354,Z1354⟩⟩,⟨⟨Z460,Z1705,Z3385,Z460⟩,⟨(R u48 (R u32 Z755 32) 48),(R u71 Z1999 71),Z3854,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u70 Z1091 70),(R u63 (R u48 Z2385 48) 63),(R (R Z4125 u43 43) u107 107),(R u70 Z1091 70)⟩,⟨Z1403,(R Z2776 u56 56),Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1481,(R u57 Z2914 57),(R u65 Z32 65)⟩,⟨Z580,Z1799,Z3568,Z580⟩,⟨Z886,Z2139,Z4017,Z886⟩,⟨(R u120 Z1196 120),(R u121 (R u113 Z2532 113) 121),(R u120 Z1196 120),(R u120 Z1196 120)⟩⟩,⟨⟨(R u7 Z296 7),(R u63 (R u32 Z1538 32) 63),(R u128 (R u124 Z3095 124) 128),(R u7 Z296 7)⟩,⟨(R u6 Z642 6),Z1892,Z3661,(R u6 Z642 6)⟩,⟨Z933,(R u124 Z2263 124),Z4049,Z933⟩,⟨Z1294,Z2650,Z1294,Z1294⟩⟩,⟨⟨Z421,(R (R u32 Z1613 32) u64 64),Z3333,Z421⟩,⟨(R u7 Z697 7),(R u70 Z1950 70),Z3780,(R u7 Z697 7)⟩,⟨(R Z1028 u5 5),(R u62 (R u48 Z2332 48) 62),Z4084,(R Z1028 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2721 u49 49) u61 61),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1716 u2 2),Z3415,(R Z469 u66 66)⟩,⟨(R Z814 u49 49),Z2005,Z3873,(R Z814 u49 49)⟩,⟨(R u70 Z1103 70),(R (R (R Z2429 u107 107) u112 112) u127 127),Z4147,(R u70 Z1103 70)⟩,⟨(R u124 Z1411 124),(R u120 Z2792 120),(R u124 Z1411 124),(R u124 Z1411 124)⟩⟩⟩,⟨⟨⟨Z187,(R u62 Z1488 62),(R u57 Z2922 57),Z187⟩,⟨Z612,Z1839,Z3589,Z612⟩,⟨(R Z896 u66 66),Z2154,Z4025,(R Z896 u66 66)⟩,⟨(R u57 Z1223 57),(R Z2563 u49 49),(R u57 Z1223 57),(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z313 71),(R u63 Z1553 63),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u71 Z313 71)⟩,⟨(R u6 Z650 6),(R u6 Z1909 6),Z3708,(R u6 Z650 6)⟩,⟨Z951,Z2276,Z4057,Z951⟩,⟨(R (R Z1318 u89 89) u122 122),(R u124 (R u120 Z2678 120) 124),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z437,(R u113 (R u65 Z1676 65) 113),Z3372,Z437⟩,⟨(R u71 Z723 71),(R u7 Z1967 7),Z3806,(R u71 Z723 71)⟩,⟨Z1045,(R u62 (R u48 Z2343 48) 62),Z4107,Z1045⟩,⟨Z1378,(R u113 Z2745 113),Z1378,Z1378⟩⟩,⟨⟨Z503,Z1731,Z3441,Z503⟩,⟨(R u113 (R u65 Z834 65) 113),(R (R Z2034 u8 8) u56 56),Z3877,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u7 Z1126 7),(R (R u48 Z2456 48) u64 64),(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1428,(R u63 Z2820 63),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u62 (R u32 Z1497 32) 62),(R u62 (R u57 Z2952 57) 62),(R u6 Z261 6)⟩,⟨Z622,Z1851,Z3613,Z622⟩,⟨Z905,(R (R Z2164 u105 105) u122 122),Z4033,Z905⟩,⟨(R u57 Z1231 57),(R u113 Z2573 113),(R u57 Z1231 57),(R u57 Z1231 57)⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1583 u96 96) u127 127),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u1 Z376 1)⟩,⟨(R u70 Z673 70),(R u6 Z1924 6),Z3756,(R u70 Z673 70)⟩,⟨Z985,Z2306,Z4066,Z985⟩,⟨Z1322,Z2683,Z1322,Z1322⟩⟩,⟨⟨Z450,Z1693,Z3378,Z450⟩,⟨(R u71 Z730 71),(R u71 Z1988 71),Z3830,(R u71 Z730 71)⟩,⟨(R u6 Z1067 6),Z2362,Z4116,(R u6 Z1067 6)⟩,⟨(R u32 Z1386 32),(R u62 Z2761 62),(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R Z1743 u66 66),Z3481,(R (R Z525 u67 67) u107 107)⟩,⟨Z850,(R (R Z2059 u72 72) u112 112),Z3881,Z850⟩,⟨(R u71 Z1142 71),(R u121 (R u113 Z2516 113) 121),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1456,(R u120 Z2835 120),Z1456,Z1456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1478 u125 125),(R u128 (R u120 Z2894 120) 128),(R u1 Z16 1)⟩,⟨Z557,(R (R Z1794 u67 67) u107 107),Z3563,Z557⟩,⟨(R Z868 u2 2),(R u57 Z2083 57),Z3886,(R Z868 u2 2)⟩,⟨Z1163,(R u121 (R u113 Z2528 113) 121),Z1163,Z1163⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1533 u96 96) u126 126),(R u63 (R u57 Z3010 57) 63),(R u70 Z279 70)⟩,⟨(R u6 Z635 6),Z1883,Z3620,(R u6 Z635 6)⟩,⟨Z928,(R u48 Z2234 48),Z4042,Z928⟩,⟨Z1290,(R Z2620 u49 49),Z1290,Z1290⟩⟩,⟨⟨(R u65 Z399 65),(R (R u32 Z1609 32) u64 64),Z3319,(R u65 Z399 65)⟩,⟨(R u7 Z688 7),(R u70 Z1944 70),Z3775,(R u7 Z688 7)⟩,⟨Z1004,(R (R Z2327 u105 105) u125 125),Z4079,Z1004⟩,⟨Z1365,(R u124 (R u120 Z2691 120) 124),Z1365,Z1365⟩⟩,⟨⟨Z463,Z1707,Z3386,Z463⟩,⟨(R u48 (R u32 Z758 32) 48),(R u71 Z2000 71),Z3861,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u70 Z1095 70),(R u63 (R u48 Z2390 48) 63),(R (R Z4126 u43 43) u107 107),(R u70 Z1095 70)⟩,⟨Z1404,(R u120 Z2782 120),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1482 32),(R u57 Z2917 57),(R u65 Z33 65)⟩,⟨(R Z601 u5 5),Z1810,Z3572,(R Z601 u5 5)⟩,⟨Z889,Z2140,Z4018,Z889⟩,⟨(R u120 Z1202 120),(R u113 Z2537 113),(R u120 Z1202 120),(R u120 Z1202 120)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u63 (R u32 Z1541 32) 63),(R u128 (R u124 Z3096 124) 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z644 6),Z1895,Z3689,(R u6 Z644 6)⟩,⟨Z942,(R u124 Z2265 124),Z4052,Z942⟩,⟨Z1295,Z2651,Z1295,Z1295⟩⟩,⟨⟨Z424,(R u1 Z1644 1),Z3335,Z424⟩,⟨(R u7 Z700 7),(R u70 Z1951 70),Z3787,(R u7 Z700 7)⟩,⟨Z1034,(R u62 Z2335 62),Z4085,Z1034⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z2722 u49 49) u61 61),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z474,Z1721,Z3417,Z474⟩,⟨(R u65 Z821 65),Z2011,Z3874,(R u65 Z821 65)⟩,⟨Z1105,(R (R (R Z2431 u107 107) u112 112) u127 127),Z4148,Z1105⟩,⟨(R u124 Z1416 124),Z2806,(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u62 Z1490 62),(R u57 Z2928 57),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z616,Z1848,Z3591,Z616⟩,⟨Z898,Z2156,Z4026,Z898⟩,⟨(R u57 Z1225 57),(R Z2565 u49 49),(R u57 Z1225 57),(R u57 Z1225 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1571,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z664 70),(R u6 Z1912 6),Z3710,(R u70 Z664 70)⟩,⟨Z952,(R Z2297 u61 61),Z4058,Z952⟩,⟨(R (R Z1319 u89 89) u122 122),(R u120 Z2679 120),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z440,(R u65 Z1679 65),Z3373,Z440⟩,⟨(R u71 Z726 71),(R u7 Z1968 7),Z3816,(R u71 Z726 71)⟩,⟨Z1048,(R u62 (R u48 Z2345 48) 62),Z4108,Z1048⟩,⟨(R u32 Z1380 32),(R Z2750 u125 125),(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨Z506,Z1733,Z3443,Z506⟩,⟨(R u113 (R u65 Z837 65) 113),(R u120 Z2040 120),Z3878,(R u113 (R u65 Z837 65) 113)⟩,⟨(R u7 Z1129 7),(R (R u48 Z2458 48) u64 64),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1434,(R u63 Z2821 63),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u62 Z1500 62),(R u62 (R u57 Z2953 57) 62),(R u6 Z262 6)⟩,⟨Z625,Z1852,Z3614,Z625⟩,⟨Z907,(R (R Z2166 u105 105) u122 122),Z4036,Z907⟩,⟨(R u57 Z1232 57),(R u113 Z2577 113),(R u57 Z1232 57),(R u57 Z1232 57)⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1584 u96 96) u127 127),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u1 Z383 1)⟩,⟨(R u70 Z676 70),(R u6 Z1925 6),Z3758,(R u70 Z676 70)⟩,⟨Z1000,Z2317,(R (R Z4067 u43 43) u107 107),Z1000⟩,⟨Z1344,(R u124 (R u120 Z2684 120) 124),Z1344,Z1344⟩⟩,⟨⟨Z451,Z1695,Z3380,Z451⟩,⟨(R u71 Z732 71),(R u71 Z1991 71),Z3833,(R u71 Z732 71)⟩,⟨(R u6 Z1073 6),(R (R Z2379 u112 112) u126 126),Z4117,(R u6 Z1073 6)⟩,⟨(R u32 Z1387 32),(R u62 Z2762 62),(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R Z1744 u66 66),Z3495,(R (R Z526 u67 67) u107 107)⟩,⟨Z854,(R u57 Z2070 57),Z3882,Z854⟩,⟨(R u71 Z1150 71),(R u121 (R u113 Z2519 113) 121),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1457,(R u120 Z2836 120),Z1457,Z1457⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1479 u89 89) u125 125),(R u128 (R u120 Z2896 120) 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z577,(R (R Z1796 u67 67) u107 107),Z3564,Z577⟩,⟨Z873,Z2117,Z4015,Z873⟩,⟨(R u32 Z1174 32),(R u121 (R u113 Z2529 113) 121),(R u32 Z1174 32),(R u32 Z1174 32)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1534,(R u63 (R u57 Z3012 57) 63),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z638 6),Z1886,Z3632,(R u6 Z638 6)⟩,⟨Z929,(R u48 Z2236 48),Z4043,Z929⟩,⟨Z1291,(R Z2645 u123 123),Z1291,Z1291⟩⟩,⟨⟨(R u65 Z405 65),(R (R u32 Z1610 32) u64 64),Z3320,(R u65 Z405 65)⟩,⟨(R u7 Z694 7),(R u70 Z1946 70),Z3776,(R u7 Z694 7)⟩,⟨Z1019,(R (R Z2328 u105 105) u125 125),(R (R Z4080 u43 43) u107 107),Z1019⟩,⟨(R (R Z1370 u89 89) u123 123),(R u124 Z2693 124),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z466,Z1710,Z3388,Z466⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u71 Z2002 71),Z3866,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1100 70),(R u63 (R u48 Z2392 48) 63),(R (R Z4127 u43 43) u107 107),(R u70 Z1100 70)⟩,⟨(R u124 Z1405 124),(R u120 Z2783 120),(R u124 Z1405 124),(R u124 Z1405 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u62 (R u32 Z1485 32) 62),(R u57 Z2918 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z602 u5 5),Z1811,Z3574,(R Z602 u5 5)⟩,⟨(R Z892 u66 66),Z2142,Z4021,(R Z892 u66 66)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2541,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R u71 Z311 71),(R u63 (R u32 Z1544 32) 63),(R u128 (R u124 Z3097 124) 128),(R u71 Z311 71)⟩,⟨(R u6 Z647 6),(R Z1900 u69 69),Z3690,(R u6 Z647 6)⟩,⟨(R Z947 u67 67),(R u124 Z2269 124),(R (R Z4053 u43 43) u107 107),(R Z947 u67 67)⟩,⟨Z1307,Z2657,Z1307,Z1307⟩⟩,⟨⟨Z431,(R u1 Z1647 1),Z3339,Z431⟩,⟨(R u7 Z701 7),Z1958,Z3789,(R u7 Z701 7)⟩,⟨Z1035,(R u62 (R u48 Z2341 48) 62),(R (R Z4103 u43 43) u107 107),Z1035⟩,⟨Z1375,(R u113 Z2733 113),Z1375,Z1375⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1727,Z3425,(R (R Z496 u3 3) u43 43)⟩,⟨(R u65 Z824 65),(R u48 Z2016 48),Z3875,(R u65 Z824 65)⟩,⟨(R u7 Z1118 7),(R (R (R Z2433 u107 107) u112 112) u127 127),Z4153,(R u7 Z1118 7)⟩,⟨(R u124 Z1417 124),(R u63 Z2817 63),(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u62 (R u32 Z1494 32) 62),(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z618,Z1849,Z3593,Z618⟩,⟨Z900,Z2158,Z4027,Z900⟩,⟨(R u57 Z1226 57),(R Z2566 u49 49),(R u57 Z1226 57),(R u57 Z1226 57)⟩⟩,⟨⟨Z368,Z1572,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z368⟩,⟨(R u70 Z667 70),(R u6 Z1915 6),Z3733,(R u70 Z667 70)⟩,⟨Z978,(R Z2299 u61 61),Z4063,Z978⟩,⟨(R (R Z1320 u89 89) u122 122),(R u124 Z2681 124),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R Z442 u2 2),(R u113 (R u65 Z1682 65) 113),Z3375,(R Z442 u2 2)⟩,⟨(R u71 Z727 71),(R u7 Z1974 7),Z3817,(R u71 Z727 71)⟩,⟨(R Z1051 u69 69),(R u62 Z2348 62),(R (R Z4113 u43 43) u107 107),(R Z1051 u69 69)⟩,⟨(R u32 Z1381 32),Z2753,(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩,⟨⟨Z512,Z1736,Z3445,Z512⟩,⟨Z845,(R u120 Z2043 120),Z3879,Z845⟩,⟨(R u7 Z1130 7),(R (R u48 Z2459 48) u64 64),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R Z1450 u61 61),(R u63 Z2823 63),(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1512,(R u57 Z2954 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z627 u69 69),(R Z1874 u5 5),Z3615,(R Z627 u69 69)⟩,⟨Z913,(R (R Z2167 u105 105) u122 122),Z4037,Z913⟩,⟨(R u57 Z1235 57),(R Z2593 u122 122),(R u57 Z1235 57),(R u57 Z1235 57)⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1585 u96 96) u127 127),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u1 Z385 1)⟩,⟨(R u70 Z677 70),(R u70 Z1935 70),Z3759,(R u70 Z677 70)⟩,⟨Z1001,(R (R Z2323 u105 105) u125 125),Z4070,Z1001⟩,⟨Z1345,(R u124 Z2687 124),Z1345,Z1345⟩⟩,⟨⟨Z454,Z1698,Z3382,Z454⟩,⟨(R u48 Z746 48),(R u71 Z1993 71),Z3835,(R u48 Z746 48)⟩,⟨(R u6 Z1077 6),(R (R Z2381 u112 112) u126 126),Z4118,(R u6 Z1077 6)⟩,⟨Z1389,(R u62 Z2770 62),Z1389,Z1389⟩⟩,⟨⟨Z527,Z1749,Z3517,Z527⟩,⟨Z856,(R u57 Z2072 57),Z3883,Z856⟩,⟨(R u71 Z1153 71),(R u121 (R u113 Z2522 113) 121),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1468,(R u120 Z2838 120),Z1468,Z1468⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1480 u89 89) u125 125),(R u120 Z2908 120),(R u65 Z31 65)⟩,⟨Z579,(R (R Z1798 u67 67) u107 107),Z3566,Z579⟩,⟨Z882,Z2138,Z4016,Z882⟩,⟨(R (R Z1186 u8 8) u56 56),(R u121 (R u113 Z2531 113) 121),(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨(R u7 Z295 7),(R u32 Z1535 32),(R u57 Z3014 57),(R u7 Z295 7)⟩,⟨(R u6 Z641 6),Z1889,Z3641,(R u6 Z641 6)⟩,⟨Z931,(R u48 Z2241 48),Z4048,Z931⟩,⟨Z1292,Z2647,Z1292,Z1292⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R u32 Z1611 32) u64 64),Z3321,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z695 7),(R u70 Z1949 70),Z3778,(R u7 Z695 7)⟩,⟨Z1022,Z2329,Z4083,Z1022⟩,⟨(R (R Z1371 u89 89) u123 123),Z2700,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1715 u2 2),Z3413,(R Z468 u66 66)⟩,⟨(R u1 Z798 1),(R u71 Z2004 71),Z3868,(R u1 Z798 1)⟩,⟨(R u70 Z1102 70),(R u63 Z2398 63),Z4133,(R u70 Z1102 70)⟩,⟨(R u124 Z1410 124),(R u120 Z2791 120),(R u124 Z1410 124),(R u124 Z1410 124)⟩⟩⟩,⟨⟨⟨Z161,Z1486,(R u57 Z2921 57),Z161⟩,⟨Z610,Z1829,Z3575,Z610⟩,⟨(R Z894 u66 66),Z2143,(R (R Z4022 u43 43) u107 107),(R Z894 u66 66)⟩,⟨(R u57 Z1220 57),(R Z2562 u49 49),(R u57 Z1220 57),(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 Z312 71),(R u63 Z1547 63),(R u124 Z3098 124),(R u71 Z312 71)⟩,⟨(R u6 Z648 6),(R Z1901 u69 69),Z3707,(R u6 Z648 6)⟩,⟨(R Z950 u67 67),(R (R Z2271 u107 107) u112 112),Z4056,(R Z950 u67 67)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2663,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z433,(R u65 Z1673 65),Z3341,Z433⟩,⟨(R u71 Z717 71),(R u7 Z1962 7),Z3803,(R u71 Z717 71)⟩,⟨Z1039,(R u48 Z2342 48),Z4106,Z1039⟩,⟨(R u32 Z1376 32),(R u113 Z2739 113),(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨Z501,Z1730,Z3434,Z501⟩,⟨(R u113 (R u65 Z828 65) 113),(R u48 Z2022 48),Z3876,(R u113 (R u65 Z828 65) 113)⟩,⟨(R u7 Z1120 7),(R u48 Z2442 48),(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R u124 Z1421 124),Z2819,(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u62 (R u32 Z1496 32) 62),(R u62 (R u57 Z2951 57) 62),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z619,Z1850,Z3596,Z619⟩,⟨Z902,Z2161,Z4032,Z902⟩,⟨(R u57 Z1229 57),(R u113 Z2570 113),(R u57 Z1229 57),(R u57 Z1229 57)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1582 u96 96) u127 127),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R u1 Z373 1)⟩,⟨(R u70 Z668 70),(R u6 Z1918 6),Z3735,(R u70 Z668 70)⟩,⟨Z980,(R Z2300 u61 61),Z4065,Z980⟩,⟨(R Z1321 u122 122),(R u124 Z2682 124),(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨(R Z443 u2 2),(R u113 (R u65 Z1685 65) 113),Z3376,(R Z443 u2 2)⟩,⟨(R u71 Z729 71),(R u7 Z1978 7),Z3823,(R u71 Z729 71)⟩,⟨(R Z1053 u69 69),Z2360,Z4114,(R Z1053 u69 69)⟩,⟨Z1383,(R u62 Z2758 62),Z1383,Z1383⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R Z1742 u66 66),Z3446,(R (R Z522 u67 67) u107 107)⟩,⟨Z847,(R u120 Z2049 120),Z3880,Z847⟩,⟨(R u71 Z1139 71),(R (R u48 Z2460 48) u64 64),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R Z1451 u61 61),(R u63 Z2824 63),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1513,(R u57 Z2955 57),(R u70 Z277 70)⟩,⟨(R Z628 u69 69),Z1880,Z3616,(R Z628 u69 69)⟩,⟨Z916,(R (R Z2168 u105 105) u122 122),(R (R Z4038 u43 43) u107 107),Z916⟩,⟨Z1269,(R Z2615 u49 49),Z1269,Z1269⟩⟩,⟨⟨(R u1 Z386 1),(R u32 Z1590 32),Z3317,(R u1 Z386 1)⟩,⟨(R u70 Z679 70),(R u70 Z1938 70),Z3762,(R u70 Z679 70)⟩,⟨Z1002,(R (R Z2325 u105 105) u125 125),Z4071,Z1002⟩,⟨Z1348,(R u124 Z2688 124),Z1348,Z1348⟩⟩,⟨⟨Z457,Z1701,Z3384,Z457⟩,⟨(R u48 (R u32 Z749 32) 48),(R u71 Z1997 71),Z3837,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u70 Z1089 70),Z2382,(R (R Z4123 u43 43) u107 107),(R u70 Z1089 70)⟩,⟨(R u32 Z1392 32),(R u62 Z2771 62),(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩,⟨⟨Z528,Z1752,Z3545,Z528⟩,⟨Z858,(R u57 Z2074 57),Z3884,Z858⟩,⟨(R u71 Z1156 71),(R u121 (R u113 Z2523 113) 121),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u120 Z2839 120),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1813304 ok1813304)
