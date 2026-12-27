import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438291535) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 3277139) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823350956079) (lf 139652607492186) (lf 69823350956079) (lf 69823350956079)) (lf 51133398278219)) (node (node (lf 385055) (lf 206716307046488) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 118208171532435) (lf 9482770506747171569856) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 14630838362) (lf 62125695688745) (lf 62125695688745)) (lf 119860593524939) (lf 6913024067)) (node (node (lf 12684894365) (lf 3162407) (lf 12684894365) (lf 12684894365)) (node (lf 1116994424494424216) (lf 119858042454056) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6107619411) (lf 136905372803301))) (node (node (node (lf 1597587) (lf 62129856946281) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 3408225) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866527) (lf 136355548954736) (lf 140200551866527) (lf 140200551866527)) (lf 999920078253801626)) (node (node (lf 270353) (lf 1711436585126035516) (lf 270353) (lf 270353)) (node (lf 102266259734699) (lf 10200743941) (lf 102266259734699) (lf 102266259734699)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 10201735192) (lf 106114751766697) (lf 106114751766697)) (lf 15906480331) (lf 15638241477)) (node (node (lf 10805829787) (lf 3309873) (lf 10805829787) (lf 10805829787)) (node (lf 104466222637226) (lf 131953475846196) (lf 104466222637226) (lf 104466222637226)) (lf 1761367) (lf 1630363545496207434))) (node (node (node (lf 581639) (lf 141303419363561) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3391851) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 10134659219) (lf 141304358887647) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 15033171973) (lf 15906218155) (lf 15906218155)) (lf 13356277897) (lf 53332690018337)) (node (node (lf 32437539397651) (lf 3260687) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 15033573472) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 13208364209366475784230)) (node (node (lf 53328528777241) (lf 3178813) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311917) (lf 117660629778496) (lf 68723839311917) (lf 68723839311917)) (lf 122060287959190) (lf 62129722662957))) (node (node (node (lf 630813) (lf 811091) (lf 630813) (lf 630813)) (node (lf 10920940892388331929608) (lf 3539315) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 6641530511650192507012) (lf 141304358969537) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 1044953874766020804) (lf 141302345490593)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 170428463464486) (lf 105563317338136) (lf 170428463464486) (lf 170428463464486)) (lf 53331750412365) (lf 66527500754985)) (node (node (lf 8265006124671624741008) (lf 3342661) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557138589) (lf 16913170556) (lf 106115557138589) (lf 106115557138589)) (lf 123709622509721) (lf 1135037413527748780)))) (node (node (node (node (lf 548871) (lf 132507192058063) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 3424599) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 136354475212896) (lf 8523341883) (lf 8523341883)) (lf 52232909905947)) (node (node (lf 1302673) (lf 206716307046488) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 3408255) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1459208065340948484) (lf 105784551419033653416149022)) (node (node (lf 963857191810515078) (lf 3162371) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62126769446957) (lf 15301927012) (lf 62126769446957) (lf 62126769446957)) (lf 5167996997) (lf 1876069)) (node (node (lf 14832607389) (lf 3375401) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399003) (lf 131952670539816) (lf 34638710399003) (lf 34638710399003)) (lf 6107586579) (lf 136904835899561))) (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 3375461) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019871287591070) (lf 139654620758136) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 122060489179290)) (node (node (lf 1319057) (lf 17249050845) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 12080021509) (lf 3020251173) (lf 3020251173)) (lf 14430036163) (lf 140202699579551)) (node (node (lf 101715094462601) (lf 3178761) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084346957107568115856) (lf 12080783412) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832738501) (lf 15369543845)) (node (node (lf 10671579287) (lf 3473717) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 105565599039546) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470535) (lf 1630363544824922154))) (node (node (node (lf 1630343) (lf 141303419347177) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 3211631) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744825) (lf 139103053766869)) (node (node (lf 1220629) (lf 140754603065566) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 15435874309) (lf 12684992677) (lf 12684992677)) (lf 15638143175) (lf 53332555735073)) (node (node (lf 10404224882845128286226) (lf 3391763) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674136125460) (lf 15436226662) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14027448523) (lf 130857454854342)) (node (node (lf 87046200935750735069642768) (lf 3277119) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 95507501207548606221221916) (lf 126456722931776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1777753) (lf 68726792429613))) (node (node (node (lf 1417361) (lf 2072825) (lf 1417361) (lf 1417361)) (node (lf 92919941079177) (lf 3424633) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933327044768) (lf 53332690034775)) (node (node (lf 1237015) (lf 141304224751857) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 11275395112) (lf 11879702695) (lf 11879702695)) (lf 1044953874766020744) (lf 141302345375905)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 106115288703145) (lf 123155503644696) (lf 106115288703145) (lf 106115288703145)) (lf 12396644407632502292496) (lf 66528037642281)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (node (lf 7084401006900703232156) (lf 125358687682646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101272277) (lf 7584211023)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773452495) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3391835) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 131956697071716) (lf 8523341855) (lf 8523341855)) (lf 12765570287955624935450)) (node (node (lf 1433735) (lf 16712016057) (lf 1433735) (lf 1433735)) (node (lf 3959808043) (lf 57349) (lf 3959808043) (lf 3959808043)) (lf 15369543875) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 3227907) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494649641645491191824) (lf 16107233392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241787981) (lf 59930430971941)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051482) (lf 102266661453876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237781) (lf 16175145129))) (node (node (node (lf 1122437) (lf 13577312605488510992432) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 3539301) (lf 2751782947) (lf 2751782947)) (lf 35738356260897) (lf 53332555816989)) (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 12885426181) (lf 4094042157) (lf 4094042157)) (lf 15503909063) (lf 9371954918371161129118)) (node (node (lf 6789122479188201341064) (lf 3195149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 434227) (lf 12886089792) (lf 434227) (lf 434227)) (lf 1695823) (lf 61029942616103)) (node (node (lf 14966579351) (lf 3424567) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504365) (lf 123157785346106) (lf 33539064504365) (lf 33539064504365)) (lf 12617996333166656897094) (lf 7584194605))) (node (node (node (lf 6198790635083801870468) (lf 141303419314353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 3441009) (lf 1384489) (lf 1384489)) (lf 106115557171377) (lf 123709890928845)) (node (node (lf 10182728842672787832836) (lf 1153061708313116862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1433647) (lf 16643981317) (lf 1433647) (lf 1433647)) (lf 15638077637) (lf 12986944728738332016672)) (node (node (lf 120409073885339) (lf 3277077) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058213) (lf 16644186232) (lf 12685058213) (lf 12685058213)) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 123708011454623) (lf 3408193) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 139650862661696) (lf 106115557187741) (lf 106115557187741)) (lf 66526963769369) (lf 139104396091597))) (node (node (node (lf 1679493) (lf 2072805) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 3539321) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 5838675991) (lf 141304224686273) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 12483354682) (lf 12819226795) (lf 12819226795)) (lf 6107537483) (lf 9445746397716005126304)) (node (node (lf 4093878293) (lf 3359011) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280857) (lf 136349643374616) (lf 136901614280857) (lf 136901614280857)) (lf 15101206735) (lf 15638257893)) (node (node (lf 3422871587) (lf 3293515) (lf 3422871587) (lf 3422871587)) (node (lf 9298023808193998979228) (lf 138552827412566) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16711950553) (lf 62129856897071)))) (node (node (node (node (lf 1204359) (lf 1080995317645164718) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3277151) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200686117051) (lf 131956831289446) (lf 140200686117051) (lf 140200686117051)) (lf 122610379350171)) (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 139269) (lf 102816082665643) (lf 102816082665643)) (lf 15369674949) (lf 140202833862863)) (node (node (lf 10330573015638421454856) (lf 3326211) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 132503030849709) (lf 16912539772) (lf 132503030849709) (lf 132503030849709)) (lf 7315628109) (lf 13134550210374361710628)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559963) (lf 119858847760436) (lf 105016045559963) (lf 105016045559963)) (lf 121510330671253) (lf 7315677259))) (node (node (node (lf 1105927) (lf 132507192107241) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 3457383) (lf 6912548903) (lf 6912548903)) (lf 1441187619047702560) (lf 68725987057693)) (node (node (lf 1812127763) (lf 210015244632126) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 14362001413) (lf 7315365933) (lf 7315365933)) (lf 8486466157489704943750) (lf 53332690051161)) (node (node (lf 7969822190145161576584) (lf 3326221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483379) (lf 14362484822) (lf 483379) (lf 483379)) (lf 7449747535) (lf 13208364209916567371846)) (node (node (lf 35736342749209) (lf 3359035) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 136351925076026) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534) (lf 8389501005))) (node (node (node (lf 237573) (lf 8892402629997261095088) (lf 237573) (lf 237573)) (node (lf 57727649128485) (lf 3391859) (lf 57727649128485) (lf 57727649128485)) (lf 141300197728433) (lf 139103322218653)) (node (node (lf 117110136283283) (lf 141304359002337) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 17046683653) (lf 7449485359) (lf 7449485359)) (lf 15638143185) (lf 123710025212065)) (node (node (lf 120409073868947) (lf 3375385) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228276263) (lf 17046839422) (lf 4228276263) (lf 4228276263)) (lf 16040714439) (lf 66527500755045)) (node (node (lf 123708011454617) (lf 3178821) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021045) (lf 15302557796) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043093) (lf 1135039063399366860))) (node (node (node (lf 918828892453732484) (lf 1876149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 3391869) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 84023517438318590189256710) (lf 141303956119745) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 1736839) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 827491)) (node (node (lf 10537361557) (lf 3195173) (lf 10537361557) (lf 10537361557)) (node (lf 136901614182553) (lf 102265856147496) (lf 136901614182553) (lf 136901614182553)) (lf 16174948557) (lf 132506789404841)) (node (node (lf 11476967587) (lf 3211601) (lf 11476967587) (lf 11476967587)) (node (lf 69823350956091) (lf 126458467762266) (lf 69823350956091) (lf 69823350956091)) (lf 9150593986187843240088) (lf 7449927759))))) (node (node (node (node (node (lf 286725) (lf 69826438291503) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 3342675) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823350956063) (lf 125359358771296) (lf 69823350956063) (lf 69823350956063)) (lf 51133398278171)) (node (node (lf 647199) (lf 25233924200) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 3539325) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 711652314142883974) (lf 9482770506746634698944) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446959) (lf 15033171975) (lf 62126769446959) (lf 62126769446959)) (lf 119860593516738) (lf 6913024035)) (node (node (lf 14832378013) (lf 3211559) (lf 14832378013) (lf 14832378013)) (node (lf 1116998273120665752) (lf 123156577386536) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5839151171) (lf 16175145189))) (node (node (node (lf 1597603) (lf 62129856946257) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 3440993) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144299262110) (lf 138554572243056) (lf 864796144299262110) (lf 864796144299262110)) (lf 122060556427418)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 102266259726498) (lf 10201636888) (lf 102266259726498) (lf 102266259726498)) (lf 12027664488512300269574) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 11274616849) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 15638241445)) (node (node (lf 10805829783) (lf 3375413) (lf 10805829783) (lf 10805829783)) (node (lf 104466222637210) (lf 136351522422836) (lf 104466222637210) (lf 104466222637210)) (lf 52232775721043) (lf 1630363545496207402))) (node (node (node (lf 1122439) (lf 132507192074417) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 3441003) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 15033475168) (lf 11879686309) (lf 11879686309)) (lf 14564335815) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 131407277777095)) (node (node (lf 53330676293661) (lf 3277117) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311901) (lf 119859653066816) (lf 68723839311901) (lf 68723839311901)) (lf 118761685827734) (lf 68727060930637))) (node (node (node (lf 630829) (lf 811059) (lf 630829) (lf 630829)) (node (lf 10920940892388331913224) (lf 3252619) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 9445602264933595545776) (lf 9298154428528259072156)) (node (node (lf 7822122132367603810436) (lf 141304358904033) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 10200743943) (lf 7449468967) (lf 7449468967)) (lf 972891882010476680) (lf 141302345474265)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 170428463464470) (lf 14228324376) (lf 170428463464470) (lf 170428463464470)) (lf 62127843434573) (lf 66528037642341)) (node (node (lf 8265006124671490523280) (lf 3162439) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139101174472885) (lf 17047388286) (lf 139101174472885) (lf 139101174472885)) (lf 16711885015) (lf 1957999)))) (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3490135) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 138553498501216) (lf 69823216705583) (lf 69823216705583)) (lf 52232909840411)) (node (node (lf 1433745) (lf 17249018089) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 3441023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1459221259950268420) (lf 123710025195735)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 15435874311) (lf 62126769446953) (lf 62126769446953)) (lf 6241755211) (lf 59930430972003)) (node (node (lf 1302559) (lf 3408169) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 136350717116456) (lf 33539064487963) (lf 33539064487963)) (lf 12470404365078690807826) (lf 15638241449))) (node (node (node (lf 172037) (lf 62129722695729) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3391845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196232862) (lf 139654889193596) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1810525)) (node (node (lf 1450129) (lf 141304224653533) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 12080685108) (lf 4094009387) (lf 4094009387)) (lf 15503777987) (lf 9371954918371161194702)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 12482723857) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3522869) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 14228602938) (lf 1548349) (lf 1548349)) (lf 52232641470487) (lf 1941613))) (node (node (node (lf 1122313) (lf 132507057856721) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 3285391) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691323553) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 140754603065534) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 15436128358) (lf 15906218149) (lf 15906218149)) (lf 14564253833) (lf 12986944728738600517712)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387137825643986964) (lf 16107044881) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14027448519) (lf 130857454854310)) (node (node (lf 87046201075363972919820304) (lf 3309887) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 95509714830349899919622172) (lf 131954281152576) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 66526963769431) (lf 139104396091621))) (node (node (node (lf 1679505) (lf 2040037) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 3449251) (lf 128104447402149) (lf 128104447402149)) (lf 9445602263833815416992) (lf 53332690034767)) (node (node (lf 1677910035) (lf 141304224751841) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 12080021511) (lf 12819243183) (lf 12819243183)) (lf 1044953874766004360) (lf 9445746397716005191888)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703129) (lf 125354526933016) (lf 106115288703129) (lf 106115288703129)) (lf 12396716465226540220432) (lf 13282160193960349040680)) (node (node (lf 3422855203) (lf 3162443) (lf 3422855203) (lf 3422855203)) (node (lf 9298023808194401697964) (lf 126458199326806) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123709622493337) (lf 7584210991)))) (node (node (node (node (lf 1204357) (lf 140203773452463) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3440987) (lf 95119098552483) (lf 95119098552483)) (node (lf 96114251527134608856825886) (lf 136354743648356) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 12765561280206010400794)) (node (node (lf 1695879) (lf 141303956054201) (lf 1695879) (lf 1695879)) (node (lf 3959775267) (lf 1105925) (lf 3959775267) (lf 3959775267)) (lf 125907840311491) (lf 123710025162959)) (node (node (lf 48930482233365) (lf 3260675) (lf 48930482233365) (lf 48930482233365)) (node (lf 91882494649641645356941328) (lf 16643981319) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7315529805) (lf 59930162274341)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455803985946) (lf 105565196386356) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14564368581) (lf 16712016041))) (node (node (node (lf 1220741) (lf 13577312605488510795824) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 3359079) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 68725718605901)) (node (node (lf 1812111379) (lf 2089087) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 12885991488) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 7969714099905612644488) (lf 3244301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 1736721) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 61029808365607)) (node (node (lf 14966841503) (lf 3473719) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504349) (lf 125356808634426) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656897046) (lf 8389501029))) (node (node (node (lf 237585) (lf 132506789224625) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 3457393) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171361) (lf 139103322218709)) (node (node (lf 86321931657363) (lf 140203706269886) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 16644087928) (lf 3288719403) (lf 3288719403)) (lf 14027366537) (lf 12986944727638820388896)) (node (node (lf 102815008776339) (lf 3211543) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058197) (lf 16912449553) (lf 12685058197) (lf 12685058197)) (lf 14966972619) (lf 130857387475110)) (node (node (lf 106113677893785) (lf 3440961) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 14363033686) (lf 139101174472891) (lf 139101174472891)) (lf 1549291054346977304) (lf 139104396091565))) (node (node (node (lf 1417373) (lf 2072789) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (lf 5570601027) (lf 69825498701911)) (node (node (lf 2080563219) (lf 141304224555201) (lf 2080563219) (lf 2080563219)) (node (lf 16040452267) (lf 12885426183) (lf 16040452267) (lf 16040452267)) (lf 6107553867) (lf 9445746397715736690848)) (node (node (lf 6241361941) (lf 3391779) (lf 6241361941) (lf 6241361941)) (node (lf 106115288604825) (lf 138548666662936) (lf 106115288604825) (lf 106115288604825)) (lf 16174948559) (lf 128108608659625)) (node (node (lf 6644097059) (lf 3342667) (lf 6644097059) (lf 6644097059)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (lf 15101272217) (lf 69826572574799)))) (node (node (node (node (lf 1335431) (lf 1144046262788145326) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200686117039) (lf 136354877866086) (lf 140200686117039) (lf 140200686117039)) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 208915598770268) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 1187845) (lf 102815948431523) (lf 102815948431523)) (lf 8412670172895966150788) (lf 140202833862815)) (node (node (lf 10330573015638421438472) (lf 3350935) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106114751783081) (lf 17046683655) (lf 106114751783081) (lf 106114751783081)) (lf 14027432139) (lf 13134568224772871192612)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 103916399583387) (lf 123157382692916) (lf 103916399583387) (lf 103916399583387)) (lf 14832803989) (lf 7315677227))) (node (node (node (lf 73735) (lf 141303419363565) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 3178857) (lf 6912532515) (lf 6912532515)) (lf 1441187619047604256) (lf 12839366271999406604316)) (node (node (lf 3422740499) (lf 210015244501054) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 14362386518) (lf 11879686315) (lf 11879686315)) (lf 14027382981) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3162383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 417827) (lf 14630469649) (lf 417827) (lf 417827)) (lf 5302214727) (lf 13208364209916567371814)) (node (node (lf 53328528793625) (lf 3391803) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977645) (lf 138550948364346) (lf 35738221977645) (lf 35738221977645)) (lf 122610110881991) (lf 8389500973))) (node (node (node (lf 368645) (lf 9445818464107209818288) (lf 368645) (lf 368645)) (node (lf 10920688686960707141640) (lf 3424627) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197728417) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 141304359002305) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 17046741118) (lf 3154468903) (lf 3154468903)) (lf 14564335753) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3408153) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228276247) (lf 92369177608216) (lf 4228276247) (lf 4228276247)) (lf 16040845519) (lf 57731273498665)) (node (node (lf 7084274890716363292816) (lf 3195205) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021037) (lf 15436775526) (lf 139100906021037) (lf 139100906021037)) (lf 119311441764505) (lf 1135039063399366828))) (node (node (node (lf 253969) (lf 1745077) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 3416479) (lf 128105521225897) (lf 128105521225897)) (lf 6644359235) (lf 52232909938767)) (node (node (lf 87421443301523) (lf 141303419248833) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 14362001415) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 12684861595) (lf 3227941) (lf 12684861595) (lf 12684861595)) (node (lf 864792845361676440) (lf 105564391079976) (lf 864792845361676440) (lf 864792845361676440)) (lf 132506252353741) (lf 16712016103)) (node (node (lf 11476983971) (lf 3293521) (lf 11476983971) (lf 11476983971)) (node (lf 4362592303) (lf 131956025983066) (lf 4362592303) (lf 4362592303)) (lf 1794139) (lf 7449927727))))) (node (node (node (node (node (lf 548869) (lf 110621361578709332299202606) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 3359063) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341807) (lf 126458870415456) (lf 4228341807) (lf 4228341807)) (lf 51133398212635)) (node (node (lf 647215) (lf 25233924184) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 3359103) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 69825364418639)) (node (node (lf 963853893275631750) (lf 9482770504547611443392) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737416605737) (lf 15033491552) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 811075)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 125355600674856) (lf 1531963) (lf 1531963)) (lf 5839151123) (lf 132506789388457))) (node (node (node (lf 873787397950718084) (lf 62129856946225) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 3490145) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019871287689390) (lf 139654083887216) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 999920078253801626)) (node (node (lf 663569) (lf 1711436585126035516) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 11274616837) (lf 1417261) (lf 1417261)) (lf 12027736546106338197510) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3547567) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607917) (lf 11275477032) (lf 132504104607917) (lf 132504104607917)) (lf 14832771277) (lf 128108474179749)) (node (node (lf 12819112095) (lf 3391797) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 138550545711156) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775721031) (lf 1630363545496010794))) (node (node (node (lf 1237127) (lf 141303419363537) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 3457387) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 10403111059) (lf 141304358756543) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 15301640197) (lf 12685025453) (lf 12685025453)) (lf 15638077639) (lf 53332555800657)) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 15302008932) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 131407277777063)) (node (node (lf 53330676293657) (lf 3162431) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 123158187999296) (lf 68723570810925) (lf 68723570810925)) (lf 999917878962077846) (lf 68727060930605))) (node (node (node (lf 9887797121271134814212) (lf 679987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 3375481) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 9298167940976408625308)) (node (node (lf 7822230220957683957892) (lf 141304358904001) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 10201653272) (lf 7449600047) (lf 7449600047)) (lf 1044949476048404616) (lf 123709890896033)) (node (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (node (lf 170427658059798) (lf 117657945423896) (lf 170427658059798) (lf 170427658059798)) (lf 62128917192783) (lf 62129454227497)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (node (lf 139101174472877) (lf 119861129461846) (lf 139101174472877) (lf 139101174472877)) (lf 14564384921) (lf 7584211047)))) (node (node (node (node (lf 548883) (lf 140203907735759) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3178841) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 139653010145376) (lf 69823216705567) (lf 69823216705567)) (lf 12765570287955625001034)) (node (node (lf 1695889) (lf 17249018073) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 3473791) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 123710025195727)) (node (node (lf 18143619768341) (lf 3195139) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 15436144742) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497035) (lf 57731139264549)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 138549740404776) (lf 34638576050203) (lf 34638576050203)) (lf 121510599237829) (lf 16712081641))) (node (node (node (lf 303109) (lf 62129722499121) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 3424613) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 53332555817037)) (node (node (lf 1712273) (lf 16980484285) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 12482723845) (lf 7315234859) (lf 7315234859)) (lf 14430101703) (lf 8265145767599913156766)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 12483436602) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906611405) (lf 1892455)) (node (node (lf 14966579355) (lf 3359031) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026805) (lf 117660227125306) (lf 35738222026805) (lf 35738222026805)) (lf 47834326425623) (lf 7584194661))) (node (node (node (lf 9740061023700435124228) (lf 132507057660081) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583082487942) (lf 3375473) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744817) (lf 139103053766861)) (node (node (lf 29139004465171) (lf 140754602934462) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 16107044869) (lf 15906349229) (lf 15906349229)) (lf 15637995657) (lf 12986944728738600517664)) (node (node (lf 120407194837147) (lf 3195157) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136010772) (lf 16107315312) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 3350935) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 136352327729216) (lf 106115557187765) (lf 106115557187765)) (lf 53332287348761) (lf 132507057823949))) (node (node (node (lf 1286277) (lf 2040021) (lf 1286277) (lf 1286277)) (node (lf 101716705222823) (lf 3473785) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 69825498701915)) (node (node (lf 2080579607) (lf 141304224751809) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 12080701492) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 8302034753247350751392)) (node (node (lf 4093911069) (lf 3244321) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184565) (lf 126454038577176) (lf 136902151184565) (lf 136902151184565)) (lf 12396716473473078755344) (lf 132506789404901)) (node (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401697948) (lf 131955757547606) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16711885013) (lf 69826572574823)))) (node (node (node (node (lf 1335429) (lf 1144046262788341966) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3490139) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691405487) (lf 138553766936676) (lf 106115691405487) (lf 106115691405487)) (lf 12765570287405265141786)) (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 1089543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295867589) (lf 140202833862871)) (node (node (lf 10330573015638421454868) (lf 3293443) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 97318524526761) (lf 16644104312) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 13134568226422340206660)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 11584825526706189451290) (lf 14228553780) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14564368533) (lf 9150666052579048063144))) (node (node (node (lf 1351813) (lf 13577312605488242360368) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 3408231) (lf 3154452519) (lf 3154452519)) (lf 11806208975238779502624) (lf 68725718605853)) (node (node (lf 3422724115) (lf 69826438225983) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 1736709) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 7969822190145161576596) (lf 3260685) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 1736849) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 56631493189671)) (node (node (lf 8191210140627843104918) (lf 3506487) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 126456320278586) (lf 68723570860085) (lf 68723570860085)) (lf 12617969311018801217558) (lf 7315693645))) (node (node (node (lf 368657) (lf 9445818464107210014928) (lf 368657) (lf 368657)) (node (lf 57727112241189) (lf 3482023) (lf 57727112241189) (lf 57727112241189)) (lf 141300197728441) (lf 123709890928797)) (node (node (lf 99516071190675) (lf 141304359002361) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 15638143173) (lf 123710025212113)) (node (node (lf 120407194820755) (lf 3227927) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148056213) (lf 16912621692) (lf 12148056213) (lf 12148056213)) (lf 16040714443) (lf 1908841)) (node (node (lf 123705863938201) (lf 3522881) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665325) (lf 14631469146) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509781) (lf 139104127590605))) (node (node (node (lf 1679517) (lf 2072757) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 5838659603) (lf 141303956250849) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 12886007872) (lf 12819226791) (lf 12819226791)) (lf 6107521091) (lf 9445746396616225063072)) (node (node (lf 6241624093) (lf 3522851) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184553) (lf 139648178307096) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353743) (lf 136905372803303)) (node (node (lf 87650737709102135901454371) (lf 3457359) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362592315) (lf 123159932829786) (lf 4362592315) (lf 4362592315)) (lf 136904298930329) (lf 69826572574767)))) (node (node (node (node (lf 1597575) (lf 1144045712428351662) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 3342687) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117023) (lf 138553901154406) (lf 140200686117023) (lf 140200686117023)) (lf 122610245001371)) (node (node (lf 1187857) (lf 208915598770236) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 1089553) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 17046757502) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 13134568226422339960868)) (node (node (lf 6375596055) (lf 3244337) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 125356405981236) (lf 105015911211163) (lf 105015911211163)) (lf 14295802005) (lf 7449894987))) (node (node (node (lf 188423) (lf 132507192107217) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 3211625) (lf 6912598055) (lf 6912598055)) (lf 1441187618913386528) (lf 12839492374438441746460)) (node (node (lf 5570224147) (lf 1720444884026638398) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 14630469637) (lf 11611234469) (lf 11611234469)) (lf 14564253893) (lf 53332690051105)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 14630920282) (lf 417811) (lf 417811)) (lf 6375989323) (lf 13208337187768711561254)) (node (node (lf 53330676293663) (lf 3440955) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 139650460008506) (lf 35738221977629) (lf 35738221977629)) (lf 122609976533143) (lf 68727060930661))) (node (node (node (lf 630789) (lf 9445818464106941382832) (lf 630789) (lf 630789)) (node (lf 10920940892388331929636) (lf 3473779) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115288670369) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 141304358969585) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 1187847) (lf 4228243499) (lf 4228243499)) (lf 15638077577) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3424537) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3422871575) (lf 98966247473176) (lf 3422871575) (lf 3422871575)) (lf 8781650092566125297862) (lf 66528037642343)) (node (node (lf 8264866511433774596240) (lf 3227973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021021) (lf 16107864176) (lf 139100906021021) (lf 139100906021021)) (lf 15101272279) (lf 1080994217999302828))) (node (node (node (lf 385041) (lf 1135043460841767092) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 3441021) (lf 128104984289417) (lf 128104984289417)) (lf 5570650179) (lf 69825364451415)) (node (node (lf 118207768879251) (lf 9482770506747171700960) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 14362402902) (lf 1450033) (lf 1450033)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 14832345243) (lf 3309861) (lf 14832345243) (lf 14832345243)) (node (lf 1116998273120764072) (lf 14228455464) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16175079633) (lf 136904835915945)) (node (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (node (lf 4362592287) (lf 136354072559706) (lf 4362592287) (lf 4362592287)) (lf 52233044189267) (lf 8523735119))))) (node (node (node (node (node (lf 286727) (lf 140203907735783) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 3408215) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 131956428636256) (lf 4228341791) (lf 4228341791)) (lf 52232909905995)) (node (node (lf 9961593105864873607174) (lf 206716307046488) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 3383707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 69825364418591)) (node (node (lf 963857191877664902) (lf 9482761497348356702400) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62125695672361) (lf 15301640199) (lf 62125695672361) (lf 62125695672361)) (lf 5436448843) (lf 811043)) (node (node (lf 14832345237) (lf 3309863) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399019) (lf 126455112319016) (lf 34638710399019) (lf 34638710399019)) (lf 6107586627) (lf 16712016101))) (node (node (node (lf 1089541) (lf 62129856913457) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 3514795) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019871287689374) (lf 138555109113976) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 120960977551514)) (node (node (lf 1187977) (lf 17249050861) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 11275378728) (lf 3288703019) (lf 3288703019)) (lf 13893165251) (lf 140202699579599)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 12080021521) (lf 132504104607913) (lf 132504104607913)) (lf 15906513101) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3424565) (lf 14966595743) (lf 14966595743)) (node (lf 103366643761306) (lf 139650057355316) (lf 103366643761306) (lf 103366643761306)) (lf 52232775720983) (lf 1630362445313294378))) (node (node (node (lf 1368199) (lf 132507191877809) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 3539307) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389089) (lf 121510733455565)) (node (node (lf 84672462880915) (lf 140203773386943) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 15301910628) (lf 15906250925) (lf 15906250925)) (lf 14027382921) (lf 53332555800609)) (node (node (lf 50031738707987) (lf 3358995) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387141674136125476) (lf 15435874321) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 100949364644900102929465414) (lf 131407143297191)) (node (node (lf 87045020344130017658339344) (lf 3211583) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570810909) (lf 125357211287616) (lf 68723570810909) (lf 68723570810909)) (lf 122060220711062) (lf 68726792429645))) (node (node (node (lf 1286289) (lf 203416228479026) (lf 1286289) (lf 1286289)) (node (lf 101716168335525) (lf 3408249) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 7822230220957885309060) (lf 141304358772929) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 11274616839) (lf 11879702699) (lf 11879702699)) (lf 1044953874094915720) (lf 141302345441441)) (node (node (lf 4093878299) (lf 3277083) (lf 4093878299) (lf 4093878299)) (node (lf 170428463366166) (lf 119856968712216) (lf 170428463366166) (lf 170428463366166)) (lf 62128917192781) (lf 66527500738601)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472861) (lf 123159664394326) (lf 139101174472861) (lf 139101174472861)) (lf 136903762043033) (lf 8523751535)))) (node (node (node (node (lf 548899) (lf 140203907735727) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3359067) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 126459138850916) (lf 8523341871) (lf 8523341871)) (lf 12765570287955625000986)) (node (node (lf 1302663) (lf 17249018041) (lf 1302663) (lf 1302663)) (node (lf 3959791659) (lf 3539327) (lf 3959791659) (lf 3959791659)) (lf 14295802051) (lf 140202833862875)) (node (node (lf 48929945346069) (lf 3219847) (lf 48929945346069) (lf 48929945346069)) (node (lf 91882494582086001678942224) (lf 16107044871) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436448837) (lf 59930162520101)) (node (node (lf 2214846487) (lf 3522857) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051498) (lf 139649252048936) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14832836821) (lf 136905372803241))) (node (node (node (lf 565253) (lf 13577312605488510992464) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3457381) (lf 1368103) (lf 1368103)) (lf 35738356260913) (lf 68725987057755)) (node (node (lf 1204243) (lf 16980353213) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 12483338298) (lf 3288703013) (lf 3288703013)) (lf 15503843527) (lf 9371954918371161194654)) (node (node (lf 101715631349897) (lf 3178765) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497287824) (lf 12885426193) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8707854109071898132676) (lf 61029942616163)) (node (node (lf 12819095703) (lf 3408183) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311931) (lf 119859250413626) (lf 68723839311931) (lf 68723839311931)) (lf 52232641372183) (lf 8389533805))) (node (node (node (lf 11342651529) (lf 141303419314385) (lf 11342651529) (lf 11342651529)) (node (lf 1035923583015338118) (lf 3408241) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744801) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 1153061708313116862) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 16107217008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564335813) (lf 12986944728738600452128)) (node (node (lf 120407060603027) (lf 3227925) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 16643981329) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 127558852591782)) (node (node (lf 123705863954585) (lf 3375425) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 138551351017536) (lf 106115557187757) (lf 106115557187757)) (lf 66526426882073) (lf 132507057823917))) (node (node (node (lf 1417349) (lf 2039989) (lf 1417349) (lf 1417349)) (node (lf 97318121824393) (lf 3506553) (lf 97318121824393) (lf 97318121824393)) (lf 4765294659) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 141304224686305) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 12482723847) (lf 11745452199) (lf 11745452199)) (lf 50032947060803) (lf 9445746397716005191840)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 101716973658265) (lf 131951596797976) (lf 101716973658265) (lf 101716973658265)) (lf 14027448525) (lf 136904835916005)) (node (node (lf 2886000675) (lf 3244363) (lf 2886000675) (lf 2886000675)) (node (lf 9298010295745849426076) (lf 136353804124246) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564368537) (lf 62129856897103)))) (node (node (node (node (lf 1597573) (lf 1144046262788341934) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3277149) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691405471) (lf 139653278580836) (lf 106115691405471) (lf 106115691405471)) (lf 122610379350219)) (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 1106053) (lf 96218878664867) (lf 96218878664867)) (lf 15369609413) (lf 123710025162911)) (node (node (lf 10330573011789929414664) (lf 3318163) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106114751783085) (lf 16912449543) (lf 106114751783085) (lf 106114751783085)) (lf 7315497029) (lf 13134568226422340206628)) (node (node (lf 4228112411) (lf 3326251) (lf 4228112411) (lf 4228112411)) (node (lf 11584834533905444192282) (lf 117659824472116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14832804037) (lf 7449976875))) (node (node (node (lf 1613957) (lf 13577312604388730732592) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 3424615) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047702576) (lf 68725987057741)) (node (node (lf 5570207763) (lf 210015244632158) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 1736837) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3293453) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 14362001425) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 61029808136231)) (node (node (lf 1318945) (lf 3522871) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 131953878499386) (lf 68723570860077) (lf 68723570860077)) (lf 12617996333166656798742) (lf 7315693613))) (node (node (node (lf 630801) (lf 9445818464107210014896) (lf 630801) (lf 630801)) (node (lf 57727649128487) (lf 3359091) (lf 57727649128487) (lf 57727649128487)) (lf 106115557105825) (lf 139103322218701)) (node (node (lf 117108257235091) (lf 141304359002353) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 15637979273) (lf 141302345490653)) (node (node (lf 120409073901723) (lf 3277079) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 17046683665) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 62129454243941)) (node (node (lf 123708011454621) (lf 3547567) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665309) (lf 15034122336) (lf 103916399665309) (lf 103916399665309)) (lf 14564384981) (lf 139104127590573))) (node (node (node (lf 1679533) (lf 1876181) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 3375485) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 5838725143) (lf 141303956250817) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 1736711) (lf 16040452263) (lf 16040452263)) (lf 12175256455500821782594) (lf 6913040483)) (node (node (lf 10805813403) (lf 3178789) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184537) (lf 98967321215016) (lf 136902151184537) (lf 136902151184537)) (lf 15101206733) (lf 16175145191)) (node (node (lf 11208532131) (lf 3178833) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244511) (lf 125358956118106) (lf 35738356244511) (lf 35738356244511)) (lf 16711884953) (lf 8523735143)))) (node (node (node (node (lf 1335443) (lf 1974385) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 3375457) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866543) (lf 139653412798566) (lf 140200551866543) (lf 140200551866543)) (lf 122060556427466)) (node (node (lf 139273) (lf 208915598639164) (lf 139273) (lf 139273)) (node (lf 95669055742114) (lf 1187973) (lf 95669055742114) (lf 95669055742114)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 10200743953) (lf 132504104607919) (lf 132504104607919)) (lf 14832738507) (lf 15906709733)) (node (node (lf 6375858207) (lf 3260721) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 126455917625396) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740) (lf 7449894955))) (node (node (node (lf 319495) (lf 132507192107185) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3359083) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421881) (lf 123709890978005)) (node (node (lf 82814444134824463330082835) (lf 1720444884026638398) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 14630821978) (lf 12684992683) (lf 12684992683)) (lf 15637995717) (lf 53332690018385)) (node (node (lf 32437673631771) (lf 3244303) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 15033171985) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 13208364209916567142438)) (node (node (lf 35736342732825) (lf 3522875) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311925) (lf 14228652096) (lf 68723839311925) (lf 68723839311925)) (lf 122060287959238) (lf 62129722662989))) (node (node (node (lf 368669) (lf 9445818463007429755056) (lf 368669) (lf 368669)) (node (lf 10920940888539839889416) (lf 3506547) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 141300197630113) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 141304358969569) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1105937) (lf 7449468971) (lf 7449468971)) (lf 15638143113) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3490073) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228177943) (lf 102264782405656) (lf 4228177943) (lf 4228177943)) (lf 1712209) (lf 62129454243881)) (node (node (lf 8265006124671624773776) (lf 3293509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138605) (lf 16644735096) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930391) (lf 1135039063399170220))) (node (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 128105521160329) (lf 3473789) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 118208171548823) (lf 9482770506747171700928) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 14630469639) (lf 35737416622121) (lf 35737416622121)) (lf 113263389532354) (lf 843875)) (node (node (lf 10805813397) (lf 3326245) (lf 10805813397) (lf 10805813397)) (node (lf 1116998273120764056) (lf 117659019165736) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 8855446076609906966672) (lf 15638257833)) (node (node (lf 1351717) (lf 3227987) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 138553095848026) (lf 8523358271) (lf 8523358271)) (lf 52233044189259) (lf 8523735087))))))
set_option maxRecDepth 524288 in
private def p2457642 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x258c0a5866d158223ac4778ad1159a209c4444d9991aa365e4428ad09b2b1ef43ab8cbc9b2719cc6c8c7f7116d363e4428d17117536362d88543116d362e3f988b69b13299433e8d87924e2a1445d4d85864e11a21c4c0f10711096e12d8aa49b070f641d14d8184be2a926bfc6ff1afb29b4643873a9af70ebc44f4d79924226326bbc86713462a1c52b4d6b900e215a3ebc7d700f10e2669b83889a9312a42e14d1f91ee22dc3f98acc99c72aa41a589a3198f249c54288b693131e4c69c43899a922ae466381111af22b2468f8ad107e606dc0ca813d01d22a6c549835b07122a944c48ce3124e1d543b48a85159a12c43a487e310162024403809b15b206d4699c667116d0e26568802d00560e246994d67900e232a1c4cad115620fcc0db813d06d2359c6bb83f3027a35d455e838906d235b423283e31ad5347e0ca80e91a3d35e60888cc715a233e455280e9032a347c1ad8ad1005a00ac6998ab115a20fcc09e83691ace35e46bbcad9081235da6bcc3f3027a35d455e8d7307130e246bbcc5b155935d634f86230c52171c241851f0aa213fa6b9c369036e35b42348465064e0f8c5668ad50eba18bc444889f1ae3299c6b7ca7b14f135b646d8d6b910a2b545338d698c5e247453c889e9acf2ac41f981b7027a2a6c5498059153200045488ac1039625a4485893b12c20524204840515b2021c34a88e70a6206d4234831b0135347e0db81c5158204f402c8a9900022a441ff83f507f62b6455681491a3e258c2988c4a9a9335245688cc71abd349e4008d269acb12c42e24d5f9abe358e4378aa89ac3199c45d4d5f805a00ac198834b06c2357663089a29ab7106462d4d59923a28d26a4ccc7022235226abc66d117535560e28ac1117617546a9c6670b8135462ee8d4f8afa1bca6a6c5d50d2a170267cc76119c700b40148ce304bd338667c898c931300b4014898904be1d846708ac89a971a842e34d499a920cc45548d0f90f62ad2683cd0f0eb2341a691ca65124e2a1455a85d50b82199c34a8d229a930d8467accf51359351e193846a9a8b1a9c354809a9a871f8c3a54d419a5e0d1a663c0f1198d34fe4938a85117134f631f86229a4f200c0434ce5924a26aa663ccc715723394088835d06be349c69dcd3715a134e62f188949a6f21b455a4d358d3e2332693c755154a08bc6938cdb1591349e3aa822f005a00ac398875d0eb22b345628d2715620c9c68e8d33955234c61a58d2f934a2474696ca67110934ae1f280789a532a6c54980270bba15f447d885d0de61bd442f86930d2e1f343e7809b00f20be40c484669a4f06dc0e28ac10bba15f469486f30d2a349a694c8e31a4f221468c8ad89a4722ec56c4d1394f626941a54cc7957208bc08880e906ba344c5688d23198d34961df8cb69a4700bc016802b10d621bc5628aa90dee0d2c38c89a9945e26a2690ca65124e2a1466a4d1f95362a4c34a8c93075206d446982f3013534761b482210505346e3f688891a3322e468bca651a2b2a1c5424d13957200b40158ce11592221c533891d134a0d2c5548d119a1a343e43c8ac49a1b1bdc6834d0b8f7a2b12684ccbf14c9341e017802d1a0b1c64681cc8d110d34065348a6b14a133fe34f85c699fb18bc44f4cfb8dee1c6267cca5514d933de5428cf5924e2994442498594c62612679c34b155133960788ce499e30e3c677c927137133b61998ceb805a00ac1a54ce989623342671c98d1242338a673c49909d5339607482391592338455c4ce394da221a670c4b119a22ad266fca0919bb29ac5454cdb89621d3a66cca6313cd335e37f886699ab1fdc45c467b8b0219ec25085b099a7127439c4cd18bae170a667c7710e9d3336403885c9997239c2ee86950de5332664589a4998f2b24662c4b10ef61d3a661c333076a0d1a660c33104720d2c39e89a3197f2a1c5194cbd8dee1c5a65dc7c30f8a019265cc5d90b8132de1988a851516249c48f89a3139e26c41a48439021a0d8a65ac2d3052932ce4f58a7313b1327e2ac8c9e9963204c2ac809a995f1be43d687a2995b090c3be874e9957202404d4ca98df21ecc3d04ca78df21ecc62a87a1194b29dc651ca87147d32862aa8c9f85f2026a64ec8dd1191326e0a8815902ae326c012829b053a01e427c809a993705440ab84fb09fa01e414c809a99331be43d44c97845e07f264ac7e51809324e210841f013532464068c8f91ae2322646ca2b191729ec5334c8981ee03d46424c8794aa28e2642c23b047a313662680109907108435488d2990303241a54c7f82b2188a517c921145d31f6078836298f708e41b04c798ab6187a63bc5c90b7e30ba63ac6a50d46026a639c64d00f131c649e8c6f80ca31b6487893098d71f9439d4c6992120042633c01100ca2424539892e98cb0d84631ca6518c32a1c4d64c5f927629cc4fb4c5d923627f262dc3cd0745316620488b898af1ef462ac3bf1139314e25885be98a3129c627c4fd09093136043890d14ea24f2625c90f189324f40434c478192031a622c89b1887247c53e4c4194ae2a1c5324c3f89d2139c291857e987b1d744414c3b8ec6220a61cc75d110130de5cf875d174130d65ed875d17b930ce6198c1318361d5c6104c339866303c3ae8c1098671d643b18c1898632fa42e58c02985f2f7c5e985cb17ad30b60ad801300f1) (ReplayFast.packedGroup 6 0x360c24e85570962199c34586971332268456488bb157a026c4858917150a2a34168893b13f6249c490808714ca27d44008c3d0ada13cc2a3498f924a263a6ebc7591a4334844414dd5900222da6e9cd15145137461a68dcf9b52227a000c0f1000133ee017802d19f537363e8885e9b971f3442f4d9d8fa236726d4cc43134d369e3f68d818dee1ce2693c6f70e79344e37f873a99e71bdc3f687570e75338e33988ba92c736644c5495b902223223a0c4b10e91181617a809a8713247c511435d8fe61fd4043400195720e240ca80e9005600a43028ab106ba0d7c1ad874112b62b440008dca921f19dc36880d98a7222da000c3f3027a016454c8001152217446a28ab515822b642078409155a05244b1890f127a021c29885c915362a4c016802b19a2170425884a90cce1a5c564809b1002338c5498027079a0e7c14e802501b2031a4adc02b0052344c08d895b123a26946794d13956200b4015886f1552349c689898a938327041e54d278b9200b40148d27112a21ac1ba85c3158a2a94258825f0eb62b22693c02d00521d543c98d808e8300ac014874115a2349c6e54d9792be248c53788849a4f016454c8001152217242e88d45156a2b0456c88fb081e1024566814912c6243c49e80870fe6331268fca7b1349331666885c10962199c5648db7116d1d0609e80591532000454888f911da238447b8ac115aa2b64566840f081205244b1890f127a021c33b87f30aca347c5428a8d124e248450f89f50d9e18ac3178ab5157a334424e862709da151a1aec38901d200ac0148d270e820d74662811b12b6257c48e8923134a29bc6798d969ac71a2c2e04cf3805a00ac4378cf2998b358c2e48cc515a2174455a8ac1045e2a6c5498cd10b82155c25886670d2e2b2404d8239154a0c6c45d8a85124e268c532802d0056220c1a587550eb22aa468e8ac4998b17241178da9198a225456483751b4d357e2e48d748e830e2409e80e90e82357a6ccca7b1455357e01580290236256449389ad06c20cc419c8aa9155a36646ad8ad88e8306540748d5f15a21d046a28ad89b3b1f4c03c4d2787120654074802b00523674693811b12b2257c4938923150a29bc6e68ac11b9e2b644708d969b9f016454c8001152222ec45c86770cda0b8c6cf4dcd91f2365a693cd27156a172466885c10962199c56488bb150a249c532886d15a2174456088fb187a2b326cec38901d200ac0148d9d1b322b644708ad11b97221408d8dc994de3686513895e9b3300ac014811b12b2257c4938923150a29bc6cc4d9d832a03a43a08d2795b223846a28ad08e8317243a04cdd987a1fb468c496199ba22e23a0c059000217042e18667093a12c445d8ac91516247c4d88a3706c2218c19c87411b3a05223a0ca991522349c3a0460595720e240ca80e90c0a36844b083ff1ac5371e17983a892c32ae44b08d6395b2358c55a4dbf8fda22e26d6c6951199358e6a2886d15a125862e480590002358c56885d11b5a2ad45608ad51b7e05244b0890b1332360e54d8a9300b62a6466885c10aae12c43338697159222ec04d8a8505a2249c4e78a650876220c61e8761061d358e2e48d831516247c4d883610662358a6e2c4b11591370e3fb87409b8321ec5544dbf86720ebc1b084391b4b26b454389ce9b432ae43028389032a03a41af8da11b4a34ea6deccb7117536a61178cc51b5136962e48d451b4a2ad26ddcc3d1b73247c5344da595b233442e08da50962199c56488bb1b6f345c61e4db591721cc44414db3933236c653989609b4b2b64216805b00b22a640008cd10b8212c433381b3159222ec2138239047a2a141c289270292273c4b0843b121626641874da18b9204f46d28ad91b5a36826d7ca6914d6274a6d6c87315693696016802b1a8a2b444348ad51b4a10e44e8891d134a0d346b14da995921e4c6d3c2391549368656a8da7139e249c5428d839aa622ea6a2c5d119732ad46a68ac08c0b0e24074802b0052046c4ac895f124e248c4d68a8514de18141f98d45110a2b4465c8ad91176199c6c14cb987e60d8454d8a93067232e26cdc1b3085135d625885c299732ab455a8c930d4e32e26a2c95d123e274c4ac8927150a06546d08ad507e62a6c549805915320004548843908760ebc16a8aad0292258c487893d010e14c46498da315b118164af892314de257448f8a2313a6256c48e89a512b2249c5428a3f135a065409e80e91b52181456a8d751b36257448f89d315362a4c6d2843907ea2ab446588cd07520bcc6a24dab8d4e026a6bac0e91aea366e56c83ff1b3322ec442866715a2360e65c8ab49aeb065409e80e900b22a640008a911b4a10e41fd83f50292258c487893d010e221456888dd11be2b3456085651aea1b443358abc8c0b04f46cc860515b20ffc1b0833106722aa46c18aac8c0b04f454d8a93005a00ac30288cb119a0fd435486a7155a026c17983a507560f641a68aa89b33366456c83ff117210ec16c8d9a9b530d7c6d08ad512ba247c4e98da7827a10e46d2c3ab075e0e8c5564da38ffa22e26d0c95f124629bc442886915a1367e043814b1b3b24f4416ca7512c5181654d8a93119623343f186670d2a1aa4353869f1582026c55e8813101e2b2456686ff08761b44366882d0c0a1e826cdc0591532000454888bb11721514043893d121e)) (q (ReplayFast.packedGroup 6 0x217a701c1a3035e119a639c64f18e538062aa854910b937fe4518a77124e28fc52b87a10c0e219a6fec41b11a3203c4684dfb901a37e62b9885c9bd30dcc0ec81389bc717cc3794d0f895e1d22088c5db0b8503666878aa901b22a9455a81111bc634ea6f3c80b195537763bb874a9b2f29b44414d11935634444414d07805a00ac2b640d981b2365c5548d07157234ec0008aa1005a00ac198834b134a24745338df915822ad42f988830eaa0004550804f1a76377427484e70afa12646f44ddd9a760004550804f1bce2b243aa8a9b152612bc6fd81cf013637742be880b063a21726fdcd3b00022a84027875501d204cc6fd857d1bb937ee37a859909d5379e3ae8de70afa2b326fcc5cb023537de1ff8d209beb0bdc1444d079a0e2ad26f9c85f05da2152683c02d1b2e2aa469d802b06620d2c4d2891d14ce03a46748ac9110634ec3ac8d069b2f00045508d9700022a84074804f06de04dc06f8ab49be3299c4404c8b991628aa6f7ca67110537b610a8deb84820a1a6f4cacd0ec62b126f2ca8b1bc336e444040d99a76343c55480d90235377e25786e990121d2206ccd0f155234ec0008aa101d22a6c54980270b92036455c85cb0b4e2ad45608de5009e378409c813702fe073c37480d71bbe2b243bf84eb09d211fc24a84af004a01e404d8243062a0a226efcd3b005a00ac6ef8de78eaa1d6427584991589379669d8ab51a1e2aa455281111bc71d9c6834de19a760004550802d00560dcc55883310696268c4d28927123a2a145338d2311062b644718ddd959a1d8c683c8771589036606c8ab4822334ec0888c8b9916220a088c02d0056377206cc5c91a1e2aa40008aa101d2170406c8aa51a0e04443708d31809e04e2088cd0f155203a42e485c30b82155c06c8aa51a0e34ec0008aa115362a4c01384a9009e04e409b817f034e035c0ef809b004a113c22f824105120a043c881f9159a0bec08888c115b1341e07485c90b82199c6878aa900022a84016802b06e62ac4198834b1346249c5428d2315b235345608d311a0d036669d80e9005a00ac06c8ddf9106299c48e8ddd934a15b2698c6671a760004550802d00560dcc55883310696268c4d28927123a2a145338d23187a2b64566869f11ae2af456a83bf0c5e34c26edc22f0ea537662048ce29ba31ecc5624dc1809e04da6cbc5ef156935ce1ff88b89adb08bc3a54d5594521fb44938a85117d351e44d8d459a2a29da69bc6731a4534c6016802b1ba1348e1ff88ba997329ac5044a9984420a1a4dcca871409263665f8a289247248c564400181e20002491ccfb1589245e4a08a4b13910d761d7825b8f5e227202ec3f319a900060008d3715a2017408dc02d00560cc469840d98ec2341a02cc53701b10006074805d1a6e2b4455480590002096c56c8ab9023632e212fc3691b09046e014802b1572248c5588d97023606dc4428a65124e26e455a898d04be0d7455283f306d211941d58d73122d26366838ab886bb06dc12f835d15322a94566892107560f341c88aac84b72aa402c825a92430da46a3425b805200ac69b8ad100ba2ae407489231562365c08d81b7110a2994536892712422a144c6825b1b8222ea12dc02d00520fcc1af8409155a0f34233846505fa0da412d4d11924a29c267cc4b10b8d248e55c802b00522214537892312be046c0e28ac119f2355456c4cf9805200ac4428a6f1246257c08d81c515822ae41ff8d2280b334dc5688ab900ba03a46a28ab100b22b5446d88f115b22b3467c88849a0f33a45644cf994ca249c5428dc113f501665588d3715a22aa402e80e915362a4c0158029110a29bc491895f023606dc02c8ad911ce2b0455a85d719a212b42e084b1118a1a7c3548ac9157a026c12f8d6d154a0eac1b4831b08c12a663ae8d1086bb218c683425f847233e202ccaa9005200ac69b8ad100ba2214537892312be046c5328927150a2ac407680e900b22a6412f8ac1039623ec4b48acd121624ec1ae8dc5916e17746a9435d95322a441ae425f916600a40158d3715a201744428a6f1246257c08d81b714da24844c68a65124e2a1444b80e9005a1adc47e8dc1117622dc1f9835f08121f8c55683cd1bb22a9467c825f1b8a2b243aa87489bb30da419384609b8b33e46e24dc18cce2ad46c1c5d70b81351669b805d01d2351250eca1d1237021c48d89449a8b00a40158ad1110a29bc491895f023607145608a65124e2a1455c8d5515b20ffc6a24d559a9a2ad26a2cd55156934d61f98ce29a530ed41c84cc5924e2a144fdc7e7116d245e69a8abc8adb0cc41a5405d81e201722a3c1590751017655c85c901d234dc56885d11a8a2ad45608ad900ba2ac42a389170ad927d63e68078922f2a6c54980e91572170466885570d2e026c2588ac90cce12745588111159a15f418f835f06b6245c4938a33150a22dc3f1885d0eaa1e0c39e86f71589245e016802b13460d2c6e0456d8a8e03a46a28ad90ba22b0455a85c915362a4c2e08cd10aae1a5c04d84b11592199c013811111762b34542857d063e249c53288830eaa1d6442f8ac50f9a1f3c69481d700f1151e0748d4515b217445608ab50b9223ec566811199a2331425887ed1591017669b8ad101d22ae46a28ad907fe03a46a28ad90ba22ad408885c901da2b0454d8a9300ba2a645488cd10b82) (ReplayFast.packedGroup 6 0x1ebc418491d923a3bfe5a88eed90da2cd248fca69123e29f47764ce78152029c2e485cf1642037c1b5813a924f0ed444f491d9dfe29e448e8a671c4e2d544938b4d166a18ac7988883168a1d546734eff9c4e2d544938b4d1ddb18ac78a49279c4e3bb44938b39166a18ac77f86d711ba23945a08b510b962214533891d14f22d54598887b1e693cde48e8a791c353cd670d8b2899cf02b40538ce69dff18ac59a8e2710da3bfc5a84f33923a29e444d4eff96aa3ccc7908a67123a29e477f889a9e672d5405680ab014e217c70287ab113629e448e8a6719cf22142e48ce69e431d544414eff8f663bfa789c8070dfe2d2277bc7770f062d2437b8b449ddb249c59a808d01121acc31f86b49d6f21b45a849279dda3bdc7898b5516b22cd4333862b10da2d442eb8927169a3cc475b8b44924f02b40558f210eaa220c5328a67124e24745428a79116e226c3f187ab10b53c8605680ab1e413cc661d8f2f8f7a38b275bc0ad015602a47978927150a22dc45d8d230fc60fcc59884670756227c53c891d14ce220c3aa885d1d6d3cbe05680a714ca220c3aa8ce69e5b1bdc73e4efb997e29da776cef71e26199c315808d01121b5c35886191df63bb45a84f2b950a3ca65438a4c9ddb2d5477688f7169a2d645aa8f29198b226c6628a769e531ebc5a64eed96b2022c0448b310852348c542892714ee227c1d583af1dd93bee77b808d01121b5c358861916823c4c5ac8b350cce21fc4808efb089211547948885110617242e88b2106e63c9c5924f2994ca249c54288bb08123bb2793c0ad014e1d543b384eb09322d1277dcef71e262d545ac86670c563c9c44285d11df53c9e05580a914ca299c493891d150a29e445d889f1e4b0fcc1d584609e47351444f4f2190be21743d587e31e3f226c78ecd45116d3b1605680a71d8936ee6dd8a7c9e373b9c4414f1993f63c5e542892714ee3c563d7889a9df73bec5904a219ade2882789cb35011a022432486530d613bee59a85d7015a02a40538efa9e231f94787c6ff0e713c361c488809e17208c3654f0988ce2cc2783c7e50e713c1619883469e0726b451983610e760fcc780c7e311953bfe3c18b449dfb29944938a331c853bee09c813b0b7a16642714ecb8ba23b2a77cc3370b12219a1c1c37d01be0e0a77bc06700d61a5434f8e270cc13bd61058cbc9de702b405588e90eea2172778ceeb10b53bbe77388809ddb0e8c5964eeb8f561c52774c4b116913b9e6628a649dcb2d2405680a709621dec2f184e89dc721a45a84d598472219c39d8d5914b13b861b08edf95163b7653589b09db72a2c76cca6b146d3b5e1d683909dab282c51389b49da72994768c33114af249c52b88669d9f281c53d8a589d9b217442f88070f962d243ac8b449d97071444286cd07130e245344ec984160d32130c30b04c13b1e07881c50b6628144938a1f0d993b163aa84ea9d8726e45324ec1893a138a75fc29f07513af618588309d771f8c42c4eb98c561bc275bc9fb16993ad66e987169d671f8c4644eb181e216ca757c1bb0da124be03284f71c2e24ba73bc7550ec61d6473b4ead991a1c5a620c8671882221a755ca65124e2a146914ea989fe18a2697cd2f06993a9e68187169d4b18ac4504ea38156029c3aa876705162c92750ca8f13ab10e4492c92513a93a7e27f86269d3b207442e4e9b8fee1ce274cc7e71d2f19cc45b4e95988639d2749c33906c53a4612988309887310c5164e8f8eb22202746c7f70e753a2e3f1873a9d131d9c4404e878b0631a2742c6670c3d3a0e0788e8187ea0d8a73fc3ab1ce939f611c873c9cf7318c1b14e79935a2a1c4ac4e77969233345a64e758f662272739c33910cd39c61ff8e6f86c239b64b089b09c8f0d9c1b283ff0662391a735c6f90f5a1d8c38a4e698f5a2d32733ca751219399625884e498e331c40434e63893a16d2730c0f10b69333605680ab00d601a44038ccd0fc2216272fc0f106c939761fe80f71cb70cc41b14e598f521e8c28684f69caf2cc472ac7b318a9394e0de83fd087539463d58e4f8f22217a726c0cf0691392e0e286d09c930eb421c4e4796520da45984e458fc6390e11c873a9c830ccc1d683469c7f299471ec927150a38ee3fb8d72999b02b405588d7199938e61d08b2c9c6f1dfc3a4490b9216389e4398b34947f24bc03249eb8fce2d32485ca9b0156029c04e808b00d22d547138b41166a21b443b887b16a22d1459486f90f6638dc5328a67124e247451f8a85145629e444d889d0c5e18dc31c83ab078a0efc1da806516622cb4497890b127627ac71c83a1051a0a7c3d387a303f607e429f84f708e21c543aa8767050a2c9271ccadd013a0fcc20c8b59117222ec3ff87fd0cf2021a71bc86d16a238d62e488849c670efc44f8e319ae22212717c7af1c5b31145344e2b8832119a625cc4b126138a643b8b349c4f17a459a4c69921631a2712c3f31c470eac2334e2194f2387e3d9889a9c3b1d8c5a64e1b877e227a70cc28f0526183c3068143028e13d42788c669c2f29cc4f543ed8902147424d43eb87da01cc1f54e15924e2a1462c4dcb8af6372a695c3e71a55384e4058e11848e1d2a707c8c9119a107464f46e9896e1ba2706c52d00f219643f04e0b804612d43a4874f10160922704c5290935381e405885c9c0b01a403580ad0fc2))) (q (q (ReplayFast.packedGroup 6 0xf441e78be1113a01e43d5857910b13fe63ed885e9fef12442734ff590623fce44e8ff19ade293a7f7ca8b116d27d60438fbf12511f6e3e789f48fb31f6403b87da9fdb0c340438fbf13313f9e5df88db17c223945ee87e316662bdc3aa8fe716fa1dfc3c58bdb17b21bdc3de87170e2a1ce4417883108de14d4157830d1fd7128c4cc8fe994e6278a7f3c7550fc608e45ed877117b21ef437c883104a61c5a7f2c7170e3a1bec2444fe38dee1fb439d4fe18eca3af27efc33908120e42213c4af0e9d1096213809508493f7653e8a230c72227c0b686cc9fb710447ecc68711753f5e4b08a369fab0bcc14f4fd399920d1a32dc65d0cb601e27e8c6570cb201e27e7c5350b613f3603a807707d13f2e3ac88831a121cf27e4c3391f8f0fd41b04fc594b2219a302c0470c093f0e407841f11953f0618e880f10b9324e04d8c930d5223327dec20b1f7a3bd2767cb15013539ce7398ecf1d613efe539893a9f7b26a41a34fbb890213fa4c6c739131a1c527dcc8d3119210644834fb7998a34847ca8eed16a22d142ec862b0b962d545a887b31f6b38c444d4fb394d63ec653488849f5f0ccc1a34fad91aa23227d5c33118f93ea61858836988b1c546228a2c9f4f02b40538ec09edf1d5c38a45ed8bda3dba78bcc430e2d25765358a2c923f29ac4ae45d9923e2d444348f17123e2d4459c806700d617642ef86649e2f247c5a8886d1e2d3e8e1ff8f9a9e2f247448f8b5116aa02b4054806700d618ac33286f311ea237c47c8b4d16b22cc41ff89eb1e2e22e27cdc3311f4a386a77dc7bd1b4e3bec44d491f96723e5448f4f098bae314a690cb4115c318fc59a491f95c22d645aa891f169a247405680a900ce01ac3158d211f362d247848883110a3db42e486f30cc93c2605680ab0152299c5348a7b14d629e4545889b113e1eac1d5885b0fc622e41f983ff1e113e6e5aa862b123e2d346908f9b113629f45358a69123a3e8a7cdc0ad01561eac7d3885e9a432d5448e806700d634847cd86650dc6314a7cdc91d1f363e8e7d188849f3718ac5338a7b14f23e6c44d4fa78eda3e9a7cdc8771f4d34865708b5916aa247c5a6806700d618ac5a48d2107fe2cc447d86651eda220c5338a6d14f6295453c8a3911361eac7cd8fa78f662d127cdcb4916b2022c046881d015a02ac42c8785164a36d637f87f71c85348669080e9123a019c03585c10dc6175c3324d2196922b845ac8b55123e2d3443f891d011602243158d21166210a448086e30b8236d47d38b2d015a02ac44d889f1c361eac1d58b291f363ea41b389ad136e2a1c4eb8a65151e220c45c87551d753ea65a480ab014e08bc11c8b2506de1e441444d2195c22d6448f8b4d00ce01ac47d86651eda34826daca7d14ee29ac54389b114d22a146da83669f4f35ec19c8fa594fa3e4e76e83629bb71f8c6ed4f6393ae26da570ccc51f262b82789c0e90b8d2b86570891f169a247405680a911c633362ee86f295c3331448f8b4d123a02240338ae1011a01ac3328ccd110629b452a8a391f4a1f8c4038f1316921ce424e85bf0b8e176c7b14fa5923a019c0358665199a220c5328a87135a234c1f9858f10f6170459480e91cb5333648f8b4d0eaa3db46668b489edb1d645a285d71ed9333643b8ccc9f471724629491f923e175c59a4fa187e6119a7cfc22105013d362048f4d07ea2d6446d8b309dd3008425a81030b8d38be7178880923f3e545aa8ee9123e220a7cec3f311713e6e0448ae11f33040c7cbc0c507453e566628f938c922cd27c8c3311eef21d45944f6382063d7e01080c51d51331648e80ad0152019c035890b1eee2d14662865f0cc61bcc4778f5f1ec623cc5a68b5916a22cc43b183ff1f1f1f9c7b44f8d91ae201c4644f8b815a029c570808d09d213ac24784b89f13220468bcd17116d3e1e1ff8f859ece22ea7c1c8831eff29a45358a8b1b2133164398cc49dcb1fdc5a44ec59db622da662c91d015a242c054806700d619843798f77167a18ac7bf8cc51d8a2d42662cb4511ea33145a68b390eae3b92762cf7f0eaa2474056890b0152019c03586610de62cf45aa8f77168a029c3158ec51e621d642cc8b4d169213a4471849d09622d6459c867d0b021ecc44d8a7d14d628242d885b90b9e03a40998b209eff2474056890b0152019c03586610de62cf45aa8f77168a18ac7bf8b39198a38845a84cc596aa2d1447a88df169a2d643de867d19893dfe48e80ad121602a4033806b0cc21bcc5aa8f77168a18ac7bf8b5111ea237c5a68b590b7e1ef424e889b14fa29ac51b8da71dc93e06121874a9eff3ddc5a28b550c5638864418a6714f638827bec7e311713dee5438a851ef31f9c45c4f7780ce01ac43888770cc53dd66bd8f7394fa3dc65358a6911053dbe3c38f609edb1d547b04f6b8fda3da645c8f679a2e220a6dbcdb711713ba605680a70eaa1d7477484e89ecb29545294f6391d61bca7b0c499015a029c2754f5f91b21bca7aec8ef0de53d6e1fc88b89eb31eb47aa4f578f06217a7aac6f90e2d3d4e1b18c8906c13d4649f80869e9f38b44404ecd815a02ac3aa8ecc9e9b02ac05483f307ea11a45984a25944e28927a5c7ad0e2d3d2665287a29e8f299c61e4f45853e0e927a1c4ab09093d063de87149e7f00840ac8ea89e7b0a7c1d04f3b8b023ac279cc7e31e6b) (ReplayFast.packedGroup 6 0x295451c8a5314ce29ec5158bd90dee2be459a88e511b62f745f087bd0e2e07fc82e8283045e31aa82ec2fd063620c43f18dab990636ac4694ff797be220c5368a5514722f643c88bdd1fee2f8c3f68da7093a4172830c66d1f11417e3338f88a0bb2f8c3c88bdd17be220c5348a6b151629b452a8a5317b22cd48228be107a623cc818904f85fa41363d68830a093156c04d4ff78f222f745ef888314ce29ec53c8bd911b6239c5f08bd70f7a3fdc820c8db17c2239c59a901920630e8c81684609fef09f47fb4d3397a62ad457b85e311c223dc4768be317ba2f843f687bd0b8240c46994c8197b228cc5e98ab70bca013c814813917ae0734640904d17c240445ef904f17a641047fb8be2990317940278139026e05fc55b845f08b632045ef90490f220a24145822f03fe1bdc4418fcb14ce127453d84e71456121c38c5049956e17940278137027205fc22d8c8117be117c8148bd7085a2ccc55a8bdd20922f8c82dcc3b20b31fb437b825114ce29b481c8a7b14aa1efc3e08a2b14a628e47f18da7045e08f424e828103fe1c64243846f0912138c4ee855f14c620d44ce830ca093236c5f08ff78f7a30ec79890390c5e1f8c81d8bd4990321bc0728a4d81860e8a519cbd304a22be45998ab515ee2cd455b80e914661c243c58879172a0cc45268be310d62f7c640888314ce29b45348a6514f629545358a87134a294c54589ad06c60d94208840f045e08ec7fb8b6320a62f8482482fd20aa0c9c5ee50558fda20c441a87c500b2021c49e8a75209724c44bc8cbb0422033c1a5504988c60a0c823c3ab03fe0d1a7fbc78b01fe179402780fd05120a1c18d8217013600942568ff699031e2c4358bdf10f22e5419880e91902220c5338a6514f62a1c4d289ad06ca08bc61f8af920673e5c0818f3983520e8a640c879172a1e2c2f2804f10d62f7c441833114ce299453d8a87134a26b41b2822f05120a1c22f81ff190204ea526c78b15f22cd452688cb119a1aa434a86a719260c6c17b846308d20a241e8812303b9293643c8b9506621e2c074872d15f2238447388e511b62f7c5f0888314ce29b45328a7b14aa2a1c4d28a53135a0d941178a4d1f3230fc7cb846102060c6c04b8819190530fe1d58459209129365ee8b350bca013c526828911a60bf479c4a4d8d4e16f461f4a3395f22cd45ec86f7149a2f7c8198be3208e28cc4418a6714da29ec52a8a7914a6414c5f0905517ba0c9c3c8904b08c6068c1d583d1113a07743d590578afa217a82ac7ed20a1414e1e984651f2e068c08150518f7a20c444e82fd0756118a827cbdd064e1e44231828b05120f341e781f70455413602785e515f22cd455b83d308c6119418d832103a6026c03c84ad0ade138c2468e090a5622c2820c7ed2081411e5ec8a4d17be40cc5f186f717a62be4519904717ba3e64825c791064e220c5348a6b151629b452a8a3914ce29ec4d28a791ff611843f183ab079a1cec45c8b95045e0d64824c34703fe0a0a7ccc1a308b63e62823cbdf17c6220c5348a6b151629b452a8a39103e1fb46d3849d208e41145f0504791e62f5c1e98af9166a2adc7cb8103035206c40d188b708c219b41908bd518e6188a822c89711fa410e45b85dd207b199c2df4a3397b240cc5f186f717a62be455b85e5009e03f481e8bdd064e1e44145828903fe08bc0fb80250952139c243871914522a1c3fb8a330e7540f60278bd9149a2f7c8198be30f5a1fb481e50418f7a40f2819cbd3149a2f7c57c8b352082232c46686950d4e1a7c5eb8c9317aa0bb4407846317ba0f4c8198be0a08329345ef86f717a610b447288db17ba2f843de888314ce29b453d8a551456294c51c871703fe40fc3f188310e760bf416a822f1fce0a0a81fd03511a540f661d90398dee299c5368a7b14aa28ac5298a390e2e20c439d81ff207140ee34f88d2a0730bf481bc22f050140d646d8be111ca2f744738bd70d3e2f54819c62f1e6129360748bd304a22be45998ab515ee2cd455b87930bc6225447b88e111da23e45ee8be317c22f5c3f687bd149a2d8c81888b9116e104420786670cee021c2df893b093a29cc6d38efb125228cc35e86b9009a2a1c4ac8118a0631fb437b8a8b151a40c45358a5513b228b451b8a5314e61c546d3882f13c611bc29a84a2949b1fb437b80ff009e03f481988b70cce16fc24e84ad0952369c04d802504822932819c7ed0dee2a2c5468a6b14aa28b451b8a530e2a369c4178487203b127480e50318fda1bdc5458a8d14d629545168a3714a61c546d3882f0a1e11bc244502f8afa075c7fc502d834205dc0ee502b892e01e2814c04f03b217cc09c502797be2f4c2e48c2f0b9e2d8c0278de8a04b372408c50239a122202800d0010e71408637b87ed17be2f4c2e48c2f0b9e23cc5b18be1009e1ef45268da7093a169445b8a8b151a29ac52a8a2d14a6407e38a882f090e40762af84e2949b28d45198a7b150e28ac5268717203720c40ff82fd050140661d5889ca02f0eac1e98be10f7a227280ac7bd1fe93ca67948a32a02717242e68bd711f240463c98894a01f0f341e880e4a01b1fdc5ed500b91962334804c55b0362026a802caf9166a026c802900791a61f8c68950058cce1a8c2d990038b022f52800c8610b693ffe47d8ffd8afa21727fdcb35156e11a423088f10756)) (q (ReplayFast.packedGroup 6 0x2cd414090390fc6234c33386cd0c5e2f5463a82ef0741137653589a7068d09f651985a115f209f418d832108b2137213ec27d10f22e54198878b01d228cc2d08af910d62f7c4418a6714ca29ec54389a5135a0d941178289187e013c23081a3020d3ce66a2889c84fb09f418d832108b22be451985a109bb137479c810889bb007c0628f4484fb2f6413e8a330b42137482f8be315f228cc2d0827d17be41bc5ee88fb185e37d444087e314ce29ec53c8ffb0346116c7cb8108a0df2f7c57c8a330b4241bc5f08ab7103e1ef447e907316c6041c2e781a31102118453383ab20eb29ec53c889ca0e7013c2f981d902761184807c0c1201d41be1e984611f2e068c084505f97b203a457c8ab711ee23b45ee8be10f7a40140828107003e068c4378461172a0eac1e78331113a08ac53e828314d608bc4d88364a00b013c145828910de401282dcab7202621bc5b1804f05160a24802c1f704560b2415e83a089bb2f6413e80e91466168457c88e111ca236c4738bdf17ba2f8461787bd1102299c5328a7b150e28ac4d686f90e2e07fc141828b045e013c08280c506ca316c1988b9484fb28cc2d0877f0f261e445ed8bdd09ba1164138827d204240145f1502197be16843f690211bea220447990390f7a2f82802cbdf15f2236c4738f9717c230bc08487bd110206c481c8c818fc6234a26ec4dd19022f8a26ec79317be1e445ee877f17b628cc2d08af90fda37d44798be1200a1ef45b181070b9e06c40d188811e6240e431584dd09be1bb2802c79317be1e445ee877f17b610b45998ab5009e17cc82d4df597be16845eb8c2f0ce63e22640c79317be1e445ee877f17b628cc2d08af911b6239c5f08c2f0f7a22045338a7b14f23204027810520323e5a640c6f714ce29ec515871703fe29945438a0514da295451c80e90b422be481c82810fc608bc46981b10212401406282ef075128ce57c8b3517a628cc5ed84b10efe320443c886b0e9e1d245ca8bdf045e09143f183311cfe37d45f1888314ca2a1c4d6836501d2170c2e385c920bd39fe57c8b351106299454389ad06ca03a42e185c70b9241bc82f8be299032be45e98a3317b612c43bf8b35190226246fa8bdf17c639fc2e185c70b9217942ee8667110229a45358a8b20660c9c829c9fb17b940ce231846907a2069c0ee4e7f97a632044c48bdf166a2be45198bdb0efe37d45f18bd909622adc819832706362f7473f905317c2220c5338a6d14f6295453c8a530fce4142819c4b10efe118c2349041079a0f441e781a30206077400f85dd045616fc1418693048a026a640caf917a628cc5ed84b1166a3204193831b17ba40cc82e8bdf0b86171c2e48667110229a45358a8b20de41c64fd8be2a0df23046d550339902116418d8bd314662f6c3bf84b115f239fc819504f845e0d9273fcaf9166a179402780ff09d2026c2a685be99032f645e98a3317b612c457c8b351902410473f905d17be41bc4418be114ce29ec53c907117ba23ec827506f966a41ba838c81f17c223f43de85dd113a17141d586e108c141762f185c29cff2cd457c8bd314662f6c820900917be41744418be114ce29ec53c8f991cfe118282ec3d31f321182804c77f0962178c3a787490b7e091480450418efe12c42f2804f051213a412285c30b7e03fc2a6809a99032f645e98a3317b62be459a88e111ca236c5ef8bdd17c21ef4640888314ce29ec53c904099031dfc25885e5009e0a241228dab118216fa519cbd304a22be45998ab515ee2cd455b8a3319021c243c5887910d62e545ef833120ba37d45f1888314ce29b453d8a5514f226945298f4b08c6119417e832706422f743f688350abe40ac5b1905520d321c45f05055910629b452a8a390fda418c5348a6b1516294c5338a7b134a0cc445c8411081e4152831c23b0e061cea815c78b0bca013c0e9902b09d53d2e59a8ab707560f4c1e883cf068e418c5f04df5919623347a586a7009e324c18d8df4a0bb21ac5ef888314da29a452a8a6b14a62a2c83482fd064e2f7482e8be30fda20c441a851310e241b65f18b3315ee23f435b88b7117201642b4819f081e317a82ec32717ba2be459a88db20ba1ebc5f050698f1621e45ca833110d62f7c4418a6714f626946998a6914d62a2c59a8ab720d241b45ee88fb20620eac1e883cf068e1f6c03c81ff092e1caa836c86b166a41b4837c3d311e640c2836cbe30fda207c6e288fca0d715dc37650698f1621ac5ef8879172a220c5338a7b134a29e41988b35156e236c4738be120620eac1e883cf068e418e03c81ff092e22743d5872a922f1fbc3f88087122e104a699c5e5009e04dc09c80c908be0d2c0ff828a99032f4c57c8b35156e2f646408d3313122f7c7a58be320c6220c5ee8a67064e1e4453d846314f241961d583d307a20f3c5f080790af222743d5885ea0c72cd455b87ed1106299c5368a7b14aa29e4529905117c20f4c231846505fa0c8441887ab11623f447fbd02d07453d2e46588cd0ab61aa434a8c930636118c23483d103b934ce6408bd914662f4c6998bdf1fee418c5f18f4b17ba0c9c83250678cda3642832cbdd11f623c45f0888314ce29ec53c8b35209f39fc8184c5f98be021a7a5c88314da295451c8a5314ce29ec5158bd90dee1fb47f1822f209e2f6414181ff1e95418e5ef888314da) (q (ReplayFast.packedGroup 6 0x37240db8f4b08c935768098b6314661b244358bdf0b9e21e45ca888701e20cc45338a7b134a1e2c5328a87135a0d94117828703fe0d1c1d58d5d06420c6c83b4d5d8d9221e45ca901316c628cc078878b04fa118c23483ab036e35746e4886b17bd37262e788871b9240e2814c3ab0741404e55b827d201e2f5c02786c910f22e54198878b1466168457c8b3510d62f7c809888714ce29a453d8a6b134a2a2c814832706360c845ee907f208e074c0e680790136125c2b784e5095e15645ed88cb17c61fb474b504788ca26cc1d580c9069140a623190470515276e53a89daa01f013c8079028a027013c55b8c2f201e409a364cbd904fa28cc59a8ab720b22d8c83782fd064e0c845ee86c917be173c4438a6714da29ec52a8a7914a641345f190730fce41444188be10f560f4c7e888b08d930c9c5ee831b05fa28cc078827d15f22cd43c99013112a21a42f88be117ae1ef43648be3119623343f1866718ea20c45ea8a510b0229ac50485b28d930c9c5ee82fd0d9225643f187ed21031d2c5ed506f946641645b180f104fa118c23483ab079a06dc5ca833120b62f7c2e7888714ce29945378a7b150e289c4d289ad12be0d1c1b2903903fe40da82dcb6308c60f345ca833108d206dc1e783ab01e22cd455b879320b622546ae85f1009640b408c83a912be272c5138283136a413a82ccbd904fa28cc2d0905905fa0c9c18d8bdd20fa2f7c83f9029204e2f5c4408a6d14d229545358a53151641bc826c8cb0fc6413283fc27d20fa013c5198af9166a2adc8058be320e6403e2f981d90276403c232507d8f2641ee2fb8894a0b3013c5ec827d14661684216838516662bdc55b846308d20eac1e683cf039a07645ca833120b240145ef90271102299c5368a6514f6295454389a5147226b41a381ff05160a043bf8791045e2f6c5ee83651fc60d8437b80f7122e1cea802c793200941660278bd915f22ccc55a8ab7024e042400f822b05160a043bf87930f222f6c1278bdf185e2f7417b8881119641645f149e38fc622d44f15079818605e40724a4d97be22045328a87140a2f5c6fa86730fc6278e2db849d0e99272e0fc822a9367013c098427d84fa28cc2d0825116662ad457b89e305fa0c9c18d845f08b22f744d98bd90f1621e45ca833110d62f7c813888114ce29b45348a6514f629545358a87134a294c54589ad13962f8c5268b6301e241cc1b288f3045e2f8482a8bdb0e961f8c41888350f8641b2526c879205229324e5ca3304fa278c4d98bd906360c8422c886b17be1684813888114de289c4af8a65150e26b45368a5514a6299c53d89a510f22e54198832717ba117c17e842d070a2ccc55a8af71166236c4738be117ae29345b180f106ca0d8c1709077207207040dd8413138e272c53a8a1b1262250c65d8087106214e441b5077845e1e2c14382171e79408648b8737033e16da526cb9506621e2c57c8b35156e013c09880c9069607fc1438c5f049e2934010849109560394272874900ea153c2bf4c5f83f60e824d9c9e3064e2f7418d82fd04fa28cc2d08b3315ee26cc5ef9027110229b45348a5514d6294c545902117c641cc35b88f317c21ef4798883710623f6c28880590ad21fd462f50738fce37d2810c8e720422f5a837ce9917c52936526802493670c9c5ee82fd11c223b447c8be317c22f5c3de87e712b33a5c79588308d9303c42e6832717ba0bf41288b33156a2bdc117886f172a0cc41b289af1366256453d8a5514f2294c44d86c9106d417e02785f7027140865368a5514a6299c53d8a7915f22cd446d8be10f7a20c43f188d318ea3d165ea8a1f8c5e226a4f1c27d146616844f1878b10f22e541988a1f075621ac8104d5d86620a2c14481ff045e0d1c6ae8364943f278c43c8b9506621e2c13e8a330b422ccc55a8b35156e11840db886b17be409c4408a6714ca29bc53d8a87144e26944d6895f20720a2c14481ff043e08bc1a3834b06ca05c407880f516c603440e9894f00f2298c282893300ca0f1483449f58ea22f6a4acc0f10ce626b44db8a8713ae287c4ac8a8f0da2046474b8fdb0aca01343fa89f493c709f451985a117b23d144f183ab079a0f4c5ca8be106623174810cbdf204e22045338a6514f62a1c4d289ad068e30fc0ff822f05160d94027901781e22d8a62ec33117b22adc47b900517ba2d8c3de80f1113a29f453589a713620d1c1b281ff045e0a0a4f1cbd91e8a09f451985a116662bdc23081b7202e2f7c813888114d229bc5358a2714462a2c4af903905160a240ff902117c6278c5ee88f111f62f845eb8e970ce6243c7ed8ce305ca1b4436680870c6e251462e856a93c708bc4408a6f144e257c5328a87140a26b45348a6b151629b452a8a3914ce29ec51581b704a22ccc55a8af71fc6417c5b180f102320d94026886310ca24a438c85b30b6a29cc342846f13c6129282fd0291d322f5a810ca6714f628ac47288db17ba2f843de8f54a02f2f647a28b35156e23e480290309e8b09f451985a10f261e445ef902717ba22045338a7b14f2405c519879317be168413e9027110229bc513895f14da295451c879117ba1dfc5ed8461036e40e47a28be31fc608bc8104f4588c206dc46d88e717c23d145eb50398096013c5b18f9781e204627a2ca6714f628ac3de8cbd03fe29a45358a2315f2) (ReplayFast.packedGroup 6 0x2cd455b846713ea075c39c87db14471bdc5ec45f997a6277c128842d04fa0dd45ef837316c60da45ca827f06be2f8c198888314ce29b45348a7b14aa29ac53c89a514722a2c51585f90bba288a515c3ab07a62f8444e87bd17b21e2c7a545f9885a2d8c1af8be317ae220c5338a7b14da295451c8a5314562ccc55a8af7166a17e45ec887117c2415417e893e8bf32ccc57b85f894473c3c4fac49d207a22da486c46f1219277e128842d04fa0dd45ef837316c60da45ca827f06be2f8c3f187f717b61b262588e3686bf0cc4780835f0b9e03c44438a6d14ca29bc52a8a87144e28e44d68a0512be0d943648362928b399c008493f9fee119a486c831105e0c3428789a109121cde50d89de8d9303c457c8b33156a2bdc59a88cb119a199c75885b70b0616142c08bd518ea204c5ed9063094200446428909032229cc08c892900990d7e1988f0115f22ccc55a8af7166a2f4c46588cd0d2a1a9c34f8bd719262f542e882d1101e204c4438bdd17b6299c5368a650dfe29ec52a8a871e0629645298a390476335c77c87390b0e0044488890d14c629d44ce89e509461594417883505660c3213fc27d06d22e54198837517be0dcc5b1842d04a22ccc57b888314ce29b45348a6514f629545358a8714f2294c54589ad140a09fc5ec878b06be173c078836506c60b8449f8be308221cdc68b8df50d0a23ec479808717ba2f8449d86c914e61f143e1899920da0c3441a4737845e1f8c39b493f84fa0dd45ef8369172a0cc44418a65150e26b41b98b6306be03c41b183650b9e09fc5ec8a05085a0e1447288db11ce2f745f08bd7127e0cc44418a65150e26b4078836306ca0b845368a5514a6299c53d8a7904a227d249fc8e517ba22cc117878b085a2ccc57b87e3204242021afc27d06ea2f7c1b98b6306d22e544418a6714f629e45348a6b14462a2c13f8bd90f162f4c49f8a6f144e257c5328a87135a29b452a8a3914b20cc41288b33156a2bdc73f8bdb1aba2f8c4a28bdd11f62f5c2e888b7117219e433b840f010e400449d835f14e624a4026811701963214380873908f2219a4a2cbe317a62f7c4418a65150e26b45348a6b151629b452a8a3914ce29ec52c8331085a2ccc57b8f0b11e62f5c800823d13f6335c37f86790cee1ce40438479128a128c4e689e8a0030d9439f80e9093a22dc33385c69e172f8c5ef888314da295451c906314d229ac5458a5314ce29ec4d28a7906622ccc55a8af717c2415445c82d70d921f14785830d14ea266a364cbe1103e20bc364889a9fcf03a424e85c49abb10b447288db11ce2f745f08d5d17ad39fe3c584b10e9e08bc1228e7e9abb220c5368a5514a6299c53d8a791aba08f44fac7af13e93c2e3e2904a93eb2ccc55a89f49aff18bc78a4d5d9afe220a636cbdb14671fdc5f1493f8fc624fc8098be2927f1f8c47288db11ce234c5ee8be117ae199c34f85d117aa18bc785889a8bf31eb46ae427f84fa0dd45ef8369172a220c5328a87140a26b45348a6b151629b452a8a5314ce29ec53c8a2b06620dcc5b1825104fe17e42e780f106ca0d8c170893f18da2f8c6fa88fb11e628cc5ee4c6d885a2ccc55a88e511b6239c5ee8be117ae1ef44fac831105e22742b383c7078a279e186806518da266a49fc22f01e21f8c49f8be30e6f22d42db849d0e6e27d249fcb33156a239446d88e711a62f745f08bd70cce1ef47588861200117e613f827d06ea2f7c1b48b951106299454389ad14d229ac545833116662bdc5e985f917ba239447d8be317ae407c45c88b7081e10443338677010e24fc53189e7206a2f6c25885c701d23f9c1b2503594da295451c8a6714f6296437b873910ce11e4251501f8fc6404e3fb874117b5400644e889b0e2a0f1c1e28feb8c6e11cc6e4c065091224cc4eeca6313b917e65e9827f04fa0dd45ef8369172a220c5348a6b151629b452a8a3914a6299c53d8a2b066210b41288b3315ee17e45f187e7146623cc5eb87ad1b9235745ed84b11cfe3f9e117874e9abb3f8c11e8d5c9b932f4c3f3825116662bdc1688d5d17b612c46d5c2450e9d35766ae8da69467207c5ef8be10f7a20bc79886c98a2241b22fcc37517be0da45ca888314ca2a1c4d68a6d14aa294c5338a7b14f20cc4216825116662ad446d88e717c22f5c3de903f0fc62274418882f078e0f142b38065126229d44cd830d05ae0b541b0427f84fa0dd45ef8369172a220c5328a87140a26b45368a551472294c5338a7b14b228ac198837316c60e143bf879104fe2f6c5ee86f70d9203c41b283630bf22f8c6d387ed1a2e16a443345f996c62f7c2e785a10dee10b45998af71166236c473902117c217e480087bd093a407a364c79117ba1dfc5ed827d06ea2f7c1b48b95110629a45358a8b14da295451c8a5314ce29ec515842d04a22ccc57b8bd30d922f5c5198be31fc6369c3f6823d0f5a357637b8cbd0e2a20c4417820d08de0c342b28fea94672f4c3bf8bdb0dee09f41ba8bdf110629b452a8a3914a6299c53d8a2b085a2be459a8a331b561f8c39d823d1fcd28ce5e9877f17b61bdc13e837517be220c5368a551472294c5338a7b145610b4168903511a61f8c7f3873a8d932f7447388f317c62f846d387ed093a411213ec6c910f22e548098b6306621e2c13e8a3310d62f7c2e7888714ce29ec53c89a51aba))))) (q (q (q (ReplayFast.packedGroup 6 0xe841798e6706e62d8c2e8888514d229ac54588b70cce19b45ea815902ae040c04d85590b8d399e2309031009e40ac10f828a99772f6c13e88f717ba26963ab8d40926324c41af827d0eaa2ccc55a8af7156e399c1d583cd07a62e545f0905d064e11445ee8ffb11962f8c8398bdf0e822f4c826900f16c6173c4428a6714d2345c53d8a6b0d0a29e44d28a8b19762272839c989112a41f45e985c90be22d8c3a5874917ae08bc24e905aa0bb399c1e78b35156e0f4403c893104fa1d5457c8cab1ff61d2c3a48245048612bc255809b004a054c75f504d97ae2f7c5e98c2f208b33dc74b501386ea26248224e6784fa1d5457c8b35156e404c1938e671ff5404e498835f04fa1d5457c8b35156e118c1ba8bdf1cce119c3aa8bdb186a1d647ff885717b22f5c37f904c92632adc57c827d0eaa41744988459202541764989059864e3fee5ee827d17b630d43ab8bdf1a8321ac5ec4c5d82ae0e8a498cc5d17be0d7c13e8755166a2adc6a08931079a0f4c1e8845508b60f3c5ca807920b23fec82e506d94d6269a7fdcbdf11f615e47fd885914fa14ac5358a69110a17248368c2ea0bb2f7c5f18be106620eac3aa8bdd11fa1d8c2bb8bd9092e1ebc44e8a7d14ee29ac54389a714d22a141a38885116e07fc2e486670e5614b437650598eaa2cd455b8bdb186a1d642bc8bd90fb6216281cc37316c617444428a6914d62a2c45c88b7081e19dc49d4931926209f455b8af90eaa404e59a8e678e960914733500990e223f249ec67d17a924c66a08be318ba2f7c1af827d16662ad457b8c3511e223ec5f08bd720120dcc1b48b63172a1744198888514ce29a453d8a6b14f226945459021117222dc7f9840f0cee021c49e8a751262404c81c889f078a4162804c27d17b61d645ec846117ae30d41af8755166a2adc37f904d10b215e4804504d966a2adc3d587db03a605dc5b183a50ba20a34442903f8f46299c520ca7b1481402623088592012087c03c81d32061402614584d30e55350662e8bdf04fa1d5459a8ab711ca236c4738bdd186a2f8481f876307560f341e883cf17b22e5403c904d0662125c3d587490e5612c40ff8c2f1a81317647b8bdd11da2f841ba88f904fa1d5457c8b35156e21ac5ec875717b6401481883ab079a2e5462e8bd314774024258905c8bf30eac12d435f8fc628ec2fc832706bd41be0bb8464a0b719cc52645f984fa28ec3f187550bf20f4459a8ab7079e01e4655835f86be2f72822cbd310d641f482d45f984fa1d543f18a3b08c60dcc59a85f9127e3ffc5ee45f98bf228ee13e8755166a2adc8228bdd064e239447b88fb17c628ec1e8845508b60f3c03c8bdf0fc63fec2bc8a7d10b229ac2958a69110a1fdc2e48c2f17b641b625884e0a0cb40843fe8087127a29d449890130f7641663dc8064947741145ee88fb17ae23c45f088f717be23945f183270fc609f43aa8af9166a2adc3fb87ff0ffa2f6c49d8a3b10b2416462f8245207a0e8282cc289009e40c251dc32720b124ee1288b33156a2bdc1b9836916c62e542e8888514ce29a453d8a6b14f22a2c7f98087127a24ec53a8a73126228ec80987b30ed5416673382450e9a131c144505589221212733c74b0e92317c25784ab1ccd411613e88210fc641141d583d317c2413413f505198ba2f4a826c81f04fa1d5447088e717be30d43a484b1185e412e4429047a0ea299a822c7e3207e09fa821c09b03420e8a81fc81f04fa1d5457c8b3511c22f7c61a88d30e961d2412284af01363c3e0d683a29e0716045e94c4b8fe61fd47878ff31896404a65dc3311172103c2088087127a29d44988f0319753efe7df80869e1f3fcc8108f0ea07b0b0414f50398c6e226403282b7068d408631c901f878e227a809c89d11360f1c1e2863700c9400617282e306c13fce2088f198cf222ea787cc4b19753c2e06783c706913c0e1e3889f1df305cc1a44e679cce026a777cf7114a1399e73383a2926f019450d89369cff19f4373c5810b611b8623086e10dce07647cc85c09ccf054c0124df58c5e2f52655c8570a4e217263ac1a708d1293619880f106ca3b542db4a2b9fe620ba4fac66d0c5e3c622fcc7e306bf232c13fc7e717c509f6216825116662ad457b827d06ea0dcc1b48bdf16c62e54198827f06be2f8c2fc85cf01e2221c5328a6f150e289c4d6895f06c6103c20889df1a2e09f41ba8bdf06e62d8c1b48b95066209fc128842d06be2f8c2fc80f10b9e221c5328a87135a0d8c1b2822f15ee2ad45998a6f144e257c207841113be27d45ee8791064e1f8c3fb8fff149a2f6a4fac5cf1ddd277e3398685010e250449d8a4b14e625bc494804d022e046406781ca8bf309f41ba8bdf06e609fc2fc8bdb0efe277c5ee832715f22cd44418a6714f629e46ae84671bea15f47ff81d11c0e32aa4efc27d06d22e541ba8bdf06620944216837316c609fc1af8be31106299c53d8a79134a28ac5348a6b15162f4c2fc8bdb0efe12c44ef89f5208637d24fac26d0e9d17e65e989df04a209f41ba8bdf06e60da45ca827f0bf22f741938791085a2d8c1af8be318ea221c5338a7b14f235746fa85dd13e937d659a893e9abb2cd455b906498eb17242e88bd713eb15f44fa885e94b3075c23349f58f56220c5338a6d14d229ec52a8a6b14f228e454589f507560f4c44e8be093eb) (ReplayFast.packedGroup 6 0xd7c57c8b35082a105c04d8bd90f7a1df41f98af9166a28ec2578bd319c62a2453d8a79113618ac3178bd50e92328463c435f84fa112420c8be307e62f6c1af8bdf0f9a2f6443c8b95127e1e1447d8bd706622f7c66a8a8b14d6269c4d88a6906c622140748c2f0ba234cc5b1493f97b62f7461a8f6a8f9b09f41af8bdb08322f8c57c8b35082a105c04d83f30f9a23ec498cbd717be1e442b98cd5151629ac5348e8f0b9230bc2e884ad16c6243602784e88f9b2f6c13e841917c62f743f6835f17be1b861f98db688a7171c5e9445187e63da21afcbdb04fa10645f183f3085a09445998ab511ee23b45ee8be10fda22e45458a89151a29ac53d8a55145a28dc53c8a531a821fb43ab8fe30dee1ef465e8da7047a1c5444e82b5121909f649f845306360c9c1e78b35156e0f4403c87cd126209f43aa835f17b221ac4d284510ab2206a228c4970e9e09bc1328c9286bf114c1938bdd127e114418d83cd172a0f4c5f083ab0dc21f34498835f04fa1d5457c8b350ec61ef45ef88950be22f5c5048be31022233404d81ad075222741468a7f195e24ee52a8a4488a724fc1e98be1079e2cd455b83d100f21b843e6872d06be09f43aa901317be26945f1895f17b21d8c5ee8d5d0af229f453f8a7710be29ac52a8a870a5614b45348a45150a26ac4428ca9117222dc22985c90a7a103c33386ef12762f5a4afc6e10f9a404c4d28be3127e0f3c59a8ab707a201e41e68b9512620d7c13e8755092e26ac229837316c62f7c57c8b351f32326c2ac84b101362f4c826895f0b9e15dc0d888851a2e1bc433e864117a9326e24b874f04ce09cc649c72b0a4e13924d5c6e1202611a44d5893f134a2f8c1e68b95079e2cd455b83d100f21b843e6835f04fa1d5480781d10aee326c61fc4b10bba13824d5c6e108d21f3480989a517c624fc1e8835f15f22cd482684b12082077481981a30b8d269649f8bdf07a62f841d586e10f9a24c457c8b351022201c409900b19262f7481387af209524fe59a8af904fa1d5449887cd0dc230fc49f89a5064e09b418d84271035269618d881101363c3c466493f966a2be449887cd0dc2119c4d5827d0eaa26941af8c3f06e62d8c1b48b951e963fe449f49ab902626aa7a5caf9166a201c6f38be31c06069c67c895e927f1b8459a893e987f2cd457c89310f9a1b842328463063626ac13e8755064e40124d5c8110136069c46649a586ea119444a907d0be23fda370c7cd12620d7c13e8755166a2adc37083ab079a0f4c1e88455079e11645ca8be100f226948158bd9092e26ac81788e5108a20ec5f1872b209a12c43a7826909c926ae37083d1166a2adc1e7807904fa0d7c49887cd0756115422c83d317c226945ef845b20562f6424b83cd172a0cc43aa88e70aee2f8c81889d7135630fc7a5874714fa138453585c91f6140c65418a71151e227c44288b70c56172433386eca05f2f745ef833117c211541d588fd11821ebc44e8a7d14d6269c5348c3f110a1d1c63b502b97be2be459a876317ba239447d8be317ae41348208e751cce2d8a4d2c6e107a62f841e68b9508b211541d587cd04fa1d5457c8b35147621ac82846e18f9a1cb41af827d134a2f7c370881f11ca23c447d8be317c22f5c81c8b3515f21f344988de7064e11840e69030a01317742df4f9986d22e541b9809505ee336c64dcb6315f23e62370c7cd134a2f7c13e8bdd0ec62f6449887551936239c7fc86e10636401619083a110360a7c7fdc243084d3fe61b48b9506e62d8c5f1827d0f9a24c41af875515f2277c40d80970ae212bc213827309d217747ccc10712bd277e17983a08dc3239c5f189a506be2be443c8461172a07645b18f990dc2257e5ef842d04a22ccc55a8af717a6409c078888514d229bc68b8a6b144e1a1c545895f13be335e20788b8993726945ef827d17ba1d8c5ec9009156e2cd457c827d12621f344d28bdf17ba1d8c5ec8c9b19ae117c18d887917ae236c4088be101360e8c83c815703522f544d9862f16c63c54733c5d11c61326e5eb89a517be09f45ee876317b240244d28bdf06e62d8c2e8888514ce29ec53c87cd12622be459a8ab711b6204c5f08c9b1e29335e23090091022204c82149a591c223dc47688f917c221ac5f1835f17ae2cd457c87cd14762f4c74b8a8914f629e45ee8931156e2f643de89a50636226c64dc62b0c5e2f541d183a11936055c824861e9977013c09d4a09866217242f185f717a62d8c3398e9701e22a2c53589b114120d942db822f093a1d3a4d2c375200a40c23e6c93106be09f43aa8b35156e2f6c65d8e6707560f341e983d1079e2e545f080790f9a2f7c61a8759064e15e47fc8bd88f9b0cc43aa8af9166a0dd44c48bd3134a2f74193857908d2217c3e685210a5a2f6473a8a7d14ee29ac5438a5b150a335c2c08bd50c3e199c2ad81a7116e026c4078be29ccf32ec5ed827d0eaa2cd455b8e6717be30d43ac832717b2119c817893f88c60dcc49f4e6786ea41642314cbb97b624c41af827d0eaa2cd455b8cbb17be30d43ac88e511e223ec41d8bd917c62f845eb8e6707560f341e883cf172a01e419884970e5607fc1a389ab13ae2a0c5388a8f113e221435c88b69ccf0d7c13e8cbb17be30d447d88e517c62f6c3ac8bd9209a24c4422832717ae24c41af827d0eaa2be459a8ab70746)) (q (ReplayFast.packedGroup 6 0x9253dcabb14f529d655b8a7494e72acc5394a6b95ae29aa531cac314c529865698a6094bf2b6c52f4a5d9556297252dcaa314b5292e5658a4a944f2b1c5134a1b954e286a50acaaf1429284655f8a1081372a7c04d4a0f953a283a021c031008500e654a8038939b009c4e649cb806a272a028c03100a1013604f803b0099026e54b809a803b007404d401b8036026a00cc01901350096588802494f72bf40124a7595f20092539caf5004929ae58c802494c72c140124a61962a009252fcb1d00492976576802494b72b940124a4b961a0092513cb090049286e5748024942b2bc40124a1196020092507cadf004902460488024811f023c012404980920092023c0470049010e0218024807300e401249cd95260092049c09300490116022802480cb27340324011939a00424cbc9cd132d25fe4e6897e810f286c0434915943624524f8ca1b13e124d652589349233292c48c49139496244a4cfca4b133d251e53189469223298c488497b94c625ea4aaca6312a9253e531894e925b298c49649ed94ea27b24c9ca75132525e653a8978929b29d44a649c594e627124c8ca7313212606539898092e729ac4b94a0b94f63f120faca7b03e902fe53d80be940729ec50849bb94f626ea4a0ca87128124e6543893893af2a1c507494393ae250a4dfc9d7137d28065138a1493ff289c505486794c2219a4baca5f10cd25ce52d886692e32974433458b9402162a4a4ca030b15251e4ff858a83eb25cc0fa494392ea07d24a0c97103e902fe4a480be9273251c05f40879286021a49ac941010d019649c8064926724cc0324919926a0192008c9190021245648a80109227244c008491192220042650c7571df5245e3f68916931b1bdc4c64c9f803a382a644c03d1911321601f8c84993700747744c938092383a484c02d121131e637b8fca989702ac7024a858dfe370a53cc37920f929a61bc905e94ab1d6c77a4a5391ae3b32522c8e51bf928e62e58884946f012465840f9807a03e2188c0a306210c3e051830e8627028c18941c78142071a0e5c0a10395072605081c881a300ac068430d81460c32107c02d041d08460168210847f00fc11f44a38082128a252c0410949122601784888ad302942b4456b814a15aa026c0290099122e017848a93970af44e54a2d806e382225cc049097115fe056857e81c300cc07040e38066038a072c03301c90cae055832a865302ac194432f81560cba0edc0a903b5078605481e080a3010c02841e38152078a502c2a71969077605481dc936f012464f4103808a040a083c045020d04160228104849b011c1264249808e0922084c0450211039e01980e6865b02ac196422d806a08b20efc0a903bd092e023824a849f011c127449b806e126a115c0350455089e01a8226845300d41144225806a08924d8c0a9205926b6019907892c314747dd43ed806e0fb23a8c5cf01e222145328a87135a28141b38363045e2194731875092131bdc3808703002208444848a7312ed24fe2e78eb09263218c19d820f0e2d1f360e2843888a70624332835f80ee0fc213fcdb915163de213ec27d15f22cd420a841701360d7c229827f064e379c3bc8df884ff2f741af827d08322f8c57c8b35082a105c04d83f304fe0dd41b9844706d22f7c5b18b9506621f345eb87e7126229ac5458f9c926315c44d847cd8ba222145348a6b15161f9c7ce427f97ba1f345ef845304fa10645f18af9166a105420b809b07e609fc45c8a8b14d629a461d8bd90ee621e45ca8331145909fe13e841904fd1f365ee845306be09f420c8be307e61df44378895172a0cc43e68bd70bea177c5b18bd301e20d8c4db89d7151e3de23e6c93f17b91b8679588b888a71b845ed835f04fa10645f18af9166a105420b809b07e6114c5eb85750f9a2f7c4988373088e0da45b18b95066240344b089b1936229a41b1888501e217245e986930de524c657c8b3504fa105420b809b064e10645f183f312621fdc7b48b35156e1d543ac895f0fb62f62498c3d103ae11aa3e6c3750f1e16be2f8889488a709f420c8be307e6114c1ba837317be2d8c2e8888514d229ac54587cd1171114e5ed827d08322f8c1f9893117c221c4434887517b22f7c5ca87590dee0cc44418a6d14d2299452a8a6b150e28e454589ad06c603a43e68739117a12742d7866708a524c6370832717b60d7c13e841917c62be459a8415082e026c1f98ab7146e2f7c3e688b9151629ac534893117b21e14442895f0ba21f6c5b183d11477074c23549318d6e24c251bc27d08322f8c370832706be2be459a8415082e026c1f9878f1c021f3445c8a8914f629e44af87ab113618ac3178bd50c3e26262ad854d10b9257e42b854f10bd1f3613e8bdb083228ca370cbdb17ba1f345ef827d08322f8c3f686e08f9b0d7c13e841917c60fcc5998ab515ee0dd44c4907d0f262f4c5b1889501e221a443785f117c22e545eb83311f26257a1afc27d0f9a0d7c3bc8b3515f2105c6f384151a1e026a3e6c27d06be10645f18af9166a105420b809b07e62f743e6877310f22e5419887e7145b12bc504c74f045e39ba3e6cbd90f9a2f7413e841917c60fcc5ef89ab8fce22e44d3ca8b134b29ac5348c3a8f9b21ac3e6495f94fa2a2c62588b8927f1f9c50447cd91f22f5c13e841917c623dc5ee88ed17c2) (q (ReplayFast.packedGroup 6 0x44fc4428b12993f327c19983b5221e43d68108a7d14ee41b467790f4a21f2ccc55a85fb06660ed488788bb15162a248368edd1ade26ec1b189270722065431b912ca21f2bdc5998ab50bf60ccc339913f22822f4c6b7910f16c5450633b867906660ed489f8a7d14ee41b46778d1506920e441c788b90196439a89fc6770cf20ccc1da8927113a18dc6788c6f18921ffc45c8a8b151241b44dd912d072133c61998cf0a27b424c0684c9f96662ad455b8b350bf62f7c89d88851106174461787550ec21da45b18bdb193e2f7289dc333076a299c5328d6f1a3e26ec68a892720420e4445d86370cf244b289cc0b10b0a16ca08bcc6f022e312289bc32510bd44d63fe8fbe822f19dc87d80590c6e41d43684001805600a40008116a2671264395513197be21dc609512f876a2d3c5998d1110ee2d0a896c333217a0d2448c80b312ce052a2c5c00b001e162a895c67700b2071c368512983221b32893cdb1147d33c685e82ad19e2268a64fcd750dd21d0407f80fd193e202c00d8044a24b321c4b84d8d8d0a3632891c5430b6143ee33b90fa87630ec4890cba5223f21cc5ca511d8eee1d0288dc0b106c544663fe88b6a22f12c43a943b187624456605911390e62f5a888c7e7180d443e2f38d53935e2a241b188bb01d2354a886ca5714521c5a6bac5e51ae9442e3fb8c1aa2131f9c6105107813e028c1315105827a188a881c2d905c60972880c2df18e143fe6dc89bca0fb0d8c800907d01f143f62f285c0a1f7016436550ef8fce3042868c19506c542862f184ea860320c441783012055427e2a8848309fd40d61d681bd08710ec619990eb21422f8458b8b5315aa2e346158c2710ee30543b38d1111060ecc1d88a671b32427c33386790cee19cc5f8903521a243ba84fcc2717c221dc60a876718562b545a98b17213d43e60d38466a1ef007400c8046a1eb0d240b28390a1e71e8c28687a8a06b1d9c5f88a651a2a2d4c58b88b90816246c4f4903521df3c2460e50a1a142437e4398be2a14321cc5be8ab516662bdc5ef887117b21d9c688888307660ec45338a651b32290468a90df0cf219dc85088b908160e1c62490ef18dd43c63df8567105d43be37c87b50f4542865be887117b2082c57b8b33156a4282868c20b0dee295440190d0a1431be43ff90a0a1bf21c486f4d1184161d9c6888faea1db082c38e50eb90d243a64368be0a1cf0b7c6cf50e58aa62582870cce321c20e42871c7e718b143864df8a8ea17b0ccc85e50df97b22bdc5998ab50ece427a86ec87117b1436e3ff88b8a1b321cc5d250d7a192282c86ac5891221434e1fc8f84a1a31c64624851718dd433e20688baa13f082c37c888314ce29946cc8d1f1a2a1c5c84f8faea19b2d1c5858c70a1971d843fb88831c2b385453250c98e0a431e2c38a0aa18b071c36950c39ece22da860c1b708cd42fe7848ce90e82156c0d886b0a17b0ec485dc207068d42e62c48587028a313285bce17147d42d645b89fb21671fdc60c4e19910a157c5378a250d95284e4de8a131c320e3a858c409207142be4928a8ea15b08e481c50ab861610da854c40906c5429e5058d2ca14b172c851c88514ca345470450a18e2e31243da8c6ea13f22ec45b87fd0f6a1edc1d9909d881a102c638509b81a2244c4a85097a12e382284cceb116e9425e545833912e542560a38c66a127253c4995091814a0284368508f8662282a846cc0317d219a45fb4b3d967a007400c801b1421422e82f8a6695cb0c2c57250898dfe303a843c01113c142164348be0a1070ce450550818df225ca821d043029141fe0c780b902c6052283ec9551ea141e64348bf0a0ef282c5445075838e41ce48c896ea0bf1be4505505d8dfe282a4f7c91113dd416637b8a0aa0a32e643348b96a09b2f5c824cbd50cd22f4a821c82d18912ba61d68ae8a08341048218bf50cfa2f9a821c66d0ce62f92820cc0d17e619a4600503986720d82819cc090c5e2ff2818c54d0aae13a2817c3f5075e10da816c5cb16fd40ae2b3856518e1409e5f68beb0fca1e8a267c4cf09aa2162809ca61144e403e442900b9ae239d2802c0f10b6d3fe624086269fef06b40ae4fe3981a18bc6004fcb982e1d9c5c74fc585e60bdc0fe4fbd848e1d4a7ddce7518253ec63bb87489f3b012402285c29f3306c40834f938aae12e2746c6ff1d193b367048ecc9df73bec7b5c7b3182d3d2e6128c1f1e5b1f943d04f2b835a056a77dce0f182d3bd637c8ee98f661c52766cd231751398e5138e0f8df21c52705c7af0f663042704c4091175381660b8b8f1e5a307a357c0950d651aae35780970d5537f6049808f0d6537e624a84e2963b34cc58e4de7836204226e1c7650ed2304a6dbcc030ba22daa6d3cc030c5e2fda6aec0f116cd34ce6998be70b9e2da2699c5cb0ba22d9268dca630b9629ea686ca110c5e298a65ac92711361ef45ce4cb18e9613243a94b1d98122fbc2e68b70963300cc01b859e962b2e6c5cb85cb17452c461da87bd15da2c366d4889c961301d40ad4b058092011c3a94b018dee2bf611c8af994161cf457ac5ad06c908960fc822495e31da44414aed8416330a574c33304160d1a112c2bd04492b9619c83f504720d8456fcda5086d2b5e1048cbc92630cc44984abf8eb63ef254bc75d1a352a4e3ab8da6950f1d646864025959e) (ReplayFast.packedGroup 6 0x1454921c9db091149061ac8972a47f010491f523d8fda3a4445b8541008222e491e819f0eae1bdc3de91ef105e3efc48d89f713d2490438a8a2f14fe226c28886bb0ad149062a0846f0a1e128c33985689d231fb43ab86f70f7a2a2c5448a8d12ba3b646b78f65197a1c5467d8cf31d22226c44e91ef10620ad40f3851505aa05d46378937133625f41868c55041d48fe6379234a47b1fb43ab87bd05c20b5c6798f29106148ee64985bea473239c6d652378352040a91ac5412467067c624523186c60b841b2522f81960cdc1a4522d8f1648ae02784e698d71bfc63552298ece220a913c62b0cce1baa912c01b003a0112911c6811ba948863bb8854a43f1a0445b521d8afa1bd290dc57b0de948662be8854a3b73c245f851af864a216a8b2c87322c9469e8ed91a7235e2e2290bccc9069148563b18b8483db07b410851a7a3b6469c8d7920e9a7f34fc53b521382d218ea908c2df1891483e4368bdca41b21b46a0520b83de0972903c2c50655469e8ed8409234e481a904c7bd105d46968d28a66a40f30841da8d1123ba304223dc47b18d1481631986352139480e6d88194a40329dc4eb860ca3ff26fc54151fd83b21bba8fdcd3f139d47e63b28f58943b287434451dba1d6476c8fbcb8d10e62df28face6b1ba627ea8f9ca2f12e147c67b2882ea3df029405188348817102c3ebc7f511711f563ea87d6a3db441c1058b42923b47bc05480ad123a1bd28edd1ed23b6479461351ef815202b43794f5984163d628edd1db15e147b68f08c22a3d7190c34586eea3d315a48f3c06513f947964398bdea3c71eb438a51e190e62f728efcae917ed477643b8bdca3b7299468a90e2a3b3177462951d78e7221842d851d5a39a474451f91d38c6e1f0c44d51d18c720ee444f51cf93ba24ca8e6c3b723971f1444e4e9199e61ef47488cbca393220c5d151c7856e22728e2c3b71139470e18387b18f6220c28e0c9db18de08247f251bf917246f63fb8b9ea37706dc51286ce925b24b449951b9838a03428dbc5670a2e20ba8dac0f5122146ce37b8c1ea363101c624516da2da07228d7c409234d46b68368348a35715a441951a9819204da8d3cf79076a2a248d2cd6f04b5468e6d48926a34335bc8cd519f9b520d228cec3b5233722743d78bdca333160c2d851979ade354a510c92714421b2a8cac3b504b540ae052902aa32716045055191845e33ca8c7c77b0e8146364f284a2a31711ec252518987f23de28c3c5e318a546161fc90ab875a42aa8c1c3f9117546062a5857ea2e345c430f517f929e03428bec7f7170d45d63189174a0e71be460941c78d9a1b2c0c781c70ace41ca8bdc3f922f30eb43e651778e0a282a8bac1430c1d45ce3fb8c1ca2e306b4313516f838e45b649a896ea2d7258431351698da21444366516782f2030c070515ba2b622128b2c8771829458e3b082391106318c81c516182f2030c0ad84810a3a458205cc0bd0172282c3cf8396a2c3025c27f4ef986663be28afc7e717f545763b88740a2b729bc51290909df30ecc77c51598a3231ba8abc7e717b94556100834a9c9b0ccc1d98e4c87130e2444242ad876e2274156838ea2a710342058c48a2a3102419c8c7c9e1b1b3436581c70a2641ca004c009172a21b4786514f8f922b5a854c33921513c360048b951e1a2a2c6dc8ba316ee452e8a788829e1b00247868ba687270e3c1c9834102953c365d18b951736452c70443b19e1a0ec28a7c76710ee2e728a5cb770cce19cc5cb833908123c245cf8c658ec208e46328882a18b0ebc3e64d9f9652006400e801b14b933c63d98b9c876343ec7df811712d2144c8624009876200246cf8cf09fc721dc5f14cf1971e2f8c7f1892714fa41b45768cf0a277172c5f94d9f80120ec489d8b83170210246cf513b876244ec8a5914d90da2f5a8a5c3b518123444601914990ee2f5a89dc009076245242048d9f157a2cec89d914b17fa21b48a4514b910a220c2e587550ec22f9485f8bf8a29310245ea8d9f8c5e19b44938d45117506560ca80b90295002600483b117c62e3c6cf886d1851451e4368be2a28b066c0c88118a287067c3388c48a2831bdc3ad87189b3f2f8c1da8d1119e321dc60b40098bf60ec40048b8308122cfc5608b0306660ed46788a7d14ee41b46778d1506920e4445c88bb1b46059405987ff0332367a897c82d029533c619983b5124e227428c8cf10c7605a40b98391069244b683689bc8c7718ec48c8a16928f21dc60140098bf60ec42048009128e2df2873c01b1435251e5528b2306660ed44a390e711762a2c544906d1ade26ec7d78927071e0aa40f48637220324cc4bd90f59cea0842873c94715ce2c8c19983b50cf219dc87a8a7d14ee41b46778d1506920e441c788b90166439a87ac6770cf2251c5738aa516460ed4493889d0c6e1ae487a888510da2e2a87ac33314ce299468f89bb1a2a3ebc1c788b9056e4402868c0b301a1327e00d8a608013327c4a3886d0011251e19983b521e900262fd8333076a434453e8a7720da36e46778d1519d60d241c8838f19c622e445d80b30cf2052c4b2894f01a21e7c4b98947001245045a7910f8ba22212868c5fb06660ed44938637225e443c45d8a8b151241b476e89bb19d60e44868912ca21f249c88786b902362b4289fc56b0da1443e49386b92276)))) (q (q (ReplayFast.packedGroup 6 0x5c00a801310f621dc52e8ac7076a1ef482552d78026005400b8a6b1a1a3cc496e52cfa5ae2b1a894c873156d30b623d8c2ca047111c3774fb58cea44a2797c0f70b6530b600a8013002e2a7c037806d00e2234c4648419083a239c46d88e111ca30b45358a61004a29d443b8ac71e6218ac3118d0c88f711ec5554e658ec63992555caab10f62ada732cf2f1101272648c89c3079111ee00b80150026408c9668a61083a025c038847b14f648e435488cd11b6239453580250afe27244418a671ade005c03884ff259e3c524e4c03700621d543ae8e65159511ee8118fb508f5197e2f7813288f7168400b801500264b34530841d08f63d8c538865f11ce1a6c466465f802e00540098d1b110911ee2d08017002a004c9668a61066210740c5842d00da00cc018807125b22a8c0e6847b119a199c34d86a50362346c098837314362724535887110e62b1c32f86f90ece082c4438a671e1b366468f8717068e1eac1d588b09393004c00b801515862a740138d0d110a299c5378db91ade28947ee889f11360ae4786447b839a1684198841d116600cc0188017002a004c47388db11ca23045618d1b14d600944428a6714ca35bc50189b9139216cc2d880e901ea04c40da8373027a286c23d8a1502ae2844686860e88f7347c6b78a9d152a009c1da8faf14164754100847a93930734198818b085a00cc0188017002a004c3348671142227240748131036a0dcc0ab8a1b155e2c4496ecac725b721dc53a49c9953a2a54013923113920d8a96cc017002a004c9668a61066210740c588b3085a2a7454a80270b9e03c4918836325b2233447388db11ca22145618a6b004a299c5328d6f13723ac433889c9926a3efc4e491d508254b66333869b127e2b0c4ff8a6f221d4b364368ab6a3e71d948f94fb5a0464b3420e8095012e23344728fb510323c2455b4fb5802e00540099023083a4b3446688e5004a238453088db14d6239c04b80711a3613fc3d792cf1f694a0604a9280a59b005c00a80130d4a1aa49665023a0464b5e43b8ab6a5a3321c5368c3ca5931d7c964523b9106295c5325023a046203c20d881305da0bdc00b8071013213fc009801514961bfc0128ac70f5a2b1c00b8013002a00943f1923b118229d4436887314c221fc00b8015002600945258ac70eae00c401a8a6b1afa2a9c140837306d23cc4777887d0c562c642f4806d1586077436284670756412a6bec2391afa2bc291dc017002a004c46688e711b6238453592d114c1408e04d880d0ab2153c408923b002e00540098a4b0fc601bc038902310e21f7a941c3d30741408e01b80350e561bfc811886b15a5408e3aa803700624a0c271873b0b92408a969c41911994b365088581157548ee04d80151022093c00b80131496203401285550ab2156c0368ac7259a2b4c47092d3119a48ec20c815aa5a723844668419155e0ce43ab8031006a4b2455383750f260a1a966c09b002e0054009880d004a2b1c2aa855b259a4b4a96ac3cd07414b4e00b80150026233447388db14d64b4679892cf802e0054009862b0c3e3432966c09b101a01c40378811002e00540098a4b004a15542ac855b153e01b420c88c3155e30b419c92cb24772a7c00b8015002618a4508858114f629d491d85c70bb6040a965c6ff14ae299461e52c98fca1bfc6ac52c785da0caa81ac3f720694b162068f18a587236c64952c18bde2a8a95fc43b02da10da95ec8d911914aee3f98677116d4ae6181900110614ade12292b586360bea959c68f11994ac66f08a7ca55f0ed48255283802e005400987710f164a0c52552ad841a0eec1a352ab98de4aa662492a7881e400445c52a5900e4472951c58120bd4a861ff8360a53f299468a8d72838315ac0e086d2a52300c401a9290a53b2b0c2be84eaa5371d9c10592999d5a220a94bc1ad07494a5634c8c90a52700cc01881cf035e04c2938d26f24e2077a948c32705154a3e407880d01354a363a4874f10160922945c6fb0dfa31a2944d28900492c365868348a5133284525528784161d94185925113a610da942c13b026e068c0ef518189ce460427552838472286a940c097103149fe4708a72a4fb106447088cca4f71ef4012527994ae29da93bc5530c4d49d62fb8132a4e706ac21146db83c6076c36d9271834a2332937c1a703bd3d561068f54a36b08e438091b506c949b603a80730fc149ae3c684eaa4d3127c2508c4ca4cf29f444e52658afa13a2931c47f0971498650589aea4bf2f441fa8bbca4bb0ea415f83f0a4b70e8c15f83a8922f0cc43ab86f714aa2afc11c8a29077e32fc630873b06ca0d840cd89169ddf3bbc417525985b607bc14a525786161da441a5255877e082c9284fa587fe0cc47d28c54a4a71d9437c87e70e2a3f846cc8a4ea3e71be48f98f58a38315a48e089f8a3d3227444d83c3078214448f4525192ba41b4927c717249b218c1a3524b834e076a924c5090911491e8f98714a48b2d0400d801914c5490631186290312147c03c523d878a1f2444e4e918dfa0cd45054ca18f7a1bdc3ab87ed1d2222dc91e8739131a328451a8ed9005e14546cc8d6f14a232f444e91ef105e05d415a806500b21aec4fe8568a47b1fb474888b9116e1d5c37b87bd0a8248f45288a4f12ba3b646b7871519e6226c237924513ca128c2d49240a48b) (ReplayFast.packedGroup 6 0xde099926f0b8100d60138ff7154611ec559806d006e00cc0188017002a004c0ef803515b60ffc53a85db10e6167c0998a6b0c5603a47cd40718ef21d2a01acff71546009c01a869f156e01b401b803300e2176c43986610b3d2a761d188d507e12a56499897b042100d689480349423150439c403588f6009c03681df1fee2a8c1a1806f002e00540098a6b07e22a742f2847b15660efc0138ac31fee2a8c19880330062005c00a8013026603a49668a6106c626bc76e8f631ade347c4e98a71068e10e4442888314ea1b1c45288770e222b1a013c06f00da0d0c23d803507e2009c56d8013002e00545088a7b0d2a2a5454ec47b156601bc00b801500260fcc1fa8a1525fe0e8254ac47b1566004c00a8017006a29ac7fb8aa3142229ec2f0802715b62a540748c2d1f352a566a68ab681373cdc4e8402788f62acc0098015002e00d453583bf1fee2a8c5088a7b0bc20cc454e8a95006600c41ff802706c603a409981b70872274c4e7906d1a2a0d2445c8da325d602c483e4027877e2a7454a8027135e3b746b78d1f13a62a2c62a8e1b068e095c21c88bb1172368c15b851902de0b640c98c70806b026c56d8013002e00545088a7b154e199c23d8ab307fe3fdc55185e1066200cc0188d2315162a3c76e8db9124a0d8c1b080e9026606dc21d8035110621a45694aa788f62acc04d8adb07fe3fdc5518013002e00545088a7b0bc20cc455380e906c63d8c53885bf0962292c4348a61110630f43aa92e1159d2a9e7fb8aa30026005c00a8a1114f617842e04a9f85f210a204dcff71546004c00b8015142229ec2f0869511b223244668aa705f221a4530809b153e049407f92e50de52a7e2f08a9f006600c409985c5039e26da04dc2f91fee2a8c0098017002a284453d85e1066200cc0188137252603a404d928f06c620440128f63149629c461e4aa788f62acc0368017002a004c1f983f5119a232c50a86990d361a3c6e34257877e10da01ac2fd045e00c401a875504ae0a145535305910a36bc21c4e4987ea3922981c5a1066211ec5598017002a004c074810903520d8c0d783f526030e8c50a4a1194222ada97fcfd511a54bde37d891094233fdc551833108f62acc00b8015002617ac8948a6b077e2c64315863f14221604436887714c22b1c70d8a7d20da36e44b983470e1a220a7fbcff715864bdc0098017002a29d4315803700664bea97ec8bb1b46287297bcab71fee2b0c00b8015002600dc01992f7142218fc97dc5e90b3d4bde7fb8ac3002e005400992cd14c20d0c97b92fb08f62acc1ff8adb0026005c00a83f5142a0fcc085806f00da173c53d8d4d10e648dc1f883a2a5f711ec5598013002e00549668a6110e638cc53552f991b2232a97bd2f925f64bdc56d52fb802e0054009847b1566348c65b83bf10e629aa97ccff71586005c00a8013066211ec55992f715b619f453d85d510e629ac8cb8e1aa5ef3fdc5618017002a004c23d8ab310e629ac7cd80e901e2353453d52e58a9e026a7fbc013002a005c7fb92e4a5eb19a449f4ff7802e005400992cd14c2174423d8ab3077e29d443b90129b8f3fdc6e3809a9aa70ffc6a9447b802a004c00b847b15a64bce4368a74a5131dec94452f191ee1e3444a447b88f62aaa977c7e7195d4b3e1248752a55712bc3a9447b802e0054009847b14364aac96752d7910629b46438db4a5574aac96b52ed88e61222975c41106c606760ce88baa5d31f1c87692e78a2a226a955c7672397472c7105291816605228e5c20b06621d9c4418a671a3e0d1c44c89e38df24a6a23dc47b15b64b5c4f192aa95970f148e54aaf882203b41b149e38c56005c00a8013252200944f18acb155d4a764428ec30b692abe01b8033002e00540098aae959717a455b49e38c560cc401b8033002e00540098ac314ea21dc2cf8ac70b9217bc2eb8c3b1942296c55d8a65159619cc0788d1518c226e43bf88b711760d9411789e2a52318ac1988037006600c400b8015002600d4193879125220a141b9822f14b64a745328c6106ca03c453d8a750bae167a970c037006215f42ee84eaa5574b5c23d8adb006e00c400a803525d20c9c9558ac30f2215f41428fff09ca0bdc3a3824ea5574ba495585d115461e4497052aba5d20cc454e8a95004e22145338a6514de35bc68a8c61144a227c44d90211fe643ec1e287ab25ce2b1c3e392aaa5d3005c00a8013004a3cc4563889700de00dc03880350f161f7c395529d806e00c4442910f0b924a72973c037006a1e1439552e5a5b229aa971c13d07450f2e1e5891913854b861b99290a5b321cc53a52d7802e0054009912914d530b601b8033002e0054009862b155f167c53a4a138a3218ea23dc017002a004c616912914d611ec1f984190836107404d86a70d461a645088d0d157616040098015002e29ac55783390cce2a7454a802725ae2b4c437886b14ba2b1c1da86f912e6284a96bc013002a005c5358aaf1a362adc00b8015002621ec43b8a5d158e0ed4807447b8026005400b912914d630b423d88cb11ce23844728ac314c2009496b85fb0d3e346c96c8a9d002e0054013801314ea21ec43b8a5d158e1ef43b18f31110a412c31b863914ce0eac1e28d9914820e8451f828d1c2e398c37c87a7195e4b7e29f92dd88e213da96cc013002a005c5358aaf156e)) (q (ReplayFast.packedGroup 6 0x16cc6cf8b550e2a1c642c285831fba1f243e3820518cd40de37b935f0e324d6c0ff872d1166168405580a704162c947c58791169a24146798373206d4d864dc8d1515ba027454d85b10b6e1cf48eb85850b060b8c4008ce31222066c7a8535f9372027454d848723323e9c2db873d23ae20046445353a6a624727dac10b168a3a3c53289b9116616840458089011a2d043598b351f6a4d7c2438fa70b6221ec2c091670c462cf29afce8f14de28945328d1514ce36646dc87590dee2b7404e8a9b0e2a1c6415b887316aa3a5c6508fdd0f8e2b3c401806518de27f4624935d8bb644fa7dacb451d1e299c6cc87590dee167c43984871dd22d5272bc67315ba027454d8e8f14ce29945378db91ade34545128fdd11363a5c5678ce30f921f1c4018fb518e1339e45985a1011a022405480ad0dda1ad42fd86671106299468a8a671ade366459a8ce71cae4d6e43d8b289caf395c4398b54a6b31c64431834a99cf173c5908b350d6e02ac054809d0116022454d808d19ce23cc47d8d9f16aa2d343de923d1176227444d83f307560f1c230863b06e64ba45925353a6a24d4c5aa935914ce35bc3158e1ea6b3299468a80ad01521bb43338d90a6af13a493184eaa6a7299468a9353166202b40548f9511de1bb45a686670fda4d561ff88bc9caf299c6b78e56a6a723cc47d8b5519422d329a8c75911054d3e3ac888314da321c679879116994d36193885687b30f641d0534b8f5a1e8257ac86515e94d266da8bbca68f0f541eb8078a68b19cc45b85b10a8612923ebc2d70fad4d0e44d889f0f860ee451f51d7997e26e48eb534186162bc46808830a67f14b40c48078a1ab161c86a50438c2a18340cb816920854cf64ae906d249a1c6299dc57d0bd21baa99cc779266f09143a5533589561d3a999c41d11994cc646d932f90264cb620d88caa6573c2467481b102054ca6193885ea64f4c9c44f93058d7a1ae4982532794fa2a0c6dc8925110a1b0421c53259172368c2ed82d918913f1e5e78fc717754c8e2be88fb0de94c86017802d0e394c7e2558048a63b1c3c926531b987632347354ddb881231646ed8360a4ef49dc3114a5b9642006c00e801914b54c661988360a15b06140704ae596ee2e7c5d08b9315ca2e4270ecbeb215a2eb2529ca531c3949061848c70a33311bc8cc401380264902912c01324491f5600987d4a1ef004c87b4091802602426fec0131bf9023e009808e808b004c02240938026024a023c013008d3e760098f9c8093004c0244b0580262c1232dc0130cb51f6e00987da9fa3004c7e84e0d802638326cec0131b3934ae0098d2a98e7004c6394079802601e298bc7e30f413fae6b78a0b113640847f551f1a3e229b298ac67d116d4c4e29084fea6231dfc3a7530f82f6056a7d9c8bb1516172c7d9530d8f7a32f2985cd1b11114c2629284e4a60f19f468b5303830607727e9c3311fa6220a7cfc3691f3d48ce29b9232a6030efc45252ff8afa1ddc27251038b6a15042d94193846e440c39d411581de16cc0c98114a5cb08241018c66a5c3081419a834aa59b03c408a52c18f1e2252949c6951e11468e8d18cc29eb3299c6cc8f58a1a719f4869528f8a7215a293ac8d7119549c63e483c1113944a633e89fa9fef20f43784ed58ec6222275fc3bb041a0d3258cc3ad06662afa56dc68311752b4e24480cf239d2b3e3428dd4958732840124abb88ca118442888fc956716045594ab78f5a20da559c67d0b652aae2ba8854954f100c6384aa38cfa22ea54ec8d71199224e2c086690b65176e0c88193117511ee2aa84fe87d3234c42088cc83e30c2c1df8ff480df35bc4e8403585c200d2036c1f103ce0d1a01ac2d5086d00ce76a85b480631b4c29b856a804f02c4633401790f629d200ad05d14cd004e555847b1566004c56d83ff156e005400b8a8f124a176a00bc035157611ec559801315b6009c69b8ac2802b00d455d80271586004c56d847b15663b745458d36802700d40138ff715460d0c23d80330062005c00a801307d22854567806d00de108454e406f95a611ec1a180270026005c00a83e9142a2b3c0368ff7154600cc0188893026601bc098489395a602540098017002a0fa450a81a9154d01be449806f11992b4e23d8343004e004c00b801507d22854567806d006a3fdc551803300622a76084927480df01bc00a8095035a3afa036c06f00da077c0d281a1153a49c2567c013002e00541f48a15006a2aec0138ac31fee2a8c23d834300de01b4019803114c2172c4428a6514e231844928ab70bb60fcc53a8ad30266077c0d08acf07452b4e55b8013002e005453a8b1908f6009c5618a61006a2aec2e5888514ca31841a1806f00da4c0c45783f08bb7009c7fb8aa3066211ec036803300620d8c07485db02652ade5698ab6a17708d41b04f37877642ea6e3c41f074130b61dd8347055e10da569cff725812b3e43983f08bb706dc0ef81a50342176a563c5cb077a070c98243e99fee2a8c00b8015002629d42f78013002e005453a80351576009c561886d14c2172c23d834300de01b41c283e915660eb41fa803515763fdc5518033006222149828a65036e31849818132806b3fdc55185e500692a9e03780151d7d176e23d8ab3002e005400984391c920eac980403588f63fdc5518027006a03fc03680310066) (q (ReplayFast.packedGroup 6 0x17b61988aaf255117662b287f31ddd0ec659a85ef1a42042c9c08a6518c234545338d1f1ade3664046808b01124df46cf8eed16a216e45a085ed16622b7405480a7013a2a6c57085d906623c941b98b2504163f4c1a580c902e2167c0998873090e03a45aa871d24620d8c91e889908220ec2690d38114ca31845338d1f1b320234045808926fa367c7768b510bda2cc42e48d21166a0cc47928373164a082c1a580c90b3e21cc2438b550f661c72792c0ab0152029c09c813b01d24e447928362a7033bb45a885b91682443c5908883168b4df47768b510bda2cc438480690eaa1d9c5928373168a3a8a9bec87b16694dae37c87ad0ec607fc75347378e6e26828aac02101c13ed676d88bc9f2b3c8c45c4f8789d211fc24d4f6da4d6498c2744f1b85660ae421e45138a32144c3694ef78cce3c22779c2b1061d3b9637c8ea69c7335bc72a4b45968a08aa6b9c6f70e75229e11681fc8d9318bc70f45ed8bda2c9445386c916a24a7c91449eb8f8228fa474c3ff0dee1d6c11c8fd70e751b2643486c8914f1be43fb8b490d921f8c4538ef313d5229e2dc86c91f2a17b459283ff085a22cc0458089011a2d443b3888314e224944538b4d120a0c2c21b83ab11621eac43a929b1b3d229e2f68b250d9202b4055808b0112023443a8d9f25361eac3bb88588d932d543d986c916aa17b459283ff011622cc044842d08521be43708b4d114e22e45448d6f148222743d183ab075e0a3471c48a7916616e405680ab0fc61fdc42c885b16921dd448046e18fce1b847f046c98e1201a403587e08bdb1c2405680ab00d201ac2f68b4d0d921f8c4538b510f1e217442c88e90fc133163178d4711d52d1605580a7051607dc144491d85160a240fb822a914f17b45a686c90fc621fc4538ee491d719b469148a7885a22cc2dc80ad01561de442e8859114e2402364c5b9168202b40538eed16a235cc5458db9110622143aa87590b92172c5a484e909622ce22f6ceed16a230ec5328d1507fe22e436485ed16711b262dc8d37168117b63f187ed0d922d222dcc0ad015223ac5aa8b35198a24742f486ed0cce16e45a888df11f223d42f68b5916622d345a28d23151235bc62b937c8b732cd42f48cc5015202b437685b9011a02245ac936b0d6a199c48e8f1b169a23ec5988ef709622d247b68f869def3c6c5a68b350bd202b443b8b4511d62d5405384e309d2121c3aa8ef722aa220a78dcb350bd2331405480ad0dda16e45ac8877168a199c78d45b991d62d540548cc5015a2cd42f486ed0cce2474053808b0112023447188e727021a3c5a68b31167a16049cb849d272a13ac3aa888314ce29946b789b90b6216e42e780e9164204cc06f8d9f18ae3ed29cac91d11c62d349ca8b34a72f24744718b4d015a2cd42f480a709c64e56243849926362d129c9c16f08714e46064834901be2ca29c7c5ff0f414e361df938b86620d229c0cb35167217549c053898c6a18cc6374cc5966a18fc662538791764e160cd85b2a70717cc3765241860649023e2c7c5061220c29c0c0ad01522ce42ec86950dd94dfe1f98f7ca6fb21bc594537b8fea335a9bcc3c10f8a412a891c545224536364dc8d151b194dde200880311714dd61d7889ca6df0f0421b53698a6e151441748eb81524dbc056891d11d62d4446c88ef26d2199c48586eca6e707fc65e537187fe31f248ec90b12394dae05680a926d61bb29b7c64319894db63b48ebca6d32d649b48e299c522d129b5c68b15c22ce29b4cb4d1e371d8c78d53678f5a3a9a9b2c2b3086d365e6438d96a6c736647354f07893a3c1a9b0c159074d348666285d90b9634829afc7b30e2d4d4e1da8348a69f0efc1a451e7a3ce15aa622c7bd188945565338ee99b323ba283bc06f087140de0ac86269f6f02ac0548e2a9ec3282c4d78c7c9e4f11a420c83ee9caf160483b8aa299cf317c1244ae181522b845a48e570b9e172c59a8b21168224747b08b451f6e339c3b18f27169a2c9499188ef16622d543d9903701d23e949ad50378152029c0458089011a04e4099836f0192367c19883bf16193d863b88f609f4f0cd48aa4f8b881e1fd445e4f898f56216272bcae11cae3e2c3aa888314ca34545a48777169a3edc7c489fa9f17395c7db8f89168a02b4053806b09d213ac24e847f093622145338a651a3e34544dc85b10b6e219407488bb1f1640145904f8b8152029c0458089011a04cc09c80c901be367c1a5820b07fe2c941b98b309f1302b405486670ce61bb45a04ef1827204ec06081089caf2b845a487711ec22cd2570c5a11f122b8481b8a65269e395c7c58b349caf4d3c5a28ef126a618ac7ca8b411cae2d527c5c72d0b423e2c3c18499169a3e9c3f691d6a69f172c59a8b4126a63ed281bcb3526a23ed643b8b4495c302b4054808b01120234333867d0ce62cf45a08ae10dd93e2639680ad014e02343aa93569de32d149a98b410ce62d149a98b410b963a3c53289b914da321c5338d1f1b3236e42d0808d01121d6437b872d013a022c54d887f1f6a2c8459a903726be032406f8d9f1de24b849b0849f09423e9c2438f8b0e32082c5928c89269d3bc69a98b410b963a3c53289b914ce36643ac86f7015a02ac2db8f891f4e1f8c3f684871de22d329afcadd0152029c04e808b01122a6c04681330b3e03a443d8873090e) (ReplayFast.packedGroup 6 0x202c99c4f4d814a48ca793c04124693c1e23892489dff031491b4eed89ce152c2754ee380ce006c00c801d149539a62ab8e689d2721b49068b7d17562c445ee4e698ef61d22714c0670036006400e8a7299a7343c5ac4cc780ce204451b86050e9d2d660338019003a006c582460580ce18125aac01b21ed019e0338e2896a3199c7044b4d94ce2d2668f8fae96631da437f8d7c965b29943f68cc6964b1d846da4b218dfe1cf2529c7f711792696403915c92170efc78245b98cda18bc36543d98042056a1d8ca7d1e2903b66379232815b0ed458640ab8cee3752054c3b51139029e1ff9318813b1dc43a5408d95ea3ac2045ca2f14fe387a033ceed00cd022610590ed13523eba035c5cb1125019e2dc80671eed01a60fc822680cf0ec45ac80670b72235c5a68069164a2d440768f59110501a62dc8f7700d208bc5a8806b01da220c5328c61013a2c8405480a706620d94074890b027101a60568b2d00d62d4407687090156029c0458089011a0a040ff8a53134a0fcc0348d9f139640a47e940698b72022c0348215053e0f62529cf910b71269605380ab00d60a040ff85b916a203b44418a6518c2299c68f809d164202a41b180e9026203241a58f76815b0ec45ac80670b72236c5988b5100d603b44418a6518c2299c68f80ab014e3d3419c8361045e0a040ff8e411eed01ae2dc8f7716a203b41d88b5900ce16e446d888314da321c5338d9911ae2d3438480ad014e0d0c1be89a5121601ac3bf8b490dee294c38a84870fca2d1666984e294a70ec45ac80670b72235c734406b815a029c0358b44934b21cc2dcc06716a2027459085b9011602240468b5514a6207c3de890726fa367c4d2837313c62c924d2c0670b72294c40f890716aa1ef41d88b59015602a44d2841908c20eac8238a5318762d424d2c08d011602249be8d9f14a62d543de8b51165a0ed444e89a514f9294e5a68a5316a939de4a880d094a71ecc5a880ed1106299c6b78a531139389e2f7859e965303d41b24a5387622d6403388e516620efc9be8b2881db2d441d88b590e1239da033cb5107622d6403387550ec6294c076406796a2389c9be806698974ac444e4b4181d233fa033cb550f66022c044808d1b3e019c59883bf166b411c441492b877e4954933406787622d64046808b0112367c5aa809d1642019c1b98b25125637ba033c0ab015201a40338f2708d524ae68f8d6f0f660ec45ac8aed1256227256ec3f51d252b4e1b785ef01be32ea54dcd991a3e493a076c0ed169902762dc8b4115a62d2404e8a2f14da3bfc2e88e8e85af10e421e82d7061d06ee20c88ca813b389c5aa8b35013a2d341d88b590b722d040458089011a1ecc436887b16a2367c2e892af20962cb41d583bf166223947db40ed8e12312a04ecb3515a62d2437b8ee316aa1ef43ab8715261a16e45a0881f15ba02740458089011a21b443d8b511b3e174454d8e8f14aa08344838a6d14de10b47b28a2501da46dc2b385150fe21fbc369883703763fb254dcad3169216e45a08ee316aa17443ab888114ce35bc3de808b011202346cf8a9b260218dc0764a9b8b722d04046808b0112367c7718b5515a62d242e887571102299c6b787bd0dee1c541d88b590e122cc40768515196a2294495cb2d07563eda076c5b916823b8c5aa8ad3169217443ab888114ce35bc810923d14da321c37b87bd0e2a027454d806513c203b439c846f091103b67718b550f7a2b4c5a48a550b722d042e887571102299c6b790211536027491e8c6f1256013451f8a6f1b422b743f887ef1f7e06ec0764ee39dc62b4c5a487570dee02b40538f070f5a1c54243935a9e0f16e45a08ad3169217447478a6d190e1d5c37b8f0695a72b4c59a535b9216138a7c3c02309352d167c384ea95a721b45a88b4526ce29946308ad326b54d9e2dc910f16812b4e5698f2586620d9275bc8db084503b607681189d471bf40f38716968b08bc5a28b349c8f282c5034b4587622d642f68b4d168a21b45a880ad014e242c98d848709d61dfc592820b26b52d1675b83b116b217b45a685b91682174459cc7630df24d9a2f6c8071bb90ec638480ab014e022c044808d1dda2d449be8d9f2702299c5328d1f18c20ec43aa87670eb22d145928b4916420cc42f6834707562cd4569836306ca0fcc204822f165a0a144e583a095a703a40788ce9167117b61d88b4516423bb45a8875916921d9c59287552702299463080ad0156029c0ff8ea3050a08bc72380f1167212c448584e887634e045338d1f011a022c044937d1b3e3bb45a885b91682027454d83b1164217442f68b2504163c944308865253634141a3834b0572145c2398ad2a5ef27842444f25811a022c044937d1b3e17b45928eed16a2389c5aa8f2510c64aa63d9929a9e4b2a6c04e808d011602249be8d9f0b722d041d88b212702299c6b78e2716aa48f48108d990bda2c9497489331d22082c68f8add0696282c06592f695c31fdc62c45ed9dda2d441d88b210b722d042e8938114ca26e468a85ed0cee375445b8b490fc6150c3f98b4d0ef240143a08b388bdb0234045808926fa367c2dc8b4107622c849c08a671ade389c5aa923d204229946308d15013a2a6c57087c718de17b2690c80311720b846b945ed95ba02742f64ae18b722d048108add013a2a6c44d863718de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fec948508ba11630ea955d11f0a0d480e4c0897693df0a4c4f74805893a3c42283c80517422e941f993cd17462c9c5548aeb2406299c5368a6514e236646b78c8718c224949558b9f186e141c5c884191726500c5ca8877173a1bdc3de8d950e2a4ffc65a8515126625ec9e983610e7a0cec19e846f12214f4e11c823b041d32d678a8ba08a0f4aac9018a67148235bc6cc8507119220145d08ba506ba2e4c473841d08362e6c6cf8c6715522c9c5d091d51c2e14c49e68ba3186e2e7c5ce8cb50dee1ef431b862f0e2a4b749ce8fb6a557480c5328c610a0e0fcc9e9841d0832106c6cf8b91207208bc95553d3a40629b47b28a671ade141c46493cd100a2e845d2890717261adc1ae8b910842107c9e98d9ea8070f041848436a7ff29c44928a671ade0f0c9c988a4a7a74ffc2988b27155212bc3a487710efe2e745bb87bd23d23ea2901d3cd174620149018ba08a0f4f345d1880517422e943f182f90a0e107420c8d9f172220442aa8339173e3d1c37f87af1ade290482e8f150f42180431593d2a7d307643794507a79a2e8c4028ba1174a141c901cc3b2521141e5c982f90fc62e845938aa914ce29b46b78a411eca321c1ae8b910842367c4088b9f186e1ebc78a86ff0e761f1444e882f0f461e840ba850724b2264451f435d94ce35bc1ae4805974a0fcc9e68ba3164e2aa440282f9100e20344618b9f1b3e107421081a517262e441d7833927d22e6ca018a6714ca35bc4dd905d18c235ec9ba82ad07220d8c28c8169147e180c9015403910a17246a753e986724f345d186b727d250146964805974a0fcc9e68ba31192238c4728b9b1726500ca02880508422e4419c888527d2299a402cba51192238c4729403100a367aa02cb9b279a2e8c2e485d1162a17045ae85bf01fe12b46cf540397262e6c1f993cd1746107c5c8833927d226bc5338363110a03a42e485c116294fa61d78d6f137635ec1c8862b0c5e04f49f44805900a500c9e68ba3095e5002a01d3cd17461d543a49401973e1d6494853ff8eaa343a402c80525232e74633c87717292926309860d03324a42402cba50a6223244728b9311c62e6c40f88b3279a2e8c4418a671ade2904633872d164e2aa437c87b31c3e39d450f862b0c6e18e41e08b990c3e31bc2768a4919521e9c16f880498cf4f345d188c911ca220c5328c6114ce35bc6cc8b9311c62e6c1f98b2715522bac5cf93ff10ca0d841b1823b017a3bd470f8e750a2a11cc31c83c118cd4ffe5cf93cd17462324472888314da321c5338b9311c62e6c5938aa915d61bdc6b78d990f663bd482e8e1f1cea145419d833d0c720f0449b8a3f12fa31a4498846f1cf94ff640688c8a7f74f345d187550eb24f545cf53f9809e138a9fbc31910b54fd637c8c40a7e7107420d8d9ea7e3102445f53ef8d261a5c6cf53ed80ce215c42a83250af63f4469588b08203040404753eb839e1bca7b6cf6d00ce09e402853e98c462e629f3ca8918b14f9607d808ea7c732845d053e1851a1e8a9efcf5b1a8a4dd29eec243050d4f6e0808155018d4f662ef85be9e3b3c7470f53b78bc64eda9ebc77b27ab06cc3a587490aae18129e9c61f17314f465d087e7174d4ad60fb92b504594f3e51f899105294f3643693cb90de2e529e4d375278f35148c153c58fee23a29e1c24703f94f066918ba6a77f019c3c6857d0be24bc4375837706ea014493584e908fe28b29dec78d0be213829ddc88d09c14ee619c8b90a76f314c28153b5a4f2226a9d9cbb717662de45da8b2b15de245a9d8cbb304162de2572cb9317220ebc57253ab8c52187c0be815aa72b138424184b88a0721b4435886910de16fc2e092491116140c8929381272a154424184eb2756234c0d78605274a0bc417593b101fa013c7ce81fd045a01dc27f53b180ce16fc2e09249111e222c436886b10d221bc08180511dfe007c14186230456147c9d7c0730cc94eae43485bf0b824924281939509061544470886f11864eac04a8818a75b2edc3de8bb2a7574e9417984ff00ea01dc28f83f10c460e849d1c0c502b5492603388cd24922322281d0eb0b7e21ac2818e0b2745140e2df85510906140a9d4cb9316ba2e449d3c3f521894e96033801924494e8e90690eb272a21b49cd889b14fa3b6424e8bdb17ba1d5c78853a19032234a9cfc6f71edd4e765d087e5173d4e6e6fa8bd6a7331304263852ea72b019c2e0888b11c221b4435886910de44949c086290c3e06a4062817d08a6056c27584ad09524e5491253978a3e13fa9cac043083e4e4614e83a0a7034d9c314861f02fa4df62928664a6cf152428d857ea24b0fb4314861f02fa14a43324dc1a24a3c420f0c1df03c205fc6e0535b883a10845e783ad17754d2e17c8818a6731a9c934530d80ce006c00e801914d54b9625c92b189ce13a4291849aa49f237c9278daca4d312b42df525385d60a22927c0670bbe1a542e088c90b7e49260d789b6a46f013c1455235809e0a22919c2f716ab019c5aa4b018eb62c026edc3391bb5245e3de8916a3831eb492950cd868643327aac7b71ea9205e033817900f1205640a8099102d45be05291c0838f42440e3514f805a4b926bec7611af943de0209268a19b22cc0045047814245ba7f6cac921993ede37c934a9f23173c4424ad78eb62b5a74dc6ff1d353dde3ad914e9eb3) (ReplayFast.packedGroup 6 0x52b67b98c569bc715f46f154ab8afa1bc2a54c5810cd2172c2d854a78e921d4c3b98248a94b08741ab54a38b7e170425b80ff274952863b9874aa12b050c84a546589625192a4fc2f5049152761f684e4a92f1aa4a4b549b9e1233a435486a7274952663bb874ca92f1a9c5aa430194ce29b46b78f6520422b2c1805495876a02a48ffd1ff0721524e6d88148a4eb203c93a54918bae49a2a47c9a105ad52361028c68a9171dfca1d54898efe0a0aa43c31b050150ee408943a80e3201c0385485896a0122a41c3bf08715206919874ea8ff0bac42d547d8032007452f547b8ab606cc17c801aa8f3202440593a4a8ef217442a82c7065151d64bd8932a8e71f6c42c5471900e239446753e1a7c20e827fac30b1fe951be25a84b700320122a36c01d0032006c53d546b9af60e44882c62b220935a61d790c51ad22742196c289050e0b0c19654699ade287aa33c2c3065551963bf874ca8c7204440993a4a8c33d9441b545f895a1712399c31d10b10b6e0f382db05521ccaa2ec2e9065544d63ff9134a8b710744655203813201e41f0832f0fb20b3a1f0c85110920b3a1efc3e107be01e28acc3bf006a10dc1a38c2d04a61cce11f92030421009e1ff87330e02009a159c3bf13a629f454582570872315470d82b3264a05bc8ac54599dba25cc3808f52a71323646d6524b8dea492c3754027877e0cc445c8a8b15122a3c8368edd1ade24941b083631c363154616834900da05cc28c8026857f0afc15053438ed23bba762c7f71d8a3a326bbcae90dee35da902c3af07f235ec9ba8439086e18cc31a936518de4c92205ca6714ca35bc68a840b271248143f9921ea40b10348e692051f7e4d0a9c4ca651a2a102c5338d6f239a22ec6d186831f7e31249c493428f331e6430654578882231c378545594ce30eaa29c1b715a5514640988caa89f0f441e78078a89b1dc466943dd87ba0f6c03c544b89e231c2a24c3ff1781511e37c8e750f663d229b2c2b926c908c619d82312541511614d83a0a887510c5c28761181d510e3ac8767170d4cfe60a87671719019e033933ea587019c961401380ce004a3eac0670fa9006e033801a8033019c00c401d80ce007232dc0670cb51f6e03387da9fa3019c7e84e0d80ce38326cec0671b39324e0338c929a57019c6954c7380ce31ca51bc067146d01460338050936f019c4db407980ce01e2a20c2b9139150fe3ac820d197a0ae41a3543d8eee2024a1dc4af0e9950e60338b550032007400d80490e9950de40385ed0e9212bc30254358dee1d6438a543380ce192c3238078a6bf1be49af5431859208aaa17c8e31b59327e033801d193d3b3e03386a30d4a3b3aa16cc2507fe2f2aa15c239180950a61ae8882a84f019c34a8dad119210844db85bea68f019c9a35425859a0b2c1ab542380de4dd2a10c94d12d5507e033877b09ca13842fb8050a83b0d744424ff78b7e171c2f28102907720ec7fb50e780ce00748734ff19fe220baa0dc555283318a467f861f282f05f49124f0f8182040a518c41f07420bcc46949c183663c3a4c7c2390eb61bdc1058719145228c465f8c61131e33946b9873d06c20d940c9825d068e0d2c2a1819b056210bc0b88fbf1381505617b8248a827008400f849b00ee08aa32ac0670ca2195403c4fb58cce1a8c61587ed1f6a33ca94cc76325312856033801b0032007450a541187ea3d4aa03c94d12a54b061ba88f725815006011829ea7df1df43a54cdb8efe336a9d1c2171f894dfe40988d2a44b06a49d14d0fa23e4f349558ba7244a299468a83f31176199c45c805d19aa1f9c5cf8ba11a1e2e64551866d172e2e6c37484b70b7e1db42ea887c9a1f4aac5d383f3244a299468a8ba511721f9c5d08cd5173e22ec33387e300ba299c6b78d0f173a387c315861f0aa23ec2687d2ab174e0fcc9128a651a2a22e43f38ba119aa2e7c3f1805d0eda343a6eec7af174135860d994069a6b1db43a5405da44a299468a92ab174e0fcc02e8b9715462e6469a8b9b26fe2e5431f8d61117206ac3028cd50fce2e7c6ee8ba09ac3188c9128a651a2a4aac5d383f31ac14dfe9128a651a2a4aac9bf8ba6a37f05dc378511782a20e9a69ad22514ca34549558d35174d017688b8d9f036606bc2e384b100ba2e7a88bd22514ca34549558ba707e60be417a9117237d01769558ba7244a299468a805ca44b4f345d194090b92220c3aa922516ba17442e7941117362e545cb93ef10ee0be45ce87410eb22e7a912d413279a2e8ca0488830eaa1724a0a922528014fbe6cf93ef035e1702912c0670e82314c6ba82f903664892a0ad413279a2e8ca0488830eaa172458a8b9510ee2e7461d92290eb22e845bb8b9f0afa013c7ac84eb1b3e16740d781a50265504e9e68ba32812220c3aa85c9282649a458a8571172a21dc5ce92290eb22ddc5cf804f095e13a2a09d3cd1746502444187550b92156c81893d5009e2e7c3b08b76a82317242e885cf17362e5ca07c69324d150363c89234a817013c778522581fa48920f0c1e1027150269e688851745501e0d58622a5574aac63393fba7f62e72a02c2fd257d4fee3d99120a5574aac9fd86a317321a9c9e68ba30d322c545cd888514ce35bc50f9120a7f7448495581b31b3e107c5c893cd17464fcc5c983af27f6220c5338d6f1cea4a429fdd2ab118e)) (q (ReplayFast.packedGroup 6 0x216aaa1c6670e3228a4aa0cd152a7f22ec5f15529aa5230a2a9ed0890cce1d545ec8719145228bc68a8a6d11762e3c9148c28aa7728a45178d1514da22eca9cc8831851141e2839533836606ac3104507803e056c313427184e2141ca97c097013210aa954d0cd17762de49548bb2a4ef05e40ad462580122ee2283c62504e2026404b801f07e6121c3aa86a30c3e49dc2a885550a9204f40ad817902ee21cc26a84d7093216fc376887b10da141c464952f211254cc48387950662112465d8b1d29c236644dd9535184e54de60a8e6b184554d67058d290e2a2ecaa99c8e5084554c61998d28aa5f007c3aa87770efe042432f8b1d29c236646b7952f2a62309c7358c14aa63382c0548b7921da2ecaa97cbb71822308c5c487b3076a0222312c7210c4905fe09b813902fe0392a96cc05176a2f245cf917916d9548e37f8bdaaa37309c6118b8d183a54363f28b30a85750ac5c1520389aa12fc2df462584e2026404b8023003e126c1f6807502b618942154de58e2a2f62312c6a30c4909c604c827124ee0e7490187250f0a1db46f2520384e21e3413887912a1a49dc43992030eaa121c138951b0d3a1a34a938667073a02641f988bb151636e4a9681ff1106548aa96c1fd0eee0932a95cc131dea309a222c449088a216aa91cc13184e2fbc604935f1ba6338a901c2712a1a49dc1cc88732a3605441ce83f3090e1d5430f84f90aa2152403c84d50eee1e44a9586eb11f6480c0ff82192112548c13a552b80f221cc1f984870b7e549ca958325059e07fca91d5232a5154ae04c8097085154a66098c1b184e33546e98ef4aa4f30a4615913b110254966468efaaa4742244418a6714ca366468a87192a43547c45c5519a1125464a8f8d052215547e3fb8c0eaa3749dc0a88099012e1d5435195170aa2152426a84d70eee1e442df9089049a546ca8ec8e30dd5546e00f810908320e741f9848703be21ec2ce850703fa197c0ff8b1d29c254446cc8719182653945c2550d84e21e34138878304e2008c243875509360fb403b87770f225432a8ad515174d546645c8a8b12ba36e438c8881182509d613a8c2aaa2f1a8c30f550da11202641f986270c3e0e74333869d0d1a1a8c617824d03fa07fc11688752a2e54346138d051829545e6148d05182d544660d8b872a22303aa8acc29171e305ca88c20b1a09543645d8a8b12ba36e44408ef5182509d66148b8f182e3dac94d8ba684e309c44368274aa131e246f2550584723b124c7cc15162e2d4c60e8b8d174a0cc44c7550398562fc43398c0aa9f753ec5f454fd980a19cc5f54fb5984a2fb43398c0684eb09c43c3827104ea008c243875509360fb403b8523097e1dec3c98fb50d7153666118c2b17e2305460587ad0e2a374c74c50898df242227dac66707e6189c1ce94fd03fe08b443a94d91846305460e8b8d04723ed2a6cce0b17c622ec545895d1db21c74a6c54fd81323792a6ccc0f1b6a2e126f2c24d03f909c639082708d7320542ae427184ea49dca84861d0a92135413886eb0dda113ca6c427184ea540c93b839d0732542430e84f902a201e426a950d09ae21cc24382710efe21ec35c8c23184e30545d28b8d0f5a278a35cc3f30eaa382ca898de5163a44eca7e81ff2a221ae4a77cbef0ce6302235ccc3129de1ae479854fd8132025c167832f088a112c7784de59c16544c1f987551bca382ca8983f30eaa54146878efb29ce19cca7e8b830416300aa89cb89182230844f18ba0aa1b026404b8f090f2a10a41098321059d5426a819277073221cc0a8839d04ea0264243861f0cce1a7434684d509ae125403c94f307e6199c3aa8e0b2a125434138c79504260b3c13881fcaa1b382c33383f30eaa1dfc6f28b1d2a1a07fc89d951191762a2c4ae871d2a1f30c4609513b981a44ec614550d803e0b3c19784450896379c09c4de5aa1a07fca828efb0e3a304c6f288baaa1b0b3c17e95051df622eca85ca8d1eca1f9c4185509984a304437c95079176374c38a5505945228bc68a8a6d11023de4614550384ea53e624383ed29f154066118c2729ff2ce460a54fd9df61c74a7dc673180553e630f94f78cce53c2a7ac6f91a0953ce6118c2b184e47d460a54f197b22f8c5ee91f517bd53be601931b181153b68fc8b7ca9cf2fbc5f48e6b17d909d601186a329ce09d43c380230d46539c13a886d0d4653ae1f6861ea9d32f4c5b185cd17ad539e30f84f929ad09d63908274a9cb0cc4632427584ea0e6493b427584ea1a8c30f85551191538ea6f8c26a9c326bc533888116e23eac5f754dd98aa2efa13dd4dd174509d63518419012e007c483861f09f215442a483ed24ee17a42df887b0b3a135c1ce81510dda042403c81db026e0df413d8275059d537e611931b182953765d094dba6362e72a6cc4f90046535c44588fea9af21cca6ac7210935534e158863aa9a3144431d54cf82a206141d354cd8472397aa65cc8506c12b0e5618a26a99306a4062810887df01d403b83eea98f23ec9f454c58eb2365c6b951b1880a46c2a61c7af0fca1bfc3ae87390f46290451a54c1846e52fe3fd873aa97b1a5c349947d803651f290dc8fb243552ee29185290de9370637f8dc0a9731ef475354b7864e1de4144408d940e26bc046516ba4ee45aaa5ac48d09ca52ce28d8484a96308549ee54af8ec6) (q (ReplayFast.packedGroup 6 0x565660e8db51719564e5ca91a7175556462e385bf0bce3bfa9a4cbb526922de2ac6cc2f0d1a55daa99c81b16b1408e2249022aa572ee46108ba306661ebca4a5507a44a188270ece1d16fd2a866038c052aea2e0a000c00115413b5e3d78bb69bfb1ebc6124ced86663b5a21fcced155909ee04c842280bb01741f984870eaa10fca95827b22d6056443994e30c3e54cc20a84192a0e199c243958d1bf9541e333869d2a0d54ce21f827b00ba45ac0ac94e310e654ac24395912a6610a2ac8c755083e545c00e930d1c52289c37c87b30e2a28bc53f8c552b1f21ec6cf558d8d1a541ea3e801d2a0d37f62478dfca9c72584240809284f710fc439843f2a5609ec21594e310da559aac3d3b11721560e5d98bad17722ec45db867323e9541e9868a270df21ecca8355678cce0fcc24395598eaa2c22aabc7b3292953d65d98bb917224ec4a7a5533891e0242a95c0972aad538e04c89610c3d23b65368a7f11024dd45e6427b887e01741f984870eaa45ac09e81ab11da1a8c46388c509a209ec00e8019142a4c3451387b30df21c545148cef10f654c4687427b87e60bac42d886d027a121c43d827b066253aca718e0b292953ae5d98bb926362eda476c43f22d606ac93b805d07e6121c3aa861f12c214742aa84810132154404982a309aa135c0a785bf00f221ec4368d0f119223b421188e7089a11242278443059e04ec0ff8229163a53843bf8d991ade4224ab391e291db21443c888e504520fac167443f87da54cc21f952b29d6187caac88c52b0623b42145583887e0fb4a75861f2ab22314333848729e210fc1f694eb0c3e5564462952b2a6623c4214557984520b3aab9cc170df25452aacd559116153aea95805d07e655e4ac195872ae653aaac5c77d259d55ce33384870eaa55caac4c01900494a265358a5f2512289aac3c05d2a561e34ac1d57907e6121c3aa94eb0cce2c22abcc3ed2a66545cabbc01d003229d2abac23918d554ae21f83ed2a6601741f984870132107c17882eb0c4e187c0ac839902a2199c048952b10ea22c44348d0f29e2199c25f88ef0d6655d407484d50b8555d65f1953d151622eaa9ecedd1cb554ee1988e7aaa57121c3aa848d00f20b3c0ff952b29ee1decaba552b8f1a1ddc3c8953c961354ec28388bb151636e4441952a887f10fc1f6953308560fb4a8b84458c4e007400c8b09093510fe26884bf07da017404c809505f20bd417586270c3e135426b84452af2560cac295770d6621a421f557791e622c422086f4887f1d4c3ca957710ea22c4a18843f050155de224844f2aed5616478885aab070fb4313861f088a55e42125581982e30947358c28aaf3025420d88c507b322c443a8fcd02f60f6424d444587da189c30f866707e6121c3aa84452af25604ab9c77b2ae55606333848729e155fe0ff8280a4ef030c93b557d9106304aabcc2f505f20fcc347869f2af21dec3c98be1027a382c9e693b32af70cc4a4a5579890e1d54617957921122f7c4408a671b32478c7058de4aaf312fc3a94445812a135c26a82eb05f2026426884bf10b62314abc9545088a113c35995778b860314abb8efeaaf323142125577a4ee04eaabac6672ae71e4cab051e3982a478c61155719c162272ab1cc2b17a23dac2838c4326e9361e6508c208a0f3bec615427197762e945e78ae91719017613895570036017428387252ac5141e283886d1b0d55be5e383bf173955ae60b8ba7184a2f4477d8c4318ad55a64ae8ef4aacb305c5d38b8f183e2f447b58331077e2afa6c3c05d0a0e21cc13889610c3e199caab801b083e0fcc24387552aca54a46c38f851855361e441953b14ca361c77d556580ba09c428395570036107c43989610c3e199c1f984870eaa558c0ff87772ab655a445d8f67182630a445d8dd326bd017613885072aae006c24c805caaaf06cc0d5956480bb141c4368507012a0bd417881fd03fe007c1388961275655ac02e83f3090e1d548b5815b00e621cc43d822d0f22199ca949557117655a45458a8912ba35bcab3556d8ba22dd2ab5c2f9097e3ef2aafce0b2abe3052ab4cc27182a47d461155679c161c74a9ac89d114f2ecc1da8b9c80bb09c417582f105ea0be404a8507003e0fcc243875512c245ac30f813d02b649dc0bb88c50d1e1a7c08484d509ae12fc26881331f7a216c43d886d00ba2c7484481fd066253840ff8d9913761c64a9a91648a0f09c428388a70e4a558c00d8157036655964b08620aac70bd4aaac29d03f951ee20f84210035229e283827100460fcc243875509360fb403b84bf0c3e06cca3d801b0c0a0a7420f8fbd2aaa1e4c3c6956310ea229aab1c6672ac34224aa6955111762a2c4ae87151c16557e3d68c22aaab06cc00d841f053a1814333955510ea07f4116879129e155768448a6714ca366468a87192a3e22f2aadd557185155661cc8626aaab199c1f987552a5255543c88f852aaf305c98d8c24aaab1d541f995290cce3e14a92cc2b182e5494aa4555398262e2c8e08bccaa87305c37c9542aaa32e146078cd51db636d2aa7cc1923822f22aa6cb8f1856307c6128efb047228a465f8c6a8b4b54a48448bd90e3234145148a2f1a2a32fc53695491176552c2d28e9b17b5552e9148b7eaa9348a45c745078e42141aaa3c8831771141e011849b07da01d4283554591f6) (ReplayFast.packedGroup 6 0x3a5477a55eb94fe39d2af4c2752adb21ec5f14d03abce30a4606956d1a05579eaab888314ce29946cc8d1515c24aa445d55cf88122eea954c40925513b9622295cf0eee1e4477288fb1862578a772d089097e13543aa8ee5224957962d58a0a8117305c615808b0a0d3b9643d85bf1dca09d2af1c4d509a21baa570cbbb15c23072954cef51765340e6148d030a0d3b96772800925522ee2ae7d5cf1862187c31189610a3a15241f684d50f22025c04c933b0dda21ec0bb83eb00f2056c00f822905460f82af0cbb32b0e1be438c55d997660fe45e355cf888a121c3aa87770f22480ca939557110629b45328c871a2a4d2476684092bb156be5dd83f9179d54a65dc8bcd07f254a2aabcbb9081254a24dec20b1749111602e89bd2a4221cc1f4927507da1a943518444aa43192451649bd89aa134477484bf2ba21e4426b805d090e1d544de88e507d2538440794f5863e216aa70c6a30d4a56ba9d4c01902b53ba634788e30dd630c631f8a2c937b1ddc3aa83e90d4a458c84484871dd230c44de4ee99dd2458a4dec48722d604f493b94c910f60df409b8b1d275226f2774c4871dd130c63158c30a2c72eec5e783f522c530c62d28a7d12ba36e477a8c1318622202774cc2f17b223b63d98ef5145e29b44768881177126f64de8db911022ee48988ba30666555a4dec9bd13a61094a9894e11dd22eca9d4d3a920da36e44448bb922622e2c5768ba2a75329f4a7a95b51cea42ce1fa8bc68b4b387cad84425a7522e6a02ed5cf092201720bec7e72165017621295cf2aba12042d2805d0a5218ac24387550f1a1e4c3bd817d10d20fcca9055738d1a1572a90d54d2abe4224a90957d146a56520bec023083e1064421832f0c5205f41ce839900f20b3c4378228aab314a42cb849a9b7f422453e8a7f12ba24ec38a8c111e5a303a2d2d5cf0922169268cc2f105d60b3a2d2d5cf091e017426a84d10b4a573c23f8481084a121c3aa955d1a32190c6df9559102a539cab98415003a1a742ae557398e60f6c21482f10b7e18641d35559aba2539e6178ed7ab4a2f645ef8e6b17b936fe3bf8ed71b7e1d5443a8c2f2b4a55cca738bd70ce653c276bced70b7d36fe20f801d0d4620442ae4d19884a573caae805d0a5213442d2847f090218ac1f984870eaa557caac91250c8a01e4af08d1921125484abe8c1d184630ac5448dbe9a331d54af08d550c520e641ce83f30efe578c20a801d0aba1f8c4418d1917c5578e6aa83f32ab610a417582cf03fe578a6aacc130df23552af1d55f2bc643bc38e8a2f14fe226c5f055e39ed25492af0c62907320e743aa841f003a15743f188110f2a422443e821d059e0bf4aaf8bd92bbf1c545178d9914fe293c4188e1f1845570ead28de4aab35564421c41f0d4600722d2d5cf091e1694212805d18e60f6c3c8877709a2573c23f84810046121caae95c3082a550c00e88750ab608a4314839d1085570e1ed95df0eaa10a41f982f105d60b3c0ff908917c6554438c8a292acf3454ae145a580ba14a43bb84252b9e120423f84d12bbe1e4426a83f3090e1d54ab391250c5219140ab839d073201e42df884303fe1692421c3e1059e51fc421855d0039559e21295cf090211fc26895672bbf107c210801d0d4620342ae4f41982e30947a08c2aabbb3c24674869d2749576e37c8be8abb33354a7e555d83665572aebc69f2ba226dc46455d597e22e947d58b72ab9f01742cb95ceaba72dc40788f9aaba31a7c2df55cf80ba57363908a2cab9706bc9d2559d98522e2c60d959d184157265c58c1b18422f345d187af0fca07c2ae3ce9717592b965728ba4ab8b191403c4ed783661a74302801d05f21d4a493c9271dae226aae1d5c317c5249e4938cb4ab8733545ed55c1975a03c45af55bf85f22322212c721084956f60048baa888f111c22486f2ab772eac5f191a717294fa647393e8ab7330546058bf10b963412adbc0251a363992adac3b5075e2e4aad9c6f71889458e5dd8c1d184e458c5c655b1976635ec5e3547f85f251fa772cb1500122ecc5dd8bb92b0e1ecc772442580ba165c21255afa61a3b3cad6c01d003600645138d1b0f66340c70755ab8ea64222ad4d55f1aaa55f4533888118621c545178a7f1136568e60585cb17e155f6aaf95a2aabb025c0d589610c5135566098c27188a3082212c05d0a52121c1f684bf145a0084ad08d550c5221a43aa95a9036610942155543864a5612212cc730eaa199c17c82f50ea6422417582f107e6109469582cf03fe550caae88bb1516257438c957cab5306cc3218c73118e1a7c351801d0c0a0bc41758753211222bc16781ff10d2569e61795a50e322f62ad2ca2f14da3a4e4408bde9aab017451684d1097e0fb42438e932b4e199c31583f30eaa55643c687930ef6553484495a51846478c6aa8c1caa9f2e1caa78c0eaab3199c1f99558ab4f01741f68a2d0042568431455a5aabe0fcca90d089113629f453b895d1a2a141c38a95209d270084ad0862b0eaa18a40d988c5118e1a8c302801d0ea60bac844885b2b4a1e4c5f08e9327995696aaf8bdf1106299cad1cd991ade226c8f155a182fa06ac0ad4d87982630a46138d8718350176390805cab3f125c03c559daaea566e76d8cd4a9c731fca71861eab3300642a9903680db01b48ac55979772309c61091951745)))) (q (q (ReplayFast.packedGroup 6 0x121c3aa88ff2a4a578c34683511436289c01291c114e50d4600d8247053a55541a883a0aa4f5914afd445d8e42022443a805d07de40dc243875508ba58143c88a752c3e549c30f91710cce1a7400d829d07420eaca9296631d2a309c7c18c1cacc7304ca8f90c2aa4f21d42439527185e187c3339661ac823a4ab0fc72100ba02241f78755090e21d481b960514ea545cb0f801b053a0e845ec83ab1d2a2f82b02c45d0e42022443a84bf07de40dc24387550f2a581410a90892cc2555c30f91710d3a598ab30d5d12bf5581653080450122024c047965319fe581222ec721093601dc044887509a2017424387552cc21e44a8e845d044e07e41d083cd2ccd1176243808900ba0fbc43a90370e42126cb30879109a2547403a9669264623ec1e681d92bc60e84071868d06ae1174aa282f3103959a63aa951d2ccf54949e28bd8accb348463853c597b62df49e28bbeaa4b5494614566181120fbc310872110ea12fc26890370f2a5984b298215102a55ccb31462182ae1a443105663aaaa090456156618d1e187ab2fc25b18313fd63f28ff4aaab555400d551d8d1e54721f7c72107d90226044886907dd1abe04c86aeaca70244049808f1585564e6508bb2a34f469c5ce43ef87de21b404443efacc20224b29877b0f261e341f784870eaa564caa64ee19dca3b84b2f93b2ac7729f453b8ed92c75598643780889dc33b945dd8c1d18462e34ae782390fda3b82b2fd1a717422e7c5bb82390fda1024770cee118b145869dc916122d5541ea8385c087df0224b2f877b07dd597e434808887df022443683eea7674ecc5c8565d981e2e1c5888b9eacb7303c5c38bc915d22e7ab2cc7e51fc1595e1fa8bc887df017404492b32ca6126c03a80770f1a1e4cb2b88e110de233446583ef0d4a4b1c231846706ee0772ad9cbd917c22f6cad98bdcacaf2eac4378bd917c22f6c5ee965596fa2efc5ca87bd1631594e3c38088a567237c95940898e4202223a1d5d10e8640ea9e3d3c71af559466bd8d451eb5593e3f690c2ac9b08e47e4564b913e56d45c88e1b17515876ada961d1721592644d87af176e35ec5e556479ee6227ab22c68b0c3d2b86aca8edb15c1590e0b7843cac83299468a900d116d58d645d87f72c69571e70495c6ac7f199c861563d97721024ace563b9a2a31649a4550d984a30a460f950d171d58e60be90c2a9a71ebc12d8f150fce20c441781750a22534ab1bc0c5008958d65da83f9179158cea778c28ac63581c45b55c793f62edaa90d5211eb6571c5d8562f877e58b61ff9326ac570c5c1675629976219cc5d656279c5228548c1947cac4b188c31386a312c1065e0cb814aac472f7cb10cbd30b9e2d8ab0fc6a500ba0fa2b0ec3bf175141be6758aa882f705ec837561bac1e56d412d5619975a2f041fa8e1c86bb2eac5ee835d177d5856b0a8baaac2f424459f5615876a2e52b09c46308ce0dcc4d85611a8ea083ab07c3f51795420e8449082960b2d647de8b04a42f485c44140c181820112b06c3f5177d0f6643994f0811302241ec8873090e582e5ef8bdd26362f62b04cc591765581e8d987ed1c122eda8d9ce0917692b0e00c8ac29e83305c8d98f4095874c34771801b158651f2b02c01900365804646930aac070d245ce560180324c34771801b144e00943de9434abef084c0fe55e78cbe04dc1b981deab87304c6138c1b2b663082ab4c7bd0151555eaaf95c281130f6402e95590112121cab495570eaa1dfc33395e72ab5555eab495592abe121c3aa861f0efe13b48449556aad3556424387552bee57f42ce859310f645ac347869f29c212fcac184d7299255a458e865f026e05dc1b9926eaad34224a9a8c13184e565cab48a7caa6b557c4408a671b3235bca9b87152a69560e40994f9848a1d4a044c3d9097e135c26a879500ba121c3aa808929f221ec8b595e92b0557d67e28fbcab07134425f84d50f2a121c3aa85bf0c3e560c4b095f32bc61bb404b80990ea623fc0eb95f502b5022624395d12bf6167443d849522d657f434795d12abe538440987531f7a232c17782e9012208a448394c9029e01e416783ab08aa04dc58e95ff1772304c5c58089174557feaaf888314ce412c6cc9536abfb234caf9861eabf7121c1f6861f0d1e539aaecce0f17b1555eaad817d2aae3dc452187a0aa535764a9452a99ba64aa2afcc0a9173557deaaf84870eaa28b41f684bf09aa1dfc30f95d121121a3cae1cc2f2b8557d600f8248abe715544b055e98cce57a4aad5583aa4e0024ac155f187fe2ea2af7c1d126454fc60048bb917662de4ac393f1176957861da8394a7e34fc4441558586320beaa90cbd117823a5c5e253f1991a45029dcc61f2be2189a772c331277111163398ec487b3111424387551dca5484af7866709aa13443bb879110e60fb4313813d035a57cc47786f511620f6422b8875075656143f18be32bc228d454493f1269157866cc89bb1fbe5782af9cee52a421354439849b07da189c03a84450f2212fc24387552be630bc43a8bdf110e299c6cc80092bc157ce91285c2abe306b493b55ef8c3e21cc1f655ed83b24c8aaeccb09110657645338a651b32345477a9173116d57a6af48bb91826309c3d98e091ba6383aaf4cb091106573c5338d9925513b967728667088a121c3aa87770f224224af395e89d2b) (ReplayFast.packedGroup 6 0x21d433384870eaa21cc3c88be322fa306c6098b8b17461fdc10588b71ba645021ecc2250eaa0f6434f84911ee249fe24795fa9ee30894240862702a20f6434f868f22e21a8c00e87771ee1414e0788f249ee3124424387552112123cad381ff091a01e414c8319059e4d1c43e43d9844a0f647b8848f0eaa121c248877f2a4a2f7c4418a651a2a414a8fac3cf1fdd44c645d89fb2859414e33390529fdf0a64b154f7187b2199c24387551fde361c7b88a8b216a556a7f7c49104490f66112848122e2189c3bb83d896130ffc5e645079a462f1a1ecc1510a0e12443aa848707560f6452fc48d289d0f6633383d88a0f017424387550922297c6148c8b0a0d297e1d0828d09224224243875514be309c60d8c131dea1ecc3fb8a2919461e8a52fc3a1091a199c011875500f20a6400e869d091e5634b20888084d70a6413582ce949715342ad885a87b353ccb398b0921861fdcae443518636135a112c22501120e141a884870eaa297c1d583d90c3e188ca7195ff09da25841cd877b07b60b243c680992a12557c3c9966d131d0f6611288690112297c8729171075608941a8805d07b2292c351801b14ba3fba838ce4317093fbe390877b1116545416487930459297646e8fc29497089452f83ab0ef6199c243875514961e1c84494f302fa22dc5458a8912ba35bcab891e294971e3411243d9a1ca40dc243875514ba024c53583d90f1a009452595710f5e310c73143d9a1ca199c7f783d894bf0894044805d10d2297ca7194452bfd297e872903722e2297c35192f32722006a525c0250f5e02443aa876f0f12292c40c8a1b0fca232c0f8927e94bf4394313815122e2199c24387550f1a0f6462f83a105360a7403c801b0aae156c34e868d0ea61e1c844849529b22f645ee8ef51452345483843d9a1ca40dc3339289206e297c3aa876f0f120f627f7c7750f1e40dc3aa8a5f07b3292ca828a1a844b0f643c882248e87070c16b44d784820bea112d13101121d0c872862702a245c433383d923ea135cb34872106a2017424387551fde535c43988b10742317c2828be311e223bc112955522fa14c434e8ad116262d3c5d18b8b179a304c60d933d185e3b141058237077a0eec55395189fdf199c24383ab07b601e424a8be322fa2e8c5c58c131fde306a8bec88314ce366484490c32cc646f438c820b22f94cf6617933d2112430c8de87f72a2144c61ec8791226153ce60b8e95185544c626b872106a202243a190e50c4e05448b8866723ea59a4844805d0eaa09d489883a118be089414d955500f21a743468495185e5982898d08904ea199c24383ab2cc644c474a8c268e870f648fa84d7011259a43909089070a0d4402e84870eaa57fc3c8829b07420eac1ed83cf0e8609d2898c88314ce366484496631dea26f438c4ee9983a3bd460747438e863a544c743d9a3ea1c8426b80892cd2017424387551dd2199c872862722e205441ec8667090e53cc898957107560e8414d829d00f2006c24a869d0d1a539a898ca7d14ee257468a90b51df53ba624387552bfe0a6c1d083ab07b659c46c344d7acea1e44b3a80892c4a055cb34872123ea0d4402e875509aa135c25f84d12ba259dc3518ee924ea006a774cee92c4a05440ab8385090e5384407829d07420eaca7a81df07e201dc18c849b05f608bca64898f0b3a04cc74a9131173a2fa45b5888301e22994b3ccc611e4953d640788e529e959de02e95fcaceb0224b12815102ae59a4390805d090e1d54afe86a300360a741d0967507b601e424a960aaceb58940ab95fd0d46006c14e83a10756121cb389673984e3a546095671aabe2cd4a6f566d9b7e55c2b34d1f501121d54a71866721ca40dc5308a4b2cd23e0c52f566981121c84a7190e5206e024424387550d3e1a3c96c94e0abff187c311851d02a201e2aa9c157075147d63bb877101120d4402e966d22d6055c0ac966923ea1dfcaa9550baa1627eaaeec5570ab61d4aaa9d16b02a205640ab84870eaa135426b84d1092a01e414d83a107560f6c1e782c92abe549447f966b048e0df4aee859d2a26042409b924b163a57fcaa951f5890e538c33391f4acd3121cafe86a3097e59a400d8813160959b63b8808906a2121c24d83ed097e01dc3bf903722e2187c116966d29ed59beaaa8247003547d65308a27004a47d452f566d8d4659a4aaa8745160959ae14d81fc9e931ebc7a4825aaa2b233446586a31f8a206299ed089185e54545c58c131746306cb198fef84161fdc99e8fee84d709ac17d566994c2289c98d8024937b26f45c6565986624b2ab0fc33123e5581660a8b8d13c62e92ae6c0910126023ca9955c987fe2f22aa8ca410f45549e5e48c1923830efc12d4a73ab92220c5338a6d1ade321c12d8d1318310d4643d83508e872f1c1ff95508c431ecc5e34351ab9a13541a8445d94da321c74d435190de0d421f7d0892abe2f6438a8a2f1b3229fc5278e75171a30746119659179d0d4639084bf011201741f7903710ea121c22e87770c421d0c53a8a730eaa2f648e085bf0d3a0d428e0c6f92aad29ce04b809502ae206c1d481fb0ea51d0e390845d0eee01743aa87432bf51886390845d0eee126c03b808910ea01741f790370eaa1884a938a73079a0e848e08091053d47061e683a10c42317c0fc95550d1a187a539c77f0eee)) (q (ReplayFast.packedGroup 6 0x11727f7c17d08a2004c9d78fee8027004c1d153af82b20544048807909f6187c2429203093a12a422ecc2f17b611744404fefa75e0a7c2a34a738eaa05f42288815011201dc03994d505323fbc1d0888307560b1453682fb190e08bca22875514e5136637884d90ddd53560be845124b605649d7829b03fa0e8411783ab079e220c5368c8714e651167468c1ca75f3144771801d21ce2cc40124c5198a2024a967c019193d480e32095c49bcb10548be4ae1878a227a188cfbf13320c4255dc4fd0125297e27e801c91a301dc9d7484f8c52147c9a3872587460e9c178829e8e4336347f644bf983a2e3461394e517490f6e16483f084d73a6c60d408980ba1dec0444225803a055c3144089844a0f6c324864300ba0224243875504d612fc26a87770b7e539a36ccf7311350f6e6f2826b044a017431584870eaa1ddc5f0955f14be226a135c77100bb1b644348de50e42089436c864309aa12fc243875500ba57446178ed7185e121c3aa879110ea1c9202ecde50e42089404486d90c86135425f84870eaa16fc6178ed71bca089436c805d0c861e4455d405d9bca1c841f682250a52126c04486d90c5231cc26884bf00ba0f6c0ab884f0f2a20542ae801d062a09aa427cde50e42089404486d90c86135425f84870eaa1e4443a85bf185e1c9684495a517b24a2438c46d99bca1c84044805d0db21c9495991248e4b1c946f282250a521c8436c87930f1a126c01084d509a20fb4044862b090e1d5489286290c8a056c0d086f311f2022c570817d2c761692392cde5044a14a439086d90f261e3424d84d107da12fc044862b00ba121c3aa91250c5219140ab8079102a157400e8299109e23e4a228724909f2054aaf9089011655f40be954f146a293c39d822f05f60bf4aef883118211b666f28721044a14a424d802109aa13441f680890c56121c3aa91250c52191436c884f02b6068437988e311ce2f8496795c2909f017411285291bca1c8424d8089224a12fc36c83ed0c5218ac243875502ae56cc42788e311a2007236cc2250e4218ac2438755211253549018de50e42022489284d509a2121c3aa94e3298e588c36c54e39bca1c843c884870eaa599aa6ed67329b32f341df8ba2a9af386c5ce52038112480aa6acd872afa37ba9fbc67317a54fc6204925ea61f08e468952cf97563dd45df46e58dca119a954c23916f937962cb822491db0b1417d484f901a233c427855c8daf012402285c48903513c1d24089811221a404486d7044a18ac2438755090223b43bd95b28daf1e34044c6d70d3e02246f28481090e1244a7b4e2f85e60bbc3a946d7844a1b5c3218481185e3794243875511da3b5a6f2ce2f044a1b5c3218c730902186402e8de49c5f089436b8c7301121a8c35288d709a2007440793f69bcb1e4492d8abb90ea56f236bc48101120894333862b090e1d5436b8abb1bca1a7c24894f09bcb30bc5ef8be115cb38bc5ee4abb844a14a424086d70cca06240c180890c32199c315805d090e1d54572869f0d4223b4045877707462aeca944ae589021b5c04484870eaa30bc24886d997c22f64ad28ef48daf120433384870d1e1b5c47694f08daf0894294864500f21b6436a86d70112222c240862b00ba121c3aa831910b61f8c4768ae50d1e1a443338be1011622dc5448d6f0b4a227c1d592ce95cb0894294864500f2186402e925a91db12440444481891e0226112805d011214a4a6a83ef8c32496ca1943d985360ea2112c22509020f64434861f11da08941ec802100ba121c3aa83ef255258943528f2b261e01cc0bb8491091e1e4c3bd93f110de557c5728de517c14fc64708467258e232a954c3ef11da199c11283d9090e1d5424784910f261dec5f1956115c24aa485a50298d3a1a8400e48918ab6206a445c68d0d2200721f7c2250902189c0a8917111da0f6402e888b11221a8c00e848f0f2612442438755091a1dec03c83ef053240a26f2d4dd14bf29f44ae95d89123222c11288ed27e20f62445c2250902189c0a8917107b2017444586a311c20074a2287930e4b1c94011822929b1222e112848122e223b41ec805d29ae3794445889114be4cf2a6cc48d1fdd3796333801d0ab61e4c23f8023090e1d54ac58de50f0e55326f2c4870eaa42d4545895d0922557c8448de4a9af123c1125445879a0db499e53f18cce121c3aa849110de4fc4898956b18554fc6aaf8a8b151225746b78e0f182a30445ce9391a3822f1a99ec3a105ce118a392c72509263fbea278fef00f149fe14c8078a2fb0c7c23348ed8f1a0f62312c331157d0f6611284810c3e08942408021090e0f64476862722e24c3c45888730e4221d4b0586670eaa235c47787770f222f8c8be86249a070eacab848ed844a1d54681869f11da124493f52f39cbe2d8a476cd030d1e1a8c2688225090245c400e869f07b2121c3aa94f50922123c6178bd911da2f82859d0b31765340e11283d90922340c24387552bd1340e02e822507b21204248862700423cac0bb9171261e199c243875515761ddca94956317792aee3338755259e2aec3bb879127e20dac68152cf91f61a34233831f0039374eb1a88b687b3089424083d910e61c848b8805d090e374c351801d24ea582a944cb9504162df26e9c3d910e61c8433384871ba653c27b8c77f259d374e3bb83d90e42) (q (ReplayFast.packedGroup 6 0x5a84333887b295a1d54a47964f1821523e35b82510eaa17eca4796a3ac9e308aa47cca116962b345878bcb1742220c8618a6714e236e440088031ade3bac49282b324e2523ab50c5e90c7e1d54af186eb0b3e157c262887b019216fca5696a1158a2d0c5838c11182a2f1c5ce8be90fda30f41df90c314da36e490b8687190e0acc4318335066e1ce420090f6ad435a8461187ed2abe3bbab50cca117962e841df8331242d5a7eb488bd8a95b30646078c1d173e52b45e4569d87fe0acab4bd69717b55a6e91284a91d515a665af8b611af62dcab4bc45117b25a561019690ad2719042bb86eaad232f746508be0ad1f2fb46508bf0ac270f4c20a961307455a3605b80d084eb386c315859e8407080c86f968d0406114460b8c1f0dee1e4413a568d90f6080c5f1484b91de212ab45c29b04320f82b33c38f072a0fdc0a551bf83d24f3a2a9c1510c4e154c8df50f9836643e28dfd6670745212e32188b1109646fc6ce5117a22e0544b44c2f1074546fe32191bf0c455a1e1998a56ad0b0a641d05245803a4912b41d44f082a119ab40c357049e007c071567f86d2087414042038f22080ab3ec3ad086d59ee5d68333172d59de05280a10da559d60b782d6a91f0efc70d84030c76021c0b7948eace33d54621923cacdb18dc3e3889aa38b1f248e2566b812613fab32c8fb12413c761b981d908d53b6e810966484d721d45d14203840647941018b8b08a2304c3aa8c270bf609ac3338c1b0fee569c51a8db484d7306c3fb8b4f15a23c7445b8edb04d515ae0328c6f13fa15aa757c80109421ce22b5cc490ad63abab34d1990911599e20a8417259d3dde7bb8c4324e1598e2e88b1eacc3299c5368a651ade3bac6438d1524e234849b7565f8142028c21d56418032439ab1ec5350e7153c6368939393ee15aa289ca6f144a299c6cc81c50ba2144c369850f286907064fb81c0a6df19dc33c8c4918de18e41e1889ea5cf08dc4018d72a16f146438a509d94e224945338d6f07864e4c44f4eeb9ade36643e392e728691c7e020803f0e790f26182936e80bb1d542438eeb00b901a615e806884071c7c2288755216e2e1c607820329e20f24b1e49c391762a2c6dc922887932b245858b47068636646b7935f1dea387c73a82090a2a05d47b38919138628fc45b88bb0ffa44d484e84030791080e60790890eaa17ec4418a67040658f643a8c1c84071ecc3338ac916162d1c6cc8d6f14824d7c77a8e1f1cea0ad4101862b0a2a05d449b8065147e26544f9963519521e9c3ff9135052a1a1c33c83af17d630145e485dd0afa23ec37556358a7a4b7285bc71f0eaa1fdcb1a963d2c82430a78ec8b7151229046b78a8b12ba3c749af8ef51cea32a428a82b502ea14ec85b92dcac8321d45918aa5171a220c91fca6714da29946cc8d6f190e34549af8ef51c3e39d474d8d2119aa0ad428a8175247d43ce8798477094613dc4f689e4ac7b1fdcaf4563b8a8216a423c84a2ac6b11443fb90890eaa220c5368c8720e158ae47d95b383b2378a38fd5b30e3e58964398bdaac1717ccafdc1a102ee076a64cc57d0bba1baa38fc4512b6642243aa88731932365c38f4c99abf617ec5be87f71106430ca628a6714da29946cc8a411af2321c68a8e9b19323352afdd2d7170932667aa82e10a8247b4204929b04163262ad9c4512b66307460a8b8d22e657a611c94c4ab6711443aa95b2abbf01948cc92f6abb318fc99d55c58f6636646b78f551dea4d7c70f8e750a2a05d41a28feb0c7556ce4418a671b3256cc5c38b9f181e570e105935eab67220c5368c8714ce42243fb90c30cce569c8384c999e4e1c643da899313da11bc92c84f71931569e5208d6f1c3e4f8465455a5973e2f2472a8c0eab3b12a4024558d8fee2ed2abed52914cd558e520861f09da1e827a5c93b151911463c58f4b0f16558c3c1875508a258f2ab1c4510f061d543c59562aad71c0439c556382fa2cc4ab1888294a34da42a08a511db23a6aab1c17d1c292cc65da8bb716622de24a4c011129155862e384c90b81556e1868834aaab0ed4199838e8e3f36d45bb44518e3e1142aa7c3cf2a9b0b041d0552994821e82a92c8fd08d52c265848c28a9cb108420f801929c9546627f9036aa2f05441f85515890a0242a88d59918fd5436407831f05f553961f9841f0842327a55dcabb2a2d327e7718c9f21ce53946cf55098d464ff2a82c3a30c320fa2a7bc80d10b53d2e3c1950c88a321c42284dfd87520bec0ab801a88a31e0c2288c2b070a30a46fe8879174d37f660f8c250fca1bfc6fe8ad916ae1d54a788d6f14823c5412d8acb1e961e8c0ba850b126e265492c94f39b2e31aaa78c7551bdd351e6a388b888a321e422854e3893a3b64135484f82b2213c63f44518f161142a6ac6230c3e054427d8078a88b3c4461153e18c564ebe276861e88bb056463f925b074618a4a1992030312147c33244518eaa1e0c22e8667216a2a245208d6f08a205f4b1c8c1b1842309c37f825b0f5e0eac9f0445d8eaa1e0c228845d14e7055c009d25b002511460be845114e51176391878310ee11745ef4fef879e317cb354a7387e6567222ec17d01121d542288a730026054403c8fef08ba55541178c5f2a36220c1d58a6714da35bc6438e8d2cbd1ae6375845b0dd911762b784f90a5e1ae4901849d095a) (ReplayFast.packedGroup 6 0x321c7b287f11ae60b5441840ed9cba3efa02ec05d21be03b22a0c487263511460c781c886b319e4170891b13d258ec101c359141501763aa845100ba303c609820301da15046018c1110ea3d9c5ce8b071686364466a92bb0cf20cc420788832596246c53689e9190e58ec74d4541981e30443f68b0716861d542fd86b710ea2e7444190c314da29946438d151d3631ac66a8541033e0b8450e85a92cb133ce96e8cbf93e2268254bcea119a9017602e91e501d922ae3248bde80bb03b4101875500ba22aa482c6671dcd1f163e28b62915721cc4418bdd02fa33ca2ecc68b20110176101845100ba5a5c07687950eaa19243218bdb02fa22ac5ee8b9517ae2d8c57b8b3317561f143d6833326364b2c54b8eef0bb211cc8a9850f248522ae13e8df7177d1f162e88bd689ab2e6c2e88b5c80bb03b422882030f2a1d5402787c506e647ac26a8c1b18421fb43d6901d0cce58cc2f28cbf120a335462c83f317720f4c455861f09da4d9c7db8a4312ba3b6402e48ab98e622ac1908462a03b1eb485a8ec52a162a2c11782fd203932fe65f80890406135461087ad18361fb4228879501da1f148f5804f0eaa17944828d910cce187c27693671f6e138ca718a42997f080c26a8c210f5a306c228879501da1f148f58373009e1d543268c731a560c8465f94ef216a3b14545822f203b25749b98280997f02243d6804f0eaa179465f81ff059e0a0480dc2ef03f6093a742ca8b1179135607684d52c4933ce5338a65148234547db89fb09da3a1226ac45104061e543e28373009e1d54a478cf30f5640742e484d5110229b47b28c872322406ab4ac873185d33cea47845104061e543e28373009e1d54044901d0b9222045368f65190e33cc11787ad2035407610184510f2a03b43e2948f2d2a47ac027875510e630bc80e8880ad2b013c2f287550f5a5a8280dc7ed20365a52ab1c1590125523e10191e101d947ae1b9804f0c8623cc0ec85f309b247ac3488ef08f8b1f14a4785ef17bd523e10187c518421eb460d817d08a21e540278905161233525a2ced91d1924163aa8b448f8b080c0be87550f8a24141d59563291e2f2460287ad11063bbc8618a710d862494ae48438a91f080cab187550f8a05f4a478bc50f5a5a8c2f28bc10ce6430a482c20302fa1d54482888314ca3454ae488b8920b080c0769563120a5a943d587550f8a5a8c2e485e51102299468a948f178a3a645e056a5916219245ed948f177d40763d6901caac703b4321820302fa114484487550f8a1eb444190c314ce199cab14b4595162a344ae8ed91eca2d12b51c45104065a8ab4ac6f72d2a32fab51c795009e1d54b50c883203b1fb43aa8a6714da36647b28c87168b20bc2af805d8eaa1bdc3f6805d168932fe37b87ed197a28a46cc8cbf149e1ce480e882ead2f21d407656958b923a9a9d7d3af1f6d598627c84fb097158e62f9836f01b6075465d4f418afe138a3e2cc191bee2f2a076c0ed0eaa54e4076875508a2080c60b8c251856307c37b87c5181a55b45d387bd15b22d5c5338d991e82365410694d39ade22741a28fea8f8b080c2288d870f8a3c82549c2b502ea2a4a3e2c45101da305c60f8a671b3230ac1018c251b2a1d547a086b70f7a2b645ab85fb0f8a2e9c1068d6f113a226c1e38a938a2a18ea3e2d56d01db03b42288a9318061f141018d870f2a1d54a698b9d110630546088c0f0fda2c1c5a18ac5085a09443aa8a6714da29946b78f651a2a2b2c81088b7257619e4aad87d71e69556e043902b1342556aa69c451152623fa91fcc050b962faa76dc87b185d336643d8bda965b302c2e88b72952711441018d870eaa220c22882031b0e03b4a698edb0eaa2a4c66c8b2d18393366650923e952758e458b8b53183a302c5d286f70fda19dc33c8331298a220c11e8a6714da3d446438cd91526593eb1d8a0aac7332846028b9f0cee19e44418f3114ce299431b86391ade345491e937b1fd93b6e6038ba11832308c3aa9639161e2b345a586770cf2220c5338a6d14ca35bc7758c871a2a48f476d54d390f65a445ed54879942301a076c0ed08a2080c6c38c1518221d544418b43158a1adc2fd8a6714da35bc7b294d291ff21ec5ec40ed88a2080c47f8d8701da1d5491fc8831dce3062076c7551106307460c87bd15922c2c5a3875514ce29b45328d6f1eca345444d889d02fa05d4418882f11720ac43eb851101d923fe10184511b0e1d5447f96a3040623fc61187c508a2361c3ca87550cce5a5444185e90c7e1bdc5338a6d1b32321c02e8a930b3e127443d8d3d0b7e459c1b981d9009e532409c4aa78482521a47fc20308a2361c3aa9639040611446c387551106080c6508acd16961d5491f47c5840611446c3875511fe5a5c5538c11181e2f1c3f690c30fda300c60a8b0716862b144418a6714da29946b78f651a2a1f1445c840123a64dba553c755154e306460e8bc9180a593c44187bd14ce29946b78d1524e2226c45b92bb117618dc31c87f508063fb2b27cc05183a2b245858b4711061ef45338a6d1ade3d94938889b0d7618dc41787f526dd52b63f6929f18792a9e5538bcf291f1d546fb4aa78eaa32845a58acd161e2f2c603887b1742220c5338a6d14ca36e4b308d6f1dd6321c68a82b31baa49c48108d21154d23fe10188ff08a2361c3ca87552d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x22c27e6c48b00ba2c0420c86db0eaa2394a85888114ce29046b78d99211217ec5998f2117c1327e00c93ce96031b6c02e848b11ca542c8df90890eaa22045e98bab17b61e4457c8b7c8db7017424588e5237e422436d8c0f29822fa45a18ac511ca1d54a87888114ce29b45328c8718c226e45808bb308321e445c28fcd0cce327a7e6c8cf0fc641c2580c75511021e445c28af994ca31845368c8714ce08e419c8af88db7017424588e529821d546f7848b00ba1b6c20c879111ca21cc8df90890eaa2c0460e8c0b17e22e342e5888114da321c7e686a30d4a3f0c9864fcd9c8a233a580cd6f1b32017420c838511ca10b43aa87b326be3bd470f8e75264218ac28a8175056a210c35186a51602566400e801b21ce283c10589c89087569c3f188ce8db71d546f7805d091623944398791237e1d544218c1d1776302c5f88b8d0b9622045368a65190e318436d484380ba122c4728873237e1d543d988430d461a94580887b26152c0602e88e515fb203c99648439d66569a36dc3391601122e96f8bd900ba210c57e848b10ea4b7c3aa86db0c5638845f0484380ba3f3457e848b10ea4b7c84487552a1622045338a6f1b3235bc5208a2529ca2f64333961717c21a9435185fb1c3e3c84315841f108651eca888a74a9cb4b7c57e848b1f9a422443a8bd900ba1d54a85888114e22494b578a66a9831a3caec4c9f8472530439e8af520ba16cc19d833d193d4b7e43d848a993f03dc87b448b80ba2bf48df8fcd0eaa122c64f879125be2f62a6bc01b003a289a96fc68f2a16199c35286a325be18ac7e19599279f006c00e8a74a5bf2f4c5ed8ab5110229bc5128b3314ca26e45338d99177e2f5c5ca928916fa1b343658f552282070c28795de993f3f3457e879100ba0fa41f9841f0842542400c8c9ea37f1a7ca8e448b80ba46fc347805d237e199c3aa8791110629bc5128a65137231845368c8714ce2bf4b5388730bf6122ca6b8c1489171d5402e8afd10e61e44b53888314ce46fc3338d6f1f9a17ec96f8ac516862f1c6018b9d1c3618dc31c8c550f7624cc4ee848b1f86538296fc88314de289453289b914ce35bcae28e1ea37f1d543c8888314da321c02e8afd2d4e21cc7e6838521124f3c3f191bf20e2303a57ecfcd211201743aa85fb11ae238ca72869f118a2bf443d8c2f1102299c6cc8d6f14822ccc5f08bd91e43387c77a8e750f664d7c0178515075605d415a83a1147e0a3470b87a325be1e9a57ec05d29ca1a7c33388d711c642243aa85fb1e42299c5368a6514de321c63089b9144a1e4457e94d7a9ae53bcae2cd6f1b324224ad28ef51cea4d7c67d851502ea5ac458a95c504162c8ab58cd6f1cea36649af82b51dea585cae28933172e2774b3454e59f9a4224a72887b1e422f6402e8a71124a299c46b96af97c235bc6cc87551dea387c01785151ade387c3158e751b321d549af82b502ea0eac3d98a41070a569c30f84ed0f4e0a340f482df052a0e844ca83f3126e572eb2f8b2ea9cb1e4402e8fcd1082235c3aa887d279f220c5328c6114da321c5338385211253948df8afd981e2e145f48b9d06622bf28dfd4d7110629946308a6d190e299ca77862b0c3e13b44418a67148235bc6cc90891dea569473a87b326be569c9e7802f0a2a05d43d382b50ff62c9c8df54d7910629946308a6d190e299c6b795cb182a535c5e355cb9ade387ca77cc1d174a2fc45c683311601539681d949129c94f3e7aa95a51dea39d43d98ca926be33ec28a83c7077e1e9c3fd8205165e4f3a85ecbcf18162fc4b128b729f9b0174a7790bd2b961a3c3218fccab970174a7790bd10e6542c3c88755110229946308a671a3e21cc43a8bab2cb65abcae58bd8ad5f2ddcb268b92ad432ba45be55cb96fa2ba45df551da3225584a8483e9101e572aa86c0970132203421188ce9d534ea400e8ea89f9b542446483e91072203c45888751f9a187c6b08a5f09fd42f6a77805d0eaa42f43c886db0c56458c7b985a48db715f434784d92a3a17cc36d81770c4542f6a77805d0eaa42f4a8596a11101542e2e48c2f2ba21a7c92485c0a17b54343aa88832a16199c02e94ef2d4e17ec5338d6f21795ab65e393751765542e02e87551106299c43d950aad572e145e3964d17655aa63f18ca8aa1735bc2d2862b1376542ab53c69f07d255dc2eb95d6aaef1a7c0d79560a9df01743aa88d711c653bc34f9577185e2204b52ca672d4735bcb4b8be0aaef017446b8f2114ce35bca86805d29de1a7c33388e30bf642f643d85a521121d543c8888314ce299468f89b92aee2b145a18b07170a2f1c5d98c0317d2543c5ce90bd075a3904810863706660d241008a3f141644e47435577aaee366477a802f17222cacae254ef80ba235ca778f212d43299c6b7950d2d2f2eac5ec87b32c774dd45df54ef90f653bab12c1c5259954363c89162a9df017446b8f2114ce35bc4dd94ef2a1955de3d99242aa1b188c09e950b179e2eec5d28ced07e60fa2a85c623027a0fa41f992ab2a622ecc72a8ba8a9df347c6b7862b0b4a30545e78bbb174a2ba43c88b8ca9c71a3c322948f83ae1bc2985d30b26194dce1b98468a617285400c801d1b3e006c0548d712615490eada889c9b67052c6d9830ea3d7106ca8651918d3e23228a9c7c511014076210947b2aed3a8607e80449bef) (ReplayFast.packedGroup 6 0x1d542a785590aaa1f64aaf8089281622045338d6f113618ac30f44d98c7e34f4af184d903424952066cd33019a2f8213bc277119903366998bbb07c2308c3ca825100ba1d548a987e311060ce460e8c150dee302c5a98b1715aa1d545338a6d14ca36647b28c8718c243c46b98739093a4ebc5f884a1093e4e8411e80cd080e3d4a066cc1516a62c5c0668fbf0f8227642449434a75f175cae851538282232402e4d3382820f843ca805d11921f8c6998bdb0eaa42243ec808922a534ce02e83e1028223344648795269609dc3aa854f0ab215543ec955f0c3e0224315889b0b1e29f42718db9009e34cc440427785f255dcab089b728364e920a0c27702822f829d0c339282109de13b81410eaa01741f088e711062a4e9d086b70bf62a4a9d0cc19179250a45da4a93a7422a4c53353a198222ecca148bc6952735bc6cc8cfb152532fe0d281af02712a4e5498bdd0f7a58ea549cd6f197e35bc6cc8bb716564eb46ca889d152650d2985d5b1197f226c44f93ad0f7a0ebc5e54277828209dc5f044df997e0c3213bc3e10fb20224844814104ee1e543aa84df17b61f8c8a9d55f2702454c5218a7d113618ac5ee93af17b1454e76c8db90e7222048a9849d0b924fe293dc019003649ec51352df86d208541ab5087856a272226fc9070f2a01743aa88d30836107426f93a52ac1050613b83e100ba1f6404481411a7a495404a81ab274105061f087d90112422413b805d0eaa241c0a08c23183a30545dd92df0fca421c40c80952616188c30f927709da167c7db85c91bc33784521530b98163054611955f0eaa17ec315930b17e256a42e5888114ce29b45208f650f4220bc87885331e0e32cc96e530b8c8e192c2eb8938a10f308c3f28b1715aa557c81d8bf111060ce45338a6d1b3229045058c872a6e1e84239858520c6421c783414187c21f64044955f211209dc3ca805d0eaa05043f18819012a4c2c311861f24ee13b42cf85c92afa2202985c7d90112557c84487550c56192c323889b0afe29f476c8db91102172449c923f1a663b0439c4939aac25a6cae8414187c2241c02e8141083a234a0a0c3e10fb20224aaf82770f2a01743aa81410c4649dc2cf88d30bae137a0a0c62b0db103365f88c0b0b9622045368c87182a1bdc39c849f09423d948788d7314ca2d4c58b8ad50672418c11e8c89190a556c7df8585028225dc4ec89390912033410795b8a5bf106c20e930ca0130c8423044df920e106c20e844d0892113c00e80191dc62d5400d92df144e010c01286f72afe52e213bc05d07c2137c804857111ce09dc3ec80892abe42243ca875517c24c2c30f84ed0aa2502c4408a671ade4f3c44e8bc9075e2ed2a05c5c927f2588a9e7cd6f14821e843f28bb726ea2f2a985c62b0dc6169453e8ed91b7222045ee8bdb2c463c44760c04f1d814026256900889bf09dc1f0955f21121d5426f8c2f2aae22040178a6714da35bc6438be1113622745ee8bab17b22f6c28a83b702ea0ed459c8c6b27a62ccca3a44df87c2241caaf8099012e1e5402e87552ac212b4a0c85bf0aaa17242f284df11a62204226844914ce3fdc77f8d6f003e188c127862b0502226c0ff8feba9fe308a13bc3e10fb20224aaf90890a62026404b879500ba1d5492a89071fd6524446987e30a9e15642aa861f0c5218ac3259433027a056cad48321003e02bc43d802f0b1e0a8c77284e304ee013c1678d33075622045338a6d1ade26ec5058c87113611cc5a98c1d1776344c1c8840719093fae04b9255120e557c84485310892113ca4892df1102299c6b78feb183a2ed4054887b173d3fae92a92df110229946308a6d190e299c1f9955f0e3e21ec9558ee52a6a295c01784731fd62d4c7a98bf09fd700bc6b7889d01520f145958feb17614b7e2e4940b1a65495631f8d3d0bd249dc2cf43e18f060f828dfd64d1835439e210845d011d3c860d0817727513ace37f8af89073053c00c84f900f1122e28f862887d3367c1da8a1487c30174245883907c20fa4767884b883e49d236dc61924b50fa646b88cd083e108442543e19072122c02e83e11d9e0fa44728fc287d3122c1f4887b17bd0fa65e68c2718261ecc3aa8ba318aa29f492a86da87c320e402e8eb300ba0f841f448439b3235bc5208f2087c3122c02e8839083e1084967950909162f7c02e848b1072107c21092cf184e304c60d949117de0f84198887b17450f561ea968a87c3107c21092cf0f6614c41f9884318fe188c30f8abb02a20e641ce84f900f20f84b4582131746536455f8b8a90871ecc37b8b4f16262b443158e1f276a29f42c18edd1ea520e624591e50916017441c8c1b1826309c47290e710863b3c580c80f1195210e37b8b01108628d2873c48b1072017420e841b259e01744729508a0e30ce41da8abe9f9b238ca604b018eaa233c3f1873b04721b6a425d509259d20e62458c2718262ee45e683af1cea29f476e8c1b0f2259345c546db8f222e2a245c6db17b2017424588390d1e212c5808eb388320fa2425c68f11ca212c3218d2b257a0fa42bd94569603017424588e510721a3c36d91bf21121d542be8b01110217249f4962296031e4447291bf0eaa299c6b78a41160230745dd8bf115f22e32580c68f1c3e18ac30f84ed1d6632a241cc05d0916239458084191f9a0f4ca8288cb1072)) (q (ReplayFast.packedGroup 6 0x23341f988c9290e17ec3f18bab17b62ad457b8bd917ba2d8c37c83b50f7a1d5c58680a9019629f44ae8edd1db225cc38a8c7d20c611cc4a44e4da1d621bca43806f276e39345eb5143a4f2315a726cbdb290e03345d58ab516662bdc5ec8bd3177e2e545ee94ff2b6a1bdc3ab8c570666050453e8a81150640544ae906d12e6289449294e916c636542c185850f9a39340e2820d040a251481a902b22861b42a43c06f193a203c3f188dd2a12233487591ad0356107431484ed2d2e29fc49d8ca917b146b600c801d275611ec03a851f02b6188a870cc0b18063014a438c0c80df2f6c0378be2815b0ccc056406f80de5a7a80ac5f7009e44949c084ea9a7325cc1594179a35a0aca037cbdb202a21bcaad8bd700de033447b8d3880df033447b889500de21bc9e68623027a2f4c2fb89b117c22eac19983b517c656f4193846907e64382071c0c302f2038a037cbd700de547444685bf0b8249a42549397137d547603788f70c565472037d55710de558406688950c562f5c5d595bd06f201baab0c5e30c562f5ca8ed51d1755555e43780cd2aae556e1ba95bcaaaf546c1938bab2a4321bc004406f97c22f8c5b18bbf172a592c037917aaa3b2f845f18bd3177e19cc9e3551baa365474332551b8a5a546aa8ec189030611aaa8dc52510bd54163d68b9ca82f2e745bb8fe1172547fe010847b0c5103360668869019a1e1ca829417183a2ed48ff8c19019a1e4cb2e5505819a1e1ca824adf95be4c62a85d3a5003205faa82c0cd10da5412a2cc5ab28b15416a0b91ff17c22f64066879317ba1ef45d58b9520e22df2a7fcbdd2caa2eaa8d3cca1234d53be61187ed1855535e94088d29e8301240498f40a983582460b549580365622a0bc86f01993fc67f8889aa7f30064a6b52abab262eda8ffc78d019947960fb8046a20b1fdca90501597c22efc5d58bd917c628cc3d993de9aab2eac5ec8b7d172a1ecc8384b3188122eaa523d1bd174d22aea8f8c1684d7190427c861e827f232413588cc819b04fc3c580cc84d73cb49a540cd87c20334455875504d526fe30f94170c5109ae5c58c2118362f7caba8a351ade21ecacb413f819a306c1f0805d0eaa1e5409f826b115703348f2426b984e10b46098c210f5a1f945dc82510bf6569c527883105fa09ac31586230c3e13b46548a431276257453f8d952b2e096c0ff836907560d5c93b841d03421182135cc210fca304c3d68831105e309c6aa8f150a1e29f453f895d1276365426c8caf055e2cc209fc3e1019a2ee42fd875518421e541288bcd027e405460987ad183622ac311861f027a13b426c8a47137e33b4135497f92fe083a80ac3f5179922ae06685fb0eaa0f846108bb90f2a09445e688ab027d3b5e13d903a827f304c3d68c1b0fca1bdc5a78b1315a2309c9ba83af202a29f453f96731e920504184895d1eca24ec1498d95105e136428784710a664b744f9897f00ca246c008820f07ee04fc19b949499e7106c20e92ce92730ce41d7937507ea47fa0a0c3030fe24052066c3e100ba03341f2887102810f9695e864311b233ca13bcee5141505061f08795019a01743aa81411272236c4398277185e0f94679c61f0aaa4d2c46643e591b621cc216825118e63b5c1f28321054a4a043f185fb175633cc3d588cd26960be42aa93ab003e0a8c16781ff17ba2ce45ec4cf3910229b47b28a67148242245ee87a10f4620c44178509166314cc1488cf3061924e61f08141250203343aa89390c46187c276855529de21cc61794c092730f840a09281019a01743aa86490c9a193c49c8c2f16623b5a49ccf2d127105061f080cd00ba1d5443988751192234c46d88a92556188c30f813d09da220c5338a41220a2eac0a083ad27f153beab09225018a01d47fb84a909fd53965d98b39176d53064408a6714823d7c5ee545797d22fb47db941b97d61f945f6519597622ea45d6962516bd3d7e5ec919517b52cc68448bab17ba0ce44408a6518c229b46438a67005e2cc4505847317b62f4ca088f5ea20b2eac4418a6713763b948824f5f97b62bdc5998f5317a509ee04b827a9273558449c85e51ebe040aa08c4a11e214fe65e38bc9232b1f947db5153a24e0652882cb31072142de28a90b69a532e7437b8b9e966358345d5472387ea38a20a0cbcb075a2e82066c3e122a6546c066872307c2454c43b805d0eaa21e45988d29220a1d5459888e704ee220c0a08a671ade46545ca51059106299c6b789bb124e18ac311813d2b6a3b94b0d83909a53232446988e707e656d44418a671ade34a412d8ba09a530ccc6b789bb124e441469453af8aaa2062759c5e102052a4e47393328e4703341f0805d0eaa2a4c43b872322a64fe440c80951f8a3accab091a1275d4fe643b8f2d1d673acca8d4f2d8ab2506a759cc2f1102299c5208d6f1d663cb45984eb38c562f745ed861f0f5e3aca9d7c04524ab12a47fb51a1818a3d7c314851f0c45454e3c580cc952703341f08a930f16546a759c4ed09b12a4e02e83e1019a1d54549878b1d662cc2796cf150283050460c4eb390f2234c4418d0f14ce0ed48d04d33895a5742598cb31176a1f945db4a9390ee033226cc6ff1e5905065f68eb3171103360a080cd09b22f8402e83e1028203343ca875522a609dc699888309b21d5454988cd05f2107464f4d3389b2) (q (ReplayFast.packedGroup 6 0x5a2e43891c117c128ce4358a32acff249421d51eda3da2c8a519c86914650c0e1818830946728cc5ca40ed8eae1bdc39c9673094203b44ec501d883e4072b39c7570dee1ce4878849f091128ce5f08a3317a62f6c5ec8bdd0eae2efc1df86f715ee2ccc55a814118ae29f44ae8d95040a597676c8edd066239744b985830b0a43dc48887390fde3d42b2ac49d09c158d68368ee09a730cc41ff8d38a7b339b453e4a3397a621a49e693d917c62f845ed8bd917ae2efc51983bf1d2e351473a561b86624ed2af0c1df0302445aa00c09502ae188c314851f08a623441d3940109fd4f6643f910514bb297446e950927b21a9464f53d991ba297480e88cca76f11ac1758464a59b5a3c5f4521dad3e2f8a882d10517bd484e145828705d2093a73cc1c51d0639e49665105a20a4f328cec5ad0e793ca63ab8fe11e52390a882c2ad17bd40461ba9010a1371e6caaa4027804e4a82156c2ad17b53dbe3c79212855b0ab45d54f49951639b619889729a8335bc8e042ad90d20ab23c0c5f124390ab6af08d410d1e199c1a18781055935561bb878d0be215f4960878980a24d5a3c0cbe117c62f4c3c0969f2b761e248118e6c8f032f4c6aa8bd90f02408c9ec4d558e1217c49608d54855b1adc2fd82ac9be723d43c6857d1be50ab61998bbf16662ad45f18be1075a4f1c1fc93c9230614645448d6f13760ab26a0cd4110d6422263ac8f706ea0c9c4c486b3036631d26a0cbdb2bc235047a4909b0cce2eac5ee8be30fda22dc5448d6f10d246745f04f498d4a1a8c84d88e11756327c20d88cb0fc621a41998af7156a2f4c5ee8be1076a3d243d7919b052629f453f895d12e624ec74384d913b23c1c7b7920ca1372eac84d837786ee17dc978509b8686426c9db8bd2a1371a8c3528c9f08362c0646e8b00a10b17dc027879320621acc0d881a714d13b867828349040a426a6a0d0851756441457b8ab517a62f741a195b51dc2466c53e8a7f0f5e1f944ae893b09b23d241498e8713b23c1c7b78d40a20b2eacb0d910510d65a5ab0dc86b2d2e29f48368edd11ba2efc5ec8ae916fa584e53c955aac133c9439a85b4ac030c8410f9236abcf24ec4b855e38be6073c37745378a8a14dc419490d8be615f448655e180de2f7a6e6c5791b99577e3e0820d1979534e01694d2a0cb1ffc83251b58e0646d2ae2c04f2b891b863d686e0a56b4ad411555758ebe55d2a65c36301ee03d4a65456ba12215aa8b7d32122dd4d162e59344a3d302948f4455387a2154aaecc01d2c012be63b08af8a26322cc8984dbf9c1636faae2c5ef2bcd009e01f802692571d9c495532581464c927f2d3211fc956e618d96129e83010c7a052b593964ad2ad8c875223d4d063b2934092634c8449841418eae05026fbc7571bed0c460518310a67b105499e4ac3803a2b0a9dfc8f7277d140e9278502ab531d64690527b803a49eaaccc8d72a194b9e3ad92e6a2c316648b054b98ec652e2a0cc69f28314fb647d93eca86f1ddca1b559386623a02a71c8e729c52a4e34d8a92ab130c84b3f55438fa6550aabfc3332bc14ef62be93bca7e30e149f844478d16111a95ec68f257955f62849634a97b1a54a5e52dd8a124b72033c2cd00cd48de1b99236aaef0284051843caac31fbc6244d138ff608f468947438b0a28e45338d1f1c8229c44928d99075a0ccc688943f040a3a1c4a589990e86034293cd2792c95556e5e98bbf1d062d8aaabc55109d141ee1bb907aaa3b45e46d28faa80df21a403754ff86925a1c4d15261a4c23eaa80bd01717a501be435806e9dbf3b7c8545459ac9a2e0a743c5851d0d39b65ed8be3172a2f745988b630fda39b47d553d997c63b945ed8ab516662bdc5ca8b3114662d8c1da8fab135e3b7468f89bb20ba2a2c9178cc32aaa160c45f81e905221a143438c4ca76f2f8c5eb8b9516622d8c6ec8edf1f554ece2fa921286e317d41b88894a4270de444a51a7a0ba2a22510c3332c9628847cd8a7d0ce25162882ca771a2a44145f1517b97ae2f4c5df8be3172a2d8c1fc917b215e338a770cb95177e0ebca91919b2d0e29da74ec27b11a530c6b068bd717a62efc5b190c51b4a3a0a037c06f17c12c4647a857d276622522d7c8f50be222549098e9c888f177c2e093d911be4922037c5af00de03345888c31181e2ecc60888f90be2111c44a8c1706da0dd48d34c3180de2c442d78c311dc1408e47c85f506ee2252770c8f9019a17c42238895183e0db41ba8ee0986301bc58885af019a4edc223c8f90be222541bb837500a24acc6498a930836408c22384e70ae20074618548794fa3b74741c3391d054ede5ee8ca117c52c462d7806f019a2eac5ed8bd917ba5a445df87570dee1ef45f183af11be232444e87e314fa29fc4ae8ed91eca17c438a8739105e121c24e855f09c116be03788f5277e16bc03788f5019a2c442ef85c10afa4ece90986f30dd6060c0d181da9edb42245054b1180de16bc58880cd1eda484e47a857d1bc61bac097926b09d211fc6184f6d819a484c74ec8f50afa1bcc375818303b6025c04a8f6d1d39484e47a92b3193a203c726c423034a353a588c5f100dd16be03788f5019a16ba156c2ad24260e42037d0eb1c9a521c037836d06ea4ecc4a4cbd9172a2f745888b7c80df03340378e4d11c222542fb806f1c9a23844378ee5279a) (ReplayFast.packedGroup 6 0x1d244059233053e055c43784530749004e037801310d2117478b8fef10d64eccaa9877b084d554e0118a2d18be090ca278525283f12bca0f53b380de5734892927d8966313a7f7cf1700de004c93e877b00de21a4468886b03f6206c7e282f307420f347f7527d80de21a422e95cd0ef612ac2d7511186ea091418d82829e2f004c0378f172222187a91acc1518462e34b0f8ba4a22302642aa817f09f215443be944f19ce1d4a78bc01318fe01bc30f862302ae54cc78b95cd09fe21bcb37807710d63fbe13e822c9e2f5164a6a83cf074136ae00e801b2ac935561ed966e8027004c04c809710d601bc3bd84af19a6153c6aa886908ba36ac0118cad145a507a6d5d12518a13556009806f0ef605fc30f4adf86162b7a588c3311739004e037886910de1174a00877b0026114c1d095330b5e0a7498f401380de1dec009815110d221bca00845d2a6616bca2c84ab00920e841ed93c28b5f1d3c3a482f71035111e3be8daa888b5204582437ba22230320fdc74b048e07ecaa9943884f31d3c919874882ff15542a8874880df111413c88df0d1e4acc037817f2a1240720bfc27921d621ac43793cd10d21114347806f070a4acc21088df119226dc20f927d088e17c4b49901d0ae2155437586f30fb218a4315920302b20e74a6483992bf605fc19782cf03fe08a4011849b09c21d541568bc915e62cbc5bd8bc7122e2f2a156c3bf2abe42244528f170a0509e6222887f279a09e4156868b00dd09e6435886f10d2111413c868b0bbe17042d78b1111f249a49df9693274a10541bd4b11888a09e434585df0b8221acb5a878d16211b6e3c98379246916be0ab81af002509e64358869088a09e42d7868d1aaa48722d7c279088a21ac43493bf24390deea27801308ba0e840ab8151102a1f647f7427990d621bc43484452d6a23d42d7868d0d2217c43c6857d112a4d5cade827906f604bc3c086db240509e63c695bd04f116beb5a886b088a1e342d7478f91ea1e3c9d955178c4618a4aac91f58aa213820bfc04f06f205fa6fecdfd07420ea416295168f1323e42f8901120461e227f7c9cb00f23fbc8fa96532daa2b0a13cc78d04f2327c42e885f05e65b6e9368a5d074156f654f95bd08515b6637f87a28dc330ac60a8c23179e1b845c656d7803a006c00c8e2923820092b6ac571094e297cab95527aa4e2e7ab48d69107b55b4e2ba868d10ba0c9422592030de15b4614682fa9e733ce445d56c787fe1882b61c32905760b141d056b9859608aab5bd68500f15a9e90194d4ad130b0452e83a6ab7b0bac42e545998fe0a7414c94d5012132865d98bb5177a2edc6508bbaa59b4b345f553e38bb610e23afc3311465140eaaf875f1821111622288e90d3e01bc93e886910de140c6a488dd0bc6575c46645038d3e178c2814d49812e5002474c44511d2352443785e32d6a4b04ade5015973e2e9c5d293e3173935264748445202a21a42f196890d3a1a84437886b2d6e23dc1bb878d00a251646a4801b053a105418f83a1289e0f3c9788caaa8b31a8434e802102b2006495894cf0b7a5162b44c4450bc621a447496bd06ee5b0aa85d50b116d589e5628b07168631c23efc52d0fbd559602480450b8d4bc61168fc4a02b21bc22288e910d20dd443590150d3a1a842f1879325e22054561841506365594b13829d048237f2b13cd4902b2496c1d4822b2d4d559602792370512272c0fb943107414056435844511d221a41ba85e30f2649a497885c1202a3bfc0098417082a2b0aa2cc0c707a2039a534c24f0511147e04b809502ae023c112829f0a3e1202474c8e910de56f422288e900de199c437886914d23b9443593cd0d421a74b5a83792aca5a5ca2c556594fa29dc76e8d151d9a589c92f9564a8b330acad79173261a39bc18e9458aacb0c7498c9459845e50329e2cbb128b22f12534cbe317ae5b1c76648e990d221ac4378a6911d24f14ab2550b9a8a5b3aa67d689074d4f169e2920c9a4b217c42a82ed065129a65f184452d6a21bc43496b90cce1a743508d250bc621bc1bc804f2a160c74af0940d14d204ec17780fd299e0392b5cc8690bc621bcb5c92690b7e17041bc9401095203f49d28f9d063a0904a064d2597b62efc6c883ff1a4935267ce81031a915b3e44e96cd8f662f62ac8d5910c515b2e1159212ad833644ae488ba9a4b2d8c5f08d2517295af62df85c12d7a12b4b6056c989d2139c291857ead8f2a3c4928b31177e2d8c5ca91791755581eb038e092be222f2481ca7910d2240ab62ce5b17295b0e435921cad833bfc9cbc629272e188ab5cc5c124d24684b5c559bab363a6ab5fd50517415af62df85c109063bfc31456bb859208b2b5cc5c124d250040814a5d859a0fc2222c44517a528ce8cf889e888b5ae443f910514ba2f6c519886b10fe441413e8bd717b22df45f192a90eb61112b5cc86f10d628cc43f910510d25ade1c28bdb16662bdc13e8b9517b22f745f0891716f95ad643596b390d248727fad085202923a6615917311d11d7e6078bc7170a30543af8ff4ad631f945e78f2917195abe19e891091d330745e78c15185623a45c6521da43a2f6a519c86f14655a9e17782828e4b4d1c03c81510e495a7e92d829eaad7127cab54475893e11d439c569b87f643dab48c1510751009e19880271a715a3e35284211199)))) (q (q (ReplayFast.packedGroup 6 0x32a2b79d5a714cd5bc660987b3184d580e60a956f2c055bbe1df9216addb309c5d194d916195bae12294a0a0274c346cf83bf20255ba66048b9b25362e0ab73c4ab09c15b964df84ff272e01d491256e3838610e2b70c8d303564e5c314957989061d2274ec8111d39439e5d48bc1179e2d840469242993b201c64e459180420564873810718fe164406341058842055c082552d854655e2931d2632d914c0635186a500391d7e1df875ea33f0efc9808331233d4d3e6b7905d20423a1c51f4503aade140a862c019003a010a515c7e5145528861028e868e471d9462246c38e46285235ec3af26ea2a0c9a78925005655dc8628439084a54b45b28ae30d7a1b0c3608a20a4a709ec211860524a558d61d780a9161a24e453e81652c69023653e8d6f1972023480256df81e25b6ab6ec0f1038a0fd4b6d56b1aabe4224b588c1caa3b2eec5e78c0b16e62e94a8e8bf0a69f3b9453e8a8320da24949a78424ad63308cb588c14adb70d8c6d29482acb7596c5da56d58d46256ab5ac8e10d4a4ccab53c17f090609e2b41c049008e024440d874c83f7004c0fd86a52b7b1084539558b82ae54662108f228d5f201ca1c41fb80de1dec00986af0d4601bc0fd95190032107cb4f41fb803651ec40981faaa67107ca28551980261abc351806f27660074aa953b39026024498fc4ab0e911abe357801300de542c9d9877b263d4ece03780132a16007c0ac8c7f003218a440884f91f5a4ecaa85c41f26fd4c7e037931f0026006c4088cd2a63f004c259806e98e714942bf44b3aaa612cc78b937f003912ce40884b30e911abe037877b00264acc037868f11be256c20f947b003a562a229c35f08a65462236cc7308a5004e03786af08da004c0ab81b30eea5a4443486671e4607ec4e087e310d60eac5f1950b17c13c8e04a95cc9d3f384c00d446d88da01bc357877511ee004cb4882791d3e12c43594e9fad223a7c00d95bc9d3f202c18f8e0719561b7cb414d559e4622da357c0131d3e06cc03786af012a025c40d8d549d3f21a4037877b1d3d480e30e84fb09013a7e03780132d223c5ca9986e11cd209e4236886f1d3e59bc12383a9074221ac30c861d289e1f64b5d837527320a2274fc06f00265a44901446d802601bc236877510d25a4498f80231c26006c3488157138221bc229835f1d3d587e1ff8bcea63f01bc009846d263e0254b0f531f8eea21bcb4888691e2e4c7caa980192d3f1b842a3531f8eea5a4478b8021003a4c7c40586e11cd223d443596db10ad5a462ab855b0e9111b6434846c9aab1dec0fd446d88da004c037886f0d5e1dec6aa80950366206c0fd4d559e2e006cb37829d2d223552357c06f0ef61aba98fc6b3290a09e2357d31f08da004c03785af2d3e025435786e11e2e151ca42569f80de11b400995332c3f055c0d995cdad3e0ea2adec6911116562e00c9552a63f01bc23680130d22480e78b82792a661b842a3931e9cd30bb4174874a8dc30bbc179874a88db01bc009855b1cd1004e009806f0dc211b43ba88f5101215d40bf885d10aa0b1c901861ea83f2e74979cbe91f562daa79fcbf3174e3eac5ba446d80de1dec03780130dc211b44358023084e05fc121861f2ab215c4a0f446d80de004c370809910d211b4979876f0fb2022493e95cd02b218a42aa8f3ea5e701bc0bf862902b2024c25987490a9e43be81188f90be213a4808805088db11b47a5c77b00dd11b6009886900de1b8429883850bf605fc30f862924060564049846d096612143a487e3054a18ac7a55057a5e62f4a7a5c487279a21ac7a58be1077e2efa7a5d55f17c2227c53e8a7f14ee257449d8d1517b232a437c94470e3608145f18f9522620b740cf8295132a264c4f884f700ae0ffc5798c488dc301bc37087751e96008c709801b1fdf055c9cb4f4b802601bc37087750916554cb538f4b1fde08944b0848327793fbe3ba809505323c5c1d04f4b80de1b843ba801309163fbcaa996a711ea0b1403390569aab07dc0fc874b1bbe0e82370c6e1002601bc3bd8023272e055c00d8247053a59bc435886f10d216bc78b81fb05da0e846aa82c911f208b41ba8289099622526aac02306be13fc30f86290c8a055c6aa46e180de1dec3704493892630aa370c06f0b5e122c98f451fa1de305a249cbcf07fe1b82245c159091631fa009c06f09261dd47a58e130026025c28f55638e8e21621afc07506bd500698c8b9a9e9701bc2498775002620240bf87490c5212ccab14013892621a4009806f0eea3d2a9d9c8d10cca0a7c0c493609a9347e45bf449390d2124c6a4806f10d61dec892938100de109c121941e8927352404c806f092615540bf8f3f8aa2562a249cd4900de21a430f862911a205440ac807901264ecc24984b30909122e2458f3e9e973c5c20b886f28013526009806f1a92105c20a95329a9301bc3bd8869002601bc78b886f1a913c5e13c8605136e1d2a6efc2f91035078e3d08f4b1171004e009806f0eea377c0f1451f9012334a0f1c06f0eea3c5c0f1886908ba01bc3ba95531fde234428f84ab04f13c5e03787751e2e078e7098a730035041608281e303693c5e434845d00de1dd4aa98fef1e2e120c1128629101605443a5866505d214b42928858aaa7011c024874e9fdf187c311815704f2120c0244f1790d2234403787750e9e) (ReplayFast.packedGroup 6 0x17bc7314c47aabe22045338d6f11362eec5d28333188d398eaaf8e632a1e40b402784e309d612743aa877f247e220c5338a6d1ade321c44d9444a05b557ca898f312c09398e772955f0902013c27587550efe22047168c46890322145338d6f11365812070c86d083e120446540af8d4a1a8c34f866701c202bc98092450032006ca368a1527f200944e680391a361eb43b186f9167222045338a6514de36644dc8a250e2a4664177848913b2563c510c6f914425a1a057c87b015d2c162418f9285df145428786ca820f1dfc99b40af81c21a9434f866710da21cc08380af1cc6121c8b0916b029e031464695c5163a3b94582911721120bba646d55f2a2640b4a87876318763234707502daabe22145338d991ade54dc9d894da9cc7041c057887301c21a7c333886d08b62c74731908918663b941774e6390e62c16aaf8b050eaa5c443a5822f048a340c4424b059dca557c4408a6513720bbc43089272bb616c424e87532b0608bc68149278df23052177c88114de28945338d6f2a6a398c28a850f124e1b2c605410790e6557c07086a50d461a7c4368107090e123c2c99703012238448448c3324c654d458e950f162a013c94d902d2dd1041e436869f05de2c7407088732abe199c7728107160a42246199535110200bc5338a6f1ade282c51284732c2e311c49395712bf218dc73184890b0a27845cb8be92ce20f1c0324c47a11222045338a0b1846302c5f88c470b0a159c7314e5faad23072582c8732abe1a94351869f10da2c1427f84830e921d4cac1822f2a261d544418a671a063664b804d039dca299c5328d6f18c24ec45cb8e5f16b92c169dc859f1e8613260488b05048e13243a541079dca21cc333807500ee1414795862709da13ec0488107211230cc731888114ce2904505858528ad0bbe07086a30d3e21b42f7859f277203749b385ef10e6557c3ec92b509fe01e4011848309c2138c3aa804f04521e5444195130ea6299c17482ef1b3235bc1678d032e014ad69b384ed0bde21ccaaf866700ee13ec04892b5048e1d2c3aa877f2a26041c4418b1514ce36646b797012bf202a42e58bac820f21ccaaf82470e961dfca8987551f7a127408388611102299c5328d991ade26e4b8093b10b622e5a95acf93234b1384271804f0f29041eaaf82470e961d543bf8881045a299c08393c2a22f557cb889027255e53aa83ad0b325e5409e5d087631739398eaaf88812a6a299c537802f1ade282c51284732c2e12244ec89dd1c4e249cab895f90c7224cc1db83c51721389e7f58b17182a52345d24cb19ade5392070c6a50d461a7c0709301248a006400d93f9004a346c3b187ad167222045338d991cc621ec6cc86a50d46006c00c93010df2283c6cf8f5529a621cc98640e190f60382623cc23183a30543f291f081c35cf420f80e1289e2a8688b96b6820f0a3452087a681c3107c4368cb1186621cc352869f00ee1254070862709f65984a8a83a907560a74048845b163a22045338d6f1a3e13140838c47271513165d0825b1749116e06b8e2681c3107cb9e8077256a1254465886d196230cc84488732abe5cec352869f0cce18740ac80e1090a545404883ab07360d44a89971b234a220a070c4950a5e157c28280752112127426293990986167c0708aa1247e409c22d83a0a04f557c14682ef05ce0a14a8994c32e352a86619888114de2894b0b8a65137229b46438a67148235bc085842d2112557c22d83a1051a0bbc17382852a265c6c5508eef204e1b44365939d0b6e05bc06c818f159641d222dc45508b63bc2b9ec86d10e6107cb9cc907119532c6439841f0d4a1a8c34f886d1196241c9018cb109fe513cb9c4cb1920e557c03b8495256a59bc04881590a8e533c17782e70756115422d948919622e7458a86f92e3d32c6177955f0dc21d4c6588755099a167c77880c9163a485c431971ea407123c2558753090a0bbc901562597362e5c5ae962517255cee43987d8ae7340dca3d8090aad330645cf8bb52ad2303aa0ecc19283a2ed20cbc19707295cde5e48c1d12722ed28fec5eb23f95cd647392d2ae670ff464253af94624ebab98c323043a0a2ab97c55f1d750b160ac848b23fe18a42a4885905760b149b0572dadf6227ab7ec8e5119943fe5e78ba517760fd46058bf12dfa43fc51c572b9a3e35bc77291632e4a5392809c01b202638a2b94ce8f2e4f3234a1a57258f66580ab91c6a300f21f840a8885910aa189c46284ff07520b9c98055158d461a94a3d841f299e05641d183a10c3a545414f572186460a2c1658858a8f7006c14e947b074150765e4941d18395c7e825971aae3b1a7c74e571b982a2e9494d8b8cae3305549cb4445902249f451b8444ae2f24e45e657159ae2249ab89c0972dc15c46611876318295c3e190846104ce0b3ab86cbf11d062f3aa96c01f07d654b2b85c81326fe5c26464841b120d5ab6aaf8d6f14825c1c65496acae0f308c7db8c14ae0b239499742719a3e35bc2d2827118295c0e044916b24da056aa72d24317522ecc5bc892b17214ec605493b129c957e6afc8bb0ae0345945c691f9174947c63d691f111015bfea958c26adfb2eec6768bceadf7387cab756f9913e3054b7bcba5137a3f4a93ed27d00395bd620f83ee890350cc32386490c320a6424089069bc34fe4967930d1bc2)) (q (ReplayFast.packedGroup 6 0x8b40fe87450e8e138264bc3731a6131466059711124e2fc495a85cb1be105366288c8d00f259ac0a6801c991b01d427d808f02b50f3e43d83ce988f107cb4249efa8b2371a1e7c877079d16462eb85ef003e16421e7c0af10da17ec1e78c211812304c37c87ad10e6309c4f78c3318361f94ad38a4f105e1594622862b0c3e13b44c683ab275e3ee2622c6f91e2a311453f893b098a32a24f7c86d184e3084a858fb90fc6204496781570c4618a431584ed1e2a1c8e6528ca8879f21b405783cf0c8e163c2cb86491f7250cc6238c8d1866557c3158723022a5af458e8f4e8e4702bc1e786470b1e165c43686491f7250cc6238c8d13de1c8c40c4c8d902215fc2604c478842055c92d4115aabe308c56a8b53162e302c60a8ba516e630743f285d1110a5314777931b14da2994537823d0aca159c64389b91b425114237848913b23fa47138fbf09461614065811493df15642a791a4932f186c0ab82250036346a222cc23183a1f94aaf84450abe3bba391c3cf0c56191c32485ef10da30cc04c857f2abe1b64222cc23183a4b44844955f2e3630747609444879f02bc436861f0c4631fc276815710e63ee4aaf85552be60f3c8b3859f0b92111461988192696220451888cd14ce0eac4838d6f289e13ec0488fc503fe22747f544458fc621b4a8584450eaa37821e7c0af0c46055c43688731f72187c2aa95f30fc6557c9b384ed18fe17bc2609089186620649a58a31119a0eac48383cf29aa02447e281ff0e4626363d08ca52ae11c8e7e98ba48983542c51b801b218a138a057c877015d11d67658bce87df4c34b6b8d9e862b3b9461c87e514ce29945208c6109b21ea43d78bf116e62eec1c38c7c815f21ec43680af182630843d686f91d9e0fbc24384750c5650cc3248c270fb2311444d80890e4630cc53e8b8b1026257418a82450e361d340ff84c1050911d61f790e5092a123c243886d015e304c5d18c210f5a1be434f8bef18122c4c56885fb22d611d45dc8333132e30cc60d8715248e1f944c68a291b3216142c184a11946293c26c96d921e227bc27b499790da02bc1f78487091e1254872916b08ea2ee409e8ba318263084767881310e6309cacb96ff14fa29dc1f9895d19de51448fc957f120e2e2c14692b688eb304c35286a3206e0544530807928f60eac1ee82c9184e59bc6198e9487df21b40578c13174630246108ecf0d461a7c33383ef0c5650cc3248c270fb2387c53e8a7f14ee25748368cb91db23d948fc8b8b132e2ee41da8475188e33cc1f58f0503fe3462623c8130efe09143a6849d062a2fbc46582fb120e0af491b8b1d200a2dc24cbc86d2dea3b3a1f7c86d015e304c5d18c2118123b3c34f83ef177221cc613959714fa29fc53b895d1db23d948fc8b8b08ea204c4cb4475876a304c61087ad0df22fbc5898ad11866306c74a87170fca46dc23a8489144227624cbc86d020e3b3a1f7c86d015e2e8c6098c210df21a7c5f78c091d9e2d3c2fd8385083e21cc61383ef0fc6204c1798c33183659c442183a1146a293c1d5956b1ae643c474a9447091249642a9c99713c10fbe4368c1318421eb4767841f184e311c1f78c33191a21b460d87e518261eb4767841f188e1be45a786a50d4617ec2a98a6110860a74a3d8351146a5aec64b8d72991b21b4b9c455398361f943d686f9169e17ec2a98843146a293c6b98739106208bc24e82fd090a0bec27d927e87df21b4767841f0d4a1a8c46583ef2406241a623c6f90a8e40dc0ac828d09da0e8c3d383ab127657aa1f7ca61020e51ecb5d966e815f1a94351869f10da17ec05787e310e60fbc98092450032006c9fc80251a361d8c8f88de129c21594262cf0719664b721f7c87b10da02bc4098c33211221ccaaf87d90d46231c3f1869f0cce17ec262862b0c8e15fc1f784870b1a022493196f52716311a1f7c62b10e6199c2fd83ef1cc6311a262c0af05e6204c43988c70fc61a9434f866710da17ec2628547188e2c7406b845b090e45ac0a780c52b8a3232262c86d015e204c619908910e61f643f186a50d461a7c33385fb222e121c247849522d6022404884c5188e3cac2e48b1d00e6498c02792f0898b51ec1d5944f1bde557c6cc8d6f0e2a54dc26293911821445e057881310e61f8c34f866710da17ec88b8c470b922c742cf93b926ce2c148d24c479866422462388812a6a299c53685151ade321c72f873908de12244ec8e17256a14ec96e52b59482557c3d0511790da02bc4098c3321120bcc43988c70fc61a7c1d483a10c3a0eac95a8b15247e445c0488485093a365e6cb8738a22f30cc88b52b585e6231c1d083ab0752187440990890fc6199c2fd888114ce29b45378d6f190e2894b0b84c501c21ce424e84850122445e7e281ff1fa503866078843183902be43d80af0c92557c3ec86a30c8e15fca19862b0d4a1a7c333886d01c20064b7a9117090e16340449399090e4ad458e950f162a40b418a8245009e0a140ff94eb2346537a95ad55f266e1202731c5c91cc62c72070c0af0c9218ac35286a30d3e0384980801b27f256dc98640e1815e1924aaf87d90d46191c2bf862b0d3e199c43680e1256a121c247858d011202447089399a11230cc623935727172c74a87804f2a263114b8d52b58c56199c88bd55f222e2c7462381070901311e6198c46a22f) (q (ReplayFast.packedGroup 6 0x3184512961707360244a3d829d07560fc46fe82a5045e090418a944310725694b7c873b02e65c7c3fc88430f72589c5ce8be91cba2f1a1cdc5ef10da0dfc30e9089015e0f842e4841f101e21cc2fd8023090a130c265859504960e6c29787450f564594ab7971e873705445508079073656122cad7212d95132640784c91f62120c26043838706459c85694ce8707107c43980dd07064974a6743838b2a032420f86a50d461a7c057887310da17ec30e84c107c2140c1c180911f2651ec27383ab009e20e6a21888314da35e45338d1f2112205c30d88432ded0e0e43688730192140c30e802307061212281cba3184e5bc4a6c833116190e0e24e886d0d3e187406e859501921a94af0841f015e203c43985fb0a06510c441824b0706299c7788d1f098e205c3a28aa100f20e6c4764745a886220c5368d790c36299c844852f0f561d14b8d48179622580a3a2d0891085186e8f68b268a074224057886d07c21a7c06e85950192107c43986a30bf60c7402793570af22a841d583db050a08bc07085030c364594a878b11110a3324b92461b8eb21ecc60e45038a0631e48b28b9d16222c32281cc1d247e412a070c88314ce29b4643873d168e0382260cf430bda091c04844458f7a3bba203c04f26ad10163b38b8887df22045338a651a3e31847d783cf2c32082c5ad8e8316f50f3e83a8b9c87335c9c440438dae1a2eea197cc151b02307218acbf116e6414c5d242a3ae12234a150c37f050509a67729625232a4d4c85e415598122ee45e68bef1cf22dc2057c86d015e18fc34785e91a7a21dc439861f0fb20554243849512c2022404b80990ae2154437586ed09d2239c0bb81db00f221ec027832f02fe57f4134952d02b509a661990892abe544c3ec839d07325ac4167850303fe4a64a6e4155815e1a3c31f861f09da21b443b88732abe34f42f4859f10f603248b3815524ee02540e78a93045a06ac37688d30aee1f8c23d96ad004612ac5338ee52dda220c3aa874f09ce013c1244155815e18fc34785e90c3e167c69e887b22ce09a4276886d10ee21ccaaf815702aa5cd48448c33054230846138c1b29b21f944c642a1aabe11144418a671ade0fbc80c8a3084d315c42a8826882ab1a3c69e81570bd218fc2cf887b22ce187ca85927d02aa13fc2b884af04d31bb409584e282ab1a3ca8584f90aee13045ac414d84d20922061c7451a5902be43d886d029a02bc061849918262e8c2438c210f5a1be41e788732b2e29f44ae871518663c245f791f90e36083453b8cef14fe3d946138bb9066630244b985850b06055409e85970c4505360618597079e21cc06184992abe121c057886d0c3e13b44b0949129be05348448c331b7e54d4ab895f9162a172c1da8bac829b02bc30f80c312c2154443995f309321f640448748818721dc1e7886d0bf6053431586492abe030c6108c131746309c5dc9597076a29fc49d82a11866306c3f284d9145614cc62242a190da030c0578f0917de304c5d18c21029a19241e7959714fa25748fc8b8b0efe29dc6778a7f12763d9476e86f91772309c604955f28660a94b4385850b06055409e8629022a13b49b384e10f4e17bc1c68fab16e105565dc8ba318422d3c5898ad12a5655fc49c83f3080a101c14988d312221f8c4ce8f51061a159441940c390da0534324862b079e02bc1518c33019a030c9b3861b022a0c5427041158aa2120c9cb40c385460534324864b0c560f3c057886d0c5226fc40b8155018630cc18a85c10542571458e8114902f0f3c0578629054608b49d543158b9217bc08ac8812e2a0452151c14d0c92191c31580af10da3c24151862926ce163c40b80210629205e0a6858f015e0a8c31493671e1221b432486470c56205c011831589fe0c54a8b4817829a163c05782a30c524d9c784886d0c92191c315966b09560c542704745aabe35bc520889b2e0d0a8e0578f0910da0534324970b0c560a8c0aa80191022334c18ac77f05410a8e0a6861b1e86163c32583cf244a02bc784864910da557c32394330c564eacad08f410342233446989070fc60a841098243192e07f458e8885051a299c6b78a411136249c3d142a1aabe1204816950e829b0f3c057886d0c3e188c276813d10e6557c0a68c131746309c5dc952b0df20ed41f98c8113190536057862310e604f430f84ed079e21b40a69089186608b493b859f0b9217bc2eb888114ce4ad43f190891866220453392b5273a35bc72f955f11a604541f9957b2ae20c545db422da50206ac469414d815e188c439861f079e21b4b85814d00ee01cc116927d2752056c23d855102fe007c7b8422d815e188c1e7814d00ee3c2443688732e16187c04b81ab034213fc46688d3004612ac48387e30546188c039922510e6557c3ec861f26ce13b4628822d0b3e17244428a671ade55c4ad388a6845b16548b384e1192e1d54a8982291106299c5368d6f1eca55c441883ab05fa0b3a0a6c86d015e188c439970b0c3e05340aa8838829b02bc784886d0c4621ccb85955f0c3e0f3c0a68023045a205c27f847b0b3e15440bf87530b9217bc3bf822f110a340cb02422d879e02bc30f862310da21ccb85814d05423c249b384ed00ea13e40ad92251e4206ac46688d3120e1f8c628822d0b3e17244428a671ade2904ab88ca9114d08b62ca9167192e) (ReplayFast.packedGroup 6 0x55c52f8229003613fc02490c50af237e2114c57323e9056e43680af10e6022404c8095148a08a4315864b06a2056c01091a1272e04f493b838d07d22c7443b83eb8706134a1f4c5d72d790e360ef85ef114d056e43b886d015e0f644078229012a02241a893ab0c96056c08a87490c56291443982cf06be040c67f8b1d070605546048bb9184e5bc45e683f50d790e0e4428a6714ca35bc63096990b4a0e321afc5ef24550d460578089101e107c4694297910a510c5338d6f2df109c65d18c272de2467c5e64229811202bc522880f012a026443683d910e6187c311887711a60fcc1758d0f083e50dc93b859f0b9217bc2eb951d06fe08a4297925302b6136c010931310b108a61388229145509c6b78835e84534224a21827111321ecc1f78bb2811321ec0448597045109a6122814f809e0a12044c0af0d461a940448019101e0e0c05786a30d4a022400c8229092a45ac0a78079063221cc14b80c5027a43949dc886d0932121c34f866707b249bc2c988a7163a0fc458e880f0bda3ec47ac822f097621643d590e706a2221413490fe87b31ddc1f0435f97462ee46098bcd18362c645c5435197462ee461383f52af509c6442971b04d332c4533422990ee21ec05786a30d4a022400c880f0706022413486190d3e166c0638f99011209a430c859b018e03a42c7801f0d461a9400c80212dea02bc43994330c5621b4407869f0cce0d442f68f59045208bc1388b15135e3c921a8c3e11f26139c02782cf84e228ac4d78bb9179a46fc5c5422987d60c643bb8fb10dc23d6424e822904e20b3c50387ab0b6e12045f74269815e1a8c35280890032203c1c186a301121a9400c829708b61a7c439886d1dca09a46048ba31772309c5f78bcd2dba2dc2134c86d0d3e1a8c04486a500320a5c22d8b1d015e21cc40788850992299c5328a6f0bda1ddc7d88e691eb235bc68f8c611b4208bc1348315019253942cf87ab0986216214bc021015e21cc0ac9037083e0e8c27f85790a4253d41af408990f60222123c807293105560aa8bb9184e2fbc5e68b71290e16920aac88514ce35bcb4c85a508ea302a070c155110a299c5378d6f1b42169485e40898d4a1a8c34f80af10e621b4123848709320224767930d2b5a4fe43aa87590d5e3b8a044c247091e126443680af10e61a7c4078091011218ac32594330c32166418c829701c20f64b8288e508360d441f0908910ae1eac1f48ba31772304c6138b8b20e2306a1f4d443110638b4b8d43d9a4de0fa458e837f07b209c44d78a67110a2ee45f7871317990f6618c87910482084c14140e1883e0f62044c0af101e0e0c123916b027a123c04880af101e1264243886d10e61a9434f8089163a0384b818e1107e30fc4269cbb9184e5bc4b8b43f1a1fe22145338a651b3235bc63095a5079e0f6e3ac8ef481c345ac436869f163a0794057880f0932121c35286a30cce21cc2fd8385083e51ec0a8829d07560f6c1f88dfd2cde0a941178241131e03846098bef16e2023473a40e1870a263c8448b1d110a510c41c8a6714da03840158d991ade35e477a971f00823ba4b96861b18062e745f48b110a324d3a044c24722d6123c048886d0d3e02248b08f2b02ee0fa62f78de7026a197c027837c811317bc057880f0d4a1a8c34f887310da107ca3d8151053a29741f8926f1bfa022418c824110b20df42698ef0848f1a94351869f0cce02bc439886d048e3b3c9809245261a006c68d83e9098321dc9fc43e9803643140248d9f0df21ecc94d8a1b0f2213942af888514de412c51283ab07d20efc3688e29036e23941938e2a848f21dc057880f070602bc12386170982422443683e10d3e50cc325862b10e61a942fd87450b2a2b445898ba31772304c6138bef2de22f3470f833324f2160c2c28a7d1dba0ccc74196348b2b130418c880f103e18ac51582d10cce23b458e837f110a1874533822f1ade16542d283f32a3928aea21888304e2299a476c5ef24de379c2cd88a7ab8a0df409a4745adea091e057880f048e0e0e472932c848f02bc43682470d3e21cc1c184c917462ee46138bef2de22f3405680a9019229f42cf8edd0bde1c4e7418b70899302bc43683e10d3e0b444398667103e17ec77284c9163a0dfc4428a6714ca29bc5388d991ade347c6308da1124a0f3c13480c90b3e1874117874522c6510c1388ef529ca10943898899068d1d16407831d0512165426d88c51f8118768448ee5110a299c5058d1f14de368413480b7144a585c5328c61079e41bc538892514da321c6b78d99062a1694ad284250eb21c7c63c873b216e150ca1f81730c7624642b58e768b2b0a0c4e582fa8a5f0c74039926d10b2136cb658241051113262f7859f01924ee458284e7009e5cac1cdd4431bdd091e2f68777048e4eca1c1c2d110da02bc43986a50d461a7c33383830b3e17242f784c907362b445a78ba31826309c5f78bcd29b2306c5b88e7514fa41b476e8cb9245e3c1472e9005040a43da1cdc0af10da1a8c35283830b3e13241f085ef0b92107c40788730cce0e6ca67925b07520eac1af829d13965c8c2af84db06fe22149098a6714de510c6b78a250a5e300c5b58e4b178d14be73a96f68737054405786a30d4a0e0c2cf84c921121a7c2f785c9083e203c16888730cce17ec4428a6714da29945378d6f190e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6223acbab18622f82229c0890d3e056c229887507b2384c9d98475094913267189696894b30bc240cbbf17562f841d7845a88eb203c20f81590a8e0e8c17393470af221640338521206d116e5ef8bd9201e2f82229c15b0d4602241ec8e1327660fc41f78e13063a0914229826906fe5222229c80f139608ac17d82cb118a215a1f8c0210112107c0ac927508a6533a1f7cbdf177e2eac5ec8b9516fa0fae1d68d1082b702245ee808902b607ec0378bab10de2efc4098b95075a0fac3b7874b045e0914b068adf16f90fae4098bd90f5a2efc5ca83ad2c1a4a1c5be83e9848a4fba0adc15b059f02245ef415b859e21e40ad43db8b0a2194b9994ca879f475c5328c38859f1a7c0448bd3059e30cc044869f185e056c1a18383910229b46438f6514ce36645eb8bbf17ba2f6c5ec87ad167239ac3f28c6b2ce63af44188ea313c20c244bf42cf81122f7c0ad82cf01122f743b1838c859f02245ee815b059e0e0a1cec361045e56aa1c1c0890cce1a7c6178bd717a62efc5d58383071b21e45ec438395ee2ad44408a6f144a29944dc8c6114ce366439687ad1cd60bbc8cc848913b227841c18fe914ca26e45338a410b6616dc74384a505261fa429d87a487072bdc55a835186720fd407a83611d460042167c813083e232c43a890682b702245ef815b04e302245ee415b81121a7c0ad8271059e1d745f58c051472299c6b7952706a10b3e0448b9501121a7c617815b059e09c21a8c87118390b3e044888114ce35bcb458bbe858b32242d9429b85fa5b42138cc2f05a230cc5ee8b9511022ccc5328c6114da321c7b28af717ae2f4c5df8bd917b64c6c3f280ec82b702245ef881301121a7c35286a302b60274302945110e2241a0adc81302b62f743aa87630ed24cdc5c2415b97ba30bc4408a671b32204c5ca8bd923f2041c5be40afad3e4eca044c0af1f9a02220aacee51cf50416981846681c3510c441408990f6022443680af07b221cc0828499092a038452288e502aa056c30f86290c9650cc1928dfb27525574466415b91ca57cc4b085731bf6215419287e082ab09c405740e1820a126404480af10e621b40aa916102b6201caf9880f101a187c31489bf1e4218ac16780e1052f013c32f415b82aa041424c815b0c560384082815b0c9605548b0848f011221b4469955d04f65b941c6415b8112041430f896102aa09ecafe4155820a123c24c8089015e21cc43681552be6203c406861f0c52122c2c6815708ea404a0aac105092a1264243886d015e21cc04483d902aa18ac32594330b32116c14b838d07d22c7446983f3083e334c0ad84c917450a5e0578873052e107c9d2949129920424b4482c4852f117481d810882ab02241c281050932121c43680af10e60f6430f862312c215440bf815702a215cca4894c902aa2c74afe83f302b630242978ba282b722145338a651b3235bc630941f2baa0f6cad241558bde0e3427480c9009e263c28194431106299c6cc8d1f1dea205a082c089015e056c082815511ca0a5c406829b0c96191c9998ea8853702bc40686232dfa06ac8d64297815e08a647288c882ab21dc14b82290c560414070c87310da02242fd8ee507d22c741f580e102aa0e0c05981650332052c5898b4f18122e8c5dc8c13184e2fbc5e6882d0df219c48d892790b563e6a14bc8770bde08a4323864b0c5604140ad808910da02bc1ec8873052e201c40682cf1d520d7c02784eb108a233492481a50b36197a14bc2290c5604140ad808910da02bc1ec8873052e5c4c167835f053606ac08ac1150c510a6e04488d2852f108c46942298112188c057886d07b2041430f822922ce167c2eb85c910ee04f40ad887324e6234c3f184d321fe22145338a6518c2569c1e742298bde167c11480dd24ee48940d585c1119a234c42288072729041604480af10ee0414138c8e525a504160ad808910da02bc1ec887304e20d4432583e9163a0a6c14b880d020a0fba14bc86d015e0f640448351053609c41f4815b10e6116c14b429b815e21cc2c883f0852f2c741bf94330c9618ac1ec83ef0ae60a5c191885914ba0b2c16083a105060fcc687822f09010a5e02884e5095e129c024829b052e2e8c6098c272de2536460d862517150a5e4428a671ade0a5c1d596fb07420fcc25f435182b6022443680af07b221cc30f862318fe0d440ab85c9073a15541f7439d815e21b41ec808902b60d442eb85c90c4605440ab8c7f0c3e09c44398cd311a60fbc1f98d0f073a15cc27c8abb0aa201e427282a500a20c8cafb8859045e1eac24084db181214be6138bef179a2dc40e283312dbd136e4428a6714ca29bc5388d991ade31846d0892525e6500418a80010c7218dcad28c79286a11bc24489e12b960192240c4810993309c5f795d3179912064428a6714ca35bc630972d062909c6044886d015e0f642f783f104e2055c210845b0c52233408a884509c10fc62458159045218a2138c089015e21b41ec815b0bde0d44325862b10e60fc423a8573292213ac27081092a1e013c257838d019209c4ad194431c4111d600e92cf00364e5c36b899688b7108446943f18bde077c1f7857309d61384027849d095e0fc4a48837d0192042409a43f1a11209c44428a671ade347c40b94431c3e2e9460e89bd19822e321f7c01d20250d4630f862318fe) (ReplayFast.packedGroup 6 0x299452b8c6106c616ac2d6815a8b2b1dfcb89458d90e216322c8c01907c116360448107015e3e342c683f3084216422c9c2950f4d16466178bdf193e2f745ec8b39187629946308875172a4a2498c822f291510162c78c21080a30422c7cdc3242a2e2a2c6c871015e234c408848b1f1a041c53983e190221f8c9678e29146e007400d93f9218a00943d6931b26821d8c1f08eee820f0264044810700de02bc9bf80950ef63c5a2a8c09507de1f8c04c848b01223fdc24e93a318661ce21f7c02124a9041e044810717bd0cfe5ed935117b10a8e19c8550820f0a8c19f80af101e022408383ef17a640ec52285fb0132151c1f983f08aa30ebca3543f1956a2ccc5f08bab177e0ebc442833914ce299484e904b137631843dc87bb0722454c1b142a381122f74044833f07de02bcb858bab020e2f4c15180990fc6151c2fd8ab516662f5c5ed8be1186a30e43d78a6714da35bc5208f65190e475444d84d9105e3c4470b863708ee14cc27b43ef815e0e0c0448bdd067e0fc41f780af027e236c04c854701122f6c5d5960d186a0ce429788888a8f1724ae885c109525b92297ca6d14ca321c6308f1106c612745a043ef87e20cfc04a8099015e4dfc40982f507de1206b7284b119fd0fc608383f0867f02bc20f848101120cfc5ee44a5ade6220219fc33f015e107c0448107094a2f4c466890720761f8ca85952304fa35f45be44a5815e02241e7d50b17b50cfe04480af2a160e0c083809917a62f6ca918bdd186a122c3f28c3d14da321c39c849d012a3fda083c08917be16841e78089020e30bc05785fb094a0cfa00ac01511090cfe55a8b3315ee2f5c5ed8be117560ac45228bbf2c1a22141d793270dfe0cfa252c107015e107c2d083cf011230bc2fd8bd717c20ac4240c80f11a5114e33a8f2e85632f6c5998ab517ba30d461c87af0fca299c5368d6f14823d946438f1523361364418882f2ad618dc31c82b10a6624ba1e7c089020e168461780af26fe542c409841b05ea02742404351910a2f7a083c5a1020e022461782d117be2f5c5ed8351177e106c93a8871186a0d045ee4351815e0d441c1c80f191d0d460448383020e2f5c1a8867101122f745ef8c3517562f6c57b8b33156a168461787e5111229b45328c8718c255ac9d04399a6ce52721c1c2d10112041c057841f0a5e21c4076cbdb17ba1f945ef8c35085a2f5c57b8b330b4230bc5ec888107061eb45368a6507323d946438c6101d90d460448bdf0b42041c61782d106a22efc20d927509490d461e7810701122f6c5ef85a1185e0b4421683510112114a1e7c08917be16840838c2f05a202bc20f852f079e12945df43cf820e02245ed85a1185e2f7c057841f0a5e30d45ee87e5079e107c2978bdd16662ad45ef85a1185e22045368a65190e31844dc8c6b058b127c25083db058914be40788d7119d0fbe010875309064eaa083c0af10264dfc17a93312a160224083809d10ea0fba057c0890d461a940578c9e8a07006400d804916aa399466793f889a7022464f43e18abe5904243877f09c90d465e98bdd186a2eac5df8af716662ad4b0683391112299463089b920720d8c11d80f501ee43dc8eb85b10fde160c9d0415b94ca26e42d8858310c216dc5378a2518c2299c6cc871506a20bbc97b40af8112056c057806f11c24cba057c08917be022434f8bd30d3e02bc0448c2f02b6106c33384d324ea203c472831f07c2215c42e87ab0abe2f5c5f0888514ce29bc6b78a25113a1b441d590c089a71a7c0578089185e056c1688667094b10b404485fb156a2ccc5eb952317ba2f6c61a87e5079e128424f834110e22f8461c87af14ce29b46dc8d6f14823d947ee8f1504b61e8479a8637056224ba1a0c7e517b222043d68b3914ce29b46cc8f65190e39ac4188c6b2ce60abc1298737061902be044869f17a6056c99880af01125c1434f8c2f17be2f5c5ee8bab17c222143d7808916662ad43338a6714ca36e46cc8d6f13723f748e68f15015218dc5ca893310f227745ec96691cd502be1c2808902b64cc4b82869f185e106c21686a50d46199c5ef8ab516662f5c5ee827d17c22df43b4888114ce36e46cc8d6f1fba3c5412d8637075651ec1a08bd90ee202ba1a0cb3923f2421a0adc08902b6203c1a0806f16021dd49ea43418d3e02241a08bd287e302245e9434187e21a7c04484d3220a30bc33385fb0a062ad45998af717ae548c5df8bdb17562f84442833f875e299c5328db91ade26ec4dc8fdd26ea1eec3dc8a3f0a42282c2d88341067e1292290cdb110ca161474382932ccd140e044815b0d3e0fc4269910508a721d440f8ab515ee2f5ca918bbf17b62eac5ca8a390666299c50590dd06660eb451c8a671a3e0d247208a71124a3664532875915d23d5451087431332114a269c08917be022434f8bd30112056c425841f0d3e0fc461785fb09a621e426dcb332a462f6c5f08bd91d1e299c3ac884289a702240ad884b0d3e0fc4617881f0cce080655a8b3315ee2f5ca918bbf17b62e545f083bf1472412c5338a6514e236e43dd87b91a3e26e44928fdd123224dc51f89511342080452b85b1066e0cd4252c49f18d1080643285851d0e0d1c1a4820101a2114e0e282d687e3022434f8c2f02b6203c35184530eda384c3a5822f10f24ecc1f88bab17be2e54b06888518c6)) (q (ReplayFast.packedGroup 6 0xbd404e8bdf17c22eac5df8bdd17b21d8ca144155839a4dca09fc327246d041e149838e818725245d540af818621ac04480c300de02bc8c380c3011201bc3bd81fb027e041cb5a80af02aa233446488070fc606ac1f98449822a18a43a784ed045e5ab44d793192799055606188dd015e022409f9381224a041cb5a809703f601bc0aa96e5272e0684437888f111a26b409a847482ab1dec25593ba820f0554061808903f601bc08380af12b6110e00e801b088505560aa80c3011207ec08388e10845110e00c93972756006464684fe82ab030c044806f020e02bc46988110032007400d877b2aa504fe43480c280672f4c5d590170066556a061c0c3059d03b63e78858818702bc07680c308da3cb4464848111ca022409f84a519fe16fc2e481550bca3bfc311862b0a05055607680af08da05540618f2d22b9055605780ed018611b479688c909022394044813f2abe12942df94190b9213b40aa8c331102299c5208bdb09b22f720aac0c301da11b40578f2d1192120425285bf0b9233fc074903b088611241f98089027e025c2f28ff71dfe3c3c00f862311a205541ab8e37044d05560aa88848c372f8430ccbdd1cca2f62281cbe1186a2b92236c13f0186025c07680af094a140c07680af08da12942df85c919fe03a409f80c30c3240ec466880d120d18661f988791a1e54ec44245478eda1d22236c13f0186025c07680af094a11b4281c41908ba3fda236c0ed015e1294044813f224a030c04b8c4f08da007c7fb446d820e02bc044809318fe234414f884f08da4d82252c0ed095a030a240cf2d1dad04fe24080c301da02bc6488097020e1294796813f1d6e40ea252c0c3012e03b405784a5095a33fc7fb8eff18fe18a445485552321129606180ed0bca34ca240c0ed015e030c25b8cff2daa236c04b8e9d0902040c4548c7e890312dc1f8c5e50b7d080607f90fc829b4f1460240c381da02bc083845b091640ec46680c31032239410084810112151c2fd8340818703b40578089020e116c245848107e251c49c0903b0402030c25294191a9657cc0d496e50c46008c3b888d10fbe1d3c272814d0e55129625880ec8187080405780ed0a8e041c22d848b09020fc4a38903b0fc612c4a0c8d4b09da06a4311862b0185122e0d781ab022a33fa240c10701da40ec0578a9d10322334100845b090212d46a581a91152188a22dc0191b5508060768107015e122c22d8daa82b72f5c5df8b9522f22d8a076c08917be02245e98201094a03b40ad8089185e17ec28182b08b5b48dc0fb824e8a0702bc066808917c22f6ca918bab0a062f6443c808911ca2e541da8885255e299c57c87ab1ade347c5be934d113e330c31581ff0c3e57cc395450381122eac4728107015e1ecc7478a6715f235bc5be889b113a02a4193862b07562e5430f86231242380479042b1985e0ac2252c5fb011202bc61780ed02b6080425244dbaabe30cc7a744a588322f4c5ed952304fa0ac45be88e50ec2233c44287e31df90e3600e8502860324cc51f89110b5a03d4918420182b602240768c2f01122f84057822917ba2f5c083830104020e3404b88112daa234c2248443094a12cea268bd8894b1be473294b90c5607fc1ab92770c450e360448be1015e08a45ee8107193e1074469838d0fc61d8c2524201815e08a408380891f720f344088201193d0c061148bdd0f5e2e5444292af06022eaa114c80704510c0657b8b33156a106413e947111a62df45ee87e310221ebc3b48c9f03160c020adc08902b62f7a1f8c8d3119a201c483415b811203b42fd815b185e0d065d5960d07e1056e044815b17a508060ab84210745056e0448c2f01da0d040ad820117b9116eac5815700464e5a100c089015e2f5c5df845b0966136c1f9861917c22efc5eb8343077e4c9c100461990f22e5226dc80d11a512ce0448107015e40745398c9e88b702245f0888514ca26e45338a411ade36645ed85fb17b2136c22d8e1f0eb240740ba84b282b70d0404480ed185e041c057815b1d3a2f7440388d308462214b52876d2dc1056e0ad80af100e234c21094368b23201ca2644b38a6202245f08af716662ad42fd8bd908b61ecc70f86f91c1e0f04315863718fe2aec6378065147e07944f98e8725ba114c65492110f4d0d060448bd3011230bc0768341103e17ec158cbd705622f821a0c0ed103e241c0448c2f015e17ec46683f307e2056e0768907015e23244ad81072d1e12cc2c840ed8112041c05780ed11b614840ad8bdd1192233420e8c912359056e0448bd3011230bc0ad80af01da21c440f8c330a4244142168bdb17ae22045368c871a260d02290c8db25a503b6167808917a6056c0768089185e02bc04485fb156a2bdc5eb8bdb2a462efc5ee8875172a22141988a6714ca29c468f89bb18c2249430c8bab07ea40e4b269687075a2b1c616967d047a0c3c29089988c33022454e8c91203903b604480ed17a50c2618487b081db21c40448c2f110a29b4643815b103e30cc5ed8bbf17b203b43f2823d1ae5056e08380af02b6236c466895b083a134a30bc811289916b67df8c6901ea440a259c01900361dc4259415b90e2056a2c6c2db071d056e0578f8d01122f740448bdf01121634617815a8b2f1d8c9fa415b956a2bdc5eb8bd317562efcb068bd906721d8c61d86f90f5a) (ReplayFast.packedGroup 6 0x16bc1108875243916be0938373009e0c9c3c8940d246e07dc34783df044217942f785f30bee0dcc0278875243a1e442bc8625042a088427284870a5616bc193885905120bdc127468f94d219d604c809506360a2430284608c970dcc0278cbb09d2139c0e985230c8f0f7ca5280788c4b0dcc027862501fa12b425480ff008a37b49d2462586e6013c3128289246e07dc2cac24f013202542ca4625864e21d430ec87910f648722ddd2cd17e516be61994e68b2b12e401081088aa303ec0e689b28a5f0cdc065834a89a736649af82051eaa35bc37c8e1f1cea42dc1a283c71416129649990d50c75122e2a7855b0de50ca619482e705d60e8222ec5c101fe116a04dc3bf0616026c21b44499dba0aca221c58125e90f96477933a87c30ffc7b443cf845e1d321c1c0890d3a16ec2d7434190ee41a2066c08901990b3e0c8818f06c50a8e67b88b6819b1a7425885ae815f2f8c044c2cf019a02bc34788df011201bcb6a850303f65ad415142cf819a21ac0578089019a07ec347806f10d20b3c95988df0a0649cc46487e307e6327422442cf819a02247a54271858e0b34233426b803a52520dac995052904560c6816322d9033616780af0d1e04540da8271019a3cb446440cd836a02bc347811504e25b54066834104d62034b6988ce84d70e0c1e78115036a09c41a096d507c21bfc057868f2daa0334135808917ba1ebc3f285511afa0f7c5be857106d2538c03c8321043a3c74b40828287c302245ed4341836a02bc347811504e25b541e780890d6e225ca86862484e304541c180af0d1e09c46d6848b08b50a8e057868f088509c61388089015e0e0c64f8a93177d09c61e781b5022a0e0c1388089015e1adc3478897085a18942fd8c9f068258840e78de284e30e0c1e78115036a02bc34788c9100e23342168897011217ec5d58c9f17ba0d040d581af034a50a42e496210ed25a4c3778b7d009e47fc322813902660dbc07241b5822a0e0c057868f2d1e06d46d683e1119106d61c183cf011204540da968f09a654245ee422d8f721eec49941b5836a02bc34786b701124b4c40f8897094a2f4a0dad68f01125b5464f4115836a045405788e711c60f3c1c1868f04e20a8c5e5845d179208b4325845b14ce38d469942a3822a02bc471868f054608b422d85dd1a650a8e08a80af11ce238c44b868f2e3a116c24581a92076358c3f185c90dc6591427682a3110a1ebc533904b2d5a0efc43c864684e306d408a80af07061a3c0ac815708b612b430e41b5836a022405788e7177d06d60da80af11c609c20dac3e5015e239c4718089079e225c1c186b70c4a06d405788e70d1e3a720dac7af015e1a3c044852f2c422eac64f9375039e29f476e8db9187a2bc45ed8b7d0b2a230c19c89391d0204f407481b48a5f1ebc82583af175512ce3d792411f7e1fac8f4883287cb12cc1f28531015e239c47183cf0d6e19d455c8beb28362f045f6875d0f5e14ba33ac0af11ce238c44b86b701121292297ceef187a35c48f444b387ca0f3c1c184b3102202bc34788d307e6025c47388e301121adc2fd8ab516662f745df87af095e15c4a26957317b20fb461d931b1e62502c53893ff0a2a2df449283c90c7512ce1c183e509660f3a290d1e91f5112ce40880af0d1e234c1f9809711ce238c35b80890bf62ad45998bdd177e1ebc44293ff26f2299c6cc8d6f1e2a18ec28a8e6b09650f9605783830d1e56f426943e188b626dc2aa95d719fe18a42f08efe879f0f3c2978521070602bc347808907c20f9494a8c9e87c3148405792bd07061a3cb6a83e123591486057868f119a190c6b043e1815e1a3c7c68643257a0e0cb47852110e254441f046719ada0d821e7c0af11b214ba1c1c0af0d1e0f3c236808907062f7a236d5bf1b590e0e04480af0d1e0f3c2368503019a0e0c5ee880f119e0bac7fe4383879e02bc34786b70a060e0c44b808908da207c312841b1199192e3d780af0d1e35bc5208f1527c213622a8cbab172a36ec0544383870614be0448be08a07204c4644383815e1a3c95e838310260f92236c3cf015e1a3c20f88cc879f02bc47188e711b211b41e78c2718422f343d78115027a140c49c8bb8822b02bc3478623022a1b8c2df4503879e02bc4718c2111b2309c236868f083e542c81d8c1b0dfe140c53e8ed92aea15445c543cf88da02bc46c88e711c60f3c297845d0c960a8e0578bb717960ce415189af14ce3a0444280e90b92358a151cbb72c1e35bc4dd82a28c971ebc32586ff0eba19c451a8a671e2238d424e95d08ce302bc6b793cf2c9213b431596448c9702bc347941d2e6e172409e81152ba10a8e057868f176e0a8c5e54647ab6a2e42297cbbb179e308c19c83f508ba30743ae852f18791176057868f23b10f3e05788e304e202bc46c868f012a11b420f845d0c3a127432380af01121a3c1e746478eba220c6848f108c3b02bc3478cff1d6616fa236c08917be11b404480af11b2239c47186b70c3a18962528bad17da2f045f88beb0eba50a230ec46d015e2364471861d17da2fc45f5875d1106299c6b785028c3b022405786b711c6239c46c846d0949140e057868f1e2a096c31583ab13dd129655a8be117b62efc61a8bdd0f5e220c3f2848194ce29b47778d6f190e50448f4446d811202bc46c88e711c61a3ca85881326fe))) (q (q (ReplayFast.packedGroup 6 0x17412f44a7851248cc158857910b214ac27242b184be17ec0448d87056216ea093c04f06e6049c09085f7094e136c044805d07c613e45aa8a99158513e6022804f06e604c418d8675069e48da26dc1210bca17bc2f985f70b92136c3c5879104bd136e0278373024e04842f285ef0be617dc2e483e310f2097a1f1c373009e5cc41f18078894f013c1b98127024217942f785f30bee172409688790c8e129c12f879107c5097e2ca8c3317be2204824825e894f17cc2f280fb0bde17dc027808900ba0f8c1cc9653091a4c2430f43e386e6013c1938579281a13942468046824301141b9804f026e37a43128c9701be03540e688750242129c09384db07c616bc291808911d2017427c45af87c6129c0228c97039a013c1b9813701be1dfc43c861b003a4ac2291c5af09f34d5c27396c90a465cc403c43e3808a013c1b9813701aa048464b81cd094e049c26d887501be18946f480490956120c27c83e30b5f1e4c2d743e3808a325c0278373026e035425381cd024e012425583e289f30224474805d0c3e4df49ab44db8b8a12a436b44a782420114a2f868f0242013c1b98045026e037c3128de909b60224474805d094e0c8403c856f09f213ac294861e894f1a3c022804f1bd20dcc09b80df011223a402e80d50c4a0a2491b81f7008e087425394b500f11a3e312804f0efe12bc274856f00f2192e10e8321246d136e4378875008a013c1b9813701aa037c6f485af0c9621e426d464b86e6013c1938573051248dc27481f7094e011a2d7c78b0f22136a090c875008a325c0db804f06e604dc06f8de90cce048481887550f161e443bf879300ba48743538c2f0b2a3a4c12fca6f144a1b34127d39b17c104860228c97039a013c1b9813701aa37a407d81272b3a013c0228c97039a37a40904127842a2a9c00d41218b8603ee35680890d65011643a81270242097c07d85af0f1621ec07f80fd0f220dcc02787d9049e192c02244858d4e16fa127c1210c4a16bc07d825f0f260174027802309521214271848d07be01e410e95891a32093a312c37301b613460e98cba890b1344242851b0a921402093c5af01fe03f40908373009e189434784a909c652cc093469f984231ac60d412782420dcc0938cbb03a6191a093c37301b60474093468f808a085455393a5095a138c2a692688c4b16bc07f80fd10f603ec12f87910f1604841b9804f0d1e04740e98625274a191c2468045042a2a9a347c5af10f6097c3c580fb01fe1e440908373009e32ec06d8127091a0304325c215154e4e94312d3392439136e5f08c2f17b22f7c26d8bdc8b5f21ec07d825f0f2601743c8878b0eaa04840748373009e16bc77881d90c490176044805c8b5f097c07d85ae8c4b21d461786248b5f1e2c3c885ae8c4b16545ef888114ca26e45e9889317a916be0d881af10ea535c90e45959812301c6058c0309b74e6c732442b945a1bb212fc0fb0242013c12f809701fe073443c8ad30856008c972442b82420dcc12f81cd197603ec02783e386aa484a12fc0fb02420dcc027825f1976192c43c81d307c64e9425690310ab2152c08484eb003e21d4909824f043a0a2403c832708be112c24a88cf24390f8e090864b01f60dcc027831b246e0a2410a859501fa12a42de956484bf03ec0908373009e037c06a80db023a0994060825f09ce12a408442658046085443c8deb0036042425692b084bf030424683df00f20c8434740fb82420dcc027877f0c3603ec9d284af0c9613a406a854f0e82042207dc77f06e6013ca58812101f606bc0e6808f197612ac06d84e909ce148c093c3df201201e2090c373009e097c3bf94b10242025c26d85af07bd0486027837304be1dfc30d83e30242049c2f285ef0be617dc9d284af08560f7c312826506ad18961ef877f0c364e9425788790212008443a849b08d613942b988fc8857097c3bf804f0856133a30dc24506360a222d7c0fb011e12aca5a44db8242097c3bf8373009e52c409383570cea4e9407d81af011e1184255826584ca1d3a267c4af0ade1392215c12104be21e41f1877f06e6013ca5881270bca17bc2f985f7091a12f42958529008a1544062887508560d5c33a93a5084e1d2413288092a4910ae1f6877f0b920eac1e684db05120914215846911fa51e426744db81d20c9c31385ae87c7097c3bf85e50bde04842f985f70b9203a41b9808909b60d5c91b83ab07c60c9c43c85af8d3e189460a8c231daa309a26dc5f70bca097c3bf8373009e52c42f785f30b9207fc11085af07560f8c1ef861b0636099426d461b81121dfc0748289048a186c20e81b128e25404312d39b0c4a29f465c86a30d4a39945fe8bef11263022352cbfb180e224c5f646a397ee300c4498be88c3702249d29463095e15bc272852b10b22f7c7f5939b0c3516be12f877f06e6013ca5881270cea136c132846b08c2230c20e8cd289b750ec9d280fb266a023a12fc5af06e617242fb85f3024217bc093887904be1a8c1ab81ff011221d4a80939b09b62f7a351c8e51241097e2d7808906e621e409385e50bde17cc2fb85c901d20eac1f186a50d460c9c4728dfb281a097c20e86048d4730cc35146a581121d54351ce930d3f299c5328d6f137218945f88c0b11262ffa312d39b113d16be1b9812110f217bc2d7862506ae0f8c90e46258bde) (ReplayFast.packedGroup 6 0x74012875d110e299c1988089167a16045058833259e210c3ae888714ca26e46308581003a006c00c804316aa1e2c143837314b603c4b04400f8036006400e802501122cf42c08b5504a2010c1a1887506d24c3439382fd04420a1c394878b1dc61d549868833259e210c00d8019003a00944428a6d1eca299c6b78d99141e2734513927b2bb239946ca889d106e143c0ba82b5001d1ca641992cf1086006c00c801d004a22145338d6f01122cf41288a0f139a1dcc1c69571144e165c0ba863316720cec15a9610844320cc96788430036007400c81ff04422ce451347278032007400d8833259e210c1b4804316aa3e7c140936b144d16a63c88327040651f45aa88e70036007400c804900860a2414283690afa139442f87272d71080e00d801d003201240218b550b524c4410145a9864e23ec2be8791050a13a4272885f0bd21ca442742039dc6007400d8019004a20cc96788431872299468a8a6d190e299c3ae86ff13f63a3474d8cd50b52080a446c3270f223ffa427c52b0935212e1998d76908b0d941b3833d06765a6a40cc5f1103105e61ff833102f1210e32f883390da327a40cc78d24c9205e06e81d50265197e00d8019003a17247ce92cf0036006400e8817004a20642e4804900864e94a368d1b0b9e29d452d887b1b3e2114441883303b2299c53696410cbe366468f8c870192210c19884e70696082c9fc87712aea3b8a422ce29259e006c00e801914ea205c01288191106299c6b78877144e21cc62b930c9087121c24c8a2704164d62419c5c9003a006c00c8043274a51b468d85cf1bd2296a40bc01b003a006453a92cf0b92006c00e801900924e9441985c3102d20ce42192cf0b92007400d801910663e7468d48338b92006c00e80190092010c419857d09c520ce7718487003a006c00c887b1b3e1e0c3c88a272c82082c8a08a2f14da20ca421d2cf0b92006c00e80190092010c9d284e90afa346c41cccd114e920662e4801b003a006402480430eaa20e4771884310324b3a421c5c90036007400c804900861d54435886d256120e600c8b550036007402487550e9d20ce44187550b92006c00e80190092010c40cc75927f2139c24c8a74902f006c00e80190092010c68d857d0eee13a23fcc58322ed1f7e2ee8d648313062433142658ca241aa07ec5e5009e0dbc07f80fd04ca01223e7cfc706722eea3d8c5bd036209e23b7c5e309621dec3b2c5bf2d2209e40d885c28e8b508c8174743a82a1d3a39bc04f107a20fc2758727246d1c4e6ba911d01fe51e2371c7ed1a2e30e20edc6eb0de6060c0ed46d789e61fe43d046bd91f217c480846af967602245ab46ada4a2499a352c61b01121862330c0730cc10a46148838e8d4711fc946468f97c602243254675874e0e840d58a9e8c97400c5e94647a4be4fc4af84625a07257041b3461b9ed630aa30ccbf70f662ffa2d7d01706cd16b61ff8bc28b2b39a4703439f87ae0e7a0efc6950dd506060c081a103bd154669183ff2a7a2a2a291cc592be222e227cd42d1cb62e8226dc0f10b9a224a261c7bf13d50f8e10587650f7a4942007c9332c2227740078488873332f44188ea3055e094cb0842c98e0e282a0bcc3bf02f1097e28f94c0830b2ef45d68bb11722416c5af4131890604860bf84fe81cb12ac24884e4808f013c1b9861b008a0c9ca5b923716aa0734023807305960af4164821f2e1e11ac65f81af0bde04c4072941302421d1c2619720824313944228fb0808f013c022832706e652dc91b8243008e073430d8079045604848f284ab0922139412f815508d606bc0c2813084bf2114a53412186e6034c2a8404780ea01dc2bc822b092e1f6cab184e4808b0dcc02780450a46136c3bf861b296213e403c8047064e52dc91b812116aa073409880d507c612ac8f241218af2133c404852b10b1011e29184f900f2013c26d877f06e6186c02380d50aa200642678529008a04842f785f3095e21e41cc9691018e187c13e815e808f21d429184f900f2136c1b9804f0efe52c430d81210bca17cc2fb85c90b2a21e4267825f0956011a2cac77f092e1234049804684bf21d429184f900f2136c1b9804f0efe52c430d81210bca17cc2fb85c910f2133c2ca804794c6023c53d804714d62984513802504be50e4144927b0ec602243f182fd12b251f22cac121009e136c3bf85ef0be621e41cc8f4289f3136c3bf864a89b721d409342b197b21d645ed425f94d6298451380251a1a3992093c879008a013c1b98127036e04c406a81210bde097c24e82b1243a148c1b983270f2250341f1923700464792158c127036e04842f785f30bee172404484db064e1e4415844db97c216546fa861917bd097e09381b7024217bc2fb85e50be6172412f808909f20ac41938c3309b513e63aa879109b716545ef888114ca26e45e994a917a90ac627c84a684bf17bc2fb85c906e6097c117921d064e5032093c1210bca17bc2f985f70b920dcc093849d10f20ac4193940d045e097e5ef8bd917b61d647478d091a4d049e29184db024e026409085e50bde17cc2fb85c910f2097a291c04506e6036c0e989b289b721e404a81210bca17bc2f985f70b92097e12f84a7064e0ac2253c373009e16b41444127824217942f785f30bee17241b9804f024e035400c88790c8e0c6c253825f8f22)) (q (ReplayFast.packedGroup 6 0x3c7a52ec62f2402287a52dce09176128de47d948e8e031c04863438d883a106c1c6412d842604b4afb4a2b8956123c2704a2796de173c5f64a21896a1f162df86930927170c3d885be818b0924b118a210b92170c2df81b10d2a031408142498f8a2f7a062cbdf146e1dfcb1185c91442170c3aa85bf036228ac062801f0cce220c5338a651ade34542498249299e289a124c01704925772513ca651a2a571c5f144938b7e170c0d88a27075621d452d83cd2ae2124a52dc6672b8e55c46154a378b9228843b2962294571ddc13c4a278ee209e6b488278944312c4b11409381262fda50dd485096e005c1e6841702a60e8a507d3211589282620b801693df36dc44240938ec62fea048cbf716722fea047c08f0126024400b49eb95f62cdc55c8bf117e62eb45f6840b17c927364e582849367318c44349ada89e105c233499783b217cc64b498f9016202400b497f847231e24acc8f31a5611924a4c4af1f6124be2888fa8924302245f24909976a2f247418b6c91db15f47e048e991ce4cba468c6a70d5212c4a7c801685432f643b18bdc829f053c15042bb85760caa454cc192bd22e22453c5cf1e75223e19c8bac909f1f8c504484391c61a5446748399a2a318470485ab2151080e2f9804f040520ce5518cdf15651ca634a91d881fb12a407e4171840a002c970834702e244f2393cbd101122f0a371c0ff19d11b0e31788611ade280c2d4c799113514be01e803f1e49143e45b82e5117513061b98d848967172c366449f963e2c8c53c8b4e8933209421e446d9786477c5c043d79dba25cc37b96aa85031f945ee427b84f6232c2ad88cc807317347634025a0625b2200ec7bd143d006e34a846c80331eb45ec4017802e0a049fc40178036006400e8049004a143c01c964110664b3c421888714ce36648fc8016848f39d470f81750f5a3f843f484b280930f5ca3e801b003a0064024838d1dc62d54123445f8ece570a22dc7bb078a2272221c7b911350f5e1eb88b30032006c00e838d1dc600e4024881b0eee4a321ebc38d16b23b8a1e5c34b068e05c415c83ca871b20cc9678843007259043b0888114da321c1c6947d007259044198b25259d0e369d28089167a20cc96780392c821d8400e801b0032210c4438a67071a1604a368a75009233421c6c01d003600641408a270dee282c1988017802e367a140c01b003a006496d40398036007400c8a7500721302021c7730e9d00e601c87270dee3b8a01cc28128fa022459e93a50036007400c8a7507ae4c340078e2910664b3c421888514ce35bc2218a1f248a3534a368581139a412c1e0838d213a283c44d8633126625ec01c8d9904a201240218a0b067624c4107850f0eb21c6c1358ee3090e4bfa221c3d70f664c3201cca71124a299c68f8d6f141e273401c8331185a38cc1df8c55213a18cc1a3931d1266081486b43d78036007400c92d8871b0e34a36801b003a006402493a510710e361f9828128fa022400783d7071a1b0a1ebc00f1c520fec1fe828128fa0cc441992cf01122cf42c0884307ae3b8c39390a687af0a04a3e801d003600641988833259e022459e85811086283c4e68039110a299c5328a0b18c226e438087030cf631244a280f52c110e3600d80191b3e57340ae807307ae3cf2140c38d14ca34540078e2907fe0a040078e2907fe110c3bf88b30036007400c968288870e345328d150036007400c804916aa1de47be874c871b20cc9678843110904b615d8284801f0e340079245025a51f441992cf108622145328d15116e199c339845b28d90e36096947d0036007400c804916aa1f8c3fb87e71dc609ac3bc874c850333547714221a1f6411c366412d801e491441992cf1086006c00e80190092010c5aa8089167a04b43aa850f04d60c9c12382891dc60dcc3ac8a5b27f229d424c84e7110a175c532946d1372110a096c833259e210c4408b5501122cf400792450036007400c804914ce04b47718727048e00941408a6b10ea367c1988a0b0b020884a36932b14e90a0641992cf108618bc1c642218036007400c8049274a1604a36811114e904b60968a6513724e940448b3d001e491441992cf0036007400c80490b524e9400e801b0032325c2f78a74825b29944dc8a6d190e299c68f8b5501122cf4007924504a220cc9678843003a006c00c8a0f0086273401c852f14b601141b98d9f06620884064812d06960d247ce81ff056a51b407d82812952224c33d844b08be127c07a8c89119e2424745452f94ca26e40448b3d248a20cc967801b003a006402493a50a5d16a652d852f888620e4a364221a74a003c00e801b0032074cae28a74801f003ca368833259e210c00d801d0032012402193a516aa17742e28667297a336c77182030dc60092101c57d0f2213a2007c833259e210c00e801b0032283c02189cd274a080ca3e8089167a16042d48025001e367c198850f110e299c5328d1f141631844dc87271dc61c0c11081ff0e52296c078893f0a5e16d4918867f21ed1ca62f98de88443080ca3e801d003600642d4800f1b3e0cc40448b3d0b0220cc9678843004a143c4438a671416088437b8a268e4f006c00e801900922d543a787730df2289a287c833259e006c00e801900922d543aa875d0e9e3b8a110c20328fa16a40078d9f10664b3c421801b0032) (q (ReplayFast.packedGroup 6 0x2ef47c58bb30ec62ecc2e5888914ca34545338d991b72207c5568b2b15de2eec9d68f311fba412c31b92bb1f7e276451f8d9f856a3f926c2c54505b23efa6bbc8851771003e193857d0f22223442f87cb0fa636747068a3703ae156c87c846705f2003a6b9c69701fe1f7a6b6ceeb2b5231c26b4c4031fb135963fa8d63880222e26b0d3ad113534f600e8bb69a6719e46c84d3181122ef268dcae51199345e5dd8d0d90e62eaa476cf8d0ef223b45724d09930e08fa681c8e716310a4619c8911128a3d448d8829099ff17743e248d591aa232a156c89705590e66031839887b7160c1ed4cad86625b6a3f7c86323691b5e37b87ee8d471bdc794402380461a8a329c76323e10f9637f86d6811f023c791415d8eae577a0a9c65307c9023e0a9808e81a7034c04740d781ae023a06ac0d5011d05660ac808e804300840ae401f803e0572081c01f0205042600f810898eb1d74a794c73836e1bb255ccc3d11061d845c44a5fac3e30aa502c1b7087926fe6058bcf038a2dca4d8cbe117aa2eac5b18bbf1ad22f5a4b6c67d2891206e235881b08c923e61f984648e7f30148878b6c8a6b14d439f48bf89225b9a448c1d927051ace2d086b70cd21acc7da488b8ece4fd2427d169227d206e17594668efb05b40ba84b28e47143c2e591390e4605cc0b584b28e4703444a5894f1f7e25b489546b381122fea2e6c62f14bd15264ce82d68893112498c447b866211ea27dc3af19f913962d38f3889bb169c45d447b841609ba23ac33104164432223cbcb084f4f6462a4383883211921bacdcf068d09be15983bf09b907763bd84b1109e1d020d3c1b31e2d05fe4ec89e113223efc6348065140a19bc2c49174824321b403740df81be4a12073c9610a92013caab40cd97260ffc5d340af90da004a046c5cd0119004e03780af00261f8c1f480e680270224066801310d20482073c77d01ce0224669874b0e92090c255808f034e1a44842412197c6148cb518a88819b01bc3be80cd01cf31cc3a040cd80de1df4057902310d202241bb8ff4815f01bc3be886901120334057837511ee0c9c7ac80e70d7a31d4a8d86230c3e26c470084690356005a073c5e3258102be066806f015e039c8c394650d42263a073c06f015e03343be8243048a01bc044801310d205fc3749485011e005c6a58749205226fc3f184ed17b22f843919696815f21a443780af019a01bc3be80890026039c2f888f50afa225409087e3131e148c3488be115121bac6b7862b2c9504863a5826d10b9039e8bd8baa819b21bc044801310d20334aaf8be1177e2f8c5d5915707f22ae2066c0cd00de1df409086bd09f609bc0739111002e1a848c340e786ea007c437806f0efa50c4115807301ce4f6c78b81dd08c109be037869d230d048618d812111f20334437806f0efa0224009886908ea05fe00f826f002e51bcb48817e84df1a840d3412186360dd4066806f0efa02240098869112a1af41c1847b075604848929381034e005c257842704de13921c1c01f0706069c00b946f02ff05fcac841a78042025cb8c4121ad221acc0d981a708c9033603780cd0efa4c7c044806f019a224427d81210956111a090c06f0efa048404480131116206c04b93aa9123008c3be94850aaa111c448874e89f721a4044886f002611d623d961517c1033603788692abe21bc3be80890026023c7fd8243195a1d2c40d82ed1bbe033427d84b108f60eac23a837508c226c49cb44fb80de023c1218cdb00de1df404782430e961f8c04480130d7a2f8c32388b915162a2476e8d6f09f50336037877d011e0224121874b0fc621a4aaf886f0026199c066868b0d7a2f8c8988647151622fc76e84fbabaa490c5d540cd80de1df47fd808904861d2c40d8095019a1aca090c08909f6048223dcbe32abe11ecae38a891ade55c45f0447baa06227453b8d1517a619cc1bd8c591761048623d95790241155625a874888f7155440d847b012a5a9a281c8cd12b6140c67bc421002d33ce5c9833119e5093617a824c99e74b245bd4cdf8d2a23221f1cc57077e0f8c53e4ccf8d4e4ff2664cbdd16fa4b245ed4c9b8486336a448c8911036025c64d4891a92e2242660c4f3289532e632b8d2a96632cc45f1484b974e305c5de8bd1171e212c60f4cb397b22eac5be8bdb172a212c5df4cb1812e025440e4ca597860fe45d74c9f95462e5a063c0c7011d324693a8ae51539323e37c8b9c991b12741e74c89883a119a1ebcee520da0f5cb2d4c7f85ee0ba442b4c738bc61dec258918718a3156c2494c4f91c206ea622cb2b15de021a4f8c53d052a26544f880870d0655f261cc8cd083a005a618c1d911f611aa5aac31f083611a25a0c85908b2215259ec7b317092c962f995ec963307642f986f48e871d0c3a44b0591e622c2580cb9720a219cc0448ba695cb1a645724a6b919a29ac4654af98ab603ea574c46508d60bac1954ae58d36005a56fc5570362005a569c5e90bba1a3a563d20111351fbe3ab87ef2c7a20ba561c6f70dfa08fa55dc791029d2ae645c8d45248522fe53e8a771dba345445f8f3e954f3d246914aa19192232c7e187c18366005a1ccc7572bbe1f041cc4a998fc6463a53dc3a7074206ac2144a7598e64d5a539d12720fd29ae2ad928101f529a6210841f002d298e354801694c3469c45f4a5f8cda) (ReplayFast.packedGroup 6 0x382c3d588971cbe377c30d808911ca398c30c88550cce18bc70c4ddf8d6e16e444b88b31bbe1864716862b2d9a3aa476a8eb31c0e1a847844ea9812a105c0ab8ee30c4633c47498eff1c0d38b644b8ddf0c32397c35b85b9110a299c5328d6f1a2a227c76b83ab18bb105c62e4ddf9cbe2214673c66d0c5e29945378db91a2a28947ee90fb1d8d16e67748e0b0f56225c4c78aab1bbe186c7828ed50b72005c7168e071dfe33c41e685731baa50f442c8ea9089a339a716c5b9002e382c77486e88b73382c4c787ab1dd22aac7158e5f112e377c30d8e2d0c320c7c42c855f071216e272fce0b0b9644747034ddf91ca377c72f4f05912e0ce43d58e0b1dd22aac7158e2d0c32263c33684091c122a2c76e86709daf3b5419c84091c5622145338a651ade31849538ed69c5b1eac7058ee9155602247168ed51d66381c4c7911c9dfb15cc00b4eb3912e186c7158e27214938b63d58e0b1dd2263c7168415002e15cc7598dd49c5b02243d58e0b1dd22aac4c78e2d19e23bfc7038efd0746513c2bc8b409dff225c30d8e2b1c4e172c760811b110a299c5328a6f1ade31846d58a250a5e42448324e2d8f56382c7748aab131e0f3462d83a102a23bf477f8099287a15cc7168ce69dff005c07d831f0532516442c852500f13bf64c7855502b21ba474f4ee98eee382a771c15718b53b1e3dc8ff31d8d3b5e6d188bb0f7219e471491d11dab1ecc5d94ecf8cce225c00b86a71176186a763c50f1c513b062e590449d6f4c1c7c84eb3889a2162754ce0b064e1eac3c888589d3b2394a7b4e938d421a7400b4e8b90ae257c40e4e818f66303a73dd4432c8d39e63aa9329288539de5e38b43158a2c1cb6384489ccb3994b784013811221bc0fd80130012371a734c7ab1c162aac0e888fb1cd2217c37a83250ca939a62be8e0a955723ec4c78aab1cbd399643696cc9cc71074a384e5f931e005c18f885685930cec1644e4b8b8616fc07f82789c6b263c42c4e2d864e2162715c7b3180538a63dd87b32c4d389e2d087b329f5388e3158b249c271a1c9c34e078f662fa2700c7b316d537f619280789bd32b944674ddf91ca201c42a854d045137563bb857310a906ee47288070375373e5458a891db236e46b7959511065bc444d41a99b9e06a400f4dcfac6e06a40104c8983a232226bbd4c718e353d45724c518646393a50ac0b7237128466ea8801142122263bf805c83270cc49754185830a064c5da87710efe1ddc50a8a67175621cc43d88891775311615a935e942b06143aa8dc72a8d064e0c287551b8e2ee44418c45030a064c5bc8791176e1e2c5d98dc70e5a01745d78a6718a22ef450a8d0d175a2eec2c093ad1ac131460c287910f164aac68b425d8d06100c45d419b8d0636420c9c1851b8e094439681931bce1e520c9cdc717721d544418a6518c20d0c7728c7b04723c940cd8a6d190e35e45338d1f1b320944577881f0f062eccac386f7287e531463c8347032609742a1842f0621003e456800e830b311468b8c711b8e379c0c28c511769358637b8d991ade282c6ca8d31868a227267fc331247531c66388bad030a2ed46e38bb91762172c4428a671a622ef40448baf0b0237a437b8cff141531c60c28bb5142a2ef46388d319bce2ecc6868dc717722ec43ac888314ca34545368c8714ce35bc5568b2b15de2eec77595a91fe602ac6248d3118de40846224d31977648f4622cc45172133fe6228ee498e3379c68b8185176a31145c88dc718a32ee45d987590d6e2ab45958aef1bbd311643d8baa942b285462286950b7e170492488e3176e23645dd88e717522eac6e38bb910f621dc5c894af176531160448baf1b8e2ee45d88d0d17762eac43b8bb30eb2220c5338d6f0d9106160c28a15149b1d042588c5118a528562eb8baa8e4712c467f41859a6206145d68dc717721c8c44288831756173c43b8b5f17661d8c9148bb716f2362c04b80468e47379c5338a151a6210b45d687231a1a2ef45328d151fb629b47b28a6717762eac6b78d61177a4eb444e81751b8e2ee45db937b17661d8c5568b2b15de21ec5c8923d11120944526851100b231c2526cdc717723bbc41b87f3061a31144d048899ade2ecc5c8923d1b8e2ee45db87631b322de4ac392e91b9d1c8e6b781851a6223ec6c5857d03a234345dd8bab0bd24c8c379862b0caa06cc44f83251c4506166988bb1175a371c5dc85cb142a2ef42168de7176622245db8d7714de28945328dab137234545338d1f0ce62cac5778bab1d2e21ec3f18b911dca1d2c3a48949045e127452681850e46011cac3834a9aef371c6bb4889977a2eb45d886731b8e2ee42e587091daa299468a8dab1a1a222250acd31175a37b45db8a151762371c5dc85cb01122ebc2c08de90ec622045338d6f003a2eec43a8ee50b2d285647388e9142937b64729705100e516c6694de99766379e43b8baa9a632eb45d58ba910e621ec43b8bbb17223b945d9961d1cea371c5dc8a7d14ee41b46dc8d151e0a2214441870d12e616042d18baf1a4634c26f0c5cf2095377e44184d314cd373e5d98aad16564eb46b0889d1fca05d48e74d8b8afa23ec2ca898f19a506e61fe81b908751a163428d8a9b8f21b45d5473590c61cd41b24dbf88ea2de26ddc38d11992856572895b152628526d8c7911f8136ae68a8ff29113))))) (q (q (q (ReplayFast.packedGroup 6 0x186c2a783590eb20e945328d151b2219e40558c6114ce35bc04094430f72049c6788b1120424a9c71443a5857202042a783590eb222ac7059443064e1d541c48e07112e186c26089ef094e179491b8127009e0dcc04c809513962c4414496cd0c0a48cc26b822f286239bc2048ed5074a0e2cb1b80d7026d0e2e254848f06bd0d6644182b9112e186c2608e2b0a9e02048448a6714da29946438d150e3e02ac3d98b431b223a3466a83591d350e2615c88970c361304715854f010242246e887b91c16207c2e58e27071222045368a6514de36e46438d15144a3f74757850f1d2e4244714951f0bb61f248f386d08713130444b82b90c3638ac2a780810eb222ac76042b9898238ac04090891ba21ee444b80890c320ae470385cb110a02ee334862f01750ae670588e50572333c70588e51b76153a15cc4c11c56225c04486190c5e382c472854f01021eac33382b90abe15341c683891c0e063c18f880f10ae1d543c88e7b11060eac53791bb08cd0e2633385cb07121b2a15cc667098238ac44b80890c3218bc70588e5010242246e887b90f5639e4a7a818f1c0e172c44080bb94ce29945378d6f1372289444f82b90175063e3538a628177280c2e585810b661df425996771416183c0c780bb147e0e2ca4944c19c161eac299857d18e21eac705808111f615f473c88970dc6220c5328d150982014429986670c3622dc3f19545235e0c7cb6686550bd21bd4af781d7002e01e42ab8df88dc723ec19385b88a67382c47d854f010242243d58533167a510c4418a6d190e15f43718e45235d1b8e70588fb0d4b5b34338c655267516e62be8e4e8a67382c2be85328b4b18d480f454f81023a02299ce0b064e23ec72844c19c1623ecad98e0b0f5613042998ae489831eac705808111f6076426086672d9a17ac44b861b21861f8c2be86f5235e1952260c755288639e4260934d0a9e0be4463881c8abb19548fe45338afa53d225ac5751d390ca643696f0837b21b40fd4081912e399444b8e0b0b72188406c8e2b0102186c403842b1daa0fd42dc8e0b01b238ac44b80810c36201c2158ed5067206f44e98edd1b72220c3aa8670837b1eac70586211c56238c44b80890c3206f42158ed51ba21ee4b2f936518de25ac19487551106299c5328d6f18c2169444c8add08725b34074845101e23534703442b91c63f0c57288c88653382c47187ab10ae215417e8575205e2a8476a41bda13a0f0c31a8883113e1d545418857124a5012040c0d91c5616e43108e0b0f565b1c040909d110a220c2e487550afa06f470396cd05fe1f8c42c82fd257e274c4e78edd1a2a348c2d38e5b08610bfe1e188b91f2a2a3c0b789d4837b1ba421540818b725b1c06c8e2b1c161eac0de8a8b151e36e44928885110617243aa832901023e4470396cd08561a4c7844081810203647158e0b0afa37442dc86212cbe1ee49b28c6f12d61eac70081c90876520c17e82ff19e2216459e836f121a1d1ca0643299c1612d40c5898f1ba216e431096c7037a2a3c492965f0f724d94637896b147e26045458db911061d5476e80d91c561cb43d5857d10b20bf40dc843b205e10dc22882cf1daa0eac1b3833b045e08fca1e8251002e0c6419444b59ba216e431096c7037a2a3c492965f0f724d94637896b151636e44418755110a172406c8e2b1c161eac71485310856381c2e796cd0392520c218c87b19e110ae2be8a21096230fc2158697131e005c42c82e90e9910ae2be911d0fbe3c244c781a3085506f62dc96c711721ffc2dc86211a46199cb638da301b238ac3dc8e291ad2476470340d98b72188444b87b90dc622145328d1518c21a9425a80d90c365b1c69b8ff31a46427445c8da31c0e199c71482d105c6005c1b384b71e2503663528385112e16e431086e3110a29bc5128a651372299c5018d6f0f72022430c862f113e59dc15c83c3037a381c334858111261b3430780d914e506f644b80890c3206f4371888514ce35bc317889f1c161a9425a898f0756199c5188b59096e3ec20dec6a5112e02242dc86210dc61864317888514ce35bc44f83c30756382c25a898f14de28945328c611a2a280c3dc86cb0d9a157c0de84310a66005c7678531096e1574714874909da1de43068b3d10ca42ea299c7b905a2533c714813d0a661842352c8970b721b8c4428a651a2a299c6b786b70b4a3b5c31786a4896b225c2dc86e3108e381c6ef8e0101fe025c310888514ca345470589ad0c36339c69186190cce352c25a8fee9bbf225c2dc86e3108e381c0c58621110a29c44928a6f144a299468a87b91c164e9c0e28ed5135a186cb63890f213a10ec45c82d91c5126b64038c82908f18844428a651a2a299c5018d6f112e34dc30d80890c3218bc33485810b4a227c307842107564b8a371ce0b0ba2172c72f8e011c0e5b34371898e8b7316e44238e2b135a17442e58e011c0e1b8cb6649ad908e38ac44b8e0b1bbe201c30d87e30b7222140c587b9112e299c5328ce71ade345430c8c59116e22e476a867707e6103c7718e29204233c2423c8971dd216e46ef8e0b100e186c42388850b9239a4b66484783a2382c47d87e30f56299468a8c59116e3b5433388470de2217c19286552d99211e0e888fb108e15ec4d64ddf9dd2382c3d58ddf1c5623ec90c469b8d36398a6efc5b91dd2) (ReplayFast.packedGroup 6 0x3d945338a411ade2c9c5548aeb01b20d8c1b3909d0792218c117823511be005c0c589ad190633046ee931691bf204425b8752908f199c34a8b9b0c5e3b2a06cc4b107e62e945c98ba311be03643f18807108e2e8206ccba3174a234c4658695120e2e6c2a380d9143d237e185842f174222744038547016d1fc653289b914da3d942e780f10b02229c26d80ef22062acc3338b9b174e1fc41f988cd11a6238c3f188c797420c2c423c7691e691fc674180f114e224945338a41164e2aa45758c7d06ce42741e48863046a021c624899518de330492c87b90f4d1c7e46c871e8f3b2b9429945b58fc64472261d3cd17463d8c538877d16ed0b8e9e68ba316ee2e643f882e31ec629c43be42e396ba03c45d185cf01122e9c3ce87e3172603345938aa915d64dc4118836710c6219419e822f05c61df45338a6514e2366468a89b91b1a24947ed85b518923efc24e89450e9a11bc3aa83d90ee22e845ce830b0e2a4afc26147f196ee4f345d18b9901122e9c3ce8b970fc62e64044911d27a11e7645980cd11722a2c6dc877da2962e5224fd2ef18450ec619883ff232e31520f8c86b03e10ab631a893284d71fc4ab041f1908e07c4572881321120bcc40788c7249e22cc4368869279a43ac347955f04d64f6444e426b87560ed41d08dc683e3211c0f888df0be24044044886d10d223345498c9305f2005c2b8848b0dd64fa40eb80510cc614a427141f1a49e211c3f1920d0be2237c04488b310fe272c17c886d10de21a49e6868f04d61df421090eb136e005c2188571101a122c37581db0c56060c0858a79241e198c29484e10eaa1e740f88cf3179107c6218908918ae07c415683b114fe2e1c24f8aa515ce08146fb965c8f3b2f040f88b7e84d7211c4e582f907e617c446f826b100e204400b81a50dde18ac434955f279a371c19988b3249e21b4347886f11be1e74b0e89d48f3b4f34434886f17e21e7453c923493ab228c4ea8a7c84d74f346e383331166493c436868f10de211c4e582f9241a17c446f90eb211210c4b0e8a5714ee228c3158bbf0dde1bac62b81a50ae215f413549d5866622cc927868f210248324e5c8df1199211e4378846930316047b0496b990e55d2480c7bd26e9211e46f8893241a211c480886d249e232c4648ae512d61bdc5ed496b8836371c459868f141626bc65988df2c25240646f8ee51127232c464841f15c9211e46f88cb27ae23223d4c5810df211d23cec92724c22dca3bec8df0e3f140ca998ae48d4b4f348e4467f94fa2a2c7f990648cf718bc2c08a5d0c431e749da454f9b32570a299ccf71199135e4ec8f0688635b34194c897065202deb6684d7112e085430d8e0b016e17242e885cf1c56381c47186950383353406fd2490b7d02de26b8897010202dc0708a651372037c10a861b011218642a787b91c1614cc715857d11c617a40e0862b0dd6077c5728e0705a219ec0778e28838302040e08621016e03845338d6f086103be2c0867f01de16ca26bce012d9a17bc44b80810382188405b80e114e224945338d6f042a186c70587ab09ae38ac2be88e310f633c41df8e1b0c561bac37a8ae5036e203c21e82fd10b5135e44b80810382188405b80e114ce35bc10a861b0112186431784319c3610c205bc0df112e085430d80890c320704310854f010242246e887b91c161e4426b8e2b0c5e1a942e485d10b963804b668e0707161ba40f0836f19e2386c53e83bf06621d7cb23897306ea02dc3ac82b701a22d0c84941e1863a0254027940d04823a840f046e9831e524410080168d4b07043108897042a186c044861909ae38ac3178e3319e221ecb664533912e085430d80890c3218bc0e086211d9619bc44b82150c36022430c862f01be07043108dd10f72382c40f81c51d9622143358a6f14e238a4512892500fa1b4c78d91e689af382c3c88897042a186c3d5857d11c63f046288ae50d49037e44b82150c36022430c81c10c42020470587ab078618d444f8a7d150636e449280e10f2222142e480df0afa238c7e085b915ca0bf450286f281bf07043108897042a186c04483c30c3218d444f8a7d1b7222142e4854f09ae1d64705808101c21e441288a83124a41b40b0805f10fe207c7158db72a1e070c02796cd05ae0e2c4cd897901be33c4485875f042203240f28ea1006d037e1b780de89af225c0e08621042a186c04483c30c3212ce31a9646894b100c78c43a5878618e4b234215842a299468a81c10c4238ec2a74215874a5b3207ec4a9095a013c2e480fd026e04e406a81cf042a37ac32f43a5910a220c040854f0eb2547c5a1876128861d54459887f0382225c1d289011b6e1eec45981c10c42153c0408dd10f72382c3d596c71c760bfc5478c6f124a266c2528e8b05fa095c21d945319e112960e086211c16207c3d582d1063a31fc187940d04ae0dbc67843a58a9e1d6435b887b038255bc67887bb0102547c5a18b070c42153c8448dd10f725b1c73b8d391f2a0bfc11d84a48713100c9f14359a0ee227a15cc0750af614a492541c1912e3994093c4c11c56153c0409089112e0ae430d838906b21d645838b4311560e945338a6d14ca29bc5208c871a2a28940558d9119aa19b433c81271c0236dc0e082e105ba2a1487987a883831ee4705881f1c523efc31c81c0824f130471588970572)) (q (ReplayFast.packedGroup 6 0x28c415b802d11ea26ec19989191266259c4bd879b219a094455082ad15c2002c0f4838f072a10340a54ae1946235bc05482b7076a227c28c88f5005a4402550c00721e92a663f18ffe8f371adc3cd4a7391ea28c40168d6f076a227c0548519056e1adc31d82ad15322bda3cdca311ade02a415b83b5113e146401688f51376347c20495311df22a8453942ad946235bc05482b7076a227c28c802d11ea1e6c1564ad1ab3e1caa550c6030c7529ce6b780a913760ccc505840921351e6e6b783b5113e18d4054851911ea26ec1998a7314ba282a116c08911ea347c6b783b5066602a444f8ceb19863be41168a9915ee1e6c5ea4a999ade02a443b84308f37146447a89bb076a0ccc3cd8a7314152a065aa8ae48f371c1c3dd879a83831a542ea81c094f716045e04a7996262b446264a639196232420d8ae4940b28140448d6f076a225c44f824f10ee369a3cdc9bb21921e6c5314a738c0643540f4957e94c742541ca4a058e12281252ec2b728ea07b20d3d691034d28c61da8b48940b35bc21880a893ab3b7c70449ad90da35bc1da920d0e125b3a47acb3311ea25b64368b4e927b1de49a648f58e1e35bc05b80a88e1f21dc59941ed8e1e07b246fc31f11f60764618846900ce51fa44ac07700e6198a425c357105321e4113474389621d0a3bec0e919f101762f284e309d612c402e42af97c621ec6128653103220a45368f6514ce347c6b78d9918561ef46148763181a2d5c56c8ba7114a212c1578b8f21da4a6c37d877d25d23722425cc2b184a1ef46b78ba71b3230a43b18b5715b22254106884a914b0f1c31c88a4912b3a9c38e889b113a1bec31c8637078a3722425cd99185630943de8c290ec61c245ab958126be1be4a6942af84a230ac3de8d6f174e36646148763085a2d5c56c889b20424d7c31b86c5055d20a661487632a7120667f18c168f0f45c407d861e8f03220468088368ca7309486f8c2b18522f8c43b8c1710f62f44a578ba68acb15943f486528ceb22dc33a88b88ebf4b9c40184011fad19d64b685ac87c715dc24b84ea87af24f45e943719b4a3f22174c2e908c10ae62bd8651249506263bd85f1004615f41bb886b21de01446c584ab09d65564af7412f874219d453d82f50e9504a62f884eb09d211fc1f140238f1a23d42be875f004601dc2958d2480471d7c43682b90be21e3447a88950afa008c3c086eb025e073c0ea90311032005c23f8df30fb6126a011c75f10da17c43c688f5112a0ae41b8857d10d207c44359559004611fc0378819031204a409785c30de60f5c04c848b28ed1d7e43682b90be21e3447a88950afa21a49de926b025e1bd4379855710d61d7c4148595002e1a443c348298f1a23d42be85f1112a0ae4935812f0dea1d7c435886d10d201bc3c3c66300e649b469243d78cce192c35a8095138251dc42587e307ad1d7e03b852d1a490f5e32383d71d090fa604c80950d690ae62be88f50f1a17c4028881909d611fc15c83e390d621b424d437b87fe34fc8e0417d8f0e05f40f8914682fb26b41bd907906f626b43c38bf311be05f43f18a0510de26b41bd8bc107d22dfc9078b9707c621ac5f443e9935a0dec5e08be70f0e2fcc0448be50c5e483c46f817d0fc620a42fb8379009e0fa49e6832d0e92334c3af824309564f948d4482997822fcc5b2886f17ce02245f2862f172e47045408a83144a2494414437b86f61e1c8a3437b86f643ac4d6920f0f0e21b44ea817d11be1f8c5028bbe93ab4f34044886d0d1e470453e833112e60d0c3d786f913a90dee87588df241e05f41bd80890fc628145e28bf50b0221ac9e68c0323821be49ec4a0591c226da4eac86b17ee4234588867a9397026404a80fb2a1523567d681a711a926de46593d5119126b654c88df918e1f9490748c790da2f6a423c86d177d21164688f0890531f8c1df81c5290610f41f9882911a6199c367478790da455a0bec869241e1e1c3bd884502fa1e4c3aa87e5183e303c5c3808903e22fe464a801d14fa2574ae1886f2739211660e87e518451fc63f38fb68efb0f148e3924c8e4f1d8482e8df08ac309747df9135243d0abe4178837055e0b644f344ef8cd219cc39344c38b023102212c7f30d02430a1e4c62f15c10b8e335862d0ac21b2a077cd750bca12c48ae877101fe16fc2ad948081b344845bb93cd174603645cf876116ba220c5368c8701de2e640448db5174d03be53289b918c22e4c5d18239164e2aa41718b970b9e03c42c0929d01de2112171ca651a2a2e4c5d182e30cce211c9e042e3974629b46438a6518c20b8c074876104720f241b088630e7a12742e285d717290f261f9900701990b8e5c9876104720d9c1b283f3019a218c4238c811c8503669e68ba316ba2e4c5bb8b2715522bac17184c3223e2e943be8a6714ca29c46b78a031a2a24943f88b9701b22e9c0668231240a348c475825d1b4642741e4866717361f7c074836306ce219419e8235126a31244b38c6f128a052431984ef0c2503665bb8b9316ba4f345d182e30986447c5d2877d0fe22e5c538892501b22e442128add01d235345ca40d997262d749e68ba305c6447c5d28b7709861df43f88b97108e29b47b288c701d20362463d50b16ee231c6418017096e171a463c7e3100e231a06ccb9317462e943f88b97108e542c538892514da) (q (ReplayFast.packedGroup 6 0x23c3b18b4b11de2064591800f165e1d645a3809d045e2cac4768fc916ae3b744e9810e8143027411783ab07ba0282052c05500ae01ec03e807f00a61c3cb13808f0ec62d2c3ac8b470fc6201c14140a196560dc421a408f813a2064591822f110629b464380a11d1a2d1c1218245014a2d2c5388925021e2cbc1938a6714ca318432f8d15011e0fcc1b0836711760cc40748667164e0f341128b37013e03c459f82ad163d089650d85c6811f1b4404e8819164608bc02a805700f601f403f80530e1e589c4418a6d190e02847468b47048609145388925021e2cbc5338a6518c202945a5865f1a2a29046b78e1f0aaa1f8c404898f116e32a4047866709da17fc1128b3a8aab015402b807b00fa01fc029870f2c4e387c3158e75075620645918779013a090c12283270d5e2cec3ce8b3f013e2cdc2aa8e9302b2188a3cec8fb08ce21740e8879c8d5f015402b807b00fa01fc029870f2c4e206459186c9111a2cfa050c05500ae01ec03e807f00a61c3cb13888314ce299463080a51696197c53889251ade2d5c35789cd165e31341f98a3108562cfc364880701422d4a518c09d2aee0eac80d83a0939b2d5c02a805700f601f403f80530e1e589c04e822f11ca06ec20c8fed1e02531232fc05500ae01ec03e807f00a61c3cb1386f91ade02741178b2b067242c41b28a0b16ae1abc074858116662cdc6a68873167e1b245a940a580aa015c03d807d00fe014c3879627110629b47b280a3014a2ada050c09d10322c8c122822f0146028432f83f3087640e459784191655197e04e88cb11a62364a4b865f167d26263ae87e51ddd20ee5338a651ade345444e8e2511710a8e3f1883d10761bd433385c9054523d62ba89890dd51e762ba80168ea3194490d410f814602841ff843a813b027459f810f168e20645918cdb0cbf2cdc04fc5cb1861027604f8b4b013a1f8c5a48763187634048f745ed8ec61eb477742838cbe2d5a04ec10f168e028c03f807d00f6015c02980a500aa0274b138763187629b43d69460813f2064591810f168e1dfc04f898f0e95027e40c8b23021e2d1c3bf85ed16ae027c47d8b2f1a86197a04fc8191646043c5a385ed16ae15f404f80a105061f8c32f8b2f024e074458f8737110a29945378d151b4222dc61f81190cce2cdc07487de8e6f17242e786f30d2e2cda32fc3ff23f6597a141c8191646043c5a385ed16ae15f4a1e877f013a223442e885528ca2cbc1638b3707fe38343a88c51163e17240e786f483c31e442be8fc115ca22343718327101a005c0e88c8900ce1bc2087c65f021e2cbc39b8b3f0f3a1abc5ab881916460a0c3c880a300fe01f403d80570142014c02a8a6f14e22894492843b07e62ccc43b96270eb223d42e485d10b962c7c59b804f07161ba40f0831d101e0bec1b789cc91eb2cfcb0b8a310cce2a745a94737965e1cdc5ab879d87fe597c71e89ce8e6f2cbc141881916461e442be873716a623bc4598c9110ea3f0421583f308462c9c5728b2b2cbe06944e78f5d0dfe2b4cb43473790322c8c39b89d313a2273c6dc8d6f1a2a22142e48e3b16ae238c7e0842b15ca2cac375862b1af510ae471842b1f8620343ce47378146028421d902f07e60ffc5958b5711c63f0c68d428399022d2a087c0a3014202940878b2b05062d2c3ae8c3d14da29bc7b28a25106a1f8c3f68b570d5e106446588d311b6239c3338b53167e18bc367428385061b465398b5285070a0c32fc8830eb22d22141c8191646049c58f810f165621fc04f80a114ce29945378d6f1a2a3684512828301d204642e48c7f167e23ec44686e30afa197c3f187ab16ae226c91388b6850720645918127163e02840528283167e31fc3688c3f0cce2cdc6c18b3285072c7c40c8b2310fe23ec44687e30e6e173c32f8283166d1cde58f8c3f166e1774a1382839b8a2d5a093c32718e1043e40c8b2314e62d4c6408b4b0f22049c40c8b2314e62d4c6408b4b064e1e4443f88851106172463f8759167e2d0c44686e31a3a1cdc3d58b27163e02b447a865f021e26bc8548b56824f2064591832700fe01f403d805700a601545338d9900162c9c1b48d1d0506589c0ff8759024e32f2640c75d187a29b47b287e523dd1576027837303b2265c77881b1035e15741908154801f003c3714c7f90322c8c19385d1163e31c61b9940c98a32064591877f014602844428a6f14e236844928c3f08762c7c0238b2e989b220c6d7965e987f027c0508f969863456c33486730d5d28c63178a3111012d663c28dca969f1d844414a3194de2894b3b465f969e173c59b8b330afa353434a9491199629140d1865e92c7232c4e08af8903320645938a31169e29cc5a9896316931c3c5a1496384161d9c22f8963220d2b864c7915c94e721cc5994a3190da2cca40cc87b166510d605180a107ea10d2206c7d706190e566159173065d00c601886cc855b0dac6184197832e18d43198936832f227c44d83c30f8e24da054c32100f1002e68f822d055a002c5c78aed1031002e128840d14e61034128822d055a28c401688f5137635bc1da8333181a33f4054889f056e146448c8967072a2b8400581e9032d2cf6243859e95431b8c033879b8bd24c8a206cd1f1ade0ed477c889e872b28c44dd955503d22b82156cd1f1ade0ed444f8ef91ade02a41da889f0a32) (ReplayFast.packedGroup 6 0xdc42e3828314ce0eac1ef8d6f0aee340c315834f913e2f82141c08915d2206c1418465112a346457286ee86570f341c1426190fe221c2c78b891d1230420cac87f110a48a4a87406990f6014c0038069021610b443f8c2f17c621d44428a6514de34546308a25032a2f4c7ed8261254e2f5c5f08e990ce63b0431c86370ffa44d482394f084c32f4c4dc8d1510fe30bc5eb88650ce6338c1ad85b2832b21fc617888514de28945328db9085a34545e98bd717c236ac3398194844314442b44195800e143c7ee822082cf2a2c5448db91ade220c44f933e80d301140ec819510ea01a403b857704c223ec0b388910cce0fa4195887b06d6171c53283971a2a0f3423082bf87e654fa0b3c26111f621d40348505032a01141a1842d0c5619442e38a67072e35bc501838517c215545f180530c96591c44d8ab507ae2f54a2081670c1d098643a80690aee01dc0ca81d9008a0dac58c865104c22ba42e383cd072d09861b5819510ea01a42bb867504c210d458c852d0be60764a5d86f309822d04270848b15be1ad409a834f057e32c4255874703fa0352260c87500d215dc58c865103b217cc37986670eaa1ddc260467586d610d443a80690aee07642f986f30cce2c642968651079a119420b80170ab6375442a875509832f8c7c18bda80d317cc1ef887b032a0764022836b098215f499182610cc621e406d806889832f8c5e985c714ca34545ee912917a90e5e5328d1513d62f8c5988aa317a906560ec86750be60e5c02286b710f60f74b158875032a005c2b886ed0b8e299c6b7887909822f82034c357026a01a4a6483a6898318ac260889a832b0f7c0c58c5d0b8e29945338bab00a6001c6308d15137617ec19c8be321524a9c204819518b10e5e33a81d90be60f74b15887b0d6e01145f18053000e0dac1ef852f05a2171c5328c611a2a299c4dd85fb17560ce4854840918b24bac0cacda325fa24d441c896714ae1e7c1c7839702ce065233ac36b0d1a1a4400b843503b2199c43d80452ada171c5328d151c1219d41e695c68ceb14bc5d545c7910615565be876917b914be20a83a105ce118221ac5f303b215f446f932287bb15dc32086ec86e3239c0ec8a812b650a0e23582c715d109862f981d911f64c8ca6388df08ca0104572952f03661ad2116c89515d102960ec836b0dde171c58c86930aee005c1ef93b6808315f4a6388df007f1a4c34b8016800f2bdc0038a6518c221ec1b8403b89621f12003c3dd162600fc0208ae700762c0c0038b0f0ec608b2003caf70bd2001c57986af16160c9c47d857d111a263c0e88aa100fb43e4379403b80822b9c1ee8b13110a174401d8ae2808300fc1ee8b1315ee1d9c141403f87ba10d201eca45002d00ee1ee8b130d5e2c2c2e5883a800f001c03e8b03007e00f41b383ff1636022457f86af161600ec0208b0f254a2bea003c3dd16260294003407d800e0f74589807d014b3d8c5389229045901f601d8b0f007e00f41b38add07fe2bbc2158b1a80770f74589800715e2338400383dd162600fc01d876904c1001e57b80a515ce01f457183dd16261abc585803f007a19d4581800715fe022458d83ff06ce3b747b18a8b14e2348c7c8866723b22bea003c05307ba2c4c573807d15c6001c548855515d614bc19883bf135e3d8c6b78d1f14e2227c62a890b1e16220c31982b70e222a522aac87b15ed01061ee8b13007a01042e58581253901f657b85550d5e2c2c03e8b1b0e1e0f74589852f1ec629c46308af715f628e436880a590e62c5a03ec819161e0f74589852f136a27fc57b86af161601040448aff100e2434122892d0b9201f457d94a9160621cc21588e31bd215f458b8aef07e60292496c3dd162633d4297490d8d5e01c4585483b8e1e2bea40cc3dd162614bc7b18a7115ee30ec141473789621774274470f8efe12c42f28e4a8da3014c1ff8afb139e29dc01e8a910aa2386c62a8cad0cfa05bc9b28a128d5f0f745898041007e31e41164675807600f42e881c5204a221232fc3cd25a64cf40c745c78d2e578a2aac87b15d510d64418b1287bb21b457b43718a5e2baa116c22d160d0ab6899821f0cb509c620d8270850721dc583422d90ee2bda112c33b2d5d043e3bb8594814b08b44e88a67110659f43aa82fd10b9028e3fb959b08ee078a050cbe91cc22daa04fcb01173502763c8934c811f1164144828b048650c203fc67503f6148a03ec18f294501ee0298029125a013202bc8dd00ab201c4db4053966625b4599805500ae01ec03e807f00a61c3cb13808f0eb22d1c04e8b3f013e2cdc25887551e12175c3338e4b2cc6456a04ec05500ae01ec03e807f00a61c3cb13808f0ec62d2c3ac8b470eaa027440c8b230afa02845a980a3165e0c9c47d81e1111a1b8c5ab87e3131e1d1c3d581d1121a20ec58f87371109028e0508b5300aa015c03d807d00fe014c3879627011e1d8c5a5857d0eaa028c052810f16ae238c215885516561eac3a2410f80aa015c03d807d00fe014c3879627011e1d645a3809d045e043c1ff89d3139e3b746dc8d1506ce221469180e90cce169c3ef8b368143015402b807b00fa01fc029870f2c4e023c3b18b4b0afa027440c8b230eb22d1c12182450eaa23bc0078b2f014a21543e8903d014208944db812e844b015402b807b00fa01fc029870f2c4e)))) (q (q (ReplayFast.packedGroup 6 0x29b4230804b1b3235e417e8bdb04c62e245c68d951709057e2f28d750b86510c24e888314ce29b46438bdb02773db44308e7d16f904760e680ff026902e60fc821b00ba01d4018802110f617942d08045021616fc100926918a6127400f8017074e05ec24e803d083602e4469886116fa2f645ed87e31afa22a205cd443110602e48418a66807b2394667803c81b7007c1d386b12bba0b9a02ec0310042179402e813b01b604740af81cd0d620a0c818415f81b600842f285c3023a036c010803100ba04ec43d85e5008a0dac07f86b12062153408f84e106ae088c1b58357006201cc16182bd035211841d3952e823b036c1f8802081b70084018805d027621d42f2804506d621fc24e84b1095212b406d815f03a601e42e0811d1d4208641ab415f90fe16841b5810b10f205ec2e080ff002e10542328461063e23f206dc36b0d6216f40e681b3026a119423080db1bfa23f209dc5e510f60dac09d86a7031e1aa420d822703a601e418b846311ca15fc09184a90b7a311c0af824b025613ac43c849a84970d5c10c80c6824717942e181230049089e0c7841b0d4e179443d804506d6119423088e5062e15fc03c80db026a0d5c2de84e1044721e47c382268277179443d804506d616fc10083ef0b8212b400b8879148a106c24d857f09d6048c2308317258e234a02ec03100421794022887f00ba074c0e680790276088c2df8299095a00f2111c1d300f21d54022836b10fe1a9c0c783170836118c47288c1110615fc5328c6104960c5c1b581d30bca21fc0e385c3057a088c074812303520bec2718c5b045e121c1b2833929d504ee0e68755006221d401085e5008a0dac43f888314ca345409d82af11fa0a6433386b1117612b41f981c70586118a14cc3f1049712c415f413b839a00c401085a1008a0dac08587770f060c9409d846304961ac400b83f1082a12740bd424b8bca12b41f881c70596292a09dc3250eee008443d87551106299468a8a6d190e07342f2804506d6042c227813b07e2199c0e382bd04960e849a4424b9c122f8a0e3c1c706ad04ee42087830eee168424e84ad02f6005c1ea829904960bea02ec875004217941b5887f00ba12a425684cd053a04e409d80ff01b6005c03c8317043211842358d190836212447e405d8eaa21d4010887b0bca01144418a651a2a16fc1b5887f0cce01740c7841b08ca118411a88c1062e51743a982bf90f21e5202ec05d057e08d6232885108c1017643f82af11fa23e445d403186d6017411a83df004217940b6832b06b6005c43d80450b7e199c0188713063e11841f9808910f2510c441954114c90d6e2f2869d0b7d0cae07f86a10b890b9ea21888314ca318468a8a6d190e299c9a482bb80d22f8a0b6c08900421684022810b093a12c443c817b18ba05b211ac05d10ea21fc04480210bca1684022836b021601dc11a88fd00622ba41e685bf093a12c415d429d81aa3a8409a423580ee00842f2836b10fe0f642bc8235079a3174297816d1d26138429495fe846b0084389857910fe0f6404480210bca1684022836b021608d409a829d09c2127415dc87902f50a7603a92250a3a14a431342358af221fc1ec80890bca1684085887902f61274274811f0b8505eea21888314ce29b45328c871a2a3184702806901732ed45d9897f16f101a6029800713760ce462c8e09081242a49758545017241f202ec87510fe022401085e5008a01a41ec817b046a1274258805d023a21e4a21888314da29946438d151c0a17045a8818480bb073401084ad002e0c7c25484b1093a21fc1ec817b03a602242f2804506d601741ef807906ae509410c8223030a3a84a2181371106131c5368a6510b2321c68a87e318b2381202ec0210962127443f83d902f6074c2f280450af20a7433385c10246017428e85292a0d0a760448879030a510c4418a6d14ca321c68a8e091c0908d61ec817b0bca08d42bc84e90507048c2e1423583a6179443d836b07be199403c823506ae08642e18123244a3a847fc84e6846b17940e3c11d0b8505ee0e6816d02f63a4c1f8417b879a01141b58415299e0e8414c829d0e4a212c0ac812b296905b61e684a9095a005c20a94cf07420a740ac4069804200c41f8802110ea022443d84b110f24872018c0211d26199c044887510fe23f443d836b00d200c443f8089055e17942e18bab01d22752034c87510fe23f4157802110f60dac25880312c622a2c6dc8c35110500c61e6933c804321d4034887b011201141b5810b085a21fc1418c2f049e22140e3802106b605ec1f9841b083a005c5d5800700a614c440f887f185e22145378a2514ca26e4630864b207208bca1e942b1c3a114c11a8fbf13ee0aec030816d00610aee003888514de289482383710d9908d611a823d170d05ee044835b075623945378a25049e21fc617846508c606dc0e6831f002e2034467866705cd0086472808906d60f346ad8419065605ec23181cd064a008400f80d51095071e43f8c2f110a29bc5128089049e10b45ee81c707062eac1e6841907420aec23081b705cf1b345eb42bb85ce0aea1c1cbd301120dc20e3d04d038d0dc65ea866917ad071e1ad8a6f144a29944dc8a671ade093c43f8c2f0c962f848e683b917a616cc55a81c717ad0d6e5338d6f049e0d3a141c87b008a0dac0ec85f311ce) (ReplayFast.packedGroup 6 0x14e48f4405d86da23840f88d5b25a6197c02e8c4e8cff1fcc0e9467590da2f5204ac099012a03ea332c1cf27ca04ca330cd2b1609197688e8f0919d21ddc40487b08ca3276c0e9463b80ca2782318ce1702450b5616a8396855b1e2c32e87d50559189e35394908c3b01dc33045d98d662fb2294c0fb002e56fc466422193da074a051cea1026500163ae80050dfe1fb452888b715162a2476c8a410e7214ec26c40058eba1fb405185d913f60014521893b148236e453f8a4f1102226c41786bf044100163ae852919ba067c0bd89f303a61fb426c96d91ee6227444d81750556142c2ff812b000a13da2ecc75d15162a245468db91ade29047b2888111361364417850b0d8a15a2051c75d0a521fb44fb90c30dfe3fa40d4819f0d0e566c05184a28a531bfc3f685d9151a3de43eb82dd0a523cd22ecc7ed1eca321c41882d51d1917160be91088b7b0cc4400880314fa29dc76e8db91a2a220c442910f03261cc439785cb038e3c944b98955017a03e22b7cb6d0b9e2faa2b5cb6b0b9e2fa22b0c1750469155674789ee8a9b540c52f8bf118563ecc605437d8f6a0f2a139c431113504d609a813304e60df22a2cfbb184d14be3dd87b9024514b66048bef2c6619a40448bfc8a535544527451d8c2a184415f8631027513be613903314662e8a273c41d2c3a4d6a271c1fd038d13864848bea89af0ef4b7144d383f2135a266ca2317b513061598edd004d124e0fc8122844b06a409141978cce4cea003c0070449014e0298196891b014c53c447b80a62972235c00700a65a72230c05329a11166003805325f9114e00380530ac109ae003805304d5113e00380530cfd05fe003805302fd0a460038053052111260298007198110d602980071b09102e02980071ad90fbe029800708f50fa60038053089109be029800704dd0f7e003805313e10e66029839882e3014c0b84179800e014c0bc43dd80a6001c26943cb80a60f2a123c00700a6091a08ac00700a604521edc0532c210f6602983da858b014c1624301800e014c18043d5800e3a1a1d3c0071dc10e5e02989e68707001c029965c86e3014c0038d38804f001c029802686d7014c4e4435b80a6534a1aac00700a63d4a188c00706210d4e003856a869f014c0038a1c8657014c003936e862f014c00391b08567014c00382b285f7001c94542f1800e014c89a42e980a6001c20542e7800e014c82142bf800e435215ec00726490aee0038053229d0a760038f4c8533001c3f7428380a63c9a126c05321ed092e0038053122d08d6029863a822f001c0298116845b001c8154227800e014c83e4223800e2452008c0070021086e00389128433001c4a24201800e014c85c41fd800e24420fcc00718d1074e00380531891071e00380531ea106a602980071f7d05ee0038053123505b600380531269021e0038053010d059e029891882bf014c49b406580a6019209dc053126504ae0298c6e8247014c51f411f80a6001c832411d80a6321206dcbc509de2f0205cc78f06ee008a052c55b0d69022ea2186d880bb06b457c4031a366307a012c79109c1008601085e5004a00c4258804b0d2a16fa025c021004a179401884b110ea21ec02583ab07be0f342bb805d0fbe1ae4074862b0a5213845f187551106591c5328bbb18c242a202ec4b10d262f8c24987551106299468a8c611bb62eaa025c021004a00c46b9887b0096199c349801717c600c4010836b008a00940ec84b10e461d5486187e30ea63ef4a4f82e8809712c41f84031804200940ec85e500621a2c1ee83df02da1762020c0b70db100c6012887500420dac0208031079a0294473861c808307642f28041264500c6010802510ea21ec2f285a1008a042c02583df00ba00c44418a6518c2022c43c80a511ce2f8c650817b1fce42a2052c87503b2179443d804506d608b4052408b8bca1b5436e80a480630114018405d808a00c4010887b004a076466585a10216220c5338a651a2a318415d81848097009401081d910f6179402285771996012c37686670062220c5328d152c622f8a025c021004a07642bb8ccb10fe17942d08045021614a443c87952caa05ea018c8792885009601283cd004221ec43a80310bca01141b5887906a604740c283390756093c02e84b10b8616fc52680e90eaa012c44180170d6229949978e2f1026106c6308459209e0bea02ec24f2886220c5338d6f069d012e0c2933924d2059c33396471c1230aa012c03110ea008443d85e50b4201141b5810b00ba00941ab804b093a12c425484ad01aa21e405c812b023e170404580db13821aa40bd40db802e1ac44728b548117510c03b887f15d2220c47e8a6714da1aa4643808a8173510c24e888314ce29b4643808b039a03fc09c408b80ea007c00b94cf030a2f6c19c813a80970dac012835700ba01dc010887b10ea00c412785e5008a21fc0e385bf0b86199c07f811f00960a7443c92b10eaa02e4271848701b61ddc11a83f3049a07f4178818f0116373c45d40db95d21e5447e88c11f7a063a05cc56f0af2005cafa879480971234a5984e2804b017403b8045105207fc10d81f903ee02e41aa805d00ea00c443a80210bca21ec2d0804506d6042c08e801f01b60e9c0c7841b23d6061419c815f0b7a0094a318752804b21fc2f294430f2a220c091802514ce)) (q (ReplayFast.packedGroup 6 0x428203fd14702fa01fa2b8c78d0afa123c9df90ef0aae1e22094c129002e14ac6f9456d8662354a2a0c9530cd619bc0e980f9246114ce46e85299f86333c0c785328a4b02cc0b281488a07052c41681d289bb10c466244d38ae2005a247c6bd0311119612e83838a1e074a1afc2f102450aa602c81a9272509e63ab8a35149e360483186d7043246320dec7570dee282c4b88dc112ea491c51a8a4f127637dc2378a0120c61b5c184817e815f481c232401390d621bc0538667002602bc8a388e125a6371c0a08089211a1be4436939b1e2a29dc3479687013d004e43681bd1166004c82041bda28e0224053866711ee09e2057d4fb02821ef445990410cce02bc247886f013e47e45148a2f194629fc3f893e11135036e4c981d2814f0d7c053904111ba0504090848f0cea036c0be87af10d642347f086f9149e35bc520938f113505062ec8c068243029c09081bd09a6029c33a835f2082237406d86f710de483c04f87bd0eae315c1df8a7d14fe05044ae8f651b2a33ec9b4820507062f9c33781c7057e39b20dec86f06be029c82088dd02fa1cb412880db241e027c3d783bf238229f453f906d1dba24ec485938d066233ac0de8fb70f421e9416d87050e0e0aa41b28211016213460fc8976837b0d7c053904111ba05f433a85ff1bfe1be4090c86b2119029e06d8089228e06f46e384d1024221bc04f89ad135e2a240538c59045e1f8ca5080ae89a306f46e380892a4109e613c84d11b8d0d7e1af886d002721ac009435f86be199c82084dd04f2371a26ec66706be4104268c86f070a3b94436886b193a192c9cd843121124ed21afc4d106bd134e602835517d5123e5c1835516fd0d7e8a3817d091e371c1af93df01b51346044867502fa123c6e3835f01b621ac268422384463422268c3af211a1be449c860b1319123e1af81bd0cce410433a8503091e2f9c602858110da1bfc9cd93b5066221bc5cd448f86aa120e4368bd286bf0d7c213c7af180d0d7e3d785d886ab19cc3349147011219d213cc8cd11921084406852883431dec6694155883a05520caca6714ca1c046308354826f035c750813681bb03741af41839e1212c43508278827f07fc2b6407190fe30bc439807081cf218c19a83370e32004600892f680e3039c43f813f162a01c42e58c2f10ee568c60180b713c5039e43f813f162a01c42e58b1d185e17245c1818310ee300c0d086f9032a121c24a807901ba0d7c5e284830f22039c5fa858110e6568c05b842689074c6c603419580e2172c2e4887f185e2e0c0c1887718062c7402781a10b3e037403c8483180e1d8c09f8b1515820654ad183dd28a9120e3c8857909d50d7e1b984d0855b04cc0bb80c6834301c42e58b83032a568c03b85c910fe30bc43b8c03163a013c09f8b1503422fd42c082ad06be120c60385412301120e37c804f0a9e011c5e283bf27b239d21afc877180630143ac8ac106970f746f742ad97062b043aa87910efe301c602828787ba3d1a0d0c077030621fc58e8c2f0b922224073c0e70f0e13fc4b0848306bd039e0278eed2062039c30f419590fe5a520c1c0710b9621fc6178b1d03060dcc0ca81a10c922fd42c082ad180604fc58a8331178a1be452b8a65110630ec3aa8759180e301419187d30d5e44ec8208aa6834301c42e58bc50c5621fc09f8b152b4618740448e1b227629dc1ff8fa31a2a13720cac87f027e2c5403885cb163a060c1988373178a18ac61794330cb62fd4ad18581077e386cb23837514fa25cc3868946830718ac43f8b1d009e01c42e58c2f0b92060c0ca865b00f2568c24a852509d61e2c3c88c031e62301a0cac1a10b9221fc6178b1d027e2c5403885cb06420654603828706961e2c4448c0317ea160460286f70662295c5328c3a8697013c53a8099094d0a1e6038077009e1dfc43b82872302300c11784870b320cc409b80e906ca4d8c4d74195834221fc58e804f0b921e440ca854f008d065603885cb034221fc58e87912c02300c027819503fe049c11785c9185e04fc58a8c050dee1d6443995a30696121c2cc8719026e28a4222c0e92cf10d2e6028c0306be12746938a351b3238ac65e41a18b9221fc6178b1d0306013c2cd9284832b1e44191828a830703740c18cba827f21fc76d407190fe2c7461785c900e221ec58a407180e221cc5f8407190ee01c45bf8be9032a299c6cc845e825b057c4d0407197ce0cc443b8be9009e123c4398bf100e2032406e813f0efe0d7c27584ab0abe035c121812d0e9601e43f1857917da1d8c222413f97e22fa45f5875911065bbc5338bc11ade347c1a581ff03421e4409f41a197e22fa45f685bb003a2482038c87717d2167c3158bf100e22fac3ac8e2080e3167c315804f17ce1dfc1af84eb1dda12ac292857f008e06845e080710e960efc5f987e32c5e3552247c87717d2121c2ce84d3090e21dc5f4848f17d61d644418a671b3250d443b887308622fc2247c791091e013c5f388770a9e06840238873178201c45f883bf17e602dc1ff962f1e71068612282430efe013c2a7801727ca04cc0d080c68d5f235c6b5454f895e15cc27444d3a6362fb2161c54f14cd09d61df834d249a032438c848704e90a2610284d282ff1f9426c96d921e220c40bf8f06850f0a1c16182888b6b16d445c465f8eee201c087947686db) (q (ReplayFast.packedGroup 6 0xe5a0e2c6f706fd052e1fa83ad0cea2ff41968a71124a10e41998a671a3e0d240b581c5215610dc6168e4113762af41c78ced03d2063405982d3029625944b3897b02ce05b410885630fd217b2196c1c504a719d45fe8c3b05bd07161d68333070a19d45fe842d17f6094c6008ca504da3d6c8c18da3033210e421b85db086a0b644a5816d14320cb453383511a3e26ec344834919da070c0e290d0865b19d45fe825318020e142168ca504da3d6c1d691831b46066421c8885065a344416fc04317ed06661d6833313a6274483689bb06920e3c67682df033202cc0b28502865b19d45fe825318020e142168ca504da368c8c18f5b17f60eb42ed84bb065a274421b843505b225a44cc8459061e173c02f81c8865b0eb41998d1f13760d241c78ced02260b7c08a426d875a0ccc5458a89151e41b46dc89bb124a39041a48883071e33b421c8c2d086e09640b582d3031a02cc6d9425397f60e1433a8bfd04a6199c1368bf511c61a545728be506a2220c3aa835d0afa0c740878b810ec22fe2129cbfb075a0ccc1c2845107ea12f45338a6514e20d443578d1f18c2249472083491f922b746168437006a094c058810d065912f60db867517fa22142e484bb17ea238c6a744bb8d8209b2228c67517fa11444418e4913a2002c5ff8f8d17f21d6424bc87117ed114653889251c910d7633a8bfd06a228e44428bf50b92173c4718b670afa37ec42e880f15ca4fac00b435186a20d74228446d93320c3a228cbaf06660eb45338d1f069229c44928a651a2a26ec2168c01194a1a1c21b843919da05ac15e80b3225d0d765d78a6700162ffc3338a6518c23e345fc8add0dfe16acb434351975e299c19983ad1a3e0d247208a71124a29946308abd04da1fe47e48add1c923a0c0f380f502d6114410d896e84db2ebc136867517fa2ebc21685a106a2443c4418b6717aa0d744d18d1523063004374880f223a2fe4210c75906ff21dc5fb435d8cea2ff443b8bf708da1d643878bf886a32ebc1d68333103e299c5328a711a3e31844928e41069240d41fa8fc915ba30b421b917904a600d4058832d81f20c3c4cf895684db19d45fe83ad06860fd42168be51472299c5328a711a3e31844928e411f9210dc0ff822f04a60bf455d8b8084cf1c0c0fe426394ca26e45368f6522464da47e78eee835719d44418bfc834f022433a942917f9061e1d7867517fa2af43b4830b2c8e220c5338a6d14e235bc7b28925239a098c3598234827321e45cc41358112010e43b8bd4806721e443b8771034e00cc66381af19f2108420e81a511860be440383f3026a04e40f8837f030e08bc021832d0996131c3794187ac4618947b18a7106a104e643b808910e226c209ac7710066331c20e81a5035e230c0d3808910ee21ac387804f026a30bc4388d0f049e2f845ef8e33177d04d643b87712bc617cc1f18133030e21c4331403390f25baca268421083a06940d787710e9212ac25794a1048621dc3a081a7011200cc435804f10e204e424b84bb097a04d465f80d304da198c03c86ed01da30bc5ef888506ba2f8209cd4a10ee21d24b75944d035e069443b8741095e1084019887110d6013c77281ab095608bc36280c90d8e07fc13381390b9217cc5ca84210112139c69784ee8d8f1084772841d0e56343c3d584e706922c344d18c610f9d1b1612180c68067108420e8749093a22cc34786c511aa00ca362c41d084222cc347808907e626c40f88033ac4600ca306c98f1a69085e10b877327b90a16027828504d2090c00b80d70cc914fe5338a031ade18bc50f87990175119670d8da9077e0dd48d1834d10ca0cd4307860d1aaa059429f84648d7f081435cc4d907ca13d40bf414794fa29dc67789d70c1e18340a2814709ea13cc4b98707052108f611e83fb06c11abe538892514ca31841fe82cf087109ae412826b032310dc0c8843c86cf1d8411c888318c60d9a014cdf50ed22bc41858a6d14e23d946bc89250052098c35986af086e500c44c812b1d7a3ea44fc928e8d5f0c2c5788a71124a29b47b287690d661abc79a46b38786590a357c76915e229b47b28263061635e40148a71124a299c6b78df50d5e020c0c8843d11321482131c7c3125d00a6014802d04c51abe1728af114ce35bc3f481a902460f0412d4693904614e444e81a90782048a32dc1c9087919265b38baf22a2102419c8aaf08b118761988a671a3e0d24538892514ca31846168e5b0f9a04ec058917e8c170ffc30593051a45182e5458a8f1b72249444286c7087117f62188c548be3238c18f883f1bd1176620d841d002e238c4068a628b970cc4918456780c60b8c87887bf0ace18b43c086cb0da60b6433781c5061a021c4d044b58afa17a4a7a8ae50ce21bcc19281d1096a005a2ddcc1d180a399c50f459d86e628ea2cdc873201916662be93230aff550c7e84525864e3c72232ce1b14ee275c45d84030a1e0efc23281c7105a0afc307852514660cdc0a444438c6e110a2bcc86d004f21ac013457187fe0fa2011c02317b9009e01381f1228e2f6c0378bd5177e0efc55a889717b2487437b85710f1e2d8c1b883ff0bfa36f22b8c89703e2008c90e412984ba488c0d44027977e386c53e8edd1ade07c48a38bdb00de2ad42f880270ada192a05cc78d0afa02e435e93bf0ae2014434986970252) (ReplayFast.packedGroup 6 0x10b40428bf70df204d2161c585141504d661e8a671b3205745368c871eca29043ae91f90f5a4c6c3d088310dae37dc26f92dc810b021409a8c00814b140c042c04917f60dfc5ff87af00922fec33a8bfd01521f8c1968b99085a1adc2b1867517fa1b644418a6714da29946b78f651a2a2b2c44e83c701090126054867517fa0cb45cc86b7157a23ec05287ab107a118c5ff80490c56125c3788a370dd6074416187db0b92263c4418bf720962fe45338eeb2ce2158224bc0a90cce125c600880f15c9125e05480a508c62ffc024862b11f61f8c33a8bfd05460b0c8614463907a20fc47d87d11b3a34ac32c81d708ce1bc417c81b308af156c00b40498152029441e883f0f5623ec33a8bfd0db2226c53e8db9110a172416186f509161bcc03390f908ce0be402442c3814a02a433a8bfd03ae07443ed898f09dd02963718b8105860294315837f17fe15f447d81ab14ce35bc5ea8655064a226c42f87830861029633a8bfd08ae220c47d837f17fe02a41968b9914ce002c5d7846317aa12d43cd933b03a20292231c4570cea2ff42be88fb01521f8c2ee84bb2c7e1baa22bc6e305862e021bfc87317a904761938b5881d742a455780eb02390bae19892a68587139c5ea429d917209fe16e84968153010c5fb829d01522fec13f8bff065a2e644468b81058619d49148bfc853b02a45fd867517fa1d9c4468b8084ff02a45fd827f17ee1f2c3c193ec84ff09fc0548bfb05d623ec1bf8457053a1b7c426846688af0dfc0548bfb11f609fc33a8bfd065a2e642bf88b10f5636740eb86f908ce1bd419385c917023a243b3820b1d590dfe0548bfb11f619d45fe832d17320eac1e98d2b175e195c2bd87d11682216c3aa832708ae2e0437a820b0b922d3444342eb91f60bac69586570af61f44378845710b50bae47d8253053a36744268a58853b15ec47d93ed0cc2214c372425391f615fc4588a371b3902a633a8bfd065a2e6440f825317fe23cc054838510e2298c5fb809318021be43d6915f25324c6c61d90c3040a08345338a6514823dec7db8caf05ba0f7a054c25317fe19d45fe832d173202a45c082eb15e102a61298bff11e61acc054825317fe207c33a8bfd0d6e0a744388092815309441968b9904a62ffc479827f01520dfc1298bff11e61aca1bfcbaf0666207c33a8bfd22be10248718e6f19ba1a4c5458a89075641b46dc89bb068e30ec2c6429d8cea2ff41b98883097a2992042c67517fa2af445b88b906fe04ac14e89f9010a1f5c8d5437f8cea2ff440f851117aa20bc43b809284a70cb45cc846304a6299c6b78acb04b60f1c1bf429d833e048c09581a913360a7429b93430819125e3d187a50e0a142c29e863109ed118e13f846318010dfe33a8bfd103e1adc55e825322be299c6b78f1517aa11842f6837e88c7239c465444197f209145c042eb94ce366443891f917ed02a64798d2b12b2118c0eb80a884ff0bac32484d318020fcc40f827e85d71b14269844118020bac5fd84970d811b162698c0107e623ec5fd827f84fe1b0633a8bfd0d13220c2b1c0430125125e1f9832d17321adc5328d1518c222e445d87f50cce0cc49758e5b08b235740ec86f10ac61bcc2f5889485d719d45fe84d3180211045ff82eb07e60cb45cc86b72a8a21743d587550db2220c3158a651a2a318445c88bb0cce1bc419892eb1cb640040ec8d5d08b111062698c0105d60fcc33a8bfd11e6125c2208bfb2a8a21742bf87cb1b3a1d545fb81d7146e1bd433385c90d12221c5c08a650ef234545298bf88883125c2698c0105d60fcc33a8bfd088219d45fe881f11e633745fc8f7b14ca220c578888501262e048ae8f1d10ee588a349c67517fa01d432b88b10faa26ac5fb444191e60fcc69584410cae1bd437885c90cce363a24bc4d3092e30022bbc5771a55125e24b86498afa2fea20ac4151411125e33a8bfd0abe1f9c2f6849689a7106c57288e7119111364738a6285d70bac2268649083a134a324cc01008611342af857d05fa19d45fe8bfb0126220c5368f6522be20d2226c44d07e619d45fe86490086024c34986b394c63002349cbfb0cea3e3c5fe45639176199c2b146898cea270c5fe46498c920bac5728c010cce0c9c5c083f30cea2ff402189c317ed1926192844b089a158e378865517a9140e2658c0089df2fdc3ac8bf889cf19d45fe876706fd072e16781ca8997239c4748a9314c6204400b44c7856a42dc11a44bd975e318468a864906724a9a25dcc0111c614a2228c0f5049910be1fe81d2805319d45fe87630f7a220c5368f6508a220c421792091e621444014442f8cea2ff44418a6518c2299c6b78d99072e10bc73a44518fd211421a8cae5120d00a655e867517fa1d8c4418a671ade1ef462a8b99113a0f04798817514da3d945328c6106a24ae46cc812b130600a465e84bb047e0d8421783fd10621a4c41b44bb8cea2ff43b1888314da3d943de8fe11f5214e422843518cea2ff43b1888314ce35bc6cc87bd10c60cc444e871717320d4443d8f4488a319d45fe87631106299c5208d6f1b322af4a14900b07860f041ae43979d460cec1b0435d8f7a3c549af8e0f0df21fac28a81231322385c96e87a703d20a52014c3db10f600a21a8c67517fa30ec5338d99056a1d8c55e88631e6242dc2b0432d90f62f52169c831236e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa41bf8bff17fa0cb45cc842d17ea2af45d781bb17f6024c61d87bd14ce29b46cc8d6f14823d9445280a508be59c416987e906b90256333867500520dfc5ff801517f22ff41968b9917ca01c4355809515f203ec442853114ce35bc0058baf037610645fd829f016e052a14fc55706fe2ffc00a8bf9294e57742fc8c5e85374cc40c741b594ca31847898e5a8367236c998895b1871061e0d98bd482a723c41e9841912c62a7200acbd5030e0cb45cc8015175e002c533815317a9005633a802917fa0cb45cc8bf5157a2f5400a8c0102a6299c5368a651ade321c68a90210156010c5fb923d1fe6102a00ac01510c206d433a802917fa2fec01e807117aa0cb45cc867500522ff44428a671ade366444b8bf510ee2fdc30c875926be5ca491e835a802b0cb45cc81b5066219d40148bfd17f600f40388014836b06d4128867517fa0cb45cc8029187a29b46438f6514ce35bc3ae842d17ea2af463587e504fe3cd4565902105a906d633a8bfd065a2e640148c3d14da3d945338a411ade1d741c28bf5157a2e0414d8233046e1f9413f87af23865b64810815f03690a6e33a8c7517f90a364b58a6c84ff18dc3dc86d8807b239401e8afd031d00f647293330079076e17888b6838b0b9413f41b3805219d45fe8f0900e1052e5fb86f90cea2ff40148bf5157a2ffc30c88852096299c5328db9075635bc52089b91fba0e8470f828d053e18dc3d382a50246385c27b847d08ee16c205bc67517fa2fdc30c86f92536052c5c040a58cea2ff45fb80b71c1d02062189374809315f42ee81da80532f540248bc300522fe40528bfb0102300471f81538cea2ff42108882810302040a98bff0cea2ff4471933b0c5621dc1948bf70eb21b62052c7e5038a19d45fe875d00922f0c61e8a6d190e29946308a670bd2020455e8d970e76127405284a107b2282c1988134814b16fc5f2402997aa21dc5fb8049178600a43bb81b280532f540528bfb10ee2fdc0248029178502965ea80810afa054c5ff80a51802238c40388550ce20b1c42e42158afa238c32f41b397f600a6014818790e62ffa052c04917862af42d680a51b7211ac09ac87b17310296052867500922ff45e180811e122f9455e88850b4e21ec5cc953d08d502960248bc310ee2fdc55e8d2301522a246b7887b17320cc4137871118a902060248bc30cea2ff43338081180205dc0218bd510f62e641df85ad042a3ce2042c675110a2ff2040c08117320cc433a8bfd026a238c572808517ca15f46d8810f17022fe411c8761014a29b45328c8718c23c9437f919d14ad029633a8bfd15ca04d4471857d021e2fe46d88b4f1701020633a8bfd00922f0c09a88e315ca0294040887517fe06cc0c3804311062fdc3ac8bf90afa043a0d9c13508562eba0c3ca71124a29946308a6713760fd40c3413580922f0c5fd813517fe069e01482de826b04d460080a501024be20a5c2430efe1d2a09ac67517fa1a244828bfa810b199c01f8695180204d45fd8ee717f619d45fe888315e230f42208084826b04d45ff8695180201245e180810cce052c3aa85ad1a462a245478d6f124a069c1df832d1731069e44e84370f560bf442b86dd10b1061e19c83af1f9240bc1c7822f0535052e34a8c010092199c2d680a8826b01245e1867517fa1a5460080810cce0ffc43a8b9910e22fdc45d8a8b1dba36e498c8883045e04e2052c66700922f0c33a8bfd0366029404c82f5026a052c60086b5010a3d9c8af9354829704d45fd80a501021a5420f8baf030e2e040d3814b17ed0a8e439864a834f19d45fe804917865bac4388bf917fe1d740d3414b8cea2ff40248bc3175e052c5cc83391876299c43d864b20bd061e0248bc317f61adc0c3817786fe2ffa09ac0a507e619d45fe8135118a107c5d783390afa36c40878b8118ca2fe209ac0a505ea02640d980810cce1ad409a82df027319d45fe87670eb22e04a328bf8826b01245e18c011d5606aa054c6751f0a2ff2052c1b300922b9421440818ab602943f1866700922f0c35b867517fa2af40408c010d2a2b945f2880f10262fec5fc875d01522ffc3d78481110502a65fd867517fa1d7437f804917862f9455e887117ee1eb49a08b810356299498d85ed298a365c63089b9090e157c24e82c510e6502a040c081170219d45fe87e30cce430c3b382de810301245e1867517fa02043f1866701522ebc45b8ca515162a3c6dc8925026a2ffc44183af27be10dc3d582fd105616e45fd413581522ebc0248bc3029621d45cc40a98102199c3f18049178619d45fe85ad117a2a2c6dc81ab151e24945448a411ade41b42ad80a9026a2ffc09c8bf70c32024c73a86f90f46263c1d5828d252d04e63968abd0e1204e4036c3bf07d20cc4036413580922f0c33a8bfd0cce21c443a887317ee024c5cc86f910162a9c01f864a815319d45fe88b317f2205440e82ed05e6220c0248bc30cea2ff43f1875917ee21c42dc8bff0f561f6c6a38c550c562e641518177073d02064608c010fc6199c0248bc30d6e19d45fe8abd116e2a2c5448db91ade290405488ef17fe220c0218bf70eb249c45fc808104e62274654850b0ac102a63f1867517fa230460086670ac6430a052c2f90f8102165fd867517fa1da43ae8b8119b62fe2024c04917f619d45fe80a517f202a43f1832d1732) (ReplayFast.packedGroup 6 0x9c4368b7c804f00e401388c682fb2a2c2278e96804f4f340be822d066200e4013823910da07ec3259523141626bc1bb905682fb21a487480270072092c116817d228e004c85a8a891ade21b40de40db81b609e4423424ba79a00e48758579049609e6436827c849721b48758039279a15e4198802703f6192c664886b017108b606d8846837b07ec1148bd482fb009c01c88e1083229aa06dc0db112e43aa06dd20d0e1243a4218886d00722f6c55a81fb004e192c37c80db228e0ffc26093cc81b743a401381fb0c9607c4437824f2c362e5202ec0db0529009e436886b00ba21a48748431007214cc8a38027211207ec6368bd5156a2f6c5be8bd90b9a1d6c7218a3510de0f745ca405d90da01740be802710d600e45ee8bdb16fa2f645df80190d450176434802710d600e41c290e910da2f7490e8bdb16fa2f6402e824b1729009e436803904fa06f48758027279506f613e8bbf10d62f6401c8bdb156a07ec00a85a117ae08b40be8bdd00321d5c4378b95066206f42c3858904f23664520939f197a0a247af422d90d621a429990e909ba451a114cbdd1afe2f5a113c331074d06ae5d08bed18221ea45c441a19782136c5b040a7840a04e201cc86d21d606ac5df81fb002a225c114822703e22f5c127822d02fa2f743d78d7f1fe229fc53b855f1eca275c3bd8f351d7a0bf45be876f0c962f4c05389cb0c1e00e409e8b6306f217dc02786db051613a40fb87472a320682116c77500ad089e44b81ab177e07ec00a9147044e2f5c12788eb151235bc4378e1b1729089e0d58bbf228e0ffc1148ab503f60054113886f10d62e5421883bf045a0f5c79c422d8d6e48341ee856c845306ac5df8ab503f600544378b95241a1be43d98229228e0dc4662864b17ae177c1d8422984521d5402b422990de2e5419881ab177e2f748e08a77241a07ec37c876f0c96295a0d5c76f03f600543258bd310de2e54198822910d2123c1bb90e917ae4134a748b63202e3ac40d586c3140d08a613e886f172a0cc40fd864b16fa2f748f9920c844f07c48a383ff0b92177c2fa8bd3202e20ca07ccbbf172a5b1426b80930f9a0344a0380f883b70b3c1fe83588357160472385b2834f287c44e8b9b077e2f120c3c02b005a0d32052d063014905de6e38bb88297451c614413989ea13c42494135910a01c42e8870f16e9010e4c88e17052a4b743d240298fd60c0a00ac32d17320dfc5ff801517860efc33a8bfd008600a45fa8abd0272182c0148bf50cea2ff42e88b6700e20cb45cc837f17fe2f5400a8bc3077e010c70d964709ce2e0438781350b7a2fe209cc3bf1c66221482586390c6e29946dc87bb1a2a0acc09584a5080202a209ac32d173200545e1837f17fe0efc33a8bfd008600a45fa85ad017b182c7ca40a5849a0cdc1614095817a089a049c0b5223502461fc82bd086620b409582a70725010e5ea80430269021617784888087010c0bb4083866e07f2021c01517860efc600804317f20b7c33a8bfd0eb239d46b881aa808700545e183bf112e19d45fe802901062fec403804317ee1864495904b170201c44688186810700540d38bc2802b00a45fa867517fa0cb45cc801517f20dfc5ff8085030e22145338d991ade020c600822917f61ebc5658f4510ee2fdc0488093014a1be41ad4083865a2e6433a8bfd002a2fe40428187110a29946308d1505d600a45fa867506fe2ffc5fe801517f202140c3888514ce35bc1968b9920422af4221845b00ca27f44598095025629bc5128a651a2a02a4041867926b902a605b867703a502561bf8bff0cea00a45fe801517f202140c3888514ce35bc5fa91d3002a2fe4014809517ea300433c837f17fe0cb45cc867517fa02140c3888514ce35bc5658a651a2a4aec8108abd02564dec0e940958cea00a45fe801517f202140c3888517ea30045328d151fe619d4014837f17fe2ff400a8bf9010a061c4428a651a2a3004287832d1732299c6b78acb17ea40845378a25157a0254116812b0c6e1b2a04ac67500522ff400a8bf9010a061c4428a651a2a2fd460092bb070502160428c01002a2fe41968b9906fe2ffc33a802917fa02543548071110a299c0058baf03762fec6b780a917ea1ebc43b8f44810b00a445986ab06fe02540d8818b0cce2ffc00a8bf9065a2e645fa8abd016e357c04240b794ce29946b78d15023e22da054c32d17320dfc5ff8675005202a40d58a6700162ebc5fb8095002a2fe45fe80b718021aa40dd807117f61ef482583ab138102de1968b9906fe2ffc01480a90356299c5328d151ade2fdc04a818b0cce2fd455e966d247a40840ed812281532fdc04a80970cce19d4014837f17fe00545fc832d17322fd45fe8abd0eaa1d9c0498b81008e2d9c8878a6714ca36e40058d15175e06ec600844f116d02563338675005200545fc832d17322fd45fe8095016e30043588531096e156c0a58bf701521d9c09c8b81045e1c3c5b38bd5221e33442228a64815319d4014837f17fe2ff41968b9917ea2af40d580a92186299c53282e51ade345491e966d204204ac7f981d2829700a405b86b10ab600545fc8099289902de00a8bf9012a063c409915d002a2fe404a818f102619d41bf8bff065a2e645fe8bf7016e002c1da8a671a2206ac5c08245027102de5fb801517f202540c782d10cea)) (q (ReplayFast.packedGroup 6 0x4e748648a0b0f4631ac65e90630b120a3c26893d2851b239c1468dad172d0a360fd8581051a0c6c4738a6525a63b9452b8b9510ee323a146cb77051a132c5cf431b95ca07ec2c08667054e0c6c2348373090511a6572841b11ce07ec2c08667054e11a40ec848396ba173c49f89ff14de5022142c58114ce14fc3dc946884d31814306422b866653fa084cbc105de17245df80710b9e21dc2be8b610406013c43d84eb092a084c32a807903aa12dc37681b115be042418e822b04d1084e10184af009e15f45158323050a0b2c109885901ae19944c7440d83aa140c3764313881a0c4a02dc05f00b5000e19a800288a3120c22840058f5e00120a9c03d02a515262fd8662803f17ec00f45018bf6140200ac61f00291516311801482b3056400a44fd89fa00522a0c64f002905460a8801482af055c00a45378c9a0052299c6a1002914b634880148a3b1a3400a45098d160052281c645002913be321801489cf190400a44c18c7e00521ccc69d0029016e02d839882e30ffc26040fd86de03f2001c00302e111562f7855c8143124c050408f88aa023a26fc8e311d9114649391e281ef03dc2284183830642fa15cc07505710cfe19f82bc85475c6c169408981120a8a023c77f008d09a63bf826887b700b41ed44ddaa960b1226ad549029508b6353822c82a710ac0a940dd8bde0372269c7770a9d11ee016847a83c323940f044bf8eee37b225ec771117d003e479800e897720244a442658bd20992072c77101c912de2f58816895b2cb416944a18bba503a24bc8071a69124e2b582888237046c69d42b78ade0a6a0f6c2b703d90a8615082bc891f568c169448da04e0a9a241d71105a5120626a82a6889f4cfc16944459f96052a220cdb7051110ce5438d3a885330dc1534421892248b220fc6290029101e70686ea81373a8404d440591061d6439f40138026442a1fec01308090fc6009852c87d7004c2a243e98026194a157c013055d0f66009848c87af004c83940fd802603f20a7c013029d0ec60098c76818b004c0624249802609221d3c01315750e7e009869e8727004c2c743838026544a1c0c0132de10dfe00984be86f3004c5844377802653621aec0131b0d0d66009962286ab004c89d43518026370a196c01316290ca60098b1c8607004c5c542f580263022177c01317990bb6009838085cb004c61042df802623f216ac01310f90b4e0098c26858b004c5f742c3802630ba15ec01317bd0a9e0098ba2853f004c5b8429b8026306a144c013182509e60098c32849f2e943178b9a849710b4b0e96471dca1d645d990b313de580c56e8359019203a40db8296845b12b41f841f18026309c5dd8c1507d62e320eecd6f01120054b0e8cfd176228145cd41db8b024ed20c4d375143e2ec20a4c7591106299c6cc94350dee1c5c538892514ca31845018331253608141068a0b0e0208f42c482bf043225944ce813b061e18b428985091ca615040a4861082b70afc2a441478f22101a090c791009e17cc9ab40db80262fbc5dc8e7316e1034e21881a6818f004c6138c1329b23a52061d089207e038205cc013184e511c60940af8026309c6098b8b18122e8c6bf8c432b85026e06980c680df004c465835111a5015e4078016807335245f44027815e11a2011c29b0365004e02b886f10da21ac009878d0f2621a401380c321d1004e01188e1004e21bc01c80130bc64044875803d018500e683d8022802722cc347886f03e243aca7480271b8e004c5e98b63172a00e4758405790d621b402b8023004e01bc43490e901361af40c4886f2b75026e4368bd3228e009c6e38bd71bb22a2400593cc80df5acc02b806f0c96451c01180271b8e02e482084cd212d015e01180271b8e178c02b92c110de02e400440578ede5aca01cc00b140d008e4238147090621fc011814b004e371c9e6809b011200542c0803906aa0eb4836818700ae483c06d90ea813700e40138dc710fe008c0a58089002a4f341d68a7d19fa43aa011c1470136008c11693cd004e371c7048a89001643aa04dc86d10d20484044801521d22efc0138dc707ea015c43780390c5e2f745ca809b16f9051e0138dc7028e022400a85a110de3b9401c886921d258743178cfd14fa2a0c8368edd124a21b4b068b95177e0d240ed80f8828f21b4013802300ae21bc6e380091206051c4378027228e191c77281dc828f015c013802310de451c6e38647007201bc00a866d2c0e2a3c492815a8243009c6e380232a41015e0a3877500ae009c6e3886f00460024011914710d243a40138dc710de21b45ca8bbf00160fe44e88a8902b6460c09085e70ad901fe03f8e08828f21b443490e910de00e401180271b8e21fc5ca806f049e2efc6bd801514fa41b4125814b028e17dc46e80271b8e21ac7b796a117b1092e33693c6845b048487541fb811200520dec51d0c5a18420a3c023004e371cb0689b081b70ce41d787af0c5e051c450407f80162a2201cd14d00474f34875886d156a2efc0138dc703e2451c4d68a8900462f7401c8b630bea21ac5ec807f0f7a0ec201cd0eb004e371c0f89147135a27444d78038804743ac0138dc703e2451c4d689d1135e008c4368ab5177e1e3c5b18039a15205e40868e48804743ac43680271b8e2efc5be886f172a07c48a389ad13a24614011402781b6) (q (ReplayFast.packedGroup 6 0x50a058c3f5075a22140588a6714de1abc26b85890b0e26ec51282e3020e0a42041c3350105050e1d683331a3e26ec3808a0b1c820d24676838f0b1218240a1860303d23b2c10d89512d1915960e18a14806b00d411140b1875a22145338a6514de1abc26b8d1f13760b248648c61144a0b8c1a48e5b01620a42014c7630b0e162459c856526361eb41028029057e07e40e389d90cde02122fcc2051a0917de53385f5a112423a2f7c331188117b637b85e78662464a006c00d08ee0b9a2f1c205057d177e3bc82430e990e4633e8bc1175a576c1d683f92d0e18241c840df8d2a037a246d3d1172612341f045c1991e395c5cb45bd819a327a2dcc8851106124c3b18a268653017465741a186522f144428ec3034116ce645871c8b633c1c3d345ada62a22dc3368be68b3b2194309457f8cd219b45f944fd89fa15fa2c8c3ff1ef116366ab8aa317cd037e06f85c08af307642f587508aef186c62a8c2a8ae7067c9c245278cda430a217c66f03a50fee1fd842e89af29c449284d70c3913de784949b102623421c8d67b07222eb222ec167142d0c863b8874282ab1e9c3d187fd09ed015e19388e502aa1e4402b41cd839a1642047c5ef01ba1c3c3bf804f03b2023c4cb41af91e606bc65c8577163109962f0845c83631fd433f40c18cce005204cc1d90be60302023c047012e02620d7c8f31e3a22c41908fd0811f3bc40d881af04ca01e422a808f2011117601f845c81af3a8406b95c4882315cc04e440f91e613bc45843e7916e5cbc3654117881e104408b41db83b60b12165c3271b3a23c41f3428b809e1e4448e82cb05150c363fa830c842f076410b87d8884308141ef421791e616343ee85270af103060278cbb192e085c06084ab0841164607f85e5192d163e40996ea8b1b0c841668f1c87cf0f9c2ce405791ca0c9c9a6895f00ad15fe28e80148ae7049c3c8832705ee129c404804681331e4419380990ae638d4253457991e63f4437a456f94ca34545368f6514ce29046cc87e7117227ec333819f1e1253ec37c87ad0e2a1fc465793691e0e0b743284549882a0e8a0acc4ef002901de0ac854480e701dc03985488ad7238c467456389ce140c03c44e989d215649ab455d83a2263a08ec8fb0239156e27385031bfa23ec4af885f082a1b922a7c8fb0a5a0744a55454b8aea147437845419bca005a29fc40f035114de2be8f568a6721dc15e4531849203bc1614429802e3a7c370842884ef09dc2a244d18f0a3a2c42b82f913bd120e19180ec88d333540558ff3081e074a0a2c1450579115e00593e680bb0b7402e43818a820e020a2c145089721dc144442982b20ea2154c50f0551106e43b824887ef13b400a43998cce33e21b1c8b90ffe0d8a1c0c53700f10d8e25282939b46074a147c713049109de2998399002d065637c8293040a08ec4a141458e120e04079c873057902fe4718de88113235c6b3401980322f7202ac05b01e62e6c0448ba108562e44471880700aa2e4c10a87770afa137c42a885d174a1eac17e874481134a441538055172603cc5cd87090ec602fc61d8a6714da35bc7b2814516ee505c7d487e30a72065446c8cdf1126323c0448276832b2aa48f48ba4828b09440a280bf00aa2e4c1538aa903f62e5c2c08b9521b230ec5338d6f1b321d8c798889d0c6618d41e0806502be27844be8fe5041e24c437e8a0a828b16840798b9b172e1a548ec805a81e70a9c35b80f3174207ec88f824f174a3cc494840f3972a015402d86b7100e03cc5338d6f03f621cc5d2887701a503ce15386b7110a447419640bf8e12541202dc2a7173e319c5ce875900aa2e4c0fd805b223e2e9414784310329016e1538b9f173a1d646948aa917424e74b5f8c3b298a4a645338a6d14ca079c6cc8a411eca37dc630805b1f6e32bc1f28ebd041e13d44bb8991035207e414a814507ee162419e809301e602fa18dc1390c290a3e1538b9f0eb22e94b0e828d9ee639d20d6c6ff006a52fa0cac6d90856093a04fc0f50431015604f8055054e319c5ce8885110648a4240832d0eb22ddc3878b9e813f027c01e8a671ade01540fd8ba1035a0a3a04fc05503f644845cd82a715522e5c04f828480ab0a3402a81e116ed01561538195051a01544738761173e15f40878ae528e10a3602a84cb0851065620d841d27e601540ca84290c2e12320cac75508362b949f9841d11ce0a9c406857510ba21542258327064a1bc45bb8e0d0ec216445cf405580aa0c6c0ca405583c21a945338a6d14ca321c630805508563b9202ac1fb16ee239c14683f306c62e5c2c08a0b20ba323c5cf876d00a90d8e34a884328e21f8c9878b9e851b07ec1b0836318f608bc0748b9f092e323c5058581172a35345cb419583f62e5c4738aa917421a945338a65035a0a346b78c61174a0fcc20d841927e62b945c88ee50a6240e463e8195045e2d745cf81d910221d4c65a854b1d710c6e5d082a706360a34441431ba7e6177499c427184e22b92147cba5049e32d20d6c871051e236c6878ee525060f4c1d188cb119a0bcc0d68456851f2e7440f848d14da321c7b28a671482280c6cc8aa903f60a3c5cd9505191e383c5058581172e008c5cf939d1a2631ac831805b0d710a3e5368c8714ce29046cc881f155207ec1468871099610642468d29173a2e7c5c88ee52a0a) (ReplayFast.packedGroup 6 0x668f0801910e605fa00cc10700aa037c00d81fb0e5a008c0d98667007221cc00c403980e209841fe81ab14ce366403884c3007216041988a671b32283c53289b90b2e2fa486482c904c61b9c0358a0b01ea08644f2918a81bf478400d810711b621cc2b3817f036a172406f81ae836b041c0bf908904f20154459888714ce06d4347908e836b006c02a92390d2a0fcc96181b482ff09e4083801b00aa07ec5eb888314ce29b45388d99140629047b28c8712460cc45ec830917562f6c00c90c926363d54689817e8acf21cc083801b00aa22cc26580230d1e01c4198859717b105fe0ca83e502fd130e0388c0317ce1d8c19886f9098500462e887632192159c2cb8589002118164f986048c2b2da44538be68a37428c333861489c32dbc2e88c06859f161410c4107a1be21c416783fd10e621d45ee888314ca3454083888314ce366400d830986122f62167c87323c218a45ec89a7059d056600d88f309de056428484e10dd6146c84f462984fa006a0d7c5c9003606bc1ac4623881219f4530409986e6026226fcba118320fde198905886132e5413e94ec859f2cc47bc42178a1247620d7c217035d09ee5328d1514ce2904133c9fb0fe2199c1fb4107a1c62eaa00dc871003502c6af387a2805b19bc16786cc803721cc00d82bc80531c041338a0a803721d400d802d00aa07ec43980b1211200a41618bbf156a2f5c5ed8309067e18a45338107175502c6014801b10e60b0c124870f005a2efc43a805517b2188c5be86f917564a6c31480188053137c43a801b005a01540fd8873156a2f5c5df8bd904f60cc444280b114da29bc5d58f65144a18a40148bdc89bf21d40168055116621cc347827b97b21be40a1c331214d006e07981430b92137c01688d90c6218b434a938919be006c13d8e4d269518b626f81430c6221d42e4802d00aa22cc439868f06b218b42be863f028e32ca31fc02d0d325662318c5c910ea00b402a88d9116621cc21594270c5b1a3c31645ef899a282a0a1c4df005a23640a186952712337c00d85ef04f6108c9a581a51aa117be016814327120fcc46c8cdf0d2a137c43a80550c5229a413c8559036a221a0a1c4df211221d4016805511b222cc439868f0bde10ac7728a0b14ce050c44387552886013c2f9857d1f8213a40a380bf012e108a2f7d08904f217ba316cbdb2cb22f7226fc62d10ea00b438f8ee50b9200b446c80df10e600b4459868f0c3e137c10a462d805a1c7c43a8ee5116621cc31687290d1d18b64398bd9005a187c44584df16f918a646b8528885f19ac217428197b62df45ee9523050235f2184c2791106299c6cc892314da321c7b28a4114062f5c5ec8bdb00322f74a1a8df70502418c18486b88c471c3c5ec8b7d245229946308add01d235d230fcbd921162f72293cbd716fa31b45ed87610a4d18765eb88eb177d186e3b08b828c331d845be461797262e6c5808d2285c7064c1a7402d90e221cc15e8873005a2f8a104c083141504be37c87b7025d00be5328d150a1e114c4fb88b70ffa29bc512884e805b21cc5df802f005a21cc5df412f84121c5a016c02d05c604bc4398bd90c23348c5458db9221e48a44428b6316fa1c3c16142e390e62efc171802f90e62f645ed8c6d005d0b8e4398bbf0c2200b430c82e310e64a7c30b46198c2200b433382e310e622d443a861714ca31843be96c48c2f443c3898b628c2b2994630877d2151184601686730c1b21cc5e943b18eb23354acd8a8b093a36e41d88e8e805f1d641f0402d825e444a015c02f005600b49ac8aa88237046c5544605948236643028e6a8c131c3c5b54605a5ba1fc2301cbe911564c522fdcb97148e4c522dac4f50b39135e5ec8bab17a62df43b390d2826317ec2778d9d115a0544a6784d70a8904be079887317c621c4439812f177e0ffc19f956714c904be171812f10e604c2291c7770e4504c62918bbf07fe04c2291c885110617243aa8a4c8263299468a85b4825f21c44398be310e604bc19f852309de299468a82e30afa23bc09886672d81148e5328d152d820e4633e8bd282631bac378960b0a8904be439887505c604bc3238ee50262148c1c884dd1cae165637c8bd889bb13745f445238eee15f447784ef0976165400b852d2bc61bc424dd5fb0a8904c609782e30eee21d42be88ef10e6126c4428a650722345427785231d9a1f8c3338fb110aa00543e8813089371ddc2be88ef0b920d64301804f0406263c27584ab10aa1f4424d439194ce29944dd8d1507223b32097c2e30eee21cc5df857d11de12ec2ca8017025e51dc3f1860511de17241ac81cf1eba1bd445789c0825f0b8c2be88ef0eee165425d801710e62efc09787e30c06181694f88848c071ddc2be85c906b2013c10181cf09d612ac51686f4825f0b8c477859510aa3e04456903d025d17ee27785c382ae14b42a243919a2a0e442de40a3809e028a2c8c5dd0ee200ea171c87105c5138628485be85e709e417983fc887710ec779843889af147400b4459896253e401f91d8871f199c8ec42e390e62f8c43982bd10e6478415087e705c50bce25885dd23b2326c3bf8697007e28842e194f92c6e0bcc54f83a886531adc22c42e387c22efa0acc50902b10a464fd8f790fce4da40cf832884372f1c60b85911821050e4d78a6720ea3a3c270410787ea)))) (q (q (ReplayFast.packedGroup 6 0xad415585b10e35063662c87a305560daa003c00f1742010c5d38b9d15522e94073824f172603349fd826115162a245478edd1ade280c520892524e2014c92189951342226c0078ba50c6a2aa4319813b024633145cd8251191e001c3f182f10ffe1164341843b172e17040c68581067a0cec18d40078f461e8492c84f5000e4a82130cb93174e16f477b8d22849f003c0218779174a039c9fd804716ba093c44d8a7d1b7222147c885c909022e5c4468c9b144204066748101131d093e007862b049e094e3cd855d111908c64418a6518c234545338d9902560dac4c18339081242c49538397047d010e0078ba7173a2aa45d28b770ece48a45338a6d14ca35bc7b28d1500861ef47988265113a05d411892711f52348c35d84608463003c5d28f3116ee48a45338d6f0f7a22740ba8aa9174e09945328d1526f636643b380d90d6e18dc95d8ff30012071c1b589dd1b3d03663de86f90499010e0078b9d16ee48a45328c6114ce35bc6cc8767174e2aa45d280d904a62e4c11884310db222749218c8f00860932129c00f01b22e745bb922914ce35bc6cc876715522e9421693fb0db222740ba826100122e6c31b825284c3003c5d28b9d2452299c6b7889d0ece1b646cc8aa904c103665d08b9d16ee48a45328d15174e09dc2de871301b109de0078ba1173a2ddc3b38ba501ce4fec36c862b0402093a130c6b704c1099679887bd1876299c6b7889d02ea299468a8763084a0ba400e863304ca0dac0918d6504ba06a2132cc3b14da3d945338d990ec60c1c8b7883684c718043d34043801e2e944418a671ade49c4b368aa90db218e4091812b14ca34542528a411b32383c06d836305e210040214261991e0932129c12f06d509360ba84c70e2d08063bb85e9164a57bc028898f09a63ffc18f8016837b15f491041b587ae3b420d9c33125d64dec02c41b1878a0834928405983a606c402c9208835f041453341ab924e0a8a023c153008d065614782c2818f003c063417f869236a445141598dc6054e1938373051505461e2820d0d5904f674d8e8d19aa0b8412641078b0616140834131878e591c0b99216820f019409189e103f212242fc41059ade006a07dc6f71422102a07bc00f02960b4c69d837907de0bba079c8e3100e1ddc2f9857d021e217442a8ae5058e101a073c00f05a901ae1e881068037003c5e385fd182900660ab854f24b6158a007c87110ea21cc03582bd001e2df40738bd9003203cc7448a670ece04c40c284ef003623cc00786f9172a4a241998f0c81e713bc00d85c902b22c941ac40e7801e2f645be80e701e60cc43b3801900361be45f18ab5035e054c265868f17a634345ed85ef10ce08e40ca8d59135e28d4792873d0ff603da079c055174d039e0078b7d17b2006c00c88f301ce0764079838507a637945ca80fb1e060cc41058767003610b444b86f9156a11d452b87b513460f2a07dc01b03b223cc2f08265007e15d4245825281e73b9400c80e71756432c5ed80f30b92006c0ec88f3164a15f43bb85991fa2118c89b40f391161c4c78140e79166006c00c88f3001e0bb407983d32b624cf41988ab50afa039c2e48359094200fc00b825318a632c2073c01b07a623cc44580e71e0604f4250854881e73b9400780511166006437c8bab16622d8c865898117b62f4c2be87770e6d039e7448a671406347c6cc86f90ece006c1e98385085a225c10587170f561ed445883cb0c5616d407340df8cba0a6a00cc875003102260258248803321cc15e887110e6003c04481fb003201c406f4019803202240fd810517c60924389800f0b362f645be95e917b5036e33b87fd2185022600c800f0036036c0388f0301e6054c77281510366022440383f3083a03ec2ab87490eaa221c5338a65141631841ce4151a886422462040f381b601c407940db8032036c1478105803206bc079c00f01bf00244428a671a3e046c007801b085a225c5ca8bd916fa1654198928906fa4a6a06dc019035e2f8c007852680af161c2c48219040204e421781bc801f21c406f801b001e041443a860d01be05fc00d80db02a63b94439810500ae01c42c0832711e21e446e68dfb1a562f640799331036643e400b40f3a112282c5338e8f17b5036e082805700e2037c079817f0b02006c4788c17181a2e9c2bf83310df225d44ff81512131015e06f80f302fe1604082801b02960fc41eb815310e60b0c06d82cb00ad05fe07981fb21bd03ce06f801b001e03ca098c01b07a604c420740f381e6006c439810504fa06145e9807117ae19cc851406b80d60af2082c87110e6037c00d88f1020a05461658410820b037c0d78be301be06bc0d5817f020a36743e9801b11e209240da838102a2061415e826117b631b459887592186199c1d84261981e547c70a855482a3006c0a895b904ed041600d83270f2223c46e68d2b013a3a2c4588cb105f204120dac0df02fe09240d581af057a2f5c5ec8bdb18da1d6483041af807a006a0d5c0df0ef2006c19388f10962373469581ab131e2174a7c8efc8357380c87c8cf882ff037c007801a820f105423340df81e601ae43a801990e20062011d05d180900668f0801b020e006426580df00aa22cc01188730d1e0cc466440398bd213aa011c1070032006c26588db2472070434a8cdf036a4b0c9a585c90909) (ReplayFast.packedGroup 6 0x300c089862f0cda3b2c30441639822039c080800f182a55bc5e38be90b0219f40d78883001e305456282510e5a1dac51e897916220ffc1b88f3903da09ba056c043005e30443bc8c1701ce02b40c18113801e300c3368c15158a2fa40388285110902b607380ad02022fa2084c00f182a299c5328d6f1a2a31842d2889b08b60bac0c986332c4e1a0488c40ad808e22345b587e31d6d00be0078043000e039c0178c2b184a10c437c8331022602b45e8857714fa25cc2c081088227003c6158c0d026a35c450f40ad800e0cc437c80e7015a04260808bf2815b003c615843101ce1604129862b276900be07381f1110622143aa8231001e058c0f88883005e001c07380ad17960424784955f05e6199c9e48bb682132f2c1df8bed0b0219f4a168f390e162a9a056c04301ce040435b816303e222142e488830eaa00bc0218251000e039c08483bf04b2018662a8a7d12ba41b41278c5514ee345412e83bf14fa41b40c38a83124a275c53f893b0df206344b48999037e0b5c03084f1039232a43d381130ffe1ff405692e1061e017412b4259886200ba0b1c1f111061d54442802f0086039c0b18231830601c2109c70f09c1058e44285c911061d540b1808f149a16e2047c0e706e6023a0b1c0e70862058c53b8d1511f60c9c44686e304a61f8c4c78067117207447d041f1805e010c0038a6714ca35bc0f882310426034a118cbcb077e55c2109c0e7020235bc3bc923d0b4a26e468a843118aa226c5588bc1021218cc2c09315154615cc1af41f1805e001c5338d6f008607c410986c9180d084e0f880e70cba0c9c3bc8a65137234542d680710b1a22d410380470c29081e5378a2514ca34545338d6f143e18bc3d583e683e3299c6b7923d0b4a29946308d15148207c4566833105d6064c10384590fc61124654420794ce4a8c5f641f181ce10c40b1c89b016b18ac129403980560f72017c00f0086001c0738c23016a2f3c01788850072123c38984ac8073003c2e4877902022fc433e85cf16e6013c10980390aa2125407484b700f100be0078bcf184629940b18bf10e26040478489bf095a302c333802e82c7003c68a8a5f154502d60078c230086039c05a8885008e2dcc25685cf02c502d60078c230086039c5328d15137202d4007888d02021f8c98a8bf08357094c611416397e204063bc85e90afa28ac64d810108b102d60078c0b01ce011c5b984db0cba2fc2021c00f000e039c0218c151822305c5c280b3016a55bc825816300e21c4c2204163801e30545e38c5514fa36e453b8d1504ba2a0c49289d720da412c2e48d6f0d6e06ac2c0867d1f2207c40b1863309e22b1a0f8c05f040e0c1479b834d087a0cdc0e4942101a106ae2b68be882c7003c4418bc7182a2b142c0867d035618d4232860f04b2058c21e41ab958a03660c68122816b003c6088c15016a1d5406c81ab180503660078c1511f60804066862b0caa019c44d832514ee3ffc68a87e3131e4c547018ce917d102d60078c11182a1b64315862f0402300a059c00f08623052021c007008611140078c2b23962e3a021c00701ce010c05980b50eaa0ff43b38aa503e21adc2f480d916f60efc62a904b14fa29dc541895d20da34544eb892504ba08c44b48999049e0b5c0df80610392044c0bc424f854a083475f8655249a032459e871a846306345bd41bf9332283409182d70c6a06fc0b185d30b0219f4307418d84ba06320f8cb830357287c2e68a7d0fc605966dc8885223a01c206cc8fb04020334315865500ce226c1928a771ffe34543f1898f262a380c6748b7e816b220c36c8a670c5e366499083dc8167003c0d580438862003c06c800715aa113c5c689bd179e220c0f88a6714ca29bc1c28d991a3e280c68a8a2504ba02cc3db82310086070c02c866d05521b3a059c0610a2e1464286871926b2218437e86fb1492184c4b280b303f9010e007888314ca345412e8a71124a299c5018d1f1b322b540218231077a4c7476483470e3202d40b2816b10ca0cd42ce84390c1e11c4200868109c508c6007825d15aa048c0c6c2f11ac6114a021c00f15aa016402140d9800e039c0c68431001e220c5338d991a3e00ac21689bd06620364004837c831b003c218844e81b3003c61187ab019b23ec3bb82010afa44dc32a40398eee15f401c405982e605d41a6404388ba18f2003c00f0e5a2e945548b9d174e010c1288007103e0164216848c80b3033479887bd1876299c6b7889d02ea299468a937b14da3d946cc876301b218dc7f9823100b20ad44ed8fe4819b3cc43de8c3b14ce35bc44e817514ca34549bd8a6d1eca1d8c31980cd025608c412e8058819b30ec5338d990ec63112003c043174e2e740738ba1000e063406693fb049e2e6c1328a8b1b72443c4428b5d0e1e0cb2132cb931a463bdc30b424f801e1de45d286b70982085c2be85e9172e28ac1308b5d1f22299c1278f3284c317a42be8779009e084c10184eb092a01e420684b71eb22b7a127c00f17262aa45d28a6714ca42746b78d1524e2490c69188b9046a2e4433387e30a0a01dc00a909f0bbd06360078ba1174a011c5ae93fb031a226c53e8db9110a3e442408217172d06360078ba1008e10b45d280e70c56094c5cd84810c6e18e4442904b14ce29946cc8a411a2a3fcc5ce8aa9191e063417889d90246)) (q (ReplayFast.packedGroup 6 0x5427680a914ce35bc52087a10f4a1c1c565805c8153002440f81ab04350246007881f2abe1d8c61d8a671b32283c1ee407b80f600241c988830ade039a03dc0470076002400386b7001e0e4c4418a671ade2b2c6cc881f2abe55c41398a0f078e158423085151dde383c28f4047801e00ec0048c151876299c5328d99148234540078c15103e114424f87f113f63de416e853d2afa067c110403b8012001c01d807b008e27d460140478ec63cc461d80430c5e18d45338a6d14ca2b046b78f651a2a3184565812b0365010e3e186330db100ee004800700f600ec35b8047178e207c28f837a8077039c00380090d6e01ec0238043011e2dac3bf85e9103e147c75b803b17d1011e3b1804680f7003c0738009182a30ec5328d1500f5021615f8a0a80f7003c4fd91290cce476a021c6b70012001c1c98043008e220c007881f2abe0422023c88314ce35bc56585a514da3d946cc8425295e1ef479893210c66057c095813b134227e44ee85691fca482441b820b0619010e0078c1500120e4c4418a671b32001c017d1f9171900260078009005e303456c8c17184a30ac00380e70086094432e813508622fcc1aa8a6714ca29bc957904b0df20cc46b78c611b420efc1e283c70ff2282c70f8bd10b0a18dc023807b0246041c5ba8f3f138a07e40b1914508260b8416e81f48087003c004802f181a2b6460b8c2b000e2e3c222820b2452299c6cc8d6f247a4084974813b13ba10c47f2402f801e039c01784c100123094615821717e6010c1308253016610c45ba961d1bc1010e00780e7005e13040048c17184a30ac0038b8f040202a45e84009805e001c07380090086021460880910cba300c5f481af147102460078c152ade039c05980da810b010c004802f000e024408b800f18462f2c1df955f010a084c8254117805e085c0078bed1846001c0048bcb077e557cab8904b14fa29dc76e8d152262169c27c409180860024017800701ce024408b865d010b01c44428a671ade48f45378a2514ca26e46cc843104e6412c62a83c715622f045e280852cda1be4707871b02c6048a08bc1170167039c26085c3131e1de413085e90afa02cc28e8017048a0c7442c814f1c225ae208bc0e72c3a036e13085e90afa191c059866708623ce2059c4c109361bb2048c00901ce0244007865d0a99024601780090086039c00782610cba2dcc5f885cf110a2994630800f14be5752031c00f179e2b545dd95af06660eb41368f5b2306368c0cc967d071210e416c843513320c3c02f8063185a44b40484043801e0024003872d00862b1460a8bc70166315453e8a8320da2494056c3ff00d9010e0078009000e010c6118b89179602a6218892a80870024073802f000e1cb40548043086219740564043805e002406d80a90086039a06dc00f001200bc2a680a9842e1adc00380a90862036c3b38b7b16fe0efc82583ff09ca3e9206dc8830db2299c6cc8d6f2642315491e889d16f64ba42b040a9801e2fc40078bcf089e220c5328d1518c2001c533892714be0cc469195e51cb50026017800701ce00240548c110cba003c608810d180630545628be900e222146dc817c81530024017800701b607b40e48c07022e02a4109888481532b345338a651ade3454630923d2cda408409580a8822f301c566842d028201c45f688851d82299c5328a6f1b7235bc68a89b9144a3f7491e966d1176143c0918dab022e06a42a190048393039c32e80db00e222145338d6f247a0724b368071110a299c6b78431113a0f1c08d812b14ca318468a80a99fe60bac05441c981b601c44428a671ade002c218889d113648f45328c611a2a29046cc811b17ce15840c9850b0a2a0cc402381c916d107b60078007005e002406d80e718461974007877900e2540c4428a651a2a31844dc88b70fc6011c0078bf116e60c54646900481b7085c0868acd01b61adc5f681ab14ce29946cc8d6f1482002c68a8c61247a10c444d889d0662064c2b0850b0a2a023c5b781c998fa1be4654871b0f4e1ff40dfc20500b906ae04785b8821b039c260825281b7003c07384c10355002600780e7005e001c0048c1518222e140df84310cba003c6018c15158a2fa4a7d80711d8222148258a6714ca29bc1e283c71ade347c68a89b9144a226c28786370392048c0b383d50b0a25447d380d106a6243c2a1810d0b6d02de0078c151106299c6b7889d078a299468a8a410db218e431b8ac501b602dc08f829d2c4d07264dc8d151c263634b1341bf89820802004c00f000e00241fe8c2323962e22004c009030f197407340438eee060a004c043005e001c3968009086202b6038888514ce35bc44e889b02ea48f45378a2514ca26e468a8d99015a1d9c5528b7f17060214b3681231fd2058c38d88610df64d120b1c2050e1a044e1a283d5141502b6038888514ce35bc44e889b02ea48f468f8d99005602b45bf820b25d218ec7f240ad910a299c6b7889d113605d491e8a6f144a29944dc8c611a2a366404285b321da1c5410283451706218437d966d1c260c02042c1750a2a158409d867313ba46640424009801e010c038888514ce347c0048007137a02b437c82a2815b003c56a842d0f6a0cc41e5404381ce00bc2608201001e1adc00383fd18462b341a5402f801e001c021802f182a305c0568bc702c6) (q (ReplayFast.packedGroup 6 0xac073800700aa0e6c0078b8d11c601746cc8a550f5612d202ec00f0d6e3074564805d04f20d2a02ec00f183a1adc471843100c22f241df8c5500ba412c53e85c91b72220c3aa857d1b622b9433886f3064637ec00b81cf0346353415b406183c2003c60e8431211207eca218b87007a2fac2c084748057003c00380850056405435b82791106299c6cc892307b900ae00780850056001c03d80610eb2220c5338d991ade248c0618107974e15dc5e840db8eb2220c2f68a6681871d644418a67103e094435b80c301a71d644418a651a2a29b46438d2114ce3bac37b8d991ade02cc5388925019a176c201909d025a10ea066c7590dee284469080fb010e0f0c4d096752c8d030e1ee8b9280c301ec042802b000e039c5cf8c1f1792030c4e88a67110a17242be80610982034c28480cc81a713042be85c917920adc0a3851d019b1bb4ae481b729050186003807b010a307c0618a6717922e7c442881f0056094407385c9077e1adc21880608187001c5cf8e39179102ce3e4889d056a1c5a054c7591106299468a8a6d190e299c05483b9096502a66b791c50eb21bdc508840b08122b6a052c8fb0a4a15e4a274025801e039c2f4857d111a1b8c0ac80250b3e15649369155097101ee0428431000e422435b807b0eb21b644418a6714da29946cc8d6f190e34544918cbd216e227415a856102ea02cc3ac819b01f501ee05288fb01ce02440038c1f173e2b2407380a50baa00ac19388fb010a01ec4d78a671512220c3aa8fff02b21f8c5b688b70cce1a0c99d86710c560a9470f8a7d14fe41b449d8331254e32a4785844880f7422447d86b71ade29041ee82730eaa18ac7ff88f50fc6207465482d10c0201ea052c0850862001c84486b7014a1d6436c888314ce29946cc8d6f1a2a248c65e90b7113a0ad42b080a901670f745d340a98eb20f742fd40a580560c9c042800715922e7c60f8beb0166299c53280a91a2a19f428780a48167001c4428159056d02a621886b71ade29041ee923d04e622743aa85611ffe142cb5440a5a112160403d8a671512220c98a8755153101ee2188d6f1482002c7488a0b247a09cc2d283370c6601ea048c4c10a124cea042c00f000e307437b875918562e9435b888314da29946438d151a42003c60e8c2b1106299468a8a6d190e28445338ad522e60e5486188b9033e071c052834f0662418c042402f9106299468a812902460f0c259402b8056001c35b805d005d01f615f899c80f7048c09c89910b25017621890892886038494d8a67154a0f72017c431000e510c5d38b9f16ee46f444194c52186030c5338a65046e08cc6cc8d6f14823454a1a8ad7113a32a445c838707bd00ae0078007171a510c0708a6d190e003c60e86f7185645cc721401196fe2eb457689a908bd00262f487770afa08040668655059a0b1c42e898f03a201f2003c00f000e07ec0048c150022300c317843104e61b6453e8db9110a443c03884410c121c4c1c983828023003c0048c15000e01540fd80e7162210c40088c11005e00ac4d78a67110622143aa85c925262fa42dc81ab0b02013c5e3956f003639745868a7d14fe0324836897312760d1c383805d1f0238dc3a584ab095e0914332801680bb09440fd872d0fc620444098017039e0a5c07483652462011e16d823f0f4a261c2798086805f0e4c4418a67005735bc265801a8023003c60a842b17664abc079929309250026003805503f600243b18c3b14ce36646b78d1f0056004400e83dc8023003c00487631876299c6cc8d1f0056001c02a8047181600bc0078251187629bc5128a6d1eca299c6cc8763103e07ecaaf892708a21c5c769820510ca16040088bf10e1e2dca017c00f001230ec5338d99005e001a023c0091876001c02a80e7001e07ec4938ed30b024a4c5f84039801e557a017c02f00a9002600381fb0012011c01c805d180e10c450f8a7d1b722214270870f00e1017600380e7100e017453e8db9110a211403840398012001c02a81fb01ce00e4218929317da160437c84cb088d00e600780e7000e002401c8755008e201c21588e3086201ec53e8db9110a17240f0857d01e606f415c885d06461f8203dc89d03c2587201cc6b70071011e0048007008e01ec1fe880700ba059453e407b808e002400380551106299c6cc8d6f00ba570c5c4405d83f610c40698a1f037657e2023c007008e0ff42658214808f1adc0048007007301544418a671b32347c01c4009801e001c02a81fb01ce308c40389270012011c4228bf1091e16040a14047801e249c0fd842b1776011c2c0968714ca22142e780f316e5011e00788e3007707045f84009801e001c6118055171a26f4227800900762eec0dd8bcf077a3f4a01dc3b31a210026007844f00aa249c4de8b8d2452299c6cc871905461edc3da8ad503f604ec4ee833121921222003c007001200ec60b800f185630ec5338ad90ec6207c15786b707b900ee004800701ce00ec023807b00ba207c0488c030a3e3b045f4877f03050246007881f2abe1d8c7988c3b012218dc5338a650c7236646b78d15141e2b2c95d80650c09017635b807b008e00ec004881f000e024410b805d15162a246dc8d6f0356006a02ec00f01ce001c004803b008e01ec35b8091103e147c10b8be92abe13044fd8f790d0a199c343825f070a) (ReplayFast.packedGroup 6 0xec605800f0eb2220c5338d99184605744918a6d1eca290450186f72abe11446fb86bf253100ee3ac80071106299c6cc89230006015401d81fa80af003c001881f0dee1d6402a81fb0022001c4418a6714da29c46cc8d1f190e2494491803b18163b4c7aa886500b22f3c02b83bd038606b41a3843d0416081403e830e80af07ec3ac88830dee3b4c2c0886514ce36647aa8a71124a29b46438a411406347c532881f00ae05243da813b057e081411d90630f2e250202bc759075a39040d6820500ae0afc1f287b502750166007800303f601543ac888314ce001c6cc892300761bdc7698581007a2fc201dcd6f0862287c1ee4003801e00440038003055e09e4870888314ce29946b78a411a2a00ec60e8c191e62007431582668077003c0088003055e001c13c888314ca34545368c871a421bdc5088a67202a438401d94ef21860cbc33c817b13d20cc4b27403b801e0abc13c888314ca34545368c8714ce36644918d6f21c248f481080fb04f2220c5328d150cf242d2001c00f0022001c001803b183a30145cf8c1f17920efc02c8a892b924c9c6914059801e30746b785fc8077003c0018011000e1d644418a671b3235bc4918107001e1d644418a651a2a29b46438a671ade366437b803b174a2e6c5c980b3094a0e9407d403b801e1d644418a651a2a207c02c8c0b179e017c02e803a80bf1d644418a651a2a29b46438d210dee284425281a91332071c538892514ce347c6cc805f077a070c16b820b22820d1c041846f1d3501763ac888314ca34545368c871a421bdc50884a503a62534538892514ce347c6cc805d07760834a1f8ebf15360cdc8dc8f1a80bb1d644418a651a2a29b46438d210dee284425281d314ce366409590b70a2616843ac888314ca34545368c870dee28446308a67211e21941ff88b9012a396a02cc81f00ba1d644418a671a3e35bc81083c7178a591c069820b00b101763ac888314ce35bc37b8d990166299468a8a6d190e36e407d805d178a100c159405d8eb2220c5338d6f0dee36640598a651a2a29b464380c280070044003805d0006018403d80db18190376102811281b71d644418a671b32248c19886f70eb2220c5338a0b1b3235bc059902101ae04ec4ee92ed1df5035e3e386370db101ee3ac888314ce1bdc6cc8d6f0166001c4918a651a2a29b4643807b2042030e69980fa80f71d641a5406180222e6c0018759000e220c5338d99124635bc02e80610c7209ca030cb9b174e1d6437b888314ce36646b780b314ca34545368c8701f619e452390c28007017440f8011000e039c5cf8c1f00c2000c5338405110603841b98755064e50341c581cd01ba48dc0fb80d6800701ec0038011173e2b246028d6f1a3e59b4810923d0276253c061875528860c9c0018a8b1b72101488792372d1a04fa001c00700222e7c602807b0186510c193875510ca000c16884a7254e318c2024003800e004440f8b9f00c216846b7923d15923014b36902102ce01ec68f813b01861d54a2183270006162c00581231c2e2644520829510c21ecc3d3847d02a9000e33682bf0006443c2e88206818735bc91e8d9910c21ecc77a835b26bd01ee07380070022207c5cf806100f61d54a2183270bae17d45338405010b0dcc093838b009e129c120813680f717dc441406195923014a7e807117d622145338a6514de36e46cc8d6f1a3e34545128fdd2cda48f4287813b02462774030886110ca160c1ea820500060d1c1a9848921f6226438d406193723454709872080bb003c0088007174a307461587590dee220c5338a6d14ca366468f8a41190e34546308a111a4201742d0806110ca50fc03d8385010a4bac0b6817b010e162c4f98995052a003c6159173072a11e472c4085801e1d644418a651a2a419c605407b801e30743ac888314ca3454ae78cd480c3003c60e875911060fdc533405d801e30ac3ac888314ca3454605803b9b262fc2015caf518f1004600380e70d6e00ac0fd805500ba1d64008803b1106299c6cc8d6f1a3e248c03d85a5050e48f45e58c550f8e04ec06d8bed0baa09d42f1806080f7003c07380070056015402e87590022220c5368c8700f61a542ea85bf093a511203dc00f0eb2220c37b81fb17e21604769403b8022039c003802b00aa01743ac86b711ce00ec03d869525a637bc3ac8d990016248c0428bb680f700ac073800700aa01743ac8def007600ac00880e7000e015402e875903f61adc6cc8923010a2fb42c0807a810b1d64143407b801e1d646cc86f72abe1c5c02a8d6f14160d14ab8406189be1ef46b0403b8056239c00880e7000e015402e83310076070400788e70dee07ec5f885811416299c74785cf08aa2dca01dc00f00aa239c1988c2303f62e3401d91f28023039c003802b00aa01743ac88e30022018421880850a5201ea042c75900aa07ec6f786f70eb236646b78cbd1a62282c2c08e55178101eeb0e8b3480c300ac073800700aa017400788e303f6018401dc5810075018637b875919fe0152008c02b01ce001c02a806103c210c402e875900f628d45338e8f0b92004434a85bf093a36043f1856b29220e32008c08508560042042c42b00f6299c74785cf03f6160437b87591b7e1bdc19983b512e62afc53e8b5b1c46228a03dc6f703f6366452a803d0bce2dfa030c02b03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec7b2895d1a7637dc6ca86bf273d036e00182f500fa00440fd862f054e0a2469d881f028a0f5c1988273276a2a0c2c085890b0e2494162803d05de0ddc58683750416083410282bf03f226744a5856505ad02361ef8d90802303740018011058a0bd4153828900fa34ec0a283d7011a2a2c544895d1ade036c91e966d2042019409189e102c61c6c19887f909110236001807d05ea052c00883f1058a0a9c084814507ae0a2469d850f116e1ff40898a7d14fe2574836893b06623f6c4b9867b020e071c0bd80870b0616144a589f3132a07f410292e10e360d1c96e83c5078e1e9cb4692590119044e0a583f1116e01f417a82c5054e34ec7ed811e81bb000c00882c507e2052c17a82a7051201f469d83d701ba29f453b895d1a2a4d7c28788b7040a1ff41988fdb14ae074c2c182ce81bb0a24153807d058a59c41eb8d3b01b659b4810812302262a2c544895d01ba4d7a089c07d051259b415396711a764084082c105024504260a580ab854e01fc03e40118006039c008809501561d540c140ab8006004415380e705120bd404a807d05ca052c1eb80ab01bf3bdc4fd40abace21ef45458a891d6a25741ad8e0e8023000c0738289002202ac06f410785e2335c0d441059fe6047c45b88b90cee14fa055c14b05ea0a9c03e872d0dee051400981050b9a0e140838a7d14fe29dc4ae893b1a2a5b6465480ab1b22335426286790e3608340df4107870a168403e8d3b247a59b4810815f00ca04ac4ca89e908d22a2c5448ed914825b646549259150a14ec23b84a2820b0a9c03e817700e7002c4d784570e6242c2008c003051200440c3829a801f003c03940f5801e328205cc00f017102be00780ae80df003c03740db801e0faa061c00f055d03060078a5e816f003c90e40a1801e0dfa04ec00f22e50256007835c8123003cae74085801e49b2041c00f05bd01f600782d280f7003c5e74061801e2f8202fc00f183901660078c2a80af003c5f84029801e1f8200dc00f18290046007814b05ea0a9c1698d3b0e5a1bdc0a280132ce2115c0088a7d14fe29dc4ae8ed91276345477a871719525b646908421116d00462e696710dee59b470f90210c56057c09589950022199c33b8679002a074c27681e319520b845a28a42802336447628a8924b25542001c00f000e000c5628c15173a303c0088c1104f230f45338a6d14e235bc68f8c87124a2b2c00d81fb0086169409d8167025625bc02b86b700b22f1cab78c5504d6017c5f485812ad6020c91d8347005211ec917830b0322196a02fc00f000e000c6078c150022304461e8a71124a2e745338d6f15962b1413c801b03f6010c2d2812b00b22f1c62a956f04d6015c5328c611a3e039c2ea8d4d0d2a16fc0748b11093a0d944858d97047211ea02cc00f003607ec0018c15173a001c6078011182230f4533800b1766106402b923917d216044738ac51ade2b2c13c80430b4a04ec53289b918c2039c588923b00520a6407a8b850e6a11540504057801e000c60a80111822001c00d81fb181e30f45338d6f0862016200dc00f000630540038c0f002230440028c168023003c0038003173a3054073801103f62c44844843100362f1cab78c55161a412c53e80c920da3b746dc8973068e220c2c081ff0eaa2fa402b8d4d085603a456e8bb280af003c0fd8b1121122e7460a8431178e315453e89730b022fa407386271b72038476e906d0b92303c60184410c5e1ba41c5831d04960e9c534901b04820ea41d081810145006e0078003182a0044218800721122c440fd80e700ae2fa42c0897314fa016400d800f03f630542188be90b0225cc53e80591416299c4728887092612d40ec85792c5609c43f04059801e305450f8c0280af00f4008401b83c2510a008c00f000e000c6078b9d182a039c60b801100ae016445590890862006c53f8a77127634543d086031b2213b426080c080b3003c0018c1500ae55bc5e380110d6e305c0038c0f173a2b142d088ab211210c400d8a7f14ee2a0c49d8d15124a1e849bb8d91071214f40e3834f09ea181c0418a5680af003c02b801111f6000c60a8c17000e303c5ce8ac501ce22ac844843100b2510c371805d151233546c883f30cce4cec33894c100ce553202ec4311ade29042d2827308b61e84319813b09ea180410440599106430c36c8a670bfe54a202bc01111f6000c60b8007181e039c260803b17d2015ca21815926762dac3338f7f1f21015e26088fb182e22ac0cb90c2807723ec0484011801e000c60a80112ade2e7460b8105001e2f1c6018c15151258b428340118006300c60b800700222fa4a8f8ec08023003c0018c03182a305c00380e700221d54a2183270076110444280570cda081a02bc003000e300c07380110eaa510c01d8441110a2e740078c17182a303c5328d150156299c6b7902114822b144558273086222dc45c844308b619e40e296268077175c19380848023000c60b8007181e220c5328d1520ce000c0038b9d001e305460b88ab0862430c33c80b68007003c00380e70022000c0fd8055007630746028ac90c5e3cc460c908904e610c453e8a830b764a6c045906d1b7224945b6888500e21ba44078331276a16242c3805717920efc956919f1216089c0b5820502b5015e4728153013900ee007800300aa07ec008800700ae) (ReplayFast.packedGroup 6 0x29e1ac8885014e299a067c10b0eda1adc2be887701972eac00589d115122efc1fc967d08723d6c3ff8da305fa04543f18f892af5031e046821700c5028610b8009004a028401280aa80c7009403182bc80d70cc4a664063804a2f8c0128b95004a02340048063018e2f6c03086b7103e2ad45df8bd3019622145a785c906b22df42be878300d6080c027851d0ab20f8c206848300f1032e1df8a6714da29945388d6f1a3e321c68a892518aa386c22d8acf26ee35a428c8087046a26840b9816f06920b5c19a83370ec204f2063c02517b60094030808d004a018c5df8c6d077e14242be85dd07fe032c7ca406b8afa0482031c02517b600940318009011a00d408e878500d6513c28187db0ab5018e0128be3004a018c15e40bd910a02f4533406380c6009404680090afa1e0c0638061172a58740048bab001627445338a89110a17241ac8bbf07f2460c7ad84370cce1f8c17e840d28e5031e0308009014202f60538b94814323ec2be8a67151222141ac962b164a199c2818563116e1f6c3f191ae80c7207c05e80c72242018c12880a0818f02342ee857d017a1424b0e80c7173e2e4c5c883f9237a5944065ca970c5631ca063c0bd011a168435b818500162a246e9800b151226bc19986471b464a9c17140bd811a002447d8509193202f428187da8183002c69640bd91f6142464c8537064a158a035c327023a23eca2784d10fb6075c2a5806a811b023405dc025057902e6175819305e2487c0d440b58a5e048c319889a811b02340128bd6811b0234052c02500c1027e164809e811b02940128be3172a0654442811b0119029601280a50579028606080a0814b00945f18025014a02be5ed8035806a2df2052c025057a00945f1802517ae00940528bbf172a018455a8bdb077e0ffc2b8860b017a1cc4b2340ab80c2029e0058baa814b009413e8025172a2eac030800b17b6299c0398882811b299c5328d6f1a2a0232049ca671ade02ec50f408da042116c2218104806b1d8496b402590ee002600182a700fa00740738009011a00942158177001626bc215817705de2b740748d4d058a3a0c079829e804b000c03e808d06ee00240a283d7054e0cc400e88e303f60a2469d80e70536009418180930eaa15f42f48db115ca1bac37986710c560a94191885d1bf61f8c00b8035039e0a7a049c00300120074049842b02ed024e001807d011a0ddc1778009028a0f5c153833103f60a2400e80e7001626bcac983f501d2353416289810b020a7c0da9247045617ac53b848701923a942cf408d8006002400e808d09960a6a046c003001205141eb82a7003a238c1448025007707841814025866207ec03e820b157e1d6c88683b50b0205dc29482c480130094001801d054e01f4073800906ee34ec03e814b05de0de419882b3028a0f5c4b98c551f4a3ce46b785ab058a17542b64009803a000c153807d01ce0024218833101560f5c01d80b503b5002647d8008806b22840bf8a7d14fe032c067906d12760d1c0538ca8804b000c14d801302960a9c144807d1a760cc401282ef06f215c413787310e2222e46a28c54804b000c03e82a70296004c14d807302ee007407382890eb60c0c37b8d3b11f6223437187e3004a017454488b719aa199c1f9954f0ce1004e001814b014a004c0018289054e0bbc03e837705ca1ef4356820518ae29dc68a8a7f1eca054449d91890521004e052800300fa0ddc177814b003a1adc15382891a76004c396837901ee0cc42b88179056609bc4ae8edd040a024c0a283d70e2a0f741b889d108e600d2009c0030296029469d807d05120a9c1778377103e02bc001829b00fa0ddc177801d0d6e0a9c1448d3b028a004c06381510d5a0f7465380b9040a274451a8a89035a0232057c33300160fe44e88a891176095c45c826f071210d416c820b041a11b2055c10101cd00ee086801c804b00ec07384c10f364cec371802503ae147424a8079082a553a01dc03b01cd029621680030296007435b82a7051201f469d80e7015e0b140a2815107ba293c54480a505ca171489489fb0d0a20c426086870fae06a44cc831323f228a46518266814b000c1538d3b003a1adc144807d07ba2a244d7814502a20f5c06d867d0b022a8c98a850f0fc6004c3fe80ab02ee0294181820b2b861ab48868a29078e0cd419b89d702720b9a06dc01d11f6207c0738003054e34ec35b828900fa0f7454489af131605140a883d7085a130406d80df02ee170c4c780a50606082cae186ad145228bc6518a7f1c3e158428587a10f4e1ffc3fe84751fb6160c2c2831124160f62052c01d11f6000c15380e7014a0c9c3bc893d053e32ac0148fab289e0b041f992b70f39037e47d81970155036e14d81971b2102be001814b003a1adc153828900fa34ec07383dd151202bc17280df012902be0738003054e0074144807d028a05441eb88fb015e00240738101003902be1538d3b0d6e01f41ee8a89146a051414d803b002633547468a111d3634846c886830506071c4c983310812418c92c82bf0161007600881fb00060bd4153828900fa039c06d82e5003a29dc05783fd04f213dc06ec2c50b0206d2057c00300fa0a2415380db05ca0bd400881fb003a29dc07380dd053606d4057858109ee0b1206ec07d0f7a0bd40fd801d14fa06c453b89d714fe)) (q (ReplayFast.packedGroup 6 0xde001800923b900b60048bdc804b018400cc8770005003e5d98d3d176100366b791d1258a03ea004c0090a6600b400680090032003c011c80711c608542be8033021e37a2007c00f001a01540fd80251e06008c1ac88852a463b4a011c00d003210ac00c85f30afa0094007800d11c600b401181470d325432011c0ab14ce2f6c5a78b7c801f0294006801911c61a54016800f003f15f40248063034a50ba007c00d0032238c294802d2c3a1a5402a81fb00123b9401287831932378c315800f03aa0dd40ff803a803300b4006805503f6002400c8807092e151c117849d003e01c44428a651372008c02b94a92229008e038888514ca26e463081fb06620d841f988d30cce1b9c5f380371781007e004800d134a0066016800d00aa07ec00f8071110a299c0338019021606841988e330c5e2f9c2c0802280cf07ec02b805f0b02025a00cc071110a299c6b781fb034e16943dd87b9023602d40b3833112a2019c2c4802320ba00645f540678662432468f81f901a20b249c68a7a803f00241a0801f005a003402a81fb004a09240338bbe80d718bc5eb401f801a015400f806b00be47dc198876104722d3c5368a65190e3184030808d164101ae00f802d001a01540fd8025177e0efc5ed80b917ad007e00483410012007c01ac87717b5007e2d0802d001a015401286ff006a007c5df406797ae00de3178e32803f013c2f2800d00aa0cc40048785005a07ec1df8ab517ae18bc70d8a3306ea29f406481ff12e608b453480670fb600dc942803b0e5603fc092925b0922007c05140678b0e162406485e5021601d40b085012d1a01fc4a581f903ca0ab4b1b809a80771f6c5684035866207ecb0e81dd175626bc4e8960d177e2f5c81a862f01f228ca016c00d00aa002404f802d00fa0b141988035007610ac24b8177045e002c4d7806706ca03c414f403b83f61604198829b20ba26bc03b829f00d600ea03bc073053500d6162807d03f60fc401a88070376151c0bb849d0016281c3738877058500d60fd807d05ea18bc0a2833105361bfc0ed402d805a0034265803480cf1a6ca1b8066806b00b404f800d00aa07ec012803500ee2f6c1ac8f0306621c9c5be40778bb2019e0ec88e50afa17cc5928d7700ce17c4233407383b223942be85f3164a58ac6bb80670d322b941c6917c806b00b40f0800c805b0094030809f00e2003402a81fb005a06ec039402d801a07ec02a809f004a10b4459807717b600d41c28f0300e200b45c183310e4d00b630c802c806b01c401a8bab110e2f6c05d861a80ef00340fd805504fa01da016c88714de28945328c6114da321c5338d6f0dfe18bc13f83c902361694049812b16fe271c1988d13005a104c63d40bb876a02e631786192c8d027e01e800c811b0d9424e80e9022101fe254905480ef01c4039c885006b299c68f800b087e2ec45d680198cd20a12006c02517c600340128073006a0064030872d00121c2401fcf03172a2f4c5df8ab5007e0cc433e857106e20ffc8368d2303e642bc8ac400d80ee01fc1c2802500e6006404682bd06b23c0c5e98885023619f45338a65140634544dc8d8d1c262a8c2878ab31cfe003404f81d2811b00640398025006a023415e80610176221408d8a6714ca2e546b78d1518c2116c2d280b9016902ee0ec88fb0b924c8cb15862b0cce3c0c5ca8bd3066202ec54493150fc606f43d58621158d02ee6b78a030b52282a03fc02500e600645f1806107222e5403f8baa815702ac5ca40a1a62a31645d64073806a0234039869723b101ce5708008806b02ec03980350032002443b8b9510ee2f8c43b806110ee2f6c43b8bbf10ee3c0c55a817080e701cc03bcfe3001101ce0048877172a002443b803500e62f6c43b807700c1025e37f8ed280ef21dc5df8b63077e0ffc65b8e3a80e700240468019006a042c43b85a10d6e2f6c0308073110a2efc55a85d302e215c450685890b0e08ec0fc40739b7200fe5df8ab508d500d60048fe3001200fc43b8bdb10ee09f401a40638d2e333201fc0bb001221dc5f180090682002443b803f0c562e5403183b52c8e002443b807317b500fe0048877172a01dc01f808d001221dc5f1809706b202f403040978216002443b87830afa1adc1a0961d019501de01f808d001221dc00c8b2500ee2e9c5cb8a471d6e2d7203bcbe306b23c0c03b83330182017c02b809d0c4501de5af8bad2b1a3ada01fc00910ee2e54004887717c600241a0808d001200fc03188772c3a002c5338a89110601dc3339183177d01de01f85dd0afa1bb40db800b13a2191c21c80731791018e6f38008807f17742be88fb26461bac0eb803f0fb60c7c29b401981760024031808d0142036c00c81570a5a025c004857d0b86139c28185630fb6107c03b805101ca13fa03bc76d043e2584395401981b6263c00c876d0afa01dc2b180ed06320c8cb6184bb04d101de2be807700a203940634077819e50f428e84fd048601da06dc0db039e055c29680970afa17cc25e86ed09ce13fc20f40db8afa17cc25e80c78976031a067cf59002d006606784170031033e47d876d131e033c0eb80da819f23ec3b6898f019e036e3ed885510ae15ec6fe40cf91f6140c1e8854b0a81031e3b68269085102860048fe30012319c0048341018e023403180a100125874067800910ee) (q (ReplayFast.packedGroup 6 0x2f6c00e8019001216843ac888314ce29b45328d991ade321c68a8c6112464714012800d005900263238bb5155a2ea43ac800911063ddc1b38a6714da299484e8c871a2a067407d4019802600645ec403180962daa016c40906723454630802d1c1100660098be3002600645ed402da54e368c01840198032061435b87591106299c6cc89231dd600b200cc003002602244428a651a2a00646078c170fee530200cc01317c6004c5ed888514ca318468a8a6d190e299c6b78d990026168437b8759086656a40598a11175600640068a5b067200c6975834e805b02a421887591106299c6cc86f71ade02cc36c85611139009e04e8f5a804b488c19c90b100d21c04075401d80be016400d80911bad00660548c050cda00c2009c87b0005002e0b48fde801303d45da8aad177a2ecc40f80d2800f0d0c001c003057a21dc003800305de002417282a700fa0a2462b8a770026052c0fd80dd00060074073801302964a4c005401380261c240018025058a22cc00482e5000e0bbc1538d3b00fa002c396837902f20acc8368edd00da39744e889cf1ade345462a8e1b15961a146b280188027000c01282c511660024172800705de0a9c69d807d00161cb4144801306a2315c53e8a7720da34546b486851aca071c4c285710076242a012c8b3000e000c17782a71a7601f4005872d004a0de41988571056609bc117906d1dba095472d830301d2009c38494a1015a1f8c8fd4027801633a407340259166002400182e5000e0bbc1538d3b00fa002c396837900260cc40bc82b30e1241b476e80ad13a2273c6b78d1518aa386c5658d651b464bac00cc7c302e60892001c07f004a001c001870900161cb40048027077e006401b802d0d1e2f7401a876917c607ec6a089af14ce22142e385c906b20b0c2c78033009e0cc43d7825b161a29f453f80c920da25cc49d890b0e0e01bc3f18811002e062c0e7813301d23c942e58046805b0064013802d006a00fc4e88a8907fe22e44138256807f00d401b8019005a009c00380030e12002c3968d6f1a3e386c62a8acb0f86208401f8d07077e0ffc30582ff046900d600c8034806f00dc00580030ee212c402688850b921d92026c00b14ca31840318fe2806f002c01380030ee2457425887e30e9e08bc1988e70806b220c5338d6f004e47040164027800e00645df400b806a0af4004800b10ee09e2005c00b00b600d4198829b00120b9400382ef00fa07ec01382c50b02112c37b9142804f21dc005805b006a0cc414d800905ca01f4003837705de34ec0fd801d0512353437b87bd18ae03a453e8a7f1dba3b6492889731eca396c10285890b0e1b5c10c83fa8023048c4c887e50f5e5b6468990630529002e0048007001601f415382ef05ca0a6c0a587ed06f5002e004800700061c240088059174e307c6128ad917a21d7461e83bf0662299c5368a6514e21abcb238fd3026235bc7b28c8718c224945658c55047a1f0c005813b0256418c4bd81d3042208e429a92568023001c00c8bbf006e0064a568bda80171264135816f0255001e008800b0996001c15e88770039002e00382bd10ee001c14d801103f6002417282a700fa039c00e828904f21bdc3de800b02ee015c16283310b02282c8868971248e28d4106893b073e1f9405884d924b2154c783400b80fa1ef437b81fb0666002c1da8a35004e0b142c08973248e219c53e848719ca22841a4862b01924bea013c6950baa20142df4011800e0af443b802700220024003814b054e34ec03e804d0b8a0f5c02e8a89262a22dc1c782c4809b001c69d807d00120b94009839301ce00440a58027054e1adc144808f053e0cc41a8872d085a085c26082c50b8a0f5c07880550d0a22dc7ed810704ce24a44b48a43009a247c8368edd12e63c2c0e585a3023101561988a8b15123b744b98a410ff2172c7928585195e07bc1114027800e0af4003800910ee0252008c007057a21dc0084007806a001c2658026800f00d4003834100fe019c01b8077006a001c02a800910ee171c5338a6d14ca35bc68f8f651a2a31845658d070662064c9bd8bd30d0a074c5be8769026204ac3e186d90a22455c417407780ee01fe01a8c67000d01de03b8055006a001c43b827d014d01de01a80070132009a02ac035000e1644013403b83ce08fa013c025006a009c02a800703f6002443b82490075018e3b8915d0962204c3a7818f00c501d650f8bd680c708bc3be8f2480ab009c0fd8009006a001c43b80ef00e200ee4428a671ade08a2013c035000e319c0138009006a001c061914900e222145338d1f1a0e001c43b8a6518c234545338d6f007600b2013c035000e018c013841b1109009e5328d15004d00ee9bd819300a9009e0318035000e00ec004808301861dc48ae84b10fc61d3c45c88b705ee0fcc33382ed0642009c67c81a30205018e01a80ef000d00ee01a800718ce00d40038009018600ec44288770a6100ee01a800714ca345463083310075015656590212576074c8e9812a8077336c8ae822f0fc60d9445b80e9073100d6012803700aa00d401b806300ea30f45338d6f15961d7402185a51a3e341c09d8a6d190e0cc4831803a80eb1f9401b40679fc6000a031c1fb006e000c0028fe280af106491c4055973e016c0028ba6806b00d400140498d0e433a01dc2bf2595) (ReplayFast.packedGroup 6 0x17cc2be82032e6213ac23f856307da00847c980148043142400a401f800621ec5f18021003d008e71882728043000c018887b177e2f645eb82b10e1e4fdc308401f903e000c018887b04a22efc55a8bd917ae220c0698a6517b634543878d3717a500360068acc803b092400f83588037009c44040178ef200a400b4019931e1d22007c00304061e4407e4001800200f2006cd0b141d00060018879001e00042188013006a002615088828003002c00480010026000c01080c503f610c426580448003000c0078009001a004c062888514de3684000801917c6008c5d540198006004c006887900060024062800f110a299468a825f0056006c35b8bab17c600740168763003100ae0018009018a00aa012c3fd0db10076016801d16c5006600c8b6e8037000c00480c5110a29bc6d0800114ca34545d580250035008e1748bdc801f00243bb800f0afa00fc024880711c6008c08781bd10ba2b9405f82c70846069470694aa809301243d5804b000600fc00980510012012438987ab10f213245df8bab009a4dd453e8edd1b722b742d384dc809b2efc5d5937527920132024c003007e00240098049018a21e426440498012003c01f8051002615f43bb87130be6002c024864708622efc02a8bab0c563dd43a2844505fa3aec6a3405580122efc02b86ed039e015202bc52d00ab263c42c82fd0e8a2eaa028c00f00121ddc02887ab009600a6001857d0be621e41b7804f2e6213ac295802880a3000c007800910f210c400b804b800600fc0048013018a012a00bc0030afa1ddc2f9836f009e080ca5884d30956005c06a8664809b29f460b8db909a9005e4c78733002d012e01a888480932efc26b8be2807f003c00484cb000621e40018009001e008400980c5110a299c6b78a651a2a29bc6d080010a4610c4139904b0c5605d41d5803f00a22eac1db80490316153c319812317c60bc405040498eee263c5558fff010a0c7c1928079002e14ac267403f800622342ae9664801f000c004800f03f600fc0248071008a21e421840498006201c0fd871322ba0314023c431008900fe023800f03f6002443b8431007e29f46dc8885254a01c2023c00f097e0022022c027110900fe0c48a1f1789003e009800f00160024b4b8a7d1b720654442400f800600243bb8013004202244428a6514de345463089b91b42000401f800f003621e4012c02500322f8a01fc00300260224015c88500122f8c28d8baa804b01c44428a6518c234545338d6f17e62f9c5f4888f238a4b14b3691d108124a9c095829280372dd45b48dd916c9003e5de8b5f2c522eb445b8eb1200a1f8c24e83cf15e9002601e800310f2004c01582790012220c5338d6f177e2eac5ec890117b90026216802b04f2004c007800903f600c401f80430036220c5338a6d14ca36646308923008a2f6c6b791cd1b3200945ec404584f2220c5338d6f11ce177401c82730c56077c5ed855f131100fe015801317b900960038c871eca1ef47988d950dae18d4095813b12f60c5c012401b805609e400481fb0086220c5338d99124635bc5da8bb3275a1bdc798889d0c6a006a01bc8831ae255c2007c03d001e00ac00481fb006e09244428a671ade01d42138d6f03f635fc5ee403790ee00ac00481fb04f2220c53380131ade00fa007c03d005600c40078037001207ec43b8bdb1572299c5328d6f18c205343179648801f00dc015800903f603845338d6f0062003a01fc43100e9003e985800f0c5e301c5e28901180500de001802b001207ec022887b10f209e45d5888314ce35bc01b402b805600f6001803b90f6018201bcbbf09f62f5a015c00310f200aa018c021000500ae0048431005600c447180370eaa510c2be8fc115ca00ec3ac8bb517924dd41d78a83209624942e486f3036e595c21c403b8afa238c2188bb3178e4dd41d78a83209624942e486f3036e42cc21c401f8d2a238c00f4035806a299a01bcdef002600ac21880359ade58ec5d54031800600240fd8031006700cc3ac8cd8806723fc00140318862220c36c8a670c5e35bc5e28081176100ae0098bdb0056004c3ac8bd88057004c5ed8013001200ac0188887007a01cc1ac40318012004c84481fb14ca00c47818a5706722eaa018c03d001100ae0018013001210c40fd8027110e0084124402794ce35bc03a4025a7a6189200dc007176602cc1b5400d8096000a004c009001721e400140098016002402f8d1700b2006c03d87591106299468a80268013002c0048c1f177a009460b4009800623fc004801317b5002600580090dee1d644418a6714da29945388d991ade321c68a8925124602ccad48013175602a4006802b009203ec5df83f9213900ae5e08be7075e0fe41c48328803b173c4d991508017007400180090016305c5d98be9003200c2005c0070012002c60f8ad917e62ef437b87590672220c5338a651b3235bc5058c61016600ac11d83d512ee4f4c9af400b80262f6c00580130eb2220c5338d99124602a45d5400b80262f6c00986f70eb2220c5338a6d14ca36646b789bb190e345449180b3142200cc35b8bab005a012420583b90016227a019c7591106299468a8a6d190e299c6cc86f71ade02cc4918bab001a2f5a00ccf9118c64542004c01317b2007400c8009183e2ef4012cbd10eb20ebc14640098026)))) (q (q (ReplayFast.packedGroup 5 0x29b47b28d99126248ec95c82fb15862ca2027c02517a5012e3d7804a809b004c150400597b600145f1404b802600e60078bdc804b002c01486b70062003c0098039004a0ff44418bbf14ce29b455a8bdd17b22df46b78f651f520db47f040258e1e012c00980290d6e00c40078279007201440128883177e013c5338a6d156a2f745ec8bdb1ade3d94643804c80a3012c009800f0072094402782790db1013e0078279006218cc31a8bbf156a2f745ec833f099a2f6c5338a6d14ca4a646cc8d6f1eca321c63080b30dae04ac00383fb072d012e014850923b2012a014c00b0012004c014807100720112014c013001201ac01480390e1e0092004c00b0026003c01c804f113629f46dc8008804b003c012404f80262f640078bdd0ec618ac01881fb07d209ec4414039801e00e2026c6d70a4100a600580130052012e009800f03f602da001d2d5000501266ad8002808f03140014007800e0f6a020d2df000500fe003836a8077001c107403586ae000a019c3cd000500be10e800280570da4001400f800621e40078001085600aa016d44308624224070808b14ce29b431986351b32282c6438b7d17b22f6c954935f1dea0cf4693846f057500ae01e800f03f610c4015807100260112015c7130006003c0fd887b005310c403a8a7d1b720cfa010cf7300e9005e1ff8bbe801f002c01e800f002e004c5f1803100421c4c5df8b7d17b22f4c91483ff1b11008601880210862022a010d443177e18cc55a8b7d17b22f6c7bb875f005d005e0098017001e2f8c009802700420102013cb7d0ece2f62010c62b002600c45df83ff0afa17cc35b888314ce29945388d991a2a249469186670dda06dc21c88990041005e00b801317c5005e00780170026009c023871300e1009e01880e114ca345430e40178062003c009801708620654825888514ce29946cc8d6f148234546308bd9003e1d9c5be401f800e1be444d817500020e149908e0f216e02cc032815f06d627cc4ca83ff1a460f84abe83970ffe164a00bc0e114ca34545df8d23288603845338d99124629b46438d6f16fa2f645eb8bdb1eee035c973832a801f000c007803a802b063405a400f8006007c43d8015002e003c5f140178006005c019400f800621ec3c8857d0be6013c275820308fe28b400b8251103e00c4007888114ce29b45328a711b3235bc6438d15124a248c5df8bd917b6097493880cc801f000c3c8836f009e5cc4b1c80790afa17cc275852b040611fc00b887b0062003c5df8f9309d2220c37683ff10b229c40db82fd2cfd005600a803c8043283c5ec859504990056001801f10f60dbc0278791002e) (ReplayFast.packedGroup 4 0x2f64029897d17ba2ce42ca8a41126200ec30f81e904c5001e009800503f600042158431004100160018009000a10c400980471102312c5338a651b3235bc68a8a0f04e605d40088633177e0f0406c8be2800b000c0048001070a10b400980471102299c6cc8d6f086209cc6258a0f02ea001c008863317b200145be40118026002400180470862312c4408a671ade29946308d15148236645f1801f17b1001e13e8000800b04bc01f4003800600140098280800b00140fd8003000210c4045801300d600b447185291e0500160018013015e2f8a001c001070a004c00281fb000610c4003803711061b640ba8a6714da2efc3198a41190e2ad45ee8bdb07820042003c013000a000c00481fb2112094400e888714ce29946cc8d6f148210c4139800717b1000e00081fb001200cc01580490832038c0018041006a00bc2188fd5089a092400d400580260014007801304a2220c5338d9912462efc5f18bd901a62f6a007c001002609f2003c6350c661c5c059800703d607a41318a56801300f400580130012003c1504009802600240058bd880130024018804b0026013c5df86d90c6a2ad401c80431106299c6b7889d078204ec4c2897b024629b47b28d99004a3c0c01486b700a24db47d4853922dd01464418a671ade22741e08a6518c2)) (q (ReplayFast.packedGroup 3 0x11c44280232096299c5328bbf0c6a0f046b78d15156a00545f140058862003c00480070026011c12888850046412c532862b07563454630800d0012001c3968b63177e2f8c5e98017000a35a49b885af1b46021c19d8d08801b001c0018755000212c4006815700310036a6783a31b361512003c00b0006004c15840038016000c01e40058802436a001c009000600140fd8013008e001c218801b0d6e132c4418c4b14ce29b453886d902ea36646b78f65124a18cc5df800d16c62f645ee83c1016a004418581b9048d004621880090006004c0238007000a07ec00d84cb18961b645df83c11106299c6b78d99001a) (q (ReplayFast.packedGroup 1 0xaf2000c03d001600040018013004d00060058001009a000a000c00b000200140fd842b0862004c0038009008e0112002c013001e00142188009000e) (ReplayFast.packedGroup 0 0x10026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457642 : (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) p2457642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  intro h27 h28 h42 h53 h58 h59 h61 h64 h91 h100 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z3703,Z847,Z847⟩,⟨Z1543,Z4139,Z1543,Z1543⟩,Z2281⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3878,Z998,Z998⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨Z513,Z3313,Z513,Z513⟩,⟨Z1170,Z3962,Z1170,Z1170⟩,(R (R Z1902 u69 69) u117 117),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3498,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1425 u91 91),Z4039,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u57 Z2076 57),Z2684⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z886,Z3759,Z886,Z886⟩,⟨Z1576,Z4162,Z1576,Z1576⟩,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3903,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1763,Z2421⟩,⟨⟨Z557,Z3335,Z557,Z557⟩,⟨Z1200,Z3980,Z1200,Z1200⟩,(R u70 Z1941 70),(R u122 Z2581 122)⟩,⟨⟨(R u71 Z714 71),Z3550,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4059,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2170,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2890,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3803,Z925,Z925⟩,Z1616,Z2357⟩,⟨⟨(R u65 Z396 65),Z3245,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3923,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1829 100),Z2442⟩,⟨⟨Z586,Z3386,Z586,Z586⟩,⟨(R u57 Z1235 57),Z4000,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),(R Z2620 u59 59)⟩,⟨⟨Z752,Z3598,Z752,Z752⟩,⟨Z1496,Z4092,Z1496,Z1496⟩,(R (R Z2219 u105 105) u123 123),Z2766⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2926 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u28 28),Z3841,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1634,Z2379⟩,⟨⟨Z468,Z3297,Z468,Z468⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1846 100),Z2471⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4019,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,Z2013,Z2656⟩,⟨⟨Z790,Z3641,Z790,Z790⟩,⟨Z1519,(R Z4121 u42 42),Z1519,Z1519⟩,Z2256,(R Z2804 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2838,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3719,Z858,Z858⟩,⟨(R u27 Z1547 27),Z4144,(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2289⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3078 u28 28) u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3882,Z1002,Z1002⟩,(R (R Z1715 u36 36) u42 42),Z2404⟩,⟨⟨(R Z526 u91 91),Z3317,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1178,Z3966,Z1178,Z1178⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨(R u70 Z679 70),Z3508,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1431,Z4044,Z1431,Z1431⟩,(R u57 Z2083 57),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3775,Z895,Z895⟩,⟨(R Z1585 u91 91),Z4166,(R Z1585 u91 91),(R Z1585 u91 91)⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 Z3196 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3907,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1774 100),Z2427⟩,⟨⟨Z561,Z3351,Z561,Z561⟩,⟨Z1210,Z3984,Z1210,Z1210⟩,(R u70 Z1949 70),(R u122 Z2587 122)⟩,⟨⟨(R u71 Z723 71),Z3568,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4077,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2181,(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z3820,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1620,Z2361⟩,⟨⟨Z421,(R (R Z3258 u123 123) u125 125),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3927,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1833 100),Z2450⟩,⟨⟨(R Z601 u5 5),Z3403,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4004,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1988 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z761,Z3610,Z761,Z761⟩,⟨Z1502,Z4096,Z1502,Z1502⟩,Z2223,Z2771⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2973 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z980,Z3860,Z980,Z980⟩,Z1638,Z2383⟩,⟨⟨Z474,Z3301,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3946,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1850 100),Z2481⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1412,Z4024,Z1412,Z1412⟩,(R Z2033 u36 36),Z2665⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1528,Z4125,Z1528,Z1528⟩,(R u100 Z2260 100),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2849,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3735,Z868,Z868⟩,⟨(R u27 Z1553 27),Z4149,(R u27 Z1553 27),(R u27 Z1553 27)⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z309 71),(R u122 Z3093 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u53 Z1019 53),Z3895,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1722 100),Z2412⟩,⟨⟨Z534,Z3321,Z534,Z534⟩,⟨Z1187,Z3972,Z1187,Z1187⟩,(R u6 Z1920 6),Z2554⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1451 u61 61),Z4049,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2156,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2881 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z3783,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1590,Z2333⟩,⟨⟨(R u1 Z370 1),(R Z3208 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3913,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1780 100),Z2432⟩,⟨⟨Z574,Z3373,Z574,Z574⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3990,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1958,Z2601⟩,⟨⟨(R u71 Z730 71),Z3575,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1486,Z4082,Z1486,Z1486⟩,(R Z2191 u59 59),(R u53 Z2757 53)⟩⟩,⟨⟨⟨Z188,Z2903,Z188,Z188⟩,⟨Z951,Z3828,Z951,Z951⟩,Z1624,Z2366⟩,⟨⟨(R Z443 u42 42),(R Z3262 u123 123),(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1110,Z3933,Z1110,Z1110⟩,(R u100 Z1837 100),(R Z2460 u64 64)⟩,⟨⟨Z616,Z3417,Z616,Z616⟩,⟨(R u122 Z1313 122),Z4010,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨Z775,Z3615,Z775,Z775⟩,⟨Z1510,Z4101,Z1510,Z1510⟩,Z2242,Z2793⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3864,Z984,Z984⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨(R u27 Z484 27),Z3305,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),Z3952,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u53 Z1860 53),Z2485⟩,⟨⟨(R u6 Z650 6),Z3477,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1417,Z4029,Z1417,Z1417⟩,(R u100 Z2042 100),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z806 1),Z3668,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1533,Z4130,Z1533,Z1533⟩,(R u100 Z2266 100),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2855 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3754,Z876,Z876⟩,⟨Z1564,Z4154,Z1564,Z1564⟩,Z2306⟩,⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3899,Z1032,Z1032⟩,(R u100 Z1733 100),Z2416⟩,⟨⟨(R Z552 u28 28),Z3327,(R Z552 u28 28),(R Z552 u28 28)⟩,⟨Z1193,Z3976,Z1193,Z1193⟩,(R u6 Z1925 6),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1457,Z4054,Z1457,Z1457⟩,Z2161,(R u53 Z2706 53)⟩⟩,⟨⟨⟨Z88,Z2886,Z88,Z88⟩,⟨(R u27 Z907 27),Z3789,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1610 u28 28) u64 64),Z2345⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3919,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1798,Z2436⟩,⟨⟨Z578,Z3380,Z578,Z578⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3996,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1968 7),(R Z2615 u59 59)⟩,⟨⟨Z745,Z3589,Z745,Z745⟩,⟨Z1491,Z4087,Z1491,Z1491⟩,(R Z2196 u59 59),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2908,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z964,Z3835,Z964,Z964⟩,Z1628,Z2371⟩,⟨⟨Z457,Z3293,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3937,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1842 100),Z2465⟩,⟨⟨Z625,Z3432,Z625,Z625⟩,⟨(R u27 Z1333 27),Z4014,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z2003 71),Z2649⟩,⟨⟨Z784,Z3632,Z784,Z784⟩,⟨Z1514,(R Z4116 u42 42),Z1514,Z1514⟩,Z2252,(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 (R u121 Z2981 121) 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z3874,Z994,Z994⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z496,Z3309,Z496,Z496⟩,⟨(R u71 Z1156 71),(R Z3958 u42 42),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u70 Z664 70),Z3489,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1421,Z4034,Z1421,Z1421⟩,(R u100 Z2049 100),Z2680⟩,⟨⟨(R u65 Z824 65),Z3690,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1538,Z4134,Z1538,Z1538⟩,Z2272,(R u53 Z2818 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3706,Z849,Z849⟩,⟨Z1544,Z4140,Z1544,Z1544⟩,Z2283⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3879,Z999,Z999⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨(R Z521 u91 91),Z3314,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1172,Z3963,Z1172,Z1172⟩,(R (R Z1904 u69 69) u117 117),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z674 70),Z3500,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1426 u91 91),Z4040,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2078 57),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z3760,Z889,Z889⟩,⟨(R Z1581 u91 91),Z4163,(R Z1581 u91 91),(R Z1581 u91 91)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3904,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R Z1768 u36 36),Z2422⟩,⟨⟨Z558,Z3337,Z558,Z558⟩,⟨Z1202,Z3981,Z1202,Z1202⟩,(R u70 Z1944 70),(R u122 Z2582 122)⟩,⟨⟨(R u71 Z717 71),Z3563,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4060,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2171,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2892,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z3805,Z928,Z928⟩,Z1617,Z2358⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3924,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1830 100),Z2444⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,(R u7 Z1977 7),Z2626⟩,⟨⟨Z755,Z3602,Z755,Z755⟩,⟨Z1497,Z4093,Z1497,Z1497⟩,(R (R Z2220 u105 105) u123 123),Z2767⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2927 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u28 28),Z3854,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1635,Z2380⟩,⟨⟨Z469,Z3298,Z469,Z469⟩,⟨(R u7 Z1129 7),Z3943,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1847 100),Z2473⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z4021 u42 42),(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,Z2014,Z2658⟩,⟨⟨Z791,Z3642,Z791,Z791⟩,⟨Z1520,(R Z4122 u42 42),Z1520,Z1520⟩,(R u100 Z2257 100),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3722,Z860,Z860⟩,⟨Z1549,Z4145,Z1549,Z1549⟩,Z2291⟩,⟨⟨(R u71 Z302 71),(R u122 Z3089 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3883,Z1003,Z1003⟩,(R (R Z1719 u36 36) u42 42),Z2409⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨Z1181,Z3967,Z1181,Z1181⟩,(R u6 Z1914 6),Z2542⟩,⟨⟨Z686,Z3509,Z686,Z686⟩,⟨Z1434,Z4045,Z1434,Z1434⟩,(R Z2086 u42 42),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2872,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3776,Z896,Z896⟩,⟨(R Z1586 u91 91),Z4167,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3198,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z3908,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1775 100),Z2429⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨Z1212,Z3987,Z1212,Z1212⟩,(R u70 Z1950 70),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3570,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,(R Z4079 u42 42),Z1481,Z1481⟩,Z2183,Z2753⟩⟩,⟨⟨⟨Z141,Z2897,Z141,Z141⟩,⟨(R Z948 u91 91),Z3823,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1621,Z2362⟩,⟨⟨Z424,(R (R Z3259 u123 123) u125 125),Z424,Z424⟩,⟨(R u70 Z1102 70),Z3928,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1834 100),(R Z2456 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4007,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1991 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z763,Z3611,Z763,Z763⟩,⟨Z1505,Z4098,Z1505,Z1505⟩,Z2229,Z2790⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3861,Z981,Z981⟩,Z1639,Z2384⟩,⟨⟨(R u27 Z477 27),Z3302,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z3947,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1851 100),Z2482⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1413,Z4025,Z1413,Z1413⟩,(R Z2034 u36 36),(R Z2670 u36 36)⟩,⟨⟨(R u1 Z800 1),Z3661,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1529,Z4126,Z1529,Z1529⟩,Z2262,(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3737,Z872,Z872⟩,⟨Z1558,Z4150,Z1558,Z1558⟩,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3097,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u53 Z1022 53),Z3896,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1725,Z2413⟩,⟨⟨Z540,Z3323,Z540,Z540⟩,⟨Z1189,Z3973,Z1189,Z1189⟩,(R u6 Z1921 6),Z2560⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1452 u61 61),Z4050,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u122 Z2157 122),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2883 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3784,Z902,Z902⟩,Z1601,Z2337⟩,⟨⟨(R u1 Z373 1),Z3211,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3914,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2433⟩,⟨⟨Z575,Z3375,Z575,Z575⟩,⟨(R u57 Z1223 57),(R Z3993 u42 42),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),Z2607⟩,⟨⟨(R u71 Z732 71),Z3577,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1487,Z4083,Z1487,Z1487⟩,(R Z2193 u59 59),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2904,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z3829,Z952,Z952⟩,Z1625,Z2367⟩,⟨⟨Z448,(R (R Z3263 u123 123) u125 125),Z448,Z448⟩,⟨(R u7 Z1113 7),Z3934,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1838 100),(R Z2461 u64 64)⟩,⟨⟨Z618,Z3424,Z618,Z618⟩,⟨(R u122 Z1314 122),Z4011,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u71 Z1999 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z777,Z3616,Z777,Z777⟩,⟨Z1511,(R Z4113 u42 42),Z1511,Z1511⟩,(R (R Z2245 u36 36) u42 42),Z2794⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2978 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z3866,Z985,Z985⟩,(R u1 Z1649 1),Z2388⟩,⟨⟨(R u27 Z486 27),Z3306,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1152 71),Z3953,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1866 53),Z2486⟩,⟨⟨(R u6 Z651 6),Z3479,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1418,Z4030,Z1418,Z1418⟩,(R u100 Z2043 100),Z2677⟩,⟨⟨(R u1 Z808 1),Z3670,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1534,Z4131,Z1534,Z1534⟩,(R u100 Z2267 100),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2856 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z880,Z3756,Z880,Z880⟩,⟨Z1569,Z4155,Z1569,Z1569⟩,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3900,Z1035,Z1035⟩,Z1744,Z2418⟩,⟨⟨(R Z553 u28 28),Z3328,(R Z553 u28 28),(R Z553 u28 28)⟩,⟨Z1194,Z3977,Z1194,Z1194⟩,(R u70 Z1935 70),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1462,Z4055,Z1462,Z1462⟩,(R u122 Z2162 122),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2887,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3793,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1612 u28 28) u64 64),(R Z2351 u42 42)⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z3920,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1826 100),Z2437⟩,⟨⟨Z579,Z3382,Z579,Z579⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3997,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1971 7),(R Z2616 u59 59)⟩,⟨⟨Z746,Z3591,Z746,Z746⟩,⟨Z1492,Z4088,Z1492,Z1492⟩,Z2201,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2909,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z972 u28 28),Z3837,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1629,Z2372⟩,⟨⟨Z459,Z3294,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3938,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1843 100),Z2468⟩,⟨⟨(R Z627 u69 69),Z3433,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1334 27),Z4015,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u71 Z2004 71),Z2651⟩,⟨⟨Z786,Z3633,Z786,Z786⟩,⟨Z1516,(R Z4117 u42 42),Z1516,Z1516⟩,Z2253,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 (R u121 Z2982 121) 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z3875,Z995,Z995⟩,(R u1 Z1656 1),Z2393⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨Z1158,Z3959,Z1158,Z1158⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z667 70),Z3491,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1422 u91 91),Z4035,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2051,(R u100 Z2681 100)⟩,⟨⟨(R u65 Z830 65),Z3694,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u27 Z1539 27),Z4136,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2276,(R u53 Z2819 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3716,Z854,Z854⟩,⟨(R u27 Z1545 27),Z4141,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2285⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3880,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2399⟩,⟨⟨(R Z524 u91 91),Z3315,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1174,Z3964,Z1174,Z1174⟩,Z1905,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4041,Z1428,Z1428⟩,(R u57 Z2080 57),Z2686⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3762,Z892,Z892⟩,⟨(R Z1582 u91 91),Z4164,(R Z1582 u91 91),(R Z1582 u91 91)⟩,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3905,Z1057,Z1057⟩,(R Z1769 u36 36),Z2424⟩,⟨⟨Z559,Z3339,Z559,Z559⟩,⟨Z1204,Z3982,Z1204,Z1204⟩,(R u70 Z1946 70),Z2583⟩,⟨⟨(R u71 Z720 71),Z3564,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4061,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2175,(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2893,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3806,Z931,Z931⟩,Z1618,Z2359⟩,⟨⟨(R u65 Z405 65),Z3247,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3925,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1831 100),Z2446⟩,⟨⟨Z596,Z3390,Z596,Z596⟩,⟨Z1274,Z4002,Z1274,Z1274⟩,(R u7 Z1978 7),Z2627⟩,⟨⟨Z758,Z3606,Z758,Z758⟩,⟨Z1499,Z4094,Z1499,Z1499⟩,(R Z2221 u123 123),Z2768⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2928 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3858,Z978,Z978⟩,Z1636,Z2381⟩,⟨⟨Z472,Z3299,Z472,Z472⟩,⟨(R u7 Z1130 7),Z3944,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1848 100),Z2476⟩,⟨⟨(R u6 Z638 6),Z3445,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4022,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,Z2019,Z2660⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,⟨Z1522,Z4123,Z1522,Z1522⟩,(R u100 Z2258 100),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3725,Z863,Z863⟩,⟨Z1550,Z4146,Z1550,Z1550⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z303 71),(R u122 Z3090 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3884,Z1004,Z1004⟩,(R u100 Z1720 100),Z2410⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,⟨Z1184,Z3968,Z1184,Z1184⟩,(R u6 Z1915 6),Z2545⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1442,Z4046,Z1442,Z1442⟩,Z2154,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2875,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3778,Z897,Z897⟩,Z1587,Z2331⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3202 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3911,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1777 100),Z2430⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨Z1213,Z3988,Z1213,Z1213⟩,(R u70 Z1951 70),Z2594⟩,⟨⟨(R u71 Z727 71),Z3572,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1482,Z4080,Z1482,Z1482⟩,Z2185,(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2901,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z949 u91 91),Z3826,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1622,Z2363⟩,⟨⟨Z427,(R (R Z3260 u123 123) u125 125),Z427,Z427⟩,⟨(R u70 Z1103 70),Z3931,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1835 100),(R Z2458 u64 64)⟩,⟨⟨Z610,Z3413,Z610,Z610⟩,⟨(R (R Z1295 u28 28) u58 58),Z4008,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1993 71),(R Z2643 u113 113)⟩,⟨⟨Z771,Z3613,Z771,Z771⟩,⟨Z1508,Z4099,Z1508,Z1508⟩,Z2230,Z2791⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2975 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z982,Z3862,Z982,Z982⟩,Z1640,Z2385⟩,⟨⟨(R u27 Z480 27),Z3303,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z3948,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2483⟩,⟨⟨(R u6 Z647 6),Z3471,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1414,Z4026,Z1414,Z1414⟩,(R Z2037 u36 36),Z2674⟩,⟨⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1530,Z4128,Z1530,Z1530⟩,(R u100 Z2263 100),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2853 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3739,Z873,Z873⟩,⟨Z1562,Z4151,Z1562,Z1562⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z311 71),(R Z3103 u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3897,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1730 100),Z2414⟩,⟨⟨(R Z550 u28 28),Z3325,(R Z550 u28 28),(R Z550 u28 28)⟩,⟨Z1190,Z3974,Z1190,Z1190⟩,(R u6 Z1923 6),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1453 u61 61),(R Z4052 u42 42),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u122 Z2159 122),Z2695⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3786,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1608 u28 28),Z2339⟩,⟨⟨(R u1 Z376 1),Z3231,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),(R Z3917 u42 42),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,Z2434⟩,⟨⟨Z576,Z3376,Z576,Z576⟩,⟨(R u57 Z1225 57),(R Z3994 u42 42),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2610⟩,⟨⟨Z735,Z3578,Z735,Z735⟩,⟨Z1488,Z4084,Z1488,Z1488⟩,(R Z2194 u59 59),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2906,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z955,Z3830,Z955,Z955⟩,Z1626,Z2368⟩,⟨⟨Z450,Z3291,Z450,Z450⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1839 100),Z2463⟩,⟨⟨Z619,Z3425,Z619,Z619⟩,⟨(R u122 Z1315 122),Z4012,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u71 Z2000 71),Z2647⟩,⟨⟨Z778,Z3619,Z778,Z778⟩,⟨Z1512,(R Z4114 u42 42),Z1512,Z1512⟩,Z2250,Z2796⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3868,Z992,Z992⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨(R u27 Z490 27),Z3307,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),Z3954,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1869 53),Z2487⟩,⟨⟨(R u6 Z653 6),Z3486,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1419,Z4031,Z1419,Z1419⟩,Z2045,Z2678⟩,⟨⟨Z814,Z3684,Z814,Z814⟩,⟨(R u27 Z1535 27),Z4132,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2268,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2858 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z3757,Z882,Z882⟩,⟨Z1570,Z4156,Z1570,Z1570⟩,Z2317⟩,⟨⟨Z315,(R (R (R Z3180 u58 58) u61 61) u64 64),Z315,Z315⟩,⟨Z1041,Z3901,Z1041,Z1041⟩,Z1746,Z2419⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨Z1196,Z3978,Z1196,Z1196⟩,(R u70 Z1938 70),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3547,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1468,Z4056,Z1468,Z1468⟩,(R u122 Z2163 122),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2888,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3794,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1613 u28 28) u64 64),(R Z2355 u42 42)⟩,⟨⟨(R u1 Z383 1),(R (R Z3236 u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z3921,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1827 100),Z2439⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3998,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1973 7),(R Z2618 u59 59)⟩,⟨⟨Z749,Z3593,Z749,Z749⟩,⟨Z1493,Z4089,Z1493,Z1493⟩,Z2214,Z2764⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2910,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z973 u28 28),Z3839,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1630,Z2374⟩,⟨⟨Z460,Z3295,Z460,Z460⟩,⟨(R u7 Z1124 7),Z3940,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1844 100),Z2469⟩,⟨⟨(R Z628 u69 69),Z3434,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1336 27),Z4016,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2005,Z2652⟩,⟨⟨Z787,Z3635,Z787,Z787⟩,⟨Z1517,(R Z4119 u42 42),Z1517,Z1517⟩,(R u100 Z2254 100),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z2998 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z3876,Z996,Z996⟩,(R u1 Z1658 1),Z2394⟩,⟨⟨Z504,Z3311,Z504,Z504⟩,⟨Z1163,Z3960,Z1163,Z1163⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z668 70),Z3495,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1423 u91 91),(R Z4037 u42 42),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u100 Z2054 100),Z2682⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u27 Z1540 27),Z4137,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2277,(R u53 Z2820 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2837,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3718,Z856,Z856⟩,⟨(R u27 Z1546 27),Z4143,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2287⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3076 u28 28) u58 58) u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3881,Z1001,Z1001⟩,Z1693,Z2401⟩,⟨⟨(R Z525 u91 91),Z3316,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1176,Z3965,Z1176,Z1176⟩,(R u6 Z1909 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z677 70),Z3505,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1430,Z4042,Z1430,Z1430⟩,(R u57 Z2081 57),(R u100 Z2687 100)⟩⟩,⟨⟨⟨Z35,Z2866,Z35,Z35⟩,⟨Z894,Z3763,Z894,Z894⟩,⟨(R Z1583 u91 91),Z4165,(R Z1583 u91 91),(R Z1583 u91 91)⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 Z3195 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3906,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1773 100),Z2425⟩,⟨⟨Z560,Z3341,Z560,Z560⟩,⟨Z1207,Z3983,Z1207,Z1207⟩,(R u70 Z1947 70),Z2586⟩,⟨⟨(R u71 Z721 71),Z3566,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4062,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2177,(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3809,Z937,Z937⟩,Z1619,Z2360⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3257,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z3926,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1832 100),Z2448⟩,⟨⟨Z599,Z3401,Z599,Z599⟩,⟨(R (R Z1291 u28 28) u58 58),Z4003,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z1979,Z2639⟩,⟨⟨Z760,Z3608,Z760,Z760⟩,⟨Z1500,Z4095,Z1500,Z1500⟩,(R (R Z2222 u105 105) u123 123),Z2770⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z979,Z3859,Z979,Z979⟩,Z1637,Z2382⟩,⟨⟨Z473,Z3300,Z473,Z473⟩,⟨(R u71 Z1139 71),Z3945,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1849 100),Z2480⟩,⟨⟨(R u6 Z641 6),Z3446,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4023,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,Z2025,Z2662⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1523,Z4124,Z1523,Z1523⟩,Z2259,(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3733,Z866,Z866⟩,⟨(R u27 Z1552 27),Z4147,(R u27 Z1552 27),(R u27 Z1552 27)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z308 71),(R u122 Z3091 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u53 Z1013 53),Z3886,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1721 100),Z2411⟩,⟨⟨Z531,Z3320,Z531,Z531⟩,⟨Z1186,Z3971,Z1186,Z1186⟩,(R u6 Z1918 6),Z2548⟩,⟨⟨(R u7 Z691 7),Z3515,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1450 u61 61),Z4047,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u122 Z2155 122),Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2880 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3780,Z898,Z898⟩,Z1589,Z2332⟩,⟨⟨Z368,(R u122 Z3203 122),Z368,Z368⟩,⟨(R u6 Z1069 6),Z3912,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1778 100),Z2431⟩,⟨⟨Z570,Z3372,Z570,Z570⟩,⟨Z1214,Z3989,Z1214,Z1214⟩,Z1952,Z2595⟩,⟨⟨(R u71 Z729 71),Z3574,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1485,Z4081,Z1485,Z1485⟩,Z2188,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2902,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z950 u91 91),Z3827,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1623,Z2365⟩,⟨⟨Z433,(R Z3261 u125 125),Z433,Z433⟩,⟨Z1105,Z3932,Z1105,Z1105⟩,(R u100 Z1836 100),(R Z2459 u64 64)⟩,⟨⟨Z613,Z3415,Z613,Z613⟩,⟨Z1312,Z4009,Z1312,Z1312⟩,(R u71 Z1994 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z772,Z3614,Z772,Z772⟩,⟨Z1509,Z4100,Z1509,Z1509⟩,Z2233,Z2792⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z983,Z3863,Z983,Z983⟩,(R u1 Z1644 1),Z2386⟩,⟨⟨Z481,Z3304,Z481,Z481⟩,⟨(R u71 Z1148 71),Z3951,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1857,Z2484⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1415,Z4028,Z1415,Z1415⟩,(R u100 Z2038 100),Z2675⟩,⟨⟨(R u1 Z804 1),Z3665,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1532,Z4129,Z1532,Z1532⟩,(R u100 Z2264 100),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2854 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3746,Z875,Z875⟩,⟨Z1563,Z4152,Z1563,Z1563⟩,Z2304⟩,⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3898,Z1031,Z1031⟩,(R u100 Z1731 100),Z2415⟩,⟨⟨(R Z551 u28 28),Z3326,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨Z1191,Z3975,Z1191,Z1191⟩,(R u6 Z1924 6),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3525,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1454 u61 61),Z4053,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u122 Z2160 122),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3787,Z905,Z905⟩,(R (R Z1609 u28 28) u64 64),Z2343⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),(R Z3918 u42 42),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,Z2435⟩,⟨⟨Z577,Z3378,Z577,Z577⟩,⟨(R u57 Z1226 57),Z3995,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2613⟩,⟨⟨Z739,Z3579,Z739,Z739⟩,⟨Z1490,Z4086,Z1490,Z1490⟩,(R Z2195 u59 59),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2907,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z958,Z3833,Z958,Z958⟩,Z1627,Z2369⟩,⟨⟨Z451,Z3292,Z451,Z451⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1841 100),Z2464⟩,⟨⟨Z622,Z3427,Z622,Z622⟩,⟨(R Z1316 u89 89),Z4013,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u71 Z2002 71),Z2648⟩,⟨⟨Z781,Z3620,Z781,Z781⟩,⟨Z1513,(R Z4115 u42 42),Z1513,Z1513⟩,(R u100 Z2251 100),Z2797⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 (R u121 Z2980 121) 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3873,Z993,Z993⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨(R u27 Z493 27),Z3308,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),(R Z3957 u42 42),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1874 u5 5),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z661 70),Z3488,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1420,Z4032,Z1420,Z1420⟩,(R u100 Z2048 100),(R u100 Z2679 100)⟩,⟨⟨(R u65 Z821 65),Z3689,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1537,Z4133,Z1537,Z1537⟩,(R u100 Z2269 100),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z3758,Z884,Z884⟩,⟨Z1575,Z4157,Z1575,Z1575⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3902,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1760,Z2420⟩,⟨⟨Z555,Z3333,Z555,Z555⟩,⟨Z1198,Z3979,Z1198,Z1198⟩,(R u70 Z1940 70),(R u122 Z2578 122)⟩,⟨⟨(R u7 Z706 7),Z3548,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1475 u89 89),Z4057,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2165 u105 105),(R u53 Z2713 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2889,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3801,Z921,Z921⟩,Z1614,Z2356⟩,⟨⟨Z391,(R (R Z3237 u59 59) u61 61),Z391,Z391⟩,⟨(R u70 Z1091 70),Z3922,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1828 100),Z2440⟩,⟨⟨Z583,Z3385,Z583,Z583⟩,⟨(R u57 Z1234 57),Z3999,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),(R Z2619 u59 59)⟩,⟨⟨Z751,Z3596,Z751,Z751⟩,⟨Z1494,(R Z4091 u42 42),Z1494,Z1494⟩,(R (R Z2217 u105 105) u123 123),Z2765⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2911,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u28 28),Z3840,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1633,Z2377⟩,⟨⟨Z463,Z3296,Z463,Z463⟩,⟨(R u7 Z1126 7),Z3941,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1845 100),Z2470⟩,⟨⟨(R Z630 u69 69),Z3437,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1339 27),Z4018,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2011,Z2654⟩,⟨⟨Z789,Z3639,Z789,Z789⟩,⟨Z1518,(R Z4120 u42 42),Z1518,Z1518⟩,Z2255,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z997,Z3877,Z997,Z997⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z507,Z3312,Z507,Z507⟩,⟨Z1168,Z3961,Z1168,Z1168⟩,(R (R Z1901 u69 69) u117 117),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u70 Z670 70),Z3496,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1424 u91 91),Z4038,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2061,(R u100 Z2683 100)⟩,⟨⟨Z845,Z3701,Z845,Z845⟩,⟨(R u27 Z1541 27),Z4138,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2278,(R u53 Z2821 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457642 ok2457642)
