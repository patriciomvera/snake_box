import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1822003 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 131953610063926) (lf 141841429446674) (lf 141841429446674)) (lf 132503030849705) (lf 119311307530389) (lf 111225898279995991999184944)) (node (lf 118209782161559) (lf 94905178124558541550665770) (lf 53332555767837) (lf 140203773386943)) (node (lf 10671579287) (lf 13758931139) (lf 7181459523) (lf 3424567)) (node (lf 1035923583082487970) (lf 14027432133) (lf 131407546245323) (lf 3391859))) (node (node (node (lf 1695903) (lf 1867876) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 999917878962176150) (lf 1007735)) (node (lf 119309428007061) (lf 1548349) (lf 53332690001951) (lf 3514795)) (node (lf 3422871587) (lf 15503777987) (lf 107598678058756990325784612) (lf 3244363)) (node (lf 58827026554915) (lf 14966989007) (lf 16175177963) (lf 92369177608216))) (node (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 14564384921) (lf 7852433461)) (node (lf 120409073885339) (lf 105015911309487) (lf 122610245099727) (lf 3522835)) (node (lf 55528894308389) (lf 14564335813) (lf 131407143526599) (lf 3359067)) (node (lf 1417261) (lf 16174948559) (lf 69826572574827) (lf 102265856147496))) (node (node (node (lf 810733705035423890) (lf 128658162139236) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772813353) (lf 121510733439179) (lf 8255266875)) (node (lf 10805813397) (lf 6644359235) (lf 123710025212113) (lf 3522851)) (node (lf 56627600613411) (lf 12175328513094859710530) (lf 16175145191) (lf 3359079)) (node (lf 4228243499) (lf 14698586323) (lf 131407411994831) (lf 119858847760436)))) (node (node (node (node (lf 13020446866) (lf 117660227125306) (lf 13020446866) (lf 13020446866)) (lf 1466419) (lf 990910679573217428) (lf 132507192107185)) (node (lf 963857191877664914) (lf 105016045559963) (lf 14832853197) (lf 140203706269886)) (node (lf 14966579351) (lf 14295867589) (lf 15369789635) (lf 3391803)) (node (lf 57727649128485) (lf 15906480325) (lf 131407411962027) (lf 3539315))) (node (node (node (lf 1543675923) (lf 2080894) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 1777753) (lf 1007715)) (node (lf 7969822190145161576596) (lf 12685107381) (lf 69825364451407) (lf 3178765)) (node (lf 15235063971) (lf 127007486173379) (lf 128108474425509) (lf 3375445)) (node (lf 10994736874783114616866) (lf 16040714443) (lf 15906726093) (lf 1245208))) (node (node (node (lf 46730922074131) (lf 123159932829786) (lf 46730922074131) (lf 46730922074131)) (lf 93696104703966975552176150) (lf 1843417) (lf 7986798679)) (node (lf 120409073868947) (lf 140200551866527) (lf 140202699612319) (lf 3211543)) (node (lf 99517413499043) (lf 14564335753) (lf 1071984270166999206) (lf 3318163)) (node (lf 11611234469) (lf 1080987069898670284) (lf 61030076833871) (lf 119858042454056))) (node (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 101717107974313) (lf 122610245001371) (lf 1933500)) (node (lf 14832345237) (lf 14161584323) (lf 1013431976714764448) (lf 3195179)) (node (lf 56628540137507) (lf 129207314768067) (lf 15638257833) (lf 3539303)) (node (lf 11879702695) (lf 14430134467) (lf 140203773452495) (lf 128654940913716)))) (node (node (node (node (lf 11275534473) (lf 126456320278586) (lf 11275534473) (lf 11275534473)) (lf 3557187603) (lf 1761367) (lf 1085498367919390896)) (node (lf 84628054252200188107210772) (lf 105015911276699) (lf 15101304989) (lf 3195139)) (node (lf 1297054836638056472) (lf 1026937276964839618) (lf 15504007331) (lf 3547567)) (node (lf 101716168335497) (lf 6376005711) (lf 1071986469458493610) (lf 3219847))) (node (node (node (lf 82814444134824463330082835) (lf 125358553464916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568025198314593337364) (lf 53332287332377) (lf 679987)) (node (lf 1269787) (lf 12685058205) (lf 123710025195735) (lf 3293453)) (node (lf 15235113123) (lf 14564253893) (lf 1062977070778040484) (lf 3490133)) (node (lf 129205167038635) (lf 8781650092566125297862) (lf 132507057823917) (lf 123155503644696))) (node (node (node (lf 10182981046451145187346) (lf 131956025983066) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 101717107859607) (lf 1794139) (lf 1900760)) (node (lf 1286173) (lf 1144019321196298414) (lf 8265145767599913156766) (lf 3522841)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 1908841) (lf 3490145)) (node (lf 12684992677) (lf 5704933443) (lf 140203907735787) (lf 128654135607336))) (node (node (node (lf 47830836371475) (lf 139654083887216) (lf 47830836371475) (lf 47830836371475)) (lf 12416639129) (lf 990912328639266970) (lf 70927023726655)) (node (lf 2214846487) (lf 15235342531) (lf 1859683) (lf 3375413)) (node (lf 100617059377319) (lf 5436448843) (lf 15638241449) (lf 3457387)) (node (lf 12819226795) (lf 8043744303020015894674) (lf 8855513644349823500462) (lf 1490998)))) (node (node (node (node (lf 1679533) (lf 1736788) (lf 1679533) (lf 1679533)) (lf 12282405043) (lf 103367511432038939215052822) (lf 1007733)) (node (lf 101715094462601) (lf 855787295844221082) (lf 1826911) (lf 3326211)) (node (lf 123156108132508) (lf 1468220762757849154) (lf 1876069) (lf 3211591)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 62129722712165) (lf 3408255))) (node (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 15101272279) (lf 1728691)) (node (lf 50031738707987) (lf 34638576148511) (lf 123710025162959) (lf 3260687)) (node (lf 55528088969251) (lf 15638077639) (lf 1892455) (lf 3424599)) (node (lf 837765199746654370) (lf 1513262256791076940) (lf 15906676909) (lf 131951596797976))) (node (node (node (lf 117110136283283) (lf 128657893703776) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552530070) (lf 104576584825607806998102042) (lf 8523833451)) (node (lf 4093911069) (lf 1597507) (lf 1843297) (lf 3277083)) (node (lf 1026915284316102818) (lf 1663051) (lf 62129454227497) (lf 3424613)) (node (lf 1433647) (lf 5839151123) (lf 132507192058031) (lf 102266661453876))) (node (node (lf 10256777031044749778962) (lf 833265998702641304) (lf 53332555817037) (lf 115457138711704186634616894)) (node (lf 4228112407) (lf 1613893) (lf 6778806307) (lf 3506485)) (node (lf 127005338427555) (lf 14027432139) (lf 1908905) (lf 3441009)) (node (lf 16040583343) (lf 102762089264516544363790356) (lf 1974385) (lf 123157516910646))))) (node (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 97318457409704) (lf 121510330785941) (lf 111225344864161882050265136)) (node (lf 100615985488019) (lf 94905178124558541550665754) (lf 123709890977997) (lf 17114710238)) (node (lf 12819095707) (lf 14295802051) (lf 7181459491) (lf 3473719)) (node (lf 1035927981128999074) (lf 14832771277) (lf 131407546245291) (lf 3424627))) (node (node (node (lf 1695919) (lf 1884262) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 972895731106496662) (lf 974947)) (node (lf 101715631349897) (lf 33539064504365) (lf 69825498701903) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 14430101703) (lf 107598678076773038304034852) (lf 3260747)) (node (lf 58827831894059) (lf 16040730831) (lf 15906726117) (lf 98966247473176))) (node (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 846777897163456660) (lf 15101272277) (lf 8523800679)) (node (lf 102815008776339) (lf 105015911309471) (lf 140202699612375) (lf 3178773)) (node (lf 55528894341157) (lf 15638077637) (lf 127008828350631) (lf 3391835)) (node (lf 3288703019) (lf 132506252353743) (lf 69826572574823) (lf 1376296))) (node (node (node (lf 954848893111279762) (lf 131956697071716) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772813337) (lf 121510733439131) (lf 8255135803)) (node (lf 12684894365) (lf 6644392003) (lf 123710025179345) (lf 3375401)) (node (lf 30239724216359) (lf 120410282221763) (lf 16175145191) (lf 3408231)) (node (lf 7449468967) (lf 14295916739) (lf 131407411994799) (lf 123157382692916)))) (node (node (node (node (lf 1122313) (lf 119859250413626) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 972894631594852500) (lf 132507057856721)) (node (lf 963870386419851410) (lf 103916399648923) (lf 14832853149) (lf 70927023743073)) (node (lf 14966841503) (lf 15369609413) (lf 15369789603) (lf 3440955)) (node (lf 89464347826477860678582308) (lf 15906611405) (lf 129207851638955) (lf 3252619))) (node (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 53332287348821) (lf 1007699)) (node (lf 7969822186296669536392) (lf 12685107373) (lf 69825364451359) (lf 3195149)) (node (lf 11476983971) (lf 127008023044291) (lf 130307766132933) (lf 3391829)) (node (lf 102816082665643) (lf 14966972615) (lf 15906726061) (lf 116558433779736))) (node (node (node (lf 46732801122323) (lf 125358956118106) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407757334) (lf 15101272217) (lf 7986798647)) (node (lf 837756402579759250) (lf 140200551833775) (lf 140202699579599) (lf 3227927)) (node (lf 125905692565667) (lf 15638077577) (lf 1044962122311188646) (lf 3375457)) (node (lf 12684992683) (lf 1728595) (lf 69826438291535) (lf 123156577386536))) (node (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 999920078253867210) (lf 1802428)) (node (lf 14832607389) (lf 15235326147) (lf 1013431976714698912) (lf 3244331)) (node (lf 56628540203047) (lf 981897982156300482) (lf 16175145189) (lf 3359083)) (node (lf 12819243183) (lf 14430134419) (lf 140203773452463) (lf 131953475846196)))) (node (node (node (node (lf 147339658756124) (lf 128655343566906) (lf 147339658756124) (lf 147339658756124)) (lf 3959873587) (lf 103367511432038939215151174) (lf 1085498367650955440)) (node (lf 84628054252196339615170568) (lf 105015911211163) (lf 14832804045) (lf 3219847)) (node (lf 123705863954585) (lf 1630279) (lf 15772442819) (lf 3178821)) (node (lf 101716705222821) (lf 7449747535) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 93091568007182266614972436) (lf 14564384981) (lf 111830139851395718072385586)) (node (lf 50029859676187) (lf 851282596235411612) (lf 123710025195727) (lf 3162383)) (node (lf 8338730055520019054755) (lf 15637995717) (lf 1044961022799544484) (lf 3539285)) (node (lf 102816082649251) (lf 1712209) (lf 16175177933) (lf 125354526933016))) (node (node (node (lf 117108257235091) (lf 139652607492186) (lf 117108257235091) (lf 117108257235091)) (lf 105015642841239) (lf 50033349713947) (lf 1900728)) (node (lf 2214830107) (lf 1144019321196298398) (lf 9371954918371161194654) (lf 3162395)) (node (lf 125906229469349) (lf 1044953874094915720) (lf 62129454243941) (lf 3514795)) (node (lf 15906218149) (lf 5704933395) (lf 132507192090799) (lf 131952670539816))) (node (node (lf 47832446984211) (lf 12416622761) (lf 999919527894007962) (lf 69826438225983)) (node (lf 4228128799) (lf 14161633475) (lf 6913040483) (lf 3391797)) (node (lf 127005338443943) (lf 5167996997) (lf 15638241449) (lf 3285391)) (node (lf 16040452267) (lf 1744981) (lf 9372026984762365821102) (lf 116560447045686)))) (node (node (node (node (lf 13691617436) (lf 1753174) (lf 13691617436) (lf 13691617436)) (lf 12550840499) (lf 122609976631447) (lf 958563)) (node (lf 119309428007063) (lf 855787295844155546) (lf 53332690034775) (lf 3350935)) (node (lf 123156108132504) (lf 1468229558850871362) (lf 107598678076773038304280644) (lf 3227975)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 59930565189677) (lf 3441023))) (node (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 15101272279) (lf 15168323762)) (node (lf 10404224882845128286226) (lf 69823216705591) (lf 140202833862871) (lf 3293455)) (node (lf 55528894275619) (lf 15638143175) (lf 108203214782563847118798918) (lf 3473751)) (node (lf 1053937981860438178) (lf 1513271052884099148) (lf 8855504637150434525356) (lf 139648178307096))) (node (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 828762948696850582) (lf 122610379350227) (lf 8523833435)) (node (lf 10537361557) (lf 4765294659) (lf 106390194929471084095537232) (lf 3178785)) (node (lf 1026919682362613922) (lf 58829979623499) (lf 132506789404901) (lf 3457381)) (node (lf 3288719403) (lf 6107586627) (lf 140203907735759) (lf 1474612))) (node (node (lf 10256777044239291965458) (lf 1531963) (lf 53332555816989) (lf 115457138711704186097745982)) (node (lf 10805829787) (lf 55531042021443) (lf 7181492323) (lf 3522869)) (node (lf 127005875298467) (lf 13758980293) (lf 61030076801099) (lf 3457393)) (node (lf 8781505959783715651750) (lf 102762974726248130400632852) (lf 62129856946225) (lf 125356540198966))))) (node (node (node (node (node (lf 1597587) (lf 1523770) (lf 1597587) (lf 1597587)) (lf 131953275027624) (lf 121510330671253) (lf 111225898279995991998988336)) (node (lf 118209782145171) (lf 94905178115550791936065562) (lf 15101305051) (lf 17114710206)) (node (lf 14966579355) (lf 15369543875) (lf 15504023779) (lf 3506487)) (node (lf 1035927981531652258) (lf 15906513101) (lf 130307900334251) (lf 3473779))) (node (node (node (lf 13825851550) (lf 1917034) (lf 13825851550) (lf 13825851550)) (lf 12282388627) (lf 999917878962077846) (lf 974931)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 69825498701855) (lf 3383707)) (node (lf 11208532131) (lf 15503843527) (lf 130307766132963) (lf 3211601)) (node (lf 58827831861283) (lf 13893198023) (lf 130307900350669) (lf 100065759117336))) (node (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93696104730989123407855654) (lf 1777877) (lf 8523800663)) (node (lf 120407194820755) (lf 140200551866551) (lf 122610245099679) (lf 3277077)) (node (lf 99517145063587) (lf 15638143173) (lf 131407143297191) (lf 3440987)) (node (lf 4094042157) (lf 15101206733) (lf 69826572574767) (lf 116559507521576))) (node (node (node (lf 954862087519248530) (lf 139653278580836) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 121510733373595) (lf 15906611389)) (node (lf 14832378013) (lf 13356277955) (lf 123709890961617) (lf 3408169)) (node (lf 56628003282983) (lf 129207314784459) (lf 1908967) (lf 3424615)) (node (lf 7449600047) (lf 14295916691) (lf 140203773485263) (lf 125356405981236)))) (node (node (node (node (lf 17717067785) (lf 123157785346106) (lf 17717067785) (lf 17717067785)) (lf 3959857203) (lf 990909030104334484) (lf 1085498367919587536)) (node (lf 1253401) (lf 103916399583387) (lf 15101305045) (lf 3162371)) (node (lf 8191210140627843104918) (lf 15369674949) (lf 15772475619) (lf 3309885)) (node (lf 89464347826474012186542088) (lf 5436465227) (lf 1071986469458690250) (lf 3449251))) (node (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 48934106603545) (lf 1007667)) (node (lf 7969822190145161576584) (lf 12685107357) (lf 69825364418639) (lf 3244301)) (node (lf 12013854883) (lf 127008023109831) (lf 128108474179749) (lf 3424597)) (node (lf 102815948431523) (lf 16040714439) (lf 16175177957) (lf 117657945423896))) (node (node (node (lf 46732801155093) (lf 126458467762266) (lf 46732801155093) (lf 46732801155093)) (lf 101717107957927) (lf 15101272217) (lf 7986667575)) (node (lf 981871590655615122) (lf 140200551833759) (lf 140202699579551) (lf 3277079)) (node (lf 125906229436579) (lf 1044953874766020804) (lf 1071984270166769830) (lf 3408225)) (node (lf 15906218155) (lf 5839167571) (lf 69826438291503) (lf 125355600674856))) (node (node (node (lf 47830836387863) (lf 131957099724906) (lf 47830836387863) (lf 47830836387863)) (lf 12416639157) (lf 999920078253867162) (lf 15839494332)) (node (lf 1302559) (lf 13624729795) (lf 1013431976446263456) (lf 3309867)) (node (lf 100616656707747) (lf 1053955576194228418) (lf 16175145189) (lf 3391851)) (node (lf 16040468655) (lf 14698569923) (lf 9372026984762366017742) (lf 139650057355316)))) (node (node (node (node (lf 1417373) (lf 131953878499386) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 103367511432038939215151126) (lf 1085497268139327664)) (node (lf 88520954929301) (lf 102816351084699) (lf 14832803997) (lf 3227907)) (node (lf 123705863938201) (lf 56630687883331) (lf 15772442787) (lf 3342661)) (node (lf 101716705222793) (lf 5302214727) (lf 1071985919098699946) (lf 3359103))) (node (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (lf 93091568025196665124454420) (lf 14564384981) (lf 1859795)) (node (lf 50031738724379) (lf 1564735) (lf 140202833862875) (lf 3211535)) (node (lf 1351717) (lf 13356277897) (lf 1062975421309026468) (lf 3359063)) (node (lf 129205167055019) (lf 62128917192783) (lf 16175177901) (lf 126454038577176))) (node (node (node (lf 99516339626131) (lf 125359358771296) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 104576584825608357357961290) (lf 1769656)) (node (lf 1946378261) (lf 1144019321196232862) (lf 9371954918371161129118) (lf 3195163)) (node (lf 125906229502117) (lf 1044953874766020744) (lf 57731273498665) (lf 3375461)) (node (lf 15906349229) (lf 6107619411) (lf 140203907735783) (lf 139649252048936))) (node (node (lf 47832447049751) (lf 12416622745) (lf 1810525) (lf 115457138711704186634747998)) (node (lf 2080595991) (lf 15235375299) (lf 7181475939) (lf 3424565)) (node (lf 127005875314855) (lf 5436448837) (lf 1974505) (lf 3375473)) (node (lf 12819226791) (lf 46734814781461) (lf 9372026984762097385646) (lf 117659958689846)))) (node (node (node (node (lf 148439304618014) (lf 1785946) (lf 148439304618014) (lf 148439304618014)) (lf 12148170915) (lf 122609976533143) (lf 958547)) (node (lf 101715631349909) (lf 846779546229620890) (lf 69825498701915) (lf 3416479)) (node (lf 123156108116120) (lf 13893165251) (lf 107598678076773038304280612) (lf 3342663)) (node (lf 1400875) (lf 14027448523) (lf 62129722662989) (lf 3473791))) (node (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 846777897163571348) (lf 1777879) (lf 7852564565)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 140202833862863) (lf 3326223)) (node (lf 29140078370853) (lf 14564253833) (lf 108203214782563847118798886) (lf 3490135)) (node (lf 1053944579064430763) (lf 14027448525) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 117108525703317) (lf 139653010145376) (lf 117108525703317) (lf 117108525703317)) (lf 855784546461073558) (lf 122610379350219) (lf 8523833403)) (node (lf 12684861595) (lf 6644342851) (lf 106390194929471084095537184) (lf 3277089)) (node (lf 1026919682631073957) (lf 58829979639883) (lf 15638257893) (lf 3506533)) (node (lf 4228259887) (lf 6107586579) (lf 140203907735727) (lf 116560312827956))) (node (node (lf 100615582834835) (lf 34638710399019) (lf 51133398294605) (lf 115457138711701987074490430)) (node (lf 12819112095) (lf 55531042086981) (lf 6913024067) (lf 3359031)) (node (lf 127005875364007) (lf 14832738507) (lf 109412288176133265261609034) (lf 3482023)) (node (lf 62125695672361) (lf 102762974708232082422267924) (lf 70926084202545) (lf 126456051843126))))) (node (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 131953275011240) (lf 990910679573217476) (lf 132507192107217)) (node (lf 819742003801809042) (lf 105016045559987) (lf 14832853205) (lf 17114579134)) (node (lf 12819095703) (lf 125908377182403) (lf 15772459235) (lf 3522871)) (node (lf 1384489) (lf 14832738501) (lf 131407411962059) (lf 3506547))) (node (node (node (lf 1204243) (lf 1966192) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 999917328870719638) (lf 974899)) (node (lf 7969714099905612644488) (lf 1423171021246398492) (lf 69825364451415) (lf 3227913)) (node (lf 11476967587) (lf 15503909063) (lf 128108474425541) (lf 3342673)) (node (lf 10994520702001000833058) (lf 14966972619) (lf 130307900350637) (lf 102264782405656))) (node (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 93696104730989123407855638) (lf 14564368537) (lf 8523800631)) (node (lf 120409073901723) (lf 140200551866543) (lf 140202699612367) (lf 3162391)) (node (lf 125905424130211) (lf 15638143185) (lf 1071984270166999238) (lf 3490139)) (node (lf 7315267629) (lf 16175079633) (lf 69826438324327) (lf 117659019165736))) (node (node (node (lf 954862087519273109) (lf 128658296356966) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339638497305) (lf 122610245066907) (lf 1933532)) (node (lf 12684861589) (lf 13624713411) (lf 1013431976714764496) (lf 3457321)) (node (lf 56628540153895) (lf 120410416439491) (lf 15638257833) (lf 3457383)) (node (lf 11879702699) (lf 14698602707) (lf 140203773485231) (lf 126455917625396)))) (node (node (node (node (lf 11342651529) (lf 125356808634426) (lf 11342651529) (lf 11342651529)) (lf 3557187619) (lf 990910679573102740) (lf 1085498367919587504)) (node (lf 18143619768341) (lf 105015911276715) (lf 15101305037) (lf 3187075)) (node (lf 53328528777241) (lf 125908377247941) (lf 15504007363) (lf 3350935)) (node (lf 101716168335525) (lf 5436465223) (lf 1071986469458690218) (lf 3187075))) (node (node (node (lf 3422773267) (lf 123159530176596) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337380) (lf 53332287348761) (lf 811091)) (node (lf 7969822190145161560200) (lf 12685058221) (lf 69825364418591) (lf 3260685)) (node (lf 15235080355) (lf 1035945575865442498) (lf 1062977070778040516) (lf 3473749)) (node (lf 129204227498147) (lf 16040845519) (lf 132507057823949) (lf 119856968712216))) (node (node (node (lf 46732801187861) (lf 128657491050586) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091751) (lf 1777817) (lf 15638143161)) (node (lf 981886983818403986) (lf 860289795624386718) (lf 9371954918371161194702) (lf 3490073)) (node (lf 99517413531813) (lf 972891882010476680) (lf 1071983720075411622) (lf 3440993)) (node (lf 12685025453) (lf 6107603027) (lf 132507192090855) (lf 126455112319016))) (node (node (node (lf 47832447000599) (lf 139653681234026) (lf 47832447000599) (lf 47832447000599)) (lf 12416639145) (lf 999920078253801626) (lf 2089087)) (node (lf 2214846491) (lf 14161600707) (lf 1013430876934635680) (lf 3211569)) (node (lf 127004935774371) (lf 1053962173398221003) (lf 1908965) (lf 3441003)) (node (lf 11745452199) (lf 14698569875) (lf 9372026984762366017710) (lf 102266795671606)))) (node (node (node (node (lf 1679517) (lf 139650460008506) (lf 1679517) (lf 1679517)) (lf 3959840787) (lf 103367511405016791359471638) (lf 974965)) (node (lf 101715631349911) (lf 855787295844221098) (lf 8265136760400524181660) (lf 3293443)) (node (lf 88521290514584) (lf 56630687948871) (lf 8634112179769926238370) (lf 3162439)) (node (lf 8560118009301034123428) (lf 7449731147) (lf 1941613) (lf 3383707))) (node (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 101716973740197) (lf 119311441764505) (lf 1859763)) (node (lf 50031738740763) (lf 34638576148527) (lf 123710025195679) (lf 3244303)) (node (lf 29139809902627) (lf 14564335815) (lf 1062977070777794724) (lf 3408215)) (node (lf 129205167022243) (lf 62128917192781) (lf 15906676941) (lf 128653061865496))) (node (node (node (lf 117108525670547) (lf 126458870415456) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552530086) (lf 104576584825608357357961242) (lf 15571026104)) (node (lf 2214830101) (lf 1144019320927797406) (lf 9371954918370892693662) (lf 3244315)) (node (lf 810742502202319010) (lf 1044953874766004360) (lf 62129454243881) (lf 3391845)) (node (lf 8707709976289488486564) (lf 5839151171) (lf 132507192058063) (lf 100067638165556))) (node (node (lf 10256632915856673923090) (lf 12416524441) (lf 53332555817045) (lf 115457138711704186634747966)) (node (lf 4228112411) (lf 8338874188302428700867) (lf 6778806339) (lf 3473717)) (node (lf 100617059360931) (lf 6241755205) (lf 16175145129) (lf 3408241)) (node (lf 16040452263) (lf 102762974726248130400632900) (lf 9372022478413690945710) (lf 119858981978166)))) (node (node (node (node (lf 1433759) (lf 1835104) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 999917878962176198) (lf 958515)) (node (lf 101715094446217) (lf 855786745484361882) (lf 69825498701911) (lf 3482023)) (node (lf 1335331) (lf 14430036163) (lf 107598382910851810972958756) (lf 3162443)) (node (lf 58827831877675) (lf 14027448519) (lf 62129722662957) (lf 3506559))) (node (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (lf 828761849185206420) (lf 14564384921) (lf 7852564533)) (node (lf 102814874558611) (lf 69823216705567) (lf 140202833862815) (lf 3490067)) (node (lf 55528357437477) (lf 15637995657) (lf 131407277777095) (lf 3539287)) (node (lf 1053944579064422562) (lf 15101206735) (lf 62129856929895) (lf 100066832859176))) (node (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 122610379350171) (lf 8255266907)) (node (lf 14832345243) (lf 5033746499) (lf 106390194929471084095471648) (lf 3457315)) (node (lf 1368103) (lf 58829979607107) (lf 15638257893) (lf 3539301)) (node (lf 7449485359) (lf 14430150867) (lf 140203773485287) (lf 117659824472116))) (node (node (lf 118207768879251) (lf 34638710399003) (lf 53332555767885) (lf 115457101795695841518534718)) (node (lf 14966595743) (lf 1459221259950268482) (lf 6913024035) (lf 3408183)) (node (lf 819750800968704162) (lf 15906480331) (lf 109412288176133265261609002) (lf 3359091)) (node (lf 1369121227842879528) (lf 102762974726248130400518164) (lf 111225898279995991999184976) (lf 128655075131446))))))
set_option maxRecDepth 524288 in
private def p1822003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x285643586451081284e0bd825c9423005c00a85ba941f0f84243866b12e2283623581d501ba232400d42d3864a152a168c2d3003e0b424c6c5111319282e16188ca94131254249801a92d7123c4b54a07802e00641594a0584e21952501c10b05a92806215899a93ff08fc11d89fd81ce018a4fdc57712151e063c08632840308042ee861293f315ac29b49f7841a082c3f749f58c8218fc41849f387be10d420449f1859a133434348f7828223dc4a749ef820e109a179c46d08de0bcc1b649a389e613d443349818c9a26044d1899e8d671e3c35948f791ee08ba4f6c2e706d927ae31989a3082527a6106822e93cf0fdc3ad852093a719244e949e5841622d2396c78d0e59278e110863a8eb31e343ac49c38866270a4f0c701048d1c1e38887069313001401d898893bf196433b458b8b160a7a4eec0410195276e2ef868293b3086431d49d7828208ca4eac5d50d05274e209853b02d61cea4e8c22b0c75273e2a98643127626ac33c49cd935619d24e5c5650cad1dee3be877a91fb0f7c20f47318e6223f411849c78b32271a4e4c003000e0fc24e3c4f50a39271612388bb04891ade35b801c8ea31d4c3a849c387be22023cac0050192262214ac63906d2223c14a84728eeb1e543cb87749383086c14c49bf8b7e13ec29d49bd8b2e19a24ddc04705f2102a4dcc9a50c75253e31f814111b11bf64a786fc936f15d447449978cb2265a4dac5970a351c6e38d801c93670c9c2b2843d06a926c60268232935f059c29e469d82ce18cc29e869d0f0126b63cd87018f1a1c024d5c79b0ecb1e343b249a98aca19424d3c50d0b19028639e87530e09026e050809b0089269600180050a2d268e39b87930f01267e326899e934319044bd499f80de10524ccc99904612676150822e93370f341fb49998e6a1bc24cbc5c10ce926561f780ca932709bc12d4991879a0fea4c7c17b0a9d26360bd854a93171214335498986da11ca4c3c26d043208ea4c2c5c70a79260e2b0865293031984109863292ff0c4c1a846918f221a4235ac6b5003925f603782489247013449146a98d52004a4bdc3cd12f301341fd49039206146a347c2f906a11a36347868c92ef0134118419f833e069422b8455016a25d605c835f06b6222a38fc78f0e3d25ce173837b062125c61f0846c807b00f4043496f91920daa4b6c38b12d7124400d4969870e0c424b3c5d90c25259628285329147122c45145db87520e7430943c18bb60f043094963864a151a4b0c3050a65257e0bd825a92bb0aec49b495b83a2006a4acc2750ca5255e286854692ab113c32b49538882195a2e8c5d10d0525462b78656929f1e5c3aa494d889e1af24a5c8e508251ce63c687388e6b1e5c39a4949889e195235ec2750ca90e4e363878f0db50e461c883928d37007434d86bc928f10f44a2c25f0ca9172e32185cb0ce9250e13686569283032414f45af8b5e006a49fc26f0af2195a49ec30d0a5d24ae2d9892a9277170c291c4f30a75147e28f861b0a4524e611082c5053124de24f86450cf124d626589338bd21a0a498c3270a8d24be0fa8024925b10f448a46a58d4a1e521c9c3930ce91bce3c986f28eaf1e4c3ab492b8b6a006a367c7530d9d24a62ba86508da71e3c36943ff88ea0a8433543f987f218741ff46d58f221b52493c36908e1249613684490ca9248e1e683fc8dcf086413682588d3f1a7c37349218c661bc43cb877e923f12ec343491d886a238248dc5b900352466282855d0a8d245e21a8656922b09b432a4913886a1942488c3270845243e2b3890a921b221c378490b84e6194a484c57911f51a7634e876291f315e447c49078af21942482c26f0df521d619088748df715e432946a38d461bea350c6a10e61240e1fe875b8eb61df43974901846623fe39888fd8ea61be2395c7930e5523ee21e865691f309cc32b48f7916e1bda21dc43b0ca123d63cb879491e7130c21348f18aa223a2477c55d0ca123b62d1866891d7111432848e9887a19421cdc31708260e6c29d48e7882619fc472c7390f1a1e6a38dc6b70f161c6a471c44511c315bc32848df843209b412d48dd8ac219423b0c7970ec1236e1c3801a91b313cc28e48d7889a1952464c37d119123561ef84350841076e0ed81a691970eb446548d38bd60eb401248d1836e1652467c4f50b3215fa466c16f0ace152a3b5c7970ed5232e0fc80248dc71d843cb86e291930dfc33348c78c720a2c23648c583560a6a461c2c9058e0092460c5110c7522fe285863a917b176c34148bb80ea01cc0b447678e0605ae3be876682d305a40b5887d90fa000245cc0c908d922de34f875a916b01bc12348b382ce0912458c6a50e6922be2638024915b143431d46a58d4a1ca2455c5510ca122260008143111122a623888a787de22961f680089147122400d48a1855a221244fc2ad0556006a44ec2270452002244dc58f0b2a07541bf801a9133221433448978182221244ac3650035224e2f280248d6b1ad4355c0130d271a4c35548918b7e14f2346c68d0001223e28983690b25223628a800891170004444c0130d1a1e3c35448878f2e1bf2442c5ab0b52006a43ac63710e9220e32382bb0ced2206193841e90ff0c741b382f690fb007434887910d6921ee35a801c90f30bac173858c90ef0204211487582ea152a439c145047d) (ReplayFast.packedGroup 6 0x294e27984f50f9e177c3e84723879a0fec1fb804d05f61e8422786550ca2097c13885650f7e27143e743bb89e613d452c40d781ae0eea2cdc20d0e850eee525880d100e205c40787d91016202423b842b149e19e41dd83cf0f361cac3a087391402264422b845505f6013c025869a81af2064525881b14f60f3406b88531092212c3e487e10cf210ac0a0879914d629a206bc3cd01ae21543f2886508ee10ac10686790f361e6439687390d821d041fb899108260b8422a8373009629e206bca77079a1c8c3f687bd0fc619e423b879b0f321e7c39687390e821d441fb89910826105422a84dd05fa0bec06b80290b351c8e391867910ba0e4c3ea4723841a0f343cd87990e5a1ce4360874108261c8c23b8455072a29c2391c7cb02821c8a079c68701e51c9e388876b0e3b067c2bf40f3949629544068807102e203c3ec880b101211dc52783cf0c8a10ac1dd872b0e820fdc4c8845708aa0bec027804b0d361b8439a879f0e9619e433a84dd01e60e5c0f28a5301751a6e209841514fa03d43a180bb041e1a5436b43bb900e2034215864510160f3c52784770e6e1d343cc8413082a136c26e86790cea0e3c07881e50d361ab438e87270db22a2422b87450e5a0fdc54382fd0b860eea544c0f1005a034c05d4a87900e202c1e7880d08ee0fdc17d831a94ab2a0c52a4a85907219144154a83903619144144a818aca29fe138865294ab29ec52a87da8b371d5c1ca8a7d0e86085434a8a730e42004c2aa83610b361d2253ec4f309f229ca53dc65d0cc6214a52ac81914aa208253cc3950e2f0bfc38987170d1a13fc18d4a55903a1f0c52a881b14ef10ac40f4a658e861e6252aca4b10360e4c40f4723841a1cac379874309e613dc27c88570e46097c5364723841a08cc4f4804f00960a8415186950cd6004c23a8a6487270f3c10684770e461cdc3a68413082a136c26e838f01e2295413082670726115c3a2872d14e21b021c9c0f1016a02e4088839300ed29561c78141079e29dc27b84f914e21ca439987110d46115c22a89e9016a02e41b88a5494e313e427b84f31322012c5384a7782820f3c10686c10dbe18cc3a286a10d46115c22a899113d202d41b8804d0546044453ac6990db91c8e23b83cf041a1cac3a0874307ee264422b845509e613dc27c84f505fa013c026804b016e29cc20987350e96136c26e838d02220d8439186dc94e70e54538c31b00021c72537c20d0e8629a4279825f108229b62b2865294d7097c13389490f5d29a6106872b0de61d0c11989e909ee13e4027804b05461a343548a6788fe299617e83f694c70d8434a872094c31f8c52fc7e109361f7a52ec82f105a126c4154a5b89e613d452b849b14b3215c2ef885894af210c2ef884087231ec41c887ae94ab0a8c4454391879e11dc26d84dd07221ab436e811101a6035c22b83fb0e5a1d12529c6d510f5294651d8a4f8cba196c4054a4d8cba28ea525ca4b149a2124253883c949b127424f883a94972174423849b10a529261098244948f0e841d58354948b0024178842294871f0c2ac88268b6306dc2d843b5876e0ed435a441980de1062187c30f0a6929060f981f7026528fe01183a70ee716543b981b88ac7158c2a3498589f6190c4c24a3b9476201251ec2bb0fe128ee51387f0947304140654a3789ea146a513c647057619e249dc01f09ad23de28a84d3843a18ea267c4d30042133a3cbc10901111e4e315862d082a028412447918a1e151a3c7c21d0c7604a411d478d847a090c10e81588f171ebc03787f68f13102c07484068f0f021412c4753824e1d4a3c2c5530f9d1e0e11f823d03a205623c0c141045d1dfe1b482f68efb11144a847738b1a07342ca47538392055a3a4c13f11b11d1e2aa88f68e1f154c49d40018e1e000200ec74900391a5e3a486968d5b1dcc35646998ee61a62391c7730e451a563c586948d971e2c36546a78f161a9a374c7910dd11b1e3c786c68d831e3436047438f261e023a0c7930e851c263c987088d7f1e5c35f47118f2e1d0235cc7110d7100c638880308da31c4436846af8ea61aba39ec7530e8d1b863a9873c82471df409146338f1218ca36fc7870c651b063c186328d7f1dfc31946bb8f0a18ca091c6df02451ae6370812280631b0401846af8d7e00c200ec6bb00391ab635c801c80271ab400946998d5e004a000c69900011a5e34b80008d2b1a5400048d18a2a23424e2c64b1389067e330819e91ef18fc47b49e78c7a279a1cdc649073526e602089b893130fbc4c4479587de1e5249dc6431275257632e895c92ab09dc4aa4a1d8aa62872509c2231425253e13b8a26919b15544a748838cba220a0edc5111199070e0e181da93db0dec4f64a358ae2195a519c221143528c630783a30c2928be1f3841e8ee31df43b840af801e02ba37ac78d0de91db63c9876c945b037c14c4a2b820a0a62377c1b1052d1ace359801c8d6307340dd469380261d2435846918d2200020ffc1ff00261a4c37749558af22552052c00f014928a6096812b052d1dd63ba8600944f003c22780ac944b171c33a4a23836e0a5a510c3e70c75287e1ea882c91370c2c29745b1853e0a5c06e889a8b5f16c42d749b9808626e238bc78f0e2d287627986430b8614f250dc17504ad286644187f0942f285c323864d108d285e3fa86451005)) (q (ReplayFast.packedGroup 6 0x1f0c34c82bd0cea1e6c37a86d50eb2083451e81890c0b27a41508a6283131e743bd8141104229942cb85ad104e0ed42ff81890c0929963cd86f50cd2199c150847504620b84026881b14b71ea436dc44101711a6622887c30cea1e6c3cc87090dea1b541068a65054227a411882830282012c02680bd0db21b4c36d81110f3e1d4434c847f09ba10a452d4a658f8619d43cd875914c719ac528866894af113c4d44a518b2e122c4518885125616e44128827104213d40a085590a3928e61e885010d811ba61e684148dab0834152804f046106a636a86e903520a1401580bc941f14142ad85308a3f050428f472380521c8c40c4a0d8cd6199c506846c8e4709ec38bc4870cd6199c0ea83e1141e18bc073801b119211c401a8a388c5f0f8424385cf888a1022014c0290fb515ee33481d102ad11e62e78546805300a440f427f885226a2014c8290e4600a413f87c287eb120423f86aa872308cc31783f50a4109fe53d847914ae207453d86750b7a19e415e82bf041a09ec40c83cf08ee294413f8a5b085211043d983910e2e1d3c3a687b70d821d042bd845484ff11dc1e7820d04ce01344bc87290e661c44351845704fe08c2528c141087a2942530c2671201294632a825f120202e45284901809a24044bc447994ae11e440e49bd887a2382478c3d107a61a3223cc79b0e5a23c423c89bd079e11dc4bc843d14b7194405c8a53928e1acc3f849bd906220d42b7871288f310f4106865110320f3c23c89479042157441148f1928e05043cd86f513d20a8452988f11379294e21e838e937b1e6c3ac89bd0a3925e621889788e47207c3ed88290e4600a452987c294b3209452ac6690cd612544424a539042295c5298a5494af127440e4a5594f629544118435135129562798539028208341ef84351226195412f89bb0f3215d43614a538aa2244a4ddc7570de614844dd8232944f0204210494987b61d0a48ec16502c221f2425c08104b11c8e48e80288d8b168c362871f9412199a38dc16713091b162dc85070cd207440e585350b1e164c18383a912dd1b0e1cc8674805300a436186c485c310ac1e6879b0f3e1cb439c82e10d811c5e28385a30b1a1c56333866911921b72362c829103615bc3ed8713149629ec10686c5085226a438a83cd0856216423c88568e2b20b4419883507aa11e2362c81d103e08343898a4b14f60f54362847910491c4e28385a30cce19a429783870dbb03ac24b46c587aa292c53d88231352113c36e87370e561b1236ec82307aa104c18989190b7a19d43cd872d0d8b1ea436288188d8f239433a46c5809a11dc1fd46c391c600a2359ca27057609840b389ad14911a6e15d824688f313ec2e3874307771e6433a439990460e4e2e18826863716b429740d78a0a14ba014c821099e09ec06b8a4b10362074014842907aa0e4c3f1842f0f4626a43f384f3140a1fb453d87d70636084c532439388520f5440f842f1052083453d80b906361e6c360838f89e60e364d48822863709ec52840b98caa09c43d440298052207a03bc447140900a601487da80a302e444540298f8629ec0288029041a0f5418d807709f213dc27983d50f361e6439c87410826115c22a80b914e500a610683d500520c6e3a1879900ef19e4414402988ea20a427c84f7028208341ea89370f361e6437a87390e12105433582a1046a27a4141802904c2099c05b86910d9201da028c141041a0f541f98a7b06361afc36f874313d61d2c37886e10e7a1e6420a882901f20af433a83990d5a1acc36286dd00a2115c26e80b507190146106847b08f21aa4151823513d200a41338050863713e427b8141041a0f541f98a7b06361bcc3a0838f08ae02d405c827f046a27a413380510d1a1b0a1c7c475028219ac15089e904be099c32a84470f510e3613f811104ce27a218dc3d50e6e10542098a7b01f21e6427b84f301e621ac091c445135103ce15e867507321c6c18d40d781e60ad406b812310090dce3a084570d36115217fc2cd0049058e13889488247048c52e82ff05c6058a17fc855107e126c425416394c2083415a816305fe1f1c41d883d0d0605041e7847714b629bc35f86ff0e521c8a17fc81f09362072091c12305c7198c40e42e18ea2104c38b84da82470ad409182e110622154215883e85c320640b1c81b08520f34215842d0f961f8c3d88683041a195432883bb04be09c42b287430ff2215c37f88b282470e4c41887cd10aa1f9441f884b0d0611dc10683cd02461cac3a0874307f60fdc22a82e300960dcc0b184130e6a1d2c26d838d05c2295442f42e18bbe21840d0c50300030bfc000871482c711dc1fb837307f6012c171839514a5048e1e6820d08ee1cdc3a68413082a136c26e838f01e20b8435f86df0d761ca439e83fb07ee1154026804b05b60dd417f87130d8e1c7c359868d00ee0d840b181370342048a170c47709b60e3c17087170e521c4422b845501720dc4529ca5314ab13fc27d8a6294a70b8442f85df10c2140c539471785c20e3c1fd83f700960dd438b439390320ad41c987c710761f7c41e868302820f3c106847714de1bfc39187290d7e13cc27a8a568e470fec02687ad089e1954328825f04e215943fa88b310810e4e40e82b5103e1f6c23b83cd041a0e4c3418a530e861b7c4f586ff0e9a1a8426d838f0e45) (q (ReplayFast.packedGroup 6 0xf344cf88b112f1169e1d384708b4b169c2d2801a94fb0bbc1cf832e94f30c5418b887c94df0abc158801a91b719a433382af0562236a4adc6690cce14c4075895a93af0aac15689d693c31c1c31949d79412006c4e3c3890ccd264638b84870cd6199c15582ad128b0e2400d48ff879a10b44c843fd879a10b4026873107f90f1e1e384ee91230a640e5829e8d63270414e81f10d6122260a985308b8b18fc27a85c5138d025624686670cd6075404a801b070a03fe27384ef01fe045a04ac0e301ce02523b9c2c5052d1b462e2851a8d9304ec44444798a1a11e234cc26d04ad12ae11888ff07f512a60808086871f13ec448438d8c6e1dca15fc3cf08ad0af6368873e80f301e43e140b98d421b7a04ac48d081e13bc1a1865080f300a41c68449104e126432e820d04f629e453e894500f21bc440e881b11c2208404a8819079e0e3c35f4095891a29bc46a80b9012a13a205cc48d14de2354274803301c2018203cca7d103a12a425588e113ae20641e7820d0cba20840a085590d3208cc364887b057e01340258079057a02e43cd89e10fe1275e106881b1042275c5374a7d894e207253cc48509d2199c3358a7581c629ce0ea82b2947715644e349e9854227a21c6c0290892209c32e827b11c220840a08559071a02e451d87f10f3609843ac86f5138e27a441282a114e32264248866a871b209c47088210ab2050432e820d04ce0e343cd87590dea271c4f482330542013452c8818871b19d42e1838c938f05044e346d58892238234cc141041a1a6436a82330d56012c28f84f70b8b22dc35d42bd8cba0af42e28676923716dc48d4a6f891a0f7c2044a6b891a19aa2cec4fb0e85147e17e859d0a3d1dee282877a932301341fe408f8e721cb4374808f132113fe0b38a4882c313fc0b0853c8d4f1a9c0094951889e2542534c56f0a6125de133897694cb0f7c1f08a4a94c70f5c2094a61879a104a38cc56512610c6638c83189397113c4e54881887a22023a5c7110e95296e1cf83c894a711141ec48f191e211aa528c5350ea6164a488c3ef044a18ea088c47b122103c626e84db01e204441db8a7493af011c4eb4a39875613524a5c223128f145431d4911816a115a47ac105008923c608284709107036c01a80608ef7157c49847238b4619b215fc2bf057a21ea34dc2130d351c2e1ef840a8df30c3429b43d9861a101a016c3d9005a105236dc04b04691b5e1f38441144d1b361e9804b07f5172e0b586ba895b12b44a585ca805300a43ed46cb8fd217043f544f98cd619a42dc88a289ef13e427b86908d67127c37440298052207a03dc5070a6100a6391802900f619ce32e882880f701ec41444a5889e23821e8c3cd108d078e398899083bf1afc3aa851c83131104502413d916e1472079c43f122102f60ef81e3031501ee3e1807b04c2099c05e40ef889e1eca05ec13d0fe101ee3e1807b017a08340778499093e19cc07981890e160f4433582a1050602c423683e710350f4624583d081e709ec2de86690cce122c15981cf039603cc2de88270b82170c41288230a1a163a079c5750c1d03be3e180bd01de06243cd83d1091603cc252882081e719ac15089e90de21cd43e181890f3619e415f8597041a1d1c4118611103610ac1e684130d7e13dc0794611887a26a21e8c92b110a06a20c4c7590dea27a41508a510cd503be2de827b0cd2199c1508475091627a415986f10df207040e788f50ea228ec33c82bf057a03bc09ec7a9089e02e2077c43109ba136c08783b3076a184441340bd817a04f409b814101de126424f83d10312168c2dc85ad114628341f388450b82210a0c4c83f07ce2834245892b03110f460a081350b7a09ec334866709160acc0e7882107a21acc29888270a0a170c41146b38ad6183a077c20d04f628ec41083d10ca609c43d480ef094b168c2d684a3904a265c41340ef8cd2199c150847501dd0f4641089470ad60e4a077c431009a08c437c86a10ea225e41fc84dd09b623c408783750d5102f605e82bf094a03ba0c4c88510c6170443040bd83121264251849f017906260a088210312168c2d681a9904a170441341898282208409a820d14ca1fc452986b30a621414411407b8f86062424c84a50946127c0d483d100f5024627a884280f719dc15e8883041a286440d86ad10f60f9c52d86cd141a10c40268475114608cc53081c10df20f4c35086cf00f60fe4048810f0d560bf4302c43d09bf238441043d18f361d6437a86048353062424f84a3094a12643e18141026e04f40d48677057a083450c882110361adc43d83e707ea283445185b90cd20a8452d804d04621be4350897907a20f4c34a41a98f86062424f84a3094a126405ec79b0dea1b543cc87090eb204f409b820d08a202f415e881b0d6e21ec1f38a0d14a219a41508231009606a451c8694817b1e6c3ac80bd103629441f38a0c817b1e6c37a86d50f321c24380820d08a219a415082310506012c02680bd0dae1b2c03c824710361ea436d87f083131f0c33a879b0eb21bd434c81890c0a0afc33a80ef826e05043cd86f50d321b54106879f0ea21e64384875910421dec52885a30b5a19ac4128827054228e41188283009603bc34a801308fe0edc26f477b8f321c243cd8701041a19a453282a10fe20a0c07a82468d330a8c09e89e88313) (ReplayFast.packedGroup 6 0x1265698b530b46199444285ab01be03a4024821b053a06dc0e3404985c62b4c5a58a4f102e2d4c2d08b4d0b46203c442849501d219941c585970c52188430c8049000e145410e88f70482272409a8127028a2cb43e0836b0ab2165428e85bd0bce177c3aa802510221d845aa82cd0a7a059c3f7404985c62b4c5a98885092216845a58a4f102e01242f38685003e008c34184d10b562d3c1c583c9092a168c0748665038e18dc2ca8973168e029421e8397069d01261718ad316a622145a58a4f102e168c07485ab0cca01243428683021600941d3838d038d01261718ad316a6221424a8807092220345a58a4f102e16845a685a31016039407485ab0cca11d42de85e50bbe00940248809099a1a1c08381c7087a18e421040a592121e32024c80f1022154c0768b510936029416681070091029640788110aa603b45a88687021205a4024c7ef00921e9c13a80a50f1905a610c825d048208f40c78180809318a431589d3062a0c5c3108619133e1cdc39d872b02d60fec29e804902d106e62c9858d03e606e25aac68711ee13344e44b5385c619a4154880496a310a421886bd0f4d2d3e0f881b885c72b4c5a582e2969b20543318850969712242458a6f11312b4e5698666969316b43c4c89b12b50f6618683d90a5e14cc3c4838b03a6006a47ac6370c6a042447a4b47874a0bb41b54b458ace15225a1c00501111a262f58688966304045984b418abe152259fc323083d06560ca8010815f09dc0574b3d82fa152259dc7430f3219fa59cc7d904261f5a59bc37d06d92cd640781410f812cce08382ce966300ec06549bf8d0e2c8c3414379873a0de41e445cb8b9626fa0b8c17104ad046e08c811b01c2003c0554b2f84de0a7c0958180938b0f3421589eb0c660c5c18a870713892ca61658b28965b132c595c5e50d052ca62f38684964f07e42f8490d921a2a42592c35306aa0e041884b23820e232a590c1411201066e007819a962f07dc01243738c7e0dca550c557154101e633780789333082c4cc4a3b8d162c5a4f2c26313c91e1e31f8a3a8bdf08943c345ed8bda008c2f7437387aa0dca4ddc63f13752a863258aa0811f10b40474079845a01e2480c64112011cc6320873087fb19041fe4a878c822a1a4ccc26313311e4e3268792949b09ec5264a198cba286258bc645162d2b6627a8ad880db191403649b18c8226c24f2c64d13c9147e2ac851e92f319044bc41118cc604424bbc64112ed28fe1d78a3e948b18d452249a18b8e268255cc64515712aee3228aba8d9b190436646b78a2a1ada3b9c2210ee51d260938748895300ec254496392c60092560c03b15812c7e1388950963b15bc57e4b1b800605344ff4b19844e18ea58bc49f132d2c5611082c504ad2c4e10c808104d6096a030c00300c12bc610c89ff15e2000c5594b11939218ea587c04d04c608c2586c12d02fd2c2e093815896130aa43364b07836e163a479c3e711e52c1600180649607000c09289fe960300140304aff935619f257ec26d0ca52bee279853c916b0574099469984321a62359c42b0d6510662d086668143191c24f842f116a028420c4af984ea272a57bc55d0ca52bd616b812b053d12be1f6863a80db01b4257841491730fbc45c4af386d211aa578c23f006627fa577c2f1065d2bb60b0868c95d7032414e4ae9889e11140334ae785d60c42572c0c908e12b8e3a186ff11692b86514817e95bf15dc56ec26f0ca52b6e154821b052d2b662cc857c9567096c55982589343190c4ef46d9800a018a35bc1b70b2513de11f823b01ce13da356c21d0a1608fc11d85310a66039c1c484f783aa006a1cbc27304ea004210ac01106a1079621689a081ab0f7c21a840681770e2c075801a80571d0431e865b08aa0afc33c839701ee00ac06a81e50d5a1adc43d86d90d2a13dc05d82150e852b5e155866895ab19ac33382ad12552b4e44282b10cd51c9e32f872692e315242a3832102f600222d3c3e10b4e25c2551c03f0f2d0ede105864d0c7e2a8a09fc3b708fe04fa568c63904ae096c083808894fb0d5c53e8352959f039c0304acd8d0e1e5c12e44ff89fe1934122824702ce01bc3da44ff9082202432584fe94c708fc01c89fe85b70b6c5314acb854208d2564c0eb01be0a6a563c65b094e19d2562c37b06d5222e06e80ca8e9307240dc46c981be03320e3c23d048209cc0ac413f893e136a09cc2fd05f61b2205ec4f3027e04e405e81c6827323643a48138838f247443d818b038e1aaa05ec165017a14f209fc13f027304e44454ac38aea2aa254ec4491351178e28685e315392b060808088957f181c2754abd88922372557c18103ee2aba55dc3d5094e105255cc65b094e19e255bc4990d0d1ace32286b2956b190c0144ab383ea0602385c42d133d00c60258030886f10dc3854ab1836a0a7a557c1ef0b1d2ab60dd829c92f717044ef4731809a10b4398897a95571954328857104f12aa62248650954f05fc2a74aa587c21032551c4f313d52436486823080eb01d420a45c58ab21712550c5bf09f61a7254fc4b50d0d2a760da858e9537042c082829a9533151c54bc54b0bb205fa54ac441152709dc32a42bd857a024a4ccc641079a10b40268999133d2a4632688b494b70d4c52d8356951f177c3424a8d8c6e0934327854a951715942a44a878856)))) (q (q (ReplayFast.packedGroup 6 0xa1c41188610c92198435f486193ce2182609cc0b11461214243856f0af2159450a8ad711b630425f9c9a3104220645f9881a98232e4c5d0c9f50fba18f43f249e79742279a607c4c709920c3c01248c585562312606c227035a0a7a605cbed000a0fb417382eb18150f4613883d0981719b423888f10c760a2c4454c09875e17ca603c837108a20044cc87b8980b2854600497d8fe625f43d545c78b8e19d22c5c7dd02821f12234c63708d2162a511c2271445300e1468592976f089c5db4c0190da19d25ffc0c7053d265e114863a8eeb265c2e0877497fb0eac1d7854e97f7144458c4bf9841620043c387be976f06dc14f4145843614440a2816f176d2fde06384b708dd2ede5db802497eb16345a885f4972700a440243d187a2022249dc023127527b65e18ab281c30f842968b9313da00840704bdb8e2e199c3348969114607445ed4bc7843209b45e3863b02521e0a5f9c3cd0856279a5f8c241047609d403149dd8c7211c447889dc9247197436145c7904a171c411487d807600221e8c109020211ba15cc3d1107103ee25b846f01f613aa134c21904d208ea15bc0dd13b90a16417883d0fc6248c3d841a585060a1415b82b9034a21f20bbc63902ee09725f7c6391482229a5e1c03300112e1e33087b696a316340f985929673007c2fa4b35818a00224d5c225170d06be28a81af0b252236211863b010a2232296c46b0a5a11c2457c9f716710aee15d87f28a5b04140704293935619fa143c80f10262cd427a852084a7199c1298bed07da0b9c175829306662d4429689e3115e228c14382d690db21b42e185c110cd21b643485c710d90a1e0f5828696a3094c5f6829307da0ccc17582e70cce15e41f688af1146278c15582d7155a2d4431d48af87da22bc5e14bed97ba2fb2143c2870c752fb63338be7870e121c1884b5184362f9a556c1f103d6075a43cc2c104422ab2149c2eb05ce0fb42c98bb310f20a4c239810b16a12fae56b88a2915f0b1c4574bc3978611ca5f4c1b10b250cce08583328123024441f4be7844e056a5f2c4c3145d2f660838024850f0a3c14381d686d30fb4002836917b12f8e414881f0d16209a5f0c0e901d609025efc80900de1e9a129c25317bb14b45edc52714d1094e333848704a52f665e984728667008408189ed08e50b560fc868284a7199c1c38973066625a4573800507da0d145e9825308e50b4601182d484a72f6408583ed05aa042c242802309ae0b44510825308452f661f68007000a131c5c18bd78cd22f5653789d097a7037c08180ca97a3040c00483ef08d92f3e33682ab055a0c2c00d49a1935626825e6c025074e2b961f78ae4902b109c20f844109511b2e36587ec902320442e1881490b7216c42b88590ff22f043e54bcb80460b3a5e4c2e700112f1e10c823e966b2cd43ec4bc589820092553c567154d2f0e148863a9783059c1c74bbf914e11aa5decbbd0cba19644094bbd902e19844374bbb879a1712070c03501c1200e5d888030c9621aa5dcc22703ea2ede0d98132976b0b240124ba58cf219dc43885c317492ece0fc81f10b1d2ec632186470ff92ebe085810308dd038606d80ca815b04b431d40ab815602b40708064975b13ec29e4bab906a13ec4194ba9868a0ccc20f4ba18fd205043e84a15974228544234ba784e608ea5d2c857093e2102438c871108a127c42d4ba390e221a44e6886c942b190c50a49a39346218427d885e9743192450a4b9f973e2e843d5842f105d2e86215842d0f612e7e41e882b08621eb25cecb9d0c9a192c4204b9d8fea19243fe4b9b855a006a5ccc10702020a7a5cbc1010076022a579c3ed15e5172e27d85ca972b0abc2da8668920718f44814b9387c2169c4f684709723266c1fb83cf10752e3e31d8b8d843a087c0044051816a01425c5c1f502fd2e264b9835096af14145ab438d820a088414f838d039606ea5c3c22300112e1623b8978967f1774342443388662cfa5c1c2cb05fd21d62b48874970312f43414b4f8bd22d3a195c32b00112dfe195854e96fb03a40314b7b8a22143c0044b7993fe2dde0318159802a05625bac14d047d2dce0be82cb04ad2dc6191842493e70f3432289ea928b05d412d40d593e603540738944912b11b423580c11129010e15586390cd20734364804305392dbe138826f00212db621a88fc8ddf0aac3774b6b8af21114137865696d3198432f880a96cf2b440b6800896cb11144944b638cd2199c5b0c49314dd2d7e0e581bc96bb051c29949cd8b8e27344c24b5b8cd6199c2d98a6e96b300441a744038c7205241578240861f17ac342405f80be0abc158830e80bf18e4120805f0806246c336405f8c72017c1204b578abe258a5aac66b0cce0ab448d46b586b61ad2187c6350036246c1874b53819a006c08182ab035a0a5a5a8c3af00491b2614e829702061b225a7c3250a992d362d08590966729bc3348b2383a60902444c685162e097227bc153111214cc1c484f6867312ec48f868303f20b3c59980fd084a0ce42764aff87d6021a515c56506a20d3422780108fdf0ab415582890036228c1b2846e8f1b096c2a58b230a9119961d483e708e623cc235862b81be2cc21c6c10b14550b8e31b854b0f22063e0fb817e82d3089400188df04da00cc3c140ed8c8619f44d58afa814b190c2e18aff1439) (ReplayFast.packedGroup 6 0x19242e24a75900a0cec34185bd04d215d40b188930d0e2c9c1d48483091226e44d18665173e1544411881b0c9229d24dcc9b90b8d29d640c847517a611cc1e58ad102be14f43b1872b0fb627d410683fb0e8601345c348938d0e0b340fc889293b325a41f680ca8b8f00141f78c1508e509a619d86870d062e545a58b270752120c244852b14de171c1348c268b8f0cec5ca8b4b0d061a1c59383a9090614ac4a68c2704da2bc2241c6870cce2844241452b8912228c53781d30cd10e6e06e80e305e611bc1ce84ea867715bc19d4347810a2aca11fc4f90c5629ba02dc5710a5609b44ec83ef07da002410c814d16362dd411f805b12350cee1cd83470af20cec401839b0aea11865f18c10867715e45a6839b06762cc41a3c48513160d1c53a866686770f9c19d843d010a118420f82ed074a00241118a210a2a171a598ca15166217e440787e510ca21544fa868b00f12cc62fc8b3117c62e4a3e5cba90f961f8c41e8bbb10b1307605c83f6969b15d44134b318c7e18f43ee439b8af20e6c41140fb890a262c3338a6f06fe0e1407d8b4c89072ebc4ca439b972a2d2c1cd848317c630a41f3833b087a118420f82ed074a171e1b6801709122cc423644838892262c2418a6e87372d2c5ca89250b8e2f8c1cd8c2c8b8f086413683e71442307419d846102520bd45e1439b8aa225344028b9f142a2ef44148821103620643e188250f52171c31e859907361e6a616cb95104d30ae21e841e9853201440f855101db20a4410881b0fe21f0c1cc8a3d093e059c0764b95972a228c5ad49d98ae209b429289d89673008459c44d38a16134a613c6870d060d9c59345258a52149411f49a1888a24521c7c8df0dce057c15a89a1071d309610e8b1a983b09b460e4bc397861e0a502c44d1409308e37086de984304940044c1f84da23dc10c8bc70c762acc2898bc2983b1b5c57842bb8576201a60dc5a30ccd27b61f08487141918ae2db89ec88c311ac3158472835f228c23085ab035d2a960278aa4983316e40a58534982f20643ed89b10f5130561d4836c9797001c28489d0911712143418c0b182a0fbc4c5868711162f2c5934c15890a28325e5c3a908dd0d9e0108bca819700840028367019611ca2c0c46f0b02199a609c7f90fe61f5c4bc87a49817008400f85f0966b11cc0d78b34931300ec4c4847306fa11b2332c68703f20f9c60588cb0cca00925a6c017071626524bec83308b625f256bcad5114616d456b445d83e22d3422e8418923b198448e4c0f85961a12606c9bf0841302e261810706752fd626186828eff0fb43bf4bf380fe0022552c04b027114b624383e10cd6199c1548a6f07120dfc2968aa48a3713cc28d4bed910a122c5eec8a10cd5146e46c81390a350eee1e6865d0776166e32e859a96cf0f9c5b34b1387ce08645138b1310961304262892e96972d2c5694b6787da0fbc5b34bdb836e04ca241c483078a139a5d1c2270539182e3058ba312550e46105865909e60504130871b07221d8a4c2c1f10531247610686be87370f3427987590e721d943608a37073601b44c2821705f624724cac46b132a11ba5eac75b11992f360d5829687231d5c37983910e852f264d28996975b0f842034a258cb228925d4c80d041a1f8a5d1c0e309d52e6e537866a8b63145411385b0936b26d43778b9a961729bc33649b585320a5c06089b48eff144c3bf45cd82ca173457d49b58362006a44ac8a3112904d62a882f9136a04d20e4c1c916152bae042831f00111c8e575815511461c8a575c1d10b46141c0a68a6f06ca06e24f6c4890ccd1dc63b8879c8b8f171c40f849f103501f603e8008847f086429a823f0a12142c4f6433b884e0cec210452b8a5604d254fcbcd117122f626388bc93cf0a441b3847293830b0c160802492e7089c14f81fb018e0092447c22915d521fe584815511450d8e1f6846d08d603041b1801a8a4321fc004434789d60d1c274428786ce0092129c9c1053a07c40dd41bf87da00940638472826b0a1c1298687050e223c605838717ba0c441f68ba90af215d44b98473090a122c4518007000a2b9c23a825305f215445f18a1513ce2cc40658021003e2fd410281bf182229bc37381d7026a2084290885b8c7a2062290c8211346285429087550ec22fcc42d49e797d6302a430ca3d1051118e3e3884110861fd40b38bac88bf18e4231889088b71f140b387f2868b11cc606889104522f22143c565050e130c6058387111e15d422f845b04a60be414384c709921a142b78ae706220d142bc8005000e00942f388a311b619a431d8655118a20641508bd50412097c13888610f520ff43ed44a3907a1f8c1fe87b0850f302c2ba8287090a2f8a143cc0b08be117424c838704a60be42a88575050e12c426184c1098a223c2b785790aca2b9c0128bf5153e28845d182191052208440c863d177a279c40189a310da208441184a30f361d643b2851b15f616643e881670ffd2e8e60888290c86208a54fc8c51145279e40187d310d220040b38ba2911f0c0c5f642878aea302c22d838708ea094c17c855118262a7c451848711b619a415082ab03962f6c4478005000e0bac607863b17aa08242b783450af21954502825f173e21845d0828690c3210c422883f0f8e21043ef85990e8d0a1e4d1881913360f34394872f116e)) (q (ReplayFast.packedGroup 6 0xe722bbc57714e90ff62ba83fc89d30e141e443d787ae0c544f5444b8c822c3a089c44b022613a2241c641009e12041fd43f58c82120c30586ab07ea013c1fd460b8b3e050c46c402b879e00aa0d2c66103490e4632083908bb719bc2ed40cf8006033a256c6490959149e1f3860a868f000c1a345258a4e1492371c4c517890e36085838c8b9b19642e6413f8d1604fa251c643094510ce2ab84328d8b190447f4031842200c206ac0bb01a91a6e2ef8bf50a1a2a3c49a8683099a1a6a358c5df0d0612d428684bd0d0a042c34dc92f0a9e00940f8859517660dfc5a340bd8aaa02f22fbc64d13890b8632082e0834b084c0d2451b8c7e146a19cc43906710e463258390871f190c1c745db942a2e922e9c66f1809118e5ce8462850b2e7c14240cf96a6033a04ac443012912b618b84ac81db10ac0764347844a0d1a292c5050a49094e10d8252871b007c1c645cd8c8627322e3c019166504fe215813e8b0f086c35845818c9626ba290c8a70a41128e2aa85cc890718f453340e1880a0382219c64b17810f4e0858bd085c7001c171403187a600c220dc6c50e2509ae1358b128833190c51240d583aa03521e1c3cf17090eee288898e87370f7c21943498a0a2d0217fc6470d350b9e2858c18856f121c5d6428b8c6a2fba131c28b056d078e20d8aa2831b0b9c56240bb83aa02ea03dc5a300f503b6320804f0902078a056c18d155223a40568b4b01d902b6076818d015a08562d185070f1102b610a8263015a28544118be3104e20845d088050b8613cc40c87db0507207c40d849f07750a062798822848b141c2d187230a6108561318828834701bc359881e832f0dfc2dd4195887a1084575841e830b0da460e40ed84c602b40c680fb01da2bf4329865104de2f8c21e8805142a065401440fb890a03ec4c5866703aa281c1cd82b281db098c056818d01da199c506866b0c6a0f2c31c83e70542194c3288429030a18ac11f891b01ba0bcc01188a716be129408f88af17c6097c4018bbd04f220140a38861103214cc099881b05f2057c251882910da286424f879b0f321c0439c8709048a1acc20982830502208c3d287ff00d603d40d18a78830b063450686530cce19ac0ea83ed07ce02b450885bb11920e241c2899500420cbc503827504e60852076c263177a02b40c684750912122c076823f1236256c2788651087a113c0c28195903219043ed40ed815a098c0c680ed12b2200c5f18a75182103b60568263031a065448588e917c6208c40f88051042209c2a980ec832b11d45d089a304c62ef4056818d11d206165f188af10062e7c402881910c2206c1e687430d7e1e643948ba507f61eec02687ec815b06345ca81950b4210643348475054226dc0568a7f0ca6097c40287db041a120a056c3fd0832168433488a3172a073c30785d30c2a0744329865104f20d240cc8185035e14540564195972a0654242898b0cce281c49580e301ba13ac1e182f2832b06343288197136e06520cbc4f90b5a199c17f88a2832b098c0c681970ca6097c53f8b95032a11d4244848b114624ac33482a1039e183c51885f71372007c0fc81f701120974104848390321f6c40d87310f51065e0c6819707fb113c3284197936e2e544578263031a20144308197073b13e42d686671146194417fc1cf03a218541a089f8832f2e540ca84750916228c4958669039e074417f860f146217dc0fb819704be20643d18369879a206a0cac667141a19ac49585b307da0374329831108de0bcc2ed83a5073a06541a842ff966a1f6a131c18d0ca60bfc1318b4b04da309a131c26311261a1c3418263059a232c0c6865316de29fc32882ff087a2c9c1d1835105f20da427c82a110362014329825f10321f6c10683fd0f510da634183a90906122c4ec4263831a194421e86830d0e07e415a85c7059e040c2c084890916228c1b48899110a0a840e586e30b0e256c2278ba1115e206c40c87f10fb6098c3d445c7984e0bfe341868703f222f417f85c68ba3247437845c7972a17444db818d0ca21a0c34381f9056a0b3c08185c70c6a0f2c2278b488f472e743f88ba113461e8c40d8b510f511e8e3ef87a30fd22d345484b49915e2e745a489a31742201440d87a90fb61fc45a8c82513ca2d3633089e08b8f22f42e88a0d08e6171c244848b13720db4495800705ea2f5a486c37f0a5d1ab60a686ac84c70134131890c815f113c0574ad196a21d242c94a7584ee194a4ffc27512a1224e44986828b8f11b4239837d06da171c5e5488b84c61ea2332c44f0f69182e10c83ef07da2b4461089fe867700d406d806284d30e2c1c18614831b1c5c2b7833b04d20634242898b0cce075430582b3111603742c0418d8af209a419d86830d0e07e42ba866514ea22bc61382cf0206160423a818d0fb6113c59ac82110361fc440c87c3103e1ea40a083cd04c224020c6c33b0aea29d461386870d0607e41678103031a16062c08682831b0cec32a825f04d215d453a86830cca1a1c1b38c270b7a1544244836907920cbc5f3834f00161f6c5ce818d10451b8e59a86350b25063641087f10f8613cc0b38141031a1b8c4d74a7586761a0c2ba8687059a058c465801111262c9c1d483a3090612244dc8bd308e60fb45f38a750c9e0d3a598c8250fb6208c4028b1b841a1984410881b0f86) (q (ReplayFast.packedGroup 6 0x15e4413882904d61e6c380876506d220841a3825f0cad0da602d800b087a23e454a8aaa868f208c3878313084601a43f882ff100909ae526880480b700c400583e707ea10f41358369043209b4578805b14420d1c5e3812916ed0da6414833f97c60da2135c43d07ce0204138895304d60cfc211405b84da016c32b436990321f6c320836884d709ac0408271068e02aa1fac1ff00150da640282e1956a208a033c0e900cd0a9e2398b3708d907fe13789088063078400583e700622f2421e81e10062002c1f381ff05c20a9c24c84c5010e108c1898be310520da43cd87651042208c3878826854f0f9c21082a70952021c239846d00422cda170c1ff006207842f6800b07ce08844f1893f05c21b8c16083f5083a002c260801107ce278c37d84e9069e0e2457343f5948a04bc12e43b586a60bac59242f19046173441242e187ce278c1108a2f05e200240978131064627044b98297039e081a0b8c221058205c20ffc81903c200c45f1800b07ce0ed40ff882107ea20a424c81ff10421fc452182e087eb107c18f800908320fd4154878e89031fc441187db0f860e44412441984ea0fd641487f110461f6c3e1882514860e421daca9500150da6411841910490b8641187c3104a059c2e642db8916228c48d81510a610a9e1f3841f08420bb42548472846b07440ae41ff84421b5c138884b098227020fec43d120d07865f686fa83bb24bc12d40f981f22fa205cc0b912f107163ea8b210f75002e0058b9506d2002c0ee81c504360aa4334866b1422228c29581cd111e2fc20eecb4b0015071611f800a837715c413984f682cb141c2d1887f14d103e6232829a81ef1b3417082db041e0002005c3690062002a06cc8910375024e110825680e313241648686806313e4009c62b113d002e3ed882110321b140058be3142a2e841b4827b1046206c414881f104e0e642a983cd093e10ac04987c30282004c3a787790f3604fc33a867d0c5a01c42cf8031009e120424184dd0e66036411a4031828210ac24f84f3079a274c18a83170d561a4c354870d054e00c443d84a302ca07843b187690d721bcc36d868c806303e407b86b30e761cfc0b5803115d901c621583cd0aa623342ff86010eaa1d740ee81fd0e6a1a84359848301f20ed2009c5530856127c27983cd13a60c5418b87590e5a1ce43b2860b0a3e0fd424186b309460584009887b00e21a52049c81b10461b1441385531032207c215800b10520e6424f84f3079a274c18a831717c628545d0836904f6061c049874f0ef21e6c09f8a3b0cea19f4412862d056a25543d4804d0d9e0714300859f0d261c3415389990fe2088413786ef136a2d9c12c88a306ca17420e2c1dd038a07fa367c481021f043c26e41c58aa6050c30581c50ebe08d6351823481271ce43b286b3143a01a445d815f0fe208844c9400b90421f6c1b486fb17da268c2cb86c51032208c40d881f104e209432485530b7e002c3e187870eaa1d8457d84df02be08841628163159a2694488400b9046209c21583cd0aa619242bc890512aa194c3f887a904be082c037804d0272240c24c82f90d061a1c60588cb056a2c9c12383a30e0a0d44367800b01251bee5f586668d8b2b5c1b4469f84420964597825c8b6319e433a82b50b7a16c2257c513095d19ce552822e8bf71f6c11f87db172a1214333866b15a62844537838508921af407f436990460da440245d1958211c22cdc82509bf1f0c21987f086d301ac40c836909be1f6c482823f16960864136894d15e2149c295863b178e19ac4d289fc89bf206c1e687db169608fc22e88270f861fc441288210426198431e8aa088bb09cc37d43ff8426308c4cf4369972a1f6a057c2cb167d01ae0358369015d0f1e2428c1a86d3208c279844909bd02be4118805015a01ac25a8499090a199c33581d50542285411682b301c6039c1e388190b2e19cc1b484491032190410686bf0e861d543cc80af0ca215bc41088cd0f8502be05789051052218460385c30cfd0f1e242866b045a199c0ea82b301c611241e3406b815a01ac41184fb09e60ffc40788130ade08521ffc3ff0c36188c22e84fb09e608b45f18029104215c410a882488bb13cc1ce882087ff132426384fb09e613c401288251042168c2f38bb30d0901ae0358822850707943dd406b80d6192440d406b900a01ac056881905062f8c26384c907fe209c40d859b17c50ffe40d80ad093201ac40c828317c6209c26484c70c8208341e683ff09f20a8422e43ff879a08b440f87a9004a04e43f88b29120a2cc2141c06b10320ffc3208829104e170c14143ff815a01ac40c84c709920ffc40d88270b37009425283cd1042154c227816312aa19543f887c31636097c0a08167104a179c34282b514921bfc38187570d3e05ac466818b0bf62bea1ffc0ad0992131c035881909320ffc27c82a11036190410683cd08bb207c3d4802502721fc44828b290f8620942e8897687ff206c1e6881f0f52209c01281390fe224145948b1b104904e64cc83ff150d01ae40280ad0932206422e839d07fa206c5cf8641041a0f34414881f0f52208432e859b009a18cc35f87370d461ca420a84830d8a0794035847502722b2c335445d87fa02b440c881b073a1324263820d045a0f3401285dd167e0ad4165845d0fe2222c3d1439d8ad6) (ReplayFast.packedGroup 6 0xa2c16b426384c624bc148854c84c7098c012854d001207bc1c84263981207cc210422993321ec2103c01f001208a406c41c9864e135a0d9c1c90539030656b80c081f30eac1d78546818301ac005833f0182089c46084670366007c0858bb70be6159417940c185c6229400582e3067e01ac10380c70216002407c8565018103e607c892681830cfc00582e301820022103c00b00d60b8c31d820700120dec0fd848505da262c1318470836700940d9829f070315940d7437b89ae0cac0fd40d981b20a7a0f6c1ed03d215221a2c1ef03e6152219fc06b0016008c5fe83ab075e151c2b3833f0c76278c586433f8046008431c88a708ce05ec57a42878fca20fc3fd89e50f650a0e41c8283108d01ae03581ab953a002a035cad703560a1c31a800b0a22143c00480c908e60e941d483790a0a22e44b48023004201ac16b8565051715340ba8a2a850f01ac145800b0356008c01082d702f60a1a14ac3a9074a0eea0d6c1ad05390a2e03581ab114e0b8c31d89e70011081e2b2800a835f07ec49788cb0a9106ae00581ab00161594035800b040e089c46081af0522152449780c705150a460fc85f28517002c0358207044e288446081af037e0c4c4e082b502560a74154889f0912004c237835910522e8450b8be3103220841bd88250cb213d43f8828b0d961704105884510e229dc4f9428b8cb215f43b889de835f089c3f781af036e19b444b829c840f0b8c45282e3051618ec4f1829108da11cc245829500120bb410381f903ea153a14ac29500110b8e1f78996851700241f6863b05160a442458473052a0bb40df406b95ae01aa145c46b08da031c0fd82ed00110a1e2b282d2830b0c9451540c1864206fa035c00b00d606141f380c1065a30aa060c489018214343ca8b7a8183228c24483e701f2278c5108795044e2274060832b068a0a2c0df418587ce22e42368b7b018105162888008818318ec4f1822706562052035c00b00d618dc28785110012032445c8891114501ae14384750016051401180210aca258c2f082d303360c94035848b1146030408c845f067e076c31d8473172e0824114821b129e148417c8829173e2e8450b88250cb2208427a818510310a1e0a2800b004600842b28963074617840cd832500d622e4143846b113a00241e582e303b628ac17c831107122c2450b8ba106f620a441087f1104a13d432c838104161f6a1c0ca430da10dee41088250b32209a143c02300420fb4143846a869b1f9410587fa85c705ec1dd8a1304ae0ea41e841bf8a96151c0fb85f2828b002c0a281ab8a1e144428681bf001614442878170828b051400581ab1146117c4f1863b113a159419082e28517228c22f80f905ee119446282078be62a9a0d5c14500d6002c45c834d0aca081c31c83ed00120bcc2f981ab05160a5c1558adb02b90bce2a4817902562ffc01241458016051428785110a1a05c40dfc4890f2a00220b8c8b9001105160058567028a228c22f863b01f2227419082f30a9605cc0df40f98912227c451848b110a06c407c414580160cfc2b388b9069a081c31c83ed001205bc2a485f3003e06ac0f68145052e05c415083659032206c40f88290fb61fc43d4849f1331081e31d846b08da081c44e434d869a18e44da85a906ca19b4601846e869b18ec44a88c70b5619b219fc26f14650bce45182ed08ca151c46285f2852b221414a420785da031c0fdc54b162e151a035c00b0aba1414035802100460b4c0cd832516ae0e8c0fd80c1145622e418583f5113e28a20fdc50505b605bc5df419b87520e942a340c18912228c44f845f13c62b82035c00b03c21574282806b1146074c22f8305113a18ea035c0130182246c5e7852e802711bc179837b1219002e009800b096a01aa0c1c27511ad05c62bc8277033502b613781708027002c00984b100d70cfc05640138016004c03585fa8027002c22489290016004c24282a90cd503fe27d857e8027002c0c1801301fe12dc242866b0cce12cc155889f05120dfc0ae84710c6a2ee445340ff81fe002a009c0130015060e00580ff098a008c254841900161124242866b0cce07844aa82ab113e17b40cb8207078a0e241c081fb0306001c197834d0aa220a440c848110411316259800a896f112454944b3867e12cc25b80248953002c50280ff8892121433582ad113e0f1407f445b90361fc43d4844b879a1c2a210c3910011106636a800a87eb14841828008872308a44a04013890a004a1c0c1b3051a22a21b4cac1053d0d8e271865086ab01bc3d441ab917206cc0d583630011004e009866a868f082c22541d38a66074c297433f890a262c37d82ad113e0e1446484eb09ce2fdc22681168017002c1f38031098610f46068be4857715541c841dd810209c40ee884a84d7142c58c40a5930a0a72043c6150c1a07b41014031801626dc018405b844e251a018c829068e016c13580a5001600c405684c509322f8c1f3833f104e208c402865d147a20844e78313087a108c043803d14422d2c4d2426b937a002a09ac35506a60e041e440a59052002c220834700b600c4056849917c6129419f82750cae209c135879b0eca1d6441180a50b360f9c47b8134814b0aec418845b014904d61f388210c7a1c3c2798313026a108c3bf8bf2868f016c01880ad09322f8c00583e7087a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2e1b38685075e1a1a15bc02305ad0aa6136823c84371ed4435884d10661ff442b886d0cb610c423b83f8824f111415b4035855219ac01a81270026071e243806a806b0aa4334866b0716094c10d8003002a226400d8587006a171a00ac01501d2071a093c2a90cd219ac1c5825304361b240e68a09003605cc0748127038d188633e86210cf51aae21a83270aca270c346ca470269094e10d82a90cd219ac476891b0b72037c5f0814d04a5167632f859c8d13168c2838a508b9b17342d245fd88ee0f3c480418b8dca1d8c0c585fd15f5173645085cc8d03191455d84a70d8d19de0a089ba89ef086427b41fb883a04240fd4673942213aa015c65b005619d20d9c98304da06ca330c32713661c641d181be8caf141448c818f831e152a316c01106ad183627384ed0b93039408b457d84de28d2103c35d0b9215f2019c7830066081a300c21904da24ec50186990dce05ec5e180050f2d06ee28782e5153106ce0d9843d11b906ce30081bb04362b54154866912562f8406f81b28c032af40dd85610c022be45ca80a19306097c40f87a906362014050860b90b62082050ca7b0fe220a440d8379042611e418980a08c032e5411b44e3893e24dc4728a608987129c53042b98572004c11b44b38f52130c4104237846e138c415431b90c22012125ca4917be092a0ddc1bb029a16b4507423789c6287a0ddc1bb0a0a158457e890b0ca612cc17282ef12ca08dc31d41bb8a0a1584004821f03762bf432884b306620c6a259c505152e12ca1fcc6470cee1e6c39683f9103117fe24683f48bf7286440245d18cb2196c42741ad844e06b2118c63f0461173633585ab12d511ee2248906821f11ec08744b989722dc22d2c6690cce0aac4b5455b8a1a14b62b3817486db11dc5c8419b83360db2295c10909a105f60be886e8a430c841828350877b006c48d889a863b18dc31c82f686030c04012831d0779147e18f831d09a3134400984d689d70e2c24b44e3879e0f3441d43bd877a0d42264c00501151316333838509dd13061d183af09d912d610181e703d60a5a258c6690cce10362478a6e8373141c2d2853502aa05340dc837d00350dee535866701ce246a0f0c01309820c9c0df401383c201c400984b500161ac407d43798fe220843d4821309850cce0aa853085eb0cdc2a642a7935621d41908a2a82e72f845f8401383c2002c0b986830d0e24cc2ef84b102060a9c2ae850509f218ac00980bb12b50a9e25882a703c2002c0b986830bbe24cc34389d505ea0fb41f7800903b610342448be7079228aa17ac1730d0e12c408182cd054e078400586830bbe24cc4ea807106f60ccc17a847306f2117451544b183c2002c0b9893306f60092153c1e1001605cc34185df12661a1c2a088d30a7e040c3288331054e074c4518012854f078403881730d0e002c34185df11a612c4166853f02060a9c1e58a5710320ad440284c50fe11036333866b081a2eba262c4c5098f18f441044c58f5213143308824898b2084109865304be130e40d88250c9a2a4427a89e0896f1b8420b44b38a0a156c2a344b187ce041c08182a711e512a639586f30ce60fda250c12b02fd11b60a688a688cf0b1434344658a2205bc169437b83c20dec0054075894201d21e2c5dd0d050e061bc8b8886f717ac0b9868282fb198427a89ea82e71324263802503c205cc0058a8f03c2002c28684c9098e0e020b9c1e102e617740058b3f0ac207d40f588dd0a9a0cdc4b3417382fa05cc413417d83c2002c26484c70aba14140d7830e82e7209423681e100e2002c261817308ce078400584c300e211b40b9846509322be4402881b079a20843f887a90c7a13d44c041738bd605cc2148b9f0aca2a4c1bd817d04e2152431b8b7286f70dec330881b085621543fc864d0f950dee406842b101105ce5d088050cc205cc1bd83c489031e1c41043c590360f3424041738bd612640b983c5168a0c4c2788905115e206c3f883cd0c9a27aa240c8af100a1f6c3e188210fe2198432685c488db078440c446795f22e7a232c26d04322dca1e2c5690789106633584190ccd031600280c500490a9e153847288bf02ec59143a58ae62d720e9c55f0a0a074a153c3a505da0a9a1bbc2c717990dd61bb837509b5116e19082f687af13f41eb414b8a16052c29844219236006c33681d10a6110665088a72881b07540cb43f593ae19aa062c0c5054d0f462f586828183143c06041e1888a26a40f043c582e615321dac2ed0f210e46287863a86f70b2c18742f3888a23e20f0c2f303c21c5a179c2f3098e27b2179c2f316ca17c434184c900490bd61678681020611cc1538005000e0bd44e842f385e61a14163871685e70bcc223833f93220ada179c1f303f20bcc194c3e1090e14b43358991159e1032179c3910e2d0b8e222890682eb05d4137878d14350a460cd82ed03f5081e5bc87828393116c40c407180d601c403581c9098e002c01282c7061d0726005806b039224cc01241c9858e1a22063c383079103062f483290a8d01ae005806b0182143c288850d0392031c085820683932b5c0e4428b8a0a18d4193843d076a108c32b80990021072600585650391098e4648ae48393002c0358aa904c60eac0e4426380160304282850d0a22143c31b806b04c6008c1d083af0012032454f80d912d2) (ReplayFast.packedGroup 6 0x5f406281cf06420cdc198861312ce15842a08545037a043415380838266020c00441cf951a073c2b1854d0f2218d40a282510089073e30385611456043457382510a9503162148055056a093c0dd85bd0c0e03140e2c31314562b9c2a5417d82fa2174322883c82fb2a140be87c30c8a1f7c59087ac82fb07143f640c5818a205c0be8846818b031459d41bb85ea184a098c22105320b0c14e8879049e1584098854881d700543298a5704f1031631488e70121005632884290ca6097c01885b51412228c0c985a112da02ec23a892b0b6609b401a89fb12b2031433789b707160ae400a836f0c6e18e410e821f001203ac0dd845a81d704a44d180ea82532da44098663109d03ae5ce820900aa18cc36f87070d421b8440f881b12fa2e4416882f906260c72062c1b3177a268c21e880300aa292c11b801504121b7c37081c8802b2f8400a81291621021e4578823010e22cc3de82310f99021e3eb87fb0f7e050431f822e80630744333866901d6194c328808704be006c537889f039e18543078a3109ca16f421e844f088a0cdc2b68013006211e42ec854b018a08ac31d88a703b6263413c422b849a04b411540c582be004c5de891107de031418d8a17093220a433f879b0e02092c3f841d18cce19a407586350ca2021c00d8a6f039e18543078a3109ca111457483370ada004c01884790ac217645bd88f50189021e0758019091e124c1c18087027227ec15941938ad616b40e886530cce19a407581cf00360e1c1c189f90326021a134c055100e20ac3f98bab07fd07462d6856b0c2a1944333866904d203ac00d834103a227e20fdc43d0aca0c9c44083af03f5063e0c7854680ab015430544eb8cd613ac33445a985621bea2bdcb2d165227c401240559032190402a87da8a4b09dc4e544c78b521a221cec3610c7504d63468135083e10940108afe83eb10f42b789b3064e1dec1d1813480ab26f402a826d043207d4612839d0aba15c429286e31566022401f863a873b2bf402a41f5963e01564ff80550cde1de401a839d0bf2186440d8be30636207c24f86c9126d015640d84c70aba2bf426388290a0a1574199877912b21d7415880170ca6097c487827f037208fc01a856d0cd6165c23a84d30cae0c4c02a881f0af616f42a4868503ea1b1a2bdc6170c3a0b4439b876d0e8215ec15a86870932187430d8619100a209438e881c8af7187430b857b05a1134e4e484d28af7187c39f87070f522a443f844c78ef200d41ce85f9163a06e4414877107160fc65938683021613421cec8271032131c1f8839d0b5a15ec36e830b0daa15b236ec56b0b5a27e40a886510cce19a4224813901d60aca2bdc5ad0ad61b5436e89f90a5e142c2bd46dd86160e742d6856d8cce1b7433445298a16055a1f8c77f02aa16b42b6852907e115b63c485ad0ada14ba3c4c5ad11b51dfe2d688db0b5a27e23bcc779055e0ac448d825287e319a43338a6f070e0e0c29b8153010d094e4b5866680ab004c282853112ca16dc48d82e514de2e3c02a832707e1015610f8055048106e612985a315a623b446d80eb03711de6334866b0b7225aa3bac05500110cce2dc83328e7712f439d426b939209aa3b8c6870d0a302c3b4c3af09a11d7e290832107920e8c48c46898a0e168c476866701d6006c0e88a688b5316a433388c9070e1a222c6c8c90b191d762b783bc8e7712fc01244b7896e1b7a399c18d0752163a390c003131a25c41d685f28ad315a456e442d8f722004422806f085a1b1215bc021056d1c66130820b119a1bf4459470f8426278452444178c6a163c1d4859287d7163c2ca837f06d50d861f583e900110b46209841709361e2a08dc2c1156102ae01082d0801f113c00785790156253c002811b00420cbc09a412189e60bec17e8765079e196c3218a1d0b861c3c360867502421e643a0876d057e115401783950d2a1bac39083610b321dd4467819f0385085e10882170fc600d4406440d95a610345384717806a1f6a16bc29d052e040c16b47138b862b1a374c81b0fb61fc454387a8827304e448287f0827325540fe88190dd201c401a8475046e13343d4813910351c36113870b9392230237dca110cd104e609c87da899b1f8c41e87b103ca22c4385430f926a230c49a8687061e133401246ef8bce19f2374c0710dd220bc416849b03fa20aa374c49900e200d423a86e90d06119c34381f9059200942f485e503fa207c11b8a5f0dde25543d7849b0f591bbe3208823103a1fc4412864b09f6082c32f80b88dd301c40fe8a4a80af015c004417195e605c215ec42d057a1ba2373c7c5106220cc27985550a391b8e10c826d1566007c08381810d311b6e0db8ba289fb13f44a446d787ca0f8c0048635061a0e920bcc51102f229042a441fb884607ec20f46cf92d6139c5698667070a16ea270c96909c20d3a365c02502fe2ff22fbc63914c5175e195854f125e042c4f745618bb2175c01240a193ea293c337831b13ee292c410881b103202843f8888b1046207c27985f6814319bc11b856101411b263cd8739039117262e484e68d8f04940bf46c59572239455d46b98cba198c359c8290026207233ec4cd0996009233dc025097a2caa1a3c3470fe1171e40d87c30b0f08b45d08821103205041e684319242305a1fcc6670b1e1644247851306d5)) (q (ReplayFast.packedGroup 6 0x36c50b8b9281b70054070800b0aca0f9c440828b03c102464bd882480c7018c00280e10016199c06d855d0a0a08fc315891b0ca624440cd809104f1036e333866b03aa018c1f78a0d002a0384005801300d610640cb85bb121e23c41c483850c22061454e84d680c703840058b7b024e004c03580630aba036c48d89dd084219b4298863b08da281a06dc01501c2002c031855d16f6049c009806b00aa02440998007028a03e416980fb08d611bc096817b18422f8c1f380db01ba285c1208b92828b0054070800b024e018c5bd80910022005c0d583c9136603840d5801501c2002c093806302662dec048855d002608fc335865301ba09e4237893b0e41024600a80e10016004c0488133914e11c406e84f8812315740a3846502de076c1d28b45066a17cc0f6819880c70054070801300d61064093801501c2002c009806b02f2018c4ee8091028a04ca0bcc01714222c2a048c12701c2002c009806b13ba0244099c00907da0e42048c66b01c2018c0058127002601ac4ee88c10806006c2b289c7002a0384005801300d6277446083cb0a22288402a81c50cce0e1457e86510ca6285c18d825f047205e45af813302be024454e8be300260384035831b142e00440e28819103e20a4214897f09c502463fa80910e1e20220a2c27310e5049e333801501c2002c009837f0aca049c1da81450335049e1d485f3182a007c5bd829081c3071c09380e10c5d07160e28013177a071e00981c700e20cfc3358447113e098c19441cf8d0e24cc1e88bb4838b209432f881c8077088416284670d0a0ebc60585f1111207cc3b9829f055a00ec06641bd8fb6082c3e18aa1104906ee26083a30b9106ce31c86350a59064e3d487db04ce1f0a098c673083104a640c881f12f21ea207ac4190ce60282077c055106e1f1441a883315421fca075c88b0fb503a63da884d10ae2e143f340e586ba1ad2057c50d151e177c4ed810b09a20e2c51f83ab077502863348a070ad900562ba801480db1fd41ea87f68063268c0948742802b064c01885a1002a2b545ad806d0ca6194412f88eb087a113c057866f177a208405080e30c8a206a071c7db0f86206c402820d0b0d02be036801516b6194c0188651089e09e4561843d11d6097c56a85b50b42064c4148013015e04a410181d11346038c3d4881f0fb61f0c40c8805103a08340a085fc81c7039442f40a189ea209204dc7c1041a1ef2022c045001101b656180150cd62b7c03685770ca22d6c150843d088a0d92036c6510852194c12f8577002a2d6c56a8adf006224ac33580e30542168404d8b6500d9026e04d8abf0d05026e39d83630401020e39d868680db19bc4db82b900aa004c094838b115e064c07a80c50baa268c5ce86330dbe1a8c370881900da0ad43d48687068e12643ef899f0fad01b6094805506f2201200ac0310b6a25b450480830c1200544db86850d0603140f584d1040604e456f838a802b00c42da8a091146064c4b689b700da04e456f80150aee0282036c193006216842da896d114626dc50480830176165c04d806d002a11d4074865101d628544d1823702621fb4429886f0cbe03ba098c9a3046e01542e887430ec603bc3f287e90f7a1f9c3eb85550e3503be02a813110aa20c405c80ee8263015435d88b70262162c37341318dbe1a8435d88b703ca04c446686648263113c3d040eb908e1f7c41587c7107e21043fa82bb108503a610484b5115d01b6036809b832600c42d085b512da228c4db8a09046e020c304892b01d2037c23a898311ba06cc13f825f040607ac0f481e703da153456484f10c6a18dc2878145062604a4022809b00d203ac402820d0fb503ae410805502fa12dc02a87df105620f43d680910171020e01885b51412228c0c9896d0ca6194400a80830aee04e413780eb087a02863ed80a1105103ae01885a10b6a228c504819312da020c09c8129002a194c13788af0aee097c02a84750cde26dc1e082b901ea03142ea89a3173a1d0c36f87370d42304c0e484990d0e0ad425940c58d0a042c3414083802a19442148653032600c42da896d010603144db83c107fa03ac07ac02509a20f12075c5b5141219bc2d089a304be24ac06f88a312da02ec23a859704f224e416681290d0e1a1424c85bd0c0e208c07280eb01ea201a072c7e5101e20fc32480e481eb04a407587d90f82203440587a7119a1d6c1e140eb80220ae402a881b0c9203943f487bd0fc2155439389d30eaa0c4c3478a3681cb08342e340c58106005403686510ca6113c13c406d806216840c989a3002a194421485b51412228c4b684750b2e29fc21e80c50ba21f6c0628821142a08dc02a88230f86292c46687550ec21cd438886bf0946083c108881b0826105453c806d01ea115c3d740c58fda1f54432886b17aa0a0a041c651087a03143138631041200c42d085b5114602ec49580df0ca603ac0988129002a064c0ae865101d20394504896d0b66074452584cf045606ec0e78321066e184c4b385610a8a15040de8083021906ee21482b5049e06ec2de86070cfe1e6c39c881b038a104a115c817041a1fb2062c0310b4216d405d892b01be194c075813114fe005432880e901ca2824451819312da11d42d9843d018a074605785d513aa0f04012810b0d09031611b812902ba097c52584cf1042) (q (ReplayFast.packedGroup 6 0x1bd43ac863f0a3a165c2d2866913d2201201cc7590d822fe410587fe806f01b41ea858110990016018868703f20ad404b80e7089219bc3288655158626a423d825f045e010c40280a3010629c41678b9d04f20a8407e811309da1244246834b00aa0ae40538047000a2c1401b80390c7613c435c88af0e861afc37f86f1010d028e2248b2718160d9c502817880871a1c01881f9045e1124328855108f626a4561865501ce2084009866f029e0b1416485a5013a071459389a3173a09e4465859700aa0ae41df84c109ce028c4b5848f069e010c57382f90c76082436840978062025c34381f917b1025e018844900420efc260860d012e1952073c031089212ec32a80e700420efc09684c1012e1832073c4bb08761a1c4618b830671022e009808a80631a142248031122a1fc422480310ca2159441088231586209c279823308922454328865504e62b0c2b2818301ce097c34182b50932103440282130026071407787c90f421f1c1ea809500aa08aa077c1c5100a084c00984ff0e061c140b586e10866213c42187b707aa112c04a80ee81cf08cc19c408b812a08da018c4490ca2089411c8a9d0466004c337857508f61a0c25d8b9d104e022c20c848d00aa0ae401887630b36208a045c4490caa11ec1128685018a2e040128279153a1a0c25d8b9d03e20ad412f86510aa208e441080130cde29c40b782a10b2e221405d80d1022a039c27783430696103c05382b9103201a4264808b12de009c2ca84f1047a08fc42687e70ffa08c4075423f8e8e1f6a11ec7cf0f7a1efc12386fd0a3508e61198225115d08ce3428683058e1cea112cb81018a303c01240fb858a03ec2338685123e09c425f873b097a07cc112409d891a29ac04a84490caa17fc44f840f013a1312118c1c50cc6053c402422f806a112448a838b0962005439d86830d9e2a742d585f082b318ec3c185f70072056436c421d843a1c2a115c64d15c506e60dc84c6844b08841b48888843f19bc3ed8a8300f1086e286822113c6178c02c86b7036e0a544e080251732284a103c5550416050411786f70de205ac44385810ce206ba0a3c9ad12b904060a381010005051e43e8101019904ce58f855d0266086413684f70eba1ab4008801705621d7c0a3420384da086412b88df020e2d0a100c26d043205ec12b88df02af041c0444125824a055a031c56507ce018a032c0650ab5006618684e9079224f429b80190a5100262848008839726fc5b641c794aa2d845694121893a11dc1e785530d16071c3cd872d02420fda0b7ca710026094c0e58b8107f1017e02f814d00b1012e108804b0465020e0b78b29010507ee02c863a83db2f8c10d41eb8c7a12a20f4cb9d04d1038e0c980e281d718fc075403b802600ea0c5c553031502e632080b883cf19341ff41e1802a1dc20efc9ab1119077632483d683b72e345e141d180aa0a120e3c6430e2506ee3258718836713ec10341af8c9622ca0d5c645098501d6326807483471914563419b891a0dea0cac361032906661f085268237088408d41978bbe269a0c2c3c70081019643a89aa80b30f8c032400980b2002205fc0bf0011030e0618008810b0214004405380a60022064c0c9001100de01b8008807300e4004406587ca002201fc03f0011009e0138008800b001403240cd800a0332001c0030199022600180888117000c045417d864610fc212417983761a0a0bac67512462042074c0e9106505ce40e83cf103105be59482cd0cf505a63d487c304ca1fc20a7c14f05920b1c33d414f8d0e1a142f3873a8297129c40d4149906e10b442841478eea08f20a2c0250bc2258a096c439097101260e28049098d049e10584f304c2155433b40fb962a0b143438685097e12f458b40f394aa0aac450871e81d7082c0a081de81c314342ef8a8f0d62276c05780c5058e1b2c26883a711a101fe2b280f300c601fc5bd408184e20204070863912be0d82070c2710882289c43b832d01c2042c075863703b903862f780e081d7110443b832d144e042c0ee88cb044608942eb40e18656107450940db821606ba065c327051626341b0806280d703ac3f8406383f624c2020c0e100c6228c07d8041028a0abc035814f04e62e9c121821f16f901ae070800b0aca03ec00880e100c6228c0208145055e04b424280150016004c03580db019618ec5bd8127178e18040b4833b0a860e04239412780c6038400a801300d6121406d80fb17c60c6c50b8827103220a4048879b0f52206c3f887390345032e31b821d171a0864190818e808303ec0318489090a122c451801501c2002c009806b0aba14142dc852f0296049c45380110c7601040fa81468083229c009804105ca032c0df4041914e066c004804108e5051e49d80f9181206fc2a482e5135605fa0a2c063090a0384005801300d605142b38147041222bc0ba826f03662dec50d894503fe02ac2958988828f03840058063090a03ec009882108ea01540e2882510321ea440f87db09ea1844541881b079a02e20a2c063090a03ec009801501c201ac410847503261184312862701b605f207dc063090a03ea099c55d066504b631c83ed07de05cc0a48008824f141416d4063802a0384005801300d6018c093844d11de1af420c412780c603ee00a80e10016004c035805515f2272c4aa8be304e2) (ReplayFast.packedGroup 6 0x1df4529856f14fa103c36b809e82a72a6c26a409785c6005436a8019012e00420a8c00503c200541f8414f83962352060c573092a246c060414b89960e6a0a4c7db0c7e20820a1c12300a904fe4718054827b2ab45e6413b89a2009416a8686826b103c2058a0905ce016204bc097003104b609685590f0904b63e9855510d1027e04f8010824f015422288aa8243088401282c301b1040e321825b04b2057c0814115824e1bfa007c8291496036c361879b0e7208dc40d811500d20154360800f006e045e1408820822b105440f842b1031003e13b800e8227106c2b881b882070ad4081410b802a218a081c29315f503f640f8043103503ee2158120800f1adc1be800681f3096c0ab825681ef16541d383ea81831be40a88a08816f002c22180b6816709b431c8635018200cc559409b803e008405382d680e71b34039809a8093012403885fa8147177c2868547014602ca077c2210ab50036353800c81cf15cc0a9823b0c6e25845c640bb8606101a03dc07b0046059439140998c92208a031cbdd0ccd001e00385150175012633a814b103900de4de8036808f141c03d85a30ea614bc3998592806f011c36a80db00c600dc2b78829042a2d5402481a908ea129404c40e58f3e1d443cd87390e5a2804215813f01ed0266525823700220264424882f0f6220f43f181a30d4a079204cca830cea1a945cf80550cea1e6c3cf87390ea2206c26d841307660c4c1a882f907ee2062048c4cd105d018e02a8037100a15bc023802300c6004436a882901b600a4321809103ea208a048c055043d018e2b7882900c62aa406d802880c72c7c2b78bb1142e25442828098808f00dc02a8829030a002c03880db0a0a018c10f8804806f15bc01a8037048a010201bc829006a201432e856f004600dc31b85050a161de406d8047128609b45598429087a01a411b8a4b142a05d43cd8739082a206a023c0db105206a42fd8091104500de2b783330eba0ac401b8987006a14cc1828b8d063609043ba804705f220a401181a913fe00443bc80db09a607d40f685fb01231e6c3b2859b104d00de2b783330eba005c4ff8011029a00dc3bc875f012208644a1826d0dc62acc21e8b4281231de42b78035004627fc00880e51052036c04840e5887a0c7c09a4037806a15bc1998023029a1d7415889ff171a1dd401b814d105200d43bc80db073a024618d81491496285c36480908047141c03d85a315a214bc0c6830b060a008c3a480ba811302240ed40db802a2f8a06bc1270ec503260298408818309b410c820102b1000e08180028177163c2c983a906d501e65618aa90ade1594402800514f6097c03c81631046190c0b9805510421f0c3ed84f302820834218407994f601544018827105201e415087f114e2208c0b981bc80f31f6c03c87f110421f0c41184f3040d02de19f800a814f270414b4099864e19840df809901f205f204bc56f061a245c04f8436811700e454e808a8073022c04b85bd0072029c05d40398b7a025c0458039016e02ec34186510d0a1114085865309a2008c1d580f9169e03041d0851102fe06441c583510272271c18840bb835220a205bc08b0352025c2de850512320c940598828816b298439b872b133502ce34180db0d09029e34186850596042c3298025049e0eac2a640a387561a0a01cc0390116025c2de843b03fa24c4051828a807300e404540a380221aaa04dc7290e6a2aea01cc5bd0071025e2b2808b904a209c2df8822810f088425783e113c6252c0b880c9023611c42d3802507a611a2041c3a70b2901fe2ae80d680db19642e08ad88087126c24f86b280330c342b7844506ae0d4c1cf801880731594498863500fd00de10c82a88013282415784951412246c0aa8009048218dc5c683070a6900265048155092a246c202853505ce0022018c6830d0a0b1c33e401d8ece06ba002c44911c200743ed84490caa19442a88031000a1cec2f385eb134607142ee84bd097e039c4108013030624541cb8b9d0116025425885a900aa165c08b80390cd625ac247836f006e1b6422f86370c72082436882f9104e209417b88230626172a01cca6f0176131201bc32f09c10076224865504be19442a8847b0062001439d85e70bd6268c07385bd1042004c00e814100720f2c318823713761d8c02180fb006e118a021c01301ce00e411b822d0062001439d85e70bba123420c403981ce206c009881d003a00e43a2822d0892195412f8031000a1cec2f385eb038a17740ec849901ce20840218805041a209c20c847512d6123422b8455038202d405b806d140a020c32480e510cd020e0a0863f13461afc2e288190de226c43db406d841a2e74027c5c51049010e00e84490ca2154401880050e76179c2f589a3038a039c41080fb173a010c2cb85a4808703ac3f8401d80721dbc3a288210c7e08b422486510aa211ec01880050e76179c2f589a3038a17740ec849901ce16f400987cf0f8e1f243e887d30c920f5456c88cf0b320d741af835b008609ec07d809d0f7e082c35d86df027a082c1ea822d0276050c0d3858b0dda1a4c34b801d009e02cc03986ae8087201420c8475033d00e6410863f045a112432a825f0ca2154423d8031000a1cec2f385eb134607142ee80e70026010c0a087cf0f8e1f2432483d500721b0407d809a8087)))) (q (q (ReplayFast.packedGroup 6 0x209a063c22104ba2abc0c08885036a2b22049c071005e272400a806d007e0bbc17480d9012609c43278b6f16860d3c0318021018d0366038802f139200fc16181631685024e03a80710442046c04981b5030102fe23b881e80b7015440c8821103603ec40f404780da01c4089402f806a01d4038802f00b615bc023405b80b60c3c01d405b805e00d4088402f882201b400a807500e2207402a80cb00b6071401c89a3007620a404d881f093a02fc08f881908ee208c1e786430cea1e6c3cc87650d821d0415f8455005e20840968523072a0b7c0b740bf8196016c01d843d00da01d40388361032a278c1c685170a3e1354175887707422d6202dc43d019601b401a801500ea01c405f80d913c6016c2898195010a077c19180dd003e0b0c061869e81bb01b40128b2909a9036600a80dd06c206dc08289c1000e02f404785f4817f16ac450815d017e18d41b083e9036e026451189c10ee60954191842501b203da05fc8a1110a08844f1805b015b144c2c280bf053901d603681390ad201c4047806300e9023e031803a80eb015440e88290cb6005401a809b00da17b404785190afa07f42b8842904d6292c2678a15046e174c0a788190f3e1d443cc87410f361ce43968429015a207432d847708ae11541fb84db01620d6417c83b312aa048403a833d0761053e32d80150ba61e643a0879b0e721cb403680550fc6215c42c882f107a167404a895514c2085c10781d1062a0002047c06d103e015440c8829103a127400a808b0136196c41186430cea1e6c3cf8751104e20a43218477093a09bc4aa893f0af223ec21484dd1036023c07d87b282870054045809b044201b440e83f30cb62a042b280cb14962e7c0a1826f128a053603486811035050e00a808b00da004409ac81f019b206c23b83f3173e015432281a30f361e7c39687390ea2266c17c8074819715940ff80ca813701b406d4003802a022c0e28041044219b42cb8003033a15fc412400380060a5a030c03b008208840308a09092a033c15581fb0cd2145c0e6829d01360332030c01500ee088401a866707ea2844030403b802a00ea077c0ef028501862228123081e0184580851703f5006e504801a824b086412d8b031565041628a8b0681bb0d840db8416819f125406740d9875e2ce426a40bb820a036200dc0590176006a053c22101ba029a08dc29701bb0a7c1568100817b08840f981f702360a5c06e825c8133089c5ed405d8abe141402e844507b10176186805d088a04d202ec6d7061a074c2af8965017a04941a48505127a100404c830d0b5e181c02e862c8133100436b830d0abe141449e80990b6e00440cd8a5a817b0c3402c814d12c9015e2c9858f16720ea458b401b80b2101c204830900ae006a02fc38b02a10026036801500321114186800900be101a05bc2191159026648d805d026902561ad847d08a9000e001829c80eb0fcc5cf84db10360ecc4bf8a60809710ac130820b03ba13cc1db81410e861aec31986bf183a0c5c37287370ec622dc351872905fa01d40258483017901e604c881a80db005454e84490ca215bc2bc806d030628144138821002a001441480b70fb605243e188030caa097c3288551029e20740a087f10732208c0b3820b143a05843b188250de62674538406d889219442bc87c3002a209c03c817d00da209203cc44902fa249432885790caa2a7405b80051052173404a807880db112449286510ade15440028a9d016e053c40e882909b21f6c0bf820f0422083440285a50b2e20842e087870eaa1d5c3b5877700da233c1ae835f06b61a4434a87250dd60ee40e1860282ff2a7441180051052170422486510ade154454e80b7029e2074321882102c316643c385c50eaa0f541ed83dd0ec21dac2918161036605ba0bec005153a112432a825f0ca215e400a8279006a1034402831b104a209c3f888230f86084c00e417989e61a72015c6450e6e1ce4395879b13360fec17d802a82eb16f44ab808a82e3004435589c3136615941b14147828e0bfa06bc4f301ae160208ac20b022a06ba04fc445013d05be348831882cb07bc25041598bd6244c33e853f16d9036600f82c901b1055e50b802881bb037408040cf89262824243889f019e06b20aac2b50155053e41481c50b9a293a0a1c221006a143410d81fb0b5605ec0db88b4824f2dbc06a411183fa005404b8036821f272447b40ff82221d2c08740f9844603e206ac30d06a60d5c1cf8aef14fa0f62044c0550112071c0aa40ab8b7a170c3428828813b18d42e7401d803a10ca044c143011202ac0a8813f013a078402a8149006a26841b340ab827e05240448055029e050c1718015093210d4020808b024e00d45b18915100a165c06a866b08ea015430e861b0c3220743f88a5910461f0c2c087630e821db40cf80fe8113005409f809d00aa02240aa803505c601040a18127104e2f8c414808b0c2e1864055816b0f3a19d4084c81d020f127440f40ab8c2e208c02a843507be022c30d853b0a7a0c4c0af88fd0846042426a80ab0d32166a04ec01500aa1234221809d14d6199c04a81d514221af415940899052010400a808b027e050c09380550c36185c30c8a4b17c6174c3cd876502aa0bcc4a688230a7a209c412815f1052137c136838f0d32080c083808882ab04fc0a4409f861a) (ReplayFast.packedGroup 6 0x50425581eb0315003e00187f101e6005401a8063000e22844428039003e18ec1b085a30272037c01f807100b6029414e8583001e038441182b50b2e20843ed81bb0f85003e0388003056a207402a87f11052285c525865b056e036c33c801b0f32008401287db0416208c27e800e80432a2c197401f910a018c06f88a1002a000c31c802f0b060a6c0fc8053005a00f401083af075a007a01ec58301e601c42fa8153007900b60798071103a00bc442806301be22842c1829b00a620a432d82b50b7a227416c820908ea03442d18035000609ec11b8a4b00ae285c33f827f0f361e6438087390fb6295c3a08457142e206c143802d06e5015e0388035002a000c02b40538bca230a017c89d05b2082444280f3000e228401c8035002a01c4001802f00a6015c3428683051e020c461405781b6003a029c02f113a000c00388a101e6018c09c888501be00fc01c85a3006a0054038854f05da16540da828f0d0a036c00d402f913a000c00388a101e6018c09c888501be00fc01c803116fe00ba01fc16517160a6a017c01501e6168c03880030412036c017403d8c72220201cc637015900be40e8829020e207432d87f10c8e1b0c3cd8819103a196c3238055079e045c360401b85b220a440e80550fe2006c007820b069a1f743ef87e30fce03ec3f5401b86420092007ca4b046e2074414865b0fe2191c00786c3173e01ac3cd872d0e021ce4074881b0036105425688ba804b2a9c2a3401f883e109c220803c800f001c45088850db6037c031400781e601c40db80070ccd006e1248355103500161ea8c230829000e0178003000a121c04340058082000e00182c5005e0884002801b0d0a119c50480f3075e02ec15583770049006e002802f0442033a002c003058a0014017868508ce023c07981590bd21da42958a130719000e0178221006a000c0fd8039007e03bc287801f00a6015c441801b0cda0a7414c81cd10f1006e017800300b20aac00d4059888a00ba02bc02f044202740fd405380b2111c064401f805e125423a806d00ba292c00a8039007e03bc0458221000607ec287809b103a20a432d881b07aa068c3cc874108ae02c400f811900ae09c403e8053088e02a202bc015013600e4017803f01de022c02e881b00da207c50481c108ea20a440e827b00c2015a02ec02f0442000c0fd803f0a1e00e4077805900da10d402e4061807200bc01f80ef0f5201b440f8221000607ec2878059085210bc40d805d810a2354211838d1471015e24e83d50cb6068c3cf873d08aa115c3a8868109ba136c0698a8906e21b4c354403f800600e40178221006a00545b5844502b6006c03082ab0b5606c40eb813d040900e60178221000607ec01a8505012e1df4222856f024d000e0178221019e000c45f83df00ba027a001c02f00062fec28880ef007200542b2872105a60b041a280a702ed000e0178b6b00da20a440e881f093a208c01c809b1052207432d80150c86015c0018067007d000e3cc876d005e088406780350cda000c2d5851502ba0262033c221055a0a24080825c80af16c4600403f807200d401f85150db608d404c403f80c200ba001c9a3005e088406780150cda2844001403981360054036881d1052196c017822102be05ec097812b02da18ec1e58a6507be285401c803b007e16c402b879911421d0451186db04aa093c058845906b216542de88230206208201fc03b05e220a201dc015025a042c42f85570f9900e60178221025e18ec1ef817b019e027a017c06d103e2064017803f008a00540368039038a00d403a8071103a019c01d88290136292c50a8675104611dc4148055103600dc07d80e50fc9007e010801f0241019e01f802f00da01c4110806701260b14342846701761da2049c1431051019e038870c808b0054413403f80e200bc036801500ea20740228067007e29fc04986851052026c5258011103e20641cc80cc812701d401a801100da01c411b8015103a0ad416288290136292c50a865b0cf21e6c39680e9072604d440c403f80e200fc16080bc807f01d40228a7f002200bc0368b9f0b7a01c40498067006a207402a8181007e0ad416182c514160094414809b14960e8c31083510f360be439681d106da206201fc221007e0972049c9c9129500fe03880bd00ea011453f801100ce00bc00a82211582046c5db82990b12227c31d803f03c60c042338b3880cf0114038802f00da207411088ad0a1a272403380a31052026c267865b15022e7c04985bd029a01b40228221115a1434038802f1392019c05184cf1502024c03a825d0a8a018c02d889f07060e1c515409384422cf42a389630642030c01f8299021a0ab408e4069862605d2033c50d008a0b0c1608144808b1594022405b945a13aa023c89f11421632022c05b0a26145431a807500da00d4038816300c6019c022804700d200bc0368b9f00e2207415a82c51052026c362881a808f018c036807100ea016c31a85150a2600d4023816300ce01140348475005e2e7c11b881d00aa088408d85890d0a20a404d8a4b142a208440c881b00561052022c0630442011406f88851132125c144828d119209742c880bd0301016e00a804700ea01c4017823700da00d440e82210c7627240498ab304e2018c06382b5058a20a404d865b0bb61e6c39680e900b6)) (q (ReplayFast.packedGroup 6 0x1b400188051032052c03b8b83002200643ed8821015615ec55b84190042209423a801f0ea9002640c801b0002025c1718025000201b4001880501b60022012c01b05c614e401d8013103a15ec02280150116000400188050f86198c01287db041a013c41040258fb618c4331882102c2209200dc1630036009c012890500062014005881d0cc60004015882300f2208427980e2805720640018805001608dc036881d003a11dc40d8663041a208c08986490f52209427d80b8804b1594012881d002601040328215002d009600d806d004a006c40c8a81003601b42288237000620143318565004e083400a8001003a24140c9881b008600ac06d87a9014625e439885fd0f86001c04588250e520a8c09b85970e4e1c442808457012a0142015c003100a08340368b9f00aa00040c9801d002a114411b866300861ea43e18129043e03fc39885fd0e5220a415181370e22028c22b845512ea2092013c0010fb5006e5b58077024600540008003100a00440c9881b0d72208c3ed87c3104e01e4106801b002620741ea80310292208427985c5028218cc52c86a31339006e0088031002f206c0018805105201b406d80010c8a00260a480288003253400d856f08ba2bf400a80110036005c0008009006e26f4002401b8002006c411401f8b321c9a00dc001003e207400d83f3004e09b410c8905024a00cc581892d01f1009e22e801f103a006c1e783f300aa005c0e287f10002000c4028213002a022c01d8022803f005c020401b8036268440c401b88a2005c0e2800100da000c00d827305e623e448487ab085208dc52e81e880371f0c04487f102ce192c00188050426005c0e280010036208440c882516ca04b4045882715f6008c2cc876307b60f74384876d15b2233c0d9845304fa069200dc169000620143f88213002e00040d7870302d6268c00a808b0076160200bc1c7103200040e3800b103a0f3c00f801b002e005400188050fe2084c331805508ba00ec411864b104e20843e1802309e6059c05582b50e1d008e325882102f21f0a00fc94d003611740b4401b8002071c005894d125a005c482800b021e02cc60f4017800615bc01140018c22206c036801701b6000c00d802f0246104410e881d003a206423b890f15f21ea45cf88050cc608dc02a80430aca2bf43f8801f03ce112c41288210a021cdc28186570e561d041908b91012a009c00040178822048c0368af9173e00540018805005e2074331823700aa0074021802b0a321574282833300f6194409983bd0fe2005c15882130c9a00b41c5890f173608741e48011031e11d42908313004e104c40c89eb016a1ce416e874f06ea0684412402d805a039c01a402b824620642b2882100560e5c329402b805e207400e85650822048c0368af9173e000c402823700aa010c015882901462bf43f8801f0f5100ae00e84770aca0054021841100da191401580cd00d2104a017caf9002600b4414806d01b600740218003100a00e40178a4c8073066405b8040805f1e6c39c84110246007402181c8805b20a403680db003a000c402825f04ea09b43f88355028d007e41283d50cc613d404481e6803b01b440f401b8d3602ba003c06d00060282002c05f0007001403680030fe21c5c105802d003e001c40d88251046207c3e18261002a209c26f801d02d60ad43ce81e1147620a2002c06d00061c5c116802d000a01c440e80fd103e2064012801a800b111403680030fe21c5c105822d003e00b45ce8007038a010440e881b01fa2094411881f09f6195413b87a9085e01bc002802f029100d62228036806311142b780d4805f030404f402d802a00b421a83df000e022c0fe89bd003e000c3f8803b006a181441187db01ae1f0a016c81903fa000c00f8007038a00d402a8071103a0f3c41387f1037a208a010c7c30902209200fc12300061fc440c806d006a007c18781cf0932008409c85250cd60a8401687e3045220f2016c03500e2207400184770dd1008601a800314ae09e4536401f803e000c3f888290c8e206401a801500e220741e78007038a1f6c41288270f86082c2e280371041007e01a806d00e220740fe8a4b004a007a007c4a504f22bda003c06d000e00b406d802101e601c440e8007005a20a432d80030fe2191c0078035002a044c031866902720a8401786c30cea14342de8046805f015400187f10f361bd43ed87c31042082c1308780805b00c402986ef0d0d008624c802d004220a2016c0f300e20422003c00708ea018a012c0bf1031001e07980070272018a00fc0031032207c00dc9550dd1001e00780f300e2007c00388230e2a065a003c0f300e22074414865b0006285c3f887170416007c00d802d046e003c003805504f6206440d881f104610ac039850d0bc600bc39b87990356012418985bd004900be215865b0e561d0c500848305f20b7403f882100560dca00fc01b005a03cc038800f006a000c3ed86690542007a016c0f300e2126452580218d06014c343401f9032005411b8113104e20843f8820b0c96015400f808d1036207c3e1842b0096059c130874709561e4c076859f03d61d34078401f8fe21ba4048401b81e601c411b800f006a005402a80030fe220645f187db0226018c3348139054203845ce8823104e2084105881b103e1f0c215816704c2) (q (ReplayFast.packedGroup 4 0xe2c01d813b018a16f4325881b0f8620840a483d502f1001e00580010006002445787f100da201402a80110cde004c40e82b90cc6001c002838b007604ec06280191045001e0048001001e015400880130016002400a800100da000c00380e1026100662de8022800b004c005800900da044c002401180160024000806d0006201406d81568017002c09180090fe207f43e180010fb6098400a882700160f7c21e88230aae025c410811502aa035a005c1fd000620140058013103a198c21e80090fe200043ed81730f86194430889bd000e154441188210b2e192c27980ea801700243f8800100da000c402882901b6191c0088029001615bc0a4400b9226002a008c00b0af2244a005c0010c22002c0888820801700540018001104e015400487f11052191c402865d063622bc00e800b103a127441188190b8613cc1e78b3a801300040368003100a006c00483f300aa004400c843d127e007c1708828803f00241f980110016006c00a800100da000c4de857b01e900660048015000201b43ed83f30022002c40e801d003606243d483c30e5e22dc06d857b087a24fc4de8021104d004600d800907e6032a004c01b00120044065883280230024411801b002a02045b581708013002400a8643105224144138013103a1894311801b0002) (ReplayFast.packedGroup 2 0x3100a01b400e800100121fc40058005030e1f6c40d80fd000e01ac3d4800d05c62062006c06f0c9a2664543804d08fe0a8c152800d0579001e4aa80058016001400b8005027e0042002c0050246001a002c82300121fc429c8003100a004c40e86630002002c03688af000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1822003 : (runProg 6 (evenMask 217) (s1822003,get4 s1822003 0) p1822003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h60 h62 h96 h100 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have u126 := (R (R (R Z4100 u32 32) u62 62) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4073,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1196,Z2147,Z2881⟩,⟨Z510,Z1450,Z2342,Z3257⟩,⟨(R u71 Z723 71),(R u100 Z1720 100),(R u57 Z2505 57),Z3575⟩,⟨(R Z947 u67 67),(R u70 Z1944 70),Z2729,Z3835⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4095 u32 32) u96 96),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1255 121),(R Z2219 u123 123),(R u57 Z2919 57)⟩,⟨Z569,Z1481,Z2389,Z3337⟩,⟨(R u1 Z806 1),(R u100 Z1775 100),Z2565,Z3665⟩,⟨Z1017,(R u71 Z1993 71),(R u126 Z2781 126),Z4015⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4126,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1320 u122 122),(R u124 Z2259 124),(R u57 Z2956 57)⟩,⟨Z616,Z1571,Z2419,Z3410⟩,⟨Z860,(R u100 Z1836 100),Z2632,Z3733⟩,⟨Z1057,(R u100 Z2043 100),Z2808,Z4034⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4148,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1377,Z2307,(R u57 Z3123 57)⟩,⟨(R u70 Z670 70),(R u1 Z1656 1),Z2463,Z3486⟩,⟨Z902,(R Z1875 u5 5),(R u124 Z2678 124),Z3784⟩,⟨(R u7 Z1124 7),(R u121 Z2096 121),Z2844,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4080,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1216,(R Z2166 u122 122),Z2889⟩,⟨(R Z522 u67 67),Z1457,(R u126 Z2363 126),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z730 71),(R u100 Z1730 100),(R u121 Z2522 121),Z3591⟩,⟨Z964,(R u70 Z1950 70),Z2739,Z3841⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4101 u32 32) u96 96),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1261 121),Z2223,(R u57 Z2923 57)⟩,⟨Z576,(R u126 Z1514 126),Z2396,Z3372⟩,⟨(R u65 Z828 65),Z1784,Z2571,Z3707⟩,⟨(R Z1027 u5 5),(R u71 Z2000 71),(R u126 Z2787 126),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z425,Z4132,Z425,Z425⟩,Z1346,(R u124 (R u100 Z2266 100) 124),(R u57 Z3013 57)⟩,⟨Z625,Z1576,Z2424,Z3424⟩,⟨Z876,(R u100 Z1843 100),(R Z2642 u123 123),Z3756⟩,⟨(R u70 Z1089 70),(R Z2061 u72 72),Z2818,Z4039⟩⟩,⟨⟨⟨Z474,Z4154,Z474,Z474⟩,Z1403,Z2317,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨(R u70 Z677 70),(R u65 Z1675 65),(R Z2484 u128 128),Z3519⟩,⟨Z913,Z1895,(R u100 Z2683 100),Z3792⟩,⟨(R u71 Z1142 71),(R u121 Z2104 121),Z2849,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4084,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1226 57),Z2170,(R Z2909 u128 128)⟩,⟨Z550,Z1466,(R u126 Z2371 126),Z3319⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1744 u66 66),(R u121 Z2529 121),Z3620⟩,⟨Z985,(R u7 Z1967 7),(R Z2750 u125 125),Z3868⟩⟩,⟨⟨⟨Z391,Z4116,Z391,Z391⟩,Z1292,Z2236,(R u57 Z2928 57)⟩,⟨Z580,(R u126 Z1526 126),Z2409,Z3378⟩,⟨(R u65 Z837 65),(R u100 Z1827 100),(R Z2589 u122 122),Z3713⟩,⟨Z1039,Z2005,Z2792,Z4024⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4136,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1356,Z2276,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z633,(R Z1582 u96 96),Z2430,Z3439⟩,⟨Z884,(R u100 Z1848 100),Z2647,Z3762⟩,⟨(R u70 Z1100 70),(R u57 Z2072 57),Z2834,Z4043⟩⟩,⟨⟨⟨Z487,Z4164,Z487,Z487⟩,(R u124 Z1411 124),(R Z2327 u125 125),Z3220⟩,⟨(R u7 Z691 7),(R u65 Z1682 65),Z2488,Z3563⟩,⟨Z929,(R u6 Z1909 6),(R u124 Z2688 124),Z3806⟩,⟨(R u71 Z1150 71),Z2112,Z2855,(R (R Z4064 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4091 u32 32) u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1246 121),Z2195,(R u57 Z2915 57)⟩,⟨Z561,(R Z1477 u125 125),Z2382,Z3327⟩,⟨(R (R Z789 u72 72) u96 96),(R (R Z1768 u3 3) u36 36),Z2541,Z3644⟩,⟨Z1000,(R u7 Z1977 7),Z2754,Z3882⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4122,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1306,(R u100 Z2254 100),(R u121 Z2944 121)⟩,⟨Z599,Z1546,Z2413,Z3386⟩,⟨Z849,(R u100 Z1831 100),Z2594,Z3719⟩,⟨(R Z1051 u69 69),(R (R Z2033 u8 8) u36 36),(R u126 Z2797 126),Z4028⟩⟩,⟨⟨⟨Z457,Z4142,Z457,Z457⟩,(R Z1371 u123 123),Z2302,(R u57 Z3116 57)⟩,⟨(R u6 Z647 6),Z1640,Z2435,Z3446⟩,⟨(R Z894 u66 66),Z1852,Z2660,Z3778⟩,⟨Z1110,(R u57 Z2080 57),Z2839,Z4049⟩⟩,⟨⟨(R Z496 u3 3),(R Z1422 u96 96),Z2331,Z3234⟩,⟨(R u7 Z703 7),Z1693,(R u57 Z2497 57),Z3569⟩,⟨Z937,(R u70 Z1935 70),(R u124 (R u100 Z2693 100) 124),Z3828⟩,⟨(R u71 Z1156 71),Z2139,Z2859,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1210 u72 72) u96 96),Z2150,Z2882⟩,⟨Z512,Z1451,Z2357,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z726 71),(R u100 Z1721 100),(R u57 Z2506 57),Z3577⟩,⟨(R Z948 u67 67),(R u70 Z1946 70),Z2730,Z3837⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4096 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1257 121),(R Z2220 u123 123),(R u57 Z2920 57)⟩,⟨Z570,Z1486,Z2390,Z3339⟩,⟨Z814,(R u100 Z1777 100),Z2567,Z3666⟩,⟨Z1019,(R u71 Z1994 71),(R u126 Z2784 126),Z4016⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4127,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1321 u122 122),(R u124 Z2261 124),(R u57 Z3010 57)⟩,⟨Z618,Z1572,Z2420,Z3412⟩,⟨Z863,(R u100 Z1837 100),Z2636,Z3735⟩,⟨(R u6 Z1060 6),Z2045,Z2811,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4149,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1378,Z2309,(R u57 Z3124 57)⟩,⟨(R u70 Z673 70),(R u1 Z1659 1),Z2466,Z3508⟩,⟨Z903,Z1883,(R u100 Z2679 100),Z3786⟩,⟨(R u7 Z1129 7),(R u121 Z2098 121),Z2845,Z4055⟩⟩⟩,⟨⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u57 Z1220 57),(R Z2167 u122 122),Z2897⟩,⟨(R Z526 u67 67),Z1460,(R u126 Z2365 126),Z3272⟩,⟨(R u71 Z732 71),(R u100 Z1731 100),(R u121 Z2523 121),Z3593⟩,⟨Z973,(R u70 Z1951 70),Z2745,Z3854⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4113,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1263,Z2224,(R u57 Z2924 57)⟩,⟨Z577,(R u126 Z1516 126),Z2398,Z3373⟩,⟨(R u65 Z830 65),Z1786,Z2579,Z3708⟩,⟨Z1032,(R u71 Z2002 71),(R u126 Z2788 126),Z4021⟩⟩,⟨⟨⟨Z431,Z4133,Z431,Z431⟩,Z1347,(R u100 Z2267 100),(R u57 Z3014 57)⟩,⟨(R Z627 u69 69),Z1578,Z2425,Z3425⟩,⟨Z878,(R u100 Z1844 100),(R Z2644 u123 123),Z3758⟩,⟨(R u70 Z1091 70),Z2064,Z2823,Z4040⟩⟩,⟨⟨⟨Z478,Z4157,Z478,Z478⟩,Z1404,(R Z2323 u125 125),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩,⟨(R u70 Z679 70),(R u65 Z1676 65),(R Z2485 u128 128),Z3521⟩,⟨Z916,(R Z1900 u69 69),(R u124 Z2684 124),Z3801⟩,⟨(R u71 Z1144 71),(R u121 Z2106 121),Z2850,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4085,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1229 57),Z2191,(R Z2910 u128 128)⟩,⟨Z551,Z1468,(R u126 Z2372 126),Z3320⟩,⟨Z772,Z1746,(R u121 Z2531 121),Z3632⟩,⟨Z988,(R u7 Z1968 7),(R Z2751 u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4117,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1293,(R u100 Z2251 100),(R u57 Z2929 57)⟩,⟨Z584,(R Z1528 u96 96),Z2410,Z3382⟩,⟨Z840,(R u100 Z1828 100),(R Z2591 u122 122),Z3715⟩,⟨Z1041,Z2011,(R u126 Z2793 126),Z4025⟩⟩,⟨⟨⟨Z451,Z4139,Z451,Z451⟩,Z1360,Z2294,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u6 Z635 6),(R Z1583 u96 96),Z2431,Z3441⟩,⟨Z886,(R u100 Z1849 100),Z2648,Z3763⟩,⟨(R u70 Z1102 70),(R u57 Z2074 57),Z2836,Z4044⟩⟩,⟨⟨Z490,(R u124 Z1416 124),(R Z2328 u125 125),Z3231⟩,⟨(R u7 Z694 7),(R u65 Z1684 65),(R u57 Z2490 57),Z3564⟩,⟨Z931,(R u6 Z1912 6),(R u100 Z2689 100),Z3823⟩,⟨(R u71 Z1152 71),Z2117,Z2856,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4092 u32 32) u96 96),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1249 121),Z2209,(R u57 Z2916 57)⟩,⟨Z563,(R Z1478 u125 125),Z2383,Z3328⟩,⟨(R (R Z790 u72 72) u96 96),(R (R Z1769 u3 3) u36 36),Z2562,Z3645⟩,⟨Z1002,(R u7 Z1978 7),Z2760,Z3883⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4123,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),(R u124 Z2255 124),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R Z601 u5 5),Z1547,Z2414,Z3388⟩,⟨Z854,(R u100 Z1833 100),Z2615,Z3721⟩,⟨(R Z1053 u69 69),(R (R Z2034 u8 8) u36 36),Z2802,Z4031⟩⟩,⟨⟨⟨Z459,Z4143,Z459,Z459⟩,(R Z1372 u123 123),Z2303,(R u57 Z3117 57)⟩,⟨(R u70 Z664 70),(R u1 Z1644 1),Z2456,Z3469⟩,⟨(R Z895 u66 66),Z1860,Z2674,Z3780⟩,⟨(R u7 Z1113 7),(R u57 Z2081 57),Z2840,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R Z500 u3 3),Z1428,Z2333,Z3235⟩,⟨(R u71 Z714 71),Z1701,(R u57 Z2499 57),Z3570⟩,⟨Z939,(R u70 Z1938 70),Z2712,Z3829⟩,⟨Z1158,Z2140,Z2863,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4077 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1214 u72 72) u96 96),Z2161,Z2883⟩,⟨Z516,Z1453,(R u126 Z2358 126),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z727 71),(R u100 Z1722 100),(R u121 Z2516 121),Z3578⟩,⟨(R Z950 u67 67),(R u70 Z1947 70),Z2733,Z3839⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4097 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1258 121),(R Z2221 u123 123),(R u57 Z2921 57)⟩,⟨Z574,Z1487,Z2392,Z3341⟩,⟨(R u65 Z821 65),(R u100 Z1778 100),Z2568,Z3690⟩,⟨Z1022,(R u71 Z1997 71),Z2785,Z4017⟩⟩,⟨⟨⟨Z417,Z4128,Z417,Z417⟩,Z1344,(R u124 (R u100 Z2263 100) 124),(R u57 Z3011 57)⟩,⟨Z619,Z1573,Z2421,Z3417⟩,⟨Z873,(R u100 Z1839 100),Z2639,Z3737⟩,⟨(R u6 Z1071 6),(R u100 Z2048 100),Z2815,Z4037⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4152,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1383,Z2311,(R u126 Z3204 126)⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),Z2472,Z3509⟩,⟨Z905,Z1886,(R u124 (R u100 Z2681 100) 124),Z3787⟩,⟨(R u7 Z1130 7),(R u121 Z2100 121),Z2846,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4082,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u57 Z1223 57),(R Z2168 u122 122),(R Z2906 u128 128)⟩,⟨Z527,Z1462,(R u126 Z2367 126),Z3317⟩,⟨Z735,(R u100 Z1733 100),(R u121 Z2525 121),Z3603⟩,⟨Z975,(R u7 Z1962 7),(R Z2747 u125 125),Z3861⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,Z2227,(R u57 Z2925 57)⟩,⟨Z578,(R u126 Z1517 126),Z2399,Z3375⟩,⟨(R u65 Z832 65),Z1789,Z2583,Z3710⟩,⟨Z1035,(R u71 Z2003 71),(R u126 Z2790 126),Z4022⟩⟩,⟨⟨⟨Z437,Z4134,Z437,Z437⟩,Z1350,(R u124 Z2268 124),(R u57 Z3015 57)⟩,⟨(R Z628 u69 69),Z1579,Z2427,Z3427⟩,⟨Z880,(R u100 Z1846 100),(R Z2645 u123 123),Z3759⟩,⟨(R u70 Z1093 70),(R u57 Z2067 57),Z2824,Z4041⟩⟩,⟨⟨⟨Z481,Z4158,Z481,Z481⟩,(R u124 Z1405 124),(R Z2325 u125 125),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z686,(R u65 Z1679 65),(R Z2486 u128 128),Z3524⟩,⟨Z926,(R Z1901 u69 69),(R u100 Z2685 100),Z3803⟩,⟨(R u71 Z1146 71),(R u121 Z2107 121),Z2853,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4086,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),Z2193,(R Z2911 u128 128)⟩,⟨Z554,Z1471,(R u126 Z2374 126),Z3321⟩,⟨Z778,Z1760,(R u121 Z2532 121),Z3641⟩,⟨Z994,(R u7 Z1971 7),(R Z2752 u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4118,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1294,(R u124 Z2252 124),(R u121 Z2942 121)⟩,⟨Z590,Z1534,Z2411,Z3384⟩,⟨Z845,(R u100 Z1829 100),(R Z2592 u122 122),Z3716⟩,⟨Z1045,Z2019,(R u126 Z2794 126),Z4026⟩⟩,⟨⟨⟨Z453,Z4140,Z453,Z453⟩,Z1365,Z2297,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u6 Z638 6),(R Z1584 u96 96),Z2432,Z3443⟩,⟨Z889,(R u100 Z1850 100),Z2651,Z3775⟩,⟨(R u70 Z1103 70),(R u57 Z2076 57),Z2837,Z4047⟩⟩,⟨⟨Z493,(R u124 Z1417 124),Z2329,Z3232⟩,⟨(R u7 Z697 7),(R u65 Z1685 65),(R u57 Z2493 57),Z3566⟩,⟨Z933,(R u6 Z1918 6),(R u124 (R u100 Z2690 100) 124),Z3826⟩,⟨(R u71 Z1153 71),Z2126,Z2857,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4093 u32 32) u96 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1251 121),Z2214,(R u57 Z2917 57)⟩,⟨Z565,(R Z1479 u125 125),Z2385,Z3331⟩,⟨(R (R Z791 u72 72) u96 96),(R u100 Z1773 100),Z2563,Z3651⟩,⟨Z1004,(R u71 Z1988 71),Z2765,Z3884⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4124,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1318 u122 122),(R u124 (R u100 Z2257 100) 124),(R u57 Z2954 57)⟩,⟨(R Z602 u5 5),Z1549,Z2416,Z3390⟩,⟨Z856,(R u100 Z1834 100),Z2616,Z3722⟩,⟨(R Z1054 u69 69),(R u100 Z2038 100),Z2806,Z4032⟩⟩,⟨⟨⟨Z460,Z4146,Z460,Z460⟩,(R Z1374 u123 123),Z2304,(R u57 Z3118 57)⟩,⟨(R u70 Z667 70),(R u1 Z1650 1),Z2458,Z3472⟩,⟨(R Z897 u66 66),Z1866,(R u124 Z2675 124),Z3782⟩,⟨(R u7 Z1118 7),(R u57 Z2083 57),Z2841,Z4052⟩⟩,⟨⟨Z503,Z1430,Z2334,Z3236⟩,⟨(R u71 Z720 71),Z1710,(R u57 Z2502 57),Z3572⟩,⟨Z942,(R u70 Z1940 70),Z2721,Z3830⟩,⟨Z1176,Z2141,Z2868,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1215 u72 72) u96 96),(R Z2164 u122 122),Z2888⟩,⟨(R Z521 u67 67),Z1455,(R u126 Z2361 126),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z729 71),Z1727,(R u121 Z2519 121),Z3579⟩,⟨Z951,(R u70 Z1949 70),Z2738,Z3840⟩⟩,⟨⟨⟨Z368,(R (R Z4098 u32 32) u96 96),Z368,Z368⟩,(R u121 Z1260 121),(R Z2222 u123 123),(R u57 Z2922 57)⟩,⟨Z575,(R (R Z1505 u32 32) u62 62),Z2394,Z3353⟩,⟨(R u65 Z824 65),(R u100 Z1780 100),Z2570,Z3696⟩,⟨(R Z1025 u5 5),(R u71 Z1999 71),Z2786,Z4018⟩⟩,⟨⟨⟨Z421,Z4131,Z421,Z421⟩,Z1345,(R u124 Z2265 124),(R u57 Z3012 57)⟩,⟨Z622,Z1575,Z2422,Z3422⟩,⟨Z875,(R u100 Z1842 100),(R Z2641 u123 123),Z3739⟩,⟨(R u6 Z1073 6),(R u100 Z2054 100),Z2817,Z4038⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4153,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1389,Z2315,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),(R Z2482 u128 128),Z3512⟩,⟨Z907,Z1889,(R u124 Z2682 124),Z3789⟩,⟨(R u71 Z1139 71),(R u121 Z2102 121),Z2847,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4083,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1225 57),(R Z2169 u122 122),(R Z2907 u128 128)⟩,⟨Z528,Z1465,(R u126 Z2369 126),Z3318⟩,⟨Z752,Z1736,(R u121 Z2528 121),Z3613⟩,⟨Z979,(R u7 Z1965 7),(R Z2748 u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4115,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1291,Z2230,(R u57 Z2926 57)⟩,⟨Z579,(R u126 Z1525 126),Z2401,Z3376⟩,⟨(R u65 Z834 65),(R Z1798 u67 67),(R Z2588 u122 122),Z3712⟩,⟨Z1037,(R u71 Z2004 71),Z2791,Z4023⟩⟩,⟨⟨⟨Z440,Z4135,Z440,Z440⟩,Z1353,(R u124 (R u100 Z2269 100) 124),(R u124 Z3098 124)⟩,⟨(R Z631 u69 69),(R Z1581 u96 96),Z2429,Z3437⟩,⟨Z882,(R u100 Z1847 100),(R Z2646 u123 123),Z3760⟩,⟨(R u70 Z1097 70),(R u57 Z2070 57),Z2833,Z4042⟩⟩,⟨⟨⟨Z484,Z4161,Z484,Z484⟩,(R u124 Z1410 124),(R Z2326 u125 125),Z3211⟩,⟨(R u7 Z688 7),(R u65 Z1681 65),(R Z2487 u128 128),Z3546⟩,⟨Z928,(R Z1902 u69 69),(R u124 (R u100 Z2687 100) 124),Z3805⟩,⟨(R u71 Z1148 71),(R u121 Z2109 121),Z2854,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4089,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1235 57),Z2194,(R u57 Z2914 57)⟩,⟨Z559,(R Z1476 u125 125),Z2377,Z3325⟩,⟨(R (R Z786 u72 72) u96 96),Z1763,Z2537,Z3642⟩,⟨Z999,(R u7 Z1974 7),Z2753,Z3881⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4119,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1297,Z2253,(R u121 Z2943 121)⟩,⟨Z596,Z1545,Z2412,Z3385⟩,⟨Z847,(R u100 Z1830 100),(R Z2593 u122 122),Z3718⟩,⟨Z1048,Z2025,(R u126 Z2796 126),Z4027⟩⟩,⟨⟨⟨Z454,Z4141,Z454,Z454⟩,(R Z1370 u123 123),Z2299,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u6 Z644 6),(R Z1585 u96 96),Z2433,Z3445⟩,⟨(R Z892 u66 66),(R u100 Z1851 100),Z2654,Z3776⟩,⟨Z1105,(R u57 Z2078 57),Z2838,Z4048⟩⟩,⟨⟨(R Z495 u3 3),(R u124 Z1421 124),Z2330,Z3233⟩,⟨(R u7 Z700 7),Z1687,(R u57 Z2496 57),Z3568⟩,⟨Z935,(R u6 Z1923 6),(R u124 Z2691 124),Z3827⟩,⟨(R u71 Z1155 71),Z2138,Z2858,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),(R (R Z4094 u32 32) u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),(R Z2217 u123 123),(R u57 Z2918 57)⟩,⟨Z567,(R Z1480 u125 125),Z2388,Z3335⟩,⟨Z792,(R u100 Z1774 100),Z2564,Z3661⟩,⟨Z1013,(R u71 Z1991 71),Z2766,Z3885⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4125,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1319 u122 122),(R u100 Z2258 100),(R u57 Z2955 57)⟩,⟨Z612,Z1550,Z2418,Z3408⟩,⟨Z858,(R u100 Z1835 100),Z2626,Z3724⟩,⟨(R Z1056 u69 69),(R u100 Z2042 100),Z2807,Z4033⟩⟩,⟨⟨⟨Z466,Z4147,Z466,Z466⟩,Z1375,Z2306,(R u57 Z3122 57)⟩,⟨(R u70 Z668 70),(R u1 Z1653 1),Z2459,Z3483⟩,⟨Z898,Z1869,(R u100 Z2676 100),Z3783⟩,⟨(R u7 Z1120 7),(R u121 Z2093 121),Z2843,Z4053⟩⟩,⟨⟨Z504,Z1431,Z2340,Z3237⟩,⟨(R u71 Z721 71),(R (R Z1716 u2 2) u36 36),(R u57 Z2503 57),Z3574⟩,⟨(R Z945 u67 67),(R u70 Z1941 70),Z2722,Z3833⟩,⟨(R (R Z1184 u8 8) u32 32),Z2143,Z2880,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1822003 ok1822003)
