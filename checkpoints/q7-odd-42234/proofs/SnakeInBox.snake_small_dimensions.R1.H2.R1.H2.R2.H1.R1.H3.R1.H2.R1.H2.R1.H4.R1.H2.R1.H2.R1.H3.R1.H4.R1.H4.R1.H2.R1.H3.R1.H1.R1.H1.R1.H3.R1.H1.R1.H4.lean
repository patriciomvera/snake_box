import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104396091627) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 3473751) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559987) (lf 16107913328) (lf 105016045559987) (lf 105016045559987)) (lf 48933972254741)) (node (node (lf 1302673) (lf 132507192074449) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 1187973) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405487) (lf 122610245066955)) (node (node (lf 47832446984211) (lf 8523849841) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 16912539772) (lf 106114751766697) (lf 106114751766697)) (lf 13758931139) (lf 122060556337312)) (node (node (lf 14832345243) (lf 3211559) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835849238) (lf 102266661453876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 62129454243941))) (node (node (node (lf 1089541) (lf 9298240007368016167084) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 3408231) (lf 56628003282983) (lf 56628003282983)) (node (lf 1548349) (lf 136355146301546) (lf 1548349) (lf 1548349)) (lf 48934106488855)) (node (node (lf 1319057) (lf 811091) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 1785861) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751548590) (lf 16980353243)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840803) (lf 14228267092) (lf 3959840803) (lf 3959840803)) (lf 14430036163) (lf 15369789603)) (node (node (lf 10805829787) (lf 3195187) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023607) (lf 125356540198966) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 69826438291535) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 3359091) (lf 127005875298467) (lf 127005875298467)) (lf 106115557187741) (lf 999917878962077846)) (node (node (lf 14161207443) (lf 136904768684216) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 1187847) (lf 12684992677) (lf 12684992677)) (lf 106115691389105) (lf 69825364418639)) (node (node (lf 119309428007061) (lf 3162383) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638579221) (lf 16912621692) (lf 31339638579221) (lf 31339638579221)) (lf 14564253833) (lf 128108474425541)) (node (node (lf 12953329823) (lf 3391803) (lf 12953329823) (lf 12953329823)) (node (lf 101717107974313) (lf 138550948364346) (lf 101717107974313) (lf 101717107974313)) (lf 1712335) (lf 61030211084331))) (node (node (node (lf 1417361) (lf 140203773485231) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 3375485) (lf 97318121824421) (lf 97318121824421)) (lf 9298010295745849426076) (lf 136903762043033)) (node (node (lf 99516339626131) (lf 16980345020) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 14228185172) (lf 11745452199) (lf 11745452199)) (lf 5570601027) (lf 140202699612367)) (node (node (lf 120409073885339) (lf 3522841) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 139648178307096) (lf 101716973625493) (lf 101716973625493)) (lf 1486230763086635074) (lf 13208364209916567371846)) (node (node (lf 11476983971) (lf 3211591) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184553) (lf 128657088397396) (lf 136902151184553) (lf 136902151184553)) (lf 14295916691) (lf 1071985919098699946)))) (node (node (node (node (lf 548899) (lf 130307900350669) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399648923) (lf 126459138850916) (lf 103916399648923) (lf 103916399648923)) (lf 12544182333624451366932)) (node (node (lf 1433735) (lf 132507057856689) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 12080021509) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372703) (lf 999920078253867210)) (node (node (lf 87421443301523) (lf 8523751489) (lf 87421443301523) (lf 87421443301523)) (node (lf 7084346957107568115856) (lf 10201735192) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552530086) (lf 14631206964) (lf 855785096552530086) (lf 855785096552530086)) (lf 13758980293) (lf 62129454243881))) (node (node (node (lf 565253) (lf 9298240007367613317292) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 3359083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (lf 12617996333166656897046)) (node (node (lf 1543675923) (lf 1859795) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 15435874309) (lf 1417261) (lf 1417261)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 1786001) (lf 12550840499) (lf 12550840499)) (lf 15503909063) (lf 15772442819)) (node (node (lf 10671579287) (lf 3473717) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542185) (lf 136351656640566) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 136905372803301))) (node (node (node (lf 9740061023700435124228) (lf 140203907735787) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 3506547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139100906021045) (lf 48934106603545)) (node (node (lf 1220629) (lf 8389615675) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 10201653272) (lf 1433647) (lf 1433647)) (lf 106115557171361) (lf 14967070935)) (node (node (lf 7969822190145161576596) (lf 3326223) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93089501971846011145191444) (lf 98966247473176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15638143173) (lf 128108474179749)) (node (node (lf 12953329817) (lf 3195197) (lf 12953329817) (lf 12953329817)) (node (lf 106115288719513) (lf 14631305280) (lf 106115288719513) (lf 106115288719513)) (lf 16174948557) (lf 109412288176132714901618730))) (node (node (node (lf 1679493) (lf 9372026984762366017710) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 3359103) (lf 101716168335497) (lf 101716168335497)) (lf 69823350956091) (lf 16711885013)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 1785991) (lf 16040452263) (lf 16040452263)) (lf 15235326147) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 105564391079976) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 8338730055520019054755) (lf 3260747) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9150449853405433594024) (lf 139652204838996) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14698569923) (lf 68726792478821)))) (node (node (node (node (lf 1597573) (lf 139104396091621) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3514795) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015911211163) (lf 138553766936676) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573217476)) (node (node (lf 1695919) (lf 1085498367919587504) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 12482723845) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309487) (lf 999919527894007962)) (node (node (lf 118208171548823) (lf 8121098305) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 12080783412) (lf 1466419) (lf 1466419)) (lf 15369674949) (lf 7181492323)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 855784546461073558) (lf 136351522422836) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906513101) (lf 66527500738601))) (node (node (node (lf 1613957) (lf 69826572574823) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 3309933) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738221977629) (lf 139654889193596) (lf 35738221977629) (lf 35738221977629)) (lf 122610110882003)) (node (node (lf 1812127763) (lf 2039929) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 16107044869) (lf 7315365933) (lf 7315365933)) (lf 4362592289) (lf 16980353237)) (node (node (lf 84628054144109948558278664) (lf 3211529) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12282388643) (lf 15436226662) (lf 12282388643) (lf 12282388643)) (lf 127008023109831) (lf 57731139018789)) (node (node (lf 14966579351) (lf 3408183) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119913) (lf 116560715481146) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 136904835899561))) (node (node (node (lf 368657) (lf 132507192058063) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 3408249) (lf 22542605918217) (lf 22542605918217)) (lf 106115557138589) (lf 14564384981)) (node (node (lf 46732801122323) (lf 2072701) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 12080701492) (lf 3154468903) (lf 3154468903)) (lf 869299194305118384) (lf 14967038159)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (node (lf 11363464594523139899412) (lf 116558433779736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15638077577) (lf 1044961022799544484)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297241) (lf 131954281152576) (lf 136901614297241) (lf 136901614297241)) (lf 5839167571) (lf 131407411962059))) (node (node (node (lf 918828892453732484) (lf 9372022478413690945710) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 3473791) (lf 128104984289445) (lf 128104984289445)) (lf 69823216705591) (lf 1777817)) (node (node (lf 7822122132367603810436) (lf 14093884496544365527102) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 15436144742) (lf 62126769446953) (lf 62126769446953)) (lf 14161633475) (lf 14967054497)) (node (node (lf 4093911069) (lf 3244321) (lf 4093911069) (lf 4093911069)) (node (lf 34638441930775) (lf 125355600674856) (lf 34638441930775) (lf 34638441930775)) (lf 129207314768067) (lf 131407143526599)) (node (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064487963) (lf 128657222615126) (lf 33539064487963) (lf 33539064487963)) (lf 51133264076883) (lf 68726792478765)))) (node (node (node (node (lf 1335443) (lf 139104396091565) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 3457381) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855787295844221082) (lf 136354877866086) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740)) (node (node (lf 270353) (lf 1085497268139327664) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 14227767301) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866527) (lf 1567303803253391388)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 12483436602) (lf 3557187603) (lf 3557187603)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 6375596059) (lf 3211569) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813337) (lf 105565330604086) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 15638257893))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 3408241) (lf 127005338443943) (lf 127005338443943)) (lf 95507501207548606221221916) (lf 122609976533143)) (node (node (lf 12013707411) (lf 16712007896) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 16912449541) (lf 15906218155) (lf 15906218155)) (lf 96716463925156082222497824) (lf 139103053717709)) (node (node (lf 84628054252200188107194376) (lf 3244301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 6863008549520194945170) (lf 16107315312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15637995717) (lf 13134550210374361710628)) (node (node (lf 10625612834976808796176) (lf 3522871) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 66524816023577) (lf 126456320278586) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 16175145129))) (node (node (node (lf 630789) (lf 140203773485287) (lf 630789) (lf 630789)) (node (lf 89464347790445215167578120) (lf 3506553) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139100905971885) (lf 16711885015)) (node (node (lf 46732801187861) (lf 14020088513050138345532) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 12483354682) (lf 11879702699) (lf 11879702699)) (lf 869298094524989600) (lf 17114587295)) (node (node (lf 10404224882845128286226) (lf 3408153) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995749) (lf 126454038577176) (lf 103915996995749) (lf 103915996995749)) (lf 1044953874094915720) (lf 57731273482279)) (node (node (lf 11208532131) (lf 3178821) (lf 11208532131) (lf 11208532131)) (node (lf 101716973658265) (lf 117661971955796) (lf 101716973658265) (lf 101716973658265)) (lf 5839151123) (lf 1071986469458690250))) (node (node (node (lf 385055) (lf 111225344864161882050265136) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 1106053) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216672799) (lf 122610379350219)) (node (node (lf 47830433718291) (lf 17114579134) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 16107233392) (lf 132503030849709) (lf 132503030849709)) (lf 55531042021443) (lf 14832771233)) (node (node (lf 85837127663781805736280084) (lf 3227941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638307581975) (lf 136350717116456) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 1044962122311188646)) (node (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (node (lf 67623924883483) (lf 139652339056726) (lf 67623924883483) (lf 67623924883483)) (lf 51132995624981) (lf 68726792429613))))) (node (node (node (node (node (lf 286725) (lf 132507057873101) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 3490135) (lf 125905424130211) (lf 125905424130211)) (node (lf 105016045559979) (lf 16644784248) (lf 105016045559979) (lf 105016045559979)) (lf 51132995510293)) (node (node (lf 1433745) (lf 132507192074417) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 10201636888) (lf 1400875) (lf 1400875)) (lf 106115691405471) (lf 122610245066907)) (node (node (lf 47832447049751) (lf 8523849793) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 17046683655) (lf 132503030833321) (lf 132503030833321)) (lf 14295802051) (lf 122060287901856)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 105565196386356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 66527500755045))) (node (node (node (lf 73733) (lf 8855504637150434525356) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 3424615) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738222026805) (lf 138554169589866) (lf 35738222026805) (lf 35738222026805)) (lf 52232641470487)) (node (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 1785989) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751548574) (lf 14832853149)) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840787) (lf 14362001425) (lf 3959840787) (lf 3959840787)) (lf 15503777987) (lf 15772475619)) (node (node (lf 10805829783) (lf 3375413) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 126456051843126) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 16712016103))) (node (node (node (lf 1630343) (lf 69826438291503) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 3391859) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472891) (lf 999917328870719638)) (node (node (lf 12013756563) (lf 136904768684216) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 1105937) (lf 15906218149) (lf 15906218149)) (lf 106115691389089) (lf 69825364418591)) (node (node (lf 101715631349897) (lf 3211535) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661834773) (lf 17046683665) (lf 33538661834773) (lf 33538661834773)) (lf 14564335813) (lf 128108474425509)) (node (node (lf 106113677893785) (lf 3440955) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974297) (lf 139650460008506) (lf 101717107974297) (lf 101717107974297)) (lf 16174948559) (lf 59930565173291))) (node (node (node (lf 1679505) (lf 140203773452495) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 3391869) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808193998979228) (lf 1777877)) (node (node (lf 117108525670547) (lf 139104060407996) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 14362001415) (lf 12819226795) (lf 12819226795)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 102815008776339) (lf 3162395) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 98967321215016) (lf 103915996881045) (lf 103915996881045)) (lf 1486246156383649867) (lf 13208364209916567371814)) (node (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (lf 14698602707) (lf 1941613)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900350637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3277151) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399583387) (lf 128658162139236) (lf 103916399583387) (lf 103916399583387)) (lf 12544200348022960848916)) (node (node (lf 1695879) (lf 132507057660081) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 12080685108) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117047) (lf 999920078253867162)) (node (node (lf 100615582834835) (lf 8389599345) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 11274616849) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 14832345237) (lf 3424553) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552530070) (lf 126455917625396) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832738507) (lf 66527500754985))) (node (node (node (lf 1122437) (lf 1957999) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 3391851) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570860077) (lf 139654083887216) (lf 68723570860077) (lf 68723570860077)) (lf 12617969311018801217558)) (node (node (lf 1812111379) (lf 1859763) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 15436128358) (lf 3020251173) (lf 3020251173)) (lf 1581121) (lf 139103053766861)) (node (node (lf 48930482233367) (lf 3547567) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 15301640209) (lf 12148170915) (lf 12148170915)) (lf 118211393151171) (lf 15772442787)) (node (node (lf 12819095707) (lf 3506485) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542169) (lf 138550679928886) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 16175145189))) (node (node (node (lf 11342651529) (lf 132507192090831) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707362447494) (lf 3539315) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100906021037) (lf 66526426882073)) (node (node (lf 29138736029715) (lf 8523833451) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 11274616839) (lf 3288719399) (lf 3288719399)) (lf 106115557105825) (lf 14967070927)) (node (node (lf 7969822186296669536392) (lf 3490067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782372) (lf 100065759117336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14564237449) (lf 130307497435301)) (node (node (lf 7084274890716363292816) (lf 3277117) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (lf 16174948557) (lf 131407546245323))) (node (node (node (lf 1417373) (lf 8855513644349823500462) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 3383707) (lf 128105521160359) (lf 128105521160359)) (lf 69823350956087) (lf 14564368537)) (node (node (lf 117110136316053) (lf 8523735135) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 15301640199) (lf 16040583343) (lf 16040583343)) (lf 13624729795) (lf 14967087321)) (node (node (lf 981871590655615122) (lf 3440925) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 116559507521576) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314784459) (lf 13208364209366475784230)) (node (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (node (lf 9150418326558640242840) (lf 14631485526) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14698569875) (lf 59930565189709)))) (node (node (node (node (lf 1204359) (lf 132507057823949) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3375461) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102816351084699) (lf 139653278580836) (lf 102816351084699) (lf 102816351084699)) (lf 990910679573217428)) (node (node (lf 927837191354318982) (lf 8892402629997261095088) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 12483338298) (lf 129204361732267) (lf 129204361732267)) (lf 105015911309471) (lf 1810525)) (node (node (lf 118209782161559) (lf 3162371) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 12214255633) (lf 3691421747) (lf 3691421747)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 66528037642281))) (node (node (node (lf 1105927) (lf 62129856897103) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 3342701) (lf 100616656707747) (lf 100616656707747)) (lf 68723839311925) (lf 119311441748119)) (node (node (lf 82814444134824463330082835) (lf 8121032793) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 16107217008) (lf 11879686315) (lf 11879686315)) (lf 35738221944865) (lf 14832803997)) (node (node (lf 84628054252200188107210772) (lf 3227913) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12282388627) (lf 15704342545) (lf 12282388627) (lf 12282388627)) (lf 8486466157489704943750) (lf 59930162274341)) (node (node (lf 14966841503) (lf 3424567) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119897) (lf 117660227125306) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 15638241449))) (node (node (node (lf 630801) (lf 132507192058031) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 3424633) (lf 57727112241189) (lf 57727112241189)) (lf 139101174472885) (lf 136903762043093)) (node (node (lf 29139004497941) (lf 8389501021) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 12214255623) (lf 4228243499) (lf 4228243499)) (lf 869299194305118368) (lf 17114587351)) (node (node (lf 32437673631771) (lf 3227927) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608667668) (lf 117657945423896) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1044953874766020804) (lf 1062975421309026468)) (node (node (lf 3422871587) (lf 3473729) (lf 3422871587) (lf 3422871587)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 5704933443) (lf 131407411962027))) (node (node (node (lf 253969) (lf 1974385) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 57349) (lf 101716168319113) (lf 101716168319113)) (lf 69823216705583) (lf 16711884953)) (node (node (lf 7822230218758660702340) (lf 140203773386943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91880723694654925561987088) (lf 15704342535) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15235375299) (lf 14966988961)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 31339772698647) (lf 126455112319016) (lf 31339772698647) (lf 31339772698647)) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064422427) (lf 131955757547606) (lf 33539064422427) (lf 33539064422427)) (lf 48933972369477) (lf 68727060930661)))) (node (node (node (node (lf 1597587) (lf 139104127590605) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3506533) (lf 1368103) (lf 1368103)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367)) (node (node (lf 401425) (lf 1007715) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 14228168788) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833775) (lf 1567320846287601692)) (node (node (lf 118209782210711) (lf 3227907) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 12885426193) (lf 3959873587) (lf 3959873587)) (lf 56630687948871) (lf 15504023779)) (node (node (lf 4228112407) (lf 3244337) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136309) (lf 116560447045686) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 128108608659625))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 3441009) (lf 127005875314855) (lf 127005875314855)) (lf 95509714830349899919622172) (lf 999917878962176198)) (node (node (lf 14161191059) (lf 16712007864) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 16912523388) (lf 11879686309) (lf 11879686309)) (lf 106115691421881) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 3260685) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 16643981329) (lf 1482805) (lf 1482805)) (lf 15638077639) (lf 13134568224772871192612)) (node (node (lf 10805829789) (lf 3178809) (lf 10805829789) (lf 10805829789)) (node (lf 66524279021593) (lf 128655343566906) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 16712016041))) (node (node (node (lf 368669) (lf 131407411994831) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 3539321) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139100905971869) (lf 14564384921)) (node (node (lf 86321931657363) (lf 139104127525053) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 12885426183) (lf 11879702695) (lf 11879702695)) (lf 1597507) (lf 122610245099727)) (node (node (lf 1270031589472165906) (lf 3424537) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103915996995733) (lf 131951596797976) (lf 103915996995733) (lf 103915996995733)) (lf 1044953874766020744) (lf 61029942616103)) (node (node (lf 11476967587) (lf 3195205) (lf 11476967587) (lf 11476967587)) (node (lf 136901614280873) (lf 14631469140) (lf 136901614280873) (lf 136901614280873)) (lf 14430150867) (lf 1071986469458690218))) (node (node (node (lf 647199) (lf 132507192107241) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 139269) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96111964126363120197550110) (lf 122610379350171)) (node (node (lf 30238650343447) (lf 140203706269886) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 16643981319) (lf 106114751783081) (lf 106114751783081)) (lf 55531042086981) (lf 122060556402896)) (node (node (lf 10805813403) (lf 3260709) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947558) (lf 138549740404776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 88253503491431971867082756) (lf 3359063) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124558541550665770) (lf 15302606948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 46734814781461) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 548869) (lf 132507057873069) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 3539287) (lf 99517413499043) (lf 99517413499043)) (node (lf 105016045559963) (lf 16913219708) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429731908)) (node (node (lf 1695889) (lf 132507191877809) (lf 1695889) (lf 1695889)) (node (lf 58827026571307) (lf 11274616837) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117051) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 8523817073) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 17046757502) (lf 132504104607917) (lf 132504104607917)) (lf 15369543875) (lf 120960776274080)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091763) (lf 116560312827956) (lf 105015777091763) (lf 105015777091763)) (lf 7315628109) (lf 57731273498665))) (node (node (node (lf 172037) (lf 9298240007368015970476) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 3457383) (lf 56628540137507) (lf 56628540137507)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 47834326425623)) (node (node (lf 1712273) (lf 679987) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 15301640197) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588751483038) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 92484965266054652776169490) (lf 14362484822) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14430101703) (lf 15504007363)) (node (node (lf 12819112095) (lf 3391797) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136297) (lf 128655075131446) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 136904835915945))) (node (node (node (lf 1122313) (lf 110621361578709332567638062) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 3424627) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 103916399665325) (lf 1777753)) (node (node (lf 14161240211) (lf 8523849851) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 1187975) (lf 15906349229) (lf 15906349229)) (lf 106115691323553) (lf 1576312102153994270)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 17046839422) (lf 29140480991253) (lf 29140480991253)) (lf 15638077637) (lf 125909316706469)) (node (node (lf 10805813401) (lf 3522875) (lf 10805813401) (lf 10805813401)) (node (lf 136901614297269) (lf 116561118134336) (lf 136901614297269) (lf 136901614297269)) (lf 16174948559) (lf 109412288176133265261609034))) (node (node (node (lf 1286277) (lf 140203773452463) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (lf 1564735) (lf 16711885013)) (node (node (lf 117110136283283) (lf 139104060407996) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 14362402902) (lf 16040452267) (lf 16040452267)) (lf 13356277955) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 100066832859176) (lf 846777897163571364) (lf 846777897163571364)) (lf 120410416455883) (lf 108202919607636519910162470)) (node (node (lf 15235080355) (lf 3195211) (lf 15235080355) (lf 15235080355)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 14430134467) (lf 62129722712165)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3318163) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911276715) (lf 131956697071716) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429617172)) (node (node (lf 1433759) (lf 132506789224625) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 12214255621) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117039) (lf 999920078253801626)) (node (node (lf 118207768879251) (lf 8389599297) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497320592) (lf 11275477032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14295867589) (lf 6778806339)) (node (node (lf 14832607389) (lf 3457321) (lf 14832607389) (lf 14832607389)) (node (lf 828762948696850582) (lf 128654940913716) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906480331) (lf 66528037642341))) (node (node (node (lf 1220741) (lf 62129856929895) (lf 1220741) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 3441003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 12617996333166656798742)) (node (node (lf 3422724115) (lf 1728691) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 15704342533) (lf 4094009387) (lf 4094009387)) (lf 35738356260913) (lf 139103053766813)) (node (node (lf 48932092846103) (lf 3383707) (lf 48932092846103) (lf 48932092846103)) (node (lf 12148170899) (lf 15302008932) (lf 12148170899) (lf 12148170899)) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 14966579355) (lf 3522869) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023605) (lf 139650191573046) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 132506789388457))) (node (node (node (lf 6198790635083801870468) (lf 132507192090799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 3252619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139100906021021) (lf 66526426865689)) (node (node (lf 46730922074131) (lf 8523833403) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 11275395112) (lf 4228259887) (lf 4228259887)) (lf 106115288670369) (lf 17114587355)) (node (node (lf 7969822190145161576584) (lf 3522835) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782356) (lf 102264782405656) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15637979273) (lf 1062977070778040516)) (node (node (lf 2617548835) (lf 3244351) (lf 2617548835) (lf 2617548835)) (node (lf 101717107875993) (lf 126456722931776) (lf 101717107875993) (lf 101717107875993)) (lf 1974481) (lf 131407546245291))) (node (node (node (lf 1679517) (lf 9372026984762365821102) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 3408255) (lf 101716705222821) (lf 101716705222821)) (lf 34638576148527) (lf 136903762026649)) (node (node (lf 117110136348821) (lf 8523735103) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 15301927012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14161600707) (lf 14967087313)) (node (node (lf 1286173) (lf 3178785) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 117659019165736) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 29139809902627) (lf 3178833) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405433495704) (lf 125358687682646) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8043744303020015894674) (lf 59930565189677)))) (node (node (node (node (lf 1335431) (lf 132507057823917) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3391845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7010609527555859234970) (lf 128658296356966) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 972894631594852500)) (node (node (lf 1187857) (lf 1085498367919390896) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 12885426181) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866551) (lf 68725718556749)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 12215001142) (lf 3959857203) (lf 3959857203)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 6375612447) (lf 3260715) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 139650057355316) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 132506789404901))) (node (node (node (lf 73735) (lf 62129856897071) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 3285391) (lf 127004935774371) (lf 127004935774371)) (lf 68723570810925) (lf 122610110881943)) (node (node (lf 10134659219) (lf 1693419987324829752) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 16643981317) (lf 11611234469) (lf 11611234469)) (lf 4362575905) (lf 16980353229)) (node (node (lf 84628054252196339615170568) (lf 3178765) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824099) (lf 15704662122) (lf 12550824099) (lf 12550824099)) (lf 14027382981) (lf 13134568226422340206660)) (node (node (lf 8191210140627843104918) (lf 3473719) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953443865) (lf 14631256122) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 16712081641))) (node (node (node (lf 237573) (lf 140203907735759) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 3449251) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139101174472877) (lf 119311441764505)) (node (node (lf 46731190542357) (lf 8389500989) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 12214919222) (lf 4228243495) (lf 4228243495)) (lf 869299194305052832) (lf 14967038111)) (node (node (lf 32437539397651) (lf 3277079) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447603) (lf 14630977560) (lf 103916265447603) (lf 103916265447603)) (lf 972891882010476680) (lf 1062977070777794724)) (node (node (lf 6644129827) (lf 3547567) (lf 6644129827) (lf 6644129827)) (node (lf 106115288703129) (lf 138551351017536) (lf 106115288703129) (lf 106115288703129)) (lf 5704933395) (lf 131407411765419))) (node (node (node (lf 385041) (lf 7584211053) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 1105925) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 7822230220957683957892) (lf 17114710238) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494649641645491191824) (lf 15704580202) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8338874188302428700867) (lf 14832836817)) (node (node (lf 4093878293) (lf 3391779) (lf 4093878293) (lf 4093878293)) (node (lf 34638307680279) (lf 128654135607336) (lf 34638307680279) (lf 34638307680279)) (lf 1053955576194228418) (lf 1071984270166999238)) (node (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576115755) (lf 136353804124246) (lf 34638576115755) (lf 34638576115755)) (lf 48933972369429) (lf 62129722662957)))) (node (node (node (node (lf 1597603) (lf 139104127590573) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 3539301) (lf 56627600613411) (lf 56627600613411)) (node (lf 846779546229620890) (lf 139653412798566) (lf 846779546229620890) (lf 846779546229620890)) (lf 48934106587207)) (node (node (lf 663569) (lf 1007699) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 14362001413) (lf 129204361715875) (lf 129204361715875)) (lf 140200551833759) (lf 14832853205)) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 12886089792) (lf 3691405347) (lf 3691405347)) (lf 12027664488512300269574) (lf 15772459235)) (node (node (lf 6375596055) (lf 3260721) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558569) (lf 117659958689846) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 69826438324303) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 3457393) (lf 100617059360931) (lf 100617059360931)) (lf 106115557187765) (lf 999917878962176150)) (node (node (lf 10403111059) (lf 16711876792) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 17046683653) (lf 12685025453) (lf 12685025453)) (lf 106115691421873) (lf 9298154428528259072156)) (node (node (lf 101715631349911) (lf 3293453) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538930286643) (lf 16644186232) (lf 33538930286643) (lf 33538930286643)) (lf 14027382921) (lf 13134568226422339960868)) (node (node (lf 106113677910169) (lf 3211577) (lf 106113677910169) (lf 106113677910169)) (node (lf 94300641436780481776779288) (lf 131953878499386) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1513254010252525584) (lf 9150666052579048063144))) (node (node (node (lf 9887797121271134814212) (lf 131407411994799) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 3187075) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7084401006900703232156) (lf 16711885015)) (node (node (lf 99516071190675) (lf 16980476124) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 12886007872) (lf 12819243183) (lf 12819243183)) (lf 4765294659) (lf 140202699612375)) (node (node (lf 87421711769747) (lf 3473689) (lf 87421711769747) (lf 87421711769747)) (node (lf 99517816152213) (lf 136349643374616) (lf 99517816152213) (lf 99517816152213)) (lf 1044953874766004360) (lf 57731273252903)) (node (node (lf 12013838499) (lf 3342661) (lf 12013838499) (lf 12013838499)) (node (lf 136901614280857) (lf 125358553464916) (lf 136901614280857) (lf 136901614280857)) (lf 14698586323) (lf 1071986469458493610))) (node (node (node (lf 647215) (lf 132507192107217) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 1187845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96114251527134608856825886) (lf 121510733439179)) (node (node (lf 47830836387863) (lf 140203706269886) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 16644104312) (lf 132503030849705) (lf 132503030849705)) (lf 11953868503918561476612) (lf 999920078052524192)) (node (node (lf 10537361557) (lf 3326245) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947542) (lf 139649252048936) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755211) (lf 1071983720075411622)) (node (node (lf 88255274378863047984037892) (lf 3408215) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665754) (lf 15436824678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51133264076869) (lf 110016824881924623630434348))))) (node (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 3195229) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399648939) (lf 17047437438) (lf 103916399648939) (lf 103916399648939)) (lf 12544200349672429731860)) (node (node (lf 1302663) (lf 132507057856721) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 11275378728) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 120410684874907)) (node (node (lf 84023517546408279781031942) (lf 8523817025) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607913) (lf 10200743953) (lf 132504104607913) (lf 132504104607913)) (lf 117111747289283) (lf 1859683)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 66528037642343))) (node (node (node (lf 303109) (lf 9298226494919463764140) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 3539303) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656897094)) (node (node (lf 1204243) (lf 1666398938913718322) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 15301910628) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588483047582) (lf 139103053766869)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 1785873) (lf 12282405043) (lf 12282405043)) (lf 15503843527) (lf 15504007331)) (node (node (lf 14966595743) (lf 3424565) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 131953610063926) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 15638257833))) (node (node (node (lf 9739988966106397196292) (lf 132507192090855) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 3473779) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103916399665309) (lf 66526426882133)) (node (node (lf 7748434236364146507923) (lf 8389615723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 10200743943) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115557171377) (lf 1576329145188204574)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 92369177608216) (lf 31339638464533) (lf 31339638464533)) (lf 14027366537) (lf 130307766132933)) (node (node (lf 12953329821) (lf 3178813) (lf 12953329821) (lf 12953329821)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (lf 1712333) (lf 109412288176133265261609002))) (node (node (node (lf 1417349) (lf 9372026984762366017742) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 3441021) (lf 128104984289447) (lf 128104984289447)) (lf 35738356244535) (lf 14564368537)) (node (node (lf 99516339658901) (lf 139104060407996) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 1785863) (lf 12819226791) (lf 12819226791)) (lf 13624713411) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 102265856147496) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410282221763) (lf 13208337187768711561254)) (node (node (lf 12013887651) (lf 3244363) (lf 12013887651) (lf 12013887651)) (node (lf 7084382990303170461848) (lf 138552693194836) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14430134419) (lf 68727060930667)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3342687) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911276699) (lf 136354743648356) (lf 105015911276699) (lf 105015911276699)) (lf 121510330671253)) (node (node (lf 1695903) (lf 1085498367919587536) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 12214902838) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117023) (lf 990912328639266970)) (node (node (lf 100615985504407) (lf 8389533761) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827363070096) (lf 12080021521) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15369609413) (lf 6778806307)) (node (node (lf 8117414157133615939732) (lf 3522857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 131953475846196) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 62129454227497))) (node (node (node (lf 1351813) (lf 69826572574827) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 3457387) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738221977645) (lf 139654620758136) (lf 35738221977645) (lf 35738221977645)) (lf 12617996332616565440534)) (node (node (lf 5570207763) (lf 15168323762) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 15704563818) (lf 4094042157) (lf 4094042157)) (lf 35738356162593) (lf 14832804045)) (node (node (lf 48930482233353) (lf 3178761) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550856883) (lf 15435874321) (lf 12550856883) (lf 12550856883)) (lf 127008023044291) (lf 1876069)) (node (node (lf 12819095703) (lf 3359031) (lf 12819095703) (lf 12819095703)) (node (lf 31339638497305) (lf 105565599039546) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 16712016101))) (node (node (node (lf 237585) (lf 140203907735783) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3375481) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 14564384981)) (node (node (lf 46731190509587) (lf 8255266875) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 12080021511) (lf 7449485359) (lf 7449485359)) (lf 7121298999747529801888) (lf 14967070879)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363446580124630417428) (lf 105563317338136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15638143185) (lf 1062977070778040484)) (node (node (lf 2885984291) (lf 3277119) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297257) (lf 128655746220096) (lf 136901614297257) (lf 136901614297257)) (lf 1728595) (lf 130307900137643))) (node (node (node (lf 1679533) (lf 9372026984762097385646) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 3441023) (lf 97318121808009) (lf 97318121808009)) (lf 34638576148511) (lf 2040025)) (node (node (lf 6641530511650192507012) (lf 69826438225983) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 15435874311) (lf 1450033) (lf 1450033)) (lf 15235342531) (lf 14967087265)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 14631108648) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 55528088969251) (lf 3375445) (lf 55528088969251) (lf 55528088969251)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 68726792478797)))) (node (node (node (node (lf 1597575) (lf 139104396091597) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3424613) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295844221098) (lf 131956831289446) (lf 855787295844221098) (lf 855787295844221098)) (lf 990909030104334484)) (node (node (lf 139273) (lf 1085498367650955440) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 12885991488) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866543) (lf 68725718556701)) (node (node (lf 118208171532435) (lf 3195139) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 12482723857) (lf 3557187619) (lf 3557187619)) (lf 1630279) (lf 7181459523)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 136904835916005))) (node (node (node (lf 188423) (lf 69826438324327) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 3342703) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810909) (lf 122609976631447)) (node (node (lf 10403094675) (lf 136904835801273) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 16644087928) (lf 12684992683) (lf 12684992683)) (lf 4362477601) (lf 16980353181)) (node (node (lf 84628054252200188107210760) (lf 3195149) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824083) (lf 16107044881) (lf 12550824083) (lf 12550824083)) (lf 14564253893) (lf 13134568226422340206628)) (node (node (lf 1318945) (lf 3506487) (lf 1318945) (lf 1318945)) (node (lf 66524816023593) (lf 125356808634426) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 136905372803241))) (node (node (node (lf 368645) (lf 140203907735727) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 3473785) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139101174472861) (lf 1777879)) (node (node (lf 46732801155093) (lf 8389369917) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 12482723847) (lf 7449468967) (lf 7449468967)) (lf 869299194036617376) (lf 17114587343)) (node (node (lf 32437673615379) (lf 3375385) (lf 32437673615379) (lf 32437673615379)) (node (lf 101716973740181) (lf 125354526933016) (lf 101716973740181) (lf 101716973740181)) (lf 1044949476048404616) (lf 1892455)) (node (node (lf 87650737709102135901454371) (lf 3490115) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (lf 5839151171) (lf 129207851638955))) (node (node (node (lf 647185) (lf 7584194665) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 1089543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216672815) (lf 122610379350227)) (node (node (lf 1237015) (lf 17114710206) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 16107044871) (lf 106114751783085) (lf 106114751783085)) (lf 1613893) (lf 14832836769)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 30239992635415) (lf 131952670539816) (lf 30239992635415) (lf 30239992635415)) (lf 1053962173398221003) (lf 1071984270166999206)) (node (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (lf 51132995625029) (lf 68726792429645)))) (node (node (node (node (lf 873787397950718084) (lf 9298240007368016167116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 3359079) (lf 30239724216359) (lf 30239724216359)) (node (lf 855786745484361882) (lf 131957099724906) (lf 855786745484361882) (lf 855786745484361882)) (lf 52232775721031)) (node (node (lf 1187977) (lf 1007667) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 14362386518) (lf 129205167055019) (lf 129205167055019)) (lf 7084410014100092207262) (lf 14832853197)) (node (node (lf 7895918115861830975622) (lf 3326211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 14227767313) (lf 3691405331) (lf 3691405331)) (lf 13893165251) (lf 15369789635)) (node (node (lf 6375858207) (lf 3326257) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558553) (lf 14631223350) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 16175145191))) (node (node (node (lf 1237127) (lf 69826438324271) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 3482023) (lf 127005338427555) (lf 127005338427555)) (lf 106115557187757) (lf 972895731106496662)) (node (node (lf 12013723795) (lf 136904768684216) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 17046741118) (lf 15906250925) (lf 15906250925)) (lf 106115691421857) (lf 1826911)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638579237) (lf 16912449553) (lf 31339638579237) (lf 31339638579237)) (lf 15638143175) (lf 130307766132963)) (node (node (lf 10805829785) (lf 3359035) (lf 10805829785) (lf 10805829785)) (node (lf 106115288719541) (lf 136351925076026) (lf 106115288719541) (lf 106115288719541)) (lf 14027448525) (lf 1925227))) (node (node (node (lf 1286289) (lf 140203773485263) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 3219847) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298023808194401632412) (lf 14564384921)) (node (node (lf 117108257235091) (lf 16980476092) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 14227767303) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 122610245099679)) (node (node (lf 120407194837147) (lf 3490073) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 138548666662936) (lf 103916265447589) (lf 103916265447589)) (lf 1663051) (lf 56631493189671)) (node (node (lf 15235063971) (lf 3162439) (lf 15235063971) (lf 15235063971)) (node (lf 106115288604825) (lf 126458065109076) (lf 106115288604825) (lf 106115288604825)) (lf 14295916739) (lf 1062978719843958954))) (node (node (node (lf 9961593105864873607174) (lf 132507192107185) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 1089553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405495) (lf 121510733373595)) (node (node (lf 47832447000599) (lf 8523849849) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 16912449543) (lf 132504104607919) (lf 132504104607919)) (lf 11953940561512599404548) (lf 122060556402848)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (node (lf 11437233557518980268054) (lf 100067638165556) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 1908841)) (node (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (node (lf 94905178115550791936065562) (lf 15705260138) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51133264076821) (lf 132507057873125))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26fc4d283fb069e108454483d31a5634be6948aa49a571c2468b4d2994ea0084106836511560cb419587510a0a007a691ca85095f086c257497f953a015453d8a7305a225fc03f8d1d1281345e01480270e72343e64d88b492ff348c4bf49958dba190a4bfca69143e0b4402b8055000600044bf8aa102b6178c4b4891d132a0a3c38888390ec2145c2d0864311e21b7455e497f80aa29ec0018a73045634744bf44af87e62aa40148027116a29444918a150f662a941a4c7090e7108be10d812b0252065c07b8029004e00941a4822f0efe34ac07f8a8d1a5e2ad46718a891a1e12bc44e889f069e26ac49489f71a2d12be2cd821b19c62a240db815114fa015453d8027004a00840008a73095e2a440ac832f12ca0e341c889190796119424a8943152a2af403f82d71a5229a449689a306a610842198ab91963238420e88df0d6e165c6584d2991e21afc484890315422ac455c86a10b8a1c02257cce3151212bc18a89a3125a26fc6928a95084634cc1fd4d0f99c62a2401480251a52343c54a8a91084612bc18a89a3135624b449489bf13ee34cc1fd889d1a2f182468b4d3388ca11a455e8d3191f21b345504d2f951a1dfc10d8a7d14ea1e4c3c5879115622aa4552871b0ef21ddc2918527109e214c0498abd1a5a0e442448907152934b653a802106660cc400f4983949a260a695c22f19aa2a72692c3cb1175335610d8cd51a032ad467dc77f1a05336667b88ba99ab1e2c6808aa8845f0d2410d812b0252065c07b8027004a008c66a80ff151a336455a8ce3151208bc12f8989124626942578a91065e0e341e58cf9952a12d625a8352895f338c68d8a88845f2a3410d805514f6000c0008a73059634ac11784af19f512ce49689be895f338c544859b1a522a542598d0f15220c542578cf91136227449689fb143e344a687c32f1a4a0e42257c59b1a522a5425984af19c62a2418a8cf914d6343a695c05500023432694ca7d14ea0f2c1c78489090e024a66cc12b0252009c0118cd904be349e4c6892707f1349653e8a75092612440494d23925a293c45a4d2180aa29ec000815b1a3f258c68ec91512da06e266ac19700aa00045398cd51a21346e18a8027004a0d3a68cc3cb1179343e17781b7137e0fec21084b3152a0f2c26c4d0b8a5233c267dc07f1a16250a67bc3d719eb0d3c5444cef8f2e22e266ac0f7025204ac10d822319b233ea1fcca5711690fde40388de87e700a4013802519ea14a45288cf112462a644f88a150c12228439c8cee8693086c0958129032e03dc013802505a233541fb83f307f233646878223151a33dc3bf87590f161d7455a8ce315120d244d1892d13f629046818a9d1a32188c4534d198c4e174468bca991a2b19a445c4cf7951a065c66a83f307ee04ac09480f7004e0094011825f131226344918927134a295c67b4d138a36189c2d287609a23041c68589509a1f33640cb82d100aa000c0008a731a1208bc686c9811a1724644b2815a9a132aa410d812b025203dc07f8a9d19f61dfc6808d031569341e54a8d0587ae22ea681c659117134063bf8791154a33fe38d8cfd8a521de267dca9d1552009c011825f131a249c52b8cf599ae33d266cc19700aa000466c815a99f3009c01289a3149e33de1a48a8919c633d645a8ab499e70efc6724cf18bb6194431f4cef954a1c6c3cc877899db213c44b4ceb8cae1b4c3814ce9916a339e64c89a499cb114c26c4cd992c6245466c4ce3864e0f141c64ce185e22ac432c8cdf8f3a22e266ec4531571336e22988de99b325b402a8a7b096e06e266bc5290f4619743bc88a90c7d335602b8055000600040ac828d12d228d44ca4cd3862a10a41a54cd186260e5c111834f0ece268c667ca6b143d33363848736999719cc45e4cc981ca184a663c44f00e132962c58ca4998b176c329863c93b3137c2bd856109fe278c52e89d899871d443a78595102a01c2659c5b71965330615087e0997f1c2c3f287c6997b0bac65dc851012532e642387e0996f1c2c3f487c4996b29ac5144cb385d6024a658c2b900e132be14d841e995b125c47b4cab872a1e0444d82f1044607dc3b18ca984ae329e50f8a6b130d32962c688dc994722b4204868a9943126424b8092993f218c47a4c9d90aa23d264dca15193329945284c97820604046474c9586f61d8c649c9b5192328fc5124c8f844a089c625cc4b001532362d988f4991710640d9868a9913059c3454c8789f21cd2642c9271431320e07f837c99030e4c63fc22306f531d6314860718ea27ea63ec5970fb131ee37186e1012531e649189a5069931de39188ae98eb24b44f74c57801607e462b4c738d5601c2638c44d18a131be19a8337003d31b63ed87e1058a16340384c6b8cbe18fa634c2e703d1319e430885f012531964a18c6380ba246449b4c61905a1d8a62fc9130015317639485710fbd316e06c8c598016315e02e891314ba24d262aca6b135d314e3c6873698a3203c4068070989f0ca421e8418987b22ac61e4c4d8a5218ea625c07f122e297c4a14c49928601fa623c92514cd31165208a6b149d310e27484e70fb131062f285e7003d30fe11a8778987b08ec3bc4c3b81d6185261cc3ad173130de61a8b99075a2dfa61ac39b07422e0a619cc33181e30643c08c26986730cc6048787181930ce3c1878d182d) (q (ReplayFast.packedGroup 6 0x253e0838d1d129d35ae55a8465036e054407b8a7d14ea35ac542897f0efe1e4c3c88ab1154a1c6c294877510a6214404986d5036935ae55a8a9508ca06dc0a88ce1157a11c448288ff15222ac455c8443060e13526a9c84f11ed353655a8465000604ac09481b701ee12c454a83f3150a353454683c718f60e2c54483111aa61e1c5588d67860e135a6a6c1290256000c55a83f3150a03dc2588375152a2ad40db8d4d1512354c3bf87870f062ac46aacd551549356e35c88dc9a9b2a5423281b707a6353455e8471152210f42694d4d88ca06dc0a88ce1954229f453a85e30dba1a2c3488643036a23f4275858b0b5e319c2ba4a6394ca298a1acca9d06b22ad4001812b0252065c07b8055000229cc6708d109a67196436987030c8214ec45c4d278da6341e294864099c3345c5448d4d150a349c5548d0706f6228c4528ce1152a0f5c699877f117534ce0148027004a008c12d8989124627c450a86090e722a6455286531a5b1e5c45f4ce18052009c012802319c2095432c8989124627c43048a990bb634a6294863e9a0f009c01189af125a261c12a825b19c21dfc6834d2799f600a401380250046096c4c38989125a248c4d78a1f13e20dec45188a50ece182428b8a990ca6176c31f4d17804e0094189834f06f6343662a89a29a0312146274cff9246288267cc7bb11710d6654e8003025604a40cb80f700aa000453983591a2131ee19383bf071528a632b85cd0e0527a62ed864f0eb71b4c31e43f38f1625fa1acc359150a015453d800107e624b44d7837b063605644b1891512da25fc3c5875a92ff009c0118d2704b50fce53e8a750052009c0128023130e27bc12d877f0f261e2c3c88ab115522a9438d852919e21dd454c885310a2182404985cf15421b7c321435982a2015453d800106b20c4445188a506260c6c5448a9102b2258c48a896d07e61d6e554875b03710fce1f98a9507a610f44bf8aa5041a0d924bfc7831a2d0fce03e88b50f0e1e0c4868ab1154a2ae4408844911bd01f6014802514a2248c4f886091532176c327807c86b306dc1bd89af125a268c527835907e62aa43ad8a95004229d411a8c410472009c012834f15120f4c4bf8abd11fe241455c8ab108a6260618384d892ff29f453a897f0dca1b9c049497f94fa29d432185310ee6024c24788fa87e7356445a4359916a1dfc0db8a75004e009401083f315521d6c54a834f19fe2a2455283d30f1a2ac4183852909b209e43bc835904020d8c4548725018e007a3adcd370c471b4c4888d5f15610fce45a877f004e00943c3878315622a941178a95060e25fa117c7871a662ac203ec9071a51000e0958129032e03dc11783f301fe33e4311800300f908b61e788ba8007227c44e877f151a2a1410d80550052009c0128003000229cc6a78a89069e268c4d5892d125227ec4fb860915321d6c31385170eba08b455489810ef224643918965155a233c0ac475b82a21afc55087598bba356a311ca8d150a086c232838f078e12c454a407d81ee065c094822f07e603fc5468a85043606dc03e8ab5079e338c1c68a8906220cbc5488d671a0101f607b822f07e603fc5468a8500fa0c4410d8d4f07220e3454483c7062a2a5454884951a6d01f607b8197025204ac11783f301fe33e45468a850436065c07b8055004e0094001800114e6353c544834f134624b45148a4114d201f4686822c80fb065c53e8a7500b201540028003000229cc3ac875b0f0e229c55886231542056c478896512d22af448c891d130227a4114807d05920b442b08c7b0f9223d44248aac99f32a34542821b036e054453e8a7519f22ad41e78ce3071a0e3c5448311115a0cbc69684651522359c68088cd119e2af45568aa1093631ec6b4c5710d21359e53e8021084210a42118ab9152a237c47084d90b2e0c046b2c6b700e1340602a8027004a000c0008a7306a6268c49689bf07f60b44686822899f32a34542821b1a0222d45288923134a33e26adc69d0d1533e61888027004a353c1c68a89078e33e24d6c92b135934066a98d4f15110fce1f98a9d045e03dc6ad8d009ac70c1c13f4d618da6357e42788f49abb1b9c42b80929ab71dfc542821b14fa29d46ac8aa919fe2a943c68ab10a521de43bd88a910a2214c32180930dbe2a8267fc77f19fd35663bf81b70f0e1e0c5588aa51a662a546aac3071aa9355e22a80709aab29f453a80210cae173444b87030e0a226436886d510262054049807105d6063426a4d33836e195c69943f3832e01540008a7307e634426a9c027004a22d45288d5194ca26941a74d4f864e0f041c643f3953a08bc542812b0252065c07b837706f20fcc55a8d4d8f76340a6a5c92913ed352639c8d478c12351650c8a3f13e9350e4fb8d41942226aa69fc3e1117534f653289f09a7332144d443f3953a00a401283f3113a22d4528892313e2182469c8a989a77233455e4d398bb6193c69ac63d0d922a821f9cd3507e534de4838abc9a6b34d454e4d299a5218f269ac657036e24445588d338b9a241c3818d298da62af2691c911156125fe1a78a8907a6083413c44af94d629a21f9ca95153a2a1410d8027004a25fc54884af07e62aa445a8d2b14a22a9449189a5069e2a241e9843d1a5125fe54a8a9d150a086c013802512fe348c1f98aa9116a293c528892d1246) (ReplayFast.packedGroup 6 0x4e44ae8927131a3544544837508420fc455e8d2f152a0f2c24584d1071e0bbc10d812b11750fc6011802502722574493898d1aa22a241ba8959124626940138cd9152a0f2c0838a9107e20d3a083c47f020d357611d87769aa3338c1e2821b1b3222ea697c1510842344454884231aee2a22688c32f092a106266cc15112062ae466c8a911aee2a24211837499b30cbc658842108920dd45444c6f81fe2a34322864b025a2ad44b2c029004e008c45e88b9079e0f2c3bf87b50f461ebc5428a9515622aa455282f10e12097c39c89439b2a2622094c19700aa0004539812906de3442459c5290ee910563bf87831a5d0dd60138025004604e41a98cc512b10dce47b8d5d11f10dc6173809282b30f1445e4129953a000c0cb815101ee00940118a8d02522a541b9846506e20de41ba8cd9156a056409c8959124626946c1846508e22a440138025069e313c544415988ca054402a8a7b000229cc3268ca115322af423b8471152205644b28919128601fc2cd85db0c8a29f453a8027004a33c431e85170a52148436a8aa90126210420a8a89069e268c4968a1f11661da220aca75004231bc21e84150536007c07280c699b32a5401380250046354409c895912ba248c49389a5131a33643bf825b150a0f846cb4d51952a009c01286451a022a246bd8d511311258e02b8055000205644b18915138f271c21d4d7b8c8a009c0118d03117a1dfc1f08d7a9b33009c011877f0f7635ea680c3d71179331653289a486e7000c07b8029004a008c680837306ee230409c8959124626944f88cc5157a1b4c4f48a990c12173c67bc6570c793366013802519b1331667b8ab50cae00a40128cc5153234d630485cf1a69349e364863c99ef196467ac027004a33dc45e48c191822af46508d7f1569230632288c1156a19346628a9899af17343dc8307112d33162ed8a7d14ea0084678863d0b6a14a436a8aa90126088c54282fb11fe241455c8ab10d6217343dc87050c2222640e3850d1b252306322821b19ea335c4608aa907c2331268bc6451a4d340600181511a2e34041c983a7156a365e32c88bc9b2b299450a4d0180520094011813912ae25644968923135e27c41bd88a506260c6c3048a8915222a6421e8d95156a365c6808abc9b2f008c012813912ae24b44d7837b06362a4418888ff19622ae26cac6531b21345e07b8645025a364455a864d1532345c6508abc9a2f176c3228d91156a29f401088ff120a2ae45588d170d62173454487050c22114c0e3850d11ce364e40c80709b23009c01188bd11720f5c1f0877f15122a14189825b06f631544c34d8f9422257a094ca9d01ee04a454e864514fa29d46c88d8f157a328455a86d31a6619040d28cb311e936466c18d8f9b1236364838ab49b1319146c44d8b8f6a22e26c4c8b912121ed45584d87906e1daa6c2c50d0c2135fe32288b919eb086c66b8cf49a6f328469b4d2194ba258a67acaa90f7633161118a84994319344f48a9882532a341cf800301ee0094011813912ae25644968923135e27c40948cf5198a2ae44868ab51a4211941bd8a7d14ea00a401288a506363282662c46509562a340a88029004a35fc55e890706f62ad418888a506260c6c3048a8915222a64224841d198a0b8c0d984a6994318245488a9919421b946624cf581ee0ddc0a88cf512b2248c4f88d7f8052009436989e9153218243068aa10b9e1a4c345412992ae24b44d78d7f02523612690c903157904a60a88d21157a11ac1bd831106260c6c5448129152135fe1bb8d7e9b0b2ae44818d83957a360636988f89aff348467acabd120e2ad432c895d124e26344ac8923134a009c01288bd117235fc54283db19e935fe3bf80270046088c12f8aa905e21e745584d2191f21b745504003832e000c6904d7d865e110c20c4d319af222f43348a9884cf1fcc3c08ccc8257099c095426194fa29d42438489012600842298327077e13641b2838d0576076413082130616091c40885c50f2a32f444744b788a60efc269412b84aa2a12094c4490831041e197838a8007041c07f8a8d000604ac0948151004e00946988ab5096e2ae46bb8a891afa10cc1a94d7d804e008c4d289ab124624a44c489f71af22a6433288bd11720f3c3bf8d7b84b62a126bcc029004a35ba25bc027004a12dc6bb8a89069e0d4c188831508422a44658ca7d004232c26bbc3c51aeb19bc45e4d319a62041c07f8a8d14fa29d44838abd0936348e24e8d23012535ce42a8d718b8a2252691c6d7193a348a698c10702a204a4095800301fe2a346988abd120e2ad407b8d6d1512009c01284b706a60d3c21084230622106454844b7805200944d5892913ee12dc54283cf117a199454c8d6f8ba2182225bc9a5124626240138023096e09526b6c327078a0e2a6b5c9271319353645389a314d6290268fc6db1a3b15bc3484c6794fa29d4242848d091e2a4404988cf0dca2ab463388f492a3141c30844b194fa008447088df0d721aec1acc81d00e1041e1ac8a9d032e01540008a730962041c6888465032e054407b895099c31e9469f495180aa29ec0008951157a11c468f815892a306dc6704107953a06dc07b81071a662af2083c19700aa0004539846908d60564083896514be2542258c359153a000c0958129032e015453d800114e6353455484b11ad6))) (q (ReplayFast.packedGroup 6 0x8447088dd08b6116466c407d8e3a22ba000c3b5156a03dc54e800100fa0e4c1d983a707722a245468a95020e31ec5488c671a7501f600080f7025a0ed455a8a9d00fa2a5409588cd118a232c4828a9115722a845568ab10886200402cc6a111c5000e2458d80800303dc09683b5156a2a740018059151a03ec54a83b300aa29ec0128023000229cc10f892312b204e40c9894e843f00a40138025134a27c468d834f15220c44452810708fe18241e3839115322a1410d841512fd03ee1d9807d804a008c483821e80b30ed455a83b3025a009c012802306260d3c4d189a5135624b44918929135e256452889f7027222d409683b5156a1dfc07d80f714fa29d403e8a9500b22af46c08465091a123c1bd8093043633545428d590a4a2aa4431877a80b32a540db805900aa29ec0148025120a23fc55881b912de2464503822f1552342c4a48a98845f1dfc1f987831aaa2a1203ec907045e188c55e4003876a2ad40018a8d00fa2a5407b8a89153a31ec2458abd14fa29d4244848701260c9c1df838d004212c41dd8a850466310448288ff15622ae42e2830708a61b441b2864304ca32cc44b44b1876a2ad40018a8d00fa2a5407b8a89153a31ec2458abd025a009401188ff19ea2ae409c81b704c110563c58c6e80fb0ed455a83b9153a04b407b8025004601f410fcabd12ca04e40db86d3122228a4558407d876a3632001c0f7025a0ed455a8a8900fa2a541d38a9d000629f453a821f157a247455c845311c21a4c20a8aa90da623d447c82eb10c6123c049441588a600a40128415116a34ac5288aa5124612c44f88d16923b01f454a83a7153a0094011891d12e604e24cec3d31acd25ce0db890b15621734675491d805200944ab8959125a248c4df89f11b02119424289e915222a6418d83fd11ae183210fc0f7025a0ed455a8a8901f601f454a83a7153a049c53e8a7500ae015453d80250046008467a8139036e241447f8ab1157206e42298973123a26746988a85009a0fcc5548d3512fe087c17a8d089a6b1dfc32b85cd0a52156a698c3d3130133d6014802512b2248c4f8890511fe2ac455c845319ea2a64306869311c133d653e80210bb6193c358861311ce03b46c94cd9902e01c220ac3f3150a0f4c20a407d874e2a740128023120e2af44b281390da623d4415807d0c47188c554407d874e01f411788b480fb0e9c1f98a85149e01f449685cf1142287c32185171ab21d824b2c959124627c432b896498df342c5544a0b865210f41b243f384460fca4a4c69b0c19248603f892112911b164a3891d14161b124b2c9e918de2a621dac0f719ea03fc54683b512c932c621483fc92cb04b407b8cf501fe2a344b28cb1152a336454483cb020e2a4418a8027004a0d3c4d5892913ee34c266cccf501fe2a3407b812d12ca32c454a83cb024e3362658c027004a199454c8d77151235e44fa89f7124e24a450c89ab06a60d3c210843308460c444518ab9152229f40148027004232c446f88e103021f8c2cb80710e7620745524d27935a0d4a68bc60d153125964b28a8c99f722ac3ed4cf581ee2a7432c8aa119e3178c6934ca7924e286439d4ca18a2e190a637c029004a34d2096cc6f0259230622488e486f3059c20f412d953a04b455a837911822a524c7c81300e1230607b8ca1157a193454c8645118124ae22988e09183176c53e8a75004233c431e85b50daa024c48288ff15622ae42e682ff0d621c1430881c70a1a14e4038881911310de60968ab501ee34dc54e43759256263a096ca9d025a19141ba8a951a022a2468c8a8d062623041bc8d7b1312248c4d28cf49183191407b812d118236421bac12d06ea329c546498b94aa262a653c64512c90dd654e864501ee362455e8d7f1a2e2aa445c86d30f6a1ebc3dd864115622a9454285170e12009c0118cfb05e20964653876682572af46338d808253197468040038006065c07b812901fe2a34637812b06ea2ad26cfc029004e0d22691c5110e990dd66918a9506ea0e4c1dd83b3150a2a246cec32714fa29d40108c7b1a9e121c2458489157a024c48288ff15622ae4183845304c217141b281c704ca08240388d11902e22624b1c81311310dd66918a9502a20094011813912b225744918927134a263466e8a85197a2a2468d8375152210844b18d1111fe2af26cdc4531022237a65ec3bf064e29f453a8027004631ec1c684870912086c049825b04aa1dfc3c5879305de2aa455885c5197a225a66ec023004a04e44af892914b2256449189a5078e33745448d1b020e2a426c9c8171b2533761e38c7b1a9e22d4245823b157a2aa447f8cdd082936662458c7a9a470544013802500460ee409c895912ba257c4918927125226944c68a59120e2af445a8d99150a348c544890d1a360dd41a78ab9152210841888cb09b331dfc01380230f161e4c3c88aa915622a94427871b0eee086c12a82ef1a5f173444b4d23864e29f453a8d4f078208dc691838a99c7311c4d3412b825203fc546800318de03dc09583b59a5e0e4c1da8ce29a5f34bc54a4d979062360e38487609aa31c243b34d2f8726049c66c8a89075e338e54287bb117533661938ce31ada056424388bb0f7633643d18aa899b329d40108757048e00640ec836506d2114433480f087e31c2441887810ec504ae01380250046) (q (ReplayFast.packedGroup 6 0x9dc1408b3904361e8444a8b3110561d8a48cc0a301421e4445a8393074a23fc6c849158bae317a489c0ff0ecb119c1be41418cc619bc59e8ddb0eca2c343c881f7162207bc0fa8a43142a27c40f58b350e16191459085d1124a05041b483650192181c3388b09077624520a0cb3513e2290c3b28b0d03ea07bc0fb8b110cde376c50a8b3d0f222c8438585d1124a07ac322808500c6017c540839312262d040a08b09126a1a4c48c836b01e2006c05d80b70aea1a3c59449359bae374c30384f91b91246659a89f1142a1d9458681f503de07dc588866f167a1e446ed8393122b244c5a08453163a1a4c05280a11652241c38086cd1689244e32288b514b224a44af8a4f125a27ec5908dd70ba21c2c5608a7d012a1fa439a84f90ce22c246e486070d2e017449a8937122a2464489896f001603e43148133032a24340dc414182820f0c1b58dc71629376e32b8b249bb3088c3b34dd78e161fac27d87349bab368c3804dd38e161cd430686050fd6174c6e44dd18f3a22ea6e7c137135e29ac4ab4dc9958229f404a80cd01aa31620f2c1e5048d371e2248b191b7b233c18d88a6924b0c4419488a7119e2c623b2ca4303d62cd4385872f0146027c03180610eca2cc46de8b3d0f4a09ec140821b04760e4c1f083db162a2c745888313124a208c32e8b251b8e17443348b209b8f229c4638dc69b871a8446e4925948628ac59a870b0e5e02940518ced18de225c44c8b4510561f8c465846b0f8a229c1bd855f0b9e26cc4928a6f11e21afc59486a10d1136f63b28b31148628540f58b350e16028c04f8dbd1b9209ec11d8b151b960a0459c8ced168a232c4838b1d07a62c4418988a70cae198c6e14dcd87a62c426e5c70b0fca1e3439a4dc98e161dfc3d087350fca2ce26dec765166207ac27b8dbc922f297c48b4c6598ca01fa6dec0a50146027c6de8b390f42225c13d87730aad36f6397806300c221cc48588231b8d1d9650a81eb166a1c2c397806300c21d5c3b28b3910461f943c087351b7a2cf44858dc69b7b13dc05280a3013e02140418ac50cba1eec13d82810aae0f3c6de4d6f86260df22bfc7c90f8e15fc2b0476593e22cd46b787650fc61fa46e3cb411b8b36ec46e4dc3964217445924dc1814602841d6839b1b1a2c726dfc0d3069935be0f586450146027c3bf87830e620a0459e83db0cd2197433a8b1116422c945848a1f81ae35ba3b2ca1503d62cd4385873509ee1d5c32280a50146027c0428083158a1ee444b827b0aae0a04415821b0a2e0e4c3b28a1f125a293c45a8b3d079e19746dec24d003a14ca6ddc6a1165136e61d6831508460d2a6dbc315163136d64838b1c9b671dfc3c68b391b6633b605280a319d936ce4838b449b6324d402e4da1814a028c3bf878d1b4136be35f87009b5b1afc4784dab890a13526d4c5d101ae181a6d3c7a707762c326d2cd470e69317e48a8c5e9b3b2ca43668d9c9b471b245944d8d9b1a2c526cfcd9f14b1368644c8b389b3f352c3034d9d91fe2d126c8cb15168a363624584d69b13035c1a64d7f916a0e4c26c4d1f8bc6347a4f1ca5d13c535ee27385890a2935e62ee868a9ab7356469a88171ab5356647088df0d76364a6abc7090e1630644238c2092c7172c4b14d55817e047269dc3c71a6f08ec13f4d3588ae355a695c5910b1e1d3268dc853047e1dda68bc3c7071133d667a8d098d6a206c46e4cf586b2336266ec1c70d6e1bfa66cc8dd11be1adc6ab4cd591ea23e42478cb2896b14c425a4cbd8b2e01c435b88269977007429787750ef2214c1224ca78b26145264cc853112d31ce01f80430c862b92637c06100c602944138898950b29d440d881d1509319e5558aa718831c6c3a84a8994ea206440b8a8594d201c453dc45711c129d646e88df08aa29a2539c1a3035e1352534c6ad18e528a62d985a7112d281e24588f893ff0f7c0e4814c939f19c438149c988a60d9a4dfc5270ee9269664c88b4931b1b4437d498190a632ea4bfc1c9130125ce075866702912596282875092bb0bf444b494f91320b7c4474949846209f248ec2330719188e36885250c8112d6428877489630b04038441587ba22ea1f9ca13106224b453488f0876b0e4c45d40558efe1ebc3d1805484cb212447a426194d6284a117ca5513fd087e53589fa83270f7445e412d8cc222f207dcccf1425015607d8aa8800303dc1da8ab5000203fc546805507760ecc1dc8a8515122a541c98d9c81f7367c5524057928e28d44e74055800203fc54683b5156a03f409680f714fa29d407d8a9500aa2af42458057116a23e447b86d90dae024c42b886515621e1c5544057891631ec5448027004a008c5288a5714b2248c4938929134a26344af834f06a604e41888421036e0e2c1c883c704362a1412a82ef09a9015654a805700aa29ec01380250046241447f8ab11572087c5448193153235e44f889f7124624a44ac89ab02720d4c68d81b9087625bc52f89c88327064c55c421f804a008c63d8261036e04e44ae8cdd124e2a144c68cbc81f700041da8ab5025a009c0128023121a244455c8ab101f62a240c98a991af227c44fb8923125225644d584b50271064e07d8a890052009c01286b111c2237421087e3102220041a98aa5155a26a43858ca681f729f401080fb0d6a1adc038812b9032116446f40fb94fa) (ReplayFast.packedGroup 6 0x108446e87e30886112458e8b111cae396643d8d029caf388459680a5014623dc6d38897092a2cc43bf87b7162a2c3418983951ca707dc72989ae9cab2bf404944f18d161a3427885749b7b1c243858c14824736f40918de6928329744a04e539a720d2a728c4e70ae9393e3b080fb0e69393601681891b25392e45381230c4d255601680310c2d251e03f8105128e28d44aa4e49862a0d2a723c6051c8b351439c4e4381ee18aa720cc9306f538fe21088d89c7b19f44574e3b80c60294050866f0e0527ce52a89f29c73029405087029c6f0cbc4574a1794aa285a71acde71629256e52a895a9c6338c45924e0f8ca2383a719c711106e36324dcc9d5137138c603180a5014238be32b87029c5b1f5c20f4e2b818605a2714c327115d389e3138761140332445004e25867222ba711c7970eed28f651f8a3c9c43204405280a30f5222626a0c5db0c7527de38d820d0f361d424f8c9f71a820d324d2c9a513e1387e3f28e169c3b03fc1cf8de708d6248c1be4ce5814602841eb8ce49c3731544f74e198f56226270bc70b0e6d25164a2807e9c2b1e543a6492987720e9c1d98b1d162a24a45884e13909e384624588fa9c1f176c6264e0d915a15c462e84130d21382e05180a109160f2c26b4e09966a212444a4e07909e21245988711166938163cf87ab16621c245964e038cca22f2031c0631c031a745944dff8e1237626fec329083137ee1ba825e9bf320b438887609bef0c4c1a54df5865e105a6f9c46511ed377628b8ddc9bd303246f44ded81ca0daa6f4c4f70c2936de1a488ae935f07dc666426184c226ba3e9c7d3083d369e05280a30f3a225a6d1c7e30e69367e06b834e9b1b088c3b140639b46018a67fc223114e1d8c67f8a4299e729bc512ca551365288e52a8a2293f7044c1e4814c925b193406b8d9f116924a605180a119e5248e5018a11136d0d2600c801b0e59048e4fe8a651485018e5908b250ba21afc34980a5013e1bac091834900c62cf458e86471252249c5278a51125a248c4fd89f10c4e369c3024927920e24345a28927168124a6050809f07260ee40a68b08924f029405188b50efe244459c88971132213c4088b310f062cb2031cb21164a0d2459e864702461afc34980a30142018c02f89271612363451286cd14321af445a8de91622035c6f68dc101fe27dc58a8929091626ac26a8421088636dc1a64de98efe029405180a108a6136426a83d311e62c3444b8de8944b02140408b450dd21a845124d8d8c8e174405180a1149e2944496892313f627c46f38dc1162a035c58883bf1b3213645a28453144b23fc5a04a19814602841c983a71b19249e32385d1014a028404f814d028e0e4c0648dc113de27c4496892313f6294431388b50a2e1dfc2ad4349917a048c5928b210d7e1a4c050809f00be2a0451283491612051c07a801b1172029404f8085158a018c54087af0a2a1e8c29985548693289458885d10c92035c6e089ef13ea24b449389fb1432379c58a83cf161a22e41a486269bdf07dc1a9434986921e8c59843498efe145c052809f0f5e155459684f703ee0d22512c5d102b20f741ed8b1516122c3407f86490c5227ec500892d124e27bc5128def117137c6178825c9bdf1dfc052809f0f5e1e8c5968b310e12088c30287671b4f13dc63ac5170aa9048e07b8b21164a174435f8693014a028404f8123162231d459e86470c5237b44fd80c901ae24b458489ef149e053c302839309ee37ca63acb210d261afc0918b1101ee2c942e88da71612192406b8c749b4f2c44050809f00be2a046d3810b07a203d40a74da781ee2c8459285d1014a028404f8081158a018c5408b15024a0c4c00c801b016a02f405f814f07260f941f18b0d163a369c4db8929140618bc28b855b0f5e14542aa4da7810601841bf837d04461194235846716622d1458c88f7083e216415241238142027c0408ac51bde369c59e815902460f740a74da781ee2c942e880a50142027c0408ac50c8e18a44fd892d13de293c30284f71b4e048c6fa814e9b4f13dc59286471be2006c0858b09014a027c0428ac50aba15543bf85331b4e22d26fac3931be722d43bf855c9be3028404f8081158a047c09283c3029d37be07b8b2501022b1406480b5024a056459e86471bdb174463a4deb843e293a6f4c7931671379e07f86289bcb27bc07f892d13f618a26edcddb0699378e45e84bb010602042248159093d378636687009bbf17443024ddd90561d826edc21f1345374e2f581689b8f20ac47a4dc18ba2181a6d9ca511169368664d87369b231e0c622c8a7188a22d26bfc2410ef9351e120877899db1a844704c478e5a22ba50ac8370ec124d66a3873a828305043378b3c923323646238a16828319140a08923136228845288919163a07ac49a8b310f0622d41dc895f8ce22c2249acdb3116a0e4c1d083b7162a2c34051809f047609da48cc1eb166a246449a8b0d0e16028c050809f12be0e4c1e983c7116a2c4458a877f0f061e34189827b16622ce410d8ced06f62d14232847109aa110c58c495f8146028404f82770502086c3bf88b509b2114c588839b1b822c545a2823b166224de41b8762926b028c05081f70f222c442298d7e924b0efc26c491983d62cd4385872f00c601845a0882712322c346d080a50146027c45a83931216)))) (q (q (ReplayFast.packedGroup 6 0x12601a8048812729e40494017802e024a00ac0150125004e0098092803f2be400f4a6b95ca007a532cae1003d297e56e801e94ab2b5400f4a4d9602007a525cafd003d2926582801e948f2bd400f4a4595a2007a521cac9003d2906578801e946b2bb400f4a11959a007a501cad9003d2796574801e93af2b1400f49d19586007a044c089003d021e043801e8087010c00f40418082007a01ec03d003d00ce019801e8117022c00f403f807e007a02ec9d100b9002e4e8800a933f27444cf497d93a225f248fca35123d25ee51a897a9237293448d4979949a25e24a9ca4d12a524ce5268932864b297c19249d594be27924c8ca5f132125de52f8976929b29544a649c594ca290a0ebca6503ad270653289c0929729ac4a540b393aa02ca4d0c9d5138925864ea896089c72844271493b942224ea4baca111405229e52588a692d72924453494d948a229a4a5ca41114d24fe52388a689c7275c271432593420c920ebc97503ad05e64b5817881672534059493b929602ca02ec93f00b924e649c805c923f24ec02e400b923e002a48dc91b001533063958cc080af20c402b4e4f8e12393a65dc0171975325e01b8c96991f00e46474a5d81862972496c3b3125933560218cd498df028c6374d878e22361a745c3e51d15399e0218e669cbf0f2472f49af8f0a26ba68dc7271a350bd604d82f499731c8c65c41b9813206e2179c09b05e507ee01381fa83fb009c0fe4105806e0412115c039045508a601c82288a3b00ec28e44ff805213fa4ecc02913b113f601484fc8b7b02742de40478046011a024c023009132de4638cb69d7f0f5c5054e8187a63a02653c031194d355601f8d548a67010c29940ef805a03ba079c02d01e503c601680f081eb00b407a430b81460c2a184c0a306110c3e051830e839702840e5404d807a0132659c0431965047601f811c823f00fc08f4121807e0482125c041049509160208244824b00fc092430d81460c3210cc02f043109260208248849b010412642478082091a28ac0310a29085e0178216842700bc1094215805e0852108c02f042139462c48e509af700c46bd4ebd8f6222fa759c32f1ce1294e025814c936715bc34449818ade1f7a471c5bf0aa9016602c8ae116421204241809311c63acc18389810f42171444b48e380b211fc5cd848517d22b8459084810906024c2328bdf1d660c1c75e839307c20f7c26183d309762f945a88b8511fe0c4c5f385c511c629544d98a5306fa03fc5ec86d10e021c0c35b86451d7e22d2471c8ff17ce3b045908a9b14de238c6c988010d6e2f8438088cb1b59238e47f88e317cd3b064158837112a20045f04ebd9d660c1c02c848517d22c8454d8e791d7a2f9447f8be70886364c4714ebf96422a6c3bf87831d6a20845ee4ebd8882071c26c4e7987c239e275dc80111bd3ae62b787d89d6f16e42d588969d6b22442d688989d6701642428be916422a6c5f1890512022f945f383e108863a5445e88e11aca1bdc15f84d89d6315bc391885b0fb13abe025855a9d5b15bc2dd4eab808a09fa754c399190528fe1f08e76945f28fc5174ea78a52195c2a94e9f8096053a4d3ca55134d28ae5328a2a9d3705ec269405996422a6c74d8be500b23a7a471c8e30d422f6a4a0c803100a01c203fc94100fd3a7e74f8be89d4b0ae41524ea38d9a23e2506c0d3086e0d32362c6c500fd24f602e8a0d12793a864488591112d3a6e74d8d3e9d3b069c26b4e9b95362c841f08e9b17ce1edc5f18e9d1d3f23e43668bda9d3b24045f44e9b8886237c47084d109a60afc2cb818700e101665ed890517c60c1c47f8be7088601642218d931d33071c26a4917922e002a67dccfb082d3a5e064834c93b7297c4ed4e958886237a745c7bb1d153a4e02581449d23078c0f084169d1f07ac10d82789d1b012c2ae4e8b8cea22fa744c2b5082d20ce11287150ec511f6678863d0bce05aa02bc833106a01fc02b847c9d0f0a8420b4e858b221552741c5050e993a061068a0a9cff148431d4e7d8bc622ba73dc1c102ca06d273cc7b7117539de3d888ba9ceb24045f34e738a1e1d326dbc21b01ee0e3a4c7c41f082e05fc6364821902a263a40fc81f00de208252ec0c51b6d277e52e89de9ce308ec1c44e6f863611c41fe4e6d80da01ac4114e6b8bba1a9c4708d791cd31a24162817f194a01c2251c5270ef11286251808d0941351e3938d469ccf124c6594e658d761ae40384d658d6a3592731c06d00de1172730c36906ca06240784e5f8912043c1c54c7380621d4202fcc7315d2017a72ec39d1cb70c6c699c46706f50dce18888ae80bf396402f83731a66215c0f24a439486229a699c05f1cb234cc0494e418e2232526f1c2231c821d82639ce5900be186c36e85e311f223d41328c7310ae024c0d581af0d161a4432186ab1bc50dc60208370995b215c6564e598dca327272bc2fd10ae225a710c02d00621852705c65d1b15378e27585749a6706940d78d329b4f2ba40494ce58f521d52318c49d11f1079636988f480c30c541898b9680bf186c02f8061014602947188e2111ba238459687e30842395c58c8e5911ea23dc6d3889716621dfc3db8b0d03ca2c4422e83151c16394c1cb8b1483cb186c71888e1010602045628ce51bc6127c45b86350c620c9c1c681e5115d395e30d8e3111c2) (q (ReplayFast.packedGroup 6 0x6e280cc78f1c3d405e47090158d422a8a809c6b711c1387e0fb8e1e957738e44038abaa00319bc7b54f1d9e3a1adc80050118daa1b447aa500f990a24fa806c03500722bac0fb825a86b3206c1ac500b9ee207dc595500983920f242694ff79c722ffc5578a849c733fdc38e8807005e00c43a9406380c638e2803c02d00622a6c358861880c7028405280630e09401635890038bb6184a4fdc1c90cb627ea800cf1d1e9e11546b24fff99ba003455186a10bc63fe434581c102d13ff601d80370c550b2e497804684bf097c12d82cb05e93fee38889c49ff31a8436486fe9f2f0c542138f969fef0fdc22b8cf49feb1f9439a4ff39a6a23827ddc71b1f753fc60e084d49fdf0ec41d48bd29fdb2b945fd4feb81ae1822626c65718993fa63b088a10c4d3efe1988fbe820b04143144fe784463c3a38ac715043a1d8a499c93312713f9638b891a9fc7176c3288610859b0b3412e4fe18bba1a9c3094ad98cea2b627efc5890d1d3f763d7874e9fb70ebc6c44fd98bae189a7ebc5d10c4d2ba633a8ae89fab0ccc1988a5e9fa73b843474fd18cd23e727e7c5af0ae93f0e7e186889f9b1ffc3a64fcb8f2a1c6c408874e9f9330843858c0e9f8f0cc47e2c72b115d3f0e0d6868e9f83090c3be4fbf847a0e227dec17d016e03ba7ddc79911653ee6213834c9f6f201c4724fb583da0d3a6dfc315084e36fa239c47508e631227d9c7f915993cd618d8f349f632c440098017002a2912058c1970162056a7d7c7090f0a1ce234cc699123e28227d6c01514213eae00a8a4a9f5302a42ec86289f4f1ea46924fa5860a22627d1c83718313e8628887549f3f044c0a54f9d8a2218427cdc1ed18b13e6628586109f2f03641a84f958baa03443034f93992224fa7a6c6a711ba23842ee8f4d1cd13e465c6882f171d3e3e47088df103a29a27c6c79f11653e2e2b08f8993aa31227c3c1e105453e164b3815a9f073da46288a749f0319d47b54f7f8ba22fe27becbd708ce2eb27bdc94b14261cda330c6611e513de664287369eef0cc41998a489eeb044c69446db8bc63dcc12086430db63d52694c65f1a513dce12085311ea93dc604b809b04bd0b3e16782d704ad3dbe32e8cd89edb11744704f6b8f5e22e27b4c6ad14f53d9e06b8f65953e2a0c096c3e302593d8e33a8cd89ec31cac14b87da9ebf17443144f5d8ba225327adc315084e3d6606c834c9eaf069c26a4f55802e004c0204f518e361ffc7a84f538e363d463ca874e8e7b07dc39e4f4d88ae34d465285950d1e3d3430b4e6991c22374734868a9e9f314446f4f4b8b623942735c6a711c2237416285dd12aa39ac7a5818900e232943478f4d816e3b827a5c5dd0d4e19a43094f49908e1dd2212c3b1062a10927a3c34f0bf722842fd87389a1b34345724a338ba6175462f47fd8ffa017451941d78516075a597cb2f15de31927a2c1f71bd3365466287391bd20d3a7a1c0c90c293d06089863c9e7f088410e8c4a9e7b1d443a682c304213cee408888e9e73044c1c54425884a07cc1a54f3787c6230a79ac47106f93cce38d87970ee93cc623a847318c93cbe455838a9e5b22f41e583d1169d3cae3368f2987a222f2790c66d1e4133663d188b88d733c7435d86b918a233626d3cb291b4d13fe27f800b13b93c9e4dc837a9e4b1c243858bfd10b22ffa791c31513893c861f188bc9e3f246c4b34f1d91ba238422b8c509e370cc41234f19994a13d42ca859311b93c5e27d86049e2b3c541db83ad16c53c565b483b117053c4e78983a507622dfa789cb6307362d92572c42315c93c464668bb49e1f0c6c1bd4f0d85261f72785c5ab0b6a156a784c2a1131d3c1e076845106cd3c1607f862c9e073c0c5b283bb16953c0e1d383a5168d3c065d287e917413bfe0d6816a9dfb304c3c88b7c9df70b9417481e89df308fc3be4ef7854225043ed4ef5812216c4779c7e115aa0a8a778c79f0ee93bbe46488c717753bb6021803f0c7d3bae2da85329dd3231c5ff49378e2224da773c46908e22e6276fcedf1dcb30943f48c129dc720b43e24ee1835a05a276fcc251dae304a76ecdbd1db71fa439a4ed9948e28d476bc70b0e693b0e7618c1f0fd23032639c02f18e537fe6098b7d183a37fc5d64ed5805e00b41b44ed38e560cac4574ed1919223145e14ecf8bbe1ca44574ecd8362047a765c1b102493b2639287749d8f1e3c3c98c0e9d8b0d9c1b6832b04253b0e3f387f318153b06006800f0671394e5aa80ff173d38ee30a818b0c21365e08c838a9afb23245da4cbb85661f6a578c019065a2bc2582c06d02d12c06017802d06d92bf602180410ef918964e287670c4a0dfa57cc7d915aa20a2568c1db15a12bd60fb8cd295e30394576c36906ce0b041094ae98f4622fa572c31507522b860fb834a95bb19a456cc7af117d2b563ec82b90fc12b4615a8210959b07d46664ac98f0a394a562c72519752b0e3c08d96957738ec46e401f9566007a535ca9f14d5299654d8a6494bf2a5c52f4a55951e2952526cabb1499292e55b8a4a94932afc5244a47955e291a522ca8b1489290e5418a4294832aac5204a35954e28d2508ca871421280e5498a0293cb2a8c4f24a7988fe35f2049ca810125275e54089d693a329fc4e8403d805600f2019ca7700650136015804c808f025c0234049812e0122023c035008d) (ReplayFast.packedGroup 6 0xeb486d8abf21ce438454190eb21df43b40498cad09363b02876c6d7193943ae016802b037e43a60d78144a1cf23dc47c885710aa439636c8092a1c3003c0068011148a0c4487088f5193a215c04990e38932127476050e18022003c00686bf0da61b5c36c8a9f0126376c24d8a54a1bf433447a50dd8022003c0068ca314962a04018802d005619143268647150629ac2e6814f1b021b4c2aa81bf196623d286dc011001e003465190d3920e292a6f1cde3157e434c7b250d9a156185a869cde3157e0044007800d1946292c8698b00a1af2a1c86ac3070501434e22990cf91fe29327b2c011001e00346518a4b120e2a5a6f1d0cf0da6433c7b28327151e0044007800d1946292c18888ad115600ac01788f911ea20ac427885710aa2124520824d01262abc24781af0e222a5c31e86430742145c29f8c7304fa2a9c50887831bc5433e008800f001a22b403490cf11f223d442b88551092024c2ba81ab21a31a444f250cf953e3d941938a8f005a00ac00686bf1d96432c541814b0de20512866c85710aa024a865c011001e00346518a4b062222b4018802d01fe0e9c1be89b712ea3d7c53290c993ca1a7430b50938022003c00690a89ecb0c9c547832915260044007800d08ca11c455f88f711f2215c42a90a90125328e7b28a8b064e328c58083292125328e7b28a8b07ae2a5c008800f001a0d54651801f121e3d9c5264ca39c16328a860c70d0e1e317a81fc1f7207d42f64b081389ecb328c7b28d02a1730f9445e508d88423d9e85b88e09ecb1dfc006800f00223d9c5268ca3062219743d787bb0f461ed445e8aa71422290400f839303ee3d9450e89af0fc6237c21090b906962a3c84789a904462a5c6b582f104ad3d961c98ca3211a2a6c30d831106ea26b41a780d715063d941e88a97151e0bc411182569ecf328c8468a9b0c360c44008800f001a43043bf90bd0f5e1eec3d187b5154e2844520801f03ee1fcc6668ac9143a10cc4d68a5f1ece0d3a66ac8ad0da633527cfc02d00563e7a863c901003d43066818ca3a1822a9c65190c59566430e3da909ea18322ac018802f0f5e1d42651cca3213f19bc45c4ca3801a003c0088ca3149a1fcc84f8a45217a0c4486190c1001a00440078ca3149a427c522842914060cbc547843314be10843f990bd14fe29dc4808057157e2a1c851848507c21b6436b84d105f6024a861c011001e00343dd87a314222b24520509f994600b401590c3150619cc84f83dd208d430e86290c31535431645686651c41430e1888a9f064e2a3c07f90bd06522a4c6ba83d7152e119c1be89b90022003c0068ca3149a23242e888a70cde22e486187af154d430e38490c18f462aaa85ecca300ce01941c990bd15160ca4580845f217f19bc68050bd872642f46658a82a17b0034007801107320eac1d78a5514be2a1c3dd8d24994735d4008800f001a328c4f24ddb8ba2192406b8ddb1bcd328e651901511c20034007835521720ce4204908f152e22b400888dd00d21b3434786cb157e15d440090bb9212007a70ec6491c39328e006800f202a23841aa90b90672004465189e4a1730d540338065065e0f2c22e50b78d42279285aceeb0aa942ce008800f001a1dfc3cb879d0f4a2a9c00f8e1f142142c652a8327151542be4038fdca15b07dc72350ab8d4e2792854c6e313c9429e1118a10a14b1b844f250a3890a23e2850c76701fa3cfa84fc06700ca0ca41ee845f160142767ca81f903e2426e06c909989f613e462c509790b63bca84ac5b10d1d424e76083551ae9424654583291405423e007800d08a6110c19c508d915a194c710508b8dba2792801c64f2005385e0fc8e16a113202c4048070a10f03ac1b3508580da01ac4134a018c5628043b350838f6a1572276c4ed0b5214ca840c5190a36312a83fc45908b601c2258c8df11ba1d3c0c684b0a0f7112c226907aa0fb26e4453507b9cca01c42ca88dca0f339ac35388e111ba112c226859500e13fae2e886491fd541de2e8864901ae27c430450758b9a156a839c4e50a6541c62e68704a0df28843b1506d8c9236a2835c37d18f331e44d8506988320adc20f405786261e0438489af1592088c5098433199e31543b1837f06f6066c02b506785a207441464ea59bfa10741718ea4a0cb08343a7506388660ea40fb905ea0c3365451c4e1f8e16403c70f505f942e269c39b905d91460d2a811c6b111ba2384162902300e2164437d87050992416e0d381caa04706140c49022a0b3125420b5057a01e1cd262bc1f118ad3d263918f48a0ab1c3c18b89c4a0a70f141c44cd599aa18ea6a1c34d1a86181a828c3d51415413e0d4811c85ab0df416a837ea09b032c18c834c998f3c1c6634c618e223182779c8ab1de5412e35f86faa093005400b803ea08f07240a75045908e1dda821c02d006218624c6c5c5131941063328d18a07f0d3c594cd391f5d2a8e3508b29154540f635886b50d422ca454d8d3517892a8e5518d64a077172c382503983920f240a75037860a135281ac305112940ce673834c9ebf191c7af50318f1a2dc2817c0d7026928164b08a04a05b074412b502b81623d7a082c5d101a217fc08250298d2e1a5479850278c1240966a5896a9b130eac6c450238d6218643828545117140862e88b6aa03f0b1422e501d8bba1a74309501b82e6))) (q (q (ReplayFast.packedGroup 6 0x3c006801f1482423c557882b034e019c0348ca3097620948688a93119e1882847c03100561dfc2ab4621802200340078a410e2223e44158011001e00342328c95150e28fc525903d114e27144dc8a2114a20df43b088b501ee1884322864114d53256111908f1929434624290cf8886105a854c1a7005a00bc848c45306d540f60d38393073640f2847c1a707260e5c81eced5151512ee388803100560044007800d005e1d543bf903d149a237c221845311f22a4c5228465097a12ec13b8a1104460e5c3b18c931e1d40f63bf8011001e0034463890b156e28fc8544ec187ae0da2651c011001e003418d8ca3090a280a200c065001a10021c2c09310be2abc0078863002200345208855003e16cc2dc8a8f00ca2a9c1c28ab71d82100647c8401090a05a2760c8f9090a2a4c18d88cf1d3b1e045808a871a7f1eec69f4385812616e41c288f89c731e042558011001e00344858a4d11be2374229903d0d2643ec522892d1485328e0d38011001e003418d831314062a2c639c43d082d0e16049885f10aa01a4033882310c60044007872d154e2abc126800d1482007c547848515260c6c4678385219d10062e78011001e003486843858f02069c015802f115e237c2e784bd09762c0413b8a86834f019c008800f00d200346518a4b034e007c488890514be2afc2008c7321220e1474e8823091a123c42f809298e70044007800d1946292c0d3801f120a2afc4888a5f18e6281a200c011001e00346518a4b034e007c4828abf1222297c86d88ab150200c401787511c722abc8478327140e3b0436b86d9012621945208711080244063d98a86a11f0044007800d1946292c0d3801f1222297c86d908f1ecd42a65808a109d3b0e1486d800f002200346518a4b034e007c4888a5f211e23844828abf11f21b5c36c86ef01260b7c26a43858022003c0068ca31496069c00f8905157e244452f838511ed2c06416871119fd1006008800f001a328c52581a7003e42a454d8905157e244452f90db06220cbc5038a930da6233c54f84010c8e27145288011001e00346518a4b1d3a44045478b01116944060078011001a328c5258e9d064e29141d888b4a1fb0b7c1854ec19d8223da87dc02d005607243388146a1f3191c6e050f382ee05d46e050ef8022003c006870b0e12291c42c8aaaa1bb101c1515091a1b6423c46f4b0186de436c008800f001a328c525839321220e6c52f8a8b211e2c021c2d0db1d82423c1c28b00a117422c53550db8022003c00681a7003e328c52590cf92162932865c4851d45432611b8487071d42c632d8cf113c942a6008800f001a22b4018802d21913a76008800f001a069c00f8ca3149622ac3bf878d1d394246008800f001a328c52583ad074242c27c5c29f0fb510064568031005a0044007800d0ba2279453286a70c2d069e0d38401157e23d47b2c011001e0034639c6cd13c910068548f6486ab11ac1bd41a7a1522a5c008800f001a328c52590f3034e0e4c63990a9152e069c008800f001a328c525806700ca243452688df21ce0d54200845c98e7215c42a8093032221245578011001a003c4278a410e22328c525882b115600ac01787e310f621f443f8c73154e1e0c86788b514a2295c6ca8c911db233343b1821b04f628447c581f7119e42427c5c011001e00346518a4b115631cc55387830e22433c45a8a5719221d8c5288761145629fc53b90cb0f8e1f1427082d10b3a15ec7c550cf806200ac322855ca1970044007800d1946292c4558c73154e1e0c1888031005624fc64887610a2e155a854c1a70022003c00690cf157e0e1442b88550126123c85488f8870b0044007800d11ea23dc35f81b308ca0e14760848d151e0f540498a430dca432c54f50cf8022003c0068ca31496433c45690dd12aa2a6c86d8011001e00346518a4b034e0c4449588dd11c229143f188111002423c5538aaf078e2844871c79121f54376008800f001a328c52588ff216e293286dc011001e003446588c5119a291c5268a0310023a5286cc6390e053a766398aa69bc71a744f241a78022003c0068ca31496378c55f90cf001e004400681a714ca00c401688ad21b1378e6f190e721c643ba0d3cde321b643e455f81a71d8223dc47c885710aa21fc74e80929d8312142458ec0834f436c87c8abf034e237c84790d78916439a0d3c1a7115600c40178753154e43e455f90dd21b6003c00680111bc629146518a4b00ce019486b83b107362a1c52a8307065e122c23084d0a1af435c008800f001a328c5258311116a2944662834b03ee43dc54341a7a1f22afc86d800f001a00446f18a450842237c52684291406121465688f711f2134c42a81a7012543e686d90d70022003c0068ca31496378c52288ff149a43e450890fd21ff42dc46e50fd8022003c0068ca314960c443f18801155e232c87d8811154d43ee1d881f70e161cdc5098a1d190a252c4d68a57069e17d445a50f9a1b643de3dc90d4a1eb072426b50d5805600bc86a50d78022003c0068ca3149622ac015802f0efe31cc553879121ad43c62e6855ca1b70044007800d1946292c6f18a45152e436c21084330846293450190f121e7241c55f50e183664382878c8df1002019c0078cad054a43b4049849911f243860d6841aa1b70044007800d1946292c6f18a45152e) (ReplayFast.packedGroup 6 0x4402859c011001e00345268069152e0fa42008a830ce6243c846cd8b15652aae008800f001a01a454b8aab12062932555c011001e003455589e49f37069c008800f001a22e48598c77148d2aae1f48069152e2a3c2358011001e00342008a830c3619cc88283e514220c4c1ca8f9b06f6088c5558cdf21753e6e35088dd211a0044007800d136233141a581f7154e204485d43e988022a0c33883e883e707cc7cd4f5988623d627b6c6d711e90fa619d806908022a0c30d910507d20044007800d14962a5c4888907121a2acc55f8a4d21e206fc86688f500ce01943778ca31ed943c6016802b001e00340178147024a3b2c04681af1abe1c0c47d824d1102221413d4c6798ce2acc504c03100561ee4878469b923e282434d4de388022a0c008800f001a199c6f19042a20b00b4015800d0296053c80bc1a3024910060348011001e00342008a4b06762a5c03380650022003c0068911120e24345598abf149a405c651845ca06740cc45a4ca3a1da32b404984991945440e2d68092a02b3bfc04982e5083d1006547831300d22a5c1ca8401153e03fc881906b01ae192480a8ddb13e20d3435f86931356363c3379104a02b440c0348a97202a4232881c66f00d22a5c006800f002229342198a8f08022a7c1898395005a441c34989f1220629924f8c0d70c9227c46d4510780d22a5c2198a8f08022a7c07f8313072a00c401686191536035c3248ddb069a1afc4d58d8f220b04cc0db86fea11b0044007800d084210cc4708a4c9fff178c4f24f678f6a4232200c659024e01a419d88bd11721eec1f340698022003c006840100d229342218f6680d3003c00680111ffe2adc0348a65005a0044007800d0cca440e80e89e4a11f1ed486340699ffe2adc0349001154d41be111906e80d33ffc55b8069157e423c8818a82a14b19cc852510387c60044007800d0cea431c87dc7b51185423e547800f001a004401784011ffe2adc75f8a4500d22afc8478aab0f4600c40158901156619bc878508f92022acc8478a8707c243663db90d4a11f1c2406b8399062607dc1118785069e26a44d18c9118aa1d8c476837a907b20f403f4e21806200bc3bf878b1c413ffe0348abf11fe3ffa846c0310056173432b855c9fff1004008800f001a29342219016957725ac45389c51a9626b45288609069e1cc445a49cb8bba185a4aac0d70c9a29fc010892d0c1205dc2c0843b8876247c4e54401951e01a454984011576255252dc9b914b622d24aac95515062afc008800f001a292c52690a9148a0e6c71c81c9119a0c6c016802b1ffe26c44dc8a5b211e29ac32d8147211a00c401585cd21b21552853c03100561dfc878508f806200bc32385d1116a2714482877f0e0e2acc3a88aa70f222a1c1ef90d49fff003c0068011215229141cd847106360df407b90fa9c730034008800f14ca199c80349558022003c0068a4d1c72299435889549c732afc006800f0022293452583a721522914238831b006200bc32680d71ffe0dec8478e39154e20447a9875514821eb4853508f8022003c0068a4b157e4236482801e9fff0044007800d13623314846834c9c7300ac017821b1ffe0d3c6628a51116a1dfc3c88e389fff086c015802f03ee2a1c18387b904f52aee5478069157e0034007801108022934007800d002242a45228a93119a11c418d908f20d63ffc55d86590ce62a7c52189e501fe035c676837d084231e255dc00f001a00448548a4520d6423c8528a4301ae2aec4a589a3069a108480b4abb801e00340088cef148e2aec5538709220333645554cef8e161c445538cef155542961f190469fff41ac008800f001a174453589e50cb21b247ff506b8022003c0068a650cca401a200ca9300d22a3c8358a8b214a100455b50a580d223fc55f506b957e0044007800d20d6424e47f8a4aa0d7423c2148abf08e20c6c008800f001a424c32c86650ce62a7c54d8a4301fe035c8355093957e0044007800d1b16431a823c02d0056411a034c011001e003484990a500d1436e26f856080d301a447b50d193720dfa852c48d091e4294049509380d223d2847c39b07322adc7608a82a07b130c37f4ec187c6332a4aac9e50bba255274ecc5506fd10e648f89cb087138e6543830704f5319e3bf8031005e1e343c38c669c4331045554e1f891e328e36c88f88c431e3c70f4401834e00b40178ec080d301a48498385891e23e2034ca8f070a024442b82e510c2219416f82e90c42328c00880690aea10042e78031005a0044007800d0976299471086eb0c2d328e5578e9d19460044006800f1482007c015802f207a38e439f827b14222c063c48b009c733a746518011001a003c520801f006200bc71c8754a117252c527503d802200340078a41155e3a74651801f006200bc3a88e398efe2c048804621951e0e1442b82e510ca0b7c174801110c201a4557800f0e5a188403388231d3a328c71c4e9d834e0044007800d118e233c52690d1140538e65538011001a003c520801f151e423c81e8a650bb6049471c8e9d156d40f63c0871100560044007800d005e3a7458089c514962a1c528903d04ee22d41ef908aa11f069c457508b8c9a290a310c1a70b9e22ba25dc011001e00342e8908a870b2a3c033800f012621542dc85b70b6616b4431885f049a0a941c284010022)) (q (ReplayFast.packedGroup 6 0x3c0068a6b001e0034008805f005a007c7938ab70cb2198468c8a9719b23b2a016c05f0022003c0068a8314be00b45438955878e43da016c011001a003c541824f1ece292c4aa8abf0cae00b24aac00f002200345418a5f00be1b4c2458e131516433447d402d80220034007802b00be297c4fd8a43077600bc5538791000600b447f8a4d116a42a48028a51148a2a6c6ca8d3d198a07dc06b834f06a6228c45283150e6e0ac44aa4e13801e00440068a8314be017c3698e1299df1edc4614a8395062afc4838f67156d2a0e6c090ed1ec9000e02f8011001e00343228003150642cc525900714d63e7c1e48a97121a24444838a4d15662afc6778e38a00f0044007800d2166292c0018a830c8e299471c8a4d121a401c52f50b380062a0c3228f2900bd410e487801e8007191402f8011001e00340938003153619243268a6b156e42cc7b38ecb1a32297a765c011001e003400f84ab12122afc3698d8111ea3b2c42f8f648007191402f8011001e00348218a4d00062adc82088b9152e243c3da8ab28007003400780112086293402f864b121a23fc5358a5f00062afa803c05f0022003c00690411496192c54183c9200d410e32286b120854356391885d1f15434e42c88f6a17706a408f50b790fa1c02859c7a3006200ac294865d0ab142c60fc8352a15f00bc018802b215d38860328031005600442aa85331dd6023c71050af8aaa15642e687bca14f108c846c31515912a2e02f81a7001e023408d8a8aa08f10dc0698352a02b070426b50078cce411a7ffc05f00ce003c006811f070e02340d1824709ae1e741854a7794ee008418c831718bd3d967b2805e9ff717144474f9b80be069c24a88f7071223e41748c669dab069c76a4a8f9216007a186c6890b721f620e9c2dd061901a61e48113020d00be0188011001e0034017900114963e6c526890b156601a4008800f001a40045258f9b149a242c559890d14be074c02f88ff157e122c5474f9b8022003c0069001149600c40178f27156620443d587549ecb126c24e80929e4f017c0d38011001e0034488890514be2afc503848b18ce1b6436988f705d20e241c883c9023d3b2e02f806511ea23e4175886b093a16b4710c1cb0e0536be3d788ba953f0b9c1234a938392133a547c05f034e003c47b88f9219a215c0d88a8b848e0e424bcc6351d99248e02f81a7005a00bc1df836887d3070437e41d380be0f1c3d690d4839b074c0e6834a80d31e54620405f80be01a43388a8280d336bc0d3802d005e0fa4545836900d2049c1f68a8f001a003c0088a4b152e24345268ecb15260c6c7938ab312f2017c3228e21006200ac32b85cd0cc61ee454f8557153603fc28b85d106fa248c315431f863e17544e24f278022003c0068daf149601a44888a969b5f19bc02f4ca3836e36ba02fc3e9151601a454b8a8f0022003c006805f0636280c7658a4d121e240c5598ca3157d3b2e0d3802d005e337e224836a80bf25e402f4c95918e3fea4bcca8f00d22a5c2359015157d017e1f48a8b00d22a5c54781a700ce01940168011001e0034017836906d625e455b83db1422017c526845f121e240c5598abf19be378c8538cad14822a9c3848c95105623d4633c6d721c9017e1f48a8b034e00b40178011001a003c1b48979156e0f740348a9700ca017c00f8909157e279425dc6a10d9a1bfc47c81a50395017e4bc8ab720d60fa454581a7005a00bc7108011001a003c1b483dd14860f6c5088a8f19be378c8538a41154e088c384837b192a26d44db882b192225d402f8abf126e291c40090fe80bf017c47a8a9f0d7e12ec504c6491bcd25e67108069152e0044007800d120e24344888abf149a2acc8038cef141222d44bc8c67150d28267108069152e0034007801112222acc4838abf151e293c62a837b1d9629041118a09150d3b2e7b28d5e99df0044007800d0c9a191c5418a6b19de1b4c86f4e2187d22a2c0d383931da9378e3d488b892f31e447108aa68edb0a7c20f4401927225e40fe43e988022a0c0348a970022003c00683e914d6196c3b68a4d1bb32434487908d156d33be32d802d005606fc08881468edb0034008800f07d229ac3b686c913c92a0645382231e4d1db60348a97151e2a0455f846b08022a0c0068011001e0fa4535865b06260e5467780f706fa26d46488de30c76145c3b68a4121a6069c008800f001a22f41f288b9115e28443bf87071bb11db60d38907156e22e43b688ae9bc70034008800f07d23ffc5354cef88022a0c0068011001e0fa48588a6a8457260c1154aaba16e1bea540c40115060034008800f07d229ac32d8a8f06261b4c47a88f9202a0bac5558a4b19de2a0409e811122061c0a540c65b150200b401581470c8206fc6594cef88022a0c0068011001e01a454b90eb219a244400f4aab8022003c006802f19960f946778a1087d310045418a8f06260044007800d005e186c1f48673220a0f945088aab157e42cc80a8de311ea33be85d870721de33bc55390af148d378e547831308022a0c1f48011001e003430d8673220a0f945088aab157e43c46f18a9b0ba200c4016802b0d9a3b2c2f681471f361bcc85a501580d22a5c54781a700ca0044007800d08ca119c47c88f714061b5c36c86cd202943c644d8f6511f2119485dc67311721dfc47a882b192a) (ReplayFast.packedGroup 6 0x18c32280a3013e087c04a88b5124e1dfc3c18791163a2cc458686711a7638d458440958ba202940508dbb0e021afc0318645043e18a4470842114b2363c5288cc51a7a17443228ac1012a29f43388b0901f2035c6d4860906a6004427c84e303ee245c0b98931009204e2881c905167144063378062a1df43bc59250ff86d202d465144ef89de14ca135c39104d60e2a87bc167083943c63f48736a1df1b246d350eb89d21452873c1670d1d382605280a30fc61fa47044dab814602846d550e5872e2b2286fc315075e2b2286ec083010202146dd8a9aa1b30c6c86bc9c51362320a866c9fd1bcd431674882449f6b0c5c7da50b3829e053405a8124a15f03ac30950ab8ab641cc2ae50a988fe42940be8c4ea14b0efc1b350a1860e224284ec457155d42563db822ca11311241948416a0ff1f943e24a9f871a2a7c1c5507b803603c283cc2a10fbd408e1b483650312408a835c32906ca4176222844700e14126195872106d20d943a7875103121654811c2c500e131a639587cb058631a44c75011999e087c7f486270c5a210445085d70bb242827f4cccf043e3fa2804c3db07ba0132803c44102c2063a329c5db0ca61842802c597031a01c27ffc17b02d53fce7ec86b7197a319c7f3c44b11bd3f6647088dd089a319a7cfcaaf08b623827cdca17134e417439c4f8f8b9a198c37d4f8384721dda7b9c865091a23da7b3cb15002a004c00b8a549ecb3d545ea890718613d5647f890d17ad34ce5ea8bc11a662eaa779c32d0e460cac57e832706523bcc2c684e709d61dd43be824513ee1e844144ecd8bba42546bc40c181823b327a7cb09002a005c0098a429e9b0c4c1ca837a9e5322b41c4838d035e047a276c55d09da1562793c18901dd3c764168b8c9e133bdc1bd837d044603fc5ac4ef797de3f9c5d94eed86d202ec65144dd89ba3f6276ac5dd1b4d000e00190789d97000c83d4cc78006331a759c00320fd39a600190109ccb000c824435980060d62730c003211138e60018f4e8d73000c35c44b1800612c2710c0032045384e0018e689bc3000c7c74dd980063e0a53ac00314e9364e0018f729acb000c7aa46db80061b6a6adc0031e9935660018ef69a6b000c784408980060222043c003010d00fe001803e8117000c04540418006010267ac0031dd9010e001804295fb000c57e4cc380063992410c003104132f60018d64931f000c4c7494180062502651c0031cc131c60018d5898db000c65e4c678006364a62bc0031ab52a160018a8498a3000c67a4abf800634d2544c003151129a60018a68956f000c6614071800601c2559c00318d92abe0018c509557000c6384aa78d262a6e6d380a50142378254bc18d0302106a02bc39700ad275e84e8dc0805b198c001802d21562a5c4eb8aa71b26314454d88e0805b2aac016866514952aae0018a9713ae0d64553d0ab115a184c0c488e0805b42ac54b881b102200b400f4a9b858a22b44118e6d0a1a184430b866b06b603ba54bd0ab11b902a60548c5e95170adc86e4a8782fe05a2541c6b111b929fe15a82a294f324145244a7788a6061c4704955830205aa2f6c36706d60f6c109456380063c72271c4fb09f2315a167cd130a32158c27141a78b9a1e7c2ab40938c5616843144031999a2b34018406784420b3c3b1406581fa18a40ca813280bf18a46518132806307bc62c402f8ba218240fb801109f20d3c1a988a3063243cc39b891b056224e2016c00313ae242c4888a4d1fe6297a015c3c708fe3aca010c1f90d3500460f88317069d003e1e3838e801b03fc0994003801a003c008805f00ca2afc0188a4b1e4e241c5598a5f12aa003c006801100ce00c45258f2715661734015802d0c36284400190af1dd62aaa001c00f001a00440338065157e00c4525890714be42a4522802f154e00ac520878300060ec445a8a511b2a26bc0fb8faf0b06331469e802d14fe008433186711536290c06b84f9069e0d4c53b90f3056236c2018c05f0022003c006803114be19bc68c403180ca2afc48490c4805717b402f802d00ca2afc0338003005e2a9c0d3803100560044007800d1e4e241c5598a5f0b9a1e7c85485570aba291429386630ce22a6c52185d10766035c5418853108e1dcc0498aaf09121c2c4658391157606a418a8a7914052a0e007800d0022019c0328abf120e297c8548a45005600c47938ab30b9a15743388a43076600bc55380031a5e223c18387e310022844557879103ee1c2c6d088b480cb019454185ed956e12ee3378cd880cb019c02f802d0c3600bc0d380650022003c0068a83156e41ac33785ef1e52346425d8e210bda17044578f650e5a23dc47c886118cd2a0e02f8011001e00347938a831566435c52f4a839e4e2acc4838abf21da3d9487349238ce63ca2033c011001e00345268067152e243455b866f001a003c0088a4d00ce376454b4067801a003c0088a4d00be019c55f88ff12022adc55983cb0cc319bc87d406780be0044007800d0cc2007c7938ab707963b54033466180be122c006800f00222934001802f154e248c52286611496019c1c983c714221e440fb88b514a233146698a03195a319c47c406780be122c016861b034e019c032800d07163e6c23084d32012068c08f4661805a186c02f81a70796429469290d907123ffc1c5402d8022))))) (q (q (q (ReplayFast.packedGroup 6 0x242c4868bd0855f0e5c11187850e1207dc39c8a13143a333c62a8375135a28643b3837b06fe019c12b834b069e168c0cd82af095a05d403f89c6a30322ac3bc8ec922ff0ba4122475b8cb21d6a8bec6630c2545ee03186af0d6601c28bcc90917a945de60388c5180945ce3ef87d905ca0a8a65ec063002a004c00b8a0288b3018c7cf917308b232f28bac7d90fba1cac17182a2a2e7018c7cf86b71c713e7e0318f9f11b945c65e78907184145be7b28c2ca2db2ebc4838bbea2d7018c47f8563172538ee03185111f3a1d343a88e3b0b2e0b0c038516987c222f2677c3e119dd05562d784eb0ae5033e031856b00e21a8c0af868a8167318c48b80cf02aa02ca67ec7a719f944760d4911ca2cf23fc5c951658f2a1dda8b1c7990eed4586292863aa1df1ee4877515f809642ca8aec5f30e71456e1d38b7ea2b3072438151578f722262622c70b1889455618284d8a2a70c6c62251518636422a8a7c0631122223c18285cb197a2afc47340c7835e031a8a6c3e51d3d452e238831b070544be430884d225d45264808b8ea28f018c37981c7128222528a2c2371a2d450e14187c6a28308d413e513f8cb218ea89ec903170544ee1218776a27311c489bc9c514da23c289ac5b506e131a603185710ad605840b3807118d20222899c3cb071129f6031866f120624045c18b8f0f6a173487d83e307c2013453e513180c619bc481890117062e3c3da90fb1a5e0f8c1f082ff009a3c2c7d84edb8e163b6a897cb8f12022e52896cd951a7a1cd44698604a107018c3da85cd0cde43ec37d83e307c20134841855b22571394653512989861c0a893cb8106362dfa892c58b0ae91d961ca8764a2472ef45db8b6717722c5c5cb8ad700ad44860d7849ea23f1a44344818102d1447605e8168a237018c47c910511e9399603180131cc93c765c78f1d171537e67c98df8a23308dc1c444638312118a88bc49b22214456372911390be23d2888c86111ed443e175886a936f0c4c2e880ff01ae19241cc8c83136226dc69e8d8f12ea181c349805e98f331e4641510d9a9a2b92885c063002a005c0098a4ca21314cc883c5590ab6163c28a5105835e32ca881cbed178e2fcc5b684330fe60ea4564510180960a02877c04b04fd43261748d64a103046c31e4d6580c635924afc5db12bd249e1cf8926965f0c4c5974edd8f7e3b7270bc7ed1c2d365e1998d9690d3018c0be807090cf219c0488868820b035c08244e3804e138a79fc03b2101376e01c8f3e965f0e646ed4aa995522cba83fc70b20fd429e1d490a6959b1e145664ef58b723bd250ac71114293ece3c28fb29df31c9c77c4e6f919a39ba83cc72b20f141661e390c89f0f0cbc82c4a8b85c23e1a0f3c1e7151529fe0ed8a7ea09f02f482750dd8ab216a42ae4afd80c6005400980171481297e03180150026005c52f49bf937e2bf285dc0bd21752bf60318013002e005457e437180c60dc26b2c0151ac925864b089f895b30f4456c50d18886238278dc1eb09ee1d52754ca51198a392271fc31b06fd38d62388f0e9c6300641038ca29bef0e546fb4e09866a22ba065c0cb069d381e197849507113816193811307860e32700c113079202826eac01901dd37361938ca321fe006454f4dc981ae0e641a64dc581d60f641b44dbb87ca22fa6d5c46b1e9936768688a268e7b0e5c0fb873d1a723922637c1db04252d16335861296830a843ed49958bc6265259ec23307112ce600c80f4966b0f6433580eb1d3d015e3f9805696631edc45c4b2d890a23da590c3c511752c76189837e9633122c68b4b1586263aa2586c6131e4234040774b09803603ba553cd19025a047254dc66919b129f684190730ab52866384876293b308640f441238bc6369a052c5e31c6d027e0ec8212812b0a0413f81d9042d021640088dc81070b5c624408190de1f6a031c0a5013e2c8404a8b410106020404280630cca2cf447f8a9b1689029604f8e011641028e0cd862881430e2c78d838e813f027c3388062813f02545a080a322022cf448588ff16722d1404f8b310f3e213c697409f961202545a09101167a23fc5a2890d163a28644858b3914fa19240418081010a027c3bf87ab1c0a1ee445a8b2d161a29447048d951a7a333439a8acd03de13e427d8dc9154e370204fcb09012a2d048808b3d11fe2d144868b1d1432242c59c8a7d0ba2192405280a30142027c69788991056212470387e3166a31bc463872f1b3a1c043498a07162a03fc09189d9136227f4528862b116a145c3c5875d0aae2c341bf874b0626373414049d99a7a28ac30287c50b3e2762091c8c71bce048c4fe8b1914c638fc6d54d9d812a2d048808d9d167936d63cb88ba9b5317a44574a0f873e035c219831318f2249a363c921141e1b1a69dc0fd0d8618a2644c3c71ce12c962f58c889623081c1b54ac189ee1d3253ece31164a02940508dd492bf22b42f3892981e20daa493c46b190505062b88688812b018c8808b3d012a24a44af4095814a02846dd8701010602040428141012a43ba0a0d101167a43745a28dc51022440a04acdbb21ba23848808b3d168a025458884531b6902568808b3d165a36ec4708dc500c6050404a86631641050621086451346293c45a89270f1a2c7459c844310022c640a08e48812b17448808b3d014a02846dd87010d7e) (q (ReplayFast.packedGroup 6 0x4abe198929f01da081403852ad82fa05a2955c5490c2532c618a8cb0a553307c5de8c0d18522ddc5d387e90e7b10a439e52a78e221d8a952cbe30ba22fca951cbe10e222f7a950c5e30c754a7e8f0929d877e0d9294dcbb30ba22ec294bd2970d194a662a485390c754a5e0b4817b0a92151437e52958dc21a32949c7391dba2e340fb8b74a52323144658c22a10f0f548434fa39f463082947cc0b106e30228b7cf5522dd4a366108edd181d4a2e6088aff167e306c5bd8bab17260abe18982aea5132d0c5818b7d182630745ca805717594a1e39388ae8497092c0f44dbd9b7a302c3888c08a50b30ac4818bd0a50723144638c24a5031b2c939527f8d961a2293ec36506d60f64078527b985230c44828c2ca4f32fa45f1890517c949de2ee88aea4eb30a45ea8911185949ce2a285490df549c636781a50df949be1c9839b071a3d9a936cc8f06f549ae0d781a9083d49a60d480bd0249499e3859056a4cb01b403784609a471eac69152638c8e1b245fc5261872622d47b2864d07aa2d820a0c5e9028111b6236846f1891497e10683d306d9404e1958335172a10a45e14c51a026314292ec22110761d8a92dc1c907aa496c26c82ff139e1b543689220a4b70f5432d81c923c2113c2e5903b0e06401436a86d124420bfc26b92231129488600a9220a4b3163c2c987049bf31c446fc525785f6495624384d6a4a70c1c3d0827ea42b237490a88e099bf0ca466f52518bba3b34728868ea49f24444858bd7150a30c290ac92b1d662f5c40b9214a49b225444782d905661eb41844f559eaa492e5e98903185d479603891e123c945061009140a493164c8f049cf8b9a273a923c32312954916457832b065a010a921c8ab06d148be38d8235245d49063918859116548fe104836c8cab03ac32a523d8e361e6c3bb51f38a5247ca91dc333066200b291cc85711ed48de3289160a46b1e9c2918c3ca4670bec13b52318a5e010a911d21f244548be3cd8778a45b046c2448390a45714bc3be522988fe1062913cabf11cd32268828c88a44b242c6155223836616e417592218026005c524521f8b7206cc1758014a43b12241b88327077e121c732838ca437217442d8e64a43321444298e64a42f2f5c90ac9111855484e42788faa4230c9c1e08e70a41f06140e5520d802e004c00a8a6aa4170c9c1e091e2a413243460d52078f262dca902c92f0091480e0c582c30b2e01c2900c18b01e147fe026855aa2330c9c1e09118a3fb01c42898610a3f71c9c392803ea3f3328c078806b042547de3bb8243137d47d615d830aa3e71e9c3bd51f18cce45ec30951ef90c6219473251ed841e408c3a940cf8d9e033a8f5c3df039205228f4c783073622d28f3c59723ce13540c380710572106c20b81a1066e1a840b551e78b2e0afc0388181152e106416c833506162004152483f87c213442698301030e01c241ec83f107947960738366a3c708ec1c64f398ce20c9c70281131e72397c3118370a3c311442278070a3bb477434551df8bba35e48eec68902c215ac03851db889622b446f82b912aa031420e51d991521f8456a8a8a948317a42f58a40a3af19d40c951d58d6223828e9d1d3169e0e845a551d387720e9c5cc505b8e0a416c37d51d1919e2ed28e7cf29046601028e6c6691b15472e80c91c99a722bd2153c2b7054d471e1eb8e02a38b080c3a851c38d6625028e0c20106c946fe47088dd102e3aca8decae50e1235328ddc04d0aa90a7614e8014a37323d447b81b30dae123400a51b790ca23da8dac5db0bba2faa8d9c41d035605aa8d8c441087e01c28d7c8e5235b11342258070a3570a5420b51a991ee23e417285b90025469e425884d002546964548c4c968b037c5a251a3a3462dc43c58c08a3471e0c3c88b72a13b30443c88b7a80c7018c84e500580c64012804c0632011408e0319022a0d7018c8354ff380c63fca7ecc0631fb1412603190488ac7018c2b1400380c6000a765c0631d95331e0318cc69d67018c7594e6980c639a21acc06306b13fde0318ff69cc3018c7304e3980c638e235cc0630d7133560318cd48963018c2584e2180c63882709c0631c2537860318de09cd7018c7354dd980c6376253ac06314e9364e0318d928db7018c36d4d5b80c6356a6acc0631ab134d60318d34802b018c00a401380c6004a00bc063002d330e0318cc29043018c4104e6780c6399a4c7c063131d250603189409c9b018c7264c7180c631c2636c06318d9319e0318c6698af018c62b4a8580c62a12628c06318a12afe0318abe9513018c5444a6980c629a255bc063156d0136031804c9967018c659407180c601c2559c06315652abe0318aae9557018c5554955883a105c0d58954a3431e7c42885270ef5467e38487830e69467603186a90d4a01c232ac5db0caa18528cdc8ad0bbe17841b48201007d43c638590f0a3330b0410b5197879a3ce28cac0631d66237c8c9c2c306d53eae03180171f55395603186e10dc639528c8c8f721920e428c7c5950b2e185a8c6c063041a41943a885952045462e615846b17a144863698d8111ea0bac24f9121034a19048c4c53b0e054176031905ca30f0b14161836c9d8b039c1ea8ec4a30b18ec321865f02393eb603180171f594416031838d0ef244143bb51838b66178c34889950d12271e0c0911c895b) (ReplayFast.packedGroup 6 0x45ca962c2eb1e1a45d2396c8dd0e593b6620788ae8e5b1cb43d78ed8a087410c8854ed984ea1cb43a48ed9262a4c4497992ef164a4b1494b5325a5de4a5e5929296a5e71214979531581220b8c16e92dd1ca2439c3478089080a05842849314a647004c2d890e78bd6439a979d311092e4bcc3708e5514be243488552f3892e4c44592930925e6297c885890d1f553b6646e8ed89bdb0cb46f64cc7864e0efc6638364a64340d4038531f98462eac60d8e3316f54b7e5e18c2517d230ac5be8b95183a2fe45d6831525bd4c765c78b8116fe2e345c28b6325c22e2a98dc7ab24f53b6639687af1db249ec3d5872c9f233e445ca5297a6121a2276cc72d04ea4c443a092971db13bde5ce8ef716d94c668f0836aa52f17ac98486cd252d4c5e5df8b91062a0ff298ac2c700e13b663668ed8a623023c72892b4a61b0c5421183fca5eb024424f4ed9915e1a2c34480c326111cb613a872d0bba4b4c76c925102ce10140b088e526121a249868481090a4bd4586c66516194bd636592f524414c3639685dd1db209d4928816726121a2420288e5081e4b4c9869311094e02242749276a62720dc47853118bba4c3e3668688a61b124424a86cb2442442c985c90314bd4c2672884e701154c1e1938368a60b308c5d58b9317ee306c5af8837162a33cc4785303975a0e6c5ca452b8c7a350473281190a56010a980cbcb1206304a97ece510d114be605e811ea51b23fc94652f7984620dc60d52b7971e243c5c14ed98e5a49440d592ad0bba4aaa396c8dd0e5930e610a82c68e5b30e495b8d7b256a09d476c92f725f24bf439684a71c6e0fbc27b877f0a2a01bc3d187bb04263afc938928b0d96240497fc013003d1cb676c92f725fa35ec95a872d1c6f1b2c00b472d8f461cb471b85eb25f54bf66bd8b250d1217a497dca4d218e292297cc275256e30e43da92f79db235ec95a92c7a58e1b2c910801325eb442c47f8faaa58f35ec5928689258b17a4849ca4d2126292276ccd7b256a13dc3bf8495090a4bcc7b38a5f002e004c8858a47146a1fa476c8a13199e24347d587b50f461eec00f8fad15fa4aee1118c6098734adc6bd827505d6120424b82dd09224b74347840511ce4aea61acc3517520e545e94c35986a30e295dc54509ee1dfc95d916f0f461eec96352bb8f6a1e7c3dc92baa56f09d496292b6a5b70c9c4e452b79af64ad495b84a9094a4b6c58292f124fd4b6e2a28d7b0d1e22b42f485eb007e01042a492db07194ade6bd92f3160a4ada979c6e10d124bc62f485eb01152c1600b8013160a1452977c6cb002e004c976d2212126442a975c4bf0e094b1646e92c4a5d34ba446688cb17754ba65e188cf18494b5e6098c251856372c61752c5811a35ec13a92dd0d1e4ab42a4868905d6151427b877f25ae3bbc36692c5090e49ec3d187bb25a21c1436484bf038e05a400d80c30a2a01bc2f69131178230446118be718522eac5bd8bf717260c6c973c5d10c4144c648092a922614ab605b92aca58b35ec96e86890d9a13dc3bf916f0f464b12971d2a525c64b964878bc4a5c74a942e8890f178d3bbe7778bc1119e308a970c31b25bf174458052dd8bd217ac04452db89861c12962c7bb258a4b427facc1118463fd4614527ba4f648969128c2f25b3240461352d785d60b742a28894a5973b7c61852818b1e225278ec06d00de117a13ad28104ea4b4c00a92cb1e3a4a0413a92d3002a125c928840511ca120496b92c38f6a45e6948917918614a469619290a5af3c7413a9251080a239494092d3002a125c240916e9e3b4a0413a92d31e3a005296ad2d5244b23fc91252d59862241461452d3836606ac6bc52d1a57a121c93852cf838e01c2959cec325663042966c2dd05d6225278ecf1d25971cac95c4f1d811a09d42ee801924a24ab49554275a5023c7413a87210e922764964801502ca06cc3468e5105421f6c3cc87ab10dd4b2619a82e724f30a6c0f449d9892e126400a42759e3a0cd4940801d09ee1dfc28a8d7b00da01bc2c790790a92153437d81b3002a0dc414d8481092e124493c82750f761ed496388c125822762963d271258b4b0c8bcd17918514b0e4809284a567308c3f28c2884eb06cc00a8491092e120414d8371066a00648b788c101ea4b040f4821904ea4acc092814b20b54ace2f192b2a58322a4959c8e5080a1a3a93cc29b066a1e8c39387a703d20864460916ea4e32df46188c1d184a30ac5d68edf0446284c6678c609fa74a0c93c4f1d803a006478e88a90e8214546bd806d1fa61a2278ed2810a8a152478e87492566394495c927100294afe76888cd17814ae617582e30fb54ace95992b9036600541b882e303d222b4347817b0e094ae6346815f002a0dc417181e9115a1a2278ed2810a8a14e42a4801d09ee14546bd92b500da4acc0378019002a05a4175868d0fb24ae434785e31df23c743dd82191a02056425052bd98624a465eb890f18553c7646e8dbd05ba0bac0f584650efe4a448b78895090e3c72948ced124f34a446184f1d8f7a49e41008f1d1822304c47f8c0e9e3b1afc39c8a13095e4af44788f1d00c2252c95285d1120a2fd295ecc31244a30ba931d26317d14aee44a87bca57300640b492b78d9a1a32959d2b3256b06cc0d5868ca567006400a837102d20b8c34788ad03d14ac624e849b0029))) (q (ReplayFast.packedGroup 6 0x176482b4fa99b7a23fc5e08c1115722bfc59f8c1b18462dec5fb8b5f106e0eec32588b514a2295c5278a591b2a3244257821f2022363c39c8a1911e2146428d825108ea376c7d48138a59730bc5fc92cb16fa321452b916f0e0a07245b083bb0c9622d29a2c8531c8d4d0e5e084711755405e7ef927295e3053c578901702954d065e08c2d17562fdc5af831b08e23c0c52d8c829db723fc6078edb18414cfe6178bad25962d8464283a707f14cf68b7933b84ea3a8a99cc1f717254cde46e92b98d4e329a7f3c8571c8f0bfc44a4c43802605a24c0c6cd1fbe1bea208c6892556023c72843f387e620c44178c1487e7305c41b8c1e84eb0fcc95c84110bd2391c27484e509ce260413a85930a8a1ed43d18c43265a219c7f391790902005c99ac6cb0b754ae64c092b91fbb1d043a48fdca57309d47efc5930d3a145277ac3291fbd3b6617182dd058d310e2f493351db1104627484e70bd21f7c95c8c4308221a440d98ef4930309d41f9906b07e6260493d848525a14cd624b86e1002d4cce14c87de930326041f9827520d73f9c534498187e6260427384e90bd241ac76cced90d2103ee07d8e32a58b3c0c96c88ff17ce4b145fb52d997d22fe4962d2751bbd41ae1f9898109ce13942a2906b03661b2c96c8016a0d7125c24c80170dc221542dd498184ea1a744c04e478366391a7fac8af066e0cd467a4fdf866a08527eac6dd1faa32cc47a4fd58dba4a825a2c3291689260613a8ca70f5626049624d1d835e39924c0c275194e1eac3d985450e9215241f9877f1302164c34984f70d9a1a8424a84851a3a12b45f38bf7185a191c7898dde9a3b121424a832920ba41ac1b583ed027e1c0a646ca69089637824c0c6dd26650fce1f987410e923f7413a898107e626ce3d592c4930332341f987410e9209d44d98fdd130126ce33c88f30fb1260664683f30e921d0413a85930d2613dc3bf933313661a8c34e86a100e215242a287b30f5626042f5867d0fbe0a5c582498180e24ae499a8fd51fbe4ae44c08d1d115d3f5695c849d1faa26044578ff506664834532864714954cd67148fdf093e45648f0912906ca0db419680f09a3b0ce47158d1d002526ce2f489b29fab127424588af1fea0cc41998fd5241a3eb47d58a65076e377a4d9c01b0ae226ca999c5490a724a82998cb7d172a3f6c5b0532f920e24145e8532d8d4601c2646cc8d04ea0fcc3a487411fba1eac36692c4a6572f9c2e88bf6a6530cac1968cf4a64f0dac1b283c301e14c8e47f8bf9172a2df45f483b11bbd4c560c5818d06d5423e047908ea5d70f049834c8d84ea1a7464652d3a3c2497a646c3f30e921d0413a877f0a923f7429c85450f321ecc3d58c8d258b1a8493d529f864e4a7a93ac64d0c8e2d4a646c6a11919377e4d28dde991b3f7495086a325d64b4c64685eb01e2456493a4c8d9c8e4ab43488c8d1ca112b625692c4a5d74a8434992d308ca1c0c93a84c3039212fc1b692eb25c62f9c5fb8bab25e72e4c4db8b5ea5c7242c5f18b5b254a24b45c752759dde49d497184ad177e30845bc8c191752309c18d8b00a5d72f945fa8ba9172226dc5ae52d389164b467db8c2d258b309c4878bd29f6f12b45ea891118513bd62dc801687e70fcc13a8fb70cf24b140d9869d0b26329c875801d1dea005a7dbc2750d3a3eda4c0c297002a1cac4c043f384ea1a741f95291a3c20d9a847c09109513fd6198833301150d261a489b29c8f023c0d58e510d2138de17588f487e709d435083f2894b174472343f384ea329c2a28d7b09ee129484781b31c6e1afc77784650efe4b643da87bb0f464b446de929118523fd41f98c1aa52336f49598eef2522240424386c9177a30349528ba70636415a847c2751f6f35ec7db8ca69fbf06943814fb78bd2006c4d9c40d0d211cb638184c31179129600d840d0bd21b34348440d830206ac0b442758e5a12944d9874104ea3edc225844d080601c42c487de84eb09d44d987410e923f7498d427593661d04252872d04ea23cc97987db0d02103403e4275894a1264242872d13661d0495c874904ea0504592808b149a3f743d584ad1f552d1682e836a936712944d985dd168a2394225844d080a3f7c0384b45a5d626cc96984a524e62d1499182750a062924526908f25dd4bae3669272968b26cc2ee84a50e5a09d424092eb0a9215145a2861301c6416a944d28918554b062a286fa9367129439682751af64ad487389b325d64bcc47985b9002e4c5496087df0806239298ac08b25de4c463da87a310dd4bce3ec87dd1152104434752eb85d6310c04449b38d121a3445484110fbd129639684a50e824ae413a89b303663bd400b80130f5e1eac00f92eb11ba442a975c1b30026242c7d549b38e5a12943a092b904ea05043d787ab25d626cc46e8b04936717ac4d98012a5d706ac04385eb0d152c165268a8f1495129646e82750e5a2c1496992ab25d609d43968b0525a64bcc25484a520824bba979c2750e5a2c1496986cd2557177434592ad25554bae13a872d160a4b4c2ee82eb05c60b749628c430ad602242a48545168a184c95680e501c635e403886cd25e61eec10a82c725d6416a979c8dd25b30b74175889524f545d661792d918592c166bd92b5258a2c1497886891dea16e4875806f22e92c166bd8b05002e1a3c28a88a900de) (q (ReplayFast.packedGroup 6 0xaba341c8dd267617ac8c585dd13021e8c3da92fb10ce14e46bd8545115a03bc13a92a9266a431c14d841f0d0649ca8c5c7af13012c1660b89011839260646e80ef160a49fc4c085dd0a2a01bc46087b9043215246bd854523164aa48d551afa6722dea8d5c8ad11524dcc93c518b8bba17ac0448087258d26062a48545130132be8c58ba6960b1524077850f235e1eac2f58b05115a03bc13a92c10d961b3c3418caf0029424e14a807092530a8420f48c181de09d419489291182164c307919d20ba3a267448b44918324a48498665203a039407682751d4603bc46083290a1a1ed482e807123564bea984c741115d424e2a49092a263144c5a2509384ea03bc49488c120ed29e65258a79003d41de2ee861301da0ca42a2850d2246417403884171bfa0a64148829502ca4c927efc6cd25dd24a607782751252164c653905d0f5e1eac6fe81670d4241da494c54901de09d47ef85450a7224a43da87a321ce23041948ea325524bec83c8867266a431c14d8417087a45e2494d13121261454037806d01de23042a282751fbe439c1949309224645bc21e8417125202241524929865210f420b90e703b624a2984c0ef04ea1e7c46090d324f549e600a92791df60b6c44a5093a262145403780ef1182151413a93090f72448c84983290426076c20b843d22dd424e07782751fbe230487391310a2a4c242a29123212601b4194933720e210f40e49273082e03c4365836d099a22541728870a66f448c8b75093a0f2424a984c0ef11821514891927aa5530594367868ca26303bc13a874922621ea475f88c125514bce96e82a4a5533a8c8bc52999d4649ea93cd279002944c63d5913092530ca421e9051125144c607788c104ea3f7c873907690df1f649ab886ea2471b3437d50778e920ca4287905d168a105c6fe816110d203c414a90511f6e292a7efc3290b1235ec82e8749082e37f45a2816710d20a6414a930881df4e2499b80ee85474dac08f40ef85461e8c07743e9a5522e3a149c243071103be15187b5054641dc332901d27123f7c2ee933b04ea13dc3bf85450f761434979938f253241041f492730e0a1afc36581c70392431c03880ef05ee0064124873d257e44c4893829305da20ac8979123183630445bd8bab26861c240fb839711e237a453651239202448c6068c1716ee2fcc5d38b5b0e1207dc1cb8471190637a44d8473d98262f0c6188c2b16fa2e5439e8baca60b405c54f52f3a0ee0a8c3328d01271d41de9cb82a327121e8c3dd87b50a9235ec2a28ca7267613dc3bf9399253249cc38286cb039234649c988bd072641dc5f38bab26864bcc5fb5077a24e29f4480912317c62fcc5ad842920ed44c6433913126864c129ccc2a30f6a4e3a9cbc2a30f6a4cec8bc93958a9234029c9cc13178630c460e8c2b175a1c243f98ed106364de47bf9056a7232d8c6c68b7ea71f4cec8bc538d977a4e2e4878baea7131ebc15153878ce634029c2d12317011cf63f9873ca70730245b98bcd15ca2e2a594c1f716522b92983c327078a4c1c45781df15d94e065b58bc5170a1fcc853537b86d60d941ee80f09c5722b43478fc31c550a8e9bd86a105454dfe45693289cbb088c72e537d821e3992971d2e326a14dee46e82a2a6f3178c3648688a47748ec4574f3581fe3cd29bbc8b514ae32449bac8ff263d3e4e5df8c2116f230645f28ba917ea0c6c71987110ba23e4a9b9c6cb0df54dc633390aea6df3594732838ea533178c3649298a6db02f401f4f7d9efa2f0a9b5c1b103521a327bfcf7f17d1493692687da85470a8c3d5927ea6d31b3c34681a10e010c362b7830ca6cf0a4c9b2c2f7058d4d8e01f8041001d4d865ca83ad17ad49fe99d927aa4eb15bc93f43e98d9e0fa21ffc3ff17ea2f943248b5c87ff49d45ec864b16a10a3e1ff83fd05a60a3a728c6cd1ca14d7e42488fa9d3705fc74d535d8636392a9adc8ad1df64b72955c31b1751405e05a803e85474cdc15143f581ae00ba151c3f5054622a42ee85eb194e14542a28d7b00da01bc2a487d90fbe45cc95586cf202d4d661e98368a55705a414e85b90d190a8e15192ab24f54d5e3ec82e50fbd4d561cd83b316954aae7ef86cd0d121a2c2a485451af61bf40d092aaa18f004c8858015218e4882897d12f17254d4e5d38b8f07360d329a8cbf717ce2e4c50f8b5ea69f0e4c26b43f585460fd42ee8ca70a2a15146bd806d0a9217ac80b934d8d9a49ea728c8fd1ca21a221fac2a307ea49ea99ec20906c94c3e4808ba6a5db24045e844118ba2415a1facfdf07ea1b342084e518b6639421facca71af64c3a151c3f505464ae404252cf975e11ac5cb42a39fbe4cf41518549234f070483842a3a6760fd4151884d234e212c00a92ec85470fd42a28549267a0a8c2869071206a4b3a9a5c63f016a33d2723c72b053a1f6a151c5151af601bc3ec87dd0e56391c15153498e560a5c3ef53478d1206b4347512780c2449a965c38b071200fc11e8e64a02f1a340b481a10df93ea62388b9a835b06b495643f5a66e4cec3bf90170a9215143cf87b907e903ee6078c2116f230b45d48c1901f63b721facdbd0d923f7c35f92e909ee4b2c8b78705036e07247d48ab515f62cec5df8c0f18422de46168c1917ea4a343f488371426393c2578ccf196a146428d88f10e2a1f1c23983f5122e) (ReplayFast.packedGroup 6 0x164c4d980a50f761ed428a85e90a8a43ac6bd8539010209d434886a302ca01c499988670b76005c8bc90d50a11029634189b30066164c28a85e9003615242a28d7b01021a4435180fb04ea00cc2c98683136614542f48081014a360435180711af61a442a4854521d61a4c27b877f02ca4ccc6de84a50f7a4acc96891b100b245641808a0709a20ffc1c983d3191a303c6168c2117522fd45c888c706261042646c9a525c51296646801710ae23ea052c0330b261a0c4d985150bd202043518d7b0d22006c2a48545014a03ee0b481a10e05029693d80a50066164c34189b321d635ec04086a300e24ccc2a485450d2609d427b877f0f7245bc8d89159060a0ffc268839307d212941df92c501f512966de8ddf17ca2de46078bf5172207dc2524ddfa646377a052c0330b261a0c4d990eb1af6145404085490a8a14e405286410bd21a44827915922dd3b9e7738f7c9fbb1a8c37b903700e13aa65b68bef17e22e7411192a69367020413a88f90f5e26cc0194e518df213526efcbe71bbe2fda712c903179d323642a88fa9497010c01f864090df085417cc30523620b1a040c0810f4609d475180330b26020434187b504ea21bc87585150f760be2437cfdd01010be600e86790d421bac35186cb0dde2c348bc807110de219c17c473d983a2df46128bd7175a2f0c95d867799263972273d1b108350be617b8d1909aa092415b82ec810300cc350808081df0c9c9934081a69a1b2436680330b261a8c03886ef01de2c34367868309ce13a400e801b0cee1a4c13a84f70efe0be439e87b9010245bc52584d723c210841c98e2507920ffc72883e8810300cc07786a30d9e020239ec50501dd1a0e34e803289cf03bc27480330cf24d5c58643e9a5b230ba077c03301de0fa464692b887d3164c34e85150f564d321b9c335052a107a019c0330bd2139c46e868904ea3a8c1b98ea90066139c27480570d06140c27b877f0d9214142a487bb22f24e5468c8eef0e7a0fa489390d29dc30f5c1b24b0d8d961b3c00b45098a12007410a85010b110dce01984e70bd21a3c0b08fc31d5213a402b868304ea3a8c36586c9002e45e41b983e105f6135c378916886e745e4586850909d213dc3bf8ee11efe0dca8d5c1c916c13b868bc90d5161a3b828c5cbe317e62e9c5978b5a9dc345e47e98ee0a1ab0ca421e83d70e913b8628492b309d213dc3bf88af06223b84869c9011fbf308c5f38b7b17ee30449738b929dc3307c952926718190dce6188edf190a304c612870b1fa60dcc49f4749882e0b6426845098e9214242c4d1b10b1201c2586c01b16193b6e17f84d49d531ed43414e8786262b22341c03309ce17a434186889ca338b45df8c2d181e2de45c891c91db538b647f88b517822e4c60891af1d511a0e01984e70bd2006c3418e2d0d1e3f0c54388e69c5b4d34341803309ce17a400d82750d1e3f0c7708a870d9a05ec525916e94f30efc1b64a4b8d96135417f80168d0723743414a458e8230bc460cc2712122f4a3a0d32f242d1a0e01984e70bd21a3c0b08fc301032304366801d0a024d34977916f05fe020413a807123621d043dc868291831b3400e87490a1201c43a0d16f25de46c42c446858b121a0e77a84168b130a449b2430d975211ac5e942af83ee2de211ec3a1074a2da2040c29105ca4a0403840578bd23f0c1869357002d00ce93982751d4603bc019805711ba02047a58fc321ce0fbc460827509ee1dfc7e98683066a4a1c157917910ce1b2c36480150536105c8d89309256636f42c485490a1a496426582ed047a4a2c9388a7d120230349528ba70626415a2c4c2fb21a50abe3da8056810309d4751827501de38b402b87b501020abc2c446838f6a4bea040c27501de38b40408589a1ce4bea040c27501de38b402b80330b6229e43d18081115d0abe3428419066e4bea02bc03301de09d402b85890e820abc8ee8683087e4b423a0c8e72531162602b803301de09d4525858923ba1a0c21f935f22dd162613a80ef0066015c5258e2d0e821624873868f1f86022420587dd11ba212497745898b1235ec76591b10d9a45ba3a0c27501de00cc02b8a4b0e8223743668a4522de16248d84a4b880e239c7288b251496293447f935f149139462038e5121ce3f0c0448fde9ca3101c342841908360cdc14f87d5010e23dc9774e2da0f21a144944a7991561a147164407866a3a1a040c337080e02240404a458d1e102c3ef4929866a24a2520c72b25f5015e46e80ef006649cc7a5868f02c23f0c02b8a4114f2291419a8e5107de230413a916f0d961b2400a829b082e10fc03887b922de006427b877f0a9241c428684c903924b2c1ff928b267e4a3447f8a1318422de460c8ba9199e38ca869c23105d939463a08e5114893ac62d585b91129394607780331c1129e601982751ca1291601980ef252e3d2c8738fc301121b3446e92ee948303bc13a8a411d6243543cf8a45066a0a8400a8165083d29165208a450e4600cc0778a79066e22ba341c03301de1a0c8ee4a4584ea434a520c79f00ad274619a928680af00cc13a8e5100ad260611f80148d07112c47242af8d9a015e46e927a806703bc1f788c104ea13dc45488ad0bba17ac4c087a3231635ec3da87bb0d0641e49ab8a45008200fc51a803313a2022c0438a41003e28441c88f6700ae)))) (q (q (ReplayFast.packedGroup 6 0x230447f877f22de306c6088be70d921b2c367870917ee442c32385d105fe0fd47e98c2325ee389c3dc85cd0a2e14645bd8f0d18ea108462d92671fba2e4c1d88e2c9fbb0efc8f084d70de2072402693270aa9316e2e88647167e2bfc55c91b1087a15e45c983b1116a29446ca8d3d198a271482a802f9c2e316c0174f0d91fe121c240926698eb1dfc26a84d10de207241c9804d116a4dac2aa43f5a2de001c36588ff0d9e442c17f8be70d922fdc32388c10cf24cd4426914705fe45ac47f877f0f7241c45bd867116be4d041dd848709aa10848f08e2c800f001c5448007265a19e4460890717962f14042917117062a5458d8adb0efe1ee42e68f1516d21bec32286570ce222d45e38b4f14a2035c6ca8d3d198a375c017400791fe0fd4003486f8b9600cc2cc8895259a159443843f591fe45bc33c933507e9001e61187b911fe001c5e092bf1182304460d870917ce2cfc55c916f0cf21dfc5bd854f18ea0724322865716be2fdc1dd85d1116a294452b8a4f138a324410f83210646088450a8d3b1e7d0fd62a7935f0382212c426910a800f1ee41f788ff1182304460d870917ce2cfc57f916f0cf21dfc5bd85cd0a9e1bec0e481c70382191432b8b5f17ee0eec2e888b514a2295c5278c91043e08844208d3b1892001c99a886f2675001e60d8709108228ac6628d3d1b2a174459f8aff15723f4c61192f7138a24dc7198dd70e2a0fd4003486f80de2dec608870912820a64723936510dd19e63508fdd0cf2230447f877f22de2f9c36486a30d961b3c34f85490dde0c145fb910b0c8e1ee48b58f0d24ce121c26a84d7084247841c98e2c9e1b25044268f0ca2d746c424084d49fbb1a847ee4f479b2a33147a389c49fbb1ee49358693118223fc3bf916f183630445f3869f0a920c143848fdd1846499c63a86570ce21bdc5fb8b5f0ba224b45c991e112493f7634f85cd0f721a4c47f877f26be212c426910b0382273c3818b5f0c8a195c9a08bf7091217447ee892d23c245aa9d3c01901e14dde1e9820904ed49ae35087b9118223fc9358dbd0efe2dec8b78c1117ce308c34f91b118ea19143388fdd16be11fc1dd937698eb173460d87b916f61dfc8ac804d16be0eec32688b514a2295c6ca8c911b4631d450a526b91821a843dc916f0b9a4cd435185492642250414c884b109a0be48858ef502ca120c0e0926b03694d8e2ee86109b2f0f1c59e8d9726c54e965d98315170d2cf61988b3ca67346c499c53a3868a18229cfc303273d4e8618383d323c2134299ac5cb26694e7e1e9844f09a14e3e402938ea73b03c41b6539b888a082419483649c8f1cac2848015109a391a9ccc3df272f072426c53958e5215c456a5393830a1c026fec56b20f1031e19b8dfd018e004a341c7290ae2142434180faa71f1114181829904120b1a977ceb311c1347e5c8842921bd1b7e0b383371bfa347c20f86df053e004a69ac72b066a34d2756c5cd0d92195c9778ead0e0621340e089b298b70c6462d5389a0f2101c2b591b0a6eb0cdc6fe48419082146c3b053738902120c4d94ead9096170c2928eaca3bf46748ef536b9936368a7d6c0131f594c864a09320a673106420b816126714cd6401803326694b2e1df83270a4a148490e8d9725954d963bf91e126be20ac441884b109a36348858bab03822492110c221108628622c2c5850e694d7e2e6933b267f201481a533b80e2071c6ef5339853201c299bc7e30e6d4cd6401856b0d3e166201dc03b00721d9a83bc56b0b3110462ee86630821368e3bf84f71b460292637c5dd0cc61a7483b8610856b0ad4637532f89f61fdc39a532d8d4246fa2cfc59f21b5001e4ea8991000d4c9e2ca80a4a64b07244e753238886239a98dc5cd2613195c37d432586262712003c325000e15843e287c90fda419a4eec9dd09f94c1634e8f8ea5df173432b86c9206a152437d52e783ee43c2971cb711b1a2e8296cc60306a54b1e18c8f3ea58b305c49b8c1ea49f48741c551ed80de47b21dcc3b707722d1a460d31b118230bc9278dc318554b0607289ca91834c6c5428dc30e822302278c08f0d9e13c26e1c8111b854ae6085803ea5330c9c3a983690e3e1c84982528d8e261d8261dc5dd18754a1e321853f0c793e2e8ac8b60833b17740768f8a832b06740ca5281837204e293fcbab268631fa93cc429062a0fea938c3b107762d22166c221059906560ca8136a4cf2dec5e08c1b26ea2eac9a18a27074a088c4dc8f0ea4531b0c4784973977e2de46108c191dde2ea418d8e33044611c451389b906f60e0c1c983a301ee2d740e48973029a196c7c94db788ca36da90bcb67074a2e5a8eec747014947268d890d2a1ef10fc15c8416a1a70cbc914430d861a30ba64ec6e1193940de42a88948927124c248801486ab088c719831319260d527d5c33721ed3e2e8ce86169db717a4345868902c2159c0384dfd82ce2c9483485489bbf15242a7c7010a9e1bfa646c3d523c926ce0098faa8d0721347c545498d3e4cb229cc65b22b114262b7884b0fb112962408eda88231a7430842759bfa107417182a48103306450a8c20806702943d1808104ea23e401940fb8bd2005c0b28690806700cc35080a50f3e49ea052c0330d4209d475180a50d0600cc2c989b30a2a17a400d85490a8a35ec04086910d4603ea052c6830066) (q (ReplayFast.packedGroup 6 0x363c6d1932f0e6e236421c817102ea43cc5fc925b0cae2d8402681390aaa094428b8d5085f32c9429f8141236229244018dfc83ff10fc40282990d063eac17c8a23149207fc77a841c94f319143268f8a910f45bc4438a78950313e42fb89c506460c8462f4a7999da45ba511c67f02ce4d24524453f964a050452482a1066a101c20e81ab02c225047234081866a1072003c8c1000e306460780810a7e2a2435f8bd30d424cb45c8886f177e2334234808522e220dc4788a6f134e2b943dc8b788a7f14fc04088878d422374441c8872726319a437c6a11fb114fe676808085c706cc7ab422f8626232c38481f7072e38cc7a38a20814b0b8c20c40819182001c607916f185a020405286cf0d9626cc3648bf50d7e10844628c190e121dfc3dc85cd16f221bc61087e911062efc511853f03922d741178a7921be2e4253cd1e10a1a1042117cb5d106e1fa45fa88c50e122cec57d8ab517ca0ffc2e8822f1c4e28b45338a6f0a361f1c46c88f1050e40a229fcc190d961b3c4d985cd0f722de44378c2111062efc17f86c908421dfc83886630a7e3e4c24384d71fba0e4c8468b9094471084349869d0d3e23645f291e114c217445c88973862a252a441c83705fe1c243bf843f236210f49b98549172226bc5098ccf196a24dc3e287c70436157c14182ed10f600cc2cc486f8f722de42e686cf0d9626cc17f8421266a213426191b123c24c8444a8bbf17221a8c3f1831520e22b2433883af16b90296040800722de23040528c0e8b77157c34640a5884230b44628c190e122cec55a877f0f724c145bc8be5014a30843f488370b762efc53c8bf51f2621bc0e481c70382132425f8b5d07fe08bc5168a67196e23642af86930d1a38ac97c838a845f17443848a17045e288c4a68ed71a2634ec49b832309f2376a437d30517ca1ee45bc84210a9e377c4e78693089e2d745c883af062a27c22ddc421087e10f46ef8b91039207dc4d78b5d143a035c1d78d26814b4c145f29335236247849af8bbf172221ec425884d062a3ab44d98bf5038217442a789cf12961a4c5ae89ef20d902068b788c1000e303c04080a50d9e1b2c4d982ff0d922fd434e8c2d18321dfc3dc85cd0cc62de438281c9009a2d742618c210fd216ec5df8d1f12e60efc24384d08b77306441b8c2d0fd22d745bc88c50e121dfc62d8c6f09a22e441f589af065e284c20b8cb52285130e17f884d228d02969828081800e30b4462916f1182303c60c877f150230843f4883701021b2436586cf13661ee42e682ff16f202945df8f93090e13441c983bf1c5902965f286c917ea174436586bf18321c243bf937309aa07240e383ff1c4e145c01784f7014a415c2ca831121ee01c2040c8c1000e303c6168a8118421fa4462916f18321dfc3dc8b7909862efc53c8f930102153c0e48b5d1a3e001c8b785cd118230b45408c0f09862efc3bf87b914f223147c980810a9e071c0e086fb0a7e16ec1df886f09a116ee44182ff060a26cc03885650b7521be2e688c1000e45bc6168a81181e130c5df877f0f7229e44628f9301021bec29f854f0382071c0e484c5090e26cc86c807110de159480850d9877e0c9c0378367253e03c4744c0b5040a2a7a6e9c6891ba61a32040cbf50f722de46078c210fd230643498549060a3a2437b81c9038201345ae83ff1a3e0c142e68be50efe0efc2688487136602042aa80a51af6404643d85ba81030c1428b85b70102225451091871a7a03246e04e8989b224941c98e2d972210a48464a79977e2de42e68c2d18421fa460c86570e0645640e0804d16ba347c32b897325964a82261c7b916f2173460c8c21106e30b43f48be5118a1c2459d8ab50efe130c2a78b250df607240e380f10c8a195c5ae8bf518b6174453c8b91135e284c667821f1296020411087151a764b1a53cc8370fd223143848329082e0a0c3e38a2d142e288c8788e3303d629e45d444c38f722de46168c210fd22f9460c877f0d261a8c34f8549060a130c5fa8e2d03922d7462d937501e23a245c8906d1e1b35144d74e8986523a2262dc46508fe2ea41d18c5a9c5b136426a89cf0726119423f8b5d1752316e719822301fe289c4dc83808987152435187b916f2173460c877f0cae1c0c8ac81c109862e444d78a13199e020428b92a089871ee4026832918b60ae487b82c31f56130c9ce4c5b806640d42aa8525196626cc14884169503001c5f28c2d118a45bc4608c0f18321c2499a8c5b0d921b2c3678bf51366174417f884d228e1ee426c84d522d62de41c98465090e2efc5d4831b1501316e0038be5185a23148b788c1181e3064384933526be21ec441884b109a3ab44d98bf50382174426c84d5139e0e4c232937309122d745df90d91751001e0038c5b19d31a9c638808511ba319c726817f24a2272a62dc00711fe23048b78c1118361c2434e8b3f15fe2ae43bf87b9260a17343318b7b0d7e1b243828bf703922d7c1dd864b116a29445278d952022368c28b802e87eb07dc1d8834b1e8e26a44d18a51190a252c8ae88b4800f0fd454480068cf333a4724402f8de207248dd4007800e1b241fa932d0d7e19e446089070efe2f2c5e28bcd15b62c6c54a8b83178e1c2432385d1010a45c446588370f72389c78a8b690a3222d45288d951a7a33144e290551bae00ba1fac0070d7e) (ReplayFast.packedGroup 6 0x32cc8c18e6484d74dbc087832704d543661e9820106d942361e992909cff4a9473f8ba698fb15ac63e5077891a123c88550338602133a814cbc117ce2fdc5d585d10636252a460c5dd0d3a2302808c06d0b2e374a7fccbe717ee41b45c94fe19d5a23da76bced718313f7642b848d11f53eae7c988f9093a26ca7c9c49b11f1142638e8508988706840bd8c429f171c443124f89834a127a77bcef716da0e945ce4f57919249e2791c31b0852439276bce5d17513ab624e849b193a26ca4b9c8cf12e539fe18d89c48c4b293c62a8a57192229441d282230636189273ac3b115e939365f3864717ed1ef600a801714691b7636e87bc959b1fb456643778ece0ddc4a54e478d42391a3dec5e30f7a4a1c64e88f910ae3472723c8f510f62372715cc9d1c5538b624d88f69c5723d447c88571a4f12748854d1f8dba06bc9434c5b8d9a1a8c511c1c70e01287e1ef84d691831a2c956861680af1ca42b88056833b01ac0ce47bd8dba23d2208c48f0dc623ea010c10d007d001e3bf88c1000e1ef41278a2311a20b445a18abd160630746178c130e121d043508c5b242a2d8468f8b9507662fe432588b514a229646ca8d3d198a363c6d1841117d2035c50f906d002213ec27c8021184a385c34d817702e6413409c8c5f240929e62108443069a0c545e1402191a21dfc53c87e3155e1cdc0b6802087e3034427142d1800e23041688c0d120a303a168ca231182001c3de8d271832309c4848bd30d42356c62d8d1f17ea1c2441886a112562e442b18c210fca232c5ae8b3b15f61dfc5f280d707fe17446d284fb1bfa2efc18a8c6f129a37e44fe8a21145a146c69d83f120fe32fc86d82d11f1137f635090d09a3f1b2468f4d278efe24143a08c1718b61a843848b5b12562e3c6938dfd0fc638ac6add0d11ab538ae60f88cb07e60ecc60b870915ee2cdc5f1864d116a294452b8a4f1b2a28ac648821f233e375c3e387c5258a285427c82d10abe16742b0937913d62fcc9528d3b124137f6350892b171e0ecc3bf803311ce1044210844317c62ef406b864d062a40ca693c6a112562e3c1d98a790d72203440786ad17c64cec5de80d70c9a1b244668315254a2aea4e5c6a70bba238446e84491d6616542c69347139529e6350803314f2489a68fc6a10bc6384a687c7090c0e27bc4fa894b190a0c6463ac70918e91ab655786ad1556238263acccd09c61cd2638cfbd24a131be4668f2298b70f7c02586a1039219c44ff854f1ff21b2c36790b324ae3992540c0e9203929e62e390769447001c93d4887a30e467232ac65f0caa221c2819328910f19549b89249210d08c6118923290df17a42f591ce8d070e6c6b7453f854207a20c1c183030a0d9a21cc6570bc61bec29d863a87f339fc99443e98d3e171c37d42cf9cea2f8a0ffcbf312022fda003c7b9000e230461781ff059e2df4609877f265a2e541d883f9116a29441f48a8917ad0fe6350864524c63f846388e4d11b90fa69968b95198a2b944378bc2859f1ee40038c3103fe23046178b7d07d23b445e1916f18263074384877f0d921b2c36785cd17f2488417f8439059e0fe4331869d0e0a07245b0864b116a29446ca8da308210fe65fc8c1d16062af45a18be924c63dfc01888b4859f0eec1d28b61175a0724243934e80631c245288a57149e29646ca8a63138a324410f8fb3265e467c19182cf09f22364216803087d345bc0038b7d118230c40ff8c13185e30743bf86c90d961b3c2e68bf924420bfc240843907d2198c34e8c6f20e22e540e483b1135e2d84642864b07f10fa65be8c13183a1dfc93183e9172a0ec468789ae88730bfc3f18ee5109a22521f4d26317d21b2c36792210902304c60e87090efe0ca421e874918ea49841df851714ae32446ff41ff910e2a240ff425191ce13640e18c6683ff4c14128800703fe2f0c6188ed1110e23043dc83e887eb01c4104929e87d32fa46098c1d0e1230bc5818abd16861dfc5be854f0b9a072437d8a7916c2195c1dd8bf91efe22d45288a57149e29646ca8d3d138a324410f932f1f660c8416783e921f213e406a82f91b610b3e38489c506420c8c6ca932f0d2e36c44f18a8118be3b741674251800e2fa40ff8bc318623b444608c13183a1c24617877f04a22e54214831507ea1ee45be42f99466491c62f42518f72221c2a483050d3e4784349800717d207fc5e18c311da223046098c1d0e1230bc3bf8b7d0b9a29e412881c903821bdc5b0804d077622d45288a571b2a34f46488da30aaa145c6ff8761077e4b2c4158bf9112a43e4064918684a32fa4381892509b2195c5d692611efe45420ffd305000e30c4460888703fe0be47728be90a7e001c61888c1110e07fc17c8ee525062c941f7843d0f72001c5f488871182304c60e8709185e1dfc5be854f0b9a06dc0e481c70df629e45b080f10cae0eec5fc8f7f116a294452c8d95225a363c39b8fb303d609441b68603077e00345d641ff800e30c444388c10d3e152434e81ff17d23b9421c853f972a1ee46098c2f183a1dfc5be85cd135e0ec453c8d0e8873001c61888c1110e1a7c2a481ff1dca4a0c34e8be9060a0aa48d8869307de1ee444388c1000e304c6178b7d0b9a29e41288393077646ac26c42518b9a2df419d84ab183a1c2455e8b430efe22d45288a5714b2365469e8a631922))) (q (q (ReplayFast.packedGroup 6 0x4a48ee906f00610676094819d00620f6c701419d833a04a401886dd05463bdc8a985dd0efe3b4c83784f700661434281854d0fc620a416282c315e237b45358a351422290c5018a550e121cd41d180ff0636088c74e8a12854704a401886dd0546454a22fc3f3105a3092151c6dd0bba0a8c019850d0a0620a416282c31bda3b4c97d42a38dba00c433485dd0c2a039476992fb1d9e0d5c45e419d8252177401883c5064e331c8ee87b1033a1cfc8f6919d00e2194c96086110cda1d0c22f8365040e2a7c01f856705451d0e2ee8327078a47b48ce86110cda4b04329819d00e21d0c10387530b1a325a3a1c327078a2a7c829811e8e7f1d0c39f9298998f00c409486dd198d414e193808d0912091c8294cc7998e454e40f911b806641be2ee869d0cca1842663c5dd0f76331a810c01525fd38c64808bbd183e1c447c5412980621ebc094486f865638c2094c86f02523bde2f1803119971974943911b0c752a5680b8aec825321bc36e8031025245e2437c0310efe21bc5e08c110e12408447a882b0f7619bc5bd8d0102b22f545d586778cee3632437c6dd152a207c0198ef7069300c475188f521ca443c6598a8f0b5a16cc83783db199622f41a4915d23c2316c0388dd306021bdc26c4349864e21bc45783490d1141be8eb866f23753bde01887bb0dba3ea454a8dbd1dde00c483790bf1dee4af2837cd7700612a5636e8a95181a41bc780cf0120ef243c5e5506f8dba30346efc90118252a5601887bb0dba00c43bf866f20423a8c680815911ea20ac430849f032206946ef82a9271a1c244648f8b0fe64b944878a9516362b6c5e380b31731408601886dd1fc342fc8bc4fa99c8e2f0a77bc9011ded3e4e47c88f510be41da7c5cb77174e39fc8374f0191f223d4246848f10be1ef600987bc9def2ddc5d38e7f17a226c472e4e4792022ef2578c0eb07ba19b45784e2b93462b92709c97512d535b60ec8040998f0f147698327260e22bc54f8729202d325e7958cc70d4a1a341518169035635b2621cc1d1836240c5e64bb397ce2f144818be8974b240c5e54b9797622f845cd8bdd16d62e143f48f2296cf006c08e4b4d9f522ec254ed28f18252a465f0883717d12a3e047806d0d3e15946e946dd8f6a00c6003803118861b72546c80711b9280642f923290670aec16084d48dbb001c36e92d10062444c50092331d4502ce18d87090ba224fc4539057192213ec27c87610ec620cc28d8227192e02cc6244a01800e00c436e911325a2206c75149a58c8e2f8a40dc48d091e41dc00a8013002e2a3a36ec03104ca001a355c90d178d189632389a521f101762ee86a71c2500c6018800700ba460a11ec81b0d56237202ec0071c8e00c6460800700ba3e2c7158fe10dba3bbc3bf87ab1b7a00c45dc8b7317be2fbc5d183a50ba2191c8a940319f2624347778dbd00622eec5f8823d174900c66de803117662db454e8b2315c62f645ce8bed178e0c6c992902114a2295c5278d95138a0c7c6488c551dba43c42708ea91dee07bc48b883908d900c66de803115222c5c5b38bb12536485c5cb8baf0446191c99288b5169a294452b8a4f01fe271418f8c9118aa087c7af8a01063a49741c0819f1e7d00c66de823d1e022e6c5d08a8d16262b4c5b28b990ba2191c0189325204108f63129021264a08f45e286471169408678183ff1169189618d8a510c4a40844e24f939dde2f045fb8c1b184639345d58b7b0e220e9431288b49c5738ac4868f929fc31ee47c54f93940e3e4c47c8c9d093a297a7c5c05d1dde001c3bf92d1118224ec503897d0822450c8af8fe11f16242c5fb8be717564b845bd4f8b97e62e9c7c58be316ee191c1d288b4a2bf2ef44858bc0a287307c4858c229fc325f43bf87112286242c7268bab2052293c45a8393074e3f845af514397e62e9c73f8be30c8e294445a8393074e2d6c7f0c6710392457a208d0e5082125f660b890b183501767778c2100ba23044be4fab872e2e424bec7b916f2001c36e8bf518321c446168bbf0efe2f942e887ab181e25f441588551f562ea418d8cfe92fb1fa43888b3b156a3f8447d8ba908ca0c6c1118c95127e26c45108c85070649746a88ccd020604040f78f3e80bb30b46108c19177e3bbc00384ad184e281c5d4831b11822f9449d8bf500ba17445808b789277450c47a405d97ea093c18d8c2d0fce3064416871116762bec55a877f17ca17447ae88a712d637e464a893f145a146c28c8a21190a1f143e388330ec60a1c14487b3192e303c39a8ccd1bae436c05989eb189225f402e800b03f603640a9893a938f1a244e3869098fb03fc1d1837e95f30c546fc45bb919e0c54453893f134228bc9868ee302a216ea1f8c0d907e119f6454867d18fa2be2919c48d091e26ca7aecf5d17e948562d98574a40b305c8e7cbd1174e39745bb4b75982a2f3c5d28e5d16e946ae10692eaa3071a8447a90e5235617ac67688f9150e460c88751ab8d42384a8c1c5b30d19457604792f4a2a305fc0384c438d42153c47a885f10c2310c34691478f9623722c2c5810b09450e86f910f1b014396047808d10d53ae642f8eb8a1bf16dc8c14ee38e223b8a7c5cbf3183e2e9c7c58b7695ab15bc56a417b82f6374a460c69d0eb249cc2a781a11181347e68f88f89a4f23e41758d269a3f0bac2f18d1f250e) (ReplayFast.packedGroup 6 0x117a651c447194534260958aa3237d31466288d09157d040e1be8103020249b24ebc02913ad387632b9120818f059c063426b87b209aa70dc71d249937b66b2926e9bbf1994710402f8de600ba441cb5111050d561d483548e9312043a44275865209d2295c5db0a55374e00b90c698d3174470e48db91b6479a3e7c7cf18d1371e03791949b2701ac7624d7f86523a9240dc81b1f6d35ee24090d484431e141104d6d8e2249726acc3c31e711d9600e91808db70c4c3b2424384861b6a1fcc8ad07f12a063338a808cab176c32a4d3386024dda22fc75708bd349e40c9034996323246584d1f8e4e35fa686c5db246d33c638d916299cb0f1c92b4ccb8f0622d2663c3b11f69328e19390a8992f090c6c94c798e56356261ac3ef1dcd0e7e255839e982b1b3447a4c0b8d4e4d8a2cfc57b0b3d2fb619d8c3497630efc96d4b858af6436a5b8c8f3244518de0d08ffe818318dc0604b51858a40125a6c8cf119a30841328c2e8107344c59d8afb156a07ac0f881f703f22de46318db1060e317c578851916ba1d9c3b0862b01fa020a578c3df22012a6641d8227254d29fe75688f894fb204446e4a6b97f22f0c5b08bd71efe2eb418d907d0f6129562c688228e7b304c3c0873c8a87378440888dd14d20b0415e854319c9290e1a6897313452906508820d050209f417d824c922b176448a4a358e3a38a2508c2072091280e2c9874c92274d442c0869a839f073c5f445098fa21c743ff85090e9a19bc2e69073122647fa4e3c0d7073231e20e7ced1224e2f7c54c8b1f15be2e145cd8b4d17c22a445a88429162a0e644d88a25198a270464a8a6f209a334c7ab85d711e2073c14486c10d86312a493c6752299244e67783070a87150c44c439f8cfa0e7c5a448c18576226245bd35714fe1f7a3ebc3e511751f463398f368f630c6c1cf89128e8719bc39fc03111711b764818c1c8cfb0e541cc8b4e8ca70c6c4e289b1124d153e16080708a9b0c9c2f585e91e5235b46514439816e05f407843858f0a43c21a4cb77177a305c6068b8f17a234348e742678586237a094cde1047a3aca018c03102521a8467688dd058a092c22e81850a9d092e67686a11ed22afc652859126d2374a0ced0250c0904a601886a119da2374759858d0b224da480840b38586461c12583648063230401887af00621eec0948ea311ea0bac0598c1b0dba305c6048bb9033a2e2c18a8bdf11922dcc68f890f17de2f342e8838515fa188442f8c14833b00c43d7819c849702e4078419d825202cc60d86dd182e3bdc751819d103e00cc1a4419d91ea0bac42f8afd091e243c5e641298166306c36e8b04816700c43d780b2817f0e5c1d78b4a8167230401880bf0a9a04a41259127017e1b7401887bb01662f046148c1117ce2dec5fb8bab172617441cb8223033a3e4c5ea8d0d1a6506767778621184502ce01887bb224e4e1446480b3181a2f745b88ba117da17445808f01181502ce01887bb270a449c3bf84390fe6194c47c88f508ca20ac0ce87f30e121eec3bf88c90cfa174482b894d1296271433783e90052270c5338a1314424cec133803b05524e442148cb1135e23645858b650d2e02cc0ab84e28cfb2e1c5b68f231739194e5d88b8516d63c8c5cd44398e122ef44648dc71f15092e05f803102521b745038ef711ea1eec1258bc118222dec5c98bd51a4e429c42f92b28497067483b8c0c833b0674329938b0fe61c2446484390ba2243c95b8b69062a092a329c709177a4a945bb8b8f17a2232418a910c8a9b178c6654439970e0c54881419d97c64e045d840bf80621eec05f40c39202303205fc0bf24e6030a05fc0310dba45e433783e9267601ac05f8ca71af600cc00d85e90d220afc0ce440d94c2236214bc3151bbe1c2448087f316fa3dfc125d00f135d030e09486dd00621dfc8bc854d0872153c0e480c3178230445f38b7b18622fdc5d58b9303be1c242e8822318de288450c40c39f52030c480867c81873ea43378b77181a2e9c5c78709072e3c8c46980c2817f00c405f869f0a9a1eec09486dd00621dfc337824b0bc644fc67885250a4215d44e3424ba24e3bbc96f83f31c623f7c61441df985220c4618419d858a103205fc0310f7602fa08bcff916bd02fe34981290dba00c40ce8393116e15348bc83e30a9202fc12582150586077c0ee8e3d269102fe01886dd025245e41f188b707261dfc00c85eb049202fc4578707018644fc67885250a76045c4e3801322521f443eb82f705d9030e89380c316f630c45af8ff91c3649fa061c04d224e3ea414b85c10aaa145c0618901172a10a432940c397c62ddc6068ba716b62e3c0fb80d719a102fe2f59127018602fc3488cf10ade1d0c14bd1271f520a5c615867d98262df45d68b9506731fcc791424b8dba092c3948a4084971b7409486930d4615248bc91270062092c45783390cfa0afc162840d0d2215bc39f8cf114e62a9a39fc73f0e8730445f38c3116be2fdc7fc8709257e1744812473f9f520a5c5ca90130ca50a5e4808a7d08520a5a206c40d1fe205a233ed12726923d842b79311011a4d9c897811d084233c414b865312022f9c5af89f117ed194e5f48bf913e22d8214bcbf317c627c45ad424b915a17a433e92fb26b60a5c125454d8062067436e83cb22f10a8e17584a8833b35d40184129833a)) (q (ReplayFast.packedGroup 6 0x173443b88990e9e005415d826d042111763848ba5182108b69108c13184a1ffc43b403b81061b34365803b17be2fbc5dc8c1d0ba20c54466894b1346117443a822d183521d65608b0488bb0c545ef833b179a108c6c4890912062d6460b8c1b0ce60aac9c187b71b7500ee04186cd0d9600ec5e1845d10ea08b63508a75045a33b243acbc11582391a22ecbc306762ebc43a86a111ba2384162845d030a2f0c02a892792122ef243acbaf039f240c5e0403b81061b3435f803b0d42237447081cf045b2afc2c8866f0e0a132445e41cf8d42237447082c508420cec22e81850312073c1164383978e24245f9422d929e1f8c3378383045a3dfc2e892a512122f1a1c1c7e3119a4ba45eb88071826429c67c8b7c845b19bc4a783151296229c4e28a13134626e4536822d124e0e0c4918c35150e473a1c1c31511721ebc43a89af07062da2493c31517ae255c5be89231cba2eb2116c315124e08b44ab8c3523162a1e41888f0929f2f145f4829792122f8a0e7c6a111c20cec46e82c508ba061402ac66f20e100ee18a80830d9a1b2c36786bf0676253c0e7803b17ee30c42e888cd138a29b43378ac103be23c468c934280770cec36786cb0d9a1afc4a781cf15b2232418a8b4d0ba224fc64888a71342252c4d18a1312d625d4214866f150e1dfc3d787bb00aa00ec14b8b3718562ddc606884103ee3ecc997873906a23e5c6d88f310c02348481583fc950f1f4454388c2969b2fe44808bf2950f0cec1f083cb231624045434ad9929e2b062a387b514fd2a1e7bf8d4d266129fe33785cd19de013485541cf97b22fa45f3846d12022f8c0e78be912022f8c3978a7e839f2f747d387a90a121f440e74a7f85fe1ed43378d2f118633bc42683cb172d253e5d9894f14bb2fe45e3890317ed253e2e89179129e29745ea8c31182223342348c6f14da23c441592f70b9a37b252ec5d1062a10a4464894b114e268c4dc8a5d0ce629fc4818bcb0f523a2c56c88c316d230d46408b9894ff3e046094a5d90ea1ea484f494fa2f2174418a8a5d129e2f5461888cd1296268c5728e8b16f5253e33985d1062a10a4464894f1296268c53f89030f6a21dc74588c30fc62da41c98ac894ff2f5c5728e8b16f929768bc85d1062a29745ea8c3116be108c4668d4d1b1129762e88315085223244a589a312ae240c5a7866f01ae0d341c990fa92af2f5c6c48b60929f4c2c91048778f6a17344a74875979636245ab47d7950a37646de475f891a44422ddc68f14ba2a1a2a3c3e30cea43ea2a1d06d16c111b60098017002a2992116c7bb04590e0e21183151b122b945a342ab8f52150c45c41fd8f6e1f5a041c0310e8630645df831503fa020c38387090e22303c6108ff7185a10a4155927b140e2ea42a381c9070611b22a3cbf517ca17445ae83ff1b9203fc1cc89a318aa087c58e875f0c550e0e35185491cc23ae491988330e9d0aae3848c0f0e2230843838be50ffe0aac4d58d4b264a2fd45ae8ac11fd50aae6108c0f0ffe2efc7fb8c2d08520c545f2932516ba035c7ed834d06a22de41c981eb060e1d5414085471131020e0fe87430106303c62887430106303c0fe8bf517ca30640188c2d055649ec6138bbf062a1744464893f1922252c4d18a610852281c5d48dc916ba07241c1846d8ce21bfa1c1c6930a92236443a88771b1a2de4180820b15e10aae3a18be5177e0c545fa85d11192252c4d189ef0852020c60781fd00620aac3ff83830803035c7f58f1b06a10aae0fe874317ca2efc18a8bf50ba223244a68a2d1296268c4f7808318322cec55a8c2108da30bc41b83830852232418a80d720da3f6c1a888d30d2a1a5c3e382ab05161002236c1fd0e862f945df831517ea1744464894b134610a453f8ba91b920e0e9928b5c810707f43a18bbf0062055c041424b945e24fa0abc24b14e9020e397831517ea2f942e88c1915f62cec55a8c2d119210a44a588a7127e27145098a611372268464889fd0106309c8ba8c330fe64cbc3fa873511b2281c34b85fd1752318c63a8d1308da04041c182271962055c624408397ca2fd42e889c513fa24fc648894b12ae268c4f793250b9a2d741ff80d71fb63fac836834d06a22de427d86930d2e0e4c0f5873101060c1c38080f9050206dc022813083fb1d0c60c81fd0d4216ec3848711181e2a3461045bb83fa1a843a18bd317ea2f942dd8c0f1b86237461388071212460c61745bb8d422efc21183150ba22d3461385bb121230846178c1510c2217c4d98df716ba36244d18c550f6218c45d44df78ce206fc37f45bb984e1a845df8c190f7e1f948c185bb08d230ba5a6c6a108460c542e88b4d1296268c2e68d890df619c45ae41fd8e86306401881fd0e121c446078c2122de37dc9684e1b8ce217347574df78ffe21244bdc5cd111d07f63a18bbf17ea00c45f28315185a23242e888a7134226e44a589a317a6108c60c916f25a2386c53f8ba917da3b5c2338df70db63d341128f5719620aac0fe897b1eb625a40584e1b97ca0c542118d8916ba1cbc5728b79009617343388e1b0ab644ac2ae4e1b8b9a19c48914d118b9234423fac7f503f2333214bc8c9052d275e32389d68ca72334329426ba23209aa6f6c7ff1c35364e7328dec938f0c4c4e3454d8bc6153246dc8db1d2911462288d929c431e2495d445f90e6) (ReplayFast.packedGroup 6 0x23145a68b05120219244f880d70ba22cdc57b8c0d086e343a14dcc1b18222dec7868116845f19bc6c5822f22f21a8422488e084931c443e3423d8b8e159c2cc422f845e33e411e82491d1645e435088e111ba0d5422591ad080a163410c868f11524b2496e424999f208bc2328caf05360bb412492ed08664522176cbe917f22f5c5d68b9516c210cc4e3429b97ee2f9c55c8c31167e2f545d58b9316be2e0458a8649086210bc4d88d3d1226045a117c22f19e509260ff8b33039e2e045ec8bbb138e4522117d1791a42024467c823d0cde1a8447088dd0d5a3a2c210844b235a1f8c4338a55061e171c2ca829b05da092400e85330aa61dfc1178c1d17ae304c5d68b9516fa29ac743422f9ade28045e2822f179528064848a009adf2e644848ba69a4334846794b8197aa11ac5c04d2199f208f48bc83558b761ab474586cb0d9e3ec49108afd002a004c3de8fad0f0a0d5267cc92319e745e4657c66f0d42238422691ad0b8e416a11ec23d22f103ee36780fa86f30cdc1bc440b8b8a1b2c44b8305098a1524380429b8536102c979868e990342ec20f422f979a2da45c18bcf045e2e621aacfad14be005c57e8f6706aa291a634c2c3042d31962a48eda97032fdc5f38b93138e2d7a592cb2505360a4476d8088820b04145c042f785ee45aa621c71d053239843ef4bdd862637225ecc90116b52eee4808cae966709b45d640fb81f605949ba8929010d03ee046808f01f516ee3508ced0b76434422691ad0b22329438086fb255219cc0e54af398561fcc6094aad972a45245c94a9195222f7a552caad15e62ccc6324a4b954a2bac5958c648dbf010c01f8642818f19742f1863b0c7a14942908a8d0bc6292c80b86df0902031a5dbc3991b3d236e46d90d097670bf45d2c23704fd2e5e3908e08814b029420e4b579132223c16f83089643046c7324a8d866a3f124c2c5e30c7618f44c2852515192b669028bbc958717d41a64ac1879e39da546d04f150f1a44892868a94eb1564274910694d70e541ce8b6294bb0e546b74a01982e2e3c5bb8355183d26162f1863b0c7a13ac4a9d04f0d21253e1608218923b044c48e46ad8d5a16ea493c7b51a0920fe41f88da918715bc978868e9137204c739482580da01ac412487780d6083c55b48758ea600cc3a74837a0d20a923ebc32f07111ede28c928c8e7b1b8c36ec49911f108f66f0823d235916ee83588dc8a9b125c24c8a5e8a131a5c6e040fb8ae203ea1c1c5710fc10b3e3948da8852f136416e84d284db4c3c5d541cf859e2fa2082c7430d9a2e544668b8700aa1b2c5608b8f12022e4c6ec866f22d2346498e405580aa2e045d787430d9a2f0c082932d124d04160e78bc280ab015408281290e861b348bc87430d961ea433785cd11864024855410580aa1d0c3668105179a30741368c1b265a242460b426d8e861b3436e410580aa1d0c36686bf052e041499686a11f3e36f4974826d07e6153428483828a9b1a844708eb3194a3e7c3a186cf078a248c2a685ba8a13174461a88f114da39fc61a88f114de253418d8909173109b69748dbd185635dc39e8e8b14d504163a186cd14ba1d0c3668415020a1c2413644159192233461841058e861b348bc82970e861b3435f81050f6a2c82082c5d10a1204145ea8bab063631a44e28b5f1362105472e87b716f504162e8890317321ed420a8b4f0c920412284cbd7175a29ac18d8415138a1edc4d88e5d16f90a5e3a186cd178a2fa4284932d052d14263a186cd176501565c187430d9a2e5489e8b930d4223746768e63058a01c40c2805512122e3a24dc8f9140223d223ac475193a3954919923888eb23e464e923288bb0a0413e82db04990b4638e8fcc85570c44899912684db4c0460842538666047a082c31b1c26379a061c49b2471020e041803b17ca30645df86cf0d961b344d98c2f05a2030c08287090e22303c6108ff7269a08b617f87ff109a2242082c6cd185e2334168831517ea174460c8afb16761afc6378f5d129628845368a2d14ce284c0828c51181e2a246138c3310622b0c42088f10a3211cc4ea822d0ac63082116d07f1bae1582082c6cd185e1b3c36589b30d7e30b49a684290ba231bc4fe8315119a252c4d18a6d14420b2457d8b3b156a0bfc2e68d2f113220ac42687e311e2308446c87c708e211d434a8697050e0a2c49e89391e6226144a9851b108204143b5835104a608a2061c03b01061b345df8be517ea174460c86bf01861c243888c0f184208b48b740c3985e2f4c23488cd18de29b4478916f121220dc3508c27010a308201dc0830d9a00ec0618bb917861c243888bb7177608b45e0826d1c8e1ea4284426d976e2eec1168bc11786240c5d7422d8d422a32061c6cd0d961b3c35f822d0fae030c60d8429160a2bf45f78bdf0d7e151c17f8b59165e2e8c1e58fa7090e36f426184d681871f5c451889b0e1209b43378ac122d2030c3d78d190fa2230c1c982ab2686077c5bd88f119e649fa155c4291202462a061c0c3182109b63849001182508b6366822d0d422374155826d182e30744848bcc84db1c24388826d10ea1c2422e42ab855602146de4875900e307c4848bce88bb2f2c4848c0c84db304c4038c24845b1b3462186cd0d961b3c8bc87110e121c1c19d822d08ba09b43ff8e25184509b633787b51186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e4236886b08ca17446058e1f197a359400a8afd1ece0c6c4438c951362391c1c983a51ac5391e64193251e9d302e2328c0b14be2ebc5cc8711034a0c6c4e289b11c8e273c8e94e479906273c5a74d639ac63eb271ec6cd140e18c452f4995a41a387c5e341698d9a23e40ab88d102d223d2236c46d1c3e2f124a9c9950cb6254a6e1c6cd214638a40ab8d931b8638de64e84ac9b871cf48658a5e9b2724340ab4a47892a23e23dec0170026005452341579c521b340ab85e31b0223d441a829b196616cc7ea90df132a1a4432d8495209d055e0ab8c230f7a306c6c98eef1b8632743668a8f17821c4402e8be717ee17447268c2925a21e1c5038bab20520c6c52789c5160222d45108b7b0b820e6c1d38c6118b62e4c5af821b00e2012c6994dc382ae364c5e08eef1c5201743de86cd1846306c3888be717ee1744885863117560c6c4e289b10822370c70f8bd49b871ec45af8dc1837e273a208c41125a1364e0ab8e290e7a442c64e86cd21464b423dec6cd130a23d447c8169909e206a0abce290d9a305435088f909e232cc0ab899526f216cc732415789e238a4366805d02ae38dc8c190ed1b864cb457e846d241a005c00a87bd1b823ec432381690f06293c4568d93116938de3508c15080a3f64435415789e21b344c28d5f0026005c00a801f1222297c8518156880b1b3447c86a1182a16cc94a840519d938c633886fa89e31b3447c86a103564ad465284f09c531b3460a82eb11f1389671b8d809c271c6c92246e3837a287a318c6e30c6115d698a937a82d3004c543911f002605a42ba497592ea18aa706c71b0f2a1dd241ac5e3035e06ac3ac89948537004c14d4227906a089a704caf103b209326fecba707362e3a6f6c72715d9379678f815a844f089c50c4dc1a41a004c00b8015197a1ef47d885d11b82291a6d7cde1184e36bc6064de19d8e40c45bc4dd38036374a6ecc71b22c9374e2909184956f2adc1058070928f00dc4a34dc989a2135c8d891e1058a06142304dc18e1625ca535c7a714d52eee4708bbb11b9017602e86cd2609346e1a68b628eb3346c34846ad879a012c5d9405d8d5a1a7436686630eb2017496886ff0382432c956901c9b77012c8554daf8f222dda6d4cb51232535ee6088d83183530de5f68c37172135de3d991c49adf4d548ad8b489a43082c13c4d1b8b5e13ac5434a5387be294a0b4c06d0ace021c0b44d0f98461c2c6084cf98a4613d2679c04d0aad33463d38278995f123443088fa987724544e24c0ba4122f325ecc30305020b0c4494bbb9cda407a5c0cecb11c12d368278642964b30a43c68c108e8f1d1c0194b159842303c3f48c2c8d5b19a466c86ac94ff2b9469c901894d708e43bd4a0190ca23d2462c7a51175221e009801700791cfe33685dd215e03ac1ee88870cda0f7461d86e1806622fa356c6e10e7e1ab450088c51d46305442f80c68e7f1994366873e940b19b41f34a018dc21b3413249cb8cda42e2370c9cb0dc2177447a85b30d3a1a224f8d3831771272e2ee869d20de1b3497e40038006302a4e3c5dd0d4e272c47080031e4e185a4c2c6e1193d244e3d78d14918b1a7433286cd1d4640f4701486790ba3e0a41bc23b079e4414738476581f613ac0824743a3f22bb2396c85d0fc10106021804101120bb43bd872310d91b7e1ee8ae88d0b329487346499a360052159c2b3054918be2da85b90ee916ee41b841e85b70b7c16d877685c30b8417287768a872fa42a18bf88a9b1e7484f4431853220143ed442f897600ea203c5350df90fa63b9889286f317a42f582ec86ab04141b88cb30eed0c3e175886c85db010402187788537005c00a86de845f1de43ba82e910d904b62918764820b1de4864877481f716cc2d78774807700ec36687431d46126447a8cb3214616ec33788b9117a1ebc3da80c70b82217c37d8703103e1a8c01981cb02861552063c499092e27642a680170026410a02ad1b109a500ee01d86c90cb21d0c02a812d1a32031c4c2405580761b243a185bb1c1645e201dc8b101f600ec02a90bf020903ee11780fb0a8e1ed453f86cb2002420a07dc22f0cde45a407d83291d7e10f41eb8d7b23ea36bc26c8367056a072411ec439083903ee1178dfd0cde03ec24184811ba61b2c2e0872c81f7400417686cf045e19bc8b488db0d96374c07d881f256634645998aad06260fbc45c88bd0efe00cc1c983e305360134349830f066a0cdc77a80f325f608f42c481c7200d0c3e365830f1dd613bc6d4430f805e15542e391b122d60b6420b42ed845e19bc1f491b122d2236c9ba900101f6207c9598d1916662ab418983ef117222f43bf933b07260f8c14d81210d2639ec37d85c11ba62c9434240fb845e19bc8b488db200203ec17686cb1ba60a7c18787e306f21afc84f877f1a322ccc5568313039e0fbc45e839307c6013414d869306aa22ac456833525f615c434787e108120b7c26a81b7080e145c01784f725164a245ec81ff0c9217446f28fea880f2ab4599840725122f640ff80ff0c92035c2e8862f140a0032203cc1b18224a2c5bd91af0e12180c6684355a6720b3c2e3859521690c3e1bc938918ba4bea176c22f213e1dfc3378d1922d2236c8008b33155a0c4c1f7937507d246c499c840725f622f40a08e0d07260f8c34987e30537073c14d928917b2) (q (ReplayFast.packedGroup 6 0x19c429d816b02260f7c02585a7046212a417d82e704ee34cc1008071007e14042b48521027613d2254ce650952149421e8329083a0a641508071007e140447142318222044c08683df0bca00fc100823120a212a22d3c48d222a3992274c6710a7603bc089810908ba1eec003804b003a14842f2813b09d2155428091e100e208246998ed9049914ee1ef80e703863a7a274c54509ea161c2d38576827703bc2f285210222044c338804b115613a46e985550b560dc469985c71919042e0778111021a19c41ef804b021609ac29085550b8e04ea267cc2718323184610413b8ce20f7c09d8e9f038622da09dc3df01ce04ec50f426ba6fe00fc10082311cca14942aa85bf23c20d92085c1c901de11742a287bb0f7233ac93d40ef87be14ec087893b01ce04ec07785c10b8e39942438a1e81df012c1ef867108ba14ec085832712a624ec073813b01de1eec3dc927b22b2122c36b826a81df114c45980ef202e08241388071099e140490e851f11c524ee33883df1275254e33883df01d6466c30a908d0b264dc229dc67107be14ec59a80eb233606f430a9371024a164c4c2453b8ce20f7c025853b039242ca003c031000d14ee22e867107be012c0de81b11d3e039c4a9853b22b1254e0d78a1f12a6405c28085c70aa9239622988e492a706bc50f81b10f6600744a94a418ba22faa4a9c5c70aaa329c37e48b384020cac229927c88bb042433883df009622cc0478111021e06f45208b3508ba0074884445d8ce20f7c45981bd1d3e0424087804b035e11741b184d2916719c41ef88b31277072474f48b3821219c41ef804b01d60374073813b110e405c45985590a3e1484732812505f62e92443c01d040228444a48015110e149488348b3a02e14048f080710602254a084c67107be012c3d391411412042473285271276156c2ac80eb01ba405c2d6850514ea3574459812482131e9c1ef804b228219c408481af037a021c74f852301ce156c2ac858f143f47848198070941308e417d827e932b149c2df8556930b0cb4846495392a609fc26783870499254e048808d05f609fc1b884ce92770f7c0258e9f0ab615640e1858f116f478491f807083ff07fc5fc4887807e0494100823304f920d600d81248f7b123426b475d835e12a2065c3b30632032a39ec71b0f321d32366c1eb116e1c1c39c46ab91ba164438246318b5a16e438144f19eca34243a040ad815a05d462c44ad8bbe1784524439d873a088c6548d8c8937237c23ac8dd0d6a3aca236c42f180d102e01d8bb4858f00c45da41e383c622b445584a30eee21743e58fc3002902a601886bf24f602a46108c2f1752309c465882f12122f4c36486cb0d9e3144350826517ea26cc607892b17ca17443858b910626271431089fd14da2de450488f105f62d7423281c9143d02a6018927b0d7e1d0454286c90d42099449580a91856307c5d38c0d254a2fcc5f18b8f11961c2c323839b06262aec4a589c50192035c52789fd16b622d431481c90f2203dc5bb83df1d2502a6018927b0e822a1413286a112561b2435f8905157a2c0c5a18bad184a304c5f492631efe2fe49818b950e161f943c688b5062629445278d951a7a331410f92d70e6e375c70b862909f20fc40f880a9053743cc1a642658d42356a02ecbc70c8e2f12018c03100ba10ba018c6cd0062444c13286cd0062126c47a88f910c221244d9829b25a1099601886cd22261b34018840b058e09943668caf1c3e05a2163c0310d9a0b1c13292d08823201465d889088171b3401882c710e6206c47c4405857e0b1426a42c78d9a099471488f9053605a4488856314bd0a6e3508c15228e4ad20bdc5c11d1905a600b902081531a6c6d880a921f1055e3cd9064806305a40ab8031193a309a018c169130a023c36688730062178c6c088f512763f542d985b7148e254a018c15702d221cc14d8c2d0d9a00c450384ac806301740ab8be517ea17440b48985184221cc14d8c2d0fce231c60c882d0e2238a43668ba9095a10145df8a8f0062020c18d8b91129a2c048f08a2d16f209241e9828302f615241048301058e2bc413c881f10de0932202c87302ae05a414d8c2d219612b214dc9850d9a10148c1416982ae38a436689b302d220d46c0416982ae0a6c0b4847517a505a614d81571c5226cc39e8bbf0c622ea418d84f100ba2f945fa85d1184205a460c8c2d192a26c436687b11b822d7214dc1571c5226cc278841102d3055c71489b309e230b436688f51c3e213c25641578d9a370c0b4815721be23d20abcdc30d9a05a44c2803102ae0a6c236840b11a2450a236c29b08da055a14dcdc30d9a05a44c280310d56102c14d815712162fca355c29b0d56055a14dcdc30d9a05a44c2803105361d74205c855081623ea3aec6cd0536281c6e18169130a00c4547815711a23bbc02e890b12fa457c9528ba70e2239fc18d89b113fa29443ae839b074a0e9c5c78b7716b647849cc817b060215223aec05d17c6191c3668a07174e22d4619878b16ee170462d80710602082c5788b5b01fe0dfc3ae862a82f71b340bd88f4853705a471b815682f716b42d9808f0d9a4a540bd870082d338a436681690bc6360441a829a82d3055c71481690f7a387c236c90d179d05a67148d93132a370c3668169006238a46c98e3d02ae01744688eef11ea) (ReplayFast.packedGroup 6 0x391e07d84531256165c71e818b24be39b271ec07106024e6207dc45307a638f419689c906ca038416180fb00e138f61e98e3d230e2a8c4954e3d805a48044954e37920a3032712cb61074e2eb267cc8ad065648c431f48678bd617a404347658e4605a43b2909681171c6c8c6402d805a018c2cb892b011516ae4828c0085db20bc613408b805a018c2ca859705da27dc1e9808b046a080439381e90b56207c3e687a70eed16ae3d0830704f10bb607285e10c2d022e01680630b2a163404387250bbe33e2044d21d2421021e043808880c70f4c78391e10b5500b6455832b065a1e9c17685030f4e0cb419588ab05da22b4031808b0f4e00b44fb881f060e0cb419588ab05da22b41e991e119f2219c3b2408b8f4e00b4196832b11560bb445683d318ae140c4fb80fb10460b0c04540fb8b2e24aa045c823060209e411c852319f21dd407d886d006215da044c08b011205a2433c4d9034a3722016c02d065622b4072872305da140c2918cf90f961dd2031c58d19f100b639187a71c4a219c016918f00c538a62ca86169c4b22b42f085df26b20804176406387a6461c969908d1052211c779402d87a6461c0318cc313924364456832d005a140c30b43799006172c44741558e46389493d88470f421ddc712927b22de211c3d090a1128208d440283071d42071c44b85c5047205a471a8a8b0e461dd465c872302aa0de47144e35a362120c26a4e29819e0552712c7231c4a211c3d0841115460212712cc2f0ac61d02529c1c90ce2294a704c23b0f422e8a6e9c45312a9371e47f8c069b87214c42881689b8317343804da788e648a46244d93957e134a5dcc5271de12e8e391904496b32ee45e68ba30f622d626b3c031180135960188c029ac7198c7ce403d8ce2012c01e4b35966a1bea6adc1d90489221e2908886949338cc64982ca8dcf233452446e58dce1b940b44d3387be359a694ce1f0ebe33d60b486d7222532a625483590d6e11344704a6591ba1d3452fc593096129365ad8e8b16ed279624e816892ab238435b8e38903b2f247f68b6e89e71f74559889509e617142b946a791ba1f6c3ee86b50e5215ca2f6d15d11ee16e447c42758b2a184211ec367056a08f20edc44911c209d40ed85758d4e10ba13ac44911be23842cb8275065200642ba8e3900e235fc05b8dc68aeb01ac0c585ec83b7112446f88e10b2e09d419489550572330c03885750316076c2f643f7865211248d9908884eb0ca422488df11c20fdc1ac881d03024c541038274936730740188bfc8ed31b4c712443b8f224b9a158c34f069605d4158843a859b1ffc3ed42cb874a088c71a419b91460c5c18c891b1bb6251442187628203293c62a8223074a295c648878b0ec6228c1bf837b03361c4c3b487151ad603fc0808f3f18be0b2c166416982d234a22d3c5a7095105a600f8ca9136500f62e687b90ab5004e6948da7003e26cc00b80150026241447f81691512293200fc017002a004c01e801f008233d491089091202297c52689e504ca00ea2d3caab0b4d01066948015002e004c01e88e90081010e18a91bc80831e8c020403d802a005c0098043007a2992694ccf5244129963378a649a0f1ac40424cf58062369a65dc601069d29963da9074824732ec0918cbb002a004c00b89b3241a191c76a8a649993475435882c511b932ee00a8013002e32ec00f89b30c8a242c4888a4d14be33d490686470c9629947a791d50d62072455f92590c2132f635886129977191465e8cbb199133f62e685549993191400a80170026010c01e9074997b005400b8013008600f42e6879f0ab532ee0038da6995f198c3588f9c9953004c00b8015120a241c47f816914be29345448da6993b175c38b89c4818306c408f80c11991318632b8d0698b7163c2c98700910f197c02583d90222043444380428c9304440868649007d316631c81b102091b8e193832b1aaa48c43714c35a2fe1de260ac04d0ab9302e6948f8d022248625d2c8a507660d325c0c6fb0e062cd60c381ca963316dc2ad4afd8f2222d464d90f095db0f4c9cd4a8f964e00c45a14a85975a00c45cf47478e8e41ba53ac665203929265eb8031179126164c280310fd129068d08e648e872bb405a8742943f3dfc018895294133df461a92ce930b3b9461847e997f630143f48bfe92c3394c5f5495394822f6a471c90317910b6e16d8c989167258409c4837846e2c62231d06908c610623fdc6b117011b8e0d8863a8b93232c5ff45aba67a01c22d3c8e1101e2a8a2b4c03b180d14ee107807089d308ec67e44a991be23742258aa288bb430438b87fa87d31c644e241bd8e461e9441b414580960f7c504830724a62bc46b281bd028a0b0426c4145809603bc18383df24a62bc411a83e9037a01c437184d9035e06240a243e980da01bc2e482170a1e20841f4855684d722ac45684f4846309c426c40ef8ce203ba09dc3df0096382413f40ef81de012c4ff410b980e3014084c901180103be33880ef0caa043408981110a76042c459803f0a4217948c28671021203bc32a853b02160434459803f0a42114c0888113009604ec73282fb273104ee04885ab049a1554699850100e1042e0778111021a11743dd87b90f6619c41ef804b021604ec40f84e924f609ac369854522b104ee0778111021a042422e87bb000e))) (q (ReplayFast.packedGroup 6 0x31fc68d424396fe2e845708b648307297c46e40b78652112466f841d016e05f41fb40e1864e38140898e5f048503063d5889a813f3a141dc8b691cce3c0c193839301822df447f890516f62ddc22989c906ca23ec1828aa311ca319c408888b0306288c070809f0e0a25e41c648fb864e114c1b289c9124a134453b81c1243a319c2e288e5186a225455192011b863a22060ce8507722da47818e670726122c0608b7712162dec2298e1509a10306193848b071203041b988fb2426215486482470382076426b929f1b9a221435787008183122c6cc832705fe3f747398fbf09a21b4c37986f1030a1bbc7f380c11042391c87f4e87818636e2742ce671d0a2da4486891116f634245bb4e859cce0e4c0e48d9b16fa23fc4828b7b16ee39ec709881111c939fe15f8aa29b3700c45b747bd85fe1ef2228cd9b08a2319a0c0c59716a2060273dce851545399e5b183b3168e3c540e48f130726399c5be88ff120a2dec5bb8e731cf605a42e28e85154639fc3804e8588aa455273fc6cb16dd39ee0e484891b261ad440b88dc9ce70bfc92a4e678392122c70a84d69b73281c70f8db89c2b122c5038e1f11ee1b5c16f81689c2707241ea84531a621364228830518ce2a8c4724e09839219c43824c358d62239a41fcc350ee9116e22d883e9b731b5c0b44ce980622fea668c03117112dc62978e12950f36345cc49758e3638524b5c79512d50cb6195832d010d25ae0038c028eb301142aa4641954623722ddc0e1010d0dce36b8372895b12b45f4453d99661902256c03117b50f3e26984d905ba0c2a1b9c6d902d109ee19b8086835716d40d8816881131e846098e09047630943858e7b1eee02245ca83c1079e0f341e38c2f16c206ac1c880f706e647ec08c811517f24864325877b0a2e09ec5e192e9062a45bc1aa8a1f19d2301a13dc23b0f4239ec7bb81ab072238240448b9507820f3c1e383cd16c20dcc8fd811524321dec05e87270b7641a417e821704f614f464c43739eee0e4407b8c2f0ef21ddc28b8dc31ce6046c0d481b1022a2fe4043864b095a2f0c8b785cd0e020dcc55144ad97f2304c612870b062a233c8b78355143e173c91d435592ea25aa0d5ce7b1eee02241e083c7079e30bc1e68c13172a3824612870b04761e842328a870ef21ddc25183551cce2dc40d58bc325d212b43ac8c06895b2f5c21183150b9e25344a589c313460fec6dc8957050607ac5f481e909592a1e73d8e0904761e8445491a1150e05a417e85cd19312a1e0d581b3150e301a1e0c23b0f4239c48f181af220a4864393823b0f421dec8d0816905fa2ecc668853d18d2224a044c23b0f420f0490592111ba206bc61792190ef613c429380889cf71e8411d87250a461de273bc84b109a05a2739c1a503460e4232ec65d1aee18f22a5c397062626bc1308c7e8a830ca420e426b84f615042a5826a9cd315246014e65863641f47874e5d96a242da6bbc5e70bca021a6b4c3c7020d1db6248876c8f771eec84f4c3d987a478a41fce6d11bd09c68d8883e8303106487b818100e1038e33282710c263e640718086976f0c4c5db4cf98bd235a2040c2a101013166247848d02d123f625f920e8dc717842ef8087115214446bb462f8a06154a23ad24b18590fb6393823f1df61dda187c7250a5e18ec368863f18b218ea138d17b23f9098e3a7874d041e144c03840f181da1acc30940b58c8a0ffc13880b5115222b42f285e7010e0c3c3cc820710de48bc7dd8d4718821d3c1f6804d0a1e098c98c855b01e221f4412924124f50c3e32283ff04e202d431785e70bca021c45688a9061e1e7c23a86e30e811dbe65386fa8dc7098c93d44758c8a09c41ff80b5115217942f38087061e1b4c63084750efa47bc0d78d808c5f178c601447584821dbc08e81af11f90c3e8838779046a0132139caa30df63e7c46e85911045098e229892b11be48046d48aa2816b0ffc13886450c7e18ec0d886c90da21b4c05a816923f6047437181051f821e7c42e830f05260efc3a08c02816b300c13187a7009a191413883ff0c7618fc0d8801b016a33e4317880d24f61d0422988e704d3329c376855484c7191413883ff0c7618fc0d8801b016a33e4317832d101a441c026826904e6098c1b391f323de11d493d4269803609c41ff86450c7618fc0d8880d220e01340828723016a33e405e832d21fe0dac9ac8269241e47cc2dc91ef02d20c3c172841f1cba3acc9684e5d80de171c78e8e5595461c1267cc80d0f3e370c08291070ef601341348263248518be1ff864504e218fc31d81b10c5e203638d8799020918be00c82710c8a18bc1618e47101a1e9c41185950b22154a317c62f07fe1914138863f016a0cb400c863b036233e44068e6d103e072c1b58e5396a21aac7594cf982320cb400c83ed0e8518be00d801907fe1914138863f0c7606c467c804d0c5e1e647238e530b2a3a12729c0b5065a4c62723c2c3042518be082871b220d0416317810499f30cb400c83d301f6203440f808b8f36022a406c3ff0c8a09c431f863b03621c8c90d877d047239a2371c6e319f11d964568eec84e314a41ff426f8906105a128c48302d103ee1e9845301f60944723880d155e203c0e180e7191a0db486c8329065a021c26c84d305f609c413790e90ec9094622983d3060e319c698818704a1) (q (ReplayFast.packedGroup 6 0x43e43028f9521352d2e3ce8d14961b06bc08f4af99da6021a553c66d16112a566fd8a1c837b101c0de4a81838e4472163c4bb058d292629485e30d9218ea205c71f010d0b1e16390c31f522f045da8e6b081524760f8880b20a922ce0e483c909ad216e3dc8e5687ef216c1fb480990122eba353c9550062190415b8f6d0d4d13ce01888011092021435b8aa30d6a13cc4aa429b913e036414d4869860e17343dc8cd711322004408881918ce31b4009ca23038e16e417184d505d6004a42fc6d50222318242dc03125d1202e44e88a1114a3d1a0a0c141222e2392404c4ab22da24248618bbc900f45ec30847f5934e36223c0c6af22f61bbc17b476d8cb63d023afc8b30c0d11764678af8800b001422e40ad804a02b21dcc8cb07711cb61968a948d771e2c5244687806211b2340c331123917ae3c087f48bc335dc9a545df90ce4a5a187c5e5061d12863588f8e844f1e04113449d865e1db220ac5df1f31101e91a80e4866700c479240f58bbe0cca072c33101e9021e072808682bb0574043416382c6021a08cc119010d036e06d808681bf037c04340dd81ba021a0b3c167010d02e605c8086818b031404340bb8176021a199c5e1010d03d61998086814f029c043401b803603d20b5c01b02d5048600d8120803300640b5411d8032047208fc019023d049600c812487db2a9c47a43dd8f162dda14ec5c10a4a154a074c0e90d66144430c423f921e30020f1c67516b506ee3af88f511f2217c247801e8237046c0504141a22e127467a40f381c6126424b8cf481c723e447b886106e5033e26c86bb09a5010620a8ed11781005640387ff006249ec4058549002a00642f580e3085d005640585490e3a005404385e9028215c458680e300761e5c170872c802b2d2c0188e611012010400a832b040e408c1ee83d7078a1284067803b01da29d2067c20706561c74457879707da39f4079812115ba06ec0da4041901615245a58e6110121c74434815f14ea00ec3cb81e3115e1a1c020885b23b2128a00ac80b0a92398438e80cf0bba00ec3cb80f30d1a15bc3e58e231e6608fc33781d9002a31040dd840681e71b3c36586810083010414e872c819f202c2a48e610d1e49d406787cb02d208fc01d8a8101e629d211fc23f19e103ce40585491fa203ca5a5cba1169610ba5d0c031100e1ffc93d4b8d9252487c6604b4b9cc2058440585dd233a1a3c2b88b3580fa09ee19a827a965f072433886fc95bb05a442d89be8c47195c311463795ba18dc5c74add862a0c4c5de8ba7139311fc22190d1149a237a31bc63713922e9c1888bb108a62b724e4c31106360c4c5de8b8f0886272456ec92b11be480c1b24637984e0c4493d803115ba2cbc5d3831b0626457c5c78c4f087a134c20b81c1235218da597d27b15ba0c441c488f705d236e256ec48b090a2e9c18d8bbc949b165c26984d1030e0afc038473f8f22311207dc45301f6237a073c0e717611aee16e91f48ceb3d8c600803b0cea3cac5d346758d7630047b1803b07c62b74606873f171e305c2ee8675024e2cbc5268b3186261c241cb87851e892cbe35d8c011ec600ec39f8b8f062600c41f18add181a30ac60b8127136228845268223072e1e141bd88ed14311aee6b392850d752806703849511f223dc36c86d72191231e6b38c2a8d7730a47b188c70cea2802225c6bb08962aac66188dc8d77238435d8e389403000c60049cb862607dc7bd49c7890a134a086c10d23f5231e01d8c008dc310bc3328b31085e0e5440f803122f2199483783e10dc11e266e1877a873f0e7c5a58b7f07562e62342d06f0d3a31c22d6cc25172a30ac609862116f90e561ca842e8aeb14bc7644395872a39aa05ec0bd00623f4c97483958aea10bc00188e10cda46b434289c6817b0fdc2e48337017a0e542d691b706e50f961f288c48b5b0fdc2e48337017a0e54226c49706e50e5647c8c9f140212640b443379dd2301205ec0bd17fd060617882230f120e5444f8336817b172486183f7017a300413881db17fa2e245cf8bc9105a06045708ca913962fec6558b6e83030fdc2e482711792430c05e8b9f17fa30040c08bdb118e32a486180bd173e076c5c4827109523a2c7368b55089a23e447b8d810d7e0dcc77f8beb05ca2cbc210841a889b2d540ed8b8908ca126424b81cb02d23db42d68631136e19645f54271a1a23a54242859704e1060686183f70b9202f46008bff17fa2e7c4168180866f07dc65582571056261c47b8c5508ca31fa0c0c3f70b920cdc0c081db18022ff45c48bc90f762cd45b74181a1a23a542428180817b0cbc24a8a4711ee16e4872886b23220b947c3841f089a02f40b548c796de20b44638c0503b62e2459accab19522fea2e4c5c9180d2c065b18b011719099e10c894f04cd2a9e31885ad1669179e42f886102d114f62f38d771c3e360432c86d323722a9c29e467d97c62dac5f08bdf16022e6a1cfc39f0cfa2e0a570c6651bbe22f254ecf0f176929de54e92e28def1bdc73d4a5f91be27c646e89e58d6a2afa0ebc21d03ad25e673b889489e70adc15e84f292bb25cc71548fb811e023443840c3a1da23ec06189e4924b370c4ae816891f748e4472c37311f1226e47b81b311e9112624784d4822b2f0c18a8b94807f045401f43f7a3a22ffa1dcc4712625090e89389f10486) (ReplayFast.packedGroup 6 0x287c05380b906e621942f680bb0cde22f41c988b90efe1eec00c88611b7a02f4172885711e61b5c36c882b00622dfc5c18b8b171e2d8c580939105e207141118311144e12a420b841f06ea39b48d6816b04ba171c2ca85330eb1031605d8019014e02e41b982e505d2215c479813f163219bc45e88b923ae0ca420b844506be111c8bd835720b502ee33788bd072622e43bf80a701720dcc43088651b7a038c4158ce90062031c0fb80c50b9e22944a98de9144203cc2f680ba81e700c407180c512a60cec33788bd07261eec00c80a701720dcc430885719d20b1c52386b11775031667480c703ee19bc45c877f0032029c05c837310c221946de80bd10ae20ac0188bfd18022f2402182f1058e0e7406240c78f76366a062c5ed173d006633791691a02029c05c837310c221946de80bd05d223cc0718ce9006222e4760877f00322344138826105562e2406287e314bd031649f8c850e6e07dc5b7401981c6029c05c837310ca19bc45e88b90efe3b048b48d0110c202f417282df10ae23cc36c882b006223a4959881f101e01346de8019115a0c4413d8ef5018a01b40e3916a818b05ac58485890836171c280842109921c142aa86150d26145c50f893f1296324453088d91af5006620b841f088205ac00c80c5188d02ee5cf8d8d17f902e6053866f017206ec45e90c319b223e489485c1221d02e605388f905d6119409e80e319d219bc01888e9117222f48618cd90f760e4c063827301e60b1c0a1814112aa127c1f38421034a0d246fb87030d6e1ac42a88a1f028e032400d8b39017202ec457870704861b9c5fe8b9f16de06045c44243a24e27144a589b11346090a0a1c66f221e43948ae892307d903ce47c80a705d6031c139866f11721dfc3dd8cd9218622f40718ce9006223a40798495093212a409f80bd221e36f41f38cb30fc6287c2e086310df6050c55186b50aaa476c87584f7115e0c4482b40c78cde22e43bf87bb19b2430c45e88f9014e20ac67483db07de03cc24a80c7093236f42e086310b6e2e040a191d70cea155427b928b2526284c4878ccf16d22a1c5e643db8cde22f41c988b90efe1eec66c90c3014e23e44158ce900620b1c1ed8141047e11365ea8bab18362dec384867687b70b1c8878a4702b2457209ec0a7027a23e41758d1c827b029c337808f0b8218c45c0813d1179038e053866f0da622f4071808f0a4a170431186310c7604f429e8b8081c71b4c68180e30eb6197447c853d13b24ac470e40e39a061e8c33780a707b6038c3b4816881c743940d780e287b71b4c42b8855110205a438181a51b010986018895315c23012053c8f70cde029c0ac8031173e19bc05388b90f4600c45fe90c300623004226866f1a02056445c88bd07b6430c3d191d704c20e4c11f846500621a9c22c8c0486af1bb42a286190c220d5c45481e901e91a9e0188b6f058e0c6c0188f09136a32447108bfe84c3113470e423f806208fa0e2c23f1809029e33788b9140212ec22682c7006223a43da87bb190223dc7b688f5113605a4369848d014e02f46de8bbb0d62287c4a589a3103a2e22053c66f117a1eec4358c8111ee226c7b68169091a0f9c25d88f50da611941c988b90efe2804674803112aa1a9c21087e3155e2d440b681c503121c142a285510c32051c5ed80f7106a0494053826117fa00c45648b8884c32dcc5b18b6516162b2c1be826118e932063dd866f11721ed445e839310d6280425d8ce90062320407188f51a520dcc1f3867519a22dbc694844d058e36747358429121e2b245e64e6b9836429c5ea4d9d80621fcc6024cd199a22e4a640c44d101f1eec33788b90f6a22f41c982c719d200c44078b88948f203c95b8b92901f203c5b74a01889a2804893444d91ee113447a4a01806217b473582c690d73db444d8e2d02d1203e6028c0123962ffa3fdc2231b3a3632355c1c102d117b624a8a01148e23dc6c083d10db20dcc36b82e5190104fe35891d515c219bc45e87fb235a186409f86aa84e7076c3378d0102b217b424d90c306e623d413984bb101e21aa735c315171108fe11f8bc899030cbc6409190969302fc5a483a316fd395e5aa80d717b5334624692b69633334455649498e4a04623ebc47f0fad221e58c887082471484292804b0c8a221c0a5814d01ba06fc1008949024518be290862e9a1b1b446864e398daa420216bc76705ae1d82715c03117fd388e06f814a99eb0c1c67a4e07a2f63e3a67ac5cd22ad261681a917a8fd323443f4898516291fa667a87e89c0b1e1418981f7069626a44d18c9118aa36666c688ed18fd1fa66cc87e89a9b0c4c6a68bdc9b3323446cc8b150a9a3b0a6fdc37311e90c7636c831c9bbf0b740b44dcd8da21b540b44d9991a2261647f8984989f21446274d1b91223ad44384cf5a39a3b0a3f4c8d10fd10fa6182917a8223370c7fd8110863b123c90941119b8605a417f8890821b0c741f44105987e18fc31d8111021a041261fc8a9187e35da324c52f0a621922678c67120e1337e243848902d1330e193924e8fd300ec3f44caba3c2134c26881c7193f0c140384c7186360e9439f4c4f8f3e3fea596c84f165906a662781a90031313e9b681a902d511260e08448988b45647f3837286070c0c8ab4c41a20a0e2261ac3c9272d2f860e48d3297630c1420288989743)))) (q (q (ReplayFast.packedGroup 6 0x40d473447518ce205223a3c1090cba33142148f551c9219dc3708c0f01a62de41d78b5d0726171424f83051cd21b9e0e487010d0f1b2c601449f83921a9c9cb40d38cba042418a88c90852331472483510cee1b844688f55004a0e4c0de89c114c6365419d83ef060e1a1c5ae80d701a61b9c38785c51d6a225c3f1858f1096355c46c873b08ca308424f8f57050e1a62387c30719be163c67a46e787ce300a343c1090cba3d5433b83070852331472483930d0e07249cb8cdf0f721a9a370cf5507260cec1d883b311fe399c9818b61060e1b6634381c9272e337c35383e7180d1a9e2e28eb5112e3adc72e4687860e22ca33bc65d0212489233ac71d10e919be084865d11a221cc93d465d806204241f28c028bf721640fe43e580620f942f6c90b180117967f289c48b771ef41b9458f89a249946e445519fba215435590b687cb00c40848c0307ca215442b8169006224342a8848f179115461f2885711c9125657d8ab518950e7e1cf8c0287cb04240fe8031180600c41cfc90d179107f647b848d1bf5078e3ee82831be60fea084c1fd02121a1c08480310326078c3d28495198a10a418a85dd0cca15420f1c1e3021200c460984951b2a307401d87090bba19943088da31171078e08481fd0062064c0f18cc508520c54332803b17d20f94670895683fb042400c8c0683c722e40f187a90279078e0f181090032064a0f1c3e11d7904262c78665198a10a418a81e3069a032480e81fd0211078e1cf858f208207f447488d116660e6448081e2873f04f40fec58f120617940fe85bb179507f62c789030bca19946628429062a07f45b48af5075e0e5c7968b9883fb199419d81fd212a0e7c1a680c9203a2f222f2c58f0cca33142148315208233bc79085ad069a032480e8b6f15ea2fec2ddc6651bc516b619d8b4916ca0e645a3458f885e240c5e4858f11d2331446885ad0fa21e7408545ad97b610a418a8b551cae3f6c1a68b6f072623122c7c903198a10a418a858f17b62fec5e485ad16aa08fc7ed8b9f15822dba2d6c7d10f5204222c7cbfd12062324214831512021c244e2895317922f6c600858f16de1964677458f998a36540fb87850bf60d422a8c8bf0c260e4c74b41bd837a2c6c4818a8e837b06f458f8545167633142c4855119a6163c58581f712262caa2c7c66919dd16262a28b3b0aef2cdc2b9c9010ad300645a145519e4239e458383af161506f60de8545167506f659385ef198a00ec547890312022c6c59b81bd0f3a035c3e88b06837b17bc01d807700ea01cc029804f00a210a418a834d06a20e4c0de8b070ce634b452581f707ca2c2a0dec5ef007610a418a83af047e36245858b13163628fc0de86e08a8b23fc547453d8a22198c30a861911521a4c15e875289eb00c4573449f8b06160446c449b85fe07249cb84d716a24b3224cc06f00d61af224ac69d0d0d11b66e78b1c88c73b3c043445f8c9a2d8222cc5cd113111360c98b7d076230ba223cbad074a2df2205c8670bbe3d2c34743ed8f2a001a1f3c7a1000d0f6e7078d0b036204721cec32725390d86387832112950d7e149937d071505d634e81650d9e35e20b8c17102ea04e206fc0df0c2909ce00e872b04e50b06160818900e10d5e38e83610b7639843a7434984f622ba096c327025a0cb219cc8470fb50c2e5988a20857b1f8c46c4271838238d20c9c193172a427c3da8270832712ec84f87b503264af433782bc8327427c3da81930976158c18590410ad10c2e5d68c2b2002304c25d8c1d16fa30c419c8c310676400494442bd8006301a139c7db0fbe16cc2b94003800600ea138c2731fc1064e15e8193103e09c45f486651172446c6034193984a30ac15e8c1304e22fa43328193172a04fc57082c71e4242e45eb8a7f16f9064e1388be90cca064c1388ae117d10af61388be90cca22e43a38c0681fb03f407c8c4a84e317bc236426186160d2415e827100320d5c13080bd1a2a341450f8f91062634fc80085ac86af00641388261175a3494185834991a2050a185c2710032301c018839518610bc63a881d91e790af61308d02855722a46bb87750eee14c44c0427184e20af41558c28857b0af447488d1085e042a15ec2611a2909c6417827105570e54600882f17fd09ce1ca8c0684e3308c4808019184909a622f8c1c84c31e8c1f988c70f460fcc1308e2b184909863d183f3105a26ca0efc1df1835090e32c85e5227e18fc36a8b66847f10a45ee41cb89f21ce20e2c1c5014a1a2c34785b102d107160b28c8a8377232c417907e83031e9c69b415989160f240e488b309a60af418590fd1c59051e22980cf06c9050e09e92d082833ef4231413d91a202e2079d277085d038e390840a818f0d6447340c5992631fa05dcb091baa178205cd179003319bc7b58018814f01c48bd86fb0b1e184200cc03101762e2406282c70cde22f445c877f0f76006405380b906e621844328dbd017a215c36b86d901c620ac674803123ae0564804823f04c21134570849b08b61f8c0e58e5311c22a8c35a857701e641ec6d488ab115a0c4449f89c520ae32444d884f71d522b645ba84f516b2145c6fc40c58cde22f400c80a701720dcc172886511e61b5c36c80e30062031406391d720120ca420b841f20ba111c907816b0b8e1c14079c53304d1031e47480e3018a) (q (ReplayFast.packedGroup 6 0x3ce0f38109161e211c16c8b3f0a3a1c8c1278ba305c2086c0f08245043203cc58d843304a903ce16c8b3f0a3a2e8c10d8219131206f458b832f0e462cb423f90d3168623fc59d80f30796041c0d4ce9b035109566b589d3013602641d484b91206119447b8b4283cf042428e872304aa0b840f34255856e14745d18a8b080609546a98b4284ab0b6459f872311fe2cec0798b268213211c58782d9167e1474391807700ea01cc029804f00a20bc45258255021209bc10c821b174509be210809b013226246b581bd13a62c5c4c78ab308ca110458d83a909710956028805300e601d403b804f0a3a0bc452582d9167e3d245d18cb909d6086c13d8219162e00144c4410980a2014c039807500ee013c1788a4b108e2c3c16c8b3f0e46042410d8219131206f458b841d0fb625040b08b26843307dc04d809704aa0ea41d883af16362cec2a38b06821314745d1401f961e1c8c127807700ea01cc029804f00a22b441688a4b042a08644a781dd03b20b0c00f8339166d007e16c8b3f0a3a1c8c04d809d0fe61e3c4858b3b0eee128c415885d10f2007c51d8a3920c6042458d826f162d0bc63ff830885a3093c568851d0b120bc41688b3685e3093c568858905b22cfc28e872312162cec178877710b218522c4c2d9167e1d2c2c483098e460ce216cc2d9166e0c2458d8911121215a459d430985b22cdc3378b3b120a163a16cc51d049e1c8c42388010fb61f64448888f08220b642c38309157e3aea337c395164d17ee2fd865d91fe2d0a30ac901002917e658d85e58032242400a451d8a3a1e8c59d45a391fe2cfa2c7c5fb168514f628186148a3b1e7c59b890b12222cfc2b18b1a8a27244459b43e78c96191c1f343ed920a2cda1f3cb1f01d62c1a1c3c90b167d0b9e61892f71af50b3630b84f70d990af619390a4855f0cb4031428f8e2a08746a885a30a3907b60e086f912f1064e1ea939681a70a6420e40ab87a6282a041c30100e1009e038917b1b0900563dd8192800b10a418a8cc50cba020c069844d069a03240028dbf1eb62d845f4866705cd00166628429062a197404180d3089a0d340648109185e2df473a8c130cde30ac05581eb14c623246038005002a236434a853d17d100563f782af1849001632e8083198a042461780d316fa39d4609866f1856301c1f68429062a11341a680c9015607b42128b03004e07ac0de8a63119236c400a88d90fc600145f4901d0c9e1d3c5fc870718750016013893d146236c40f68a3301a2271400281f2802b02ac0138cc50cba04240418c2f01a62df421281bd123e25a449e89971b6239d4609866f1856301c1f682bd08520c54226834d03da2c0c4e088c90d3228cc06889c503e60b343898c25051e307400a815b0322044215ec1090cba3d52069c65d02123d5432e866f010630ac1838109185e0cec06982bc85cf407460342bd8cba020c21488c91b2a298c05581eb021230bc3378c2b198a0c541a680c9060e33d43dc8cd70fc62bc446c8b610d26035c5f4853d0cc6304c30c91a709ee370c8cf8c1c845b198c83840d387260ecc98186d916c1020e32e81091eaa020c47f822d021219bc61381c916f234cc32e83ef01a60b9c52983870eb9034e0848b7907be02ac0f5866f184e0c1c0698278845b042433788ff010602ac531842903ee303c0e48c271192173433887ab20e21a4c46c87e311320c1473440838cba0424468927b021223fc5ae822d01050abe3ff8674845b042421488c914c602ac0f581f7181e331418a8fdb17ca0ebc1a680c90a79020e08488ff16ba020c468833b07de2de41578ba9073208b2157c3c70e1d08b6531842911920c5408488ff198a2d741a680d717ca08b446c86930192300c2ee917c845b2de40eac7e319e9020e0558109010623fc069cc0307da0f9c1578c0e810723fc2e280ab03d60424662842911a20c5419d83ef16ba034c5f280d71fb608fc1a68b7917520e4c1838279113208ec2c783871806188c04140d3821202ac0f580d316f207dc60786870b8a075475a8755060a144c8bd8a2300e1034e1838eb7260a300a055c65d0212331421488d1062a0cec1f78e4906a20e4c33b8f550dc2034c0558b5d0732035c1d78ba917ca2de418387ad0e1e3ad475b85c503ab2054410917b144502ae069865d02120c542148cc51c920d4406486770dc23d541c981c901562de43a88397175239cc087816912d6232453185c5264a38242dc8693057a223a055c65d02123d540e480d3062a23242148cc51c920d4406486770dc22bec0128393037a270453183070f5a34cc24f84651eae32c40b780ab03aa05a41b882eb045a348413c88911842080c3f18287051623641668be501ea47c2166c0250d2a17e42f2893883ab0a0c0e48d3315f606440d791eb0cce196c5f28bf50ba2271438381d51f0a246c3898c9d1832308442382cc81a719740848315119210a46628e4906a2032433b86e1185e2bec7aa8025072627041f78c0f01a62ea47378397073205bc0558b7916ba0c1c0e484d7211e1b9c0c881af23d6199c32d8be517ea17444e290550e1a3792373cb5d03920c1c26b837121dd034e18a88c9021219742148cc51c920d4406486770dc2303c7aa839314c636540698b79075e2d740e48e730ea2043c0b485c50e8e1b9c3bf869321e2236461087e31cee) (ReplayFast.packedGroup 6 0x326416e8d5283bb35f460241bd8f7242820c1cc012186300a094c6951e2d026607f837f070222940cf8de68047007c01189330091007e04c8b3b04de026459d801f161604a469f8b1a8287382435b8e3c81330264547412b8b8a3adc37d41098d5e40ea079c6e31f39025e1838096817f1ecc106836511562594196409d99ea21a404dc817157d026648388ff120a2c6c59f831d166d025e1ef90ee80ef149487f863b040235da03ac5cb0f7a123c1b981690e02165c81b40738f5a258a029cdc5040203d2027ce7b20e1007e547801f1676014c02785a280a72a3c00f83ed1675014619384532539013e00f8b3b151e241c19c401f803e026c0278b3f003e19940018b26809f15dc0948b1b013a2c3c079807300ea014403b804f00a6007c554809701321ed42a38e0b1a4a2c1c05f8b23162603fc111846c81e719146c5409d8252249c58d409b80762c9a00fc01f167609bc00f82191675007e04e8b1b0a26026c587809d1636007c16c80f2803f027458d801f01e7243459f401f8136093c07981dd003e1e544558f3d0e96060a00fc09b161e03cc028807700a601d40278073003e2a94127812a813b026c58780f300a201dc0298075009e01cc00f8aa5049e12ec59d8109166e0274095ca4b07b62cfc17881dd042902760848b3709762cec0958811013a2cfa095c109166e1e5404d84bb167603cc455824f1ea60774108806f013a12c459f410981362c3c25d8b3b0212014403b805300ea013c039801f154a1e4c15b82e08137026c09586df167504ae0de809b003e093c04e8b3f08a604ac46f409d921623fc04e8b3682570f54229892b08a2165c59b82b710460afc9cb409b81362cec0958b37070e04ac59b809b16762c1c079832d115a079c079832716260cb408488ad1156050c52c8245056e2caa0f3cb3b160e19141d480b502b3140c30841439b1e025c04c813701ee03fc591852f0c7e3c6432186eb25dd04ae04d8143167e04ac8df8a69164d050e59d890d11fe2c6c04ecb43109e07f204dc1e701e622ac028807700a601d40278073003e2a94127809b013a21cc13081431636056412188790efe04b2121c0f306522c5c1938b13160e0cb451d8a250f622c8c297824282b31f8c3f287e716562cfc3cb8a6482871e8c682410981e6050c5878327162604241d18b06821303cc0848b3b07262ba20a1c0f302122cec1c9805100ee014c03a804f00e6007c55288bb1b6a37445258b3704c21f9412a410987620e945878327162503ce028807700a601d40278073003e2a94127809b013a03cc0f5810914961c2c1688b3b0f22050c59b87e518a628746ca837514723dc443c83a5076e0eec4178b1316362c1c0ac8b4282870c2459f810901e6093c0a18266875319343588b1e82870c2459f805100a601cc03a8077009e042452582d116761e4400f8aa50e1603cc0f581431636114c1d48f71131235ac6ca8a570e6e09143f188e71c261ac405a43a982862c6c1dd8e13160d0ce658d831d95122c9a184c05100a601cc03a8077009e042452582d116761e4407981eb003e2a9404d809721e228741ba8f7104b20e4c1d283b704362c4c58d838909161972168c01f00a2014c039807500ee013c0848a4b01e607ac16883090f1e079a184c05100ee014c03a804f00e62a9404d809d1ee2262c51d90c3166e09843f2887885a3014403b805300ea013c039801f154a042452580f303d6026c04e83b50efe1e7459b82610fca21e451d8a1721e209ba084c109049e03cc168854d0e361e643bc8ef11b86214c0ec884f1686356c59d8907063a2c6c59f81c1091212dc419821082130424168cb3720022cec15bc90b12220b4459f410982121c6c07980c10f32093c19c8b3f10221d3429a8537056e230403842b780d62d5c0e38aa320e103ce028807700a601d40278073003e2a940798b0f056e2cec1848b3f07b60ea459543db876207dc3c8843b12863dc21d4c2b716760c2459f890b166e0ce63ca871b063b173447f890d16862c6c427831d05b626fa184c2b7167603cc58782d985b22cdc178c3b100a201dc0298075009e01cc00f8fcb149607dc3c88f711312261c6b58a57048a19147f9805100ee014c03a804f00e62a943858d950e7213dc6628b1707ee0c544b98f47069e173c7a18b1e85b30ec4028807700a601d40278073003e2a943c982d905c301dc03a807300a6013c0288a4b2016250c80c42d992220b466288b1a856f0864137c66f167d0956028807700a601d40278073003e2a9404d809d0efe1e5c43c8a4b20c2406210cc57303cf153459b4129920615a2079c0f31676153459b8573167e17e42298ee081e703cc2a28b3e81e7079c06480f3012e026410c81431636114c1b283d5160e04e46c78a59048a2cac0948b26848b1e4445a421987260edc1b284531635079e0a18b1b0a8a424459f41bd9636050e4868143167d03ce07983e7164606f459f88ff12162d0c6b08b36837b0f9c59186451162050c58d845306ca0f541df80b50d623f8c29483db0a061782079c0f3167e0dac2298b1b028724446848b3681e71914458890b121a2cdc58d836906d64c641ea844f099240ec8bd80b4803f147416c801f167e03cc58d8143121a04262a68b3a81e734142fd8b3a803f0b6459f801f166e24042c78142803f007c0798f511655))) (q (q (ReplayFast.packedGroup 6 0x369a0f9c01f000e07ca080c007003e0402056c007003e02b20cdc01f000e066a1f6c007003e4262158c01f05610f9e003801f0d8d040e00f810287bb007c4a343db800e24521e7c00709fd0ed600f87fc85f3001c17c43a9803e001c1f84387803e1a6a1bfc01f000e31d21adc01f000e1b1219cc007003e20f218ec007003e138a184c01f000e275a178c01f1e7d0b8e0038a3285c3001c00f847285b3007c0038f308017001c00542d1800e245a153c0071235099e0038c5e84cb001c00f8c4884bb001c00f894480ff007c003807e84b7001c00f89208487007c49c4211803e318a0f4c01f1b61078e00f8dda83bb007c64741d98b721ba20d1cb79181e30641c28c20826b19c46794125871a2c341c440efa5562efa075c7b90aa502360468f730dc9039e83d9016811b013c70785290cae0adc5248c4d18c246941fc8d77023a387c0d1808d0efa076437f8703262a171c8f0895e811b013c08e81a3011a023c37f87030b8e17348f0886d14e6374c24c90fc809f0f5402780e1026a22c4073803124f5039e02788b101cd03860e4865f01c241c2073c1350392197c32a80ef07aa039c24c80e124f60f3c67585c723c1031e3c58c16813f197c6058529158a18fc3938020809f04d404f8031048603ac4a980ef07aa013c4e081c90ce2096c06381dd22be0c6c4e281250842478422792590b8e456470486d716a2162c40d84d721fa078c8a1870b0e2225f46b3890b0e7a3042092c031079e033c10a84d309323b641b986fe818f10f44e3404f87aa03bc027809f01d6294410889fd0062254c0e4825b03d222d43bf8125018e25f43c383dc818f284438d80c7107e037428b8e430ea1084612d814703d3393448581ab934a2fca0a3c8b1116a37845bb8245181903ae33580eb028e478428686af0c3105263358146824b2db43c98bf2813f04d4458809f24f502a65fb862517cd027e1ea809f026a02a42e3826504220974704858b0b2e19c40e492590e0601bc092888f0aa618c40d586e9029207a442384ef1dd600748b941e986b60d8c15388fb0a461dc43b981e901b904961ea81350152171c70486af039219c43818693009e03bc3bf87ab04ce03240a481b1106a0494396426587aa097409a80a90b8e072433887031c12165c3578693009e03bc21e84d3090605a42dc888f0efe1eac13280c904cf099c312829797ce23fc5f4426797f223fc5fb40a98ce247840a3809f03920f5496a85cd20e2084424c83291919027e33881c9116202a404f932523c233b493d426586520db40a482b524d21072054c3d511621b2c367816904ba09940548dd3269909961ea86cb0d9e05a412e88b111a24d3212ec6710392173424d907084870f5409a8242828f051c843424384ba2eaa09ac45301de0f540e48242813f171c34f86fc809f027c1d281350ce2013c5d583d504b9096e0e4825a84bb072447f890b175a2e9c12dc5bb264904d604f83a50ce204d45d688ff120a2eac6848ba6826b072419683d504b607f40a4863106b604d2121cd090485027e077809e84b7335470f88348487237c10ac4d9057e0f3a108c671039241c48ac849b09a603841b9908f03661ba20a3c32d115a03ac29e41359c3e13646ef84d281cf07241ea86ff0486382436885c702d2478414b40e18b9a456424d8dcc809f072407783d5009e051a063c71f0f32148c41f409d839233c201ac2e30e05001e1338afb000e2bfc47f8214800f001c12e8adb04ca2b9a003c26715f613d45818007006900ee29487a7078e13a461e8d471291001e1338afb000e2b2c27a8b03120a23fc57b809d15fd001e27a8b0304ce2bec0038035920e2b6a003c0350efe099c57d879115d61e4c57b800715de1c6c27a8b03018223fc57f8811157e17344738899060a2a8a01cce5f006f370c8fb403589ea2c0c56f826715f600d457186470ba2084448288ff120e0e4c1d283bb07622bdc57f8adb15a62b1c56780e708a607247098e7b018d00d61338afb000e2bbc01a83a507760ec41db8ad3158e2b3c56d80e115cd00d60038aef09ea2c0c56f826715f600d448288b515ee191432689070a521e7c5638adb03921734753932510be0c3c838880d194d00d656f826715f6001c5778039006a294452b8a591ad6363c12d81eb026a2b4c01d8acf201a00dc56382d115b637c457b8fcb121a2bfa168c00715de13d4581826715f601a456b8005120a2bfc7e58af6806f099c57d8035006e1934817403b826a2b4c01a803914ae35ac12d81eb09ea2c0c1338afb04ba2b6c028803a84bb13d45818267120e2bea09ac0350072295c6b5825b04ba0bbc52c8d8f149e315427a8b0304ce001c577803722962c741bf838115ae2b3c188846508d62b6c21e8135016a0f54549413583d62b5c56d843d006a00dc1b59051019204d456342b78a521e9c61f8c4c84df1e9c294865f0209099e00384bb15dd09561e6868084871b546fb40bf87a602fc10cc7ad041a4784409850f0ea9085627a8b02800f001c573403b91fe2bfa003c00715f600c4581803b15fe24144838af715122b6a01dc00715f600c447f8b02800f001c3ab8214800700ec3328002842b345401d4007800e2bec10a87b515ed08560038afb00322c0c4808aff072a2b9a003c7571162001c57340df8e421c7c06f4211916a37ac7fe41e78f3e) (ReplayFast.packedGroup 6 0x2ffc62c81690e2207044ce8b6f0f1636346488a57116a191438185cb110a4784224463f8306300c02881fd91fe07f4603461588ca121454e45f9891232aa2f2c30707a613422ddc7f70421116e2d48050816f10e4869408d83fa3dcc70f886302d101466028dd308a62ffc6288bfb0bca01442fc88730c2a301c49591d519b6116c55182b9016e2ed41fb8bdb0b76060c601878d173e013c5aa80b3074e0f4c45a8b6f14ae31c464889531c4202345fe46158bf217ee0c18905180517e66028d0918011796602892b19b60b0c55145e18b8e38222dfc32700c61abc2a5903b0df616fc25f8b3d0b8703d44a884f48b7f0c9c031830709a20d9466f82011d6203d413a41498392199c08491e1029101d62d683930306300c48588ff073e30046038e87173e0e9c1d28b5516de07245f083071a6201d48f045bb8306300c323864d17d6169c5aa45ad8b5a2e220d4c66b0f7206a22d6c18318060ecc5aa839b173e0ec45b783ad179207240c18c0311fe33946dc8c068b13162460345a98306242c60145a79ab2013a29fc53f00622f246288c048a7f2f5c6288c30866b0cd429f44f581ea13d22d1c30709a234c485081a51b8516763848d5105ae08a22c7ca850976163c46891cd04d9163e29b8b9a81bf19ac06f45899cb232b40b486e50db915de6b28f5481970ecc06b8d9f01960d4c18b8267086a07a2187c657061d15ce0e483c3087a11fc269430f8a521e7c6a3830f1aee046431f45698b9a198c7f383731c0e1c0c18281c11ae605a2105c7ab0a22198c2e680f30aba082c02640f38f56144433185cd22f603cc60a41a983521ab40b4455984aa35da2a5c3bf0b96171466f8caa8a8f349c5514495860e4e6209ed0c302791056332869d20de177424a8415172e059a0dfc2a713cd0376393872501ba37b20a6c1bf021e05322a2c019155914f60fb8bb68a6f17bc18544ef970e2fc45f98b9d16da2fbc2d684ee8977000c0ef410b854e264a001c0190976000c08541df83be0c2e217818282c7058c20c41dfa39a14dc5af9001182200648bc86652082471c68a88bd17562e4c3bf839307c20c4c5bd830b17ee03fc25d8c1b03be1c243fd430b803245e433288bd07c22dec68a877f238e2e4c8208bab200230442ed84bb1836077c384830b1b1914de790853700324b0a29bc66d117112a68d58a9e86570cac588443b9026280a219c99104c9100e06880d908050e5e54c82f085770f1c203823b191109f6451831706321ce400589dc81bf144469188a901bd08f64158d82842b149c2e1855a8353012c1e681a900e2437428181db04664ae471141db84fa0aec13f41a98a1a16fc2ae40c398062f2448380c3180d060e00c810b9162060c00a88731212042c5e490bf03b625545ff81a9058e151429e8b6f20022fec5c483152032188450e85cf135a0854332865912a5085629e8b6f20022fec0fb88bd07260f8c1a780c9197a395a0edc1db180a185429b41db83b610840d482c70a7a2dbc8008bfb1162060c229856317122ffc0fb9019143a26b47248393075e22f43398b5483b710cc00a41a9802a076c60288e303b6042c0d491b1042a08f4263866084e71c241cb8e04847b200c2e587b5113106a611e8b890a7a2dbc8008bfb087606a45cf82730fc6151c232854b0951151e00a81db180a06a4471843b042a09cc4a081c7094a201429e90c509aa0bbc444854717462ff2139c01503b6301411e88e30876085429e900104e615a42ac8481053e33ea2b4c01503b63014471843b042a39dc423848303822ff426a82ef0a8d1566800853d042a08f421d801503b63014471827304e20bbc2a38bfd0f3a25ea2a3c23d171214f45b781a9173e0e5c189843b0a8e40045fd81f70a8a1c241118257131236547a389c51f5e2f6c2e784f70cca201a138c8950b8a172c138816884e701bc182829904e630e20d4c1db180a005447183cb020e11fc0d490d28877076c085423da002076c60280150a7a238c19483d7087a3afc9c391c7047908560ed82151712156421d8bc88ab3076c602854d9206005210ac1db17fe301400a88e320022fec0ed8c050a7a2dbc10a8c010a8e4b9c5098ccf002a15345fe8e33126e2e7c10d83cb0fad151e29e8b6f20022fec3c284a98a9a2ff210ac1db0c2a30120edc0150a7a2dbc8008bfb1162060c86181db027e12a42d38b8917b62ffc0fb9019143a26b44848bc921a2110c46d8aa308fe0afc5cf8215176e2d522a2c015017a45dc2d38f108a7b34fc5e488b10bca060a219cbc9116210ca29dca07173d14de8618c008a3b0ca4639422984ba260c1144377914a227c667821f06ed144e1d18c7e89ff205c47344ef88e20312198c1b322690496198812489db14442ac855d0b5213bc2768e3a818b031471044f5810e184a029c8ad00a513a629d929e896b12d46e1913b02d1138e3d58fa089731cac3ef440b8b3a3b8a176c1670815098613082ec896f1c7c39080dc8963080405544a3a0ba029224cca7718110bb61768c20892b17742858b3524a111ce43381670d1d11b6077894a88d71fc43f781e888a33c4c5bc8fab17510dde1bb862a842b0f8c0e49399042910ee1eb86611fc110ce48481828807099c0f4438196ee24045bd40fd81fe0e8c1c0401f803e1252003c007003e03f21fcc01f000e2e821f8c01f000e)) (q (ReplayFast.packedGroup 6 0x24345c482c99a123012113c2dd044d09461cf8c04844f17343d5889683e7004c5e481830136300a07cc0131792060c60183730137241c603406180262f240c18c0300c2301c1b9885700eb2444600406180262f240c18907180501465b780130306300c3bf87910f162fec5fe85cd10223f2c4608b568027060c6018013180201d407c86bf00263004030882b0306300c0288b8911d223cc369837317d60b2416f886510c22ff45ff878703e6026c5aa864b116a294452b8a4f1b2a3fa428d822709aa1bbc4708654844f060c60184ab1216301429f844317f6474480c82f28137018407c837310ca2ff44308bff0e22004c600818318061e1c16f88f311d220ac0288b890956072445984d7173e0f7c5b78d8d1216288429f809a83e7018407c837305be23cc0288b890306300c1c983b304a2135a07cc0511712060c60180f9180e07cc1cd853a83e707cc07c8c070026300403081831806242c602835f0bce0f9403080f9180e004c0f98183180630044858c0506be179c5ff8c5117f60ccc0288b89140e2e7c1898bfd0f0e20ac2558227144232446ca89c514ae372c2e788b50be619145ed8cdd1992029a113c7e50626060c6018787044e360c6c68449145e102c17944498a2e060c6018a57127e22d42e786450c3a18ec5f542f38fca1e1c6428a3d145e17ac6e58ee3170a15ec4f589e3133e27b417985bd10f10f9685183f686bf158c87241f381f2023460340f980261852065c3c9065e0d7a009c0610196004c07c8c04802721f443f881718ce2afc35b801283b30bac0a1c1b30b7205a207cc061019621fc0c18c0311fe301c42b885506e605a42a88b510891032e0308183180633d45b78143180a115406586930286301467a8183180601445c480f914a234f466281f303b215a46e341f3828630140c18c030b9a19c46228dc683b32f6c0c18c0316de0ec42e68b55009a395c496864d0c1a22944a984f71b3e195c2ae81f70f562fea07cc143180a060c6018051171233d45b783b10b9a23fc45a8c070c8a15a46228bdb0c9a2d52065c143180a060c6018051171233d45b783b10b9a38245aa848f019623fc45a8c070c9a15a45ed40cb890a2ff424785cd1c12050c6028cf516de01840288b8914a200145da80f9019615a41168f8f03820762065cb5500a22e2472b80ca81f3050c602818307ca300a065c18318062f6c3268a591b1e293c10f8a5719222944662805117120ec4030882b15422fac4a987b70c4a017c34a869701f207cc0654485828630140c18c03090a0182247c143180a33d45b780610306300c22ac78b091d050e0c18c0300a22e2467a8b6f0762173422a88e71c1210842218b5518ae2ed45ed83150c9a3f6c6628a51048a050a22ac183180601445c48cf516de0ec42e680610d261ac45518bdb08aa0c1444c877f0f561e7c5fd8bfd0b1222d4326864716aa2fac0e49325098213522c4c70900a22e240fb818318060ec4030882b14a2295c4058c91125a36345aa8c35173d01ce183807289830bac6e6448f97fa12164278dc687cb23fc2c441fd8b9a1eac447406180c230140c181fd180509460e48b5480c301840a1cc5117f501860308143180207941f2848504a21bcc44584d4890b0f940a18c0100c2060c60180511712151c47387e31002319c5ff81c70e16134c26a870507260c1c3228b6f08b709143c881f71b410f960a18c010306300c0288b890842110c55f8bb50d6a172c40b888f112a1dfc18384cb16de1c141d881f70c8a19e20f2c1e5157e1ad42e588170e02132c44a41e583ca0944633888b1d3109462e5914f244e223472841e58a8e239c5118c66828701840c18c03120a23dc603409b9b2a40645fd4083957e364c26881c7010501d64828c0680c3060c6018051171201842d6839b07620ecc6028b9f16de2d542458cdf180e16ac18385c5112a026c24a40618306300c0308c0708b60184603807508ca060c601814303ca300444a88970a8e2004408881718ce1dfc5ff85c917f62afc0e38a230e0a1afc32284c1116a2dbc52787a1095e4c4c5fe41e580c217ec603414380c2301c2fd85cd18010316240825080c301d423280511712122c242848f091a0dcc5cf8061176a05a41f28563011a2ffc5fe85a9180203145b785c103ca2fac2458b9f08ca01445c485ed0d622a8c35a8bdb136e11540a18b548bdb12341b98701097e23822d4c5c51ae6225c2a3888311c10f965cf8183180601445c48c0507ca26c4528868301ee17b42d48d73112e1dfc45a86450e06456437d81c712c2165c4f486bc8bdb060c60185c50bd901d60c18c0305ba12f403a8659091e05a42e2863e8cb3301c03a818318061854446888b229e116a03ac4bd0306300c03a863f980218fc32ac90b180918fe4708e7f11bd18562fd8c008b5316a46004075898a12f416e818318060c1c5b7807506e6301c2608bfb08b6151c40888e68983060c6018051171207dc3c888ff180a151c47387050fc620043228bff048a1c2c6d0445b91fe301203ac30716de13142608183180601445c487030e02191437b8c051b8e11940c18c031c2212145cf8bb500c200144d88a510c2a31fc122821b17fa37645fd40518306300c02888ff180e01d40468bfc80eb116c60081831806014447f8c071d0e2e7c03a863f1056215c424885506e6) (ReplayFast.packedGroup 6 0xbda089c3cd0225055610b815482af1c6c0ab405d80ba077a1f1cb2503050f86726818287af4c0c0cb43d1a6c2065a1e5d09d03050f1677e8196834b069447e42559cce084a0c0c2170e8105360258671029a06020eccdc30711060611d804b0301044e08982551aee07621e0c68d0025060620387a723c606045d98a4083b308ec8f1838f11560394297922b03b2190a1cfc6910025074e3dc86ad009605342e68e1b02d216dc2da888f1e762f6437d880118d9060611d84070302076c0e98e70872b2e0c486838280331ee4356801887131e8411d923d1aba22ac1e043839726060c1d68bd4870300846354003800615da1afc0031f450d760018c368693000c2284337800636ba19ac00308d903be00180ee803f000c00f4333800629120d1c00303450c360018fc88247000c091430b800618da181c00308e905560018154816b000c05a42f38006133a176c00316290b760018f5c859f000c18642c980062fb2163c00324f50a36001917484eb000c98b427380064b5a135c00307fd096e001916e8463000c8b8422f80063fba109c00316f107fe0018ab483bf000c5e941cf800630820e2c00307d506a60018ba8830f000c6134183800630b20bac00317e9059e0018be482c7000c5c8414380062d720a0c003183104fe0018c0e827b000c61940dd89ee467a05ec7b91b7500c62e38556802f005c19b80311fa5015e13d81628083211412d8a36802f004c0188041002e059402b827b02ce0a8439580bd0fc2263c0c187cf0ade031424984a6817b000c0188041017a005a02bc0310082005c0b2805700061ca4018927b18ca39dc2184057800600c4020801702c219ec02b894124f5005e018804101ba04f467c8571002d04f606e85e90ae2152434740dd8062010413d80dd083a020414c88670a92071206ec0030062010406e916f236215ac660869f08e503760018031008209ec06e856f0faa107c062916e81bb00c402080dd0d221a3443382a109722d4404040dd8062010413d80dd171a152423940dd853241a420e82eb058a1f7c45481430d21005e9ca85b90e520a6499982c5083643841758016817b059473b927a8033012c3dc83cd006217343388373029a1c0c37d855d030e164c0d486bc802b1934302860701aa0fb2001c30b017a085c00a8f6f2002000a00aca9b042e005433481cf239a07fc6808019274a073c16386b91e4234648b484ee817b2a6c33481cf0c3622f41f083e3009a05d410b8003839e473433488bd079600641eb858f07c20b1c00a84bb000615145828381120210a41398c0c80eb0d7423140339156037200cc4bb027a14dc00c805907c2380a00cc01903be0cec03a80330cca004c342901c806714dc01981df0282163c189813f00ea02f42178953218619f200cc1df097614dc019813d003205042c78313027e01d405e8f210fa210bc02c895325462a445ef8b6b0efe33fa0efc019002a12ec48081cf217e430c5c741cf8032005425d8901039e430c5e840cf8462033a0e7c0190a9a12ea0bec433051905d633487af09d905ae10b8196827f382c0018537027e00640e7413fa00201d440f8d152236004a05cc6a9002500ce009830b169604fc00c80750bba1a74837841513a2177c176881f0d961c942728033045d01d618581f3151a01d4113821280eb01d4546817480eb084c76784090826077c0be8a970b2e2abc4a08071057e09ac05c8a7500ea05aa135c1df04263b3c209817d152e0ca4557894116123c8405c417d9d9e0ca410985030c2e18440be8aa6842f00c40094213951a084c0ef814104ea3b3c19482c90f9a1f2c20d82c516a22aac16785070a1601c42738829042e062465c884d10fe21ec309824d117609ac50242cf8c2e18440c48aa685932a340ef821304ea05d6009817518b909d613d87d30691084e0ef8d35042605d400942518b2e09d20bac29f053205d48ef919d02d216c4766847308260b3a109c1df1a6a004c10988ab070609ea109cecf02ce107a0efc1df081e084c767822782ce004a109ca8d03e7177400941df8026177454681df0bba0314461856f0d4a467434891b10532076420e88ab15a9077e225813d03bd05060098395065e0c2c6ba83cb07a20f140f9814114e907ce6ba83c500260f441858175092205a40f98fbd14e907ce34e8ecc83cf1cac19a41a1858e2efa0cbc015185d060e3958b4082b7038c3a2913082b31c8438d84b725720f0c25440c386320a9a03ec32900f9026e21e832906d60d9c1e9821280eb068426a4051877e0c9c1c440138306300c0098bc91222060c0098c0100a2030c5cf40618ab21db2028cc0100a22e240098bc90306300c48682c880a3060c601801317920e841b78c0100ea0184550890d120e30146038d5f17fa3fcc5da84f317fe0fdc388809b00a2191c3268beb16aa36043b48f89139d01460308d5f17fa060c601801317920e8445a91e900a22fec40885cd0606190204dc46708460c4c5288a4f198a270462a8f590db6396c1a681cd07fa03440cb815b138a259c2e982a680eb060c0098bdb04a2060c601801317920184250807480c3004c5e481831806018404d40f981ea056427a406181f2018447b40f980262f240c18c0300ea03e416e806100262f240c18c0303e6125c5da822717f6173442d81e7112a2dbc5fe87e3214e))))) (q (q (q (ReplayFast.packedGroup 6 0x12a40f0844b02d1057e2e5838b0722131c26481e102be1c020f0c2ff05d222520d8d1b10b9611fc19787d70722132481d86350e01063e3ca811082bf172c4b188951d621e5443840e9a362172c21f847f065e03cc15280e903c204941c884c9023e06c438040f385fe0b9444a40e9887e0a946e681e10e0213243eb407f8fc6057c079833918a2060c074807f087a1eac0c782df88c611b464f837c831f1eac11c85cd03fa226416f816908ea05bc2d984cd095228441ec407f81e6057c19c8c51030603a410b8197031e06a40e787e302c60c4c1bd807f08c611b48d88071060a0df43bf87950f5a0504109822309ca39021beceb511320314728407f8352058c10b819701e6057c19c8c510306063c0e787f101d2232c1f784cf02ce07fc3f1807f013a050c5ee89a9192228bc11c837d022205043888d4d0b9e17440ba8473094e042c8278ca11b0d0df63d683c2847312140e8c1c11b8105be2e284750e0101fe10b81970352074423c847708ca058c079815f067231440c180e9039e07fc3f18421086e11ac03f859b02de07242528169038b05942428419115a129a0b7c23902d205bc0e081c509a508e610b82ff09a2071411c813483a31f8c0af80f3067231440c180e906f606a40b18217032e063c0e784cf02ce23540e8437b82c606a41a483990f5a0c1c0a18eb5018a2f820e8c31318a2060c3f887e303a22f741adc09d0285074610b819711960fbc0ff89a9134628bc2578c5511e20dec1be86bf01ee042c4a5871102821e5408881650382120c0da410b8b9e22842ea85d30952157c3e4906703a2042a19cc0f302be1f8c74a82ec81e7057c19c82ed1fe603ca19cc217032e057c10c8ca90305086648181de833312940b441918b9a38620c7c0e90fd2073c0ff87e310560d7c3ca81111122223c0c883050b960ce4038816d08d505be3d683070382258c71a415f842e065c279818305da142c27a80ef03420fdc26781a9039e1f8c10c81990f2a04440b787170e321f0c38d87e30f2a044424281c10fde1fc40b3835b1386234c4f983fd019200940b188770e9a316c8f0807108da057c0c743fd82ce182c27b897482df11c445389a106b61f040b7913686b711c446a83fa82df253453788a71342252c4f784850fde1fc43e0828911aa234c737816f051e31320ccc219034206a40cb8471039e13cc0c187ef0fe2142c27a80ef07ee133c3f1814106be1c4464a91371296229c46a88d3144229b44f789a11cde0fec0cc828902de186c1ad85a10ed6088c67a821282df1afc0b381ff02ea1b041f8821102de181c992826a847f47842e585388433133c0b381a9032e13cc176850b09ea03bc3f182190ba205d423985cf047e0e7c253846308da01c427583050c8618ec539865b0dea2d9c90a9034847f17440ba84730b9e08fc03681c708da1bfc254865b09d62d3211fd11d19ed08660b385d102ea11cc2e781a108e2060c1fb84210a6a05440bf911d07fa270c5128643047e18f40b1865b16e208640a181410a26084a29ac473034211c40c1839f094e118c8f084eb02c600144d8853487870f0c10945358c8614d431d45378732050a29ac65b01ee050c1cc837c89d713ac7e7423f8342054488e8cb10c7a270c32d89a7047e050a285c4f501e603a462881828a0f085c19944f589de13ce3f184f188ce2372277c21704b513b6001818289cb119426a84d103920712271c1c70d66135437f84651b59133e3f184cf15060bb2267c7e301be03a454181828837030443b91e485fb0f6425442398f361c6c429823905fa1dec44985350e9904d63d688991a36224417582e50836105c0b088ab1a5604d2169c22318f905f6169817c87871dfc3ca83c286574e9c19542b388fe105c3eb874909a23a4415943c39c66050204fc79f013d0e261d78142835b12a40d6801285931c9c7fa420b82c60e4c164822f0712084a066c0cd005103ce0e781870fca04fa019c7270e4a0c9c1e192b923c600ca074c1cf0fce061a06fc0f301d2208406f40f3841603cc40a84e2898335bc5f08348891b0d2424682fb072643d46b744bb862a290a019c71b006512e639382411881074e10b84f080ef195c6e6807702d10186239806083030d7478a8b8307662d3c0c083930ce2074c00cc01904b510be6e6806080131e1400443778f4210ba059c8a306ed027e7ba809e80d701ac05941598e3e056225bc06b1885004e347801289531a2400944a78d16004a250c56d0025125e3528012892719fc009415f82be004a0b0c161002505960b28012891f159c00944858d9e004a23ac6cb002511ce364801288db1a8c00944678d42004a231c69f0025115634e801288a315bc009444b8aca004a224c571002510ce2b5801287b3219c009428f8bc6004a004c009051d048e1ec8122885f0f4c2d1441da6a6061a137c3d30b7d027e137809e815302a40c140398f3e00e220ac8cf18e10fc646683f081670b140594403878a37fa013c663004d04d63d68ab6804b00942014007826a154a000c001000d0fb63918adc828b1e9c0a2402980520fb20bdc67102f50f3e01483ce8827121c8a24159865a0562065ccdf019508563cf821485771e9c15d440f8ca218ba205c3bf198510265a88a4c81d319ac074429d8cae0a721ffc85117710fae1e988b687cb1ee435642f780de) (q (ReplayFast.packedGroup 6 0x329c82542318f3e17340bf8907046220245e28bcb178e01745cc85d1082a2da40c2c46711c22374633818502de1c04242892487873fcc19943b782ca121425343b18cae14a41cc43ad865e465c248842e8737145c1ccc28f08e618ea1b5c16702ea1744135836a87171c2c6294381870e0c221bec49d02d10dee242816886e741fc2af837188e6119c14784a886d734ec0a1435da74e10e46bf417f842e05fc683833282ff085c541833318ce1ac40bf91d481870c5c061423d8a2e08f2164c5170b39008631d863d0a5e0b2401043598866004c103c20702ca39da180c3ad030105fe0f9818902fe0c0430b4349a58a30aa196c78318250c060098f4b094d053e250814e85fb170c03841259d9e2be41b540f597ae0edc5be40538bb603d4029823302490bee47f88b517260ecc5af41098392199c084419f813a0fa445940a3833e028a176c24102490ba60d481a101de44e2172c5290cae214c3cf85cd0aea29ac77c82ab0ab60e0402642c191ba238416284a9094e32948a8429988a212a2146c463031a4784182880503da136213cc7b904f10a0619691c1010d09fe21987de840f058409d8c79044d04ee22487290fb1033e3fc81f90e6d006e1a4835d040e04ec067801a846b09fc4f28e090b8e2afa103c20706ba04ec52f420385324ccc062849309cd079e101823503cd09b622884b720f209b213fd39911ce0c0455141bd8fb210c42198070819f033c0de41af88ce239a09dc3930692006c0d7813b06ba0c1c13bc04b0f72025416182808037006c6b7853702c504ee10b8349027606bc1ae86710386158c14641c38392070c40f41bf837e2e120e1c2c11046164472a41af803606bc1cd8217172a09fc10b8b951022459a0d7c1af02c60d7400d839902860d2424a8b51013906be10b82c70036058c1cc814304ee0d241ae835908ae070c9cc82fb02d206bc52941c386ba006c0b1839902860d640e184570726134a13bc21704ed0b0618082c5273109fe4828dfc84ef0d7413b8c51058d09de00d834906ba0e4c18387ad04ee058c1cc849f028509de1a4835d060e0e4c24f8d6e84db06341ec818b88a2053e23a84a8827737f410b890507ad006e0d4801b1add033e04b87b9060e0ba409d88510289006e1a4835d0352033c1c982e50036171c0418dfd12162eaa067cd6f05ca006c1a4835d0ce20e4c0a780cf07ad053e6b7835d091a0dcc8ac40cf8ce2072426b83011caa09b200dc67107260d24025835d0392053c4ff81af21660bb40c5855500361b446e6837105f64964067418b86920d741c985c70b8205a417d8371019f09fc13b82c1019d006e338804b165e156c2aa818b0c1e1ecc00d8ca685db0d24025867107260d740e489ff035e42cc292863902d20dc417d918904fd0b966b7834906ba1304992803d0662025a152c45503e6358a149c33b07620952148c2070dc632ba134c17507662d4a103c217058d07961348c2a83a3031420c40e981d2142a0c7c46705f9057e1498b21071503a63f1807f01d22374276411b91ba096a079c95d03bd03a6233807f09dd028638d8795096901fe17280f302be370405087e302be239c17680f300fe07040e480e90342063c08d848b090e13143d58d1a823707240e385ef0236058c1df832706ca13a410382bd20f6405c79780c08237073c0a087110392050c4738183085233d4109811b02ea17440f2415f88ce028403f87e305da057c14887950222337c0e084d5034b0c140c6c46308da01c20afc2ed0fc617343d581fd11320bfc0af821710e1057e3f1846d06f5046e3d585cd11320bfc67a9325009a07f47438657110d028607987e3031a02844f282ed0b9a1eac32b889909961c0a050c07f031a0c3c0d2807f0fc63a1c08d8cf50141046e24384bd1a3502860d2807f031a1f8c050888f1122171417f84c7023605a2050c7e300fe3a1c0d288fb02be0634079807f0fc605a470080e9014106963d581d0814302442e28a230e02069426484cb0142225488e85b30781079606b83af097507460c680f305da2afc2e59308831b03cc3f181d10b8a0634152870105da4c940d284cb157e34440f292730b6616620c6c7e303a206341bd87ab13ca0bb21bdceb5060a118c03842918b8a1f8c4288547111e1e5417641d181e6073c3f182910e0e0c34388814103a206343ca8f530876153a0e8c79503a20442148c17505ca174414842e582ce0dec35882e486f7059c0798f8e867307046e142e581be0bb2148c0f300fe1f8c148816308a6152c8f082ed08c60a9638084cb1c310a460798291034246c4152846301d10a962e581c908c61c02148c33b02ea108403f8cdf01e6073c3f183ef062a25cc4f789a305220bb4152814303920f244598e73060a05a4230810f1d3606d2152c4011fb61eb4109429188422afc2e586b50e02072467a81431fb6084a079c07f0fc603cc17689f111ce2a8c37786ed0a8e0c142dc8cdf09a903ce3d580f2838b121423a816881e71f8c079848502d2057e17f845881e717142dc888e81d301fc3f1832f08fe4c8c17680e9038a434c20b816101e601c41828291052a09c40b483d90b7216cc25440f388fe0cbc074841721a6071403785cb01e60a940b48e9108ea112c1c886fb095218cc85d40e9842e11fc19791b10b9603a420f816502be42ec239828f0362) (ReplayFast.packedGroup 6 0xfda0d5c043046a158c0e1410b8086158c0428645030a042c0d5408380860f1c2e085c7010506be93882548107337c04141ab810a24140d541478086110c0e48467035e178470488230b820314202410b88ce0dc423983990df6161c27540858086314412581db008608ac0428c2b18263094385810b183a07940f88b950226332c52882cf145622741b94113889a0ecc14d8b60821702146098c2b184a1c2c3c6822b03b607c45ca810b116a08c4167410b889a0ecc0898b60810b38dc482822b03b606140218ab117c6307c4658273027a0fcc60b81f1171e0b04665814714a2295c45285d31b2a3314515891d1922119c2398dd71c2e0b8c1a48025010a3ee408542c187660a4c5ad829b83923394217427383e22e3c1398231028d09ce1d9829302262d6a115c22b182630ac61287e50f1a06145f4804303e2006c5ca88b514a23654662827307160ea453c846711c108ae482829b07e636f409e81db030a010c5588be3181a2e9c60b8c1f119607c400d8b8f19960c4c5288a571e8e08ac6ca8cc514560c7c48e8c9103f2174c6eb8267069200940f4846708e6042c213841c853724140ed818500862f8c5d38c1f03e2006c5c78313045608c62e78473189908ae1188c0c83b7010c2b181db027a061402188d11b7a08ac5f48bf9143e304c60e8c2503e22e5414d82cf199611341d982c116c10b3e615804314a2293c6ca897320322f0c5be83c713910a6e5ca8c13185630943f28abd175a006c18991e914a2365469e8cc5138a09cc6eb838b0bd60a6a115c185045607c44828043181a4a945c7814705260ecc5ad82c18ce2070c11a422b83b604f40c281f1003622d4528890504562e3a0edc185008607c416782c117f2287c2b18c2b18261e345ca818517d2010c612870b0fca0c2c45a8393089a0ecc4e4823b16c22f0c08a83f712e6415c50989ef0716076c349830886171c2c5288a4f1b2a25cc80c8bc300562df20a3c04317c62e3c60f81470d2608c418583c9078e2d6c19b892c8583092c16782c108ce07c44828393171e0a4c1d9823b16b6076e02187a70bc2012c11a81db10450b0671b82cf03e20614482846717c64a945c782c1028f010c385823106160c541e38bbd066e051c5bb844314a207dc4738d95266d0b3e12582cf03e2006c0c288d1120a2af45f48c25175a2fe450f8c13172a1c2c3f2878d062622d45288d951a7a33144e282730716375c70b829b85360e02167c1f1003606140218c2b17c630345d392a5171e0c4c11882c1983e092e2b180428463232c39f870b16ee2aec06480d712762d6a115cc2b181a307c5d392a5119608c20f8c4671256010a0c2c0430d62434435c81f314be31448ea82c514aa2afc0d68e288087085c021418184961f1a0bfc1f10695001e28b800682472a5439b40b38e2202ca066c0d5019901062d280408237295c64881e913be002417140f38a320bc415382891076279c2bf40b394a2271452b8c91149e02cc18f810d072d02c638587ed03ea1cda042cdd70309010e19980850086065c199817f02ce077c05883c3034203cc0e781410e220d7c465846701d234240b183150846046c1b88473051e157c3b687c502861fd4516411b862a05043888469119605d416e85d1138628b489b930d0f8a1afc0a8855f078103ce1e180430342119c16080430666073c2338a7d027e0c34684816302fe059c0ba811b0ba203cc10940899b2a34f44e293a30e75010e1998085066608ac0c08c2502fe2fa45eb833318261c2c0448c1d059e191c5fc8ff307ee2f0c68483d1022a2e54211832514a2048c5be8b290be6010a192ccc515862712167c1811826022460e8c2502fe2fa419983c307ee34245e187830e162af41e88115172a332c5288d95198a271448e80f59bae385c7ad82e303d102260c08c1302fe2fa45eb80b1066602241e280f516fa0b3c45a8a51198a0f0c5e18ae51a122e52167c647061e2fe20c0c333030208ae40884f0839b0f9421741859c2e07a20c0c46705820ccc68481851b7a05fc1e183f7120e2f145e58bcd17062ebc0c08bc700ba1e0c18a88b50ba2422a0c2c33308ce0b047f98d0907ee05fc08d8f15120e2da45e28bcf17962e0c5d78bc700ba0c542e8873e82371e842e6818481630ccc042833308ce29f408d81cf02fe059c0cb81df06660c34058835f078607340d088cb08ce06a42e8865305d2050c35f85cd1c6107361eb81748163046c09f830d032e073c167817f02ce077c1998757078602c41928174816303bc0d088cb035217444e2894b114e26c44d189a11a12058c00d842314ba36ac7ad8ae5261a0fec0e680b1051208ac4b3411b87ae046a091c17f17d20ccc6098ccb0c8a19342e687b916c200f402585210246157428a8ca707410f5e23382c1851e11cc16043259a12119c147847306e2129c1d084eb064a18ea1d0ce6309fd0c96321865b209d08c638583248237046c199808588ce021208dc33304622044233811a84630ccc0bf82311b7a0f0c1fb83d717ae2fa46098a1f17f22eb45e18c1d0c8e0e8418d8d9087af05fc4838809178a2f2c5e3805d17322f3418d85d11a121e0c4e2801b1b6508c619985cd02fe1e7c1e18a0907ee08c45eb8be91826287c5fc8bad184a2f0c385864707420c6c20a90d716fa2d84338804b007a157428b852326ba))) (q (ReplayFast.packedGroup 6 0x1e0c12d814d02aa1a4c02e892c82ab195c2e6931b0e0a130c6e6414d8086306c6658a5719221e0c0a2c39b05cd0396021801704d603946188c1d16c2287c3c187090766035c496818f19961a5c18c8a5111ae44b4662831d06a5039647f8043002e09ac55c8b5f2656306c5fb83b301ae1e0c3848ccb031e18945288a57149e296418b83191a7a324410f8d8f26a2210469d84f90336030c16889711262241c024901b0271024e18383c7046209e473b8237046901762e7839901ea14847e38118800f085c049809f000d00860218302800f00840cb816702c6024c0ba85d1000e039400d81a9028a010c0cb81830452240c02e4105802e252c50989a3020905160218017062604fc0c180e9061a240c4a581df142629844d1809d0d2623642108495042607dc082ccbb0e750396010816702ea174407280430042058c09f809302ee084c0c180e9039e0c340a28105034205540014007800e00840218197030608a410c40078042059c0ba85d102c6024c07481cf061a001c00d81458086005c1c98183029a084c117809d02aa1a4c0d0842912e61032003c021061a073c074816702c604fc0498043032e060c338800700960854481814503bd001e02180170b9a1e7c0ba85d1032e060c10981f703e206a41898903127e077c64293250e761afc27b80071c9507c6021818302ea174410981050342096c0aac09d0792032c23f8409189d04164b989a315e9008610b8043052e0084021822904b5039642387230f3e3bc45d18523048203941ec8c768043024c010809f0086191c1f088ff17f1008604980a303e20554010865b020a08aa010c0430cb630c46118021020b1e84082864901eb11cc147863c8043005c0218c111572196c1e580f5178211cc147802083e3080c180415582aa028c021809303e208ae47f816a82ab010c051809317ee308c687932b008605541c18203803606ac149415582aa010c0f8c03d0a4e051412d4177879a05320aac043002e304455c83cb16f646bc45a845b0e7e29443f587ed062e365469e8cc507f21ce41c3860302ee37ba04fc85f0f3e027c6e182aa829b02140a64093842e0ec40494147802e409a049c043028e006c0aa818302c6059c0a1819702ea06a450781df0452024a0f2c44103c9024e00b831302ce05d42e88143027e09ac07481cf061a024c4e290d711de43320aac043052e010c0aa81d9982223fc60941558146051c0ec801b04d6080c5b0815516fa2eb40f882448407028c0a381d9108e23fc1014229908e1c8c3cf85cd1a5e0de420882ff00e206340e38a2302de0dea101c04304d62eac12d8cd700862d7c1e58b7b05f607c6673853c83b3010c05181d9052d076e47f8be683b3005c00d81db11fe304c6128a1f16c22eb438581d883b7010c00b8bab1822343c5af932b03b30c4c0c741bb91fe2e520a3c043028e096a0d7c6970051061e021825a828f051c0b181ab02ba061a0d5c307078e08c40ec418780860c340e7816702ea17440a1813f009a084c1d7879f0b9a061c44b888f060a0bfc6368827035616540d08995065e11fc0c28168830f370c24481c1090a37045d8818c830b059411c90690319051e0a3815d908e1c8c3cf85cd07fe3bc45d1913b111e337c291824107da25040ae803f038212140da414784d602140d780a3028e05ae0218c3118262df461281f715f9051e0218085035e051c47f8c22828f010c042814702d623fc608416b808609ac385845b11fe2dea0a3c5cd0f3e1f8c6279345113205a41828485038206346e040a381062e52042c79f060e08ec15d83c719ae08c43b887888107010c8b34017802e010e0218c5103e2020c11581848107092c0518085027e059c0b18083066e0c340b58085030e020c10981cf2032284c65a80e9119609840dd8cbf0abe0a0c0a385d106e205d20a3c083042640645098621139625cc18881a9028e06820d5c1f7062a25cc4d18d9f06b503d638588b514a23654662891d01ea31ba0c7c64d01ae2aea0bec0c502d20704269413d8792038207dcdbd0931020e04180a38406010a041c04318a202141eb804301f6020c0cb848b1c2a076c6dc4083830a02141eb817502ce04fc0c380a3028220c412580e9039e232c2e8804301f60f1c1b78709027a093c04189c90342119c0f88e0902c60c54637845d030227f4510851b05160a241b5822905e503ee042816b030a0214125813f030e028c0a081cf105a1c2407d81cf01d20f5c0f881a902c6006c04940a38086028c11d87a70576101c3938d1719be149c3bd85b30b72063a051c0a301f719c40d540a3810a06a407d801b008602340cb8163027e0f5c12580e9039e0c3413081850127232c0ba814301fe0c4c0b3826b01ae17444e288a721ae06044fe89ad014611c40498011069a0ab40be425383d6086c13c42359ae205a2118c1c10912135a115cc570085080e52f881918ce2a8c53d41e5818a135207dc0fb0085021610b808483b7387c41b90591166094a0afccdf02bd070e38e820308a212da0a3c04308fe433a085c27b21ed02160218c51021630ac0428043182606145f4864d0c8e2d845fc85a7172a051c03489fb022a012c2b18b7d184a0fdc3f290e2828f010c2b1810b010a19140c28be90c9a2d840d58b7d0c8e2fe402185a7172a2eb41898c13185630943f290e3028e) (q (ReplayFast.packedGroup 6 0x6a40cb8645030607fc43980c901b2035c2ff83450686050c39c8f9b143a299c1ba88d912061f8c3fc87f704b6084467a90391332084c022825e802303a43f181eb03ee024c1094009842e001c02e814102ce058c09f819700120e4c00d8011003e173c2e881750cae11cc71c839901ea3d042908525028604640b483ab1f7e121c0ef401f8086005c00d83930e12059c0b181831296284c01180cf003d008e02180170e12252c4d181830f0a084c01181470e62240c1a881df084210a418384d108fe0682011c0170192035c0a18671009600f40e6814b0a2e05d407b8354803f010c00b818302ce1c244a589ef0252284c4e28a211312006c1b7816310e6007c303869300060e4c384809d02860ebc10987b919ea335c18387e310561cdc7478a18803f010c384818303fe036406b80d1068e084439c8931133226f4014804712060ef4110821d05ea0962008c043032e17340a0870902ce060c0ff88a5062a0c5c18c833f06820cf4008877f0f0a084c00f87f9126a13e40618267139a279c49789bb09ee012401181df0756050c33881cd02f602f2011c0430552063410981a106de0e4c0c184ab08fe335c1838239077a135c73b81b7039e20ac255836f0046256c09880f71ad1008e00b87f9145a29bc65b8249170a167c142807b08f623c200fc04302821e1410987090306007c3f18cf504b5007e00b801f14ce236434b80291269007e50b89f30e7606bc303401180860d0419f8319062e22940cb870902ce060c0ff8d4909f213ec06189e7002200a43fc837f1426286c6678cb5043e352c30380030d26027411c818f04d2050c1b58841075e007c2b08213108632dc66b8e77039d004602188a5067e0d0418a81a103061a5c30389f5190a33343f1825b19ea11fc10983af028602740d288b28013010c00b800700ba04fc0a0870902ce058c0c1802500121fe421a81f9069626a44d189a7190a252c533873b0bee2362004c043004a01740038141027e059c00487850426065c2e6870902c6060c0ff825b120633d466b882b0112050c06b80950cae05c409e847326361c0c349818d036e20140e78011135226ac5178d4b1b1e32dc30681390af6008a008c0d71b3e004439882e30c1a24bc4fc8049217904f600b80d71296051c4d187311b3d0256021801702ce050c06b818303fe05d42e889c5129605fc4ac89fd13de04a4108802312de0dac9404089860e0f7c13b4025808601740038141027e059c004878504261dfc38481630306229418a8313034206a412d8cf5060e11fc1e382771b92134426b814300de10840db80d7012a01143af81390d2e25640128cc5216100960218017062e0c64014831303520c540d088a5042633d4183847f078e1f8c4598dc909ae02240a18579036e256406b802302710026021814102c604fc0c18025027a096c0b880090ff210d40fc834b1a7233320b8c043002e195c2e68183086e1a5c06c834d134e11cc533931b0e0623640c687e301d20c140f640098086005c32b861b0b9a1c240c181ff02ee11cc992931b0e06050c34981b701ae05c448e801112b228844d48139190a4cbc108802313c200220b8c5d505c600a40f4860d1a8a4cba09ec043027e058c01281410e12060c4528313062e0c640d4825b027a050c06b8171033600a418e87f9086a0d4c69c837e8337005c21b86970336181a0c7c693012d05c60b88608804b010c00b81410e12060c0ba85d104b600944a58a1313de268c0c7817f06fe1fe40bb417f886e1a5c06c8d4282ef005c384894b13de268c0c78a1306fe05dc46a817e831f03447ca88d7069905de00b87091296284c1bf802911a60672012c043002e1c240c181ff062a0c4c18b8319034206a423f817709f2030c012805b0ff210d40fc837f20be287453389ad25b22362012c01709f613e41218025031e10dc34b819b93f227cc4d68a6706a61ccc46c418f84860094284401f8ba21c240ff8313062e0c64178801f0c56167427c83dd03ee39147f541778ba205dc0a1809d17c21a4c856821282ef174406b8feb02e336944fa87e3190a33d439c81f70425017602e84ad029b010c0ed405d842e010c02e81d881cb05844a08206812f11cc98d405d80ba025c021825b08e64c9204bc0a300ba025c00380e502ee053204bc30105264c9401e809706622f820a6c017008623fc55e8c1d17f2287c3848647199629446ca8d3d000a24744e28bc30626096c5d6809d08fe1a4c5f083f91f662df2072c04300ba028c072839307060a4c4bf809d16a233d2072c0170086001c60d87090f062fdc99583e1186201740518ccb14a2295c5278d95123a2714648821f062621045d580e50d86096c7af81c9013a0f2407b87510d26032405440e58626039412782c900790396021870915722dec8d781cb03350176051800701ca017400d814d02e205de3c188ff183905c600b814d11fe2af460e8b61175a1c2432680d70626332c55d8a510baa174c4058d95198a247415381f9265e2834121414d8086005c55c8b5f18362eac32680d70f061c248f4831314a229640c78f471b2a34f4662891d063e363c2e98ba505c607dc0fc82a7125e01240b88243063a1614306405d8cae173402e8c1d16c20ecc32680d7199629646c7847301ea1c0c07b81b70265017647f80430cae2d7c60d83b30c9a) (ReplayFast.packedGroup 6 0x2244158e771b1a38e45d640af8c962d842e69325013a45ec4029035105639dc6c681b3033e2eb204bc04311fe096c163800501262f0a003ce77111e22442e28006812b06ec01a409383e611541db8f8f045a11d4261816880af010c01a800303760b1c12d88ff02d6015c5fc807b88aa025a02bc64b16c2012e22a809c806b010c00891a300062e4c60d91af18620b1c12d89050096015c5e0803500d305548bd86af100a0c1403d81ed1c6a39da01ac04318361c245bd8bf7006a26c45108a51199601a45d583131b3100d60218c1b120a015c5e0890716f62ae46ca8cc5135e3ebc2c182b106262eac23f803480af010c3df8b7b00ae26c452882cb19962eac322806917ee46d471c8e77011305548e1807b8b9a26140aa40698086192c5af805da64a02740cf917b19be20141828eb080af010c55c8d95198a26bc7d784251c92160c21383b48097010c00b8c31120e096c16391af0022306c5c991a300064bdc0258bc100ae193c02e8a2114da0b9c98f8a190a2e01a410d8d411b9a1e0417f81b109c602ec801405d8086012c02b864f0bb62f046118b7b18362ae46ca8cc5135e3ebc3f187eb09ee0ac41888313175611fc0348e39009a17346868cfd02d207841c8863908aa3e3a02bc0431782308c61892f716f6306c8d18bf700ae2884528931f199611fc02e405780862f0455c85ef1b2a33144d787eb05620c4c5d5847f00ae324452b8ccb00bb192c0cf8b5e80af1edc13e404b8086308c6188c1b16f62ae48d180570c9e012c510814480970c543848d95198a31bc4d78faf159a39241a784e10fd6109c057804a80af010c00b8c231862306c35d8bab25ee2ae45fb80571442294453682e71996192c30f8b5f11e211940cf4057802e0c543848d95198a327463789af159a39242ec87eb084e012e12181d7054d00d60218313175613dc55c85ef0cc6067c13e804d09b633f42998eeb03e6115414c40118086004460888ff121a304c0468bca8023010c0088217058e096c4238cd70086085c163825b003300240014011842e0042004c663001100460218003058e096c01a88ff172a004400c816a806b010c687803500860b1c12d80458006004622a8010806b010c5c9825b058e000c5bd804508b6006632280098f3e1734004801922f60b1415f88971b86070401a40458fc6006201ec05702d100663cf80090b9a3e948bd4011845a0ce466b40098f3e198c04e91a7009a370c10a8d2f000f0bfc0b44003842e010c16380430006006c02e8163000e077c11783ab042600640a140078022000c004805d02ce058c09f8007008a00f410940458006006c1c980090c8a1ee40128cf519ae0c1c1358047046231a41618e77167a31b40958cde807b010c00b839302821c240c181f70f0a0ebc0a180e102ea17444a58a1313461ce439b860111aa0d42008c5cd0006006c004864500ba001c0b18315034200440ef822f0756084c0a187b9075a012c01e80bd0aba3c2c28f876e802301740b1831503420c44001801b0012191400380110f72007a008c043002e0c540d0847f067a0cfc2e683930306084c1d781431c120724349849b0812134c8d8858b002241e407489190345004612387d68007085c003800900ba04fc0a0870902ce058c00180110f0a084c0c38cf5008a1f8c2f9873102090116021805d000e050409f87850426173400486450e12059c0b1818319ea0c1c01287e304d6050c06b804503d6011c0d4807b0be211cc37d87030b2e2d440c6846d03820ae404484290342024c89480c5090209e4311811d0499024e20b84e71aaa11f2044c017069a338c46c407b8086005c0b3816301ae1c240c1894b1a9a27bc46b860a808f0c1c66b83c70462008c13c4045869e34e439d4023846e08cc8648dcd1aee4582008c043002e000c2e6805d032e001c0048645027e0504384816702c6060c00884f70be618044e2894b1442268c481834f03be07dc1098cd7047a03aa008c0430006001c004805d027e05040b381630022008c109825b004b022467a4023802e1c240fb8faf207e284c2fa894a8023010c001805d000e0024322813f0282059c0b1826b0286035c81f821304b633d466b87e310560e6c727400380ba001c0a0813f001200443c282130efe058c18981a9062a068418880430c8a060c001801f88fe33d466b8307078e345c204823102564322008c04302c60c6418b819702821c240b381ff002213e4133892f003e008c093804704b60c4c0d48315034211fc5f088b304260bbc0fb81228047010c0a08197003e059c300818304d6050c012802304b5009618c8317199a28744d68353208e10d40144023862606a427b8319062207dc18e821302da1ee467a8cd708260a744a08870803f010c18b831903fe059c27c8267125e030c4cd85fd0c0213dc18981a9062a068418885cd0c8a060c43987e301d21fe43998029086e0d4c4d489a71ad6324448181df19ea084c110825f05ea011402382570aaa049c097821b04d605e4916852502a20df2008c04302c622940cb81410e12059c0c1801f00221cd450d8d4b0c16240c34981df013a063c135401182c6059c0a08709003e22940cb87e30022008404e8cf50d26084c30581f71c8900460218313035222940b3818304d6063c30589f5190a1ce4481801103bd007e00b80430626)))) (q (q (ReplayFast.packedGroup 6 0x174401781cf0e2201fc094872f0b9a1eac04b8143009a024c4d889fd144202a40d481090aae145c06b41098a1e14148d891c9046a0584849822681af11fc197809704d618ac3b580f704360e42054c31305a5024e2e887111a7a28ac64a8feb20da033c18b83190b02137c1e74083806a01a40078083172a061c0818be9183a1cbc0178c25008a1c445be878b01122fe450f8647116a294452b8a4f14b234f464a8c91043e363c18b83191ada344c50f8bf902062fa404b8b610a86035c7f5869500ca0f3c1f384dc8107020c0c3809311fe0412049c069006a003c0178045029a024c397809704d623fc09180f503b602f40cd813d01ae1e2c38880a9116a294452b8d3d198a051c6488179198e0c643db8581079d025e99281c9013a11d4242818d05ee05a2017c71d0ffe039413680c5005e24a473b83d9076e118c0e1818c808b01cc3d68045236211b441082de806b01a40078035183a2e545e18115030e2fa40cb8103000a29443d584290112001c5fc8a1f184a191c38888b5029612ec3c589a301ae2df46698b61060e07ac578403580d2003c04b816302ce06840c3812908520c540a08089000e05d40e7807f0ba21c440d184bb14ce035c06180350285025e04b8069030e003c47f8145024e041408e81db017606c418a8007033604f4388897302a227bc4d18a4f145e3d6c45a878b017a33d43f1882101a2033c2368287013a045c2be8386800f1eac2e687ff000e06440e08485060a06343804097830e024e007808988e64c6c044846d10410226239931b034a0642034c0df001d01161838073236204d441081c702de079201ec16f19be135a003c7ff000d00be07289290fb61f640de813b053e1144220803c804b03941cf844908a209ec0e8401f94c2030a007c2170006003c0228186801f00bc3bf800f032e04fc00181410f0a084c0c380250286007c0d4806901120682034c163062604a400284711362320c03d8174803f000c22a800f0252058c001801f034200145368cd7078e0c1c1188e77039e198c034812b0123432408f40898126022200fc32f0cc6007a017c187001e065c017818e80ab11fc0e4810907920152034d31b0b9a335c3dc86bf1b9a103c1dc82eb0301015e048884b04e100be001802f008b0114004402f801e015c0e780e9000611540b1813f025205041af8069042607dc4d78a13143a333c65a89ad142a38cc0e68cd30a2e06a414181a1045a3e3c017850d236208d2034c057001e019c001845500d20684044c067000611541168f8f19ea02240e384750a06143403880c5021501a6183800f028205d40e781630252000c00289b1144224dc10d8663013a1ee40958143023e3cd40d4406780f6000a02bc00308aa003c034809300ae08a40a04057801e04a40b181a108520c5409f800300ce2b2402b821280cf003c09f87090252058c0d08005144205d44208989062a240425581ff000617bc3fb8237042607dc57a80671352268c64284b302963ebc2eb809702a6276c27e41538252058c0d0842905c209940a98182812f2bd44d184b303ee1fdc3fc80051312025c16c81e913323d5c1ed82f5205908de02b8002823f0c1c1e38cdf116609e41c784d10462047c8cc423588fe37d2115cf7902a101a632785db08aa11cc03486ff094e2a0431e41819b2e06a200bc017030103ce00b80f28167005c059421d802e0ba2021c043070508660218394821b005c0864215802e33fa108c0170669081e00b83608153010c0544203802e435a0fcc0170e7d07c600b8e6483db005c89b41db80864caa0ecc0431b91075e0218d0e839b005c12441cb80860f8a0ddc0431049045e02181168367005c17c41b180860f820d1c01705b9067600b857e8337010c97b418f80860b1a0c1c01704e905fe021931e82f7010c9a1417980864d420bbc043079505c600b831e82db005c82b416b808642120a8c017127d052e00b894a828f005c4e2414580862ae209ec043184504c600b88f0825f010c5d541298086060a093c0431725048e0218b5e823b010c5f34119808630a2082c0431835040e0218c3081eb010c5fb40dd8086118206cc0431821034600b87c6819f005c3e240c3802e236205ec04316f502ee0218bc0812f1fe42dd400f842e010c00781d8812b125c4018358801f085c00740358d260272007c043058e010c12d80350006003c22a8056801f000c03d800e8023173466b8ddd01d5003e008800f11fe307401a8bf9012a2944665864b004a2d8204ac00308aa30743f48d95233e13dc044c0430006198c2e68cd719ea009407586190b6e42145848532801f010c01a8c31058e096c04b80030112010c0088c1b0e121e0c55c800317ee025405d8ccb14ae293c6488c55043e35ec4208d5111d623b410d81f308aa18b431380f7114a175c0818bab001e062c66f40978086096c1638011183600d400180971922295c66580bb00f62fda05dc0430c9600945af40978086004412d82c718361e0c01a800305ce145c04b8094815f173467a80eb0fc6037204bc64f0731025602185170022306c384878300062fdc33185cd19ea009407587e316be13dc32587351936332a044c155238633d202bc66319ae469c73b40358086004400191a3006a015c04a82c704b623fc60e8b7d0e12025c5108a51199619140578bf9236a) (q (ReplayFast.packedGroup 6 0x2340018029001200dc02780b5005a23fc5e18bf9143e2d845d6806d006a304a036c003063608a461284150e162df410183d319ae0c1c23290151b8501a63cf8dc3022234bc0b582ff060a01c40b48595132901860018cd7067234c2016c79f00d201fc1728dcc8013000c004802d19e900de014808502ba0c3c019800904d600dc47f8abd178630945be8a1f16c22fa460983c515fa091438581f903ea07bc52883231a7a44b40d78014806f000c1df871b006e03042fc403980061e7c19383bf097200cc3a183650816391c627403380060c9c01980388053085c0c3818f000601b408180bb020a00a405f80bd00c204bc35d8007027901b60c7800311fe2f0c60e8029017e2df43c58061175a0c6c1528be901122fe450f8647116a294464a80071849018601480318062016e00183bf00da071c2368cab02de337a018c003017e016c02680610f56152c41084e9032207f4231850f05fe00c42cc85af10e1018600183bf0f5628441ec8a3480b7000c1df87ab064e056420d4055818e2dda024cd59000500a60c3800300aa00a408280bb0206036407a8783009204bc051864b14b63cd2024c0030052036408287830e12015407a810301760efc020811d03b606c445a8a5114ae293c5158147192212bc10f82070646063c2a580490006041407a87091082051416882e1001627ac15381b103b60184146805a80c3066c09e83f10512067202dc7091082051404e81231a760974421822105ae04c405e80f30d7e33d409e8a231281012628c87b711d63f5a020c003064e0efc78381f308aa198c01380a90c2601bc95740298006015447f890b183a2af45fc8bc318261c243c18029175a01cc18d864b01fe22d45288a57149e051c6488c55043e17642eb8c831c7e0b54237822503ba0bc43b08f0510720102014c00311fe304c60e87830e122f0c02a8bf9031e0efc2a58061143e2fa432388b514a2293c6ca8d3d14c644b40a38207265e13e4014869321f2000c349818d051a0aa43f480ad018500a63c18647116a293c3848207157a13e40d9896d125e29440a3832305a2087c52b8c911a2636549978a591b1e298c69e84ab013a2d84014807900be016c7d987f9085606e402480c30c0604e202fc1e90d2e0052014c4f90c8e00041328f5f00be065406a80491f6600a2030c00311fe304c60e878300aa2fe40c7814916c2192c45a8a511b2a07cc22a80611dbe13dc065c6630c2102a6001866301f1024e331826e80c3000c0f984550316337c1df83271e0e2504655800303e6125c21981ad059a0da202ac01b00c2061c0c78055020a02ec06c811d0126029e0018ccb0c9a028e0278122812704bc0828103149e315416580bd00060f4c239804f263633d4048c06b031901560c38061003623fc60e8be918260154041c00319961934039c04f16c1015647f8bc300c22eb418d8c13183a1e0c00d8be9031e061c5278c5500e631fc5be8c130e122f0c5d6831b14a2051c03480550546335a039cc13183a1c245f48a510636051c3c1846500ab000c609870914a236549978a6308e62af430d805526361a4c0c680c305524e7c216811b16f9019e001847303920f5432d828d0dfd015600184730fd2195c2e6806902aa1c0c02a84cd05190186028818680bb000c2a583bf046201563f189790fd10146001828f0cae38e49658398808f000c2ed864f01e238e40238cdf090e1b444c6852b014e1abc102929e808f000c2a583bf0bb6193c0788051195601bc12880a703c23732021c003041208048bd82fc803f0cb460e401b88aa11cc7c7818e80330cec001c003001f085c0c74005876e062c0b44003801e000c00280430032077c105884f1206065a00cc00f01520016001800f003606ac12a800524e20e240b14005801e006c00181ab01060062001c217001e006c1c9806102c600140a183af0756084c0ef8307000601cc3d68cf5104207640e38cdf0d4e1362001c061000a011c0018163001e050c1d581df075e084c1838cd70cc61ee400f84550255007e007839300360c1c1188090800b061c002804700c205d40a081630252037c04e81670d26174404b81a10852001c0e780e90e2225cc00f400580c2065c0b18129001e006c001805503420014536819f264a017423286bf06be04c2030c0a3001e0ecc149830100c22d8400783b305260c040658061860e003c00d8be1092a072466f86a70b8a1eb400186670c621c145a88894808f003c00d809302c6011c11781df04260eac0308142808f058c007801b072603840a183af0426011c033409381ae028a023c5cd0cae33d404980470e9603aa06bc00f0152006c089839301c20ecc065c8ff024502a61808218812714842928cdf1b2d003e10b800e806f1e5438d8036810707241e48e730106023c244810f0462134c3a883050312032c06e40838f2a1c6c6e181690eee38342e282410a5a223c95c882101b61d4203fc5cd0cae14a415b91fe80d307042e686d51c5d01161d88097008a0704242848302ca06140da827b065e0482022c7951b8601a40e3804480d31e546e1802f008b208444788910b96327a017c46d088205bc0cc400f805e061c00780358f2a1c6c2e683ff05b605a40e084850e0211b40c688211f4900be0c38069010605040cb8163006a003c017835f008a059c109808902ea) (ReplayFast.packedGroup 6 0x304c60e8b6100a630941228afd14a2295c5278a5903ea07bc6ca8c91043e363c39a8d6d09ee13e40478a1f17f2344c0008f5f07ce0334032408f8cae014467e85170805020e0a68be880eb23fc02fc04700e9009e0c3802703e600440278dbd0fd2010c02380571e0622d45288a571b2a324407d873509ee11540654027830e19140f9801108aa03c47c7802701f2071414a8481024d013e0c78187004b004402783d90126017c0e2802480eb117c5f44059814207cc04a80e501da044c15a812480af024c11a82b5023d010e10b81870086011c00880930102016403a826b00ae23fc0c780c1026a287c6098abd183a2d845fc8c25060e06dc23f8bad1c4a03fc0418a4f14b202cc62a821f1b1e02643dc813704363aaa03ac011008601640408093008e015c3f488ff031e04d46098c1d16c20c1c23f864d1c4a22d452880a31b2a145c32b80ae80af0204008809300be063c060830702fa071c4a0805680bf120414f81268087085c0c38217011e36f4008812b00ea032405581eb0126010c02f804711fe063c09a80c118262d845fc847f036e1cdc3258bad1c4a286c6c7800c811f00440508093010204ac03a8ecf028d010e10b80110142061c04080ab01b6010a02fc21711fe061c02f8af280eb043c04d40438c9e010a02fc7e90022042409580ab00ea026a02ac05f002100a6014805480e3125c05c80f7011e01c20a5c0a103e622ba001c35d000505261468002824b049400141478502000a09dc1d3000501d603a80028273056c00141358bca000a07cc0f90005026e04d800282670ddc001408b8116000a096c54b000504ae2588002824f14740014121857a000a05fc0bf000502ae0558002823f0e7400140e381c6000a08dc12d0005045e1ab800281e303c4001411584c6000a089c541000504460ab8002821f2bb4001410b87d6000a035c06b000504269c7800281ef2d1400140f390de000a076d05d000503ae651800281bb419400140db9e0e000a06bced30005031e7408002818727dc00140c19a62000a05dc3bf000502d60768002803300640fd40ad86da000a050c3290005027e2228002812710f40014091889e000a047c20f0005021e106800281030f4c001407d87aa000a023c217008d01e6001804f07b201f2002c18d00060ca4072804f0009011e023818680bf000c194938f01ca013c0c6800587b2004c00284330945013e00180e505420204395905d100609fa023c003002215cc0274011842e00440c740298f0e481a008c1870022011c02f802880230044001806119ea335c8f085970472370a02fc44711fe02f41d2812e80bb04bc1d38122808f061c008802907260214023803300a5011e0088029010a0174023403f80060574034808f0912102c655803f0a02148c0d3404791fe012201dc003064e0384023803b00be023c42885310da2028468f8d770e8601e202fc003064e057a024c0bd0776048a008c011030d008e73b8941112900460018011020a00a40248123077602f405f80d90f060e9c0978307020602ec0a28393046233d466b87e3105639dc09e805f023a193401180f503b61c2403f86c10d8601dc5108d831432086c13c81eb045633341918321142632d407940779b2a321c03b407f8e12389c28d851900ee27f45108a6d0c5228646db813080ef365451581470e6a033c1918321037d008e00183270cae008c20980771a9d017e0498002809300a41c9804880bb00a41c980328093000c019804e80230044014809f002200a41c98033010d00f6001803300b60c9c17f8305038a06340388dc10472132c0b4844b078210e41b340338006152c0e48e73038a1c04231818d23c20c140c94011802200a4019807e8073000c8f093a11a62423c17586aa803b11540f980030cc633d40548251003a0aba019c003009e004600180290726012401c8cf50122000c01988ff060e00a41c9823119ae39dc612882b19ea02fc02e8c1d17f2304c01c8be9143e01245b0864b0f061c245e18abd007a018c2bc85950b1a017c51080110ec61bc410d83c12176353a02fcd3d145644b40a380d109f20c8c190828704ce017a01cc029072600e2051c70914a2295c6ca8c91199a094c3b3406380b6018a024c003060e07244bf803d08c64782019c0290066012404fc8ff088d012601980290092021e47f805396fa0eec5b04033806600a41c9847300a601fe47f8e2480a7000c11f897e8067000c183802907260c9c02380490462104c029803280e7000c02d8307007a018c22583c10872447415e84bf18f5018e1fa800280a7000c03b86228073000c1938063092e014c183850d0c2e01cc1b18279046600e404340738006014c1938063092e143430b82810073123c0d640378f563a0a019c0031642102a014c217030e063c0148035000600dc03f818f030e00a400481db01ea040c05d8033025e05ec027831b0246080c11481d68067036400481db036204740a280850066057405e8177024604f412281f914a2296419183211b2a34f46c780b11bae005400186930066048c0428009036204743cf8145070e08e406a81731b8604cc69780f700e600e203fc187031e00a4016c09f005901e600183bf064e0e3463d86430912325a039c4bd18f500de10b803680df0cac001406d80060f641008764806f063c10b81870052))) (q (q (ReplayFast.packedGroup 5 0x440028055039e03a41af821300ae1e140d482231c6628845138a2b1372073407e828308ca049a008c00100f605d4025814308aa065c0a081a1008206a40778011039e00541dc8a6f144a0b4c00e8212802b1afc7c7401188aa07cc06b80a8801f00040ff400d82520006008804700021dfc0068015003604640e587930e3602f406e80870186003c2ca802501ed006e10b8187001a006c008800d01260054000806102ed005601380150a0d009e006808d031e005610b8187001a006c10b8015000223fc1e24015842e00540c7402581da141401281bb000500960088087001a0444061859501ee028404580010efe079c08b4015842e061c008809300c2003610b8187001a000400a8011018e00a4008809300021dfc02380a1003f01d4012882100de007c16f83d9044e013a012c1c7005d007e38f8036801b0054000800d052200a2006c01500021dfc0088511003e07cc006401f816a038c4108114802b085c00a88ff003e000200ac00101b21e0c0824001842e063c00080150036061a00ac18f030e011c00a8123004e0474326802500ba22d452b8c910206000400880c700f205fa012c027000200940c340278002003e0078010802b000447f8187031e005460e801b808a004200ac8ff008e00040088187018e014c0c780df00be22d45be8b61000a00546128bad04460224527821f18aa2fa455e8bf9143e006a012c0110126011c05d80eb024203cc07381068037026405940158022024c02380b70241003e0f9814b0272038c006c0710c2d000610b8001030d0016002809f003500060c78025004e00040eb813d008e048c007811d0c9a03640158065025e017405e88b514a229646ca81711b1e375c05883b11a7a011c091811d0c9a051407a81db021a00541c3817301aa0032015c011012600ac0214025804a063a013c00f031e009c0008105031e0094081819b001e047406c804700ba029c5288a571b2a324450c817f04360204183827903d6075466640278022024c021847f0269006e05080e501a60012007c00f0276002410b81870002009c10b81030336004408280d9008e048c0a2801b01ea192c02a80bd0092015c1228101025d015604981f308aa013c0958135044e053c0624001842e01540c781870002011c00880a100b20194026806900eb120c0c240658022024c02380a10f4204cc040830702d6000c3a4817d021621447504059830e063c004800080ab00440c780010e46211c2188004809f028405281c5094d010e023801121a608d405d8439056a02b2013c01100aa0162000c217031e061c021804f0fd2009c03a8dbd008e013404188ff16fa) (ReplayFast.packedGroup 4 0x440b38013000a073c074835f002a06a400182130f0a38cc5108c911b2a28ac0b88a71070a3b7406780d103de13e4141800b024e27ac232859f0261000e00280930142020418380c1092a04d43a481c700da03140e287b919ea28a400184a908c6042a00ac0050126028405d82b2802700040088167028204fc38481970342004c0d480ef08e2005410987850446005c0ba85d1042a07c41af8393074605241ad401780020504111813f0f0a11c400b81cf06be39041c983a301c2050a00bc001027e1e14238870900ce050c28989b51922363441585cd02aa4cfc0c640158002065c0d08013035211c4077801102ce050409f8709049e00540e780e906be006c0ba81a30ba228b45378211002e07b40678a13050e0a2c14486c107e225dc4ea8019170a1cea00dc01308e6335c98d8463007100560408149047239dc66b4013801e000400681a10022059c0a0813f0e12065c05d8033002a073c074835f0026084c3c2805102ea09ac2e8807f0d861b0403b8a2114da088449b87b707e2078c4ea8323034605b4516859f196d004e05d803300da014467a801b00c6163400e90592176004a00ec0bb060e08c401981c500e605a200dccf5017600cc035818c802b02ec096805b029208e401e80228023000409f81970282012c03d814302ea)) (q (ReplayFast.packedGroup 3 0x61c00080350005000610b81870002002c0a1800502ce00240ba85d1000e06a410b819700061e7c114830d001a084c026811b074601a403a81a101de11c4101400d800608a40308cd719ea02446e18c6d0471002e03e85cd264a027424d81c4801300b40014007800602ec01d8033010a0bb4026803e800b085c0c380090007085c0c3800b000a000c04980a10f56025c00f4005830e00040d0800502ea000c0cb8141017e084c00381cf06be1c4400581670ba200340d4821d08e2088c0f886bf07464c940a1400d8062000a005c2a50005001e0038002800b061c044800380020084000800d001e050409f8709032e) (ReplayFast.packedGroup 0 0x10b818f042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h45 h58 h59 h64 h100 h112 h122 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2781,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3721,Z873,Z873⟩,⟨Z1455,(R Z4136 u45 45),Z1455,Z1455⟩,Z2132⟩,⟨⟨(R u71 Z301 71),Z2891,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3902,Z1003,Z1003⟩,Z1562,Z2313⟩,⟨⟨Z490,(R u64 Z3266 64),Z490,Z490⟩,⟨Z1200,Z3976,Z1200,Z1200⟩,(R u100 Z1720 100),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u70 Z668 70),Z3500,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1347 u59 59),Z4049,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),Z2648⟩⟩,⟨⟨⟨Z35,Z2801,Z35,Z35⟩,⟨Z905,Z3786,Z905,Z905⟩,⟨Z1481,Z4159,Z1481,Z1481⟩,Z2179⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,(R Z3921 u45 45),Z1048,Z1048⟩,Z1582,(R u112 Z2358 112)⟩,⟨⟨Z524,Z3328,Z524,Z524⟩,⟨(R u57 Z1234 57),Z3994,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1774 100),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z714 71),Z3555,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1382,Z4070,Z1382,Z1382⟩,(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z3833,Z939,Z939⟩,Z1510,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z409 65),(R (R Z3103 u123 123) u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z3940,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1618,Z2399⟩,⟨⟨Z569,Z3382,Z569,Z569⟩,⟨Z1272,Z4012,Z1272,Z1272⟩,(R u100 Z1834 100),Z2570⟩,⟨⟨(R u112 Z775 112),Z3591,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1403,Z4088,Z1403,Z1403⟩,(R u112 (R u100 Z2042 100) 112),Z2704⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2847,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3873,Z978,Z978⟩,Z1532,Z2259⟩,⟨⟨Z453,(R (R (R Z3207 u122 122) u125 125) u128 128),Z453,Z453⟩,⟨(R u71 Z1148 71),Z3958,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1649 1),Z2422⟩,⟨⟨Z616,Z3439,Z616,Z616⟩,⟨Z1309,Z4031,Z1309,Z1309⟩,(R (R Z1874 u5 5) u45 45),(R Z2615 u59 59)⟩,⟨⟨(R u65 Z830 65),Z3644,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1419,Z4118,Z1419,Z1419⟩,(R u121 Z2100 121),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3746,Z882,Z882⟩,⟨Z1460,Z4147,Z1460,Z1460⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 Z309 71),Z2898,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3907,Z1019,Z1019⟩,Z1566,(R Z2323 u125 125)⟩,⟨⟨Z501,(R u64 Z3273 64),Z501,Z501⟩,⟨Z1210,Z3980,Z1210,Z1210⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1370 u123 123),(R Z4054 u45 45),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1938 70),Z2654⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2805,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z3801,Z919,Z919⟩,⟨Z1488,Z4163,Z1488,Z1488⟩,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z370 1),(R u121 Z2942 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3927,Z1057,Z1057⟩,Z1586,Z2362⟩,⟨⟨Z533,Z3337,Z533,Z533⟩,⟨(R u121 Z1249 121),(R Z3998 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1780 100),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z723 71),Z3568,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1386,Z4074,Z1386,Z1386⟩,(R u71 Z1991 71),Z2684⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2834,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z948,Z3840,Z948,Z948⟩,Z1514,Z2227⟩,⟨⟨Z421,(R u57 Z3112 57),Z421,Z421⟩,⟨Z1110,Z3944,Z1110,Z1110⟩,Z1625,(R u112 Z2409 112)⟩,⟨⟨Z576,Z3390,Z576,Z576⟩,⟨Z1290,Z4016,Z1290,Z1290⟩,(R u100 Z1839 100),Z2583⟩,⟨⟨(R u112 Z784 112),Z3599,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1407,(R Z4093 u45 45),Z1407,Z1407⟩,(R u100 Z2049 100),Z2726⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2854,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z3880,Z985,Z985⟩,Z1538,(R u100 Z2263 100)⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨(R u71 Z1155 71),(R Z3962 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1676 65),Z2434⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),Z4035,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1884,(R Z2619 u59 59)⟩,⟨⟨Z840,Z3666,Z840,Z840⟩,⟨Z1423,Z4122,Z1423,Z1423⟩,(R u121 Z2107 121),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3763,Z892,Z892⟩,⟨Z1468,Z4151,Z1468,Z1468⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z313 71),(R Z2907 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3911,Z1032,Z1032⟩,Z1571,(R Z2328 u125 125)⟩,⟨⟨Z507,(R u64 Z3282 64),Z507,Z507⟩,⟨Z1216,Z3984,Z1216,Z1216⟩,(R u100 Z1733 100),(R u57 Z2499 57)⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨(R Z1374 u123 123),Z4060,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1947 70),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3816,Z925,Z925⟩,⟨Z1493,Z4167,Z1493,Z1493⟩,Z2197⟩,⟨⟨(R u1 Z379 1),Z3052,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3931,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u64 Z1597 64),(R u112 Z2367 112)⟩,⟨⟨Z549,Z3352,Z549,Z549⟩,⟨(R u121 Z1257 121),Z4004,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1789,Z2557⟩,⟨⟨(R u71 Z730 71),Z3574,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1390,Z4079,Z1390,Z1390⟩,(R u71 Z1999 71),Z2688⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2838,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3859,Z954,Z954⟩,Z1519,(R u100 Z2251 100)⟩,⟨⟨Z431,Z3158,Z431,Z431⟩,⟨(R u7 Z1122 7),Z3948,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1635 u128 128),(R u112 Z2413 112)⟩,⟨⟨Z580,Z3424,Z580,Z580⟩,⟨(R Z1294 u58 58),Z4021,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z1844 100),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1411,Z4098,Z1411,Z1411⟩,(R u57 Z2067 57),Z2738⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2858,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3884,Z990,Z990⟩,Z1547,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨Z469,(R Z3237 u59 59),Z469,Z469⟩,⟨Z1181,Z3968,Z1181,Z1181⟩,(R u65 Z1684 65),(R u112 Z2468 112)⟩,⟨⟨(R u6 Z647 6),Z3471,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1328,Z4041,Z1328,Z1328⟩,Z1895,Z2632⟩,⟨⟨Z854,Z3708,Z854,Z854⟩,⟨Z1434,Z4127,Z1434,Z1434⟩,Z2118,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3780,Z897,Z897⟩,⟨(R Z1477 u125 125),Z4155,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2911 u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3917,Z1039,Z1039⟩,Z1576,(R (R Z2351 u45 45) u48 48)⟩,⟨⟨Z516,Z3320,Z516,Z516⟩,⟨(R u57 Z1226 57),Z3988,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3546,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1378,Z4064,Z1378,Z1378⟩,Z1952,(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3827,Z931,Z931⟩,Z1502,Z2214⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z3935,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1608,Z2372⟩,⟨⟨Z553,Z3375,Z553,Z553⟩,⟨Z1263,Z4008,Z1263,Z1263⟩,(R u100 Z1828 100),(R Z2565 u58 58)⟩,⟨⟨(R Z763 u48 48),Z3579,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1394,Z4084,Z1394,Z1394⟩,(R u71 Z2004 71),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2843,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z974,Z3863,Z974,Z974⟩,Z1525,(R u112 Z2255 112)⟩,⟨⟨Z440,(R Z3183 u58 58),Z440,Z440⟩,⟨(R u71 Z1139 71),Z3952,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1639 u128 128),(R u112 Z2418 112)⟩,⟨⟨(R Z601 u5 5),Z3433,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1300,Z4026,Z1300,Z1300⟩,(R u100 Z1849 100),Z2598⟩,⟨⟨(R u65 Z821 65),Z3632,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1415,Z4113,Z1415,Z1415⟩,(R u57 Z2080 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2882,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z3898,Z999,Z999⟩,Z1553,Z2304⟩,⟨⟨Z478,(R (R (R Z3260 u123 123) u125 125) u128 128),Z478,Z478⟩,⟨Z1193,Z3972,Z1193,Z1193⟩,Z1701,(R u112 Z2476 112)⟩,⟨⟨Z656,Z3491,Z656,Z656⟩,⟨Z1339,Z4045,Z1339,Z1339⟩,Z1905,(R Z2644 u123 123)⟩,⟨⟨Z863,Z3715,Z863,Z863⟩,⟨Z1448,Z4131,Z1448,Z1448⟩,Z2124,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3722,Z875,Z875⟩,⟨Z1456,(R Z4137 u45 45),Z1456,Z1456⟩,Z2135⟩,⟨⟨(R u71 Z302 71),Z2892,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3904,Z1004,Z1004⟩,Z1563,Z2315⟩,⟨⟨Z493,(R u64 Z3268 64),Z493,Z493⟩,⟨Z1202,Z3977,Z1202,Z1202⟩,(R u100 Z1721 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4050,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2802,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z3787,Z907,Z907⟩,⟨Z1482,Z4160,Z1482,Z1482⟩,Z2183⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3922 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1583,(R u112 Z2359 112)⟩,⟨⟨Z525,Z3331,Z525,Z525⟩,⟨(R u57 Z1235 57),Z3995,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1775 100),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z717 71),Z3563,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1383,Z4071,Z1383,Z1383⟩,(R u7 Z1977 7),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z3835,Z942,Z942⟩,Z1511,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z411 65),(R (R Z3104 u122 122) u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z3941,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1619,Z2401⟩,⟨⟨Z570,Z3384,Z570,Z570⟩,⟨Z1275,Z4013,Z1275,Z1275⟩,(R u100 Z1836 100),Z2571⟩,⟨⟨Z777,Z3593,Z777,Z777⟩,⟨Z1404,Z4089,Z1404,Z1404⟩,(R u100 Z2043 100),Z2707⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2849,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z3874,Z980,Z980⟩,Z1533,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨Z454,(R (R Z3208 u125 125) u128 128),Z454,Z454⟩,⟨(R u71 Z1150 71),Z3959,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1661,Z2424⟩,⟨⟨Z618,Z3441,Z618,Z618⟩,⟨Z1312,Z4032,Z1312,Z1312⟩,(R (R Z1876 u5 5) u45 45),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1420,Z4119,Z1420,Z1420⟩,(R u121 Z2102 121),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3754,Z884,Z884⟩,⟨Z1462,Z4148,Z1462,Z1462⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z310 71),Z2901,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3908,Z1022,Z1022⟩,Z1567,(R Z2325 u125 125)⟩,⟨⟨Z503,(R u64 Z3275 64),Z503,Z503⟩,⟨Z1212,Z3981,Z1212,Z1212⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z677 70),Z3510,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1371 u123 123),Z4057,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1940 70),Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z3803,Z921,Z921⟩,⟨Z1490,Z4164,Z1490,Z1490⟩,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z373 1),(R u121 Z2943 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3928,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1587,Z2363⟩,⟨⟨Z534,Z3339,Z534,Z534⟩,⟨(R u121 Z1251 121),Z4001,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1783,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z726 71),Z3569,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1387,Z4075,Z1387,Z1387⟩,(R u71 Z1993 71),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2835,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z949,Z3841,Z949,Z949⟩,Z1516,Z2233⟩,⟨⟨Z424,(R u57 Z3116 57),Z424,Z424⟩,⟨(R u7 Z1116 7),Z3945,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1627,(R u112 Z2410 112)⟩,⟨⟨Z577,Z3408,Z577,Z577⟩,⟨(R Z1291 u58 58),Z4017,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1840 100),Z2586⟩,⟨⟨Z786,Z3602,Z786,Z786⟩,⟨Z1408,Z4095,Z1408,Z1408⟩,(R u112 Z2051 112),Z2729⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2855,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3881,Z986,Z986⟩,Z1541,(R u100 Z2264 100)⟩,⟨⟨Z463,(R u64 Z3219 64),Z463,Z463⟩,⟨(R u71 Z1156 71),Z3965,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1679 65),(R u112 Z2462 112)⟩,⟨⟨(R Z628 u69 69),Z3454,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4037,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1886,(R Z2620 u59 59)⟩,⟨⟨Z845,Z3670,Z845,Z845⟩,⟨Z1425,(R Z4123 u45 45),Z1425,Z1425⟩,(R u121 Z2109 121),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3775,Z894,Z894⟩,⟨Z1471,Z4152,Z1471,Z1471⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3912,Z1034,Z1034⟩,Z1572,Z2329⟩,⟨⟨Z510,Z3317,Z510,Z510⟩,⟨(R u57 Z1220 57),Z3985,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,Z4061,Z1375,Z1375⟩,(R u70 Z1949 70),Z2665⟩⟩,⟨⟨⟨Z88,Z2812,Z88,Z88⟩,⟨Z926,Z3817,Z926,Z926⟩,Z1494,Z2200⟩,⟨⟨Z391,(R u64 Z3069 64),Z391,Z391⟩,⟨(R u70 Z1086 70),Z3932,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1601,(R u112 Z2368 112)⟩,⟨⟨Z550,Z3353,Z550,Z550⟩,⟨(R u121 Z1258 121),Z4005,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1798,Z2560⟩,⟨⟨(R u71 Z732 71),Z3575,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1391,Z4080,Z1391,Z1391⟩,(R u71 Z2000 71),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2839,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,Z3860,Z955,Z955⟩,Z1520,Z2252⟩,⟨⟨Z433,(R u64 Z3172 64),Z433,Z433⟩,⟨(R u7 Z1124 7),Z3949,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1636 u128 128),(R u112 Z2414 112)⟩,⟨⟨Z583,Z3425,Z583,Z583⟩,⟨(R Z1295 u58 58),Z4022,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z1846 100),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3617,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,(R u57 Z2072 57),Z2739⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2859,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3895,Z991,Z991⟩,Z1549,(R u112 Z2268 112)⟩,⟨⟨Z471,Z3257,Z471,Z471⟩,⟨Z1184,Z3969,Z1184,Z1184⟩,(R u65 Z1685 65),(R u112 Z2470 112)⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1330,Z4042,Z1330,Z1330⟩,(R Z1900 u69 69),Z2639⟩,⟨⟨Z856,Z3710,Z856,Z856⟩,⟨Z1436,Z4128,Z1436,Z1436⟩,Z2119,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2796,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3782,Z898,Z898⟩,⟨(R Z1478 u125 125),Z4156,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2923 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3918,Z1041,Z1041⟩,Z1578,(R (R Z2353 u45 45) u48 48)⟩,⟨⟨Z519,Z3321,Z519,Z519⟩,⟨(R u57 Z1229 57),Z3989,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1763,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z703 7),Z3547,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1379,Z4066,Z1379,Z1379⟩,Z1958,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z3828,Z933,Z933⟩,Z1505,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z3936,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1614,Z2374⟩,⟨⟨Z554,Z3376,Z554,Z554⟩,⟨Z1269,Z4009,Z1269,Z1269⟩,(R u100 Z1831 100),(R Z2566 u58 58)⟩,⟨⟨(R u112 Z769 112),Z3581,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1395,Z4085,Z1395,Z1395⟩,Z2005,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2844,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,Z3864,Z975,Z975⟩,Z1526,(R u112 Z2256 112)⟩,⟨⟨Z448,Z3204,Z448,Z448⟩,⟨(R u71 Z1142 71),Z3953,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1640,Z2419⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3434,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1301,Z4028,Z1301,Z1301⟩,(R u100 Z1850 100),Z2601⟩,⟨⟨(R u65 Z824 65),Z3633,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1416,(R Z4114 u45 45),Z1416,Z1416⟩,(R u121 Z2093 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2886,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3899,Z1000,Z1000⟩,Z1555,Z2306⟩,⟨⟨Z480,(R (R Z3262 u123 123) u128 128),Z480,Z480⟩,⟨Z1194,Z3973,Z1194,Z1194⟩,Z1710,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u70 Z661 70),Z3493,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1344 u59 59),Z4046,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1912 6),(R Z2645 u123 123)⟩,⟨⟨Z866,Z3716,Z866,Z866⟩,⟨Z1450,(R Z4133 u45 45),Z1450,Z1450⟩,Z2126,Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z876,Z3724,Z876,Z876⟩,⟨Z1457,(R Z4138 u45 45),Z1457,Z1457⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z303 71),Z2895,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1008,Z3905,Z1008,Z1008⟩,Z1564,Z2317⟩,⟨⟨Z495,(R u64 Z3269 64),Z495,Z495⟩,⟨Z1204,Z3978,Z1204,Z1204⟩,(R u100 Z1722 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1349,Z4052,Z1349,Z1349⟩,(R u6 Z1925 6),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2803,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z3789,Z913,Z913⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,Z2185⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3925,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1584,Z2360⟩,⟨⟨Z526,Z3333,Z526,Z526⟩,⟨Z1237,Z3996,Z1237,Z1237⟩,(R u100 Z1777 100),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z720 71),Z3564,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1384,Z4072,Z1384,Z1384⟩,(R u7 Z1978 7),Z2682⟩⟩,⟨⟨⟨Z141,Z2830,Z141,Z141⟩,⟨Z945,Z3837,Z945,Z945⟩,Z1512,Z2223⟩,⟨⟨(R u65 Z412 65),(R u57 Z3106 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z3942,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1621,(R (R Z2404 u45 45) u48 48)⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨Z1277,Z4014,Z1277,Z1277⟩,(R u100 Z1837 100),Z2577⟩,⟨⟨(R u112 Z778 112),Z3596,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1405,Z4091,Z1405,Z1405⟩,(R u112 Z2045 112),Z2721⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2850,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3875,Z981,Z981⟩,Z1534,(R u112 Z2261 112)⟩,⟨⟨Z457,(R (R Z3209 u122 122) u125 125),Z457,Z457⟩,⟨(R u71 Z1152 71),Z3960,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1670 65),Z2425⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4033,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1880,Z2617⟩,⟨⟨(R u65 Z834 65),Z3663,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,(R u121 Z2104 121),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3756,Z886,Z886⟩,⟨Z1465,Z4149,Z1465,Z1465⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z311 71),Z2904,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3909,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1569,(R Z2326 u125 125)⟩,⟨⟨Z504,(R u64 Z3277 64),Z504,Z504⟩,⟨Z1213,Z3982,Z1213,Z1213⟩,(R u100 Z1730 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z679 70),Z3512,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1372 u123 123),Z4058,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1941 70),Z2658⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2807,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z922,Z3805,Z922,Z922⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,(R Z2195 u59 59)⟩,⟨⟨(R u1 Z376 1),(R u121 Z2944 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z3929,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1589,Z2365⟩,⟨⟨Z537,Z3341,Z537,Z537⟩,⟨(R u121 Z1252 121),Z4002,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1784,Z2537⟩,⟨⟨(R u71 Z727 71),Z3570,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1388,Z4076,Z1388,Z1388⟩,(R u71 Z1994 71),Z2686⟩⟩,⟨⟨⟨Z188,Z2836,Z188,Z188⟩,⟨Z950,Z3854,Z950,Z950⟩,Z1517,Z2239⟩,⟨⟨Z425,(R u57 Z3118 57),Z425,Z425⟩,⟨(R u7 Z1118 7),Z3946,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1630,(R u112 Z2411 112)⟩,⟨⟨Z578,Z3410,Z578,Z578⟩,⟨(R Z1292 u58 58),Z4018,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u100 Z1841 100),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3609,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1409,Z4096,Z1409,Z1409⟩,(R u112 (R u100 Z2054 100) 112),Z2730⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2856,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3882,Z988,Z988⟩,Z1545,Z2265⟩,⟨⟨Z466,(R u64 Z3220 64),Z466,Z466⟩,⟨Z1158,Z3966,Z1158,Z1158⟩,(R u65 Z1681 65),(R u112 Z2463 112)⟩,⟨⟨Z633,Z3469,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4038,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1889,Z2623⟩,⟨⟨Z847,Z3689,Z847,Z847⟩,⟨Z1426,Z4125,Z1426,Z1426⟩,Z2112,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3776,Z895,Z895⟩,⟨Z1475,Z4153,Z1475,Z1475⟩,(R Z2167 u122 122)⟩,⟨⟨Z315,(R Z2909 u128 128),Z315,Z315⟩,⟨Z1035,Z3913,Z1035,Z1035⟩,Z1573,Z2346⟩,⟨⟨Z512,Z3318,Z512,Z512⟩,⟨(R u57 Z1223 57),Z3986,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z695 7),Z3522,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,Z4062,Z1376,Z1376⟩,(R u70 Z1950 70),Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2813,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3823,Z928,Z928⟩,Z1499,Z2203⟩,⟨⟨(R u65 Z396 65),(R (R Z3076 u58 58) u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3933,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u64 Z1603 64),(R u112 Z2369 112)⟩,⟨⟨Z551,Z3372,Z551,Z551⟩,⟨(R u121 Z1260 121),Z4006,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1826 100),(R Z2562 u58 58)⟩,⟨⟨Z735,Z3577,Z735,Z735⟩,⟨Z1392,(R Z4081 u45 45),Z1392,Z1392⟩,(R u71 Z2002 71),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2840,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3861,Z972,Z972⟩,Z1522,Z2253⟩,⟨⟨Z434,(R u64 Z3173 64),Z434,Z434⟩,⟨(R u7 Z1127 7),Z3950,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1637 u128 128),(R u112 Z2415 112)⟩,⟨⟨Z586,Z3427,Z586,Z586⟩,⟨Z1296,(R Z4023 u45 45),Z1296,Z1296⟩,(R u100 Z1847 100),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3620,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1413,Z4100,Z1413,Z1413⟩,(R u57 Z2074 57),Z2742⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z2861 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3896,Z992,Z992⟩,Z1550,(R u100 Z2269 100)⟩,⟨⟨Z472,(R (R (R Z3258 u123 123) u125 125) u128 128),Z472,Z472⟩,⟨Z1187,Z3970,Z1187,Z1187⟩,Z1687,(R u112 Z2472 112)⟩,⟨⟨(R u6 Z650 6),Z3479,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1334,Z4043,Z1334,Z1334⟩,(R Z1901 u69 69),(R Z2641 u123 123)⟩,⟨⟨Z858,Z3712,Z858,Z858⟩,⟨Z1439,Z4129,Z1439,Z1439⟩,Z2121,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3783,Z902,Z902⟩,⟨(R Z1479 u125 125),Z4157,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2172⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2924 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3919,Z1043,Z1043⟩,Z1579,(R u112 Z2356 112)⟩,⟨⟨Z521,Z3324,Z521,Z521⟩,⟨(R u57 Z1231 57),Z3990,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1768 u36 36),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z704 7),Z3548,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1380,Z4067,Z1380,Z1380⟩,(R u7 Z1971 7),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3829,Z935,Z935⟩,Z1508,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3937,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1615,Z2380⟩,⟨⟨Z559,Z3378,Z559,Z559⟩,⟨Z1270,Z4010,Z1270,Z1270⟩,(R u100 Z1832 100),(R Z2567 u58 58)⟩,⟨⟨Z771,Z3582,Z771,Z771⟩,⟨Z1400,Z4086,Z1400,Z1400⟩,(R (R Z2033 u36 36) u48 48),Z2695⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2845,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3866,Z976,Z976⟩,Z1528,(R u100 Z2257 100)⟩,⟨⟨Z450,(R (R (R Z3205 u122 122) u125 125) u128 128),Z450,Z450⟩,⟨(R u71 Z1144 71),Z3954,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1644 1),Z2420⟩,⟨⟨Z607,Z3436,Z607,Z607⟩,⟨Z1303,Z4029,Z1303,Z1303⟩,(R u100 Z1851 100),Z2604⟩,⟨⟨(R u65 Z826 65),Z3641,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1417,Z4116,Z1417,Z1417⟩,(R u121 Z2096 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2888,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z3900,Z1001,Z1001⟩,Z1558,Z2307⟩,⟨⟨Z481,(R (R Z3263 u123 123) u125 125),Z481,Z481⟩,⟨Z1196,Z3974,Z1196,Z1196⟩,(R Z1715 u36 36),(R u112 Z2483 112)⟩,⟨⟨(R u70 Z664 70),Z3496,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1345 u59 59),Z4047,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1914 6),(R Z2646 u123 123)⟩,⟨⟨Z868,Z3718,Z868,Z868⟩,⟨Z1451,(R Z4134 u45 45),Z1451,Z1451⟩,Z2128,Z2777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3743,Z880,Z880⟩,⟨Z1459,(R Z4139 u45 45),Z1459,Z1459⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z308 71),Z2897,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3906,Z1013,Z1013⟩,Z1565,Z2320⟩,⟨⟨Z500,(R u64 Z3271 64),Z500,Z500⟩,⟨Z1207,Z3979,Z1207,Z1207⟩,Z1724,Z2488⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z4053,Z1365,Z1365⟩,(R u70 Z1935 70),Z2652⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2804,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z3792,Z916,Z916⟩,⟨Z1487,Z4162,Z1487,Z1487⟩,(R Z2191 u59 59)⟩,⟨⟨Z368,(R (R (R u57 Z2929 57) u58 58) u59 59),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3926,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1585,Z2361⟩,⟨⟨Z527,Z3335,Z527,Z527⟩,⟨(R u121 Z1246 121),(R Z3997 u45 45),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1778 100),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z721 71),Z3566,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,Z4073,Z1385,Z1385⟩,(R u71 Z1988 71),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2833,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z947,Z3839,Z947,Z947⟩,Z1513,Z2226⟩,⟨⟨Z417,(R u57 Z3110 57),Z417,Z417⟩,⟨Z1105,Z3943,Z1105,Z1105⟩,Z1624,(R (R Z2406 u45 45) u48 48)⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨Z1283,Z4015,Z1283,Z1283⟩,(R u100 Z1838 100),Z2579⟩,⟨⟨(R u112 Z781 112),Z3598,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1406,Z4092,Z1406,Z1406⟩,(R u112 (R u100 Z2048 100) 112),Z2722⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2853,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z3876,Z984,Z984⟩,Z1535,(R u112 Z2262 112)⟩,⟨⟨Z459,(R (R Z3210 u122 122) u128 128),Z459,Z459⟩,⟨(R u71 Z1153 71),(R Z3961 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1673 65),Z2427⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4034,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1883,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z835 65),Z3665,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1422,Z4121,Z1422,Z1422⟩,(R u121 Z2106 121),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3757,Z889,Z889⟩,⟨Z1466,Z4150,Z1466,Z1466⟩,Z2161⟩,⟨⟨(R u71 Z312 71),(R Z2906 u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3910,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1570,(R Z2327 u125 125)⟩,⟨⟨Z506,(R u64 Z3279 64),Z506,Z506⟩,⟨Z1215,Z3983,Z1215,Z1215⟩,(R u100 Z1731 100),(R u57 Z2497 57)⟩,⟨⟨Z682,Z3515,Z682,Z682⟩,⟨(R Z1373 u123 123),Z4059,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2808,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z3806,Z924,Z924⟩,⟨Z1492,Z4166,Z1492,Z1492⟩,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3930,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1595,(R u112 Z2366 112)⟩,⟨⟨Z545,Z3351,Z545,Z545⟩,⟨(R u121 Z1255 121),Z4003,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1786,Z2541⟩,⟨⟨(R u71 Z729 71),Z3572,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1389,Z4077,Z1389,Z1389⟩,(R u71 Z1997 71),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2837,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3858,Z951,Z951⟩,Z1518,(R u112 Z2250 112)⟩,⟨⟨Z428,(R u57 Z3123 57),Z428,Z428⟩,⟨(R u7 Z1120 7),Z3947,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1634,(R u112 Z2412 112)⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,⟨(R Z1293 u58 58),Z4019,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z1842 100),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3610,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1410,Z4097,Z1410,Z1410⟩,Z2064,Z2736⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2857,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3883,Z989,Z989⟩,Z1546,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z468,Z3231,Z468,Z468⟩,⟨Z1163,Z3967,Z1163,Z1163⟩,(R u65 Z1682 65),(R u112 Z2465 112)⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,(R Z4039 u45 45),Z1322,Z1322⟩,Z1892,Z2627⟩,⟨⟨Z849,Z3707,Z849,Z849⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,Z2117,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3778,Z896,Z896⟩,⟨(R Z1476 u125 125),Z4154,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2910 u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3914,Z1037,Z1037⟩,Z1575,Z2348⟩,⟨⟨Z513,Z3319,Z513,Z513⟩,⟨(R u57 Z1225 57),Z3987,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,Z4063,Z1377,Z1377⟩,(R u70 Z1951 70),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z3825,Z929,Z929⟩,Z1500,Z2209⟩,⟨⟨(R u65 Z399 65),Z3098,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3934,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u64 Z1607 64),(R u112 Z2371 112)⟩,⟨⟨Z552,Z3373,Z552,Z552⟩,⟨(R u121 Z1261 121),Z4007,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1827 100),(R Z2563 u58 58)⟩,⟨⟨Z739,Z3578,Z739,Z739⟩,⟨Z1393,Z4083,Z1393,Z1393⟩,(R u71 Z2003 71),Z2691⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2841,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3862,Z973,Z973⟩,Z1523,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨Z437,(R u64 Z3174 64),Z437,Z437⟩,⟨(R u7 Z1129 7),Z3951,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1638 u128 128),(R u112 Z2416 112)⟩,⟨⟨Z592,Z3432,Z592,Z592⟩,⟨Z1298,Z4025,Z1298,Z1298⟩,(R u100 Z1848 100),Z2594⟩,⟨⟨Z814,Z3629,Z814,Z814⟩,⟨Z1414,Z4101,Z1414,Z1414⟩,(R u57 Z2078 57),Z2745⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z2870 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3897,Z998,Z998⟩,Z1552,Z2303⟩,⟨⟨Z474,(R (R (R Z3259 u123 123) u125 125) u128 128),Z474,Z474⟩,⟨Z1191,Z3971,Z1191,Z1191⟩,Z1693,(R u112 Z2474 112)⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1336,Z4044,Z1336,Z1336⟩,(R Z1902 u69 69),(R Z2642 u123 123)⟩,⟨⟨Z860,Z3713,Z860,Z860⟩,⟨Z1445,Z4130,Z1445,Z1445⟩,Z2122,Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2800,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z3784,Z903,Z903⟩,⟨(R Z1480 u125 125),Z4158,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2175⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2925 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3920,Z1045,Z1045⟩,Z1581,(R u112 Z2357 112)⟩,⟨⟨Z522,Z3327,Z522,Z522⟩,⟨(R u57 Z1232 57),Z3993,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1773 100),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z706 7),Z3551,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1381,(R Z4068 u45 45),Z1381,Z1381⟩,(R u7 Z1973 7),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3830,Z937,Z937⟩,Z1509,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z408 65),(R (R Z3102 u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z3938,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1616,Z2382⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨Z1271,Z4011,Z1271,Z1271⟩,(R u100 Z1833 100),Z2568⟩,⟨⟨(R u112 Z772 112),Z3589,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1402,Z4087,Z1402,Z1402⟩,(R u100 Z2038 100),Z2700⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2846,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z3868,Z977,Z977⟩,Z1531,(R u100 Z2258 100)⟩,⟨⟨Z451,(R (R (R Z3206 u122 122) u125 125) u128 128),Z451,Z451⟩,⟨(R u71 Z1146 71),Z3957,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),Z2421⟩,⟨⟨Z610,Z3437,Z610,Z610⟩,⟨Z1306,Z4030,Z1306,Z1306⟩,Z1852,Z2610⟩,⟨⟨(R u65 Z828 65),Z3642,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1418,Z4117,Z1418,Z1418⟩,(R u121 Z2098 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2889,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3901,Z1002,Z1002⟩,Z1561,Z2311⟩,⟨⟨Z484,(R u64 Z3265 64),Z484,Z484⟩,⟨Z1198,Z3975,Z1198,Z1198⟩,(R Z1716 u36 36),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1346 u59 59),Z4048,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),Z2647⟩,⟨⟨Z872,Z3719,Z872,Z872⟩,⟨Z1453,(R Z4135 u45 45),Z1453,Z1453⟩,Z2130,Z2780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
