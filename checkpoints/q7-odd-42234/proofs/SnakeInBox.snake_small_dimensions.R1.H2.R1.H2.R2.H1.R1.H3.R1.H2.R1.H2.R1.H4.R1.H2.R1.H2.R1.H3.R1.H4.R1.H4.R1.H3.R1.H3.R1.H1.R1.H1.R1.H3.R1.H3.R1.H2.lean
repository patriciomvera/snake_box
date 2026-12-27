import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 572024230804963390) (lf 548869) (lf 548869)) (lf 129204361732267) (lf 918844288368394372) (lf 15504023779)) (node (node (lf 663569) (lf 10201636888) (lf 663569) (lf 663569)) (lf 12282405043) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 7969822190145161576596) (lf 688145) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864792845495992472) (lf 51133264076821) (lf 69826572574827)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 68725718605901) (lf 974947))) (node (node (node (lf 565253) (lf 17249067249) (lf 565253) (lf 565253)) (lf 11879686315) (lf 118211393151171) (lf 4280113054993776934948)) (node (node (lf 7748434236364146507923) (lf 15704563818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4279896855820162596884) (lf 15906513101) (lf 130307900334283)) (node (node (lf 981871590655615122) (lf 17046839422) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751548590) (lf 69825364418639) (lf 8389566517))) (node (node (node (lf 7379382255801213173892) (lf 3260685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 3837319128084159971336) (lf 1892455)) (node (node (lf 87421443301523) (lf 13422362631) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091763) (lf 16040714443) (lf 59930565189709)) (node (node (lf 8117414157133615939732) (lf 102266661453876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 48934106505241) (lf 9372022478413690945710)) (node (node (lf 15503581351) (lf 126458199326806) (lf 15503581351) (lf 15503581351)) (lf 106115691323553) (lf 140202699612319) (lf 64878971519032))) (node (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (lf 11216124835161333661712) (lf 128107132035209) (lf 1071984270166999206)) (node (node (lf 48930482233365) (lf 16912449543) (lf 48930482233365) (lf 48930482233365)) (lf 4362543159) (lf 16174948553) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401632412) (lf 121510733439179) (lf 141303419347121)) (node (node (lf 15637733513) (lf 128658296356966) (lf 15637733513) (lf 15637733513)) (lf 13624713411) (lf 14832771233) (lf 563017031416119388)))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 1026932878649892996) (lf 15772475619)) (node (node (lf 1712273) (lf 12885426181) (lf 1712273) (lf 1712273)) (lf 12550856883) (lf 1053955576194228418) (lf 16175145191)) (node (node (lf 1269787) (lf 14630920282) (lf 1269787) (lf 1269787)) (lf 105016045559987) (lf 4280040988602572242964) (lf 69826572574767)) (node (node (lf 15235080355) (lf 12885590080) (lf 15235080355) (lf 15235080355)) (lf 106115691372703) (lf 16980353243) (lf 1007667))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 7896134315035445444742) (lf 128108474425541)) (node (node (lf 46732801187861) (lf 17046741118) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 131407411962027)) (node (node (lf 4093911069) (lf 105563317338136) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 118211661586583) (lf 140203773485287)) (node (node (lf 15369412773) (lf 138551887888456) (lf 15369412773) (lf 15369412773)) (lf 9371806279240076607646) (lf 14967070927) (lf 1040503))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 128106595147973) (lf 4353927054535982596166)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 5973286937) (lf 508967238281003056)) (node (node (lf 127005875298467) (lf 139652339056726) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171361) (lf 14967087321) (lf 63778654453816))) (node (node (node (lf 1433745) (lf 3277145) (lf 1433745) (lf 1433745)) (lf 12953460911) (lf 8560262138234951729288) (lf 1071983720075411622)) (node (node (lf 88520954929301) (lf 10200743953) (lf 88520954929301) (lf 88520954929301)) (lf 3825639449) (lf 6107603027) (lf 139104396091597)) (node (node (lf 106113677910169) (lf 128655075131446) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 122610245066907) (lf 132506789224625)) (node (node (lf 15637880997) (lf 131957099724906) (lf 15637880997) (lf 15637880997)) (lf 14161600707) (lf 17248690337) (lf 563013732344234044)))) (node (node (node (node (lf 1597575) (lf 140754603065566) (lf 1597575) (lf 1597575)) (lf 837765199746654370) (lf 56630687883331) (lf 15772442787)) (node (node (lf 10403094675) (lf 1089620) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 5436448837) (lf 15638241481)) (node (node (lf 102814874558611) (lf 15436226662) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 52232775721031) (lf 69826438291535)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 16980353229) (lf 1728691))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (lf 15906218149) (lf 8486466157489704943750) (lf 130307766132901)) (node (node (lf 99516339658901) (lf 12080021511) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 12684861595) (lf 119856968712216) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 972895731106496662) (lf 140203773485231)) (node (node (lf 56628540137507) (lf 15301640276) (lf 56628540137507) (lf 56628540137507)) (lf 292768064398032928) (lf 17114587351) (lf 8523800679))) (node (node (node (lf 1286277) (lf 3227927) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 128107668906183) (lf 4353927053985891008550)) (node (node (lf 118209782145171) (lf 15301640199) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 114912858317001) (lf 132507057873125)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 119311441666201) (lf 132507192107217)) (node (node (lf 12416508069) (lf 131956025983066) (lf 12416508069) (lf 12416508069)) (lf 141300197728417) (lf 14967054545) (lf 8389615675))) (node (node (node (lf 1695879) (lf 3342687) (lf 1695879) (lf 1695879)) (lf 16174686381) (lf 12175256455500821782594) (lf 57731273498697)) (node (node (lf 101715631349911) (lf 12214255633) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 6107586579) (lf 9298240007368016167116)) (node (node (lf 10805813401) (lf 105565599039546) (lf 10805813401) (lf 10805813401)) (lf 69823350956079) (lf 999920078253867162) (lf 8892402629997261095088)) (node (node (lf 1044936280432230564) (lf 139654083887216) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1613893) (lf 1153043565163184288) (lf 140754468831452)))) (node (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 127007083520195) (lf 59930430971941)) (node (node (lf 12013723795) (lf 15301910628) (lf 12013723795) (lf 12013723795)) (lf 29140480991253) (lf 14832738507) (lf 4501501009324950700106)) (node (node (lf 120407194820755) (lf 16107315312) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 4353827965996922093590) (lf 140203907735787)) (node (node (lf 11611185315) (lf 139650862661696) (lf 11611185315) (lf 11611185315)) (lf 140200551866527) (lf 69825364451415) (lf 958549))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 48933703852103) (lf 1062977070778040484)) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (lf 4353710855362368126998) (lf 14966989007) (lf 1941613)) (node (node (lf 14832378013) (lf 131951596797976) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 48934106603593) (lf 9372026984762366017710)) (node (node (lf 11745419427) (lf 16912449620) (lf 11745419427) (lf 11745419427)) (lf 106115691421857) (lf 122610245099727) (lf 7986798647))) (node (node (node (lf 1679517) (lf 3195173) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 128107132035269) (lf 128108608413863)) (node (node (lf 7896026202252887867526) (lf 15704342535) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953558581) (lf 16174948559) (lf 139104127639781)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 52233044189259) (lf 132507191877809)) (node (node (lf 11879637129) (lf 128658162139236) (lf 11879637129) (lf 11879637129)) (lf 9445602264933595480224) (lf 14966988961) (lf 8255266907))) (node (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 120410282221763) (lf 7584161893)) (node (node (lf 101715631349909) (lf 12885426193) (lf 101715631349909) (lf 101715631349909)) (lf 12953526453) (lf 14698569923) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 1810525) (lf 974965)) (node (lf 1044936280432214152) (lf 112713432342723) (lf 6913040483) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286739) (lf 572024230268092478) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 8412634141899923931268) (lf 15772459235)) (node (node (lf 1187977) (lf 12080685108) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 129207314800843) (lf 128108608659657)) (node (node (lf 7969822186296669536392) (lf 1187924) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 48933972254741) (lf 69826572574823)) (node (node (lf 15235063971) (lf 138550948364346) (lf 15235063971) (lf 15235063971)) (lf 106115691405471) (lf 68725718605853) (lf 974899))) (node (node (node (lf 1122437) (lf 141304358904001) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 127007486173379) (lf 4280131069392286416932)) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (lf 99517816152213) (lf 14832738501) (lf 130307900334251)) (node (node (lf 981886983818403986) (lf 98966247473176) (lf 981886983818403986) (lf 981886983818403986)) (lf 846779546229620890) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751548574) (lf 69825364418591) (lf 7852564565))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (lf 7449600047) (lf 3837319128084159954952) (lf 61029942616103)) (node (node (lf 100615582834835) (lf 13422878792) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 14966972615) (lf 59930565189677)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 5973401625) (lf 1974385)) (node (node (lf 15503646887) (lf 128657222615126) (lf 15503646887) (lf 15503646887)) (lf 141300197744817) (lf 140202699579599) (lf 64878971387960))) (node (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (lf 11879702701) (lf 8560262142083443769540) (lf 8781695141208057757862)) (node (node (lf 3246879172297385738248) (lf 16912539772) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825655833) (lf 8855378520966094717072) (lf 139104396091621)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 121510733439131) (lf 132507057660081)) (node (node (lf 12416589989) (lf 131956831289446) (lf 12416589989) (lf 12416589989)) (lf 14161584323) (lf 17248788641) (lf 563017031416119356)))) (node (node (node (node (lf 1597573) (lf 141304358887615) (lf 1597573) (lf 1597573)) (lf 129204361715875) (lf 1630279) (lf 15504007363)) (node (node (lf 1204243) (lf 12885991488) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 1053962173398221003) (lf 15638257865)) (node (node (lf 50031738740763) (lf 15301640209) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 4280059003001081724948) (lf 69826438324327)) (node (node (lf 12013887651) (lf 117660629778496) (lf 12013887651) (lf 12013887651)) (lf 140200686117047) (lf 14832853149) (lf 4501537042519412064306))) (node (node (node (lf 73735) (lf 17249050817) (lf 73735) (lf 73735)) (lf 12685025453) (lf 8486430125394151096454) (lf 128108474425509)) (node (node (lf 86321931657363) (lf 1187975) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 1695823) (lf 131407411765419)) (node (node (lf 6241624093) (lf 109961363914776) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 122609976533143) (lf 131407411994831)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 17114587355) (lf 974951))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 110514274869385) (lf 4353927054535982596134)) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 1712209) (lf 68727060930605)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 12691760790363645214744) (lf 508967238012370992)) (node (node (lf 127005875364007) (lf 125358956118106) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728441) (lf 14967087313) (lf 8523849851))) (node (node (node (lf 1695889) (lf 3342681) (lf 1695889) (lf 1695889)) (lf 16174686383) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 84122774184073) (lf 10201735192) (lf 84122774184073) (lf 84122774184073)) (lf 4362543129) (lf 5704933395) (lf 139104396091565)) (node (node (lf 10805829785) (lf 131953610063926) (lf 10805829785) (lf 10805829785)) (lf 35738356244511) (lf 122610245001371) (lf 141303419117745)) (node (node (lf 15637717129) (lf 138554169589866) (lf 15637717129) (lf 15637717129)) (lf 15235342531) (lf 1153043565163249872) (lf 141304224653533)))) (node (node (node (node (lf 1335443) (lf 140754603065534) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 56630687948871) (lf 8634112179769926238370)) (node (node (lf 12013707411) (lf 14362386518) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 6241787981) (lf 16175145161)) (node (node (lf 120407060603027) (lf 15704342545) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 48934106488855) (lf 69826438291503)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (lf 105015911309471) (lf 16980353181) (lf 15168323762))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 1646665) (lf 128108474179749)) (node (node (lf 702645114753925252) (lf 12080701492) (lf 702645114753925252) (lf 702645114753925252)) (lf 1499191) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 125354526933016) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 999917878962077846) (lf 140203773452495)) (node (node (lf 56628540203047) (lf 15435874388) (lf 56628540203047) (lf 56628540203047)) (lf 292766964886405152) (lf 14967038111) (lf 8523800663))) (node (node (node (lf 1417349) (lf 3277079) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 119310502125705) (lf 128108608643271)) (node (node (lf 118209782210711) (lf 15301927012) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 14027448525) (lf 139104396091627)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 14564270233) (lf 132507192107185)) (node (node (lf 11208532105) (lf 138553095848026) (lf 11208532105) (lf 11208532105)) (lf 7121298999747529801888) (lf 17248805081) (lf 8523833451))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 113813212455107) (lf 7584161895)) (node (node (lf 119307280507017) (lf 12215001142) (lf 119307280507017) (lf 119307280507017)) (lf 12953526455) (lf 14698602707) (lf 9298240007368016167084)) (node (node (lf 12953329821) (lf 109963645616186) (lf 12953329821) (lf 12953329821)) (lf 69823350956063) (lf 999920078253801626) (lf 9445818464107209818288)) (node (node (lf 1044931881714614408) (lf 139654889193596) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 55531042021443) (lf 1153043564894748832) (lf 140754468831420)))) (node (node (node (node (lf 73733) (lf 141304359002353) (lf 73733) (lf 73733)) (lf 4094009387) (lf 118211393167559) (lf 4280131071041755430980)) (node (node (lf 14161207443) (lf 15435874309) (lf 14161207443) (lf 14161207443)) (lf 31339638464533) (lf 15906480331) (lf 4501501009324950700074)) (node (node (lf 120409073901723) (lf 16912449553) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 119311441748167) (lf 132507192090831)) (node (node (lf 12148056227) (lf 13422461000) (lf 12148056227) (lf 12148056227)) (lf 140200551833775) (lf 52232909938719) (lf 958517))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 48933703852101) (lf 1044961022799544484)) (node (node (lf 47832447000599) (lf 12483354682) (lf 47832447000599) (lf 47832447000599)) (lf 4353683833214512447510) (lf 16040730831) (lf 62129722712165)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 5973401685) (lf 8855513644349823500462)) (node (node (lf 12282290339) (lf 17046683732) (lf 12282290339) (lf 12282290339)) (lf 141300197744829) (lf 140202699612375) (lf 7986667575))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 128107668906181) (lf 131407143526599)) (node (node (lf 7896026205551489900678) (lf 15704580202) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813337) (lf 14027432137) (lf 130307900350669)) (node (node (lf 12819095703) (lf 105565330604086) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 122610379350227) (lf 141303419347177)) (node (node (lf 15637815463) (lf 131956697071716) (lf 15637815463) (lf 15637815463)) (lf 9445602264933327044768) (lf 17248805025) (lf 8255266875))) (node (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (lf 3691421747) (lf 129206375243971) (lf 62129454227529)) (node (node (lf 119307280490633) (lf 12886089792) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703129) (lf 14698569875) (lf 9298240007367613317292)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (lf 69823216672815) (lf 51133398294605) (lf 1007733)) (node (lf 1400875) (lf 125907571876035) (lf 7181475939) (lf 2089087))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 572022031244836926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 1026930679425286276) (lf 15369789635)) (node (node (lf 1319057) (lf 12214902838) (lf 1319057) (lf 1319057)) (lf 12148170915) (lf 129207314768067) (lf 15638257893)) (node (node (lf 7969822190145161576584) (lf 14362001425) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4501284810151336230954) (lf 4280059004650550607940) (lf 62129856897071)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 12839352759550854397980) (lf 1007715))) (node (node (node (lf 1220741) (lf 17249067201) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 127008023044291) (lf 4280131071041755185188)) (node (node (lf 46732801122323) (lf 16912449541) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 15906480325) (lf 130307900137643)) (node (node (lf 981886983952621714) (lf 100065759117336) (lf 981886983952621714) (lf 981886983952621714)) (lf 855786745484361882) (lf 122609976631495) (lf 140203907735759)) (node (node (lf 12148121765) (lf 128656283091016) (lf 12148121765) (lf 12148121765)) (lf 9371810785588751483038) (lf 12913148743045081579550) (lf 7852564533))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (lf 11879702699) (lf 114912455614661) (lf 57731273252903)) (node (node (lf 118207768879251) (lf 688135) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 16040714439) (lf 68726792478797)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 5973385289) (lf 62129856913457)) (node (node (lf 100617059360931) (lf 131955757547606) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744801) (lf 140202699579551) (lf 531488534684172344))) (node (node (node (lf 9961593105864873607174) (lf 3211601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 3246879176145877778440) (lf 17046683655) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953542169) (lf 1728595) (lf 132507057823949)) (node (node (lf 10625473221738958618640) (lf 125356540198966) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9298023808193998979228) (lf 121510733373595) (lf 141303419314385)) (node (node (lf 11879620745) (lf 138553901154406) (lf 11879620745) (lf 11879620745)) (lf 15235326147) (lf 17248755921) (lf 563017031415988284)))) (node (node (node (node (lf 1204359) (lf 141304358756543) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 56630151028807) (lf 15504007331)) (node (node (lf 1543675923) (lf 13422862408) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 1053962173263995074) (lf 132506789388489)) (node (node (lf 102815008792731) (lf 15302008932) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 1761367) (lf 61030076833871)) (node (node (lf 15235113123) (lf 119859653066816) (lf 15235113123) (lf 15235113123)) (lf 140200686117039) (lf 139103053766861) (lf 1859795))) (node (node (node (lf 188423) (lf 17248952513) (lf 188423) (lf 188423)) (lf 15906250925) (lf 8486466154191170060422) (lf 130307497681093)) (node (node (lf 99516071190675) (lf 10200743943) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 5436465223) (lf 129207851638955)) (node (node (lf 10805813403) (lf 10201235480) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 999917878962176198) (lf 131407411994799)) (node (node (lf 8412526040113556504708) (lf 14362001492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 292768064666533936) (lf 14967070879) (lf 974935))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 128107132035271) (lf 4353900032388126785574)) (node (node (lf 100615985488019) (lf 14630469639) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 12396576851988690042896) (lf 68726792429645)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 14564384969) (lf 132507192107241)) (node (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557105825) (lf 17248805085) (lf 8389615723))) (node (node (node (lf 1302663) (lf 3277149) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 101715094462613) (lf 12080021521) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719541) (lf 6107619411) (lf 139104127590605)) (node (node (lf 12953329823) (lf 138550679928886) (lf 12953329823) (lf 12953329823)) (lf 69823350956091) (lf 120410684874907) (lf 9445818464107210014928)) (node (node (lf 15637881009) (lf 139653681234026) (lf 15637881009) (lf 15637881009)) (lf 14161633475) (lf 999920078052524192) (lf 141304224653501)))) (node (node (node (node (lf 1597587) (lf 140754602934462) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 113812943986883) (lf 1876069)) (node (node (lf 14161191059) (lf 14630821978) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 14027432139) (lf 1080992019110461640)) (node (node (lf 120409073885339) (lf 15704662122) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 4353854988144777773126) (lf 110620845065368920025317422)) (node (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 1135028616763637916) (lf 1024117))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 810733704834072708) (lf 12214255623) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638441930775) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 999917328870719638) (lf 140203773452463)) (node (node (lf 10846928735012479320070) (lf 15704342612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115691421881) (lf 17114587343) (lf 8523800631))) (node (node (node (lf 1679493) (lf 3178785) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 128106595147913) (lf 131407277777095)) (node (node (lf 6715326495144419672198) (lf 15435874311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 14027448521) (lf 132507057873101)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 119311374549144) (lf 141303419363561)) (node (node (lf 15637733541) (lf 139652607492186) (lf 15637733541) (lf 15637733541)) (lf 9445602264933595545776) (lf 14967054497) (lf 8523833435))) (node (node (node (lf 1695903) (lf 3309935) (lf 1695903) (lf 1695903)) (lf 16174817457) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 119309428007063) (lf 12482723857) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 14430134467) (lf 8855504637150434525356)) (node (node (lf 12953329817) (lf 12482936890) (lf 12953329817) (lf 12953329817)) (lf 69823216705591) (lf 990912328639266970) (lf 9445818464106941382832)) (node (lf 1044936279761125512) (lf 55531042054213) (lf 1153042465383121056) (lf 140754468700348)))) (node (node (node (node (lf 172037) (lf 17249067261) (lf 172037) (lf 172037)) (lf 3288703013) (lf 127007486189767) (lf 4280131071041755430948)) (node (node (lf 12013756563) (lf 15436128358) (lf 12013756563) (lf 12013756563)) (lf 4279914871868140961828) (lf 14027432133) (lf 131407546245323)) (node (node (lf 120409073868947) (lf 16912621692) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 119311441748119) (lf 132507192090799)) (node (node (lf 15369281699) (lf 117661166649416) (lf 15369281699) (lf 15369281699)) (lf 140200551833759) (lf 69825364451407) (lf 8389566565))) (node (node (node (lf 9739988966106397196292) (lf 3178765) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 3837319128084159971396) (lf 1062975421309026468)) (node (node (lf 84022336846697872777953286) (lf 12885426183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353710855362368028694) (lf 13893198023) (lf 68727060930667)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 48934106603545) (lf 9372026984762365821102)) (node (node (lf 15503515811) (lf 119861129461846) (lf 15503515811) (lf 15503515811)) (lf 106115691389089) (lf 122610245099679) (lf 7047159865))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (lf 11215908654132681342992) (lf 128106595131529) (lf 131407143297191)) (node (node (lf 7896026205551422750854) (lf 16107044871) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825655861) (lf 132505178579145) (lf 130307900350637)) (node (node (lf 14966579351) (lf 109963377180726) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697964) (lf 122610379350219) (lf 132507057856721)) (node (node (lf 12416508041) (lf 138553766936676) (lf 12416508041) (lf 12416508041)) (lf 9445602263833815416992) (lf 17248788697) (lf 8255135803))) (node (node (node (lf 270353) (lf 1106053) (lf 270353) (lf 270353)) (lf 3959857203) (lf 129207314784459) (lf 7047258185)) (node (node (lf 6789122479188201341064) (lf 13422362641) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 981902380672499858) (lf 1957999)) (node (node (lf 6644097059) (lf 126456320278586) (lf 6644097059) (lf 6644097059)) (lf 69823216672799) (lf 68725718605909) (lf 958563)) (node (lf 58827831877675) (lf 125907840311491) (lf 7181492323) (lf 572024230805094494))))) (node (node (node (node (node (lf 1204357) (lf 4686022498755334094910) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 1026932878448541828) (lf 15369789603)) (node (node (lf 1450129) (lf 12483338298) (lf 1450129) (lf 1450129)) (lf 12148170899) (lf 981897982156300482) (lf 132506789404873)) (node (node (lf 7969822190145161560200) (lf 14362484822) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4501284810151336230938) (lf 4280059004650550607892) (lf 69826572574799)) (node (node (lf 12013854883) (lf 109964048269376) (lf 12013854883) (lf 12013854883)) (lf 106115691372719) (lf 14832853197) (lf 1007699))) (node (node (node (lf 1351813) (lf 17249050865) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 127008023109831) (lf 130307766132963)) (node (node (lf 46732801155093) (lf 16912523388) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 15906611405) (lf 131407411962059)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 122609976631447) (lf 140203907735727)) (node (node (lf 15369347237) (lf 131954818023496) (lf 15369347237) (lf 15369347237)) (lf 9371810785588483047582) (lf 14967070935) (lf 7852433461))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (lf 11879702695) (lf 119310502125765) (lf 61029808365607)) (node (node (lf 100615985504407) (lf 1106004) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 16040845519) (lf 68726792478765)) (node (node (lf 6375612447) (lf 12080283700) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 5973385241) (lf 508967238281003088)) (node (node (lf 127005338427555) (lf 138552827412566) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 9371950412022486253726) (lf 64878166081592))) (node (node (node (lf 1302673) (lf 3178841) (lf 1302673) (lf 1302673)) (lf 132503030849709) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 3246879176145877762056) (lf 17046757502) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4362543157) (lf 5839167571) (lf 132507057823917)) (node (node (lf 10805829789) (lf 126456051843126) (lf 10805829789) (lf 10805829789)) (lf 1564735) (lf 122610245066955) (lf 141303419314353)) (node (node (lf 15637815461) (lf 139653412798566) (lf 15637815461) (lf 15637815461)) (lf 13624729795) (lf 17248755873) (lf 4612235521360850026556)))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 56630687899719) (lf 15772442819)) (node (node (lf 10134659219) (lf 688133) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 6241755211) (lf 16175145189)) (node (node (lf 120407194837147) (lf 15435874321) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 52232775721043) (lf 69826438324271)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117023) (lf 139103053766813) (lf 1859763))) (node (node (node (lf 319495) (lf 1157564759124345024) (lf 319495) (lf 319495)) (lf 12684992677) (lf 8486466157489772093574) (lf 130307766132933)) (node (node (lf 99516339626131) (lf 10201653272) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 6376005711) (lf 1071986469458690250)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 999917878962176150) (lf 140203773485263)) (node (node (lf 1368103) (lf 14630469716) (lf 1368103) (lf 1368103)) (lf 292768064666533920) (lf 14967038159) (lf 974903))) (node (node (node (lf 1679505) (lf 3211543) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 114912455614601) (lf 4353927054535982366758)) (node (node (lf 118208171532435) (lf 14630838362) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530070) (lf 12396716465226540220432) (lf 68726792429613)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 14564384921) (lf 141303419363565)) (node (node (lf 11879637157) (lf 128657491050586) (lf 11879637157) (lf 11879637157)) (lf 141300197728433) (lf 14967087265) (lf 8389615707))) (node (node (node (lf 1433735) (lf 3318163) (lf 1433735) (lf 1433735)) (lf 12953460909) (lf 1663051) (lf 7047274597)) (node (node (lf 88520954929289) (lf 12080783412) (lf 88520954929289) (lf 88520954929289)) (lf 12416639157) (lf 6107586627) (lf 139104127590573)) (node (node (lf 106113677893785) (lf 139650191573046) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956087) (lf 999920078253867210) (lf 9445818464107210014896)) (node (node (lf 828759099600830600) (lf 138554572243056) (lf 828759099600830600) (lf 828759099600830600)) (lf 8338874188302428700867) (lf 1153043565163249824) (lf 141304224522429)))) (node (node (node (node (lf 1597603) (lf 1153061708313116862) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 118210990497987) (lf 57731139264549)) (node (node (lf 10403111059) (lf 15301640197) (lf 10403111059) (lf 10403111059)) (lf 31339638579237) (lf 13758980293) (lf 1925227)) (node (node (lf 102815008776339) (lf 16107044881) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 4353854988144777773078) (lf 132507192090855)) (node (node (lf 10773348923200854310916) (lf 138551351017536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551866543) (lf 1826911) (lf 958565))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 57729259987013) (lf 1062977070778040516)) (node (node (lf 810733705035423876) (lf 12214919222) (lf 810733705035423876) (lf 810733705035423876)) (lf 4353710855362368127014) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 12684894365) (lf 128653061865496) (lf 12684894365) (lf 12684894365)) (lf 35738221977629) (lf 1777753) (lf 9372026984762366017742)) (node (node (lf 10847144907794593103878) (lf 16107044948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691421873) (lf 17114587295) (lf 7986798679))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 119311039013061) (lf 131407277777063)) (node (node (lf 7895918115861830975622) (lf 15436144742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 132505178595529) (lf 132507057873069)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 1794139) (lf 132507192074449)) (node (node (lf 12416589991) (lf 126459138850916) (lf 12416589991) (lf 12416589991)) (lf 9445602264933595545760) (lf 17248805073) (lf 8523833403))) (node (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 129206509478091) (lf 7047274569)) (node (node (lf 88520954912905) (lf 12483436602) (lf 88520954912905) (lf 88520954912905)) (lf 12416639129) (lf 14430134419) (lf 9298240007368015970476)) (node (node (lf 7084274890716363292816) (lf 117660227125306) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 999919527894007962) (lf 9445818463007429755056)) (node (lf 1044936280432230536) (lf 55531042086981) (lf 1859683) (lf 139104060407996)))) (node (node (node (node (lf 303109) (lf 141304359002305) (lf 303109) (lf 303109)) (lf 7315267629) (lf 127008023060679) (lf 3984965149814424109092)) (node (node (lf 14161240211) (lf 15704342533) (lf 14161240211) (lf 14161240211)) (lf 4279914871868140961812) (lf 14832771277) (lf 131407546245291)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 99517413499043) (lf 119860189937736) (lf 99517413499043) (lf 99517413499043)) (lf 7084410014100092207262) (lf 69825364451359) (lf 8389566549))) (node (node (node (lf 13490135177) (lf 3195149) (lf 13490135177) (lf 13490135177)) (lf 4228243495) (lf 3837319124235667931144) (lf 1062977070777794724)) (node (node (lf 84023517438318590189256710) (lf 12886007872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4353710854812276670486) (lf 14966972619) (lf 68726792478821)) (node (node (lf 14832607389) (lf 100067638165556) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 5973401673) (lf 9372026984762097385646)) (node (node (lf 12282355879) (lf 125358687682646) (lf 12282355879) (lf 12282355879)) (lf 141300197744825) (lf 140202699612367) (lf 64878971519064))) (node (node (node (lf 253969) (lf 3178801) (lf 253969) (lf 253969)) (lf 11216124826914795126800) (lf 128107668971721) (lf 1071984270166999238)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 16174948557) (lf 139104127639757)) (node (node (lf 14966841503) (lf 12214501430) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697948) (lf 122610379350171) (lf 141303419347153)) (node (node (lf 15637880999) (lf 139653278580836) (lf 15637880999) (lf 15637880999)) (lf 13356277955) (lf 17248788689) (lf 2072701))) (node (node (node (lf 401425) (lf 1187973) (lf 401425) (lf 401425)) (lf 3959873587) (lf 120410416439491) (lf 7584161865)) (node (node (lf 7969714099905612644488) (lf 13422960712) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526425) (lf 48933972369429) (lf 62129856929895)) (node (node (lf 11208532131) (lf 128655343566906) (lf 11208532131) (lf 11208532131)) (lf 106115691405495) (lf 51133398294557) (lf 1007735)) (node (lf 102816082665643) (lf 125907840344261) (lf 6913024035) (lf 572024230805094462))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c2834bdd8cfa21ba5edc7c70f5219fc4908821123120ce17587c2906320cc4184bd9881e14525ebcbd311e52f563bb891897a70e2c1ed4bd186721f925e7c0a7053d2b2e2fd86bf10dd21d63e686bd0fc121be1fa861a909713cc565471580ca1c54425886f10e92f3635f861a86bf0f8424b840686bb0d7c02b835c9623137c5884bcb813203525e4c2f3178f070c0fb4ab186aa2ac25e2c4a1093a18da5e1c1c70cc92f062798594977f1c8c0e38660977b0bcc1664bb7976e2eee2c886ed0fe12ede5648bb6977305cc2c985ee976f1fc43f9859315612ed64088815071e29d25bbc42716ed2ece253805d0b261be25d8c4a308012ebe2518406974f1c8c3ba4ba397461bb43778ba6975b227444c8bab8c0218ea5d4cba30dd61ba45d3ca4f00ba2e961aa87f497471fc43f98353149d2e860a7815b07b1293e2c78a4e973f10841f74b9d871a2e6e393881697331c9426b8774972f0e2c40a4b9585fe05d40824b938aa617ca5c8c35105552e3e20e865e971b173c07f4a7b8e4629ea589c53f16252a863d68aa0971714fc5694af18272129c5784b8984ea0f525c3c3fb0c752e161358774803b223c29d801c970706e40fa4b8183760b4200ec79900392dfe3c882ce96fb19dc3df4b7b8fae20025bcc5af083614ca5bbc7210cbd2dd63cd887096e71e6c3e04b718cd61f025b7c6fd0ff92db63d787c096d706bc15b4b69845e01725b3c5370f852d961b787fe96c706bc3304b618fea1fcc155813d14712d7e304865e96bb0dbc15b4b5b89c21c5c3b64b598f6a2d525abc40f0c992d561b7880096a706a4347863896a316645a7c36d10012d363758b4b86ae1fca5a4c7ad0bfa19cc2078648968f180c3c94b4585d22b725a1c7a90f7d2d060d4868f167f180c3688638967b1ea43e14b3b85f22b6259cc41f08d52cde17c8aba966b083c50d8792966709a41e94b3185060cec1544b2f85f209d41e94b2d8cfe1f1a595c2e310e31ebc3e1484d90e220e6032883910992a463d08a9096531e3c3584b2786ce2002579c4f315e52aa644d8aa9112d1c463d88710964b0d1c3fb4b238b2e2012590c6e500b92c7e1a887f4963b1ea440047118e221ff258dc7a90f812c6638187fc962f16c440a4b1586720eba554c021003e2aa2589c7ad0f7d2c463728776961f1ba45784b0d87162b02585c7030efb17e432446258bf2193230fc61f0efa189256ac37f15a92c260e18660960f0a241ca831e960b13143ba4b038b862c06399881095ff107c32f4afd83862aba57dc25300f12be6205864895ef165c3fe4af58a9a14ba579c5a70a5d2bc6375805c95df1e5450a4aed8e061ffa575c41f0a651946385865095d309fc15b4ae78f5e2b7a572c15f074d2b8e40084b30ffd2b862e1807895bf1e543e14add8f361f0a56dc7070ff92b6613a83da95af0d1c18f4ad585120b3a569c7ad0f852b462cc8800803b008400e8acf89ce1422566c32b0fc92b2e2dc84830aed2b26377805c958f1c7c4094ac5870a28d2561c5970a5d2b0614082ed059d2afe2a684e10be52af60d482a8957709d41ee4ab98dfa198255bc4850aed2ad613a81f695671c7c4084ab186a60172557c28105de0b42556c2f9035207c2555c5bb0a6910362068648955317e4310485d90ee2172553c71f0ccd2a9636c87f29547107c3324aa18f321f1254fc2ed15312a7638f8774953720942a685b10be52a661a883dc952f207c54ac3510fe52a4e3cd87c4952309f4197829c951f128c02e4a8d8f460fd43104a8b8bf21872544c7d909d21e2a537c49914dd2a1e31d8639094a1b9c02e4a858c7618e4252840094eb131453a4a838e6a131403c4a81841e1ada53fc7990f7d29f62fd86bb0d3529ee390807894f31ea43ff4a778bf61afc34c4a7584ae01e2539c60d003128a63d08a2894e3126c2ba4a6f89361fc2536c791062215c2535c399072e01e2534c725106b206c4084005906a0012533c2e10f812996051850694c702643c94a618732171440c4a5f863e057c2b84a5d823a15c252dc383063d296605d82b894af02ec28b4a5585c22852529c6090f25294627d84f90031293e2c6805c949b0d2c51c4a4b851e0a4400c4a498d621adc119849b00b92116129818e907f211441bc049106e20fa523c6ff0c9520c64188004948b183c24286b49487183c308801894830014024883110f220f251fc6790c3928f61708a10947714dc3df4a398dc21b7c02e4a37890616fc2b74a3585060cec18f4a338f360a72518c6730f7d28be3c78a12945b1ed41ba87fe94571b24514c3390fc5289e20f852c944b1edc324483580ca20d443d88449447211403241098212028c0504a2184fe1e2a50fc3e507c21aba50ec7af0f7e1f0c33982e113291f2617b81048f8f1f243bc87c6943713d427b8018943306f43324a17819614c250ac6730f561f02509c1c30cc928463cb86790f81283e3cc87c2941b28344c889950ce61efc3cc8988941b28344b582e10f8e1f0c3cc8a04941b283417089670ce61efc3cc895e941b1f1c3e186730f3226ca505c1a90c7528264a7867312a5280e50189fc940f0b9c4ad4a05936619cc4db4a03835227fa500c95d0a7e25824ffc2d7055227f64fd895b05ce24fa4fdc2dd05c2250a4fcc9f913ae19cc4ed49f98cde19e44f149f78f7e27d63cb87991361) (ReplayFast.packedGroup 6 0x17ca661c2830f25330633f8cbf8a8a29fa65ec4370b9202240428cbb903a17ca65bc8270be510de025804f086e241c2ca85dd0a6e153447f854f11d6326c54f8cb7153a1f1a65cc60103521a1431d4cb7953e2cf44904cb586da1ffa27ec013002e13f2650c27d053d10de48485dd0a6e012c02787ad193610dc2cc89210b2a327c54f8ca099671a343bb4cb18bf61872657c8eb0cfe154c47f4cad8d0a18da655cc3d0ce6246254cc2d717e62a644774847908e0192654c40f0a31329e33f87be994b2df44884437993614dc21b8ad299471a0431b44379936177429b89090af232744818a9f11d6154c47f84ed0f5a141428a843714fd2a7e17582e305d223ec4798a9f11dd2f5e5eb88fa994323ac2a988ff153a1efa64fc53715a53276025804f0b29326e3cc890299331b8c60c4c3d8112021c3358c3c992f1bf43b94c958e161ff2649c3751001323e3cb861c953b19ac33b867f12222a7448c4c8d903e2e5a354c04f0096165448e86a9072a23cc1c288fb1042246448182e10f2a32346474c9199222442646c78f0f1a17242bc88ab10fe21d448a8a430c0604744868c8d0aed323e48e804f0096323c5e089070a762b9a647c7950b9215e4455887f0f26292c18b8577090a324a646c6c90d5a0c8c19387e897a3005408e8c1a8d5320843544a518f2a21d2354ca510b9201a4033804d009620645e8831d063e32340908c3f00261aa43c94c8d8ac60474646879297a3172440c89190af20a0c477879b103a209448e88fb191e24543e68bd0991f0a0c477879b051223cc16e8729142a2442528c04d00961fbc5288283104a0d92528c7ef10421724035804f009620642ca8c8f009e012c2ca891d0f2a24642bc88ab10fe29442b18325041e324e43a8914992318044864c8f8f26323400a811d0aee0c943558488991b01ac03488ab10fe29cc521873a8d531aa41094c8b8af22b32644c1910c39321e364890c990b1f3c3f24be58fa22f92641c2e115cd2b363e88acc99030cbc3f34c7f8f2a31f62a18ad298f71c7c38c89110bfa245263cc6c90fc131de141831e98eb0ce4639c7a10fc931c637f8c6f8bfa1922636c27b053930c62058c3098d719bc3e04c6998961e4a633c79307d610aa61dc3f108c9172661d85b10b913196354832498c723bc0d481f898bf23dc4798289063d30be3e98c2e98bb1ae430d4c51883e2442150c0a70541313613d878a97bf2d6447945c98af2240c4908c3b0b4e24242748c4d11de172462888fb18ba23cc16e8bdf11d61ea43cc8b3d0a8a23fc62f87c098c317e43c54c5f8112020c335846b0a562e525efc79917bd31763cc857918ba23ac5efc54717bd3176042808318b7032c17a810498b31e6462d4c57810a020c16b82e918ad31463d48c3b0b4e242448184e90b9215e41738c5098a71c0c3808911122a18243574c4d9876169c48489030b9a17246268579124213a46298c5911e5316e2a387c498b32a643d48c518f3231646284a99810e021416b82e1153223ea62cc7990112021404187c10f8619ac2a288ff08d611b429583f101fe028c2854c538f5202140418a9f11f6314c62a8c5791d6032c0824c558f32151c4194c538f320b5c1788c518f86151c4754c4f809621fc06580d101652a7e0438085153d313661d804f0096169c2ca4bd98f6e2f6261cc4e71871312e00980150c2531263db84e717b129ce455887f0c1629ca61dc5c91875311e042808305ae0bac622c10511d530f63ba87770e3e1b8c488866f121930ee4818907187a15e461d88eb120e14ec3d68799010e020c53f87c30cd60b5c17488ef184e07e448881a9188730244864bd7810e021416b82e317ad30ee29d8799010a020c61d4c4186760ea252bc7bb14ad30f605c8903120e139c2cb8c3c987730ec07f4be18a7a2f8261fc0670096027c0904c3d8f5a14ec28b4c3b814630a25f0c7a717c130e61fa8504986f1afc30e4c358b5617c2619c4e70a0930c637e8648985f1c043fe4c2d89f6047a615c5fb0d761872614c4e70a0d309e043808305ae0b8c5f14c258cf21f1a611c1c90cd130860e48664983f16243fa4c1d89d2141a51fc797147d306e24485769833206c3f94c1790361fc25eec79717b93056309879298271c2c3244c0b84fe0ae2604c79717ff1eac33787be96af14dc60588fb0f2e064448a85fb010e020c5ff8c09122219bc3e282d705d623ac0f7854f0aa606bc4838b5711fd30263cb8c090f8a0b5c1708c1111e530263cb8087010630225ffc6150f521eac490891118261f1c335867917fd304e3d788f30f56244416b8c11810e020c0e181ee981f1c2c3254c0d85da0f72605c191010e020c60587ab0f5e244447981c305e607ba605c797010e020c3df8c098cd607e416b87c2980f0da415c4c05904e1fc2601c6bf0fc51b062fd86c107ee186a600c04b10fe0aa4158828701652ffe5fd891894431f6c5104bfd8f2e17ec35d86790c3520fe41f806497f70224043804f009a1c7c54e86f90ee12fe613d82b897ef1f4c3858bf586de29e25f9c087010a0b9c16e8bd711f52fc619483ae97df1eac3e24bed8f5619bc3e24a3385ce09f41948a32953b0224043881b15392fae0e182d4907b20f40244bd58112021c335867917a92fa63b8891897cf0c9c3f24be5865e1f925f1c1f7038623ca5f0c4e717bf)) (q (ReplayFast.packedGroup 6 0x22441ed83d310520c9c19f833d13721f8c02e86b909ba1dc255ec2f31aee0a2416681c313661eac0dd81bf15aa231c481889119c219ac502866f0cee26c44cd8abd128e2d1449680c3007e34ec00c8079082a0fec26b84669af31bcc3bb4abd85e60a2419d8abc9aef1e5c3cd8d75936235ce4a38d7183522cc26b7c111063d35b61ff86369ad70c9418e813114912c8616b82dd128e0cec1e946f38dce2c82378c6f100b61bca634c09f18d135a617382dd13120dfc4af4d67827a1fdc3fa875b1aa935962fc87b10e06192a6b1c1c30599358651687ff1abf0db44ad4d5d9aba1ed43dd89c89abb25843d9896e9ab71eb43d789609ab3279c3d989c09aaf072416a4d5580b2015c37a4d538ade08cc0988a6f00b90e8e300841d0cc90e861d18073074135462d188009843183461045418176150428c4d4f885212dc26287709a9b0e4c53a4d4b84a2084a6a4c77f0f85351e2c8859300b935161e583bb0599350e02c805b06b535060af83a49a7f1eac3cb8c6a9a7b0ab4154813b016534ee1c480c7059d34e62fe878a9a6f25fc1958992950b2a1469ac0290c7534ce2fc886e9a6317f43254d2f84fe34b61b482b69a57067431c4d298f461412693cd01134534963dc864895f700dc57d4d238e4e0e5c4094d2184d61c9c3ba4d1f873a205268ec22b06b5346e2d888109a3309f413d89589a2f1e9c3d289b094d701e453585c5102934560ad85349a2715c42b983ed091134462fc85fb13c128863dd8a20908721e44214d0f84fa1e2a686c3e109111aa63548acb17f71eb448188538a7629fa354c91110a62484664890d0b920224043806900ce19ac33c89190e3e2fec3ba88190c12208c33081c30d51214e4888cc9123a24343cb8acb0f5a15e43e589030a76214c668c7970f7d214e335867919a2246205ec065017a212443988529a170e5416a4d098f6e1452683c27b14b1319e3e68c669a0b1f2c3f04d038f3e31e2680c7a310dd33fe144879299fb1e7c3f04cf98dfe1a6267bc7d71459319e35f87e08d531aa41cf4ae78f9631d2565c90719ee24843d48cc9123a1e545738c670f7e19ac67b89210f5217240448087010a020c4818acb0be615342a788ff11d619dc62a8911179223ea565c437120633dc49087a91596246427985c90bba20b429788fb019633e264ec7951679319e21b84f30b9214dc29780cb11d6151c4814ae799ee248448e87950f521724044808515ce319c3e185370be5319e57388f30b92022404282e311d6153c2f94ae791e6247421b84f30b9233f463389030bba14b420f88ff0a8a2b9a633c8f319fa33dc4908acb1232319c1b78c9c99fb2b2c48c82e1193b20b447d4c6798ce02e4479891d086e13cc2e4852f0a6e2b9a633ccf7124224745658919086e13cc2e4806900ce15e467e88fb074e1774297852d0f521e5447982e1159a23dc3e587e518ea0c9c4778c9d05060af40438083115601ac0d782fd03ee1a4c6334cfd959620b448c4cfb9812244267ccc5511d533de56589190b9202240428821120617cc40885370a9a1c7c47f891119eb1eac33b8a7e9837005404b8c1a99e723ac06588f299e31f4c3ff4cef8d5a0c8a675c6ad064933a638187011222182448a4ce3835207ba5f1c09d023d2d0e37f8648959710dc2c4890317c614dc21b84f30b9224742ee854d0a9e23fc4758ce3122233a433f879919d623bc676890d159624546728b43124133b63008c5699d719fc17487c699d323fc33f89030f3223cc3d787be99cf005421280d50a693396394881099c719fc3cc8be30a6e33863d587be98af0a043c94c458d9221ba5f1c43709e617245f18cc9123a1e54622852f019623ac62b89110f56240c66fc5470f7d315e62285c9086e13cc29780cb11d603442968be310fe22ac20f842511fe00642a48c570f8d337637e874698af0b5c62b88ef03363042622ccc9123a1e545f1843709e6172447987af188a2444296841f11fe336e3df8cd78a8a240a622c8f3188a1ebc664891d0f2a2f8c21b84f30b9214b466b89210f821724044808505c223ec41285f299af335c4794cd985fe0f4a66bc70308161ebc3ca8087010621fc45587bf0f820b5c17182dd120623ac4778545018a23fc20b8019033607bc0d7864e988b1ebc664891d0f2a2f8c04280830f820b5c1718c449993162421b4cbb87ea243264ec0671156314e06a8bcb187f025c18f4be38cfe314447f44378b920224042804b009e242421b8c9d121a240c2ca87a30be6209c65d882b0fde1fac48c892111f61f543d48be3120e30fc3ff806b009e1c0c6298911090e0fb46644cd590362aca669c9110e162452630c4ed18c1314e37e8c5299a31f8404480870d721afc3b88717122932f60de8660993b32f464e4ccd8a921efa665c283168d331e2a487c698bf0d9c1b7836d18bd32f621b85c90112021465e8cb7123132f66668cc70fde10dc48485c9199623fc65e89210faa326c415890311f62f8c4838c3f19a61a0c6684cd38112020c235841f19a32444667c70314f1314604480830cd619cc628846a97c7021c041853b14fe1f0c335867305ae0b845f18910999b10dc2e48089010a1ea465d8920999719fc65f8902987f0d9c61f4cc9884a14b261fc06700960dbc1b688f311ee0a2418f8121187e025c2974cc7886e1724662c089010a) (ReplayFast.packedGroup 6 0x363418f8b290cc61b6c0eb805d025a0f5a6dbc6610cbe06bc20f8db7135936d63c78db49bbb198432f81871b192ca63048b29041e363433181cf0c71363620e84191b19376e1ff863e9bb31b6c35784970c6d37560ac831e9b8f13b44d64d9b89be17c2578c7f315e21fd26c2c6d50dae0172666c2070639210e4218064966b089c109486b957a257c3d7886b1336361455e895f0f5e35dc59a8d9a98df103c6374b359aee2cd455e895f0f5e21ac4cd833b199a0f5a59acb351b65090e1218241056d2cd655e895f0f5e21ac4cd8b351b0b0bfc17c892d128e15245a24b35957a257c3d7886b133635dc6c28b351ba9363603c8a4b1b192cd66bb8abd12be1ebc59a86c91bb226c259acb35104a26ec6ed8d77157a371c6ee4ddf8a5a14bc21380c900f137763e588c71b5e36a26edc8c71206224437e87030e0226cc4da86090cbe19842138425038206f403c80190b6605b408b80cf02c12cd659a8dd5905626e26c6cdd3063d2cd66bb8abd12be1ebc435899b166a36166c689ac999b05d4666892c966b20944dd8b351baa096c6ed86851b09376e6bb8743157a257c3d7886b0d2a37666b88d9a9baf04f42f64dd59aee2af44af87af118e36a41e88b210f8136a61e985db0bce05cc0ba816d161614bc6d48da58f220c7a59acabd118e240c44886fd0e061c044d989b50c122cd46d2826903b619a4213842500f2292c6b5831f041e374e08b8018966b231c4818891067e29241878b349b4b36941e985db0bce05d4585852e9ba31f346e7c6bd0fc537363b784a10ee935d63ce87a11ae9372e0a983da9b6f09ec3dd80bb1b6d37265258019063e027c3c94dc784b61d226dcc26904de075c332878f0c1218346dc4da7920622446d34dc582e60f626e1c7cb0fc521ae55e895f10d60be44a3879b0f5e370616b87c09b2715e42b74b2996520c726c3c20d0639290e01f8d871b2521ae55e895f10d61eec521892d1aee150c17187c49487364c521803f1122361e2a98175020e361c1eb4dbf82ea0f6a6dec091025e02d26ddc1810359362e01f80fc9487290c55e895f10d61eec2868d8a830f061c0c2831c9b73084c18e4db785b60aea6d0c1910539362e6c88da098a700fc2364a43957a257c5218d71128e21ac3dd8c529487362c1e788c710d6143455e8a4301ba055451a894713621e5c4af87bb1b3136d652584190cbd362e6c589b09b6720b44db4d8b957a21ac3cb895f0f7622446c5803f0aa605d408383d31b0f023c6c34daf864e1f8a6d0cd770f7d2b86394881890d72af44af886b1ae2251c16e8d7716d921ae44888c7135a21ac4d9841f0d16368c55e895f1aee1ebc6d989ad15c2240c463886b13661a2c55e895f0f5e35dc20f88911b5e09a46d04b5f8dfa1c045af4daf883e1a2c6d183d507b636bc19d833d029e0354009854d035a14b40f885af038201e2570c891118e26b443589b3083e1a2c6d18abd12be2b846bb87af1b6728ec2984b5f96be26d26d1c78d1432286a570cae104d226b443589b30d16107c55e895f1aee1ebc6d0cda3118e240c4488551007e0324235846900f2127425c840709ea14b2570c9ad10d626cc55e895f118e240c4488ae113761ed46d78da1125936c62ed83d29b5f1a2c20f8551007e07e40fb846b02fe070450d85310a5a032425c807895c326b443589b3157a257c4638903112235dc3d78da30d16107c2a8803f03f207dc0bf81c114362b84404852c8bff1ee40d885ff0c9536b64818891064e0d0419f833d053a26e402e81910f960ffc3f18dab8d7218fa6d4caf30a5e13dc0904da7864e0d0419f833d137201743e584dd0fc61ae43bb486b90d624b455e895f0f7236866bb8da095c3298457088189b4b1e4450d8d9d841e0c72435cd93157a257c3dc886b1ae2251c629cd771b3130fe1fd863690d72af44af8d770f7221ac6d14b0b829e0f446294a43852230fa435c9b11aee17e44d688c71122154401f80c510d626dc13a869303f207dc0c8817f0032105c23483f10c4121ae4d88d9d137626b455e895f1aee21ac4dc80c50aa235dc55e895f118e22445218da516161e445258d67882e14b2585c341018a00fc2a880c913622af44af87b9118e224418e831f1616286c279820f030a060409081f51ace05bc0834b0b8aa22c2a6d2c7030f722bda521c7b9118e22443e987d5136a26bc52184f30f260a0c6cd486b93761c0c4d6855101be1ee42198901118a1f2c58584f314f21ff43df854b135e0df41bd886b0b3a20e26cec9ad157a257c3dc88c71206367440988150b8629ac125872707aa26dc19d894705ba28426d1c92d1b430b8c3e04d9d957a36744af4d9f8b7620626cec823136e207c4dc86c91aee17e43dc861d03222cc46cdc9471b330b743e04d9789e61e4a585c7030ffa165c296840b1615365627081731af1364e01f81750aa604126c8c9ad0a6e150c4968d8f807e2e525bec53f16f9363629f87be9b1724b42a187be9b131b243f14d8593621b243a44abd85e60a2416681bb037e2b54463890311222af429b8d85135a14fc2a1899b125a030c01f8d3b02ea00640838079082a135423581db07a6361e19d833f0169361629b88c71206224450d80d301a201e400c84211b0716bc2964d81884214b26bfc813102a131c0ae80789afb13b44d74d7b905a13843ba4ce19206))) (q (q (ReplayFast.packedGroup 6 0x69402e4b6185062d82684c40f0b3213b46844b5f96be26cc43580db06fe257c1c289bb0f6a231c4818381070601e41b384d91ad2364417f83bd05f224b44a3827b0f36368615c87c3017614dc4d685af0be536466b488c71206036c1c0838300f209d41bf895f070a26ec3da8d771b221f0448188910cd619bc6b986f3136135a606d837f12be35a41718947125a0cec0ba8b369b230cfc6c6c17307b935fe24186ae9af305bc1ee4d75898e12e43ba4d738ede12ec3bb4b5f90d62d7a601c79b14292d7e4d980db070a26ec4db870306ce2d7c4dc8341174329e43ea8c1f135d2d7e06d838513761c0c1e34b2186ce078a435c82d01b60efc435838513760dfc4af836716421a143008d711ae6251c13d882b13721f2c53c8b298f6a1bf45b58660964326dc06d838513760d9c41589b90f9629e406d836706fe257c463890307020e0c03c8385137621ac1df8d77136220ac4dc8b0b13361ed437e8701136a182450dc679118e240c4488a110f7e0b8c29b853f125a26b42d784271bbe19a40de8a1a96171f2c20e868b16be29e255ec4830c121cac357486b905a21aa535c03f08d5290e24184c890d726cc06d838513760d9c4db870310560e8c4dc43c786ce0e8e3e58a7883c71f2c3ff40db90d6036c4cd81e304ea19fc4db41e381b6266c4358abd12be1ebc33e89b11ae6078c17f82f9125a251c2a48adc83c70f1c06d899b165226cc435867f136e240c4638a7b03c605b41ed41e381b6266c6d9886a81b7078c06d826904ea0cec4a3834113721e8455e895f04f60cf44818891067e01741938d79078e21ac3358a6b13620ffc1d182dd1486131439e86db1b4218fa521c3ff0c0219940ec81cf148529ae06d8275136e19e443540db83c60cec4a3834113721e84585886b0cd60e8c4dd80db136219e46d389b681b735e40f1833d1206224419f805d068226e419d894710d619ac55e83ff01b60bfc496895f05ba1ebc3d08a6b083e37ba535c3ff0c0219940e881dd148718fc250846681b72c2c1ed81e3068226e419d8947157a257c16e87a1067a240c448833f00ba2c2c6bc886b0cd6290c0b684db01b6292e20f854d08c50e8e0f1833b128e2af44af82dd0f5e0d044dc87a1161635e41e388c712061ccc39a8d7f14d636420f1cb0b1af20f1c435866b118e240c4488c03164209d413481d703c626dc33c89b11742180433283a308321cf4525831f1b6e0c725d0c2690e6601e440a8db902b23634147831e9643240c46383c71af22c2c1ec8b2110d619ac55e895f18060b5c17c8947174236a2590c73516412e863cd88c71206224453d8ba102a6377420f8da30a69300e481886b0cd635e45858abd12be231c44883d507ae35dc13a826904de26dc33c89b11ae6290c0b9816d00ba01e41ff84db083a118c2a680da96431ccc03c815310292c2e585886b078e35e419383cb079e0d044dc8d75157a257c1e88b21180626c419d894704f619ac4128dad137536d62cb85ec980719e44db88230e2e26ec4da87cb18052c2e4168b0a99c3153429640db92be231c06d4b0b9af221ac4db867913620f1c33588c712062244412882b1b522c2c134826f1b6a33826dbc69f0e56083c31f807907f6374a670c60119c237846db4da990d626dc33c89b11af20f1c33588c7120622446d440db81b637726d4c6011b5233846f0873d074606f40e88dc907f62eaa6f0c6dd0d3e1b6c3958de1064136a612a82510cca0c7420c8a4a961720ac4dc8795157a257c6b988c707a605d45858da91bbb1ebc6c8cd910f8536de3008ce11bce2eaa6dac601033a073c6c686649b2b00fc0834d7990d619ac48188911366378c6ca833f067a0174502866f04ea13746bc89b09b2b378c4d9886b0cd6240c4488a050cde09d44d88d9507b135be0d381f899c318dc31c8d6f07fe069c02e43c790d619ac481889119c20f1c4cd867f0cfa26dc4d882750ede1bcc19f8dc4965319dc43546638b321ff21e3cce110d619ac55e895f1122198c19d8341128e26e43d08b2904ea0f1c4db8db7102626ec3da867905ba26c43008aff135a290c6f6892c9653198c1a089b90676251c3d0833d1206224419f805d064e3384435866b1b9a26dc6db881313761f2c33c89b10c020ffc31b86b90fc5198e670886b0cd6231c48188911bba09d4134826f136e36dc6da831f063a19e44d886011652084c0de819d0cc62eac20e83ff1bc301e4086805c9bbb21ac33588c7120622446f08d7b136e19e44d886011bb937be4d68ded8a861f0a6f0c66b1af62812670c86b19c209d44db8de11bd719fc4cd4de98c72379e1ff86f69bc3338413a89b710d619e44d88de10c022244463866b079e37a26f0cce104ea36de502886a9adf18dc31c83fb033a292c6b7801899c321ac670899b1b6719fc6d94d7385ae0b746b94ce190d619ac4818891104a26ec6db8341067e0f2c1e8833d137235dc02e87cb19c2379c4dd89b90f960c9c33589b70cf226c46f086011bb1379e3358903112226cc502866f09ba26c437987709b6f20b46f1886b0cd62af44af89b70cf226c43008de705fe0be44968db7128d37a64818ddd8cc207046ee4de79bc621ac4db86791362180433588c712060f4c330865f038210740b680789bcb069c31c4de390d620b45024de19b9e26d2594c6011b6a35ac107826f04d2) (ReplayFast.packedGroup 6 0x32c5bf8e2e9cf71b643fb4e7986520c1a73bc4f31c5d21b6477800d0022003c44a458593661c0c4db40498b0a012443640e58172039273ac6030c7939ce2bc8be49ce3032c08144eb89d602942834e6f92a61c0c4a74e6d92a21c044a94e6b8fea1fcc3778a4e9cd30fd421f4e678d0e2bfa732c6030c71398e0c2821095870ae440080b91585398627389c89cbf26641b4896e9cbb0ca414f4e5b979e24f272cc28b051a22ca72bc551083e14c272ac1c9084e390a428c2b90486214405f4e538e062642728c9db0e022762727c9930e022652726c5fb1385392e30882050d6139262738516865b09f41968e4781520a7a722c15307b1390e008800d006d390630186dd0c7938fe30086810c7138f661789189aa71fd43f88d530ae138ee5a789889c7328e43f94e37897e343271ac7170cbd38ce3808cf69c63243c46a883e9c5f032c2974e2d832228ca715c6e30ed938a606582ce8a2b139c28a4e27898a10a2712c78f059d24264848011001a003c42d4e238fae1f744ea4e218fe21fd41aa8a3890a321444234e1f94de0fbc25284a30fe138764e187291381379e3eb87d512f1357e6af8de69c3708043594e198b8617140084e178972130c2354e159bee0fac2984e1386d20cac1d64e11841e35aa707c9690d7e2592706c7bf0f521ebc4b74e0b82b20482704c25104aa063a703c1c70cd138161078d850d61380e6c286ae9c0301dc25f8dff8d6e2a241084dfd8d0e197a6fdc7d10f9a25fa6fccd5b0f7d37de01c80350a6137d626184309be71f3c3e689ce981f17f43d88c0e9be30db41ba895a9abf20046498d5e9bc337846f7c9ed0d7e277a6f6cc9312d630bc4b44deb82b2047a6f0c9ed1bc2277a5e6cd111799379e4b88b5912b1378e45788771bc317ec30d4db79b6e27a435f89da9a6b009c69a4c938f6a324a6efc027004a0ab26eec6111bb30a143c94dd38eaa1d6c3574dc98fa21f2c4c24dbd82ba035a6ddc15d01b936e6305865e9b6f1af436489d89b67001c00482929b5b183c30880189b5303441674da78f9e1f444bc4da1852600d401b82d29acb016408f4d33804e00941584ce7807200dc3344bb78d5e2a2437d4b7d890a0fba544c6af044e1ada473c7a31511238e3d58b7c91bf1e8c69948db90562eda46bc6730f8d234e27a8ce6919714e462446518f621942463c7951635006645180189187224c46548bf9122231a45dc88b117d22de44288b6914f229c46148b3915222ea457c8a1116522ae44688ae912b220c455487b910221ea43cc89d10f121de44c887690e7221c439485b912a216a03cc87f00f1216643f88588067008c01948cf804e369a43ec2451b4101060118040803701ec015801a80f321f403c4011802201e2007c00f00f1003600680788033237c00c48cb91960062463c8c7003122fe45f8018916f22dc00c48c391c6006245dc8e7003122ce46d8018915f230c00c48ab9166006243dc8af003121e646b801890ef234c00c48739176006242dc8cf00312166455801880df01bc00c406d80da006201cc039003100de01b8018806700cc00c407180e2006201ac035003101964398064809321cc024485190ee2142424c87b10b1210643c885a80cb2124032404990820122540c61115012a262fd8a889a6719c46994af1810a2bc26a7c0391a9d31a604e8c68983713ec60d4c5985d23162673c01119cd2f4627d8bd0976b00e45da4ba990522ea2515c79d1455355e3018dd88a831eec2a04b498dfe2d22328c5fd0ca135363368d649a7700e46a64c3d8516355a5f9c2f51a752f963d08be495af0a0c56b4bc3903630f25cec82317392efe3068bbe977318345e14b7590562ee2360c7a30d812a0e16b8bf2899b0b745ba426180722a0a05fc02d017d097e03f825e84bb01fc130416580fa05920cbc07f04b9007e00f8196836f00bc0db41b5805e06d201ec0810999006e00d803c899f02042674a778f9a29da6d3c2231b7536860438da09ae30be46b84bb180522ec25d7c029175d2f2e01a8bca886300e42184429807210a2216c039085910be01c842e885700e4215440580521012271c08909c502ce01280b2816b009405a4177810a05da020c033008129d601c8a7481ab00d406a40d7806a035a06cc03501b1037601a80dc880300a420040b7804a02da13bc08704ed073601b81cc880f00a420344038052100a204c029081106b601381ac9b4700946de4d0d892e34321afc02906bd368611082769b230a246b14d7780b60d925d0c03f02092d8650a89b296bf120c2b74b0b8cf21efa53dc4830d69286e268846490d70d9c3ff40db81b6231c4818381070601e44358b5f143609d453d868909b21dd250dc9b710d6036c1bf895f070a26ec3da88c712060e041c1807906ce286c16b82ff077a0be4496894704f61e6c6d087c109aa37aa50dc9b716be21ac06d837f12be0e144dd890306ce22446bb8a1b06822d844a3827b05ba2e843da83670e0226d43048b0a9653109c3344a1b81b60e144dd836713721f2c53c80db070a26ec6bb8b5f06fe257c3da83670e0226d43048a1b128e09ec16e8b0b96e22ca250dcb5f01b60e144dd8701136a182437e89b91aee0dfc4af87b5118e240c1c0838300f20d9c6b889b11616286c4cd4d698be217ac0ba855496c30d046b88b610fe61fd45988d55094e)) (q (ReplayFast.packedGroup 6 0x31ae13c82d71e1e002c00480070f1e31ac45487a90f8229643358f1b1a6a226433e84e1115532d63eb8cb498d709e416b8f0f00160024003878f0052009c38f88790f563c7431e8c6b11313c76005800700121c7c43c87ab1e1e1e3c3a687511a6a226433787c51e3700a401185371e3311b44488f178a8a223278ac46711553c3e0058009000e1e3c01480270f2a1e5c45388990dc618f26e5c79b0f1536ce38b8e6694b31e3c3e187c70f2e288633582c79a6a226213cc00b0012001c45f8a2104f20b1c4548a591832204c40a87270e4a1d4c6e5807898330e141c58db294b309e416388a9183229647874c198016002400387af0f5622dc44e838b158d296660c8ef907162962787c2c711523c3c13c8009000e002c510889500a6014478a82dd116e09d4144838b06c60f5278acf1515250b1e0058009000e1ea413c8f15144222543cd8023004e09d4692869303de22342a287c50016002400382dd05d222dc44082c71b7d349601180271a493c5601180270cd63492789c4e108d909e60058009000e288444a879b0052008c44582e704f20c9c19c8329114e21cc3f982890dc6221444c87af0f861f0429b85450a7619ac33788ab118611a420f889c9e23057c0ac832094d316d45344f0d82b603f252cc813102a1c9c39285b700f109e600480070016288444a888b05ce1e6c13c8a59179e21ea52cc009000e002c510889511163c344548f0f05ce1e6c52c8ad30a9e230a52cc88b14b22b4c4494a59962e0d9c52c4f0f80160024003887f0052009401185370a8a151c29d88ab1102230c2708107162e16c4232816b14ea2042786c00b0012001c173879b0f523afc4408f0d116e3c3c29b853b1ce2230a787c7a905ce2b72786c7a906de2d9c52cc02500463c32510c02500460a046998885064e288452c888b05c2224478485370a8e2204786c1071e17058c1d74f098f3221c6170887094b3002c004800714b222fa692c27503f129660058009000e29644548283110e1f5c6998351114e0c9c3ca8d251b7715e43f24d25801600240038a5911520a0c44387d71a660d4445383270f2a1f945108a591152002c00480070506221c3eb8d3306a2229c6928a790dfa1e443c7805300a201542be885b0ae215bc08f807500e605b40ab848904220f6c2f887630d61349614188870fae0a0444285971925296652c85b114b20a04442800b0012001c3c8878f102a204437e871f0e4e1c9438c887900f222840ad85fd0a5e14d4205842b08a234d444c866f1a492966510800b0012001c14088850f5e09e40128023112636ec40a88110e4e1c9403c838f02a2056c44580fd05c2296443d4dbb912628841408885004a008c0038dbb1e12220408185d501f93c263d7827901760b8c15c4a218502221414188871a66002c004800706ce0da41ba88bb11520d444098815114e1c7c39387250e321e5443c8079114217142e085fd1126216c2768a2095871ed45614a2b8f9628aa738c025004639c2783c339053d3c1644c803d10f13c0e05387a7053d3bce20785fd1de53c063ea8b58948322dc1408882944b13042bb44eb8ce20fce2fc840f144906563648018832713ac0ca819301520fdc1f98a409dff1ae4364863d11313bf63958dfe9df7055c1cf4ef98012001c1a8834105253bde16f8ef58f762962779c6ff144932c60ca8cb088271b7436d805c8823016402b86f8800b104420980049de30d5c1ac805c951f1fcc3f8835706b22a3a5b4c7f30fe218e409f8b689ddf13842354eed87be10c2775c31f044a0c92774c14d0bd938d663b8323049e2cd2431c1a90c71054e0a9817689630e5418e449183521b7436d82a9055a04ec02e44358c1238d201ec5f90cda1ec438186490f961c0c3d887fd096210d401887ff1dd2052c33685f90d921e7475a87471086218c30d84b1092200f221ac7030cda17e4364879d0e8e10d430d4ee9847e3532773c7a7065e0a7a772c2fb16613b8e2e1873310313b864128b169dbf055406a4edd8c1618344574edb8d2200fc2344a478bfa291a76cc6310c6612a26ffc78f1bfd3b5e007801100693b560ba81069da719ac46347118b3a1c42768c54913353b3e38b86609d9b275c64a89d89d97152456f4ec98b22162421b889115622622763c4df0be93b160ba82f5020d3b0e13987729d8305d41eb4ebf8a8e2d12724c53b1c91038e05380e29ce705d473985ee9d7b0b945e7484d88920f7c20145a5909a169275dc3e7097a10a275cc5930fe93ab60fd83049c4338842c98eac9d6f16cc2d78e429d6b020403f874a9d6702140448acb0be12b263768ac89d633aa44e788a117453aa675486030db2009c014863c998b331404280890b9217d2757c1750a9e316a609c5fd18253ab67108e3906a6351a755c5890b4e17ba754caa506aa236a73ec6011cf915ee2bd85049d4f14ec4db4a278a9a289a752c7090ffd39fe1458e7e8d970cc436587e29d471bf41d14ea19d36250a74fc5511c5d3a761f08497080510f6207843c817f13a4282408d811a02fa74dc36d16f53a66146828b11753a5e2fb878a9d2b102c1f74e939bd615d2748c4bd09113a0e741856e9d1f1b4431b4e8d89f63a2e14687929d131a0430086e30c713a1e05c82b89d0b0a2c30887929d0705642ba4e81839619a273fc1c5059939f63418afe96ff) (ReplayFast.packedGroup 6 0xc9202ac50104f20094013805511060cec157437d897a19a20a4c7b506fa0ae40a4880080ab01544548b89110a0b743da8f151b56223416e87b5001600240038d391d9621ea6d5c7b5001600240038ee700323c7469c887b1b561a2c3488f049b570b743da80290046002c0048007004e11b423484cb1e46230c20f8879007a1c0c33988991b561d1a791c54315bd34e617f8d389e3b0b7478ac53715bd3b9e16e86930052008c56f85371e253b2633e88c6983b00a40138f149713221428080551152002c0048007114e0d045c4887b1d92228c4148891014e151c3cd8891183a1fd2764c2dd0f361ed47644b89910a0b743cd80551152002c004800705fe2e2400c8bad16352e2628083410046002401382751a4a221c0f7868907020732443c829171114064428055110e140477388811152002c0048007114e05d4004800700163c8c44a82dd06ea09fc3da802500460ae405c82ff01f93b9e0058009000e22fc00380090016229c7918ee69e2b1a3c31f4ee78016002400388951dce22a2787c68517553b9e2a387b516893b5613f8ef49bbf002c0048007117d1406443888500aa140444188a91bbe1e543da87c304f200940058009000e009c15682fb1d2f3c544484501915209fc3d0832f05ba3a5c14f8be5001600240038501117d3a5e3d087b50f8534e601280231da901564428279004a002c0048007004e015469c8ee7114e3c3c1b38385071a0e3c03c8e9711060ed615683b5055d3a5e003800b001216fc42d85c3112613b43dd84c3110e1f4413f87a105ba3c744578e971c013c7613f878b056e17dc2fe81af0cd22272787c0070012002c77388a7110a1ebc6ef87951e1e208c76480189e1f01544094ee780aa34e440f8813071a0e3c2da80789a73015444288110012001c0058d39112a207c41188a700321e843d78ddf1d932eb43e04d3984f2009401382ad055e34e41da88169a7309e40128027055a0f2c1574bad8cd600a401386790ce62eb269ac79b05ba1ebc3e24b8d8b8215ba02ac05514830e3c4128674914318ec44c46758b6e2052289c0a71dcd0156442851300ee1c9c12887310e6a22840058055091229040058009000e19d445f48a191423c745c6800b000e002443c87b900a6015469a8ec90dee3c8c44a8d390f4e22fa764cf1d171a002c003800910f21ee41d58d391e1e229c3f98f230fe222543d38ec89e431e543e04f1d84f2002c00480070f9a1f6c4538f2510e53c562a3887a8ceb002c004800709d2139c78e4513910a014c00480790e4a131c26284c109761ccc39781cd042629040058009000e006443c86751142014c02a8d35171a3c8437b8f230a26225233ac0290046002c00480070cd619d478a45138016001c00488790bfa20543dc86fd0016002400383671bbe1e6c15c86490f8a02e428985370a66230a792c38506820c72791c279004a009c1a882ae9bbf09e416b82dd1bbe220a790c0230016002400380271e1e229c3f98815076e0ed40f74f0f8bfa1f343dc87950f152e360058009000e09fc5c6838510e534d63dc88a10bfa002c0048007103e202c4538b8d0f2a1f343c54a41904a01440038a4098330e1440a4a41902a29041c2811e971b09e40058009000e09fc13d88731106296619d831c948313940058009000e15dc42d84e9117d0b063ee878a84f3001c0058009148222dc5c6827911220a2414082c100160024003805300a2009401185371e1e14ec44088c31d5e032c52c835b01fe176c3fa4b8d9122001c0058009148222dc01280231a6a220413c85370a76230c0658b8d14b109e60058009000e290445b8281112a1e6c13c87c718321efa69ac00b0012001c52088b70502225413c82e91e1e1f1a520c7af148234d260ec00b0012001c2bc8589183a216a78fc81f176930a63cc8c2882530ec409483ac9df320744084a598f222962699c5510a5d290615982c10016002400382d714820b7445d88831df234ca78ec8c30b76216a160c00b0012001c45382c110e60a0c1448895110a1ebc16e8d3495b7168456d4f1b83822886134825885833c6c3e883031442002c00480070f2a1e4402887e10fc615e4197832b110622ec44882810afa221442d82c1115220942d588150ae20e3c08f4f1b8012002c0038a4111760b5c3ca8279004a008c78e88b70502306444a87bf05d23c6a78ec0090016001c52088bb05ae1e5413c802500461ebc17187bf1e37220429b8ed49e2f20ac3fa4f0f801600240038eff8a8e22fa60cc009000e002c140889505d2220452088bb05ae1ea43d587ad115222744618c190386032c16942c7837e0e1c169427980160024003827900321e3c3358679058d34d60058009000e09e400c878f0052009c50888990c7619ac44887990f8129662a7852e85831e543d782c09443002c004800704f200643c78029004e3bfa160c00b0012001c13c80190f1e2c6c5088a2084f3002c004800704f20b0441388a6858309e4416888b1482296445482c11e1e1f0c463866b1e3622442708f169483002c004800705ce0b84520424386f6090c53c4c6b841a1ac252cc82104f10b0613c87a9104222a213cc00b0012001c13c8c6b14b21ea43d788a9116e0b044094a5998d609e416b8f0f00160024003878f0f8229643358d3511322244337867d0a7622744558e671185)))) (q (q (q (ReplayFast.packedGroup 6 0x1c60038070806f001c01b4df7800e37da01cc0070071339e0038ce69c2b001c70a4af1800e2bc2379c0070de5351e0038d469ad7001c6b54d85800e361269ec0071a792ece0038bb2961f001c5874ba3800e2e8a46dc00711b52ac60038ab09753001c5d44a4f800e293a543c007150d0176003805c9493001c5244a39800e28e2526c007149930d60448085186930a609f81330641064e3cb81931851198e3ea86629e93125c2434f47845609da79ec0070f1e00dc01c866b0ce63cf27a2c131023d3d0e40785349e8319e40d488769e7f088c1084f31800e3cc279ec66510f1388641582f91c413cde05982ae9c43001c79e8f3706a2216458f87f31c4208b4253805d0dea04f40d482b09e7b0d443fa800706a20be41ee88591e7a38e479b87f31592129c37a8231056205d40594f3d800e216402b8d47163d3cee17c83d49e6f0be413a800710520d4457883dc9e670b745b64ce385f2338a738c2d71635388679b80071ce21b6443b879710b228e41ac86d3003200dc01c8e2111763ccc50a88791e73182439486689e6f001c42c8a3906b239c436c86d30032388445d8f3310ee22cc3d48a109e670b5c17582ab016221ea738c6d300321b6443b8281116e1ebc7108e709e631bf43818ce710f139c651e88ba9c432164441c0071105377e40e87f0910720ac710488185e60dfc6c840518716008e17982d28017034c167400987163b82003c00b0012001c0118ddf0a8e220402885370a76230c17b8e70804b18243968c6a80470144011802505de220a5a8c72910252cf63d688a98fba2d42451c81b10250096003800b0012009445f489d82aa035a44cc599185d224e3a885f0804f1a245844025804a22643d2800b0012001c0288893113a070c013802511321f1c77f87c30cd619e433e88c30f52228c455841f154e22a2449c02518122262448c42b0a69145e692864a80f3034c16a4053807a0062014c4ed0a2d008e01380251132002c00480070046309400c40238012001c0058f331156008c0298025113222443d18027167a01e402840239e62009444c88910f46009c014802309ae119c20d88928a2f166428b4f3589b21db259ecb3d11513cce0128899004e3cb2798c0271e5f19ac3e34ad18faa2b42796c67d0f8d09e640d881480a7009444c805104f230246b1889c804f002c0048007117e0b5c012889900a2014c01180271812227479781c303de07d4124866b0d1209dc7968a7e9e5f014401288991812227416b82791ac53cb602882790f561ea444e88a90716358a795c4e70a313ca62b78f27898e1aba0a3c72f0b7e20620a2c145028e2002449ceff11253c9612482769e470cbc3f14f1985ce1f02789c8190eaa2052787c2f501962b52785c0cb0a9e2bca77fc53b15a501e61cd839d00f134e617a817507a534960d782d4983b1f443f14bad96e62252442c53b117d00960058009000e221443c80250f5622543cd8c1d117634e46928019175a1efa74bc16d0bd9349602882f30d1e349269cc05105e6002c00480070a6e34e47388e969a7314dc44985431a72220260ec009000e002c01288950f36221443c87ab00a20b9c3e18c1d05ee3bfc43d4c1d8012001c0058025112a1e6c44288790f560b9c3e185370052008c0138f0b183a1a3c0fc87631e313c2e00480070016009444a879b110a21e4773c2e7142a0062012c05104f2009401382ef055905ee11f8ee682f305ec0bc829c9dcf08e41d648858052009c78744cf8cfa1f12256c4ad099d014602887af1109222e1a382ae80ab1e6445f405184f20094013805111060ab402a888b0016002400382fd10f6315445f4e878f3e32162be8c849b5713a42be8506914309ec16c8b6a866b0e5c18e421d866a0a7410e83ac90ff1a2433042b9841a0c92028c05300a20a5402a887f06ca0ae445480070016002477388c30b6236ac4408e871e1622143d788a09e170154445888504f2014c0058009000e0d9c1b48873063a3c4c40c4e878a9e0094011816b019203fa450c88504f6015444582d9000e0024005887f114e36ac4408ee711863a1c19c854f004a008c78542b980aa222c0038009001621fc45383391b56220477388c30a9e221413d82d9004a008c3da836f057202e4785487f90fe22a4003800b00123b9c46188a10b4e216c3ea859700aa222c5ac888491430154445888510fe22a41b787b504f60b6474388a09d9715143e148a19b562204003800b00123b9c461854f0a5e1e3443f88a9000e002c0048055111622143da8dab1102377c3d38ee71186153c16c8029004e1f043358ecb11412e2613d82d91d0d223612b83a690ff36ac44080070016002477388c30a9e16c440e8811102a223412b8f2310fe03c40648b890be521fe2a7887f004a008c07f853302d629d2791c8850f5e36ac44080070016002477388c30a9e09ec02a888b05b200940118e870205223602a888b110a09e4028800b0012001c1b38369102a204c43985b50b6e16ac4464f1d841a0e5c1924f0b9e1603fa723c33907590cde3d383371c8d2fc616c836917e13c4e12880790e5e084a782c70119e13b9e448853b0f4e221402a888b05b22b4a765c00b0012001c5d6867d114622ac01480230d263c4a705c80115c616926d5c055111622143d78c5511212e2625d8078911b382c03c850184a2) (ReplayFast.packedGroup 6 0x19bc7e18be916861eac21b891d199230dc66285b1104e2484674891898870ab40478d3c986f10dc48e8cc9011202142f64be9886e24746648089010a165c5f485370bd92fa62e48c4297870fac2154b438b92243433787ab1206214c48347e9903a1fd2354c2e90f8118b616a81df059d172664d860112221eac30189150bee022404185c90cd618a43df85371c7a1a34232891908162d0a2e4c60112221eac30189150bee022404380830b921efc29b8e3d08da11ac316840b0c921bf437f8be88b9318044888603086e2474044808700d201ac339891917861b8c7dc44378d52181c30288590fd2172421b878d009e01ac30184890aee02445e888f7122a1f342bc87950f1e022404388750fca1f845f28acd12320c9c35c88ef11f60abc416862b0eed1aa63f486a9122229cc62146a98c8218043544bd5823a0c8a539cfa515951fa604480850fd217b43f4878d00d2019c035804f0a6e29cc3018605091215bc4848bd5120623ac302860710b2180448887ab0f2a30dc3e18087010a020c03482d701fa030c47981cd05c20b7447d8ce311dd30de3ca80a31b552f565ea8a73010e020c06f8c3705ae0ba447781a903f21a442aa4c3794e6180448887ab1e292f5603587e914e6181430089110f56181c42c85370f2a2f5447587c30c0a181c42c86010f1a021c041806b05ae0b8c17488f311de03440d4853503f21a442154a738a6e2434539860919f52f563c68551018a2242539c7df14e624343ca85f7122a2d5c61b4a73921a02240438083009e19ac33c867d0cde246447f89111f8e1dc432d8fb708cd1fa63ca87df0bee1fa449087cb14e632444868cdb0c123f1c48a8b570d7e18742e98bd499b71fa449087cb14e614dc6488cfb1219334e3c782f3059d324649087a90b2e334c3fe4a7394e623fc66d86770cfa324266dca7311fe1fa466d892099a718043018cd29c7b335c47f4cdb8f521e5466d4a739f7e1fa44908597198a24543d48a73105a38f2539c7a9122a240c3e588fb18aa23ac7e48a731f893f2648a8bfb120e1f2c3d4878d018a395c7e2cc9512213efe3f4892117f6241c04480850106013c30486031222243401e866f12323d5447d8fb708ca14ac62388c68fd31f7c3f48fc91f8a1fa43ef8fc71f9224447df88ff1f96243433787ab0f2a28ea7e5c08901061814346862d08ce11b428f8df49f93013402786f70c061bea7e3c04d009e182430086f89f7f1e543d5867714763f123f4cfc70fd224647df866b0f2a16c458989069f8f1fa448c8fbf0d2623fa3f4c9030fd2321e034806700d615f42d589088fd31e5443a89150c06321c3f44cef946224423f4c60f0c2221643ca878f0f1a01a4033806b0fc21fa43e787d1064e242447b811d19de15d27e2c82119893f0e29b8a7e9f8314fc5ec4fbf8112021c3b888090eed33f635e8cfc9f7b15f43f04fbb8d72237a5e6c79d17993ee63a087709f6f0f942034fb58f4619ec4374ce999d230bc3fe89150fae23dc30489110f62184430788590f1e1e34034806700d61ff440287d506ce242408e8ceb0ae93ece1b788049f6304742ba4eb3920e16c47594faf8f563eae33b87c494c7026c5314bfb9f4a2fea7d3c0870106070c17b81f697f72fec488850d010e021404180671f4e240c3cc8eff05ae309c47581f7020e04140e18faa9f5b041c0828fab811e03727d4c6b90ee13e9e33587ad14fe240a5fdc50d17f61904044808300d619ac33b8eed11fd3e9629d89029ddb11ac776846c9f471b6c1fe86af098a0fba7d0c37f1f3e04bc51a4f9f85da0aaa7cec2750edd3e6e1a3828306393e6635d86989f2f1ec46784f95827a2ec47c9c01501653e4610786b49f0f0ab4154813b1f0d3e3e14182a91f1b0d0c1a2805c9f170a143038f89855a0aa431c863b027612947c3c23300b93e1633589110c0618e431d86d10922278c14282870cfe3cf41fd89a29f0719e470648458c221a7411888451ad53e061478291116d3a961cb8731103108ee11d8ea49eff095c1d480750e7921be35d886e9ef7181c31e4f7989f613e445b4f77894e04fc02e4f7589c21a1c479841f0a9a292c7bb8f791eea101c1af84a51ef63dfc7af85b30bda053c2994f7f8e423df62d784c89ef71c8c33382470ee13de67bb88f30d0e107c2a684e114963dd45d74f7791e61a1c20f854d09c2292c7ba846b0c0239f45bb86650e463d7c2d98533019e06f40194f75802e13d41f28db90a5a19943918eb69ee73dc42c98d47161e0d243f94f718fea1fc41a58b0e9edf15145494f6d94720d643fa4f6b8d123da60e086609ecf207c5818f631ebe17147b2c38f10293d8e40f8f618e6a0e344094f5f91e6003c0068011116d3d764148f5b84ea1dda7acc997130634b44b64f57850e18241428ce7050637fc24d83e107ce197c65c86890df53d56270882d0be936f604d8dbc9ea723ac0078011001a21ea7a8c27b05b20ada7a7c791059a0b440ad80d69e9b1bfc4a84f4b88b62ec261ac2ad012a34f2547c81d1869001e0038a8e9de3001c7784eb7800e3ada76bc0071dad2b260038ac88827001c2094e39800e38e2248c00709212da60038b689aa7001c6a94e6b800e39aa72ac0071ca9390e0038e429c0b001c7024e11800e3842037c00700dd380e0038e0280db001c0364035800e00d26d0c0071b41)) (q (ReplayFast.packedGroup 6 0x20e1f3842a80d71b4c3f8404b8096240a034c7950f7d019e3d0804f867209ec14f404d8e7e1ac2025c04b009e0224042806900ce01ac27384e9120e2b2c484854f0b4e17b2025c04d009623ec29e8921009e133c48e879f086e154c47f87a9010e020c034806700d61efc56f866b0cee19f416b8911121a2f240fc88f303520b744364437809a012c47d804f099e24743cf8085010601a4033806b17f62b2c64889090afa141c05182ff020d013602588fb099e247429e8921009e1e7c044808500d2019c0358537198a20b448c8bfb14e6151448385ed192223fc4848c510afa13a47388089010a020c0838105014614ac61d850a8097013c025855311fe14dc29e89210f52133c48e879f086e3292025c53d12421ea4267891d07561f2c0278089010a020c026804b17f6241c56585ed0b2e23dc5ac880111e6032c17880ff06ca368c62f48f78b2e2fec48380850106041c0828c4f17bd23be2cb88eb8f96200221bc53d12421ea4267891d009e1e7c21b89070a761efc641866b1f4e23ca21bc53d12421ea4267891d009e1e7c04480830a9e10dc76587c111fe19ac59c453d809e133c48e879f0112021429e8821123223bc47587ad11ee15e46438aa10bd92d5e17082bc91ef14f402788eb0f5a23bc41288fb10422464267891d0f3e23dc6778c8311e63e9c3458685197623fa550c553194e23fa475c9070a9e23aa47bc8ef099e24743cf8c3291df14dc29d88eb811202144838acb0b6217b229ec04f198a3acc2a988ff0f5a14f466089188a7b23dc759804f198a154c47f8537099e24743cf853d11d624443408c39121923ae29e804f198a154c47f88eb11dd23de267891d011202142bc8c870be123be04380890ee61ae446f868f121923ae0278cc50aa623fc759840f0a7a19ac3d686fd18f6192229eceb3009e33143d6855311fe022404387750dfa1c7c63d8911081e19dc324404f809e1eb447b892111de23ac027853d099e24743cf8c5517ae2b4a47bc8ef198a013c286855511ee2464267891d0f961ecc475853d0f3e021c0428c5515a61efc47d82d70cd60f6c6bd83670dfa29e247bc4cf123a013c3d988eb0a7a1e7c3df866b11ed2a7e384837b07452a0e1798d6294bb13ec52e491583460aba47bcad30f7e309c339891091df133c48e804f0f5a23ac29e879f010e020c477882d12322c2c4868ad30f7e2d1416b866b18c523be475804f11f61eb462a404f91d6133c48e879f0a8e013c48688ef05d623ec47b89210f521efc604866b184e244247bc8251d6523be2a38907099e247447b85471596241c04480850bda153479688fe809f23ac0278a830a8e2b2c48384cf123a022404288ef0a9a23dc2f648ef91fe23ac0278a8311de151c267891d17b6151c56f48f78b622a7a477c547099e2a8448e404f9596241c267891d0f3e0224042806900ce01ac1938b5711d6151c48384cf123a1e7c477804f11ee2b7c267891d009a012c3d787ab0f5223cc48889210b622084412891906c21af41ca8ae1122923de1938c00809f2b2c48384cf123a013c034806700d61f3c3e8890911ee169c2798a6d0f25300626787e3123923be47582d705d20bac17188ef11f623cc0d483bb050236a469e4b578be2169c642890895433acc54fcc9d12412a763e8832b0fc52a663c884f71e6d2a0e47582d705d223bc0d48c00895f12bc25987468b931c0465a44cf899e207441385c890b312142b744cf998a14dc42c86b9150624842678a9f11d6154c47f89030f322a3c48c86e30da624345ab83f50cfa187a547c7a9194d133e54189210f52331429b8a99121a2a3c3cb89070a9a133c47f4a99950624843d488590112021466485f10b2e1b8c36c8919185e2452547c90d198a1e5c64f4a8399922a0c3fa4a138d0a284a541ca8f1d66332404480850be2165c66285371206311c2a988ff0f5a02140418e4901722a7416b8a99150603f447988ef054e304254eca9d1541311e48187990a6e23ac54f8ad2951f3acc033806900d63324547890909da022404285f10b2e331429b891119563f0447f8553120623ac3cc8a9f17dd2fa61f1879290b333243f845c99206021466480890b92165c2f68537105623ec49087a912322fa46578a7e8b9320ac47d89210f52332448c806900ce01ac2e4890d10b20db447b8c2f122a39ec1a3886d05ce311a648c089010a32442f64c478f52311c5f488ea90b324842e4890d12321ea4027806900ce01ac6178801100a24543eb87d50dfa1b6447b89090d5e1ac42c48485041e39ec42c831309f615c42e98c918b4e2fec4834c47988e241c5fd85370aa61f1c33f88fe988f153c62388ff18a2326c58d4c478cfe335c3e34be998aa240a5a1c67f198d17263d489190f2e19e451d882b11f619e43cb8bfb120e2c6c21bc2e1188e0bac679404f886e24742e4890d12062d0c4888609122a2fa402788ff07ea33144138bfd1231013e5f48b431222013c2e48fb70112020c236865308c92fa65a189110c1217244868b570a6e013c7db8797086e24742fb8089010e020c5f489070f5a30dc47f8c910c3a19ac33c84671232196c413877499232d0c4888609122a10dc48e85c91992243435c86bb180a246261bc67d19a12fa62e4890d0a6e10dc48e850d0a9a23fc33e8cd10f52248440e8eb29687240c2e4890d0f56) (ReplayFast.packedGroup 6 0x16647e048338f5220ca38ac7a914f22b8c38a506d8f3a1e844a6506b8632409a834c71b0e3a00327bbc78d144d012e0258f769f0f012c7c34f8f80963e3a7b9c04b1ee53dc60258f709f17012c7c54f1f80963c7a441c04b1105001e02580069de3012c7784eb780963ada76bc04b1dad2b260258ac89d63012c75844138096104a71cc04b1c713aa60258ea88923012c2484b6980962da26a9c04b1aa539ae0258e6a9cab012c72a4e0580963812708c04b1c21380e0258e02801f012c007400d80960032008c04b002138660258e188de7012c3794d3b809634ea6a3c04b1a8d35ae0258d6a9b0b012c6c24bb380962eca587c04b161d2e8e0258ba291b7012c46d4bb580962ed2558c04b15612ea60258ba8949f012c527426180960982543c04b150d0106025804094eb012c53a405d80960172524c04b149128e60258a38949b012c52650678d0e1c84832c41d0ccd418e0258c4f001a004400780390ccd41862fc866f0c35417e156819b006932a629f8ca8a0bb1e6c1738a14a0b708bc0d65059809607bc5518040a0af0bdc714505590422c5a829c04b1de21fcc828c231055d3e2602581a91f11329e2a28ca6a09f27c41b7899495db1de43bd8aec96db0b845b6504d8bde17cc24f84e296db1e545b6504b809616c458b8811073229d4824c52d0a6613dc06a4f8d80963e32823c13f06c1411611982310561410e29685350aa20352449c74f112538c602582d10cca38c43304ad38a6e1e5451889912086270456987ad05d61efc49a867f0aa6268a821c5370f2a28c44c890418a6e15342a789a3126a19fc17587c6a07f1af454e503d898240ee2798577123215bc0998f9094631eac5185039872e0c7412888189bab057c6ea5037a06a13ec27c88a70f9622ca81ad03313e61f3c4ea50338f961f544e9503193de1f2c4f8502f8322323a816c6b50d5e0944108502b8096003c006801110e540960258f6d204a0d5c6a350298d5e1acc3089027849e0842812c04b1eda164c71c5023809616342c78ef11c713db60258f6d0fe1408625e83e7090d407e00b848104254076025847d00ba162c087857095471a2c551501b81a20b5280cc19d1c11405e148828f112940560398077202710a400a80d6a0231cd440c500f8bde17c42a684e29f2305547c8500d8bde1d7c2f6500b826a05da804c6bd12a140160af9004a00f1a04330500582ae15c2801c11506454006337894e9fff09243b84ffd883614b27fdc547128d3fe638589509c0f1a4c7034ff785c624fa7fac4e10bd93fce1d189549fe333144a84857905a3e72420c84110ad3fbe3d78a669fdb251429f89489fd705d42f94fe9995625227f3c5b51fcb1c944084fe38d261dda7f0c03f08c93f7e1c7838d10d93f7613983dc9fb717ec5ee4fd980961dbc3b6827309be351c55887f89faf033c0364fd582b602827e9c6b91a093f460b585f2857f0dd413f82be9f9f03040364fcd807a254a7e5c1bf17793f260de81f49f8f130c57d48458096121423e8115023a0174422806e964f1f2c5934fc5953a25027e1c57d1a093efe2cb8c2e9f731f2c3fe4fb5881e19c43be4fa790ea25427d2c94104fe24fa7d1c49909113e660ad839e9f2f15dc2b78133023d3e4604b811e9ed7012c40a8e3110213d36025800d1dad3cfe4a98f4d129d3cce06280b5020d3c8e0df82cc9e2b04ec1b24edf835e022276ec39b1ce13b2e2e18eb38e5e2042738c7311025398e12b873a9c93012c0078011001a229a721c4311c7b11a4235849d080d38c60ad8a749c2b00fc0fc4e07807e07da700c255189d37b6069852e989f012c6274b0b8f3a2c2a6a4c7b1192911ce307847299631ea46a44bcd8d2e2f323ddc2db0f751b0e3618cb098271ec46094da9851a36a239cc04b025e017239bc73700ee1ce267ec7cd19f923ce33d88f29b571eb456f40058062001264ac7d3192935863eb8dec88e711cc7d14c378a8a30da6a4c7991d95144e13e85129137226c7184d078fae358267dc79b1a9133ce3d487fc99df17ec7cc4b5d8f6a2d723ddc7bb1a0d33a63cd8f328d971f443654cb18f4a32c266dc4c71c01335e3c68e1498cf1e746334cc98bf63ed2662c70b1f2d32ee3918f6a95a31ecc5684caf8f3e36aa014c7b3005132ae3cc8efe8e231f54388432d8f4e0cb2652c60d1c0d324e3eb8c92993f18447c842c785e60b1a258c289096132761268e62810712f40414c9b83023cfa648c0971dbd321e3048edc98f7012c007800d002221e2636c6c91539318e025800f001a004445d4b8f971e314262fc04b0e66098457d8664913b025c44e4c5180960034008800f19cd2bee0258afa989f003c7214c4786821fd2622c2ed07160b3261dc37515d130e60d78ae89857004c0d18d3c984f1e8419c8c1185b231b2605c28f0f25300619c8c8497f71bfc3a34bdf85120e541664bdb8502032c17882d085431e9c1504bd78aa211b2565c7d115952ce617e82ac95971e847914ab983522aae17c82a895431e543f04a8b835e2ae2539c3e71bfd248605182b0923b083c358491989e62aaa488c1bb0599243600980b4920f0da460549038f2e19bc54548ff903e2c7a47dc40708d923de13d82ba91e71e74622453d85d6331a267c38b177910de33c87971855039e05180e6811317e4325408789e633fa042c77b0ffd))) (q (q (ReplayFast.packedGroup 6 0x438600680111165436607587a90f56067c4f387ad139207243068afd095a14ac3349059898e057c12b800e81d71ea43d5819f13ce1eb44e480eb21b2438421390f10c1a07241778afd0336056c7a6824920b143c63d4819f0f5a27243d589e721c21094876c8b301a22bf2870d0d90f521eac0cf89e70f5a2724075893d21d243844cc82eb21da22cc30584f50a6a14b4165853721df3cbc33250ed8f521eac0cf89e70c1a0724610866b01d624f4870899905d61eb44e48cc721d72a8c4d550e981a213dc29a50e1833e1ea414087ad13921eac4f390d905da0e2487089f106fe439c1c380eb03862bf406890951c6219a43429063098227b48748071033641640c7826f042943a63d489df0f5a272427a83ef07e22ff2873c38915f60a0417683871e9a0b42872c42721c7003c80550e1a1be14d416884f709ea072445950df81a20b2c6c090dda12a19a286dc4f709ea22ca86cc7a9033e1eac25689e6a0c71cb43958f4c9b031c843918f4c833f0a040cf839d20c6034c6c050d38de61dc2831c19f073a1eb43d584ad138140e638f8823102d12b614082ef1ac5067e3d587ad095a067c57e89c0833f40e41cd8395095a2c340758afd033d402e2128427001a00e225bc1c90c1a003c3998b28833f16c43d58935132225f463d89b305d6151c25b89190a6a418c4e684f72082279440e8ef90976402c0cf8d470be21fd4865c13702ed41061958e86896f1eac4d985b106ce29d425b8ef913ca0cac82084f31d0e2732820c7ab0b623be44f2852f0f560cac1d687c72082096c33589e310421dd2831d0c50a6a13dc43c503f8022003400788c28ca7418c62886530f1a14d281cc281095a360617782ce98f340fc4e244ad98f203442d88d81104212b4408500ba01642fc2f844ad8e4e1c9476b443f887e12b42214d818f56432c4f18c7901d603446c0854d2072428c4f289b30a3a16c4140877f05de43441668ed7037600d469e81a913ae340c2bc857d139a11fc2b750399346278c49a838b132219fc29e4d818f56432c4f18c790b6203ac06882811b0240e420d852d09ea01c486982c5033634f2869c7ab0b62106c4d9852d09e627343bc90a321aa27944f0857d10e940e63d590cb13c631e42d882811e9a0e6c85189e521a6264440c873113c21af481c50d385020bb441282cd1c02205a81cc7790efe1f8c54e8327207225f26c0c7ab219631e44d190d30b62034414090d905de0b340dd803509ea360286cc7ab13c619fc0758935071614f44c850d783ee07d41148276a1ab1cbc40c50d39e9a0e6c868c28105de3c8a865cc7901a243340e190950cd2109c29590caa17f04f405950958c1a182c01a4c79a12a31e41cd90be98f303ac3d6909501ae026c3d589c1219a1de43bf90d1138e434c4098ced104226fc63c89c4a1a716ac4de857d1359434640e8812a17f16d47a650958f5a1eac4e090cd212a42fc4c5838b21a14256869899d212a435420e8f4ca1a719ac140867d137e18041778f88a17f03ac06b8015217e435c25e90d30851435e3d687ab138203ac49782eb21aa331c4ce50d5a19a206416590c18d16199a85fc7ad0f56270486690bf133a430486984c92195434e3d687ab13821074865d0951e9943063d690bf133a1eac4e0909509aa3d3285fc7ad01d614f44975097896e10a2075c2810f5a0bc485f90c1212e432c06380cb219a433c76b90d300e2072430686610cd219ac20e84c3133a03ac4d685450f8d434e86580c721820a0417890bf212e433c76b90cd0c16108c0e18668a1a3209440b50cf83960e6c16650cd8e661cd47a650cba12e0bc414090aca19306ac7c3863ca18f41dc26a84c906be1192862ce1909ea14d284bd0c10f561eb44e08bdb218a13d484b50c58f561eb44e090bf05e20a04714839d073631ec2e190c38a9e38ba860d0bf05e20a043d587ad018602b416882cf073a2bec86189c109ee170c29a84c52182074c15650c385e20a0406190aca183040c07e85e7102142fe3d587a90f5a27244f381c317b542f61ca8818a03b16b480e50bb8e3a42e61358770a16f0a1c14288b2a16b139c3d9878aa1671acc357818d042142c617a8ad4a15f02c415550ad83860b42855c55305022f6c0658e2917e62de457d50a98f321f0442982dd05d226fc4b28f0b1265429e3b3875b046921061a7834d00b906de2b8856f022a11f402e417b867205ec3d0829d043a06dc420801e8c8f1f2c1b787b50c8e1ffa852c4f909f621e2666c3491999428e40e8b16a1431eac3d78966a13f0bbc1408f86a13b427449482e11249427617582e312b5426e49b82eb1325054e2fa81530bd542663ed87d912f13d3e7a79097837600da075c2d7212a425c1688f4d0cd2108c46180d7096e0b341c58bdf1022262c16b8821103a0b9c4a4819b031e21f40f780f301de03ac2f682b1044a411a84bc78f051a0a2c62886690846230a84ac39b2021424e0b5839d018e0582848c19d0c75423e4e28703138142360cd82a8a1171fd43f886e91de1389e3308e270cc9422650a89c0a10f082c00750858f522d3a0cfc791033e0d5c1575083830a085403b8e09210319a43308683085141fe39a8812a0fb1d942f7507b85a20e9a83cc33f067a017283bc683171d41d63fb907386960d2402e507190363dc27b9c8271ee541be19c8dce9f83) (ReplayFast.packedGroup 6 0x3d0c86283df1c32268c0b48bb5191a058441189e51b46278c47980fd13ae074c0f0863a8a271eac084851f0f5a270428980cb126a16c45e789e5014e1e0c3bc80091e0e2642832c26903dd2f3e3d587ad1382032c49a80a702121e0c3bc8c8d13222f3c72e897c979f1eac08487ad13820e548514af5a1d2171472d45138f56147c08487ad13822bd45e784f7002a16c4874852f0856153c26289351df242f44f2851312f92f3e3d5851f0f5a270408487830ef22f3c1ce85c520ca21e427a852f220e0b3c82b82f3126a264405390a31e0e2792883c7ad0f562704084839d051225f4851854f13ca44062898934a0cb0a2c0dd8078979f1eac28f81090f061de45e787ad0f56147c4e081090b623d0c1cd82c7214626444f290551032278c398906513c13d0e008842121892bd63d5851f02121e0c3bc8e1d15ea2f3e43c828b0376014416a82d113220e5417b897d126a0ca45e74af58f5a1eac28f89c1021213dc7a191010b8a2bd2880c00d0836396a7a1c28d073606fc80d4e1d8f5a1eac4e084f5082e1534298451f82121eb40e1851f0d163cb47978f430e6a40fc1ce8e1d05aa30f41468a2f0832230a70ec1090f5a147c79681c30d163cbc7a18735207e0e7438f89c50f5638740ae80cd212a199420c88c305162ef44c59065138e20747b550658efe41927a1c1090386147c3458f2f0f5a3cb43bf86670cc210643c7860d0c12230c4e18f43207e0e6c5de88131316208440e89c5138e419635e8a289e870e7406682d49e5f1ccc8324f2d8d16070c20f8aa3184228bc333878d0a4a43647a14d83873a0e6c25b900b1cb61e3c6c1451f838604243d6851f133a15148848f2d073a0b540669095220d3cb628f87ad133a44242a281c302123cb416a82cd219a0bdc06b801522021a24333842909862062796c7ad0a8a070c084839b207e1ccc79786011e5a26fa797c5451e5e1982884c7ad0a8a070c084878f220f21fc880cb2d138943f61ce90eb818e0b4a43fc71f10fd21be41288128a3f147c084886f051a438e32990dd884a00e2329c7910f1e070c334865321b3034c866486f838604243c0877900f214941cd900b14263ce472d8d830cca19a433586890e6600444558877115e21bc00c4e5ba1d2170c0064d838f1a070c03c85250736402c84a86538b6214d2292c07905aa406c8669095220600d228fc1c302120a2c3068079096e0e6c82b87350cc219ac3e383078a8e15144954079873a01e2084c0eb0f561ea43d687830ef227244f3895702121e4486d89bb03920c1c16882d505ae147c29290e30ca626644c2832905ee396a28fc7ad0f52272418387ab13ce042486d81c90f220b543c6866921e214cc29b86650cd60b4416b87c6860f1ea43d589e70f5a272408490db03921e3487587a90f56279c3d689c901a6042486d81c90a52441c4f8878d137619a486c8a1313bd04263d487ab13ce1eb44e4851f0212034c18381cb1caa360c627430782121ea43d589e70f5a2724065893d21ba26ac20f830721df151c4dd50dd82121ea43d589e70f5a27240689095019624f406980eb12ae43744cc82e70a920c1c2138f4d19762cb44f843078f521eb44e487ab13ce03ac4ab90dd13320424068909505ce43ba084c7ad0f52272428f852f0f56279c29884251cb243f416a815f084e03ac4ab90dd13320b9c183810911650c1e306800f0722093c4c28e2d031d04261b387830ef21dfc0068391130a0ca414f8109060d43f63d487ab13ce1eb44e4851f0a5e072c0e48eb68a3f1ea43d589e70f5a272487e84251cb2147c29180eb12ae43744cc82e70f061de40e190ad05aa0bdc49e8653130a0ca45e789ba8ca7109c69d83910726194a87ec53701d61ea44ab90dd13320b9c3d589e70f5a272487e80d1212a070c87750fd8f521eac4f387ad139214d487e89ab0d16440287ec7a921fa277c29b80eb12ae43744cc910585ce3cb2878d05921e144060e18c210cce28bc87882d4a1ff380433250fd8f521eac4f38a138c02284a87bc6850cc9437e75b8534a1bb1ea43d589e7038643dc87e87a90f56279c86e878f0d12199286ed0fd0f521eac4f387ad139243fc88390df21c20e1c391910121ba0b5286fc7a90f56279c87e87ad1392437c17a893d05ae1c8483391050ccd441e30686690e421c8c00750ff81a60e2416a50fd8f521eac4f387ad1392109472c8a8321c7109c1c4838721c543de3d489f10f56279c3d689c9137643fc87e8e59084a441c49e80cb21ee14d2883c0eb0f52255c17487ad13921eac4f38e59084a1e3c0e18aa3145e44164d5866b198d43f63d487ab13ce1eb44e490fd01a642540e182f315062a8c1c38e3113563b5c342842713be436433450fd8f521eac87e89e6a1ff1ea43d589e70f5a43fc4e450f785ea032c0e190ad004643dc1458e5921e2440e2128668a2030a340e58387203543fe068828d21fb0bcc85650fb86fe0c7a86fc2d1059a034c1c390df084e3d3287cc1c305e61a2487a50f78f1e183430582d101a222ca87ace31150543ce34290ed833a2a1286cc0d320c633244f6419f84921dca075c7ab0f521eb40cf89c913ce03ac86c852b15f943663d487ab033e279c25687a9033e1eb44e480eb02be43642d78afaa1b31ea40cf80eb21b243c43d589e70f5a2724334860b21d943c60af84c704ae)) (q (ReplayFast.packedGroup 6 0x63a886c607051e365a1e2c5eb0bda0f1488650758b52442c00b8405080e116c24e90750bd617b41e2882ea24f27ac21b89dca24b16a42b7512385520abc17e80b2a24327bc4f58bfd13b9447e4d889b517fa26da88dc9bf138a2ff44e1510b8b7e442c83ad11508ea41d288ac573061a1fda885d1150b7e446c58086910c66181c14780170cd6100424b849d193e15bc2b984f310220c64186818f03be0aa48858537223a447c4f789c7135227945a489eaa23f01e43d087bea23b253c4a4895312a22d244a2511b8c0e16fc147880b0f2613cc34891198c66181c14780170802125c24e857309920c642168659031d44562df911516021a5488bc45908b617aa88ac5bf002e202c1af9113880e101424e84490991444603c893f12a625344fd8a10a21b11d483a882ea217095c82c85ed0bd60544405800f0e6e120c64f445788ae3cc624e8400990f3cc43818701190e21e2884c2d705ba0b447af405380a621da871c4a70d5d438602e847d1c05400e7c69002a18f056c0aa8324a15f055404b80dc857f1ed415f50a180b2016c1b15077905a3faa7d5c0790cde02227b3c53b0b4e272242cc4f910b13b1e0d482f905613ae637f85fd0ce6192246dc82b1d72236a74cc07905d23eaa6d0c5b30b5e360e00790e09ab720b47634d03893a128c2fa4c8f8d92323a612c26917df0e1c1ed488b84ea1a240fb47af8506222a067c79717dd01e603c87af019d2e4e347876c8f53017442090ae8f03066c7e4452389c22e4a28dc68f1f11033e74c8d5b0f5225bc28d80cf12bd146e2e185c51ebd033e3d4896f1b42356c8508e990f02107c2138f5f0a460e641c7815112b2256c06784f30a36258c826881d208225b2067ce991ab642843c084271ebe1ea44b78523071e36844b580cf083e25742a2867f0a5e153c87148f38f260a1414380388a47356c3d4896f1dc236844b5852312da033c8508d5b0f02107c212877f184a153c579852f12c613dc2be88f321b930966d0896b2142356c3c0841f12ba151433f90e28a471ea44b790a31ab5033e74c8d5b21421e042138f5f0f5225bc0ad80cf214625b2067ce991ab642843c084271ebe033c21285230a5237dc0aa841f1b4225ac3bf90c711e7340c88647818f5225bc6ad90a1184a1e0429988f301924334412881091e7356c3d4896f214230947b3896d0f0214b427989630afa13dc2998da112d61de483b80d48f0336844b58d5b0f5225bc8508c251ece25b43c087790efe360c4b286c911e6442448c8fbd12c523ce2a888f312b944266ad851d1b4225ac3d4896f214230947b3896d1b06259436487790efe324486387e0a20f1e3c15650c78af215f42b889629b0730948638d82a1ef18040de90f6a18f42843d4896f1ab6431c1c78ee0a183180486050c78c024334860c6850cbd360e8508da112d6356c3d4896f184a3a646c15077871e206439490769b073d9c4b6891912c615f46c1838f1ebe20945814d839ece25b440c872919fa25a2612cda112d6356c612854d0a9e4422612d0a12216360c3d4896f1ab63a64296853309ea13cc4b190c1220e259461280c91dae433401f90c6984b36844b58925213a151c6125107a14236844b587a912de356c3418e7d220e43344b4815b214625b4887c57d19f94306885803521422574860910da1e62592860c7af00f2257c03c8d5b0f521ebc4b785b11b4225ac850878119922f744b486c90e524302885c0791ab61ea43d7896f0b6236844b584f70a6a14b4062854d2213249484e8b4312b9441e304872915fd43ce30090f2a1c742743e350d9834a0ac2867c52d0a5e109c0648f4c9d331ebc03c8e990f5225bc85087351ab616c440c507790ea25a274cc0790f5e1ea44b790a10e6a3a644068253071a0e5c4ac8f2d12ca41dc860cef912d941de3d780791b4225ac4ad877918d93cb630086850cc13a663d780790f5225bc85087351a36356a72dc41f218138762a780d49b431ea43d7807912de428438f8d5b0b6220844084d838c1a182c45b4cd38b6233525e7c60120ed2ed60ac8289064a375411282128a4b17142e18bb5039614943c7828b21ba19a2292c1cb05aa14942958ca4976b0a3400681cb20352cb6145806c9147032c2a78533162e20441ce8a748f57032c17a82d28a271c9c451407980f21eac28989b28f5b06fc16a410987360e7400840eb837e0b4a03cc51302121eb40758079135921be3458419145d194e17b90fc8a3f16d477c40798386147c03c86530c1a12dc1cd8735187a19a429590108ca7070c28f80790a4a0e6c1c5900b1cb6194c33486670f1a182c84a866b0a6222ec29b82e70f8d194e1cd900b1cb61ccc00888be8a3f0a3414590e281d703ac4a38513821203ac3d587ad0a2625244a781c30a3e194c3068d830a49194e08487ad01d6144c4a487ab129e147c32982d703863cb44a2854510fe1e0e59689528ca7070c03c90ad1ac6433c86c8d83096e402c334451f81d6144c08487ad12921eac4a7828d0516225421286528a27042407587ad0a260b5c17382e90a3e070c3c1898b125e0e2c02890fd219a21ba3c1c1c30f0624a406582d10ca6109474c478383862f7c1c58bbd1b520a2c32984251b41147e28982e905ce0b5c08480eb0f561eb43c089c1132224d41c580cb216236a482b82d3058e334c1458da11c3a) (ReplayFast.packedGroup 6 0x1bc1fd8e3b23c71e643ca89b89c77165c3df8f6722d238ec4ba4b4fa3b20e9412980790742165c3ed86330cd6478416b8f211306265c5a789f29e4301e479051e18502310c16851dfa3b2454c1d280771a1a0f148c4856ea3bb27b435e89f0a2a716ac8a951db9316261c4c88b491329476603a8d0d22b539e613e8e78a3af26e48eaccab138d474e27185f0a3a326ec4cc89c912ae473e1738caaa39b27cc3d889e4a397264c6628990a39326ec4ab8ebf1279454e1e29153239213e427d918900da0e7a8e4c5710ade055c68691c780ee0e7a8a9ccd10c520f141ce91c309f213ec8e08573023e01648a951c589e6470e3c985710ade02748e0cd0d07c201c28dfd0dd0a6146d614082aca0db41b48da51bd92fe25ec5fe89809ff33fe44a751bb92da25544e387bb127546e64b782dd12ad46de3858806a36b27743d2895495bf01e456f51b381a2108401c51b19596254a8d7c09701ad46b64f591a98e1627928c8c97b142226026f1c2fd05553346668835f1bc646441e283f1235a44548ad85a9235146b66028de3a32233441e28de2a357003400c51a5862e1e4a6f1cde306be456c1b391a4a353004400688af10ee2ff400c51a5a25e0fc433591a50b2e45ae03c916aa34b0d7c3358a5d0ade13e427991a1117e40fc8cfc07910a5378e897835f22b60fc433591a30022003472488af10ee1afc6f1519199a20d7c1e291890aea047418b919100dd281e4fd8a06a337165c2d38d5d225a46528cbc98905c2257a8b4c8530a8a2672668c35f22b645ec1e283f119a2467c8b483a9074a466c6b291a10ade165c26391a50fb60d9c8cb51a785022e428d2c82923320edc3fc516986be456c8d18d6522d215ca8cfc35f22b645c4335919f07520e948cd8d65234244928cdd17b06be15d43c884f909f6101401a80372335467e1af91a307e235948cf51a38b7e15bc8d0c4f909f601c28cfd1370aea15cc008800d15f639243c6880f115e21dc3348bcc9acb00440068d65080d46762d48010a3370b4422d83bca33320a43b9517d9e8a1fda668c35f078a4624668856f22d21f6c2cb824904ae45ec1b383f122fa465a3edc7db0fae1f4c4bf47db930a1f6c4f6519780f24656400918d93be27b45fe89f0a2fb209c3b95169901a1fc2668c35f078a46242ba856f231a16ac8b4918f00e645f422e845b0492094c8bd836707e219ac2d383bd232a33440c881eea32b01cc345917c877b0efc1de5193812245528b4c35f231215bc2d580730742463c1af857522fa117422d856f0b2e45ec1b383f10cd620bc89085f5025a05dc08f8f910122040c178807922d146461f28792a31f37ec4c187db13d54636039869322f9462e04b8c9122aa041a8c4c4f909f601ba1dec3bd0be9461e6db87e2a30b37040f751839372214c4e35181934a45fe2a289b4a2fb101420480151ac945ee22c849d081145e624e8772a2ef1a4c204517590a626d28b9c05900b60d828b8c44907be10128b4c80122513a4e3ca879b12a918866db916913b90f161e280171d261884303863322b245bc007811b02be15cc686847d041e100435886830d1a1cfa8b7c28f04a645b6104818ea2b30e5c1cc800e8c433a4c1e2801707e2101c1af840500b2116c22e84490c42057c82c800f194a45628b5d12d100237828b4c9eb0d7627ba8acc15f001e0e441cb838104122bec14780130cd6456459280b522ba063c0f486930b4e03740818d592222345c8b3d09d0f8145763c687f7061a15d28accc9f0b2e0d9c89680790d26200451ec07913be26644f88a3d12dd188664f828f06ce19ac88a85730ade44bc08d83190f1a003c57d8257072e063c65281911bc2344431089d7198a27626f0cde113e544b683a912c9d27005c00991590f1a18a4203835f00b23a4c2b75159878a45743489158a2cb37243eb8982a2c725d475f8926a2bf095c12786b0a2b30f148ae8449002e0fc4203835f22b601648ac8013001e047c12b86af22be15d42798ca522c61fdc3f8882b0336350a8b1c19106ce19ac6688dc9225b44b44f94cd19a2244bc6685161905a1dca7b3cf67137533463108d59136226fc4ef853b19a1457e009811f0b5615ca8aec017080a1004303863300b2125c8acd15922b7057c0ab8572a2b3004c0078afb023e093c2ba8791031d455e1ce839b001d4556097811ea26b01e43df43c5802e44d41e2847522a71a4420051518206041409a80b4a29f41744a4514d936e139c4e2514589e614b21e2c3c50b5245128a5cab10fed4526420914785da0aa289fc28b002e10040dd913ea28b01d400b8013228744f42b9514188b61124296513f831e016c10a513d823e016409684012277116c22c85eca26b0f1403a835f0026005c2038059023e44d289cc7f707761fc289bc5bf0ae544d62d48572a26727b44f98bcd13bd44a68368de09ab344a46ac89c8a2631efc897c7950f2e2772896c7cb0fa627aa668c7ff19a2444e4ec870b13ad0f161e2868f222544ae53f89b2a22716a400b83c506be101c24e840508b6444c3aa85eaa21b01e46684d598f623562688cd1113b217f44eb510b93e627ac60789e4a0eb1f2c3e689ec878b16a483a910b221a116c22484590d060f1488c51298f6e356288ccc9f0e6e1322886d10d0c66181c885828f002e100488c8497193e15cc39b83190cae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c668516b862a16241e2924b09f248141f283e107e245ac27c91a4a4bb26c442989be9a531884897861b1a5145ae8b583970b7e004292dc7c124b3259416e894ca4af081c35a51a5a34a15da92ac68f0d26100a902c15f2409494e3c98291051e37da726ce4d137d49463148792a49f16ec9268a751021290e2df872f148549362dd9144a40f0a0c903524b862a491e9128baea483457c10386b10d6a489e241873ea443056c7a651b592d21af44b540f981f217ca1e2c315078a18a48da915f244e005c1da8cdb02be00421dac4f9076937763c98ddd050e01b21dac015090a0ed28dad247078a489c1fd9241062a18cc251924b0b121f6c00a815f0af219ac9269221236a0e841d482f9108209242e685cf07b949360af85a90b9a172c0cf8010a36b15e414092332369492e2d39240a493162c02e52478b564902922c9b909ce271a921c285050e37da920c315244e005427c83e1076948ee4db89bb15da26ca91bc9b5246e26ea910c0791d26488491d923f97ca3e9e7d38952a47b0abc15482f1016548864ba8973244214e44bb51b580f2478c8da80b305e20aa45f3923b937226a44e392398a7229fa91bccc5136546d68da923585ae38ea919c13d027e0aba908c075242148c617791b4a45f21d44bf522d92ee02ec493522b90823b1a914c2571021489e1e28315244b1a445d852238f361e644a3522194fe25d28a4c2812291487e0c7806ea43b151c29d892e9fd720947f5521b932e27944f79215a0ba2552668c4c700210f161e28315242a1574668815f09462ebc7db801719b6004290ad215062929ee102800f0c2229ea90cc15b02ae01b414680a0a42f0cbc1958942a42b0d7c5d7801509f20ed2909c97b159a263a0cfc257033d484603b83a8a41f31a408f520d85160a3403843b5876a15da902c07502ae34342bb43c5862a16241e251fb84e64662694ca7f13610f1618a8baf06be0fc41e28d2922d7165c89783670cd645aa694c3f1062a128c8b88baf0812116c27c852d0af247ec4ee89b9138e139c29d8d28a3f7463c89786931ac947de4da91e59956270a6b2c6210fc10f1600a83b509f216ac2bb43b58266055c08f4315876a35948fb8629062a39ec1a4834b0616017424b86b4862b0ed48fb862922be35941e28367062a47940af91f923f60fec03c9205116547ee8f2815f1aca0ed48fb862922be0c541e2836723d247ec26390f10022482e72487cb22290c568fb86291aca0ed48f2880f23f61ac42b38315168d47966b283b523ee4794904c69123d1481e7c682aea40b23bc45351f79aca0ed41e2836706be456c7d891e523ee47ec40790f1098e0044902915d0d6a0c2c3fb52058dfa0e8c45351fb8d5e1acc3c683190ae947de12b8a1f00dd47962b785730f1a0c6435a5115801a01e48ff4d65876a3594314915f078a19ac8f2815f19b6004470d83ff23ee39243f8914b222947de0af800d00f20044815859706ce1f44901800d00f2004445f85bb23f629fa8f2c3b51aca18a41e288590d22386a5afc4fb16be00328ecc15700da13ec2b84e1ba3d2386c2005139825a17b26b2c3b5078a359288ac80d074940a64b282e3126535961af915b19a235948d0856f19b6131c7db805b205135961af8d65002215d4203878d1c37016c8164cd184ae386c81443b5878a334431991d9076a479489c87f10fee0d241a5834100ba125c1ff83fd222a165c40691f7074d47fe4598597100144e61e28cd10c660ed48f291d90c520d9c3359139225a01e48ff859723f24674901c801116547fe03c91ff14ba47f427c9201917e214c46151ffa25a13cc8fe85970b7220046c151fd94ba47042b751e580ee093c12491891a1a3ec42ba806f061a04541fe91e4a3f3003425f8fb0a3ef18a404391e91f6201c48e2868123f13ec627d8fb0a38b22fc46188ab119621e28e1d19f118544e62d5839723b229748e291c100f2468c0088b4fa07e214c45f417b82f205ea1dacb4f22720ed2745c07923721f02671c9ed135627c44f38b49139121ee3d0879f128d0ef64c289f312ae477456543b59d1621ec03c918f19a20f141b3866b2386165c1da8e930b4e1a4440091d10f7d0ed61e28cd1169e3a2c43d91d9075201dc68691890c660ed422d845907fe21041de91f6876b462412482530c660be467191f7008221041fe806f050e02b41da51f78562464c2ba51c3a3b20ea48c48629238521ee5a7838723b20f14335887b0b4e01e48fb8e930f7e47ee2d4888580220034442903ea3f31cf462851f78b52439a8faca7f1371450e03c806890f72d3c8ec8cd10c660f148fa879109f213ec8a18079117e00dc01a889505a23afc17a887aa3eb334431483c5238547ce8b491f1933614fc4d651ef8a7e14ec4cd51d1a3a226ea736ce6d12ad47b622d91eb889245128f4c49707c210028d9c52f236645128a1d14905da125c8da91930ae53a2e66883c523b218a48a18e8aa2a72104157514389f213ec8e085ab22853a2e2d591c2969f47646688629078a454c1d083a500ee46246868b4f0fee15d40988e8b023d479611a805ca3bf45a44c451d1935614e44e44b4fa3be165c8a987db06ce2d3c8f28079100247428f3d16905ce26228f2c5a723bd38ee03c87c0969f454c8ef83c523b20e941d087db19a218cc33585a700f22d3c17891b5015a) (ReplayFast.packedGroup 6 0xb4a8e8c70b1d2d2fce4dd91d11cc21422501ce1b141a31a45f98a030d2247a489fc4f30b4e15ba74ec82f0b4e15cc2f5854f254d280e501869100f219ac8f18401093a1a146718df90a6e44ec0ba85ed0b2e35866b092d512fd280e348866b14052bb63ca89ef13ca49bc5764a03905e01e48f184011bf212748b985370bd61f044fe8a03050e47fa73fd28713e52fce70d8a0d18d218cc314831517e61a448f48401093a3a741798da9259639fc89f4e9d80b2169c78592a70ae52fce5068bf31c3631a418a927b0d0a3a726e0c1bf1b813a768f48401093a01648f18ce3078a10b439b8079231e1ff42cb857309923e443358e9d0aea484c3e092d3837e0b5c1694e9d89f63a726e0cdc10599445e04b8034a01340244a94bf398d21a3c5f94e5f9cbe261274bc97d06da26425f9ce1b141a31a418a8bf29c1b05749694bf380ea34348f18bf30d22100424e91170cd63a5c29b8e0ca5a705542b94e619cc226ea88bc82f25a52fce59680730c6618a488b92d9080244fc02c806d17e613ec08c80cd01422b0405b52d988b6116474b511780ea343403986330c52445c89f806d02324b5e2d68572a5ab30bc4c05117905e445a94cc79513e5386e63492990d1a18a48f484011c361abc35a8dd3093a1c6c9699086a53331a43429298a5a716b42b9814d0be13ca62418f28a5a30804967c265046947fe03c90b7050a459443988b706ea47fa966d087031d4b2e01a803700453c9e2418f26a593255c17389989ca7394c4ca529b85020bbc1545299941a31a4314927b23d2100470d86af0d6a4b1c02c8013253601d439f528793322db44b7527b8d2231a2935c5a7228944962419124a43f1ac4700921f0e7d3a5e2d68e96a107295c49b4e9d8f220b54627926b006d2e3640c92990ae5087e3a5821f0e8d283663483151d3a1704964908315c22e343c884fb102a20943488a0ca27748744d685431259283603c8c690c520c5420091e900b2127435a857324f64a1c29b8a0c971b3a742e08571171a053489d91e8a107170403980750c6618a4686856f0f2213cc27d881900da1cec34186570802063c02d9082a5931704962c3151e254aae2d592aaa4fb0ce44b8520992ba25ac4b389691692258289ec719102d2b7603c8adc9d3b31a42d58e9d09f644f490485729d3b16ac63486290ade15c48f4845b08b217b40968e9ca4d71e440e282d4a33b1e4470491889d3b2f8c3c94c69975e3a7427d8407080a45ec1af805908b649ec6345163a2c625028c6d19d12bd31a674e840700b601641af84fb0f1a2ebc63486af0d6a4a6c8164c6998d23a741af8baf09f6101c02c811f0ae6165c3f887f70f2249a418a83f10b5620ac2d48d43231a4656177927c9dd331446528ce69d3b2ebc8ca8e831d3a116c22c85ad1dd215c28cad19518d22ebc18a866b080e10141af805908b611742b78575250a01e45f18f910b52169c3f888831dae176c07f89f522cd46f60478034a33b0da44c45195975e49ac2d48d0d0aea101c94a919ca31b01e43ed918d232a2ff41ba91bca52b1a2c2024bfd92ca25a45fe896a98d331a494a878d09f62ebc203840522f60d7c02c805b08b61abc35a902d253649ee2d6927aa53f0be4156529b823e421c2638572a52b49a494a8baf225e19ac96285a700f24a7c34a845b08ba101c1af80590aea4a147c887bf0f823d9c16b8103243a26c494d89b8a58f1abc12886b4a53f4a7c63452c5975e49aa961c2dd05d22492960c97b19ee259294acbaf25294afe649896aa57b4af4381896b1926260295ec97d1926259a95dc9fd0f81014e0068e4918f6003c0298d82a573080403792b78372063a830c00d1c9231ec007887700321b2483052b58332063a959c0730e7d4ac64c08be512a54abe08c806c965b0a3459652ad8d922b2a94fc609157a2ebc203835f00b61ad47419087205931a693483f1231e31a427d8baf080e10148bd835f00b2116c345807924f6165c2d5929e9daf3b5c8d7c1bf059a0b5417b91aea557206494c856e98d32ebc63452a9834a0aa2953c82f0be205340bb52a592ca00f44b552a3807a2652950ca07222131a6203840506be0164345856f0aea31a46f5529fa31a4a761e287fca53726dc01e89b2a533130468652978b52003a94ac35f0b5615ba949c79713bd4a46413806aa51f25c41b78958a51b05b47aa528b8c22421c35852898c22081435a5283821e0464941805ca50f055408c82d5030a01b288bc5ad222d4a162b792770ae94a0e725806ca503464c1574bd9938e27945ec89a8a4ff0da44b64fa59a323e9293ec2cf059a00d40e28f4ca4f715cc774811ea4f30dd44af527782b2464a93ac92f0a7e24aa939d12f0f813b5e0068ed7189e0b52938cb6f0ee549be4c1837512d949b68978de0a4d70d7c2b752698d261012933c21704b149964bd836d131d100e74e8403094615ba931c98306da265a930c70b1969497e4bf836d1325492e1368772a427003408f520f975e17aa633c57918cd467602c920e99a30da44c74c67a4261f946338d36943f1ffc1e2c3c50e061c044f043c593c61c2c4f443178b52132218ad24b19a218cc1e284f9143e48141f283e1062a128c2c5805d0f260c5c1848577233a46961278249046945ae35e899499a30f14925916b143f0f941f084f90d6a457c50f83190aee)) (q (ReplayFast.packedGroup 6 0x1bc8304a6d840e046c52e8a6d045e3a9490f861125c93a96749811b1d4a4182201c153031215a47498a0304ee06dc1038a5d11860c5431486330d1e100c18e8235051e0a24137887900323b9e4fe8a14880715bc2418571023606dc10386b11c022974536833d25724ad445d8c7b1dce21b20c4c18914063dcc2014ed7a5921f02201c2771406100c71b8e83214a0a3c18a91850312495424e805b23fa49a40a98a0304ee100c71b8575022a165c46183f10cd60d9413a9133225a01e45b7cb6f22c1100e0c491fd04ee1a4c2014189918647f49348a03214a09dc0a98315031238dc741906d0fee280c13b831502a6230c8fe90a524d2062471b85751d0641b41a08079051e3b5a8cdc1bb059a07a40c74ed78cd616a42d38ed7247141b614783f120da44b48909187064e461618e8209252d0626147919b04060c741a4822b03321a5422e80790cd641b43c981892309492e3938823249549a613b8315255548e688892a11a2e1f028fec277140618a460590a4a33715bc2b88497022a017288cc96906de264a852c2771406054c18a866b23fa38dc7d888950f3638ec779c035006e0b5c16e82d3116d2e3608d832491871a1494a456984ee280c2b481b6838f0a3c3068f37038e003a2b4c3490fed14e6101818e880b13ec27988ab214a230c00c8ef3115d09de50182771ee6280c13b87f70fe2446429c835f09f61e3420286af0d6a2fcc4048568880b446429c8a0300f245c41af917b09f61e440a98315080a2e3439b92d7062e48e400788cf03ce44260ea8258971b377c13b4405912a00dc01a806f10ee01c403680192212284213bc53924d2446429c840508ba116c8b8835f22f613ec3c6815314060c54335827725ca2fcc39b92d7062e014c91c82090372079c12c4277a0da0d7c27d878d07e209dc64f92c71486466a13bd06d080e016c02c8b8d25d201e4979923900ee16fc40a906d104a0d9413b818723094bce3c888cf063a16ac1b288250bd54ba627d8791112a00dc01a806f00e2429400c91091429446694a85398d0a14e2827d04f12d514e6501853908b647a496b84570a6e18cc27d879102a619ac03c92e91d26446444a8037006a01bc03892f2a233280c319853908b6115c8f492e925ae1a3c88c52fb905a35a297cc99106de259a97ac9a3130e2fdc4ae5119a3d2280c64f81531d2613cc21683150cd648e42d4911925f22052974c4f3085a4b5c27d878d1ee6377c97445398d0a14e22b4c3130ae514e631984fb09e61e440a98a030cd601e434891e925ea3a4c96b8569117e225401b88ab006a01bc03888c30a724bce88487c48ad3280c8f492d70802127402d805909e610b43c8878d02a60c5497d856906ca20b46b485a925e515a696b87910f1a0c7c0c385691e6e17ac3aa8316a5f747a45018c9f25ae054c7498401093a13cc216866b247216a42f5911925f320948f3d11d00f21efc8f387c0a0df1f344c8906f13c54bde5a4899aa5eb1a44200849d09e610b48f4863309f61e345018f731bbe4b5c974cbf30e6e0c5c973d23911564ba485252398f221e3491c52478a7628c28fac20f064946561419250997f263c35f899282a7491c18a8a0325ce054c22d840508020164319805b0c521a3c89f8555164a3ec465f8537050619ac89182fd167203ec8ca91f4a5d300644618b49115d48e600781b91e6d47d6193913f00f2478c97492391ba247d28cacc9f258e00dc13b81ee971b046c2e08b8c82a7054c202868b23294bce0078f371c12091c3b952ed80de01c48cdc06d20c146560a984050d26280c18a92e725ae054c2038059164a45c48bd8fb105060fc433592ed25ca327c0cd86210e6e0c5c02992f1041206e43c68259197e46542b7825b24da466c1e28bfd0e92413a96bc11b25ad4bc679b81b900a54bb689f80791f622c942d5856f0ae61e3408d92ed25df3444310912f0c3601e492e52ed94864b1c64f8b4e82a71a140a9516d89e6315a79bd16d001d054e34781529d3b268c29f89c0997f0a0c19d8ee51e6d054e5018b250c6618a418a92e705060fc434884011ae2016424e8cbf02a52fce64f80712319054e03c882f23c63a742f581530b2e16a459c80a317e64634975c3c5225a1ff28c6c6af258e1cfa65fca03062a1a442008059231a01e418a92e71f6218cc1419123064e2c948f186290cd616ac2b983130d6a4ba491c8dd1137232fc4d45239934e26dc91c89c4a5d326d48c08a7ea5cf0a0c24b835f1f1a18cc18e8c77240e047439c820704064702706ce0d01ad4b96037807100da014a971c03d12f54b860e582cca5bf1c0c32752dd8f3a2a7296dc7910aea3a0c5f152d98f22490a91dcdc90fc948966e487e5242e26144a08ae712e148264ba885312ed477e4c48853131546369268d9f098a10aa634d21724fa2502501ca03244a31a27a7c0c71e99386e3f287e11a6e1af44c08acd132928362798976940731a43428a0d00f2386c6348a030fe21fdc3488315104e20ac39b86330cd647a4200849d1a8644fc21683171e9e477c3cc8975231a48ea8efd2091bf2299c8ef4f4f850248c4177928509f6465431680c71e9d4b563818cb4a54f01e495d5287996a250a501cc690d1e280a93dc5970bdd49d693a85490a86267292fc97306da261a8e2c00f001a47128e8c80123a2497a8ffcc4f1e9a) (ReplayFast.packedGroup 6 0x460c8b58311169e046c852806c969f003c5a74deb81de128c34791e300f218a41878579062a19ac8f4840124ae13e439b9133225a465408d8deb238645ac8c151c3862a03bc18784a323d21004347862924ae1cdc27c9133023637ac8ca8579010e470a6f5c3df00ae128c83c8deb04de004426485df239b17841ec51c3a25a478c8b589b913de26a44f289fd0a8a235a8b5c7e50fc23e9c8e1833922d5470e4f6895115ce264a637c737085a13246c1800f18f640fc1e28c6ea35349fc4c151858e4a205c3b284c898df22ac63788ae809b495c103856509064294775804d064145f635f898ea2f300e401a8532a26715dc8528eeb05224702894c27320f208d2890d0790641447e3db8c6e9a2f345c4a387a312990c3e0778589061d442e07b83d2a14f0a0491e455b934615144d9430f8ab60fc433585a700f2429c187911f10a6446a187c66b01de15e42d380792306128c2c5805d0b9e1734187907d23c60c54885866b00f248243e08acd04c60b5c1ed91dea21703bc18780790946162c02e907d23c6157c18a866b1dd607fc1908deb06860a2495d50a781de128c34791768ab70c3c1f280ef0aba4b1c83e430f81de157c2ad83150cd6280c0a98f4b061e2ebc5279251214a0a4445f8df723850c3e251855b0cd6101c9288291051e0c3a852c28f04060c9283ec5a90b5a0042836d1db132535666ac929c848b0c7412283d49bd718cc1fe8311a0f20c4402e4ceb84da0f62668c2ef055506267a2928081df03bc0c483e109f215ba10bd07d0bd903be0c483e109f2005407782170aea3a0c8be42178b56085a51dccd112f5085e0c483e109f215d407780151bd604b402c83e508063a0c18a821719d641b44178a3b08b611642fa4a3b905e44bc33585a909c601e451d85f4a0db00546f5812d1e8a19ac2d4801100f209a41e982d724e533ae3498315031203bc27c83e107ca100c2ba80151bd6085c02c8408842f005c00a83e109f215d46f58057042e04b47418f4507f61a3c34287370b5200446758079231e165c2d388c319c533ae13483d303be0962461d1d10ff903be077818907ca0f8427c857511861fda13bd223254d03be2d5818907c20f9420184f90aea3a0c2cb831507e219ac89680ef04ee1a14675906d095a418451e506da24244b48948cff20c301e46244db18d161022675c3e509f2230c33583f1022a1a1488f831519d601741fc80790b4e4422675c26f0b52004418881e91b620f52624c80120da30bc8274bcd936e214c4e2431183fe4b3a13bc0ef03120f841f284030b2e0fc4335827700f206241f083e5080603bc39b84f90aea045474183150cd60ff48f185a900ba00441318e0d03fe09647c69079037e4aea077c18907c20f9420184f91d0615d407786890ece1d5408a8597062a0fc43358ceb06220c4c8bc90611f1a0fe42d485a70022312412c90a7035e2f3488550618cd60fc489987670eaa0c54852907907f24182852d0a50b5200440df8258a2f313e49285109a2d244c2853c9d7134226fc46589b099d733ac1f8866b0d2649b4830c079225a165c2d38c490ffa41848894c4998922692830cbcd235131264da89e1138646046244e0d83fe442411a4ceb8c660ff42d4805d002207fc85340ef8d1203ba5b7c53f1315230e188879281df06241f084f90aea3a0c1f2840311860454077828300f244b42cb831507e219ac2d4801104d6418418e8f8d2266127493840f38972131c3b940ef83120f8427c85751d06230c2cb85a90b4e004403c912f03120f841f28403225a13e42ba8115002e005418a83f10cd609ac6759061063a416c89980ef214a2dbc24e907881df09ac33581bf04b21d5c3e082d705a607bc70680ef01e617d2852c079225e4aea836c99316b225a2830c1ff04a245e402e4ceb84d601e4897912d07e219ac1888289063649b4675823500ba12743e08b6f13f933ae897866b03d20f5495d48c3822a13e431983fd00ba16a400881ff04ce08d418892508ad3214c4dd440389f23a0c79492c7002109de8969133078a1ff48e687b113c22f344eb41898312230c13b8a0302a60c54335840320da47f485291850ad233ac7d8889510f200647798c028ad30fc4830849720e647f47498a6d0ad24bb28c2c8c320da429418a8a030312100c8fe815307e2461467587f71f623a4c9765185918641b485283151406062420191fd04ee054c1f88f29230a3ec48c686af112a20243cd87f925d946160c488c320da429418a8a03080647f40a983f10ad61fdc18f8e9305224bb2852d0a5062a280c0c4840323fa41b413b81530cd646128fecc9f0ad63a928c2d1850f1e33ac7d88895006e00d416a91f599d222da675c78f0ad633aa8c2c35f20c142960c48a0302a60c543358d9d24aa125c7d887f7061d36761478d9ca0db100c0c488c304ee054c50183150cd618a43198f290d1e41b4830849720e616ac536d0610ad63a94794804d064a081c106805d02760c3c53691f8861f01e474990a511290136148830f00de0132836ce7b20da16ac80bce9300f246342b5831f0522405c852cef30f8141b6147820f030e063a830c57506261ad2752c28f23e929b60ae80a08ad31704148811d1e3a47e2201c189118609dc5018153062a0fc452e856f0ae206dc2b484970906046c1038e9308064954536831d051e))) (q (q (ReplayFast.packedGroup 6 0x3bc12c83090c0618f43478e0d009a293c73d834b00ba11f47d88bf2809b180c1179241009a39ea184ca6d06122f563488bad935627c403c8cc113750c2634883090c0a1e3412c866b0b121fc459287f710560d2c1a4805d175a0c348ae90050ae211d42cb85a7244647141c892a6975b181c3c780790cd62eb408e83250426488c6e092a6975b181c30288951de62eb2591c3930722003a184c25901de18f42ae8a6d078a01e4335819d034e07540f48a4f0fe21fdc415834b00ba2f5476c836706122c8c52e91d900de00d483d4ed99cea0a4427d87929ceb01c4036806f112a47fc8fa4bd589f2470c23c85d71db129b67b982588ad70a445ea455d964a06ac527425981de19ac34782590c0629b42b58e0d11660a4427d811d1e963c9c8c6847d0aba457c0af8d829c1b13e491c455d8aba3e3418f4a6d8c060a3c64f820f243e11f424186b10342017439f811522be3a922b5c2590c0601e4077866b0ad60a0c31e81a3230a2d1a2b5c2590c061a3c3358e0d1e4e4634242855d06ce457c0af800f24151576793918d090a15ac2b3855d08fa3a9453690169c1b3a4c12c86030d1e01e433587bf1cea13e427d8bf3090615b491e8e0c9ceb3a4c34780790cd61efc12c860301de48e47a58bf3090639d470681a11f01383629b806d00de45e43488e0ca47b083c75286b122be1cfa7a5c291023a465452e85772482457c23e848300ba3d2c0065239890a0fbc35784c52319487e64f820f031e120c35882550e7d2dc63e0805b05ae3e3a12cc25900f21a3c4f99299109b27b44f389f10dfe17f48ee866b0c921d1c3df84390d2226aa12cd12d0d1e01e412c921f238218ac303878d23c62dc416b8f8f00b621343488878a43f09640779201835218f28edc5790fc1461627c84f309f64802426c283023a213452e486b882e0fba12cd12d0d1e01e43488259238201e43c783c5225a21e4435919490f3181c302878d08ba01c443c88af007201b403788ab003214d48ed42598d1e0f148968079230a21ac12c51ed9ba629742b8856f022a046c02e853708f211d48bc806f1c192e7e7858928863744b48e042598d221a3c0778b9f0c7a069c0f381d50f2209646e9857084b30a4414787910e6e045408d831b00ba09648f684791ba615ba8e8c4f9238715c42b7811508f201725cfc6911d2644b4347873701de19ac8e89177033a079c0ea921f064a0c7412c811d022a046c193856300ba48e427c91c3173d48e644a92cb23e9487e10991890f2547f64f78ca7135147b64558071003221e4457889123b72d2481f51c388f2470a8e8c0ef034e18f28e1cdbb0add2e7e4f289eb13de26a472488a7169211fc5cf89c6a383165c94e5195823a29747758dd2a30b165c03c92eaa2ef03bc31e516b8bd60f442f6445f8be2117c2f751339c1a1efa7dbc2fb0f513d2e0ad8f4a9f03374c0db4f4b827a0282706c00f0022003481f853f115537c61448f809bd710ac2964c6b8e3a31aa6c3d15f1b0d374e2c392489b63153c83b4d29810614d2448c0111e9a22425e8c4830e361aba5cdc38119d5234e87488d2969f11fc0384a0388fe0042469c45d0a6921362bb84991f1a18ce63b8323049e084a314c54f02ea085a2b1c22f06c91176302860700690c5627c8011023615da077c15301de0c542518db0862b1a140a9430f8a5a153c469415381de16240a942639366214c4e0415382a644bc07784a3080e13e400a840908b645ec1af884d061e15e418a866b0aee162c131831100f2117408f814d0be62094314445d862a03bc2518153080e13e4187884d04c60c442c5805d06be15dc7db83f10cd6046c92b92ef230a20845cd801084c703bc2518153080e13e4187858b06be15dc00a840908ba116c8bd8fb7109a0fc41318f91023e14b403a814d0be6158c6e9918c8ac701e43358d110d2634a44178b952275098e03c80ef0946054c2c5805d06be44bc7db857907e219ac92b82630ac618848c18d051bc1158e07784a302a645da131c0ef0946054c7db835f080e13e4187858b00ba495c2bb811b00f244bc204917b109a0c5433580870d261cdc26480110f82098c706834320f227f20a9c0ef0b12054a2b0cdf11cbd08664bf898512fa25c45fb895882a7054c50183df07c213e400a830f01de128c2bc83150cd615dc099811f00ba01d4039814d043240ec03c85610ac6291411282210c6620941ec4633a3c619ac314d18323be2b34904456380f2478c8c7873b102e209470d91828ac30c3c962821982a6280c1f084f9061e15dc00a80ef0266047c0398075094601748f183df002e18cc31485790cd601e4347918d043215848c19209159a477c1378235064e48ea2b0c1331f2214d2224c7910ac63baa0a9c1530b1203ba0a9c69102a61a3c3198629061e03bc25183150cd647a4200801509f20f7c2bb813300ba495c18884491f1a0a0c8914449a3c61124412907904de48d41ea444980f2447422482e723bd112603c91e30f810c4658b85dd2499054e077858900f20c3c07784a3062a19ac0a9805d022a04fc614831f0f220a3c148857723821214241820d1e9637dc0368b4e82a71a3c314830f01de0c546f5844908b20fec026873702a613242b085652265054e18a80ef0c521a3c6f583fb009a44b40a9805723c601e4319830f094615e43358bd123da) (ReplayFast.packedGroup 6 0x2f9c4d48c3713712f9e3e58be7131231d44a34be797ce492611a856b033230dc45541ed81de474c3b38f8d00ba07b40b98b36a3a7137c8e941eda4a2079c0f68f8e8ecf0d0c13892488ecb165c026912f0d2601e433587650eaa1d9c41691f524a249546e9885914ba06dc3c686b1041e225292ac597225e081c7258a450d621acc3c6925514ba225644a8f19117549560418597225e17742969109a21247c43df52518506487c7c6924900ba374c08a885914ba0c8c107824f23b200d401b8aaf074d492610381a50469490677887f49c2318441478e10a47b327c6ce923988fa41e2919c291232921ae307848510d5487e1418f8d23f9482e03e807f0761480e77887f6a3fb0c7c18e811523b947d636a80ef23a52df63078b7c973f2e7c4ad51dd840e01728e9c6d508fa161c25451c1806200bc326516d8b124a4288ec47d095142de02689f4a15332d44bd506d8b12209c8454153894a054a802c82d1da305d42914e7f829a39d609681769c1b13842a685ea9b9f0d9c53c4d99929a42a44d84bd5860e3b444964873a1ce0b3a248c82d0a6e374c2f785eb02e6137c02e431b92e615144ba4277a13e45cc94d404d809a12445ea4219a0ba255a0f5cd991b9d01366ac831b04321b64301863d0922383402680790cd606a40ce81a703d607a48168a4f08fa39ec8a5805d027604dc0988277244639fc73a87d710e6458c06180fc9cff39bc78c8e529ceb1ff43ff859706ce15c427d8e749b9f06ac5278e7a9b3308bc36c860303463bc423e902c84330864026831b1ab2366414082ef03520ab494d83591de22b242c6863d0f1a18143039285237a11d43168aaf200a2bea6d2c975196a26226ccc31b0c4e1a44248804d0cd601e46cc92230f7d366603c91a31d3a4474836905d17993016943894097470f14043421989220f14026831b0432189e4158ba2877f260467b896a843301e4043cd070431013618d866b009a1b643138ac90dda18c408a858f069639ac04382830f5e3e3c56b8e3501620b5c1df916f15da0e9c8b6913b0f8d2bb603a85ad1a25021e18d804d15920d2c2c7811509221b6431380790cd630140438aed0fa63bca602c079180a1dec5764c0595da1f4c4a88d9912d12bb6426929d0b2e0d9c6d2857089230c6c1dec6e30b12301218dcd5906361a3c576898513e64a644f887d1077a47040d4828105de4a6c24883271b9e27b21dec68f15da4a6418d8d590cd639fc1de86031d1606a417c863d09221b6c2098791216e48ac242813d25090ef6348866b1cfe27cc4c287d113e2279c4f68ce323ba1bfc2fe84f3077a06a417c869908de373c43a83270af24a141584aeda3c64704576828106361a3c6ac80790cd61a4417784910f7e468c74e9169136e26d497b89ac892306a430184910c7945d606180349de745d44e14aed8d1e0c6c57686911de5466e05882b09de7470418d91650d1e356403c866b23a63bcc8cd51f3935227bc653cca713713bce0d48e410c0618f436d87bf0f823b646e982d705c212443c891f3257a3bcc72951f38ffa341c779c5971de648aa8e9c07923360f143df8cf71db1470634891c0a38b14d4228852ea3833a4c18d80790cd61efc8f991a38b4e46128cdc98112e6329c4ba51858a6e457627991450a5e020c88ac56f0aee162c7c850fb9e16249a864c7bf0f8241ec2a29060a0f7251416e895ca0c3251c16e895ea02f180c62b4f2780da22ec03782ed23fd3bce39c857091a713cc4698c569db325746fcc54512bd35663178152863701e4335804d0c621a3c18d86db08261b747798df90d22045476c82891ba601e47798e931ab23b5a76cd0791db13566749882f2436045435c80790f963c9c2cb8daf06461a946ac4f27822a15cc6378483026e474a779c11505063e34919832318de1a942cb8d589bf3013418d84130dba1b6c08a80790cd63bcc83c8dd318de165c6ac86a50906121489083231e220d9c1c0828f1c9244543e58d829ab33ec42ba879109f20c8c18f820f06ce40dc9014c6f836e15cc3c886a5064510b64aa82dd12d90c6e347804d0c62189c18d8c6f0d22021c39b912d00f2338c84f849b094e12848e0842c98df1a4418d868f009a18c431786271ae231bc37b849b094e12846fc87371ab210b26fcd13f19c535662cb912d20c131be141805b00ae43241a18227240e0bf42b580b2909b0f1453c431b8d220c6a202c33d044e0c7218dcf27225a1a3c026862700f20c6c043837f202e338c37b849b094e12846ac82890cd631bc2b784f92336101218dc68f1bf23a4c03c866b063625546cc896c86373a4c03c831b109937e63478737009a18c46fc86f70936129c250842d9f6215cc2b7811b09f213cc21684c925cd3d2e2bc88749bf31a3c7938e9300f2036c8fe804d044e3c9c749868f0d7201e442680db067a3a4c89680790cd6476c7a591691bf13d2e1e284f30ade15c4041811b078e0c7429a852d0a9e2f2a793d12d0d1e013431380790cd61a447a5808719c6405c37b80590936129c25083651e4e31bc6acc5971ab131be7d882890ae615bc08d84f9063246bc6375017844e08cc7934f4b8cd63bca793d12d00f20a24043831d19c60d9c50f4ef39d264a9a76cc28921f5370609b85f0969f2d3c8d14bf38b7e3f92536c9a9081e271a184c7250ee509660d58dd2809b)) (q (ReplayFast.packedGroup 6 0x14dc01f8bcd1e1625ac16e895309e6165c6b38b95057f032405c86fd078a0afc6d6c4f3228221aa15fc54d05f205d401f90ab172a041c4b580c5237a36b40cd8ed71302455415f884b035e4b3276bca8109064bc26ccc20f031d2e8e90a8996973f41744a64a2b932a3c644a949fb8332013403c866b13f6169c131925d00f23e1c21e49fb833201345d189fb13c6275c4f2894f145626424fdcba30332013403c89fb0cd636624fdc43d0cd601340cc80791f0e44bc03c91310f82151c4fd89fd173e3c2c5eec2e712452e8e0cc804d00f22e8c4f189d713ca26cc4c88a1116160bac170853b126a259c78589c097470664417804d225e1a5403c866b17ba2e8c4ee898f12f62b346f585791dae26fa834c9ef132e4b544c14ba3833210f403c866b17463e1e42981ec9747066421e8bdd105e013434a80790cd6153476b91eb2262151c5d14ed78a9a392e27985eb089a14b26b3cd6724852e8e6e9804d03321a54417854d0c5244bc03c866b0f820b5c7258f0b1bc22e8a725c92712524b5449c4de1834a13cc435924324a23e1c00986112512392c95c922697bb0664417804d0d2a01e43358bdd136237ac6f089be9bd7214c4d84de193b613cc2a68bd10c523e3c16b82fd1266235e2a388d697bb0664417804d225e1a5403c866b17ba44c2619c11501652f7621e866b0a6e14ec0f687c109e60b5c3148f8f17a306940cd8dd32386297497246298b0e136c2f5443d936e00f44dc41ed938a00f44e3419983da1a4c4d581990b2e279c2d389c9119626ea0ccced717520662102c8290ff20f740b78b0e833306640f689bb1dae01344ef89e700f219ac34989ab0a8a0fd410291c90c52272421e92fa840b07b402689df1dae06644f385f9252626ec4ef869313560fd43358bdd1bc21ae483491d3108201740b98234833307b44dd81991dae01344ef89e7252615e410289570d2626ac2a283f51d3224f45e882750d2619ac4168dd302ea49a411282331bd637825e8c9bb18662722102c1ed1376066476b804d13be19ac41685871ba62104139869324d226ac02083f5040a49b20ccc1ed1376013476b819917a241b20ccc1ed009a3b5c2c38dd3033226ec836c9df0cd61a4c4d583f524d92f9e174893c97a329745e8885920f222cc36a919483330cf436b820717ce15ac894819911653b5e03c81ed009a4a4c3358ed720da49fa943c7f50eb61fda29cc28f0a712f4652e88591166083c1478d9d0646055c08a8d8517a149fe02681ed00f219ac8988693135615144dd51f5851e0c8a3aec75d1b822c3a722c15f1c894616127831e9bd7291413a82ff1bd60f6a8b6c2311f0d30b62b78c2d0ae517860ff831c840b374c13a858b1b0a08148fa82350eca0ed42f08036887b132c21e4f71a0f20e041ec4deb89e6153c78592111bd539de15881cd192b004c059476585f206940f741ed809a45b403c81ed0b2e1d944eb8c9513b11d96349866b0f2e27dc2d3927f23e107b6349804d00f219ac0f68765134107b6335869303da01e47b887970f7e1f0429b85450a7e2f544d6906d1cee41827b8cf710cd61a4c03c879713361efc8c2927e9ee307b42c488271ee149fe8b487bea2db45b40f6527385e624446d492ca9d9b0ca417383ac887f25dc13e894883db10fc0f68693009a19ac89680791d9a01e4896927f1a2249cc4d189e113661afc5ee527fa35a1ff2939c7fd0e164604898491185162442750cea1128120ee83c91fc887f01348978079087e1a4c33591090b4e49ca21fc04d00f220ec349843ea3eb41a48f6483ba3ea20ec8b281ed00f241a4400836723da30dc4ba8e9b131147d641d916503da1a4c03c897320d23a6c400898706ce47b613a82f9105a21041ea506989be47d221fc66b087d20ee026912f0d2601e441d866b0b4e442241dc49110752dc614082cc8ecf1bf465a44918dae1d9a198c6cf0662370a0bcc179036910fe83489a083db01340f685970d2601e4335843f225e1efc8848bd509223c2c76c8a6710cb261c2a2898890770134897869300f219ac3df87c1221214dc5ea84911ba613cc89f82171e1647b404189fd051e066c29980e9167110fe21f8597225e01e4939827100b6165c89780790f7e442429b831b17aa39dc76c8a6706ea472c416884124d110fe03c8597225e2dc4939401b9076219400d843ea4e71efc884853717aa39dc8644b71834a2dc2938c071091141a64d8854522612f463088bd120d2003a490c191124141a638e928a846b20b459b41ed83da0134897869300f219ac83442058332081411a51d3834a09c402b805b05f220b442091d324d24b441588b5f016541a63df91a3221117860b685e120d24582934c2ff02ea0f7292ac60f090a2a22928d179248602b459c524992fa2b344c851d3905a05b459b41ed8b2e07b43ad875d0dae3614637c1151ba6370463741ed809a07b434989a100f219ac3b2c7651361465623e8c9ea00704f402e4fd5852246547ea800c98d7225423e86b497cf183c2428bd118d60c5244ac283200601720f6c693009a01e433581ed134626cc3b2c54513ed07b60778597009a44bc34980790cd61d940f688951ba606dc2799108912b474c2cb912f040e09c4522924917ce297444a861103320a3c725818f0dfa06bc7d54be7840e29142bc8be6a49341e492480da97cf) (ReplayFast.packedGroup 6 0x54a88ec399246601b2884c14d025a484a3a6c68f0e9943be38c86d1215501a603c866b00d142de3c6862b250215c2855c60322be41c63588c9b0c7941b640d90658e322042811c72710253e1e4dc853b138d3bce007801110ed28ae2c4907093f701e4779474d809a27ec51585ab0b121d32755c07500ee1c941cf88168e9b20443a68c1694571a4c02689fb1d5644bc5154eab8b5613cc58b86a919de493c5f987270a9a2242725c39b102534a61ce8e4899df16ec0ad81570aee337e8e28d28983b16ac2c58bd182e617c25bec2ff07b5291e1cb8e1100dd291690b8c1c945701e4335910893f7208402644038c1e121420146a98b7620422b4c38f0b82205a131c4f916f908660628034833320348358576810f16ec2a89179018a4712029c2071f0e2914459404d809a021c0cc929300a61a5403c866b0b120864755882b163e24f435489568433013404389e7033227c4029866b1332098c10c89f113ce27b437f89990b12277c03c85690fb628ac46bc9bb109701e442989c88ad3277c4f88347050615a449e82eb142115a64f689f113be0bf41548191086d098e043899913ce06644f8821900a601e402681990d2a021c4cc8bd1127a31544dd4087a16e014c02681990d2a01e404389d713b619ac42589d911ae24cc13186a91299098e1318569131d235e755898f173e3aac33582fd148e06bc4c78cc517ee0d9c932896505060b32425c9d713b619ac46b894d1096276c4eb88d7129a3aac82e898e91af27ec4418a9f131e24cc17588d7136128ae677913e810f28ac04380790cd6408c33580790332013434a8053010e28ac2c48cdf20ca30243e0905d0a6e0ba4494882b2276169c7255065a0ca26da66fc94719be248a832cebf1271408e4a786a912693e1e103856a9457014c02681990d2a3aac5154cef88de33ba793c24d030a073278cc11d00e13aae17f803f0b1220ac0ba8553172a117c75585a90b5a3eb46128f4c9daf41744a84deb8b1a1fc2515ca2b010e01e43358deb1dad28ae043819900f228aa76bc9911e32253a6f5c7c11bc23c2c4fe4de19b5a41748ef4dad928e214c4a44c4b94721fda515c66b145530ce4c882e7129d2f4654f89fa810f014c043826386a220ac60f408780a6098c02681990d2a01e4335808702a744ec4fb40878cd60bf454f89fb1a22021c77881531de2136c1a38a9f007e154c2c4846517a212a435c87ed191218a46fa84f925b64a1459c4bd188ea11e421840878b121fdc35c8c89078a4a6c1548283010d27ee2c48a3901de27ec3fb4a9f8aa60bf405881711b2927ee2c48f6d1de21fb426d911c8f531fdc6f180b11471098e029804d03321a5403c82628ad30bac3e043bfa0463db2131c66b09e615342d38d670b1244fc1af8263077e459c6cb82ef228a312c1f58613030634f21dfc4f30a9a169c6b385890ae244fc435847d1de2480c3708a390e72044c157819b22f1098e279854d0b4e359c2c48571227e0bf47858263077e15a43ed8347164a0454154849b034a01722b4c3c508de33bc88c884c877f2654533896a84c70bf4279854d0b4e359c2c48571227e11f47788de10e72378a029c053009a44bc03c866b0f82098c4ab8e8b05d224f478585691391098e03c804d00a619ac898826321de24f2131c0790332013434a912f00a619ac89883bf0f8214dc4f989bb1ece14ec4e484f31ace098c6e48bd11dc9098e16b853713e2277c4f986c902ea1f841318579034a17b426d87a8877f19ac3e0899914ce0bac4b7893d13763c2c29d89c884c71f8c19382a880a7014c026807903321a5489789fb04c626fc3358dea84c727743e589d713b61c0c1318cf2857f0afc4d842638cd6098c4a683bf10971aa449943bf9e16496a15fc5471265098e17c854d0b4e275c4ed870313ba0eac1d1836704c60afc96091451b52106c20b89111e4d0afe17c85a709e60cec5e88c77246630cc15842638746052c1b382f90a9a1434468890b0aae05d401f8f0b020a259496080c9153e0cec63b85a5057e12ac7a6405380a601e402681990d2a44bc4fd884b077e19ac13143bf8cd60efc4a78dad0f810efe2d389e50f9619ac17c89b32262151c49a83bf19e5212e33582630cd644c43e082d71096253c6d6c2e905ba24d4785896690971534286859713ca278c4d98547126a05d401f8f0b020a259c06483bf11aa243c2ab8a9f074633dc1b3814b12fa169419d84ab146a0afc63d43bf807e15340ba810501921bf41e284f30a9a359c0ba803f020e041405680b11b5a13cc8de819b0c223b5c7c8884b0ae231ec95c8dd2857f09a40ba803f020e0f4c1c0919280a727ec0cc804d225e1a5403c866b00a644c43e091830a6e0afc49d854713710afe2d382d713de1c0c0ba803f1e16041c082896d011e032416e895509e633dc15f89830836105c01c8bd11e9a0dee0dc9064857f15348a240538f9600f44fd8199009a44bc34a80790cd610f402991310f822f3429b854705ae24e40ba803f1e1604144b582dd12a61ff427985a71ace0afa029c199087a00f44fd804d225e1a5403c866b22621f044298bcd0a6e151c16b84f3127205d401f8f0b172a25ac06482dd12a63e1c4b5859711ba245c2ab83a3077e0d9c0a5837b06760f4c2d2826f04d212ac6e991c300a53e1e01e843d0cd644c42a389390f82)))) (q (q (q (ReplayFast.packedGroup 6 0x478c348807923e61d3404c80690c56021c348918f1ab2013433582150f1a1e4427d842f035202740c4919d0ae6130439d442f8c56478c27984f90f221e348c792e9085e4064412873b0976299c6b4442f89e633e210ac0871ab21d3404c80690c56478c348918f0cd617a43c987bf10f208540d48285050e18f4653873b085e01bc1f784790dee015c5f18890994f131426083ef00e121e63a68099010e1a4402691e30cd6315c66f91e68f7f021c8f1869100f219ac8d187be8c5701d4039873a8bd31d3404c80870d22013403486050f1e463c335862b042a17a42608e630912205402c805b0b0e20941b090b68bd31e542f4462b810e1d3404c869110f218ac3c78069194e48c4177808f23260b3c2bb84c11cc5329e0268cdf010e1d3404c86910f2a01a443c8ca70cd6479a66fc825172d329e6338c1b178614d2034c0870d221d3403489ef15eb26a403c91e3194d08563ca8079219102763ca8a6680d3021c34880991ab21d34026866b102220644128069042a02740ab8af50f2213e427984fb00da067431e8cf919be456c24d8d1299bf374c2c5823322452bd60ab80871ab21e5404c918f0e9a22465338570813b021c348804d104a01a410a87950e9a2bec04e87911122093c8c4819d031d224627c8afb073e3d340078aaf25d102760438691009a209403482151ab21e5404c918f0e9a19ac3c98891073602742178cf903520a14143863d00de0fbc23c86f700ae2f8c6898a678af2299a04ec09d0b1617745f1924d010615da04ec56f0ae2020c66f809d1c3a4932448cafb073e3d344488aaf19f10856043879501321d34335878d0c0a181c43c8bc3183614d467c821502ae47642bb858709110856302878f231e1d342f484890b0e45cc85b4069809a021c6ac88250d2202643a6866b00ea01dc1cf806915ea1e448d0819d037618f40c7822704292bd603a8077073e1e4c62b920d05923d0c67c4069809a2094043869101321d34335878d0c0e18ac43c8af519f248c4056913b00d133e63ca91e699df25f44c0897312ee2d244bf4af580ee2bd48d980830bba15ba670c4130d3a162c67c48778bba2bca0a9c72f1afd026602680870c0635645e686911ba621648f18877085602643358ce109f6054c3988cef00da067431e84130d3a33e6087857299df01e48994153809a021c6ac8bcd0d22374c3a691e310ee01e433588192156054c36d84e30f7e14dc5ea81710bd9338602680871ab22f343488dd30e9a478c43b856f0ae211f4271805d025a17b429b8b5f8cd644d204ccdd310b213cc89f8535249a40743c98099006a153c14580d490ef356403c866b00ea01dc3979125090621dc5af879109e615cc35c86310312460c03c886b159636b2633c4c52079306e04b8c1b0aee12642b845e98f1a1e3c31585770ade464c2bc87e5064e0abc2f44bcd834e390257cc41b2499299e3f086b90c7a06a42f448778c0641c23e0c5fd19f117a691f922f256106562418a8882a7104c855408780f21d34026866b0d2a021c0ca85e902a6460a2f4c0790d52460a0cac04d0e9a1a54043912f00f219ac2f4815310ee44c43e0853722760b5c01f8195102a095c89c914102ea0e7a0cacb97102a095c084839d032921de03c866b0e5e12ec26286f101de3382429c12d185917a602680871021054e0a9881488c3205412b8d2888ab120c5db415384ae13cc67791c514ea40f47a64087a25e01e4026866b104a021c4dc89972262460c62a8a670a6e13cc49d8e2f12d9021e026882502a61d3489780790cd6214c04386f10c4203bc898866b00f201343a68695104a1f0416b85371a22214c22a88190dfa1cec0398877249a319c5e68de1227611842f490d11f5921de3358af888ab19ac29b804d104a11544358a9d23bd115633580790f820b5c02684f319de493429791c315f611542268249073621dc0f789fd034a374a429c9e313ae2644636897c810f01344128153225e1d3403c866b010e1cc440591310f8214dc16b91c3179a44ec6f091d323be299c4af885312c1477e03c91dea3d701e47af8a6718c5474e8ff80c7050218b28e1c07909e614bc7a680d30192459a8aaca49044a0d822f1c98f16da2592043c04d104a054c3a6912f0d2a01e43358819010e44c43e08bcd0a6e44ec16b8de1007e2a7c89c91410bc617a442c8c2d08620d7c6335141a27204147d6839b1e9944e60a8815b020921ae03c9208832b40ac63181951539021e3a6869500f2013433584f3228215344358cef238a493457d8f4d08aa09241cd87c122ce0b5c4fe8087033607ba43bc5710bda3e440b88c90832b0034007819510ed438e17c819b05613f8623e90e294871cec40c4451871a0e3c724431784de0f4a0a9c74d0d2a01e433581530de203bc26a831708a213146704451809a1d3434a831709aa20940a986f101de01e4335914514863f8426a8075099244dc61684512271451603c91829fc312f4670c9f718cf14dc7f0913a9487463c8978c66862f13cc20d8ce082a70134241872f0e9a01d418b9129176e1a5433584d51486114422a841b02a544a602c84a71859054e03a848300f21e3451b85770b16178c7c8919302a50c5e3a68483009a1cbc03b80750d2a01e433586af0d661e343088211146e15dc02b85df1f22464c18b85dd0bc6471422a815381fe) (ReplayFast.packedGroup 6 0x3c0a982c935127200f44995279a4f22642981c145075d4c060258322a5fb18ec1188636a5af046c97e92d6a5ff25bc93f8966a5034a0408d92331d4a01b2940c07300ea4a0297ec5ed092a2bb297bce1512794bce4f886c913bd3f364a7895712aa3f344a64d6980b2015c37d489f9ad226ca41fc89f11b2244c41f4897912e2344485883ea5e3129c37b42db807200d429a42a185b60a82977c26b25db06fc0fb467193ca27742fc86709817181c6055185a30a0c8a975c52f0a5a031420b845d181637da974c6bf12a14b9e0698f4ca5cb09ac0fb52e384f60dbc16c8ac2a5ab06b492e46718ce22a327d1c5771f4615c2967c46907ca38f2791c28907223c8a5fcc2d917f14b364b289690d7625aa965c1a70c7d4b166488576a58313cc29680830add4af611983649703032c5c052bb894a102295cc22f1b0d4ad601a803705a14ace24191a10ae94ac61ca8910a23b291c0079159223910f621e89b294e31bec8898a70a5571b946b652a580b2015c37b52a38c060a0c0d18d989f63015c0d58a8691673ec445952a185063e347c782ab035602c402e48958db622522aec6030db2157494bc63d01de18e26f8cbf31c91342e62780111e9a3d7c6f88d0a83331adc8d08198a52b3bac109464784f60b643238c4c9cd717041cc88149ab339ac6ac9072a5230e6488e4a47948e0a4408e8f1ca23b046c75280730b824a0488e5285872e0e646315281890a0c52523c731041a291c30784850d6d31363e58c4c95cf262c57389c683db07b44df527fa54a25b221ec43d13751f463e887d713e549e6951898ea4db06a47c5925d83f207d412381cc9d1f180c7475083a10625a2750cea112ad295e4998a5712c9496e1669251851a035a921c1a9188503ae17b80ea8c8f191c5ae51d993321e9c49e4e71871a39c28e9c00d0022474a455c00d0022003c45551d3801e22fa8d7c6030da2457a149c015002e0a4a845c4bb102141be13781a71c29414e2a9816b0bdd39e61ff805c94d7154c2708a6a86d70dac73c501b82d20f6a054c0a90a0d008629d80209f434344837475d8da22e4a3adc75b0eb90c3e27a830e9d3301e48294525873614925dac15f17692eee3cd8e98969b0a3480d48db868a3e8233dc827169a351c84543f39056236c5dd8ab0832719ec1f940218042064a6e5c0791b9531263fd8c489fab04747ea4f6f80f23dba58cc7b3163141a63d89068a0df0bf48e94c6f80ae31ba70dc7a120dd37ee6fd8e1a9f0b06a47c24adb8f662b6a3aec04b0eb90c3e212830e848b0e041224633850618ca8c5c1552315459e03c9166a2d301cc8d74b7380f22dca829d16914fd149639a8524976b01cc5da48458d4a21127c1c05b20a53af63cb8f829c6b0a0c71a4a0f80f2283a660c07919811e9e3d38ebc99c316b467043318f3a0cc2898c15f23b143ce03c91309e6f0a3c79b4fc3802e43ca74cc5491d31323e33c8c8e8f3f1e7c7e1503b8b7640ea7ecc82d1fb132a603c8ca89f671ed47d94b0b80f22c2a61bc079186d316603c8c589acf1e446b34c1d904a3072523c731148d1d961378764a3f71bac8fd51f9a3f229721dac3b510b1424e2db90929d7f01e475f4c238c1a308a612c2f31849033e33780ce914716c445150198c0e40627d0c2811f413ac64158eb09cab072c72a4e058c22381262ac07918a92d1603c8b44a34f01e454947c580f21f123e1c0790f8529fe03c8a7e942301e450845618606158216fc3ab05bd3be62d58ef8940f0a54503519d8f1a46728b2c2ed234d36862d88da0a03f01dc80f4ea990563aa2878c7fb22c936f640790f08a4f149c6de4f4987c23d22025c2330095385617f8e149ccb1b64732523f932228c44ca5231873a40aa904c6030db24822917c7ed1bb63bc2913cf8b035207e40fa8269039948560d4929a9f17068c7c551c5a38a279a73ac5f11cea15ca781c2db1e050b7e8e382df1245484e30186d1241318dc31c91e9034e06748164c11832230428ffc1a3150947ce9638c9b0d69479e53388189def0da477b51c785b20b6c4944ef784fe3bda21ec43d136102ce048812f0165127e253849f0eed354e00a84fb1aa615da8e1c231208a470c15451c5878a32d28e1c093016546ce54e8990a2a33d340069150a3472b2c4ab4fb59f6a25ca8c1c253039945064ed870313bd44ce03a92b2a227129c37d5109937627245f0893c9bb3181c6ec50c9a582277a85bc00f235530ae1428c2aa1570fd44d55071a0e22612779c00d1de541c6971898092430fd454689210a1140f60bf80369fc349e44ba4e4193921c2c4e14deb9ff2255a6d6c9a50e1626aa6bfd11313bd35a64da870b137530b603a80590b0e11d46164d598dda37aa2b4c62b0ad12ede4088b1718ce398a43bd13f222a21da22fcfe1176d01a63a6804d00d2117c67c4d5389821222694c1a9246133e640e85891df218ac69484fb183e20547a28cf91cc534a62c4881d1aa533e62608572994f264c170896897c726245e6ccab1315299e03a91c6949f3fa44a349f780ea005423f811f0aed224673d8571045e21e6098805c88bf01a4026845f1ab21b645e68a4f1bbd117e034874d009a1a5440e858908be3be43978731221215cc3dfc69d1bbd17a63358e3a885f01e44fb421592ea027665589768133069494d408785e2035a034c0870e9a)) (q (ReplayFast.packedGroup 6 0x1804340865ea88f257c4d9898913620b8469f544598ce299c6cf487f837a21faa21c0c922cd34ce0648d32a88313cc0ad8157271a246216dc00d05b55056438896c8e0b1c14a0a513d904644f20c4c189226d50fe5708729076a4202628cae10e5218241ce8c5083332b843948609073220446288483266e06540cc4d3180f227ac4f786731a6150f670a817f0399406e41187c3226a0b5c13a866f26e625945cc82e31de624cc1c7901aa87727944b68cab05ba30244aa89dd04ea0be455694399f160732a1bc96105ba2522a1ac96b05ba254aa19ccc1135150c649c942f815a34a295ac39d0212003495a542d873a4d42a15c99118f631541ce9351126950a662b863b034646829fdc28105de3e24694878d27f55076580941d1029509e0d4863ea84b50044dc542382360e6418f54219326320c4b4541f903e3062a0ec39d23a5506e82e89c08447088c109541983520bf4154541793fa32aaa0ac1b3011146ae1ce9157021246aa9a8c28126a1098650981c32702194c130538183863cb29a8c0c727013cae018802d1e5623228acc39922b24d42a09c2e11421501ea0389daa64b1834992541194ee276c33e89a6a80b0054a02540f8cde3fba803c601200d503603b935b038a01baa05c98928133fbc4af5407986e269a53bc67914ed501620b9042a7b7185453f87c3194a19dc16b89fd27b6320c4ae9403807e49b29edc7c305ae4f6c4c3540192da4f9c4cb53ff8f8625949fec2e1131d4fee8c98570a7f32a1c0d3805c906b1c9c41a4c1b986632aa043c281010e0b5427d8c1a810f0a04166808705a94fde337842ea7eb19ac8cf53f3802a182c9f78668a7e325ac4b2867914fd4fbe27c83e71f2d42063009080a7db1e643e182dd1ae221b29f5caaf10d94fa63358a7ea7cf0b8465553e585ba32aa05ec02d01794f8e4c489b91906257a8bbc6d922ee39929f0ca9d12e94f7e1ea83db20f22104119813706c54f7666089a2a7b7263c13581a903f207c401f81bf19494f669b989a327af19f44eb53d595be26e29e9d19f136d4d663459358a7a30b9c56f53cfa6f6268c33f89e2a79b27e421753cb80e601dc5708609265d4f260dd82d4a78f30244a64f2f83863cba9c6d38d0aed4f1660493c3968a24ca9e0c21309614efe1cc8818a77b00fc0f941c58736071414582d4a7770bdc01f92eea77300fc7764ef79dee2642828c04b20a14ede4ee877d13c94ed618081f0a1231a4484853b387361eb27fbd2c31fee248a9d8ca3118f54ebe14382aaa75b069c0f8538d897a0f9c7d1530d8c564e3223cc2ff1741047e02c847900da047a7bdc1a31ef50cd69868334a7570e6408d8eeaa75318bc89a53a792aa33a44b653a58c021e4a9d1c9ef12a60cbc4c05365a6ca25f29d0c68319cd4e7e11986f4a73b1834330533d93d617ec4ee4a3b92ca28ec99e539b92a619e44a653998f2e4e5e33c9134a72b25444a98dd112a94e4e29b8adea7231a2c0f8538f871a1cc440b538d82ae20629c5c53722694a0e42c856f0ae211f40878d8525054e2635c8862a70f27949c2ca3113dd4d9e9b38966a70726444f28a9d12f94e0617882cea6ff19fc89a537d8ce633a29bdc6730cee269a9bcca3113d14dde33b8e3a9adf09bc6b7537584e206940fc41a18c0e068431c53738cde19dc4d052718ce649c29b8cac900ba1fdc1178638a6df0e5c40a536d93f243ca9b5c27103f208c43b8536985fa3e229b3c99119062792266c4cd129d4d964a7832f13c94d8e51889e0a4e319fc4d1512785ce1f0a2ddc5bb00ee109c8f390e924e1339e300931f1a1a18dc9529306994b42743e14a778cfe2682317c9ef0cf22772077c62f01dd280e89389ee86fb280c2378a77194a06f4399837c94ef2d3c4578ce70dfa3bcc53b8e4899b305a466c536193fa1f0a9afc1c11e594d7620c8462a6b744542448fa300b23e429acc1c10ccd479e39991e6a6af0e6c83f52719f2e280c99a9270a6ab0e6c40c5353801a00440195351801a004400c4ef7926a27044be8ef712cd49f6639921724f916fe2df8b009ed31cb47b444558e5611529a7ce311ac54d3698f83e726454d2e39686b6994b005c00784290e6a32929a4c39720fd4d1e1cb9010a68b01cc036829125292efe5df800ea687265c1b7896ca683130c263865ea52b4a54192533f849a0944330533d937e25943dd8932889311246e95325837a4c72311d325136d0a6631182990f154cee10386d70d61394672889dea67319743b84d7780b235da99bc4830e562a0299ac4c1097a308a999c20306454cc627c84fb26554cbe9918afb14ea19827ead1851fa94cb612b873c8d331f4c34c532b806e00e433242db8022003c16d532980ee01d427c8a030add4c9e4a6827b12c943fe332865f04aa1cf2774d0ff1dd14c9638089b4a6471994700865ea64310641fd8262a63f130425e865ea63b19842628664a6370ffc8394dad9b5a268a0dbc05b0b0e06da98cd30512751a6e2fe869aa62f0c9c6e1456ba30a15ac147806ea62b1814303806e9c37253c70d89e0a62718143038070a6234a9495e517d89b216a43ba82730782374c2f851199c1e44641b7917ca61f08c40d651d19ba64742986ca5d041207fc8e8806e84cb09947b8530b82e60502984c603040e104c35a5307a5fa18dc24d805c83db07b44e04f0384f6) (ReplayFast.packedGroup 6 0xb845e78a1113610df622487330b5642f441283bd28420ef43ca84490b561ccc85e882510420df42bc87c315da33e6528899495db0b84528896a86fb16ac2248733217a20941de87df14aa27f4043807523f22d3c306828f0e6616ac40c9325037a066c342868b031e0df418c913694ab2b7c1de4449904a20841de8795010e16ac224873b277e474c81f8d0b143a31ea224c82510420ef404385ab14aa0e6408d8aed0a6e44ec849816b25ae374c22493ab0aee0a0c4fe8cf89a2726d429d89c299f31f7c67c89ad138a1514508899d274226fa67cc7df0a7614fc4db899b14224e844d84aed810e0ef452a839902362bb41448325252a06145ef82d715bd2bb61de8825010e1e5452a8aed2841307e641899295db208460f8c8315da25aa60fc82510422654576c11b0b56374443a83270af2508c3c8857094ab20948e9903f1a16318c515c53b19050ef604385ab14aa0ef42798b171022510416d8a750982493c63389190aee153c1ca8c9088a329044cb43bd810e29541de91e308a216ac515806915da17046f893a895db27947c389c713725094a1d93149457021c52a83bd145639ac6f84a2ba75211464e389b90b5616fc408881508c21144a0043bd810e16ac77c8589102a2bb453a83bd123244fc2608f4c877b2bb404385ab1a2628ac67c8a69077a31ec73a91d29457344c57680871ab228ac60f8c7b1ceb40fc779853b1811307e2d588150b123be42609137061a307a515c5ab283e2bb42c48ef9135a26d451591d3136626dc5a484c10976266c73a85530bd5344e5768589010e16ac2df9159001a307c7a2857314de344a576c5ab102a16240ab915b14de2bb28acc5ab19aa16fc40a80871cd6507c6ac928522b2342ca098ef294ab021c2d58821104a20748f189b913de4bac4f2867327520c3c9868e4914aa5114785893b27a3151c53f4a558b562954188c395217a13042628311227d4ea64f789e50ce64512975c821103a27bc4dc91e30b564ea427992eaa753207441089b9104a271ca0093d1101626e47c393db27514fce0d18638a7b70984256893b1d7e25529e8c9b9138e3e1ca009381245318bc87946a98b563be412b8814810f16ac0438aad11a61aa2556c39b1029234e9148b168d5316ac04386a90fbe1e54469901100d24f44a0693f327b60e345ce881712d6271412582550a764f3465582dd155a254a9edc7df26c21c9c40b82490eea13849ed85450a7626729edd3db1316320c4b053dba7b64dcc8cf540d935a26dc3938b9d102e4f8c124853f0eea13844cd53f3936627044f189670a762e746418990a7df270c92389e0a7a3021c2d590110d521f7c3ca88d30e864d841c68814a70719cc35e936f142a467ca1b536f92ea2b2c4a3524da89a26da5dbcebf127121c629d8ade906b14ec43846a98b56021c80888d3106a478c9268bb70e4e2e743549347a84a271a5dbc9e50b562edc98acf872709493603b846126a9404639a8810906b16ac77c88350e6a33e2469c0870b564dba19acf8714610c3e27985ab0ae24e342ee852c810f021c279881d23c6209441080730b560c3c785839b26aa404412a8b4d066a50349f7852d0a6e49344db8939279a234ca25524da49a16ac2798ad30a5949362d584f30a5a14dc9c34335861e021c785882510420cd48cec9b7132a386e62a8938866b208440e91e3061e16ac1cd901126aa09545ef82d70512386c19a919c9c374d1c4f7430f810e20748f188251042386c98a830f180e493490d4c0780f226044ca896b04fe0b846038c83017214dc579524d80f21af49c1867318e22b4c205924ca6b7257c5028b6c861f13cc03980770b560c3c9ad8af30a6e153c652531592da265c4f782e1262a4d1e50a89e4a62b26e427985ab25d7289ca1948f38c0223ca70dc81d23c6209441085ab268e386c4f4921b994e467650a89e09c3720842d5934700e6021c1cb92331c3a102c6cf86fd09e6386c4f185fd1d7227e49bd9315198626dc27985ab12a63afc49c854f25d53ae603c86489c3716ac0398087072e48cc70e840b00f23ae44108825103a478c2d5934714aa386c141833494ab25b44f2899714aa27ba70ec4f30b56246470e852c810f2074412882127e601e48ce80872436306c9e84ed793263b5c4f053d1936e27144ca89530a764f4260dcc1b0ce6378260dc9b318362702043c5ab26aa09541cd807300ee021a8ced3f3103a478c4128821233a4d869b089c51316271c4b089c10ce62db29b0d4510a764e1c9b38a1d12b646d64ac91b51539287629d8a1ca33b4fcc40e91e3104a20848ce89c51316258452a89c0a33b514c40e85ab072e48cc9f991e3104a2084a28853b28b24c549b08cc32312068c8ce54598a764db2a2bc98b1fde2582a29c3970b56206219ac5ab10ea37442bc8327066951464af8989140a3fba9f9c81d104a208403980770b564d1c39a901126aa094c9f9908128a23e1ca2a853b138a262c4df945312c151564af8989136e26c4a29c67916d951468f1944fa31e4ea4894d187207740ec195898f272e265281dc97b272e2602811c16916f9347e1c690228b83170468f4fa38e4e392a22ac60915c231441ce8483157a44a422a4f9787ce10a208fc00d1f463e5c006811f09111b9e37387708b7701d427984270b7611d481d544d9272512e75f8952a893))) (q (q (ReplayFast.packedGroup 6 0x1a465582d705ba214c08fc8fb0b56047c40848fb8fbe15e46e98d6504de50e49d64853a706254a3a6c5ab19be16fc0348c2d136e1af45a4936f1336210426a82f9183a017413781a524d239dc0f844cd8b56337c0348c2d1366259c4f1853b099a1f0c9cb82d705c6275c49a8f8b2456489c8d080ad016227dc0194569861e16ac08c8109077a1e544088bf3023e15e46fd411f8976130403a85ab226e214c2f841098232021c2d5810909e62c5ca2082da82130ef408c80870212270c45785c1148225a44da853b183d042608c8087021218a408f874d207e25844c58569207e05b41c789ad04ea2cec81183d9129224bc1938f028e9b0c3c2d5811f00d2021c08c81090c521d323e6c58b1ba6069c543474d90220df439d88150e9a2904627800f26a632ac16b8ab48e9b318c4c8815119564274291919f0cee261a08fc08702320424314811f089118a62d58cdf0b82318a224d03f1482262a08fc08706fa16ac08c8815077a204438f830f0f2a14ec2248a41002200340078019023e4e5c3c68ef30d0a4cba224c53b0fbe318ca2787c30c020b5c4fe868519723e2c998920486fb474c520898882130ef418781190f2a021c2d5810906fa17048e98011189e3d34007903f023e1e4416882d719550df62d5837d089226b44bb896106560da417083af18aa320c0b1892f0a8a148c4ce44498b5620542d587df07560df422480691df628ac4ac94170c521e347bc8a9d0d724fcc70746298b56322c2b84449a3a64f8c89d853f02d6148c4cd437d8e762042084c3bd061e04643ca85ab10221c7c0848c7912ed042604383bd02320c3c1be85ab102a204438f853b08921704084915715be047c16b87912569112629d8795190646d21bec5ab10221c7c40a83ab0fbe474ca0e93e302ae056c0a885372276413431485ef007e354c2c5810501fe0bf405a430f8232021c2d58e6b08920c3c2798b1710220b6c53a924f098224642a792c4861f1f3404383bd0f2a04641be85ab061e2fcc60c8994861f1f3404383bd0f2a04641be830f0b5611247358c7b207e474c6858011001a003c631853b00321d349f6901a8f9b021c1de879502320df42d584491cd61f345f988bb936e2714515896a8f9b40fc8e98a2b1a150df618785ab08920df460c874328a2262c2ddd24713210df62d5830f06fa11261ca881486fb0eac3a1945106220b844b0853b15d90c466559088861f39ac2d585bf102a40fc8e98d0b0022003400783850a76320c45d4119877a1e5404385ab104220941be84f3061e1f344f4831114aa264c27985ab144e16ec8c082db190651040aa811912d2246461e90dc862320844f4830f09e620942d5811d02360b6c224831124351f361be83bd0f2a021c3e688fa94ab4c3416d8ad314852916660898691f70c3c2798825104216ac47d8069261a0b6c63394451b3e3c2c521854d0bba010489f84bd12320b1416590d6948716ac57c915c91f70c3c27988250b5616ec16d944102aa046457989190a6e153c86e8c3d19491f361be830f09e6209441083bd010e16ac08e811b05b60c4470e84bd227e15e467c837d0b56021c279830f02360b6c08e83111c3a12f489f8579084200e41de87cd10421e543ef88fb1aca31d46ec8952862316ac18848fb9c3a12f47a5913e8893109c77183951c390df641083bd0f2a0df422489b513d2270c29d88fb26c522be008800d001e22ba47dc8210fbe463c4da8825132634dc8c3853b190625a447d8261213523ee65589b488930df44128821077a1e54224897718f2262a224c3bd104a20843ca8449132a262429d8cc3010e0ef43ca837d089223ec41289890a76290c52a8c63077a208441289950d7a25c43ca8dfb1ba229142bc8df12075295616b839d095a250c17481c321fa24a2521c2d7104220944ca89890fbe463c2d589fd22521a143008ce71f164cc46c98cfc91f72094655898888930ef43ef837d231e20843ca80870b5611244c0832b11f60b9c17582e112a624e44b58a5500d2290c8c38281127250c46ac4a43a356290a52ac261230d23ee4108cab136d11261be8825077a1e5403c80870d7a112452a82eb1cea3a3460d87df104a20849b085ab00d230b403a8a9d1bf6249c677857909aa154c01f932927f623ea746c53b0892209441085ab23ce1af454e8dd1124e098481d4e758d7a4f8252ac3bd06fa32ac52a4df180ea16ac30091e718ae0a0474691a103464cd40c44a558d7a1e549f044498d7a112417082eb05ce2a7452a4b4f85c20b5c7af89fd213a25744b2816b007e154c65c8f8b020a041c1fd91bc94ab40ac4a08927285a2562224c6bd15be14ec9f0437d90420ef43ca837d089226d49f789e888930df4224882510420ef43ca8a55169e27044c589c5142a0b5c1708df112c12d3e41288210a7626cc4db9451072a285416b8b4e94ab0ef41be882510421e5452a923e998728c44c84a5586fa112441085ab1cea295416b82e705c2254c4b58395256248cc8d08071279a18146614e75877a1e54224837d14aa0b5c1708aed1be30e545a7cb4f17bd35669899368969f16ac91988751ba215e41938187169d2bb6518896686fb112404385ab0e6642f41be873300ea20944108aed135a25844c589c50a8a0b844ce8bcf142226fa576c73300ea2094410853b0a7e26dc4c4895f1336) (ReplayFast.packedGroup 6 0x132523c0dd0d221a4c33580c10aa60bfc01f815b02d205746ca80b11486016c523844d14aa351c7f58a1c94ab05742f64a4782b6290c52391bd07f2136c2324a4782b6290c0ae8691002e2912273c4e909ce26f2522c4db08ca2ebc2f6491983360a141a8912281bb03042a982ff007e037403a80c9018e489c48c80171c85246606e855305fe05a46ca803f018202c403a80c91dda031c92e81a509b6017206ec55305fe0374429c1751b290376060855305fe00fc05680b101d218a48de885308d2105420b8f4d01ba09a49764629802e066c7c58b83001e18a420d8e3c90a746f41fc884100ba09bc48c40c18aa60bfc01f868b0f0228dc0608f4d083a214c2358469015a46f425d83fb259e2c2457f80dc81831a2c17f803f0f02154c060815b02d201b46ca8419016211ac234849d1487210418b805c946f070413481f6839f073c3324a1d8d52467c21e491990ee07dc1e982cb039921de03b807304d207dc57d83d290a70bfc01f8d9508d611a40b7849d0f7f210486c805c8d5307b44e44629806a03742eec19b037607d22e0d19f138916ee58589f08b5703040b48d8a899b1804341863688ab1fc425085f4889312ec26385f2877f164477843bd8a5e032416d43b592b22b2c49f437d85c6284219ac27b1b9506567f789988313262c29d8988828f32ac4b041199ca24322084c98f1fde2592043c9bb2156277a041c0870b56042475980870212051c2d5808320ca16ac9c78a410e99020e0438109028e062408c91e3010506262d58edd0b82204438c874c810716ac672808320ca26dc4e289e3143a25aa0a3c087021204648f1814682a706ac31c41478b561d0c67281190106051c0a984cd1ce21124520837d0a764ec20a9cedd0c51020e2d584f3162e234c16d815b02ae020a0a3c119075616ac6728743099a3b742e0885318f5020e57989190aee153404141198b5641b4354881502321d340a3888318c5051e2d58ef9077e1aa43948815023221b482e8c7a8233162477c87bf22b504260438821104a20748f181090232051c4c089ef02a626520a3c0870212120c08c81470b5613cc43b4147810e20748f18109032a20944108335028e0ef20a9ca9d159a1ae42bc81530f1a28da0a3c673023216ac034807700ea051c1cf83b5185a01e45188ad31bc244ec0c4840708aa3a648f8445589aa314a1dec08702122084412881d066a27044d9853b010e042408c85ab00d2209403b8075028e0e7c40e8821195630cc0c4936c866b01dc08c80750b561cbc0a383bd073d06564128077023201d40a3839f090620744108455032a290c2ee913e832b0464410881d104a01dc03a8147073e115419a4189823216ac3978147076a483424180750c06405c0a98195285213ec31a8dd30311115608c872f00ee16ac1ded38108a90466241872f0b562a048d08f810aee495478c4109904a208404385ab02120ef42dd8119138a26dc4ca91ab0e9a32ac17382eb12a64d4449c474d802242da08cc087021216ec2d5881d0232478c412874d0ad116ee2d583bd023213cc2dd80d305b51d360438109103a478c41288530e9927de7a68c4f27d5214e42985ab077a285417382eb11f640fc4a4942d125d23ee339919e90a716ac1de91d3073a285417382eb128e4d44496474d8b560ef408c89b3138232aca158c32877b1cc49aa411995c20e6c6284109903a478c4128821010e042408c83bd1042209440e81090b5601a426684f30b764454242874d10a6259a3a6c5ab1042209440e810900d2133427985bb222a12143a6899110a719cca218f4d0e62367c57d8249142a0b5c4fe909d03ee07c4062819b00651d364108825103a13342dd80b900f20b844838821104a042417085bf942a25f22ddc5ab15e624642a685dd10b210aa266c335099a25844b3924712bd13362668569931616ec4c444cda6b60b841884335866a279208cc0871042209440e91e3021204641dec9ef136e25ac4ca82e1180e047e65589c48233021c40e91e30b5604642798a27023e0c3e4af8cc112b9047e4108825021216ac2798a27023e29144c4411f823e16ac2798a27077a09fc18743bd85c218243948079077a34b47f781af0cd619821dec5ab09e6289c08f830f8636320a08fc5ab09e6289c40e8af48233021c41285ab023225844ad895f104a32ac8cf8cc10cd619e49e58b4e8233021c412881d23c6208408485ab268e04644c58989179a0b5c84e811f233d06663428862823f1824570866b0cfe4f2c99789871f3205442a98ba082330b842d58ae106ce1824394807902324f9c4bb8b6d0cd62d8c574411985c216ac570836700f225d4a2a8c39287d04262d58a47033244749488011001a31ec00c867323d5021e2d58119061e04240438c671021021e18785ab023204242df8069077a1e5404389b5138627842b4874d0a764de2043c30f0b56046408485bf00d2214c3a684cd0b56214c66f8119021216fc4e0830f00d20ef43ef918f0f2a021c4e2938305f2047a429c119021213341878977077a1e544c5832b17e637444e244cd861e16ac08c81090b7e01a42b484cd0e9b1c948be88168c8b02ec15d86450a3113362d5856919be046408485bf077a0c3c3ca8087099a1d3429d8853146225aa429c087077a1e5408c830f021215a43ef918f0b7e13343a685ab19be)) (q (ReplayFast.packedGroup 6 0x17443bb4627817640fc00c88ab0cfe01544428011001e00347a68c4f0c4e01466c18da100a245e47af854f1ea6229e17187c48c4f221405d903f003222ac54780558022003c00687950f36229c710886c803322140078011001a00e40198f4d189e153466b8aa318f6150400c805514611506270869308d502ee4428011001e00347a68c4f0c4e360c0288f5f017600642a0886d05ba469c0078011001a00e4627866b0cf219cc7798c7b14ef1804332485b9a8e1fe22a0c00f001a00444428e21156a392205dc6271b06020c48484ed1e9a313c0288f5f104a0044007800d006609d405d86930d1222ac63d840f10b621b417c81ef0a820be40ba9269054e03f242dc0bb0cd6189c6c18f4d189e01447af88851a6902ee13a86271b06020c48484ed1e9a313c0288f5f104a003c008800d007200cc0fb81f305f20bfc7a980bb10b622ac6548aa718f5216e27084670eee18d498746278ff62214008800f001a189c6fb88a71c42220c436879b10b631ec3a088af14620062457c2750d2635ea42dc00f002200346fb88a71106189c3fd8039189e22bc345866710b62ea439e4627801e00440068ba1115e216c4428011001e003455a88a71752189c00c8a77085d22be2cc87d50022003c0068df7114e220c4578079001e00440068039185e367c344874c9bef221455a4ba1915631ec33b8011001e00348cf88be949b29345d04b198faa2c626f8c597192534b61c582d28a8315047a9404f8f420b640274c878b323c02442c5370022003c00680791be200646fb888522f213cc2cb89091b42321c6964e0f85ae28426fbc00f001a004429b8df7110b003c4424df1801e00440068df1117e151434988aa9be3003c008800d1be222ac2a288be9be314dc0078011001a00e40198eee9bdf335c3324ab58f2a2b7c55a8def18c52ad689a866b05ae0044007800d0066313c6f88c7b14622ad43a64df18cd60b5c008800f001a00cc7a68c4f111607d400c8f411e7a21b416e90ad116d37be008800f001a2b7c64182e71bc327dc45b4d9f989e35243fe8c7b0dfa199a60bc6e3182d2bae2a68aea8c53154401f82fd0192031431480389b270a047c44d8f9eb2260c13f896c9b1703240628bbf006930f6295815d264530e69a0932302ba14c25e5c281050a2f2c86e8c38969b284c21281c30d0a180498e9381169a4cac1458c3d20324b9a0bbc5eb0be604e40bb4d7d809604fc307863d09460f8402e82250d6922ce20188b29ab31f3c6a9c96f0106258a696c7d50ff92c662cc8b189a1710d438b90210d5d145628a89889a0f419c7a64cc3998623aa473c27f11cd139e730808309cd322e1b3831d0ac1139e64584e71359158672f8561251d33f6707896c99f32ba491682bc99df37bc4f94ce79396274c35f89ce9987258c1b7898c9917139c6be4c79932e15f44c44c678f6a1ffa629c5b10bd5133e0df84ce98a33bac78a831e987305742964c1f9a0e4a3c3ff4c1d8fa61f544e74c1b851e4cca603d2a900b92fce81a87e097431fd43708d4696c7070c5514b4f85ba2be633e8f6e95db1fcc3f883491a8d24861938e868f471e8c4904a45a0de39e250dc1f703ea09bc0d649198c022c24509838914e9214e02e8ac91ad9134601f82ff146e09d44458e15189e05a4268822f0b5720b41ee44d1807e030413a82ff111638540de84d102d201740d685ab207a10641fd846710a6408c1ee815b027603f2429c75f099916ae17f80ab0b55134602c805b09ba06b41ff86f32672119a245c78f0f220fba1f2c0ad1c4103062a980c081bb0bfc01f943d03ed03066c7855310a6031406580c915da037448c8035082e13d482185530182214c57680dd018a246401a841706a20324065803f07ca3d34134882b24d10f9603b84b9039a11943b283f900b90376522848b10a6032406280c101ba01342a98aed0242032c17f803f09a22be450d826904a607bc3b2819b00ba00d41fc847b082e0f941f74a1b9e9a0ea420d833b05060c8c103820f00ba00d41fc8a1a95f3032406580c505fe13d401a819b06f63b941d444d1871a3d3420d85c315ea3b2c6b384f50776423401a448b948a154c06e80c110a61a4406480c50d260bfc01f86f1091600d4268819b22f645c41af837b1e9a2be42e18fea95f31cdc7be4af58b8614b2245c55315da214c06580c101ba0134348803f002e105c27a83e5091611941fc884100ba06943b291a503992bb617f80b1148f05bc6ca448ba2f60fbc24a84b509150f9642984f5082e03240658553007e1e3c1f2940508ca12e457d876509b63eda522c853019203142a982ff007e2914268841708ca136c2a982ff148e36540b787be948f0bfc05880e91485134696c803503360dec7a6841b08ca134442082a8948b214c06480cb018a03042a982ff007e2914074816f148e3d343df83f9006a066c1bd4a4780ee291c00b83f9039a29563b2805c948f4b6482f4a4590a6037434891710192154c17f803f1b2a02c452183f9237a066c1bd8f4d0b5e2912429c2ff148e031c42980b101d2295426a84db1e9a0e1c5214a55807e0bfc2a980dd148e030c42980b101d2295434986910cd6030450e8feb071616d47d04a5586a2246485391bd034a079c02e83d307f2439c20a8a1a90a7154c17f8852948f154c17f803f148e05d47d6404d8106) (q (ReplayFast.packedGroup 6 0x104c822911301824aec55e81e5020e14dc3b54abd85f24ebc55e4eef8cbe07543344abd85f20f4c87180c1157a0aaa774d027049e3b8e1c1800c9d673e1c9144abd80da0d9c304828305024b6c245902721ba1adc37e8729206a35743b2c7ff17590f963fe8bac840b26ec66089aa824b016402b834f01623b1c37d40e985f20d4475983e5040a03a436f8a390dc205bc0588fb70562438c8b28283050e01b43b2881f0fd6050455e83d320d6055c1d48125090a4d2a55ec26903ce079455e815501f91d961ee83d704d2079c0f28f0d157908161a882f904ea20a45878b3702720812074c82b01d1076e0e081db19b20032074c2f91d660f941a88ee30eca0a040e18afd095a459494d80e91c623b960f383dc9dc70d4447f84a7172204f47638d549723017458fc26f24d11d96759835105f23b8c3428d5517220a0c58f84a70f7e017413783dd07aa03dc0b4921115f61d925c8cee305f23acc1a882a903ce49a21f2c78f0c1618341f28b909dc73acc772823103523b8c37a4ee586a20be415880b1163e129c02e826f03f203dc1ee4eb386a20be44158eb3050e2e4415480af04620174771c4a7163d3b3e330931d0e793ace41582f91d6641146a38b1e9d6720ac85f8b1e9d1b24f4171896e9cf31e4414291be9c9313ec27c806c9c4325ac6b0c2e312710df603c81191ac227c449e837d12dd38766f387fc9a2b19e44e84d0b82be34525f9cebd20521f0a55ec609001a4d3477e476ba82210ba3afc6011f111b5e4e589cf0cb310dc4e840718d1209d40f8406fa1ce12b2036c06d00e201bc00645e78d0a1a2437882f90cb219540f782691ead08464158b1e83b349d489a41d78d3a197a0cac15707a5059e3448717032a209c94c81d902ce1b5426f877082cf0654413929903b227cc3448609197638840de81d70d721b5c5f98e5f12de20b44cc82e10d1238840ec8609197606f40eb8d850ebe1c5c32f8167171e402c4d58b8b1391059e0b381bd0f8614dc2f68eb7042227222efc10f0ae9075e38b86090ee2177c2eb84d9001a075c9989282842314ec4dd41d99cbe25bc416899905c2209c4f986890c121dac3b0827104d608442ed85e703b201740b38171001a24f45bb8c7f1391076613586890e2e1824710865f037a0764357849708f64c7c236800d0852053c86d852e842309ac13887170422017455e800d08ee387255ec7170c121a24330807504e21c5c304821100ba09ac72f896f13320b8434481bd03b21abc24c849708f6197c3e185370bda11b475b8428842309c472f896f13320b844f986890e2e182402c8abd1a161ac4357820f0421342e12d89991cbe39244b74abd84d6003455e80590d12075e3048d0a832b397c4b786890c12065413a826b13320b840eb800d16ee39de73889c883af1c5c344860903ae19825f9c5791ba62fca738ccab1375075e72f819504ea09ac13886890e2e18240de81d703b239c43698d470d621abc3b687f9193a12548394e7192de26647388c8313e539c638b86091ce21abc3b68495042139c629b8d850ec6059c2f985f51d6e057409e80fd227539267098984832b1a2438b876f1b9a1dd436886d309b244bc73b800d032a39240de86d70e2e182435b82119ce210d20cac6890e2e1dd426c876f1b0a138436889df1cee00344d586d71b9a397c4b786090cc2059c33e81bd0422065273bc609197508460398e75042139c63049021266239c273ad07907060f62738d01d204139ae0ba855308f139862a287c49cbf070c724c6891c41390e3918721001938e62f885ef09c21552714c82b15620f5a6fec41d1bf938863048ece9c3b18247014df7904a3d822e2c5c30b8a107c9ac800c9bdf26c433c89b69bc34ef49da4da185e238a26cfc67d1c7534d629b87c299af20842d888168a83154c01f854098f7150c3e24c638dc62d4a314c4170c51313e33e87c498830e6c1ce8f2f00192fa617e803f0d2206a49b48f8b24da2eac14383fb26552cb69c08b4d0386284c53a815b05a210945964ba981062ea435886af204e016c8104ba981061b6c36e9021204e1ada5d0c4e50f152cee2e285c3001923de016802f11ee22d256cc2ff15b12ad600685b51d652a9e5768ac90b260d2c3fa4a7792de25846ae8662949b180c36c87f10c6e27de2518b6891a70e7400648cb8fea164c71c48bf8b32232a45bc06b1a8e1b4c3f982250b121c6453488ab9bbe1ac435985910c1e121a402ca671026131c40a480380ee0e9a3a6c3f512550efe3d883bf10021f5438189d08c4f2fa431b43bf900a1dfc40142db8b62234a028c81d1bbe0efc3f9400d801e00440068051117d02ee3428a7680ab19f48d340518032318c4428011001e003402888b713ee0b9c50740518032318c4428f08807329345764033868e485200cc055110a3d34008800f189e003405d903f003222ac01c8c7b0cee014405d903f003222ac01c8c7b0cee01544428011001e003401991790a9e3d4c3e28bbb05c63782019c0bb207e1fec01c8c7b0c4e1d344168019115600cc2a785d51ea62eec43689f7046a310459d4033807231ec05d903f003222ac33b80550022003c00680331e9a2e547a98bbb13ee3d7c1718b1a8073189c3a6882d04ea02ec81f800f0022003401c80331e9a313c344888b1bde3ba40f982f90f1a18040d682db0462) (ReplayFast.packedGroup 6 0x26da3bcd223010a1e3c4fa8c6323c502164fa91e324460214318cf4106ae0d645648f4a810b1fa44d991e324461dec4dd8ead010a0d1c1a8897513120db453c40859cb227d48f19223010a216c4c4929b1376488c8f187e913663ab44fa87790c6206ac56e485b90560bb415486310356216a042d22323c61fa44d98ead137627d455c80849d5b26ec381867b136d02164af898906de1de40424e598fd226cc4fa91e3244639644c48ead0db21bb44da8ef11e8226ec0d4909f1cb93d0640e8b649e6302c47a04ead93ea488c43191e31d5a396479889bb1e97351c6ef4f4185e20aaa798c9f50c0626d44c487e91366478c91187790e162b766a38b2515b93ab64fa8603136a39644c487e91366478c91181ab06ae2d2c40e89bb253639765fb895e9cb3478c1f989f48fd327d434287e896cb1fcc3fa86ef1a8d1fa64fa860123c6488c0a98d4703321bb477887e92446478c4fa8601033203a44c486ed0352427c4af8e590db21de43bd89bb0c462d92057c0af00d9054e37781529cb327d430091e318c6488a6c0c4451e61286e2da8a1a974302e40144b0585060a1c81683e100d92b7665a8974943716dc006456b8ad646140c58291852201b228cc429212e2c120c7c4c302ba003204bc68913be397c0e189ed0bf6286c72c8f4112ae1e947a282f7127a01e40c782d50a3242540688097130a1f6c13e8adc812f070c3448a1b1cb2063c16a8e5f1e823d1416b82f7127a146484a80cd1b02199c06889c90a86025c30692951dd60c7c1359015035a07cc2278ba70ee21fb46d589f28a33396416a80b900f21994330840b1c86034c0aa815d1392150c28c84e509da4e344ea4add89ce1e2a0c7ca1b1cb23d047a282f313320b5c4ef89570f4a397c4f685fb03861a241b38add0cca198498e932f1a7626143ed827d06522e84519829f0322028c90c8ead031d2e8613e807917412b7650d8e591e823d14179899905ee24f416b89df12ae1e940e1878d0c1a3d2c72e8e431cb627242a18adc9cbb48641c980a3130a09f472e4f4b943639647a08f4505ee24f416b89df12ae1e944d58549189d3d160e186891ac642b40ad8e311b024254306866701a2030c7a2909700824dac0d681f49e8b070c344866720ce003413592ef2722113c98787709e83286c72c81c30d120bbc57e84ad02b638c46c090950cce034406189c9127a3d04445806f083a01027a0c54313320bac33d8adf13e5286e0e186890c16286c17782811c6212b250dc6890386182c3328425139210644d586611c86005c4ef89571436266429f91049e7b0bdc8754a1b83861a2413a82f314360e24038804120b63362797cacb13e53c6600b8013207a195c31c471b8e361c740064e83a03a3a0a78ac4f727493c3656889c4900701d44014f098d263782781c28306453c0602588929dfb19bc71d4eef8f1a3ba635884c10d692ca63958b289cf31ac435b849b090d13de27b84f500d937fe40888131a4637760af800c9b6b0bcc56a42b987220ae26aec07500ee0e92517ca2f2159064e0c989ca8e0b1ee4382403d934e26a44d0803d13453456191831d02ae0e9a61ecd550fe530e61cc8397001930d618f840502660172150c27b0541297642c8a5d00d92ff629f90f297a30ce47434ab789f22ada5e5c20f23e90dde389837714f12af64168bd095130e3c1c6800c947b20847f347659272150c4e2475f8c16109432acc390a590a8e2988c3d0a5907860a785ec811f44ec0f08bd50546023a2f3c93d0e0224da1bec9390a8e26da151c4f709ea01b43c6868b1431074e6a385eb1eda1fc425086f4811f2f5489d81e10a6e14c4296815d091627d42d785b1011e003484a80d505461204740866b0d0e1cb4996923525c1023e5ea868b0a6e078489d8bd50a5a14c40ae8015011e179c04b80d1050e122c2cb84811c7a182432a81d31cb6131c866800d265a0944192837c8cab00540f0913b17aa14dc296853102ba122c71e84810c12023c2f3809701a20a1c2cb8c43055e4a7c16b81dd1cb6131c866800d265a01e412883250ac21954778875f0a8e51544dc475f927a23ac49d465580f2136c52583f1232228f46498bfc8bcf122c3438e43090238f433381dd03a6441a245c6010d0612069a0932287cb1a143af42a3979639e20f3c7911869078689d841f17a9076e68a89ca83af182424d902103ad073e4f992990fc103ee07d91ef227e26b207dd1ef0a8a44fc4ce403785f22af4056803700da0a148464037806e2af41f480fb0546294a07dc037084601bc1f383e9084a2af407481250826030417c81cf0dfa1ca439686550cba357400681f503e205a407d826f0df6444c2508e831b6a40d41f241cf85f200dc55e8609039e198415483e70846005c30480e905f20a0c35b8a891bfe3ba42f382692215073e01b83e7002e070455582831bfd00de55e80ad018203a409284132576182417c81cf0e563bbc33481bd006e120424582a8839f03a409284130c120be40e7865f0cd219ac0e081e103b6003489c8537085d073e0378abd018203a4092841325761bf434e87290e5a003430482f9039e0aa43c8848b1bb9073e0b480ad0182182417c819b054601b43c9903709ea35740e783d306ce1d920e7c1e7039d3bee1c1831c9df31cac779c72d00192af60ba82f901d204943df849b0562))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x403c25b8281035206fc6219017059d12de8078281096e106c87481a91a7912de8078281248601dc03a8281096e0b3c7a18b0d0a5e0e5414081a9055214dc042863122e609dc2008b5f0c7d403e1408da101962f6c1ce839b1e8606eca17806c896f1e4425b82d1037613da7dbc0850f8512de27b80cb1856034c06584f7122213dc042838b0736455c25b8fb7124624d449482e7147a285449c4fb7810a3edc75f894305d628f47eaca091c753ede4a38989147a3e161738e839366021450a89b69ce33afc49a4e19833a07bc0f88691008136a60b185ec98b7104c36c86d113de27943398c5b132e02146708e3a9b2f135420d846299c30bac17082e7127625b44aa80b11a512d5e03c8b5698df14dc53f4c5b8db231bc4f286d10db226e404289ef0ce6316c49d8c9d8a8e44d262dc6d10db226e404289ef0ce650cc36c841302e6180c62d8e3b12da0b745f4895498b7153c01f8c5a98df1b6436893a898d7209476e86268f9300fc3e44b8f93721f3c4d74ab5826e04b45e54a6393aa3ef44dd4895a68627ca435d0a7127d1b2e70c852c8863005c218449394c60362093cedd073a2ad207dcf69171d01266d4891100d900766e98e82801f003c02686d90da2115c20986b90c06225400e89ef130246c416b8d9312d60b841718995024a24e200ec89505ae03ec00780790db21b4422b84130d7200744be89b313ca270429d912b1f0a2b2c504401d81061f442ab8673003a020c46b401d8ce64514339886b0d7202143f087030ce632d43658acb003a124c3a3401d8e0619cc0938c6b003a3ad48cf804898d702144d6898b129228c4092921c96c302145b04a07823e26da44ac0850106003c36c86d108ae1f4436e86db0d7222544f789e313021f8c54e93a3140e265207dc6dd1ba6104c279913f0b4e03ec2b884850227044c0364a07936e020c4f880850f8632ac463853706fa27149bd8fb70b4e359a44ac08510b2020c00789e70db2279422b897d0fa21ae43f18a9d26ca264446382f91f0921660428a148fa31f446e4898289f70b5c63f40fb801e1b746e984570106104c36d86d90da213cc2d391250ae204b4807882f01f613ea352c19d256d13ee27985a70ae2005c27d8c910a9e4b0429685ed089e0bfc8c544fb8a5e14d42a6842a81f7180c1458d96801f03ec27d84830d3a1a949af800e8d4b13ec34e848301f6005c36e901d09e606f48404445888a111c2f644fb81f61b7422b860309f61a9435b8c9d1e591a9607d872b19c2003a27dc20b269503ee36e8dd309f601b442c848520fa4c8407d8603090a4d2c99f856b810a2d7a27dc6dd1ba613ec8928413022615d434e81131ba613ec2b885ad26be003222bc457112a104c08a80830dba169c6e985ad0b520034635848505220ae42b589c9237239c22b5c4570b5a16a420981150dba374c0068c6b090a0a4436d856b20f20ae42d38079112a1b642cb86a512aa281c8eb4c6b964e46242ba4b279d4a416454046a5890a1a941488b270649138e1488b4688af104c08a8c6b179604fc2b9848301061b6436886db20f220bc09b8ab70c0631bc2f784e308ae4242635c413022a2adc14886dd14ba4414036804b027a13ec7ea48958826045436e86db1f1a22545e586a518d615dc55b84fb00d931ae20981150db63e345e58283230a3754885800c912b180c44a8c6aa2170a0c8d08b46a20b29748d084830aee04cc08e805d08e601b2148c28f052143b61fd935ca1d705d42a985ec971f00343958b8e96f315345bc50e7855206946a350dd859a091c31350db894e0f5c1ea8139045a017286cc35101d21fca864c8ff094e1fca84ad09513e142fe6ce84f6a16f17bc2fa85b509c540c64f787cf2062425604189d09a1f17e468740c5818a4252855c15f265d0b96721866685bf0b7c492893f05ca256a853c94306de255a84fc08524490d6e2128db8854f04ec11782a706b5423640a8b01202241b61cc800ca07b37cc81e89ea872f0e5c50d506b983a27b43ec89d4a0cb00340648532a0bf01d40b685b32099410e93c8996a07f05448264fe5a63224f22e1c5c31fc940f63ec89d2a0771cbc398800ca05b455c2138c22a04f30743fe50218c0e43b216fc2df238e250a80dc1bd1545343e3d28d0ea03316445584af195e20f7280bd15725693f867f089baa02b01d403987409fcf29a413c8fa311a52e164c6836d12f10286050806c8a27390c5c2800c84f3144c50d82789fbb204c0af881098530e3c1ec418b826630a418f818b04253df64be897311be25d2066c98504fa255a01ac0cd00693de684c897f0fba273a4fbc9f70fe13db640a838f001916ae0ba85aa9ec31a349554f5f894e08c46c286f30df13d667d186269eaf09b41c683da986b129c0258c349e9b3d346a34f538dfa078a7a6c3531fb903ce3fc83b701e52fbe1368bee85370fd4546829b0a11189e5cb8a410c4d3d061c58c8d1482204c2da8ead8496003272cc1750aa617d23a6c74d1259328e4d389a524be3c12582c2851609318e17e919a810b1e640424c3d86a220ac3fc4add86b230f2313c5b50019117600b860723fd030e061845d0c4e01b242dc6010352066456487ed23351fa627e8dd88ef318046514287850a0a1c0364085a446478c4fa80850c6226ea042d223010a0a0414187e913661dec7f08779199e) (ReplayFast.packedGroup 6 0x21041eb83d502e634b6139805c99f7286c40b4cdd99ba05540094cdda22e05540904bd3904a2f4a614c16d18512df683b924b14352da61388fe296b71e6c89a4b4b8d0a013250bc54f142d052616e827b0291090e03c8242955b05d44168ad88f73260c93e89408cdb0a1c3c945cf883e49aa2dfc69124d90f2605a8b4681f303e42df881d05b60e3403980770f7219b44ac8f411c9638045068c250b9e1fd41e4925b1a5928360ba82f507b519b607c85bf1ec6207416d8977155a26041f9838d0cda249c13486268f7303e41f985bf1ec6207416d8977155a26041c68cdf102e25641258b690c4f05d45be45bf81f20fcc5568981103a189c50d89590b7e28343dc897721462d2c40847b992fe25f455689810dfe1ee41f9897b0d7619b44938b5b0aa63ed25adc3f312f63fac26a8f7c969725ec03a895912fe29d425d8b4b12ee2d6c7f58b69924e19b62a1866c96b725ec4bf86bb0a6e19b449385531ef919b64bd879712fa19b44534b4b969615344b98cc912e92d2e7f59048955b207484c4a0d903a286c455ca89102916fe50d8b01148240aa07cc81d12e201e450680f912ee2d6c4c085bf143622ac26584d509b640ac5a58631155a25f4341860116d21bbc6a3905322c52d2e50d8981103a25fc4bd86790d76337440848ab8b7e286c50680f912ee2d6c4c08971103a3dbc455897d155a33ec16b82eb05c2249c4ac8553050217ac0e9859122da2d2a455c97b130219e43cb8971103a22ac7f789589edf286c4b8881d0c622ab44be86831156180440a839f02a217c42c985911acf2b245b44aada0ba25022dfc97101f225dc5ad8981103a16fc556901112b225f41708cfb0c62300c4a045bf92e203e44bb8b5b130216fc4bd8d670736504c4ac4d6799f60b84173895921a225022dfc81d0c62250417385bf20fe41744be45bf92821e6c407935f0b7d33ee03c9190996f1a4c6904b5b8cf6250440e8fe712b24f944ba40f9941a20742d890a305b6153407c8fe709c20e7c0a88cb686af151c50740f9930225c4506897f01f22504173915681f320742d888110dfa153433d86311ace26040e9897b16960d5c7c186790d7625d411882a905ae283c3a38547099603e44934a0d80f225c45068b5b0cf618c467d895905c2464267dc81d00f225c4451892705d646425adc97312e225043cd82e716b6260466ac67f1c752d6e4b8894105ce16c466a897d0cee3dbc4ba4a0d92e625d4506867b19822602506c08512e625dc4b8894105ce2e2a455d35714362c049188814912325d44b9897d0cee3dba16cc6df05b21f6e88a8f788dbf260c3e880831b4d0b663ed8985103a020c44186df1122351c2c882d912f6180c55288ab044a08bc39786b51afa121a16cc7db130a207444188b7130225c4812894122160b644ac48918fb6261440e86df0fe11f6e44186df1bce162444887f70fb62504506897b0c0607ac8bb4a0d9bce162436f888311221fdc3ed8941240611f489f897716b625d23edc97512e2379c14a82e71a8632ac50687da91231b7c6f385890fe11b7e441897119f6442c4c28de70db225ec36989810dbe28e4448897521e225047788da122f543c61738cab18b243ec4bb4cfb8db225ec4ac91790da628444c048ab8106369c4c188b712e222ac36c80831b4e260c885895912f62604812894105b30b6450848ab9196020c7a582250a3e22aa5add19f112319ac33c866f0cfa26044be8973104e1b4c5ad47db8fae379c8788589240625044ba87fb0fb620ac413897113020b9c4488a1112f522462c4860322ee224467d85a722fb14ec4bb517b924e0bac508517985c2220c4b851718386044416a44b3896608f442151658a8a1daa8abc0850f8628548ab897c9c8b13dc5ed90c3037e3ada00cc27509c21a4c45787770da61b8c3758b0f17662af40b984c71c8a0f6412b80189c7f2c443718ab11c7e1fe48aec1a71a8d456e543834f18c5455e8ab9159944e3ddc80d84f6a2af25d42a38927226e107c8ab8e570f1a1a2c2405157883e25d42a38927226e122c4bd85af110a0214065895922ae1c8c4c086791c763fbc16e8971018225028abc41f26b144de2d980c915d5426633d8fe71f4a2504041897907e625d44bd9157213244da8abc88312fd44de274912b8bf6372a894c679233d35461b98d50a2470b9c508511d8d0a2464541511581061f6a885c81d220b049c76e90e99436205284bccd50d121c7c56388051fba16c450d90ab15f63484305866709c2425a86fc9650cf225aa853c60b0c1a46f2840c8251cb13c1e0b685f09acb1e847834c4d8f2a3592323c7b90c8d1e963d08c4c85331e9414c50218f420a72459c0831165014e0418052a03b13dc86f501782b24c32365c54514fd13d627a86caa01f005c81043778fae0dda44cc7b311313d9e96989fc9e8713d4a024b8185162e02798c117268936861408f308ebf13d43af4d3d8f66198a382c66d0e0921be0418f6685730a2415c428d85023682088c86f016b0a2c05a406d822201b208bc11700d90346068806c815702ac03640ad815a01b208ec11d00d9024e049806c813f027c0364095812a01b2048c09100d902d6146806c8137026c036408b811601b200ac0150169048e00a81228243005409040d9802a0362009c0130241035600980d481af004c06b44b78b62)) (q (ReplayFast.packedGroup 6 0x14c26a8c9d10e02273a3d9c7b31aa140e64f289ef0dfe27aa815c9f91fff44bc71d4fe38cde059c4f34a5f94be46142b88575097e003252fc11b14bd3f7603b81b91e6d3ed63458bc69efb10cc8b24f798d162c22779cea51c224cdc08d8ef29eef103c4c34f5b9cae1544064848b0a592e0e40e8b829e6b286c2944e4597023912768c075207d305604f8c149ccf095c91047578b621c9c3928757001a17cc0a88b1698db1e74636439790260e5c4084e4b9022392c50d4e558a3e3f74725800c9bdb05b40064acd8afa2b326dbd101136533f69d187e699df04a446f4cbfa0fe43a25c1d08d2692286a367ccc112891b3630580d08a5341b440a41298d9a3ed43678cbf205604a42a9852882531f7c0948cef1b6e1b347da8693104213846908a1b0d721db4392800d20561b3c65f85f302d614a662a8f7882531b347da8db70d2640ac72a86cf197e31547bc8079025234443ef852905ee0bf467e8f7d0f4a176e27f804e8a531b347da8db72056395427085370d9e32fc62a8f79007e11b429d904914d6105c203805b00b21ae409487fb1bda22147be85290206041448680950bb6430c96a4529a056395429d90490a6e1b3c65f8c551ef21f2c3ef80cb0a524b8c67e4885882e106c01f85370c52040c08280ad02d6066c5c188849cab1b3c65f902b18aa3de43668fb51b6e1f7c8798adf190619ac16b82e719fa3df46ffc03f0bba13842a98a6b08da0f7c0569175020537b629b876d0eee11ac80a84c5049622126a7c5b31bd91b368b187df08661b32120c64d04821922673c37326051c3e416827515751b3e6db882d0e1e1ae413a8abb1f6a4dcc3674abb89c23f8a367c7df0d9e3de42a490f28e1f04a48ab46cfa05605d46db882d02521ae438786cf0cd63d6c56c8f9d0976095c40787408d9f1c3c0ba8db7105a1ae43ef8d4f19ce1b3c270855316fa33bc74388c7064e0b5c55d4d4f8b4e467c824470f9b6e20b409487df1da23ed48bc90fa8d9f3ed42a287df0d9b04a48bc90f28bd3136418444fb8a76033a1e3c543019d04a63668db70fbe04a4677871f078e33f465f82e10f2a17a427d46c79042348c362ca1b102113ee6db88210d721dbc3b6825b09b2384c6ff84fa82531b3465f87df078e33f417087951b6e1ae488c86c51fde1b1c3358fb509c20e8c37e877104b604a2363c6cd197e1e543ef83c719fa3fbc3358c830a6e36dc33e853f0a921b3c82446c58d9a0f1c65f87df19fa320c36683c722320e8c37e8cbf0fbe33f43e58b590b2e01e457186c51b6e1c3c3638d51209239548b18fb48e1f1b341e3911907461bf465f87df19fa1f2c5ac85971b6e1c3c8bf8fb51a9e39567bb8e668d9b1f7c6db86cd1ffe0f1c67e86b9105a05b413a877709c2137c7da916315be0b5c16e83dd10823df26a7d0f120911d660b6882d0eb2137c73a45b78b6e40e2366cfff1b6e1ae479a45e58a7e1f1227dc97f0d7e25ea1e3cdb70d7213ec21983c70bca3954344802704ea46243058d4e8d8b1b3436289d89cab179482483c709f610cc6db8689004e4624305919b085117968da8425016a179472a8beb81a62faa72ac5e5236a109405a8db71caa0b5434491148bcb3ffc0e191b5084e1794006815f01a6109405a83c705a2198416b878d0a5e14dc8d845e5a36a0f1c6db86b900e6072c12491c70bca3ffe3448db68bcb109c33091151ffe1dbc3c685e50a5d471e3ef839b19de41d41b38597163946fe61180d10596182c33451b59b6e0f1c8c451ab98460d6c06891aaa3131a240e18666a30f15243e243c7a30e46248248425016a0f1a8c3cdb71c86462482485b30fbe1c7c67780d309f610cc29a853309ee153c81581c9230e32c21e3c7df1b6e1c7c6778e432312412406986fd0cba0f1c16a51899b6e390c27d853f231146c6507902aa357199c0e5901ca33732fc8cd84fb234314fc56f519b9b6e1c8417582e7264a009c7bc8f7d2323182c8ba8afc89f713ec7da518f9c862bec3334fff9c863ffc00644fb9b6e1ae40e18111231e13ec82480d316c6107c16a878d1a1513ee6db86b923160bdc27d8f78a31f070c8338687001a390c13584e10ee1462e0e1906702221a1c6b190ad02b60034721824925de4d642278770a31310cc56f81c3230e031c79e8afd07123df41738cbea30f0b5c6db8f7900820bac4458cbea2f34dcc9eb430990460c228bbc5bd0b7200328b6c76f1ae61d028abc9d70d7e27827adc66b1eb53cd64168e431e6a455a81cc38f2071455e721800d04da1dba88ac425084e034c5df80d09b17286429846cf8fbe3de40628427084a1b3c67e915705ae362c88a82e124b206f44c7819b00e11b3e17b86cea2af455c7bc51638a8a40aa8abc0c5083e3ed4815854515bd12062d9800c818b2864298852d019203142404a198f1a286427b51159b6e1a247bc883f084a1f7c16b86cf19fa0b8492c898f015a05a42a781009b171f7c67e82d71b6e1a2435c8e43001a2efc0e08cbb04d607c43c7876f05c249644c780ad034a0aac19d83bb24cd20fe21284271b151b3e0658a2f215a109405a46c78d8e2764367883e8d8f1b1c35f8896a1f7151487950f18a7640aa84cc5531ea941264e186bf137d40ae4da86bf13613ed64d286bf13413e0e1c38389001921ce14088729efb4ba44a64f79926e1afc4994f6f905a) (ReplayFast.packedGroup 6 0x3e7a0dbc06913be06dc7f187df063243ca2e7c6091b65101617d85aa863326ec43785450a8e26ac802893c836f01a44ef89f1161626ec29d8318832b06dc3ca86b923b6065218cc545139226ac2e78a50832b1ae402989852346003c4ef81951fc610140ca8d85001e277c7f187df06321a7424186a11b06488494146a1869e1e541368e3b05ae20b46c64319832a003c4ef8fe30fbe48842b74195801e277c4f88319032a139c2ba84850d4219b20cac00f13be27c433c87df032a1bec23e913f11ad06560298319001e277c4f88e0f045a0d34822919302da0652273c679080b13cc46b4319801e277c4f886790f2a255c0e7ce3b1d160ba449e8f0b11ad014e0db80530d72003c4ef81cf0f220a2414182912372121455085790aea04546c2830d942227c20e7c053039e1e3430786110d421a8c08e93010ae9073e02986b9036e1e540e7820d070236bc18e41cf80a60c3472481cf186a20ec52e847d0aea41f408e41cf861a392402986b9036e1f7c1c18d830906101435b830b0632297c2bc81ce880b120c1c18e4900a636f42bb8f81080a0472186c053001e277c3ca820f0d5a2a044258d830e364cdc26389f113ce27e42fc84e706fe29442b9830d1d1622ce0cd8aaa89cf014c00789df036e30d418e913f0676255c2738c8e90970e0c5c646ad8d3a120c7718e1080a7014c1478611247a327c8f183830906360a029c0531c92296c6e98291023a22cc91c8a5e836f1f7c6e49075206a2d2c0db8a5b05221ab464f88b300a6374a0dbc7df1b9241d45a5903514f626ec3c2800f1b0a277c4f88679036e29c4279884a94e3003c4ef8d8513e219e45388d9d0702360c892933714a129c610786110d72012c52491251c0240bc79b41b78fbe40d483a800f13be37245a58d8513e219e481b8a7120f206dc910c86f21e529c63ef9037206a41d400789df1b922d2c6c289f10cf229ec3ca8a7124420a241418e8aa44310147c0907d041a0e0418e4405890a495420283811b7a360c2b7872b14a129c6148811d0646089c5384b4ba06a162c08a833f179640dc5a54053867a014a53dc5ad07064a0252dc60f090a100c92b8dd28d5b11f4356907900ba478c52d8a7b00a51ab63078611023a1e3c356847d20f20c8a90ec26f00b9486e75f893ca43319cc9e8520d98aa24f2273c9bb0f2a272427380790f160a5c65548b3993e22ca5a5c57514be12141484295939214fc5a587a113760a5489a87c3168a330433b92c9237224f44f889e7123247fa2e7c54d0b9d46d617991b49e0305d42d58d7589b235cc3ba8d751e01481616e895b155a4b0a8ffc275105a28328fcc603252d47c62d88825271e47c28fac8250e5242aa8f8c8251d96290400651eb936e1b244d851e7827e12ec2f85163a6be33ea858cb9d0e4a37b444950ab902620441c68a1a9e5f1a3c7ce4e3da68242aa6b7c66b234d2bce136882d02ea16ac1ed804b033d294604189e714a2272403489df0cde01349498dd313762bcc2a38545127a26ac7858e8b007e14dc0d282fd110a497400b8e3c95e7020c03493f713bd2946041806913be19bc8cf89ba944b0bdc44e47cd8a8e2b7a0d5c6771e4102de144858b1ba64c2410385650906458c1924069810602dc02680690b1227ca034c1ab0c0e18140348adf0a6e020c4dd8cab0a8e272449e821915e506ae3e68083016e279c04189f10fbe01a494c8a1481df32ac4e440b7810602dc4cc858901de255c6e98579034e020c4f98601252e003c8968c74816f02dc077c6010af2020c6e98589035627cc04292970d72003c89687e0816f020c05b893d01de255a12cc0411add03be04180c39d7e26ea05bc685016e41bc6e940b7810626ac04186850c0226ec3e68083198227c2034c08304b246e40348259018604f407782d7010624346d180b71b7a4b245128f8280d3030c09e808304b20b5c48680b725923e0c12c808325920b5c061813d121a02dc07785a900d102de05b801522ea02d416740ef921a3922034c0c300ea0dfc8c9808304b2255c9c0813d05ae15dc0348499090612d425e805d04de069c9d682cb0a6a1b9c17492f719c5030e06186b9010609644ab92c923720ba449e80ef0f1a1e3c302860722ea02848588113130a2b2479740ef9ba6020c12c8957169603bc97e40c38186294494b40c38c0e1814300878f0f1a020c12c8957259246e4174804d127a030c050811314a218fc5228bb094a3069c6e9425985ae294412c91070562012c94b4a5184b204f416b85790106479c154878f252e003c56486f313da27cc52889f0a3cf020c02592970c021814303804d015a18fc49e84a305d621044cc40ef85ae020c14a82e9259246e449e89bb01de020c6e98f0b034e41bc13789c903e226ac8cf81c30cee279a52dc11b14b5478e1c092c708fa20ea8e9c63725fa1bda8e3c605015946d60e181f0a3630b9c71d45df9c9204fc09d85df090a02828cdc54f09ee353a870c22f0276017238ec71d0d6208048704c87990e257a152c603054a02bc2098638a2ff136c1ff846ca2f3180c73286d923e618dc7a483ff07f601dc64d9100a2c70ae41c9800ca2af0a443c9511982ae004a88aca491795440635886b50982121a87dce090e7d43c618e839307220032846c07700e6171a83fc7b519e141b662084aca09302b4050503f81a2))) (q (q (ReplayFast.packedGroup 6 0x23ba5a5c6ad142929c634881a905521e3c5c3828680331c3c00c86e91561289603d8fef11e123be17f8e069117285448b406d80da01720cac2ff1d8101ee356807b11da1e6c0ca87c28bbb0b3451282d4832b0654459440f82224d3a0caca71032a23e435682f701962e0427b919b218616bc00680eb05170d9c90541ad8d5a1f0a0cacc0d00f623b435691a700be018402280630086011c1458c97032a2aac44d869105e62d2c2ee891704ea20b4588870f11de4f7a0cacc0d035a241414582f311fa0104207890f0386284c445840b122e2d2c0ca4c97981a06b4482828b187a23f4207890f14261a142058919032a47fc5a58916881f19dc2078194987b05d417985530d2239ac01f8d9520de031c8bf805d027604f443b800d09aa385c8754c0d916606b603d88ed0f361ab43e1805f00c201140318043008e0a2c1798b2d113623bc0d68c3c91df0a2c03d88ed0f361ab41b3838b1f06247c50a8917198a1a3c13a882d1ae61b4448945dd85162d2c33b891711fa1b8c387428b80f623b4356806300c2017c0238043008a225c2ee81ad234e19f433788fd0222243a0d6ca7105160b2473581ac851729c429b828b032e241417980cb16fe1eac1638eb68bbb0114023805f00c2018c02188970bba23bc60680e7122d30f682b8a70981b47fc53848ef8bba0114023805f00c2018c021807b11da1e6c3568f8311de226c50a891709b230342d784c7120a22bc29f88fc981b14dc83b8a7091df0e2c48f807b11da1e6c35688ef122e2d2c58d48ef85e63d1430590f88bbb0114023805f00c2018c021889700f623b435691a7019e2d2c33e890f122e23f40e18a8320ce3e0a073c6ad142101ee17788ef0bba01ea072cc430a5a066c27b407b91d223bc356807b00fa039448580e71a51039647488ef0d5a01ec03e80e511de1ab4031806100be011c021804515fa033c44d48ef91de29c62ae88e891df22cc425c2ef1c891ab616b8079109629c447882dd05c60b8447688e911f205d43568275105a2ab4202836710820d4426f891b17ce247c60688ef0be130362538c9703c52f9e26f882d1eae0e3c50d800d0be2129c18446ad8182245c47e867f221a242c1f986ac94e3212c53888e905d20bac47688f917ce303448b8b4b1d6a245a606c06300c2017c0238043008a09d44168c0d12361e5461e91350cd6323c44d866f121606a45889148991f1c840374c458d1e2c4261ecc0d12361e5413a88af11fa0104622913497cf1bf45f3891704ea22bc47e8041187a311633586771792243a61ecbe7122e1ab4606c82d04ea1a8c1a881a5181a30b66a38173161e30f25f3c2810dfa30b448f8b4b17cd30b6412838b099e33ea538c84b05ae177447682e70f3623e45388917169644d25f3c6fd00f6020438087031226243c0e186090cd22c24205868b088223f25afc609038619a44408a83122229ce53980b4969719fc33c867311fa242c4878aab82224472538c2d71096177447682e711f21e6c13a882d155a3e0c5af8f008bbb39145a5878d010a2aac538855316be00fc2ee80ad07c60fa42344b8d8d22364a538c085120a29c44858b5f1b252d2e7228905010a2aac5a58a7112162d7c22e91c71b252d2e04291350cd637fc48b86730cf2243c676890a95572404722890500c6018402f804700860114694889714e2467c33586791bfe245a538c08511fa19f4589484b85ae212c47c82eb05c20b9c47488f111da3914459c1971209212e0d6884b11e20b7417188ed018223a2425c197120a1574474871d807e3aba356d14312351a8e1408351228d174e1408c448abb151c4804319810a38ea14accab120108ee3cd8b1a83d739940f586d90c6e47cc8bc91e883d715740f541cf844a351a0dbc0d320c506b60b388fc832f14ec480419580f6020422041678a8a2402029c23b032d0076029893d003a180c4ef80c30f2a32744dd4053803a180c4ef80c30c2206540db84031376235c10c8c3702cd00760ca8795003a255c02981ad13be030c0e741ad833a4a5a029c01d12ae06543ca8053035a24f417482951c7506b60db81951c923ca400e84030f2a06b44e4831913be030c74580b51f06415a18cc19500a64a5a0d6c053003a06540db84030f2a06b414ac0c323f2277a0d6ce8b162645d40b3ce6b1355030e7f1867913e1014e0db81951c923ca4029801d12ae100c8f9847d018627c44258d8322be09a418c81ad00ba044c0b981670ae2169c4e4834d127a0bfc1ed82950ba636544d5434d85d231fa18cc957034e08bc4ef8a1123720ba469c893c8187065402991f308fa06dc7248f29003a255c201879504ea030c02b81a7045e1c744ef800d1fc644c466c8be71c75030e7248957032a06dc201879500ba044c0b380c3127a0c643e191b9016a45d405041678156486c4dd401d832a06dc2018053003a059c0d291f308fa21043564167836e065400e8e491e520be4201884b1b064b1c23e884105624b44057805c803b06540db8053003a059c5a989e713be19bc351401d8336100c143801d14e22aaa00ec19b08060a1c17c88b3069a26ec00e84f303ce4a5c4e480c10a76504453f4aaba51638246c14a7b8322323a538c403050e120c89285a90ae61e34616919323e6454a425d2af0b5a15c2356c05d015e044c98546a38f2a0c6489a46a18502) (ReplayFast.packedGroup 6 0x232412388e50b7e23b445687ab08821d7417f88b50d5a1edc464802f005a23dc15d88b104fe0af445c44418f6e2324356844111b217f403c86410eba22d416e88b1018203dc9b991c08ebb032c3ae8b968f5722f447688ad0b7e1edc464824711ca1ab4017802d114601fc45a88b906d22d5a220c719088116fe46e85bf115a23a4518462585d628522dfc8dd0b7e230433987b71192091c47286ad0c4a228c45a475d858e2cea312ce3b1fde0b7445e80c1116116fe46e8673048e239435687b71192228c45a85bf0f561f122dfc8dd0ce61edc464824711ca01e4356802f00620b8445e8c710c9e236437e84419d962a2440942bd86760a0c60c82451675091e47e8247115a222c468802f006223c4368860316a6244a123c247116a01e4320802f005a110431286770cde2304468803f0b7e0af41b3836f155a22f22dfc8b505ae0b742df88b08c4b01e4356802f00621944312864f11b2234437e875c8883132c27088c10cee00ac01887ab0881091e3db88c9122e091c362c91f09ed091e12387b71192245c2d790c2848f1b1446086770f6e232448b854f1a9e091c71d46c58f6e232448b80cb0aa22de436287c902d6003448d8e3a923f0bdc5c0491b8cd619cc9dd88dc8f57151446246c585ae1edc46480cb0d5a2de4123816b0b6604142f9844f0a65091e3db88c901961ab400686c5051a3d9c3d5824714191b167c18afb117a2f6c3624917915a23b64768913916223a45a248ed8c8223a45188c090f86237446882eb01ee22f2474c54711891ab647488ed104a1ab447248ed91da23a2487c63b0c7e1e3c30386050de602bc15740f783520be413a868f1f1607e40f8890b1d8e4a6c5389183008203dc597490b85f21a3c0d4827503f23e2c420834f0dca2a1c31f8605220e0ffc056804092031b946ed48e991d2238440e882711ca23f635688dc911701e40178031111523a603c802f0062222c45e88e911621edc46488fd11a2240445a87951c7623a445882810f6e23243358677118215340d482ef1c8a3e2c8f081e7188606fc75b852e92031e5445e802f005a38ec48088e506de2d5a47ec2d705d60b844568e45116923a647488e511fa2406339882111b923f63cd88fd236222f247ec8e9104a239247cc2dd116923a647488bd11da1ab603c86ac91db20b446e48e98ff61e6c017803105ce23a450a88dd104e23b4478c65111b123b617383ab0f3620bc69f88d10da2180c3db88c90f8638ec29b866b0cee3a3c31c88c1033a13841fd84f7217603446a78b79001923a6173807911ed22ce524820f22a9226e2868896800f06a4003863e8f6f1edc28688c5112f14ec795488b8cde1892362c2e711611ab601780310ce64b7a2aec6830c02107c57f866508c62eac0bf84bb09ee0a8a1e7cf870f890ec63438ba704922b1a145c95f0a76258213cc54f1fd505a614081c3095a0bbc57e8e31214e0aaa0b3cda70fba274a073d1ef133a15144d64081841e081c08b810d08f6017203ec07300ea43c468a407b89be2ac2031c1691f9e11e2030c3cf00bf07dc0fc81bd20b5011e31d83df1509011659d90ce80870114023805f00c2018c0218081112e059c33c89170cde243c33e88fd0cd61e5c07386ad09c201ec47c882d115e390c32e816d14d6222a03dc07b12360114023805f00c2018c0218081112e059c33c807d122d01ee022804700be018403180430102225c0b38679122e3dcc022804700be018403180430102225c0b38679122e209c33e88fd003223e407381af00f623c43568079076106b684085931721059e022804700be018403180430102225c3cb81ac81031ab4031806100be011c021804504f2245c0408859113502060408279122e1ab4300819911da1e6c0b38cd511f9059e3008081033223b448081671d7e23a20b3c0e7037a241414540818d5a0204476879b0f8609e448b86c50cfe23f40738167121e06f42ae88e91166241627b88f5883e3d6a362c08111da1e6c0d6c6ad1c75059e04088ed0f3609e45a58916810309e448b806300c2017c0238043008a020447c8085035a059c47e80c1011e2d2c44d408181ce06bc03d88f10d5a01e404083b19a5e23d2040c1a90d5a020448986db08263e34631890106ae23a2040c2830d7209e448b808112020ec448786850c024da462a88e8876319cc5fd427984f2240214ac0790dfa2bdc44942798f321a3c073807b0d5a018c030805f008e010c0228cab0f8624142a2854711fa23a4535841f113609e413a88af04aa03720cbc78d09ee05fc31c40e781ce23f43568085120215143e140e78762243c0cb891701ce242c3008aa3051724143568294832f02141d8890f0516390c72d8905032e06b2145c3b1121e1b1448f8b87105a0a2c47c4b878762243c362891f09c21ab414588f911de05b4445c8e911161f0a512c0b915d5222e29b85430be616cc48246c589c21a2c410871f1a421b12363c69309c2348450d88af0e1e09d4392800d02da30a402585f08763222c13c428b80f623c4356828a84f323e403d88f10d5a09e448f828b86de482a13cc8f9144a01f448d86ad051609e203fc8210d8e348c3928f3480fb01ec47886ad00fe01f41d88e1306ce0dbc47a891f1042348c8744a25810a245c3398a2511f1222e3568085111623bc47480850d5a15743e148ef84ea)) (q (ReplayFast.packedGroup 6 0x447a595c96d165624ea531c2d71b264272459c7df206a37cc41087191165295626c84df105a47b44208b3702a205cc57d8a54945b15143718c4f13951e7e2a6841f0d0e30843af84f7207d0f866b881a910c6364c7c4863b0d7212943c8828724560fec7c983e107be02cc0208f95244e07e42ba84af1b7209d40b392a50dfa1ca4516879f1fc2257c63389ba945b25b44c18a2d13e51e7e0428a630f3e258c51689789b0723b48834d798e622cea184c38d071e00341db804b061135661398e749a9b02c44768a869a7341cc73d915d1cc9348e17f8d789a130bb426f84d91f063dba676c829199f2c3c1aa8760999347ec6a34b4b878a1bf45a586e909be09d48cc4b4b878a20a4558876184ea49a21e9c3d30ec20f5a359cb4b0d6532761b98cc4992f0dbc4694c29935a34244cd4c0d86de257a605c951014e24da5fdd31f1f2d2e9e00685af02ed04160b580c702092e8600684d90b5e36c25cec0150431170e6348e868a53348c2e18b3b0a5114962928b3a972f40b421384f7237e14d25c3ca37001929c65388cb907fe210245ecba111792e066a689e496af045c18f4b4b89060032599c15f15f52cbe20593b6965b0e5470844238846430248ac07307324a52247c60507c218da142c28512290c563049157090a123c9a58314960704c466e4af7871e408a573c99505c225aa563ce231bce261252cc2190205291e1798111038643d2186c30d13bd137634984dd08d9288e17f8a4692370bdc8ba82d0922f19e471d4913883a135c2354901829a0554082422983ea08a40fb48fd8cde26fa47cc9af019626f429d88f9105a209c4c689d305ee23dc4a582e71b5523e64d788f91396032c4de82f7187a23dc4c691cf129523e630a84e10aa600fc3498a6b277611b40c783df241d23de3498dfe91670e5c81a48b18c2222ca383c707116123c6664899e90c30f9c43048d38f6a3d42430c421231920e61418a588f8304f41ac82aa836b211c42e81b48f6305ac7e780fe8e931ba43fc45e182be3f1a1aece411381053e0a7835d026e0d940098539059642922acc6bb131d12be1a880e90fed123e39586b688e346942f04239843203fa10dc39b11a5052e30886b48257252c7cd8978800319cc00087d30e061ec425787fc80031ec4617867304721d240a5883910c222c43ca87d30e061f0434d8dc30fc204ac10d848f0ab220dc00084708e931f4c66742398e061d2411c8c0e91db181430380ac91d30bbc29d85471386391449b48e58dfa4e041e248e180ee0bcc7c18b3291930a24464800c91bb06a417789011f1d236649a8543138123564998543137d23467c69184919b503c4f248c987264a52462c95105ba25a22efc11b00e63bac18f92950bbe0d920eec10103ba03fa460c9df1f56279a271cc0b09c63cc245ec7b11dbe0b4245cce49023a15d23bec5ff000a1df23d0c7a10c8d064e0c9899e907b210c41e48b5938e013c4a44043a0f20f52015c02b0086382a259c043005612ca05ec04301791696021802b0b491c56021802b0e290086021802b00410016021800490a300ac0218850906300ac41848b18056010c51148478056010c4234843808600ac42148398056010c41c40658056010c0324837808620da41ec043107922b638d8e029137131c2e3489795ce2522093c7191dba049c67d488b8d26118a25fc6b7097e39e207dc68b0c1203ea419cf9323791b7e17c8a708d5b05d42a886ad1ea9059e0b386de805f208c2e1802e8f93086429747b79d4e27123d5d02518391d763e58d588d9b467c4b046ad89c241dc57984818b5e120215ec17521310aee33f8b1a805f2e74006402d98820444166402b810a231401588e5005a22b42a3802f106622f2017c02f11aa0af4468868505750af615e88dd118a00b44568547273116fe20f868b05e62d8c5178c210d990af601788d50d120aec15e450585e62cb215dc02f11aa1804462802d115a151c0428ebf0f8622c416b82e305750af6462802d115a151c042802f11aa234475f842f0f8622c433e82e3118222d464788ae848f16cc72140e384ea1a2471f402d918a00bc46a80e311ba330446084410059038e4628085005e235434480e3118215143e1913505ae19f44688601048e22f417382e111620aee6c988b4848f00bc46a86010d12091c45a82dd116206a48ad42478c021a240e1802712323cf472140e3805e235434488c5088200fc4648cab01c622f4060827511622f2447c40e3805e235434482e705c222c445a81c315fa4eec8338f4e80633c64332402d80f2225c464402b857a2324462802f11aa00ac01885b122b223042a2802d0cd61a1473488d0805b231401788d5057a23242d891591182151415d88b1005600c4016878d09ee3f0c43f88d1282239a2016c02f11aa00b421285b122b2230402288ad05d2038a022c5b10a9e14bc02282190e6a07049ce40e38a8a091a016c02f11aa16c48ac88c10a8a00ac0168a190a5a153c45682e901c50aee15e88c9005e235415d841f0d1628642d88a2688831a2c20f855101890aee46282bd1192110404188cd09d20214460854505761412220c083119a00bc46a85790afa23842d8881d21461fc48088b032482003425081510be10af6462807911350aee01788d507e20fd465c88d0848f00ac01680e2805f021403c86ad0f6e) (ReplayFast.packedGroup 6 0x13642708f830bd2267c4b18d190292090c56f853f00551bfe0c989d50576274c202894b0f3613ae3a184ea87831d6c0c982bb13a62754202894b0f360f0437f475b8326275415d89d3080a252c3cd882d0dff2744275ca15139a2744463867f03b6267c73e8d668783064c4ea82bb13a60f04769877485770f04202894b10560aec27589d122c21dd46648b0f0cd605cc2fa8537234d13ae15d819313aa0f04202894b0f3613ac3a1882b080a252c3cd8a15139a2c6c3e1867f03b6267c73e9269227513ae415807915620ee42c88b670be90aee0c989d506ce0aec7c1896309d627444d7840512961e6c270899f145a15146b78fd88bd30e0477144eb89d61c0483f44eb9d620f0a15dc40512961e6c26c84d513a206b615d899e83270f041b38405129620941c58385071e0e3450d8d19001a30b41f988831a36229c4e789bd139a17a44e886ff035a13540c941ad914e27344128d1b137a0fcc4e5838b12c60d9c202894b0eb6351c2c884eb0f760d4c4cf81ad12611d6e1c68a1b104a17c41dc87f48bd3209426c85e90eea33243ad9286985b258c412840512961e6c03c82b7035e30b432c85e90eea19ac3e285370be617ac0b984a70b2919664e88a151c76273479681da878310144a5879b04920f0432c838f001a30b626c84d513a233544cf465993aa09d44e88659080a252c3cd8a15139a4e044b1823b0cfe267c73e89bd27ca26ba32cc40512961e6c13a81db16350f0613a89d107820f0e50889ca87830f041f989d287830f0412483c3185a286c32c4c2d8fbe0f041e1836713aa40d403c88010b2e19669c985f288a731ec4984405880a275422988a71399114e32c89d1105a10144ea86c7133e114c22781aa91e31e542278e3a880b114c22788f112c6231c32c89d104ea101464789cd01ee2ea2577c9cb0cde2732478c65913a220b4229864711e21bf453c8cf706ce25e419d8a7184ea3cea478c453089e231c32c89d104ea1016335865913a220b43ba8dcd1af62104202804114a9229e41290ab1bee2904399800c8cb3114c32c89cb089e1e5457789cd1c7619fc4cf82f914e11966229844f1421114e4e98883139e0fcc4e586590d4630b44d788f1135e114c33c89630f2e03044538930985b274c33d89d08cb3274c1f981911396220c4e78c2d0cb1379e4158883152a08441188bb2985b0d4411a81a51859113e22789ae9b93136c72c4be797ce2102227cda7089e258c17082e3131a24c4060845302ea267c6e489d1046a242c4e5867d22853726227896305c624c46d382e1131a030457fccc1133d113e6d387950502113c2298aff139644744e680f71462274257fc44f1b4e2c2c4e8882d04ea34248a1866b0cde1dd464789cc889f369c16b898d05d624c457f89bd0a76370c4e5844f13a223dc4cf867d233d370e0d48d8327d2364a6d3cda7129536f633f8b1296bf01e42cb8a1b13aa1ff440086fd06ce2ab44e88d510e062d7c4e64da785d224c416e896305ce26346d38db9923e032c27b82c70902430a6d3c9af137a14ec174893105ba258c173898d05ae1e546d389d1226a28c466081db139a2aac4cf4da7a3fe09d44168f8327ea3c026ccc2750b552fa634881a91b06364c5f44cf98f2a26f467c8d6705ce0b84175894b12c624c40d48d4d1a51359e62f89bc99f319ac3468b13133d2fc64ea88210a512e667b989d2970b0bf4348940286970c74192834b19b90ece581831c828b0514173879b20ba1f0c71d89cd0cfe267c4d7853b1d7e26f42208930828b01e41d989d506062b1c1d58b85196a0ca417383ad047a0ebc0a28c5f00550ece4e882e70f360ecc2d88a1b137a38ec335826b17310ece4e883b302c60b9c3cd87c30a6e20842f984e1133e15144d743b386520b9c3cd8e3b0cd62fc41d9825b173226f44d78ebf126220844514bf197e2258a5ccc2e70f361f0c29b853f0a8620844cf893109c22e643ba872714363f440064c5f995626ba459c9af1d7e24c2323c8b31b4d019e3cc806709fe191a5d5caff1c7619ac425803f08820bf44e6926d175319bc4e54aff85ae0b847228962901745644cf44538a8a151c4cf80c11261113e33c919f13790c0689a8e3b1fde0b5c17382eb0602258a223c0830f2a2db44b191351c760b5c17382eb0603252c4988e45135e14ec4de42df9396020c4ef40fd85fe02ac07e41dd851e366205dc6830c02020c71e8ba903ba1c7c62f815b071e0e6457f80bb141606a443187e907fe0fec1438793012a0abc7788233254a0d8205dc6010d0638f40ee8c5f02b62bfc1cc838f02a2202c12b871f06ce111c18082df035e02ec86b8453089e17ca16fc07905be33e44af893f1d7e249257fd01b083e23ce27b8534888f0774341860118be020c71e880b02b6054401f86830c02414c2a9917f01fe04f46b3859483bb18043418e3d15fe3cb432f935f179e06f420c815b02a223cc3c88095088e36e401f81dc888f10643418601141606a44318d81088e0abc02585ec91e71a0c300865f083223cc9af8bcf02a2056c34186010cbe3cb457f8db9007e10640de86830c021e4c04981dd81fa07740e88447175536e61c7913b05be3eda5d4c6830c021ca407d8f2d0cbe0e640de8ba89b67390c80342cb859638c21f0c2f907c136be0ce86851f91363638b877083c305740f04b378cee)))) (q (q (q (ReplayFast.packedGroup 6 0x258c144812b05aa0d2c1068c2f139d04ae181898d039609344e6905d0255092e1818081131a16c44ea8481035a01e41b7824b035e09347a8812a84970f04040898d05c216c41e189d4835b03cc2cb8081131a0d9c0af81ad00ee094c1278477049627542e38453077e258a1e1c08516350efe7d983bf1aa2273430491031cf1092e040898d08ee27440d680f3101a0e6c4b182e1078602044c6935f049627344e98673088d11de0d68477101a189c4cf86d789c232da313c0f3035a11dc40685b1137a189c4e587970736258c040898d05c2191e33e85e48c4f02044c6839b12c60b841248627133e14fc347876f0dc62b7c4e9462789c21a343ba44778b2e02044c6807913aa0a544ea85971ee601e41b390331001114e040898d00f20e4414ace9b12f106b60af80f30102286c24089091a820e9c26181ad13a20a544e5840506030214040830113191016337918913990a56040898d1ee633e44e941ad810a0a240798743035a1d6c0ed8673270227320d6c081131a0b5c22782e705d6274c4a58931068e0aa40c881a9034a351c3d486d681e703cc0d689d514361c9c39a89d1139a19cc14a88f113a50a564e886730102263412589cb0f2e0c02125c081131a18c4553894b028a25e20d6c6fd0b2e01e40d68e1c82f70ce4469827b02f506b637e859700f2092c07980390dfa165c03c902681e702044c688090b9a27540798ac7206a30740d682e105ce0bac4b1894b12620a241a387a8835b20240799035104e275460e8ac70ef6274471d866b0cfe076c69c899f0db2180c6b640f39012275437e859719e5020603c80810dfa06b42cb829513aa1764079882b049740cc3fe40f381e60a544ea8081035a131c2cb86fd00f2092c846873d0ffa2b1c01c90348497114c07981ad010210144a5879b0902095412583c1246a0f6a229c0f3052a02040d684c7080a252c3cd817502da24c444d8e0105d238ec1e0c9d10cfe19cc0ed899f139a18045514295835a03cc4e88081080a252c3cd85b1143626f439a89cd0ce60a542298081035a286c125880f104a189a14ac081035a286c125880f104a10144a582d705d20f041ed41ad880a252c0d689d5052a369c16e89d3191a258a14ac0f313a20a544e684051806252a14ac1ad114e275211dd1dd220106b611d81ad13a508ee202894b047605d4459423b880a252c11d86ff116508ee11d882b080a252c3cd8d350bdd08ee415823b0ff603cc040840512960b7417489631262309437f914b0be2134c0068f830e7e070c79e423b81e62744202894b035a274c415823b05d224c40ba86ff0bde26bc2a98afe847706b44e980f3080a252c3cd8b1b0f86076c29b8b75159106b607989d1080a252c22781ad0cfe19cc4cf89cd22b2359a0d6c44f047503ce040840512961e6c41680f30ea219644e9844f08ee15e414a90b10be227540d68b1a852b020414a89d50e4e286a14ac08101e619644e984770af2191c227840512961e6c14a81ad1c7519663a88753105a1ba45878ab10b2605cc1ec85f10bb3095c2e8c15f098e003223bc64701e61ae4202894b0f361f820d6c0f3010205cc0b686f31c862bba079c0f30e1e267a079c477035a274c2e8882d080a252c16e82e912c624c48ff81750dfe3e0c07985ca8ba3272c202894b0cfa1e6c73089ae8b9720b46cd914a835b272c33e81ac88ef20b404086fd080a252c3cd84770cee273438f80e31c8627544e9816d089e1f0c1d1854906ce2b644984477905a10144a5879b035a274c23b89cd177624c40ba89af0a8a1f1416b8f4d229613ae13a8c4488ef20b407141ad889e20b404084051296469c463853f13aa26f42d887251155064e270868d0ed90206202894b010227440d684e1133e064c55689310a922d120d6c08113a206b44e9844f105a064c202894b155a09d445789310eea267c2a48d6e878305d449841ad832602044e881ad105a11dc27583c10bb21d8c1ec44eb88ee02044e8882d032633243fc8b0f02e609d41ec4477810227444168ab109be1ba413a8772835b20b40d68ab10b22137c37485f1079a1dca0d6c82d035a0f0458787631b890f0626f882d1fb2452c3b491cc835b20b466487f9157a2c3a040c4eb13a620ac04083f32156272c8358a1109d6274c41581ad080a252c16b82dd05d2258c49881750dfe30941e0408189d6220c4e9406d841a081c040800d08ee407c03644eb880a252c3cd84eb032610144a5879b0b9627520d6c40512961e6c0d689d30ba22754275c44f09d517460d689d3032610144a5879b0b97209467d844f0e86285432c82bb838227320d6c743032620ac0d683f3102e220c2e585d10bb2377c78b8455273d06b6202894b13aa22cc15d84051296258c16e81930f360bfc3dd84db03591d6e58d89d485770aec498819305e61d6c3ddc82b156238a41ea817324391d6e202894b05d2136c5a1899e857720ac0c982f502ea28341eb8e2906820d4c26984db094212544cf8269001a42cc79e89cf038606ec4e6919b169226f20c9c40512961e6c0c982d71b4e0b7417489d312c624c4415838b06fe0e1c7c18175158e0aec4e886ff078212e426a85ef133e14dc9bf46ff9056164c6a3859106a62e421e0c17516be17c215dc82b04ea1364667916083270d9c202894b00f2064c4ea82bb13a640d41e086ff13a2) (ReplayFast.packedGroup 6 0xc5405080a30f5a1f2c14f89548f5b020c03489570a73277c0618b72862b174404187d10a7206bc3d687cb00d20c5446047ad835e27f43c489f3132e2d744b645d193fa020c27991d70f961d744dd89c914562662147c0830fa20a3c2bb85731c92083c0a5804b17950a3e04187d105220a3c593845f9ba622e2216c2eb12790a3e1038eeb0646095c11986b50f1a17442bb401181061f4424284f9156e15d46e99255098e183c103925704660c8478882570021098e04187d1022a1594147811d0c1e11cc1318e0308bd098e04187d1051e0474239860f0aca046c4f9877b0e3618bc131801104ae4b1c253804b23fa487c58d82890859098e04187d1051e0474239811b0e3618bc4ee860f0aca04543c2877b098a098c1f884a300ba317492b428f8aca020c3e8811b022a27cc147820f0c222a040a5871b094e012c00789ef00ba47f44ee82310a7206bc57d93371701141e40b80830fa2141c08e85651501141e2c580830fa2141c10786112229141e72487ad0a0e265c04187d10ef6003415c9414902f020c3e8860f090a205c08a811b115a020c3e8881708e648a240bcab701061f4440b92551ba5205e6e9907d14b6081c1198257064111ce08d811509f21214307845726124b1c02e84730019203e04187d1023a04542018d85001e18bc87980830fa204742428809a27e3e1a283c0830fa2141c404880d9c924acc2ba85e908fa1214148883a901326e472480830fa2202440687ad0bd1203604187d10522392451a83251076255410684991d7e15dc49d917722ea205c4e3480981061f443078485156e203c0ae85e910920042283c80d1012028c2bc87870ef6141c4dc48099c92020c3e88809101a020c3e8860f090a2adc40785e920fa212610692c7094e448240bd3e512d9203e2d48ab6901b392404187d10ef615d423e84850522297c83c8f8d132e449c4aa4809852202823d6c4830b5215da33ac085056624ec4cb82eb10421eac4f287ad09c219d44048cb70e4a003233ac821073a19d2393c7270019202e01f8693010613842a98a1b0be617ac236813909461652404ce4b12d91eb64e385431f5e26a23d5c71f1c951e66494909d078d1e5e4cc8e530746265a130c1c3022218049a7402d8cd609840e1898f0cfa00b44c3444f8f1a399c29a83eb0cb610aa223c44f088d1da604180668447060411141d78c12083401281d726951d6e26384bb0bd91d4e1488c6522ad1cfe45a898a8e7b40ec44646ffa52a337436bc05702624f021b2c13f06c91b160c2824b030d077630881dc8983361c35a86b11a2a130487846278c2224722ebc2811de23684603452191da34a223bc60d10fd114e1c28ae0889f3d8c59d4447903e3d8c5808f6c804718240e18b291f062a0c01180b501a6418c88144059e8608621e0c085226900be411802f1a3e2cea017c8231eca00ba180c2ed16e1076e27b820f1ddd06b60988012828b056448a406780ce0c02079c2071a8d02060c881a5147e351c35c8b2480cf020403380f30ce619fc40589cc810326bc4de853b00ce1d0c3cc808103b644d2040c145129626bc4de853b010226346b382d705c20bac4b18dc3126105164d789bd0102473c4c64067835a272c4e881450102263467c808100ce258c4d780f3131a0aec62a893085771b1486141ad828a113c4e8806712c626bc0d6853b0a8a26f44cf879f1a7e27320d6c145089e06b20a2c9d3028a02044e8898d05ce19ec4a5429589c215340bb414580ce258c4e888271fce275404089af0f3203cc4c68cab19621f0c62a8e3b137a267c29b89310cd613849dd85f311f2212c17b803f02d62de48a84067935e1e64040898d05c2019c4a587c3135e1e64040898d0a76151c2a289bd12622eac4cf4067810226344e8814512f22e64040898d028a25e417089d1135e03cc03c82950a7615144de899f17e20dbc03389cd144a2fe214ac081131a0b840d6ca0f135d007e424801e831f34947d5412b868e05a2079c08100f2165c0d680f3137a0aec09589d5211a0a5422783c1080a27343438c7f126229ac0c791711985101615d82950102263409589d501e6113c4638cf917510f0614a844f01e626f48d0899e852b274c040898d0256275415d859700f23dcc14a412b81e626f4040898d0256258c17083c112961e6c2028b8b133d101650d82bb10421b5a1e0c081131a04ac4b182e10576208450d80f3137a19ec4e9879519f22b7c71d89cb0a7e19bc4cf89cd09c20ec2095c2bb104203cc4de8fe70256274a1dfc20d0c0635aa15dc2bb139a03cc4de89af11f627421a5c0b30f5d0aee040898d035a0aec17082e712c612b44a542bb81e6359a095c44f18bd03ce24085b113aa04ac4e980f313a2113c3ca88c7142a0aec1e040f3825616c44ea9033010226342cb80f316b2258a181c76f0bae1dc2079c081131a16c44ea859700f20a5424081ad05121eb4181866b0b5e12040d680f30a5614841298405235608244e589cd01a219dc4cf84e107f6222a181c12b13a6113c3ca85b10eb5094e14490f104972c0c192412b890206b41258963025643444a5412b82560204129898c849704ac040898d0496252c129c1451ee625e2125c081131a04ac41385b113aa165c3d58b58825702044c685b113aa165c03c829513a202042d889d5090206b42cb80790496)) (q (ReplayFast.packedGroup 6 0x1a439489e50e3240c4339903b02861bf4452877f0392271a16fc01102ce0a4403387cf206a01a439489e52076431c0aa820f03ae3f3c7eb893b078e271a0e4c7050ef9030e008816701861ad416f83150626075c00880670f9e40d4034872913ca1c64818867303910e9e00880670f9e40d4034872913ca059c81d839912da063c008903500ce1f3c4b6806920761cbc0ae806d08c1075e00880670f9e40d4034872913ca1c64818867302ce1bf43bf82d703ae25b476f8bde862b004403387cf206a01a439489e502ce40ec1cc831f1baa05540a6818f12da0c5416b82e1132e20941eb4315802240d4034816720760e6418a418f8dfa063a18ac06d10290c2e00880670f9e185481a80690e52279438c90310ce61bf43bf93b685bf185400880670f9e40d4034872913ca1c6481886730dfa059c3bf828305120c2c16f93b68617004403387cf02ce0a243c8903500d240ec398877b1af2431429680c90a6e2caa16fc615002240d4034872900ce1f3c3988017039a233c38c89e5207629b4520887d1bc1030e00880670f9e40d4034816720760e6435580c3063a12c4788828312da20544aa82dd00d9030e23d80690022019c3e790350e52279438c903102ce41e47c68ba280d3030c00890350b6201a400880670f9e059c81a807f1d65075e17082dd132e2b144aa40c38022030c40c9034818700440b3903500ce1f3c85e896d070a265c170806913ba2044036d035142220848184069818601a400880670f9e059c81a877b0c061ac4357820d00da265c0eb90bd12da0b8416f84f714c2003425e8d3515e90b7e008816700da075c03387cf138e265c81a90bd12da0b846558b8e80db075c00880670f9e40d40b380c30c061abc358806900da31ac4b68ac512aa0e14229913d13ca0ae69be903083af00440b390350186180c358820d1435030e00880670f9e40d40618c5b114e004481a80670f9e030c62d86d12062059c15c814b0cd619fc0eb89a901760a3a15cc01100ce1f3c0618413132e33840e4c77b1c75052e1448395077e0a3a061c01100ce1f3c0b3903513ba030c1448395217a0a3c10685b11ad618244f28f871811030e00880670f9e052c4b681c90c5e40d43bd8813104a030a147ca1b1031098e50d8ae08393004403387cf0c5e059c81a877b070a030a0a5c01102ce01fc81a40c39fde265a034c01100ce1f3c0b390350ef6083c3088b2d0c4e38444b68385132e01a45e58a49018627746b484771199030e008801702ce083c3088e79150240d4708838500d22f2c03387cf0c4e126c7c68955132e12f41b38b2d12da1dfc62d88a11e7101a600880670f9e059c7088a81002e083c3088e79097a12fc31380692182316a034c4b5002240d40b3911902662ad46b4801d904217c2008c0830fa2004408d80c3052204741078611003a1adc6b58627108a120c2f48b23074d007604187d10022030c08e820f00d2159400e814a80d3020c3e8801102361c6c81882630aae030c148811d0f9601a416f81c90c221e14892800d14f63822034c11b022a01a414742638022020c3e880c3023a0a4408d811504c60ae4147c457193e15b414742b98022098c04187d102361c6c81880c3023a184414881150aae1e1416f81c9051e1ae434e856f20b2131c77990fb032228fa147c611232a3ca402e800d257238220e4c4f30aae0b7c04187d10022046c38d90310cf207243e591448393155c16f80830fa2004408d871b09ce40c200ec00f01061f44008811b0e361bf4061811d04c6012c88987cb1b3a08c400e873d03ba06bc0e488c08187020c3e880110aae11cc16f830b01860a3c15c90f2851f020c18585570fa2004423982df018627cc3bd855f080600744cc91351c763fbc14792c912de08cc04c430b8f9600441318017101d0b7e4ee87cb05bd0ae60418011090a13e42b782630f9626ec2a2853b135627245138a50851f020c3e891d1002212142af886f0f962022008c01101061f44148828f06462f2c1038e491ba6297a147c28f01061f4418a845f01061f44147830b0f96255c15c86270ac6003c3ae89df018633a215cc0830fa20a3c18583151aee141c14885d114ba4acc29c82b9001a057c0ae85de8a734acc52e8e4901061f2c4ab899905221dfc3ae853900ba04ec05080b902ba0034106832506ce2fe229cc0830f96255c10382330d62180c29c45d186161f2c3d6850781060c2c3e5828f0fa2141c8dc92c90ac60cf46e9880c8a0f020c14787d10676117a185c28f01061f4414885d1132e0c2c17582e705c224ec4aa896d0ac6141c72490488617020c2e8828f0fa20c2c22fc3431f1a0d1423e88b108bd174614780830fa20c5619e907908fa2a0422f430b851e020c3e88291062a0ae42b18e490a0e028409d8c51257a0c2c1c986b28a0f020c3e8828f0ac60ae48ba803501a224ec00689c72566150c283456395023a942418b22862b265c4aa8327051e020c3e882910ef622544b683150ac622c409f8c1101061f44752861122de2b942e885708ac7020c3e882910efe39245c480a0862b35dc4aa813b21c231445b9805d257a22c4185866b04561ac43048603230627946f09372851f020c3e882910f121dec37e828f08fa120c35386ab0d3a0c94191915f0bd2399c2ec83271f1a00341c989fd0ba215c409f83650ac6) (ReplayFast.packedGroup 6 0x3ffa08bc11712ba25849b98bfc822f44bc00280790106019c1708971131e262c13f8c60821b1c6441085b5102103d64108719215503c607387c48187208430187190da21abc0418b9309b23d2406191af001a0e6487740c390421c64409409f800a1f92036c821024d01a650d8cde802300441ca8289010601a4039806d05aa071412681cb063a0c9460a8131024101b60348077072a020c1298251217a16c4034808300ee0e54129824d17be0b5c17b913b27aa2b7c8ea40698512020c1ca809f00da01a40c687930106030c58380f119b9030e1ca891105ee149c85e82ef0512020c3628bbd00d206340c08203029e0d9406180d309f9035e3178ffe81873cdc06180d681e30e5448882f70a4e42f414480830d8a2ef4034818d030205542ee8e7f02663cdc061c51d0eb501b694a806d0765027e00883950512020c16a81c303764a5403f9017182a1b5c090403589b6119a008c03505120e5416a809f030e12c41268b350426016c02b822101e2088c58382cf05ae00440e1862d05ee405c31c828f001a1e3426384c5018503c614483950c5a4fe43c6860509c6003439290bd09721dc204fc289072a00d416a809f030a09341899294813f01fc1448395064a04c401a82cf05ae0b5400880832766070c17b81bb202e0a3c090800d098e131404f80c38a6a028201ac3950512020c01a824b063900d61448083072a00d40368251049a2f7c16b90bd002216c417b80a1a2762b7a045c60507c618f2036d2950426015c66e4035872a0a240418069041200d2034d0c700d900d6041803500d2034c3f440698512020c1ca86c517be00d41788dd91436337c85e807f0302080c303800d01ae147403490cb1f1a1d6c25192f10c7901a658380b3050900d650d8cdf217a080c1448083072a1b145ef8035018e03c407a8069001900d603f818104060a2404183950d8a2f7c16b80110c0e2b7c5ea86911bd24242008c3950512020c0088035217a022c03682091435022e144808b276600d450d90bc81170e5414480830dfe00d4041839500ee094c1268bdf05ae42f42d891d6806b00441ca8289006a022c0508501252902860418cdd00ae04c46a584b081171bf41ca828905aa06bc70087250e6634c44f2403580220e54144808300da061401a82d480db0c740d68324806b004486689e504a20034392803480d31d6c1b2818b00262c1a01ac28901060e543628bdf13de0b5c42c4011872a0a24041807500e600440ae815504a6034c85e846111920c7c111818d002e1b146a280350c563d1c87b8685095a07cc2149311089618fa01ac74f0eaa18e2008c39505120b5400890bd176a05640c2832480230a241ca82d5002206ec798401185120e5416a80110cba284a008c0750512005c0a28461072a0b3c16a80730e761d3c4118f1305ee074433a863f07be4312002c005207a020c89640058f0a1dfc0088067206a059c3e780690dfa40ec3948719073227948188673006a0a2428b801100ce1f3c81a816700d240ec3948399018601b44ee8005006a27943c380b901a6271c0458ca907f626a2045c01100ce1f3c81a816700d240ec3948399018601b44ee8c5b0c7a004403387cf206a059c034903b0e520e64061806d13ba316c01a863703aa07a45ef4035800a004403387cf206a01a4394816720760e64061806d13ba316c01a808b050631dc18e810d040e01741fe9200806b004403387cf12da001400b903500d21ca40b389e50e3240c4339877b047600d427b83ce806b00d4045c01100ce1f3c4aa903500d21ca44b689e50e320ae201ac0050022019c3e7816700d240d481d8399018601b44ee872913ca1c6481886730dfa1e147c683fd08f63a5475c40058022019c3e7903500d21ca40b3903b0732030c03689dd18b60a4408b8ea5063e00d4045896d000a35e427b881502c2332c05083d118a1022e14882d5059e077c0e88638800b004403387cf138e059c81a806920760e6408b8ea501161ca44f28719206219cc0a186fd114a1e143bf864b0c9217fc0d98004806b00440b3903500d240ec1cc81171d4a030c7e78fd7006a124a08bc01102ce0a4481a80692076055408b8011206a01a4397816700ce1f3c394903b0732030c03689dd18b6327c7a489e50e3240c4339863d02fe068c16a93a681871e34308860f022e1d4a036c6150022019c3e7903500d21ca44f28719206219cc0b3903b07321dec061869f1ad2072418e90c7064a012c119814d00ba063c250896d04761f1403685370be9075e1488b568187030c0e4831481870b7c06181d7002240d40348719142240c20ebc011206a01a40b3903b0732019c3e7823b12da0a24316815503ad0b7e30a801100ce1f3c81a80690e52279438c90310ce61bf43bf8b2e8393004403387cf206a01a439489e50e3240c481d81670506255482e84508187004481a816700d240ec1cc80c3052207246ce8b568393030c16f801102ce0a4403387cf206a01a439489e520760e640e4818f12da08ee17082dd132e0cec4aa41c981860b7c00881670522019c3e7903500d21ca44f2872f20760e9c0e48159022e043464f823b1e9212541e3830b14da0efc23143c7802240d403480670f9e1ca44f28533077f14dc06741c985be00440b3903500d240ec1cc8ea5011607246bc88f28393004403387cf206a))) (q (q (ReplayFast.packedGroup 6 0x976604899080a7014c12e45c785da18b20e9c67b03a50f2e21283ca8ac7077c2fb42c980ae158a162c2c50591000635e800088471ccc21143d1903e0f422cac0572611155e2ab85c68aeb155c2ca40138aae004a090c557024113f62ab84fc891b155c24644878aae121a033c57500cd15be2b780668ae315c4033411d823a019a089c11300cd11fe23f80668b1f163c03345658aca019a087c10f00cd045608a80668237046c03345678ace019a2c6c58d00cd16f62de80668b5b16b403345a98b52019a2d3c5a700cd162e2c580668b13162403345878b0e019a241c48300cd16e62dc806688eb11d40334485890a019a23ec47d00cd1a76724806689e713cc033409f8fbe027a33ac2fd110918b614090dc8bff1f7c62643cb8c1e2182030c3cb00c117de41090968bbf27e450e45dd80f247122ecc7db1185175e03c8c488ba300143dc4577905a3c022b9c79d226915b630a8cee88ab164422a45638466470a2afc079183d14e63da87a48a6b21ec7d3452780f2357a165c68f27f10b2616482ca8a3b02d448d45178d1a2372283c2e7240901f677d807c8a031d543ab44f982be3b42273c2f111ed138e4158f4c89a30bf442d44c38d22291225fc68b09a112e617c8a4289630e1c7e5447b85e2175a05dc30b017511ce343891288cf1a2c83644638d16291a0f5c60303d511861778b8c88bf182c88144578f6a30ea229c8230d8d114614490f0885301cc7ee440385da21ca1e8c35121910f1e02590da877f1a0c87643b38c0e1a921d3c54d1b2d0066415801887371e3c5824365903a3d0218ac7211bf90c4e3048b2886171a2c62042df85de364a169c8231eb10b06348906e85730be43df428f8d0a2462142c69327750996303909084a7016c132424f8c123da2126c79f1ee906b617b81ac84970bf45f4423b8e3e401a109c81d1ca907a6306901a83bf206c7f341d5961e3d7a0ccc6010331072e1ef8d80838b0fec76d415793fa250c1748929132a055c075802d1866262c0acc9950ce6467c4c4415782ae102c0168c330ce601e4638899282af00b461989930ce601e4638802d1866021451889fd12860ba4494818f1316264c0168c3302ae0564964418f923e13dc50b41598a2235220abc39b02b20622016c94305d224a44fe82d7020a00b44c34105807e154c08281c4805b0b5c4fe894305d224a401692c9035a262c0e181cb018e3cf40af8157215a0d9c3c881d5132a397c344818f145d07560428dbc83970b5c4fe894305d224a40d6898b010a072c0e8ce43030d072e6de8994805b06b44c581c3010a00b487e81c51626261a0e2c1c3007e07120d6c0cb123e13dc0d64083807e1a2c041417fa0ae2ccc0bf41c98ae6019a0e2c1110d1642b404192ef1a0d06b60e190ad05a61e3c05a84252206176429a41a38aee019a0c7cad1271a019a091c693277600fc08284e114d6209c00684c509861db4715936b0bd61b4c5d9410d9a2e0432041c1c302223ed41148f251ac5003e00789fd12860614749808300ce286c85e8122825f36f44a2412392822b344a3400f801e02de026818512860bac49189fd05ae020c036903b12a60e74063816b21260b3c14480b5024604bc5698100801f1bf44fe894305d6248c02680eb1292001403c92c90ffe1ff465a8d3d06ce165c4a08067250221b438d84831f9a003c05b8c9f14b9062e34986911f9903ae065891f09ee430c50b8481037e03ac0bf824f04ae1e3c05a83e70d6d01364a182eb124601e44fe82d7009a062c48f84f72186165c2d88481259237ac7918e1c831701344a48c3312863a4c175892313fa062c6f58f3f031a04b64718944809b25440c28c330106013409692c8831725244a18185186627f40338d3d12ae004463482eb124634f44ab8951166e25140c5818d8d264eec410880a83173a4c9ca412d92a64024000404d92a2250c1758923186627f416b80831bd63c2c4a4804d166e2512026c949009a00fc53584e10aa63bb423685a9097a13149b58dd30ae617b4096805d128e0ffc29d93c6830f1a240e191891e5a2c241f5878f1e8906164aa82e7132d05fe06582f705a1059e302860701a1056606580ea829f25f469f897a829b07cc17f8040824f066c95b410d8f863024173894c81eb2fec32f40c399062594604896680db1c6441080c300da204a061c821116d01b603f810d01ea2084036871914ce045c4c8810d0e32208468d80f500da299c08b896713ca030c50d800d02a2320c46c85231d39030e0868719104203d40368a67022e259c170897d0106019c68d89c109da09fc061912f00f2049c2fb82c0824f043438c88211a362794061912f000a457c35c8adf0fc2236474e8579029d045e041860919ca057c50d8afb049e3ce49a583e71cf1043638c80c300da208407a810d187222dc08b84e1024e19ac337877513ba25ec4b2898f04b60b847094127818601b441080f5021a30e445b912f024e25647f78970824f1c64036882101ea22dc68d814d024e25820a6c719018601b441080f506ce043461c88b7022e346c0a6414f89c220842a985f50bd605c450d8d85033d05362708641029a053c4c781450f31055634993b8829f09fc270864105c23c8477a814512750536270896d1e4242740a2c693007e154c77641179a36045a093c9c716da262a08bc11726e6) (ReplayFast.packedGroup 6 0x1a442d7848124fe2bec134882b1a061e723d2c9fd05ae136c26a800d151209a48dc8afb0f3b07dc0f7869121c249fc4158ee48f33154c01f90eb08d6119409e8691002a2eba1bdc03f0aa60b5c4fe8175172a056c7d6844112ce105c20d852b0432003457d8a8904d20dec8dc81f7033a113493f882b0be51e267fb89fd0c9a40142a085e111dd1e1e41482751eba1ba45878ab11a45130e08a806681fb00fc1fd80fd09851e0e89a8a09168a1e0c49a478585d224ba3c1c2e9146224e23bfc2e9142919862c486608efb1534298477b83520bbc8f045318d22195c27b853102ce30fc068475d8436428a3abc11d0ae108263c884f704120eca3aac821147a3e8c10d90e880af016c02b857487df005c305842509ee0fba1f4c53307d210aa3a9c5870b16017239ac46b098a3bb2398c16d1c851ca626c84c70ed913ae41684ea8e47048404847218b0e162c696882d1ae61ddc2f491cc8e3347a4983470d905a046c2d6816d0ae213cc71c470589b216a42f846ff823616b418f87910ae1099e2c48b24844308841338d148daf2e6c00646cf89c232ca363c36715591b1642084df1b610f9e1f38e908ca7194c7a546a58b121fc2334c1a9055d16f6148800d177e4cfc2de40fd82de03f2330c69d0add05360e18ece80e309d40a680708cbf19840d78c9683971a143008723038209ac3338771039618da190c68f0eee45b43b7825704a20c8418e81150f1e2f14165465d84e21b9a32bc6071a55194e30086851bc916362c7858c880b13dc717852f1a661012018c6010d06241473e841f006116f608e83248b1b163402e42239e06461411145b9868e2b5c0598cd08ab312b457e8689038635740698e67177e117c068453d8b7a16e400645358fe61fc42c68ab08a4b15bc93b80668a3f183492944f5995626ca1cbc9950ab2264a1b4c82119f50c2e10d87330a4a2e5a162c81d197d0a4e3069190822f003c162894305261cd4399800d0616197408b89fd05d6194c4914117822e003c1858419128a10944a4853f02961e0a185c085058a003c08b860b061619940e189fd0296254c1498a11129a1cd471d87c30cfe14dc4a281c509ea44ea185c00f05261cd4399800d058a250c335868b0cae251418586530a7a248a185c00f02961a1416291108527003c08b860b058a0a4c334865f2182070c3358d17254d0a4e0a58953001e045c20c8425128a2524149881d1d2636f2149c117001e10644a284251292052c4a982930d0a345c6de4293801e0e5c08b83e90c162c2414987928297052c0074117801e045c4a9814b80fe2504410806d058a250c2b187ab12aa27f449f8fa506d2052c4a6812925b9052e03c8b6b0475045e3a1830b129a147c0a589450cfe3a4c71d81172269052e4aa800f0d0a1da405d814b0a6a098e12782628a3f0c2c4a6800f103a147c05d8cbe8a3f1b3c4a3430ba732284408bc00f058a250c16b89fd05d602d46b18923061606b47f640b78e52207428f811716a1003e352806d12a602dc4a68a11001e1a94162910b13f9003e16289430d4a01b44a980b7129a345c4aa86c90d8a0b5c4fe800f1e463f12362c0b7129a1a9403686aa8d4b253c05b894d0cde345c3528e3a8d5728444a946a5929e02dc4a6866f058a27f4026881d03be1aac4a940b7816e1a9436286c7128d10362fe870d08191b1e162895518d23a1c3b446c590420b143718c99182e3d2c6a18593045608bc3478abb059618fc30284008d6719dc2f246a580fe02da0a5c6a512a902de4a782c512a61acc74980b7009a285205bc6b31d260b144a9894f1dce1b144a086b31d260b144a9894f029602dc50a46c58d6625541628769242e1ade74389468d67254c504894f103a1aae1628943010a251c7738a1505d6248c45186a7a33e252228ac6910c7d0d663488636858b229c1ac86a70a2a16c44a482c514120f02353c35918d61454646895520121da44a887d915421a962be89468a2b0b4c1acc82506b21454326831908a6251433e8677129a253c38f91628c9b2ab47fb451586b220943268b170a2919364a9876914124e6c8fa83f312a22554887894686b30e341c78fdf06b23fdc18c864d12a628249cd867f0e662f3c4a2464d8cd63f7c412872509b209d43ba4359871a286c7ef882502ea0d6426c85f106121d821accfdf071a286c1ac894502ea20944a9867f0a2a153c22488108a2b252420ad19f128d0d6626a85531fd50b36412838d04d20902162c8250a86248c0ba8c2500d1090616b8dbf1fed055e59d80d301a214b4210800c82030bfc1ee813b0201048e57d8db281cb1a1c14082d1059a419c162815b214e0034155839123160394374917281cb0bbc72f82612316411402e86f906b205a205ec54d0902003420d80e4805b01e44a1802d13fa0ba44c88929017a262c07582bb019617dc4c985970b62169c7b387d913320d9c8db40bd93fa00b44c8894305d224a40ab862d00f20b5c28680bd130e1a4c01f85410aa6138477684c5082a37d4091936b031a2664120850d03121452120c92909c2154c01f869308da14342cc818902b201741e083ff0cde263a0acc1710b1617b205ec02d132219dc0ac40038c9a09040da8003017918b6205818f0a823ddc4c54159810a2c4a0abc94305d224a44fe802d02ae05644c585f789020aea0acc1591321)) (q (ReplayFast.packedGroup 6 0x45c15a83cd1f9a110401f81750aa639ac7d6913902ba018402583172225018634585ef0bda018426d83170df50f3615a806313fa0f340ba855307a720ac1ad86f509421e721e6c88313f90d5608a8bcb02821a74055848500cd0ad6a1a907b01bb33048304063803a0b7408b895700c603743688e6f286a3fdc2099061056a154c1aa42b593fa3fdc0b782d7056a071601f8d9508f236bc8de841903890ad61aa943481bb0b5c4fe801d1fee0b7408b80631cda1b8c13a85ab12aa3a4c08b89570d724c5a031d061003a0b7408b89571fee018c4fe82d701ba1b4436d84130db250d40b78005198241ec01f8691020e252429d83cd06ce0ad41ba8029128241e443b843100190f3608b8a7912ad03761e683d320f61a4406e43d3803a0b7408b895705ae27f47fb836706ea250421d86f302de0cfc1e9443b998250d206ec01d05ba045c4ab837512823fdc03189fd05ae10ec01f82750de612fc06e816f067e21da21dc9fd1fee0b0401f855322fe0fcc37b43cd803a0b7408b88c512ae01e421d8f052869041e2a8803f07760f34083800d039a04ec43b443b822e255c3718ff28863162c37f43cd81920eee2a88478876b00fc3488bd680c7007403182dd022d0d6e137823324d1018e16b89fd1fee05d4031943520c20d6c462841306aa0dee01f869109aa154c6ca8e171bad0d6e83089fd07e63fdc8dc8063286a01e434b92a51f7e0d6c02e92f109a643ac1aa435b9fee27f41608355998241ea1a9d00f0d39067e34284270189018e34789fd04ea0b5c2bb8ff6803b27f416b8ff7003a018c4b582750d1e067c4b7882315ee0d4c37186e527be0e342bb800c86a7208c13a8f9d1ae61c9a184c60116ed067e0cf896d003a018c4b589fd04ea24fc7fb82d70a0e20b42d584eb06ce41e41d186fd1e5e1ae41da419f8ff6018c4b589fd04ea24fc7fb82d70a0e05d40c185aa80c7018c0cf907a859b017408a857084831a142a7835b1e5a06f427b87c8833f19fc49f879b033e44d210bc7530d3a07de24181f58b5215ba0cfc0631bf241ea03dc54f0ebd0076031907b127e1e6c00e943500f646e46fc8a8e80f727f400e943500c641ec45390610a8a01ea00ec01d00bf3fdc4fe82d71b3100ee23e856e803b018c83d92590cfa24fc3cd8ff713fa0c9c01d805f12d6141c0ba801d2372060c002896d1b7605d449f879b03ea165c9c58216830720b4558835506822c3c80c84df2422067c6ee85ca803b3fdc4fe8175059a286c54484d90612007202fc03b00c61d0c34a907b24b219f449f879b13fa017c55883530682406445389592372060c0fb8b13286d07de4fe882b1fee05d4031854f0f3a417c2f784d3001a165c134824103eb0d9c58e405f864e07d492c403b8076017ca1a806320f637e403dc07b12cd060e3ee87d71aa501ee49f879b1461017e92c8ff713fa017c03d878680bf27f413a806320f619f449f879b1fee01e416b80050a0e05d44168d7506ce2a248dc837b226a200429b927a80773fdc4fe817524b227f416b803b04d207040f88191119e416c0c181f70c9a090402f943483ef01cc03b932e80bf27f4031907b0cfa20ac1dd896d1e361b2437e861f0e8e10ec2b9403b864e496449f879b13fa00ec415882d000a25b46c494348077017c01d806320f6496433e89fd05ae07dc32682751aea0d9c00685b702be46e46fc837b0be2132c83083f508850dee03c84e3009625b47a9876e820309d46d8854f09be14bc2f7810115622f020fbc0631fee27f40fb85371402031482f90e483ef018c83d837b24b1017e193925900c627f416b8a3700c2017c13a83cd286a07d480c81f700c641ec1bdc67d16b624fa0fbc537140212042f741f5927e1e6c0028d8912d907861aa8852839b24345ce40639fee00fc4fe82d702ea154c3c481e1020e0dec26d87bb00c625bc412824107ae09bc09d907906c5018e0f084d50f120dec01f89fd0aa62e540ba82d70ff6073403184410192259c006826903ed018e3fd81cd0f1227f416b837b03c2136c3dd8553007e05d40838b9500c610c497f8691038a07d40ce91bc886300fc2a98b9502ea041c34590a70cc9018e01f855305ae27f40ba8fad286e1e24a1a81e1089a07d4830919f21be19cc0ce89670832018a0e6c9fd05ae1e241bd81e109b61eec26a803f0aa62e540ba8799001a032423487a508620732234c03f13fa154c5ca81e109aa0b5c0ba878906f6136c3dd8799001a0324366868b037a11a403183fb20c20a2c9f846cd807e27f42a98b9503c2135416b81750f120dec26d87bb0f320034064943512ce19cc36690608f3300fc03981c103723eb497f87ad043107867fb878906f600fc4fe8553172a05d416b87ab237207843cc807304d207040dc8fad07b6259c10c882b24fe1eb620b81c48f3300fc2a98b9502ea1e640ae84811f591e662a9803f02ea041c3cc90eb027a1e9448681cc8f4b154c0ba803f088206f420c80631f5907862a9803f02ea041c5ca87a512ce1a2c220822908da3eb43ce81e1027a128c2ba87528f573fdc4fe82cd14363faa3d2c553007e05d408381f704de1e7493f869122fe11ac0fa846d00ba06741ef80aa8f3b20ac6a385f483ef07dc1ed8691105649fa1bdc55305ae00fc4fe8175020e2e540ad8fad0882259c1bd87a5153611ac23287992372) (ReplayFast.packedGroup 6 0x1d5ea0880851fdd15ae2c487b508fa1214839805d0eae04545e5434b840a269c4db854506961ea42b592088f53269c8b289b6869726dc4d38205069632c414482eb05ce24e44a9834708f616443d447b5950219821a5c9b70f7a269a083c6030db203f42c487cf020e11f48394205810a08144f689a513d24604547420586961ed43df87cb04091f3e2c487f68f9701e41a587b50f961efa0a6c6010d0a4e045a6825702991f2e6518701198236923dfc9a7136e26542c789f100f21f6c3ff88e50f7b2b9c65847b993763df44d547b58ed6039c5ea9411010a38ec3da8f7d130e3fbc173895d109625123dac0851c7626247f782e712be212c4a3456f8b4e162422ec4f30add0d2e22e834b134a33044da434b88ba0d2c10244d18fee351c2c9807c86971ed422e84d10fa61c041a5866b279e19fc8078601130e13dc67f8bf512b91ed6a08834b8696117404287ad19821e6c4a247ad810a251c3cdc60f1c750d2e22e879b154e0d2c1a380850f5a261c7f7921512b91eb66608347010a26247f7921512bd1e6ea08845d09a202143cd8cc1130e3fbc4ae831910960b423d5c28d0b711e6e04289891fde257c18c82eb109624b222ec085134e26dc2a2879b136e269c2a2940708ba2a9a3cdc9530c1e1f0a268c4d1010a039c3cd92c90f851e6e26887930f361e9433f89a5113226723d2c953138a26dc3cec60f19551e6e3c993cf0cd6039c2688799010a0d4c32685b6863f193434e82890b122a9c56487ed022a0c7c59185a9266a0722268c799154e039c22ec3c106970d1c33593cf08ba13440d48199069638d230fc61f04cd1e66a08879381ce0f023c4c2f10f0f32540598e348eaf1a743ab47659476033c77b474792ae38b4744472793221c2650a899486d733544b9410b8fba042c1b5470792f6249c337844112f91bfe7428a730f25147e296852f084a147c10c43d387a6046c38d46fb928625244a0859921091bde2768fc08c8f26ac32389de8de301e44a485991d411b364a2854912451a5601682eb17b9020e17b8082861b4b24186464d8c0233fa30fc115159118762b28ad12111183e173802c8b971bf42af45c9994a459c46a86790ec916de00e87c28b57119c4fc458f93e20db44c04573925e2b4449e45659e1a27c2284c981127225ac76a89c4899719bc4ef420380ce38dc2b8407d8406306c03e801283df132c0f7898a8a0f3a6c72787fc89a7264c4c58899132912362e4897688ff126c2464121802e38d40908073166a01f20fac47f03e9132e3ea85990bad07be4e1896103de271224cc52f1ed614b20f7c36f1e09066e140819b03dd0b4649582eb130d07be0dd891105a207bc0ad824907490a5e3cd80790f16187414b8e3a88f3302c28444698fe21fd4119856f0ae229bc43c444d890615ba221c499091910ee347942683e307bc0f88693008110c623e86b487a704541de8e0502390f361ba8b7a877b121430786ae8777183465e41018d1209d40ba8d99105a2ab442b85771c86399c2d981008307060c55643238f1e183c08e8322867b154401f8f3307750c5e415816f2032396426d8ab085bb081c92b85e90aca4482160c6011959085e1c28ee083c3153c05541dd8c020d4c2b791e90c6d06f60ce81bd03e107360ce81bd03b907162a7848109ee01ec3e4418b8c0605d407e85e903160cf418b418b82ea1d4c083847d20f20d5402e4107a58e327c006869d0b5a15ba07ec4830b2a327c10b40dd8e121c1a02fc0fd0d5d007602f943520c2007416e806112aa041c7fb89fd05ae037483d8441129214ec585925900c705d42a981c480c3018c19380611fee27f40b7c82b24d21fe41378d46820f018c193801d05ba045c0308ff713fa0b5c02f94351412041c92c8fcd20c23af4660919f0a6e41eca1b8175105639ac6ca87f9027a0732083c10702de231475489fc82df05bc0c5805d003a0b7408b895700be50d4504894f00c23fdc4fe800101ba25541e0907b0a6e288c09e914a8317007416e805f14123fdc06e83c120f614dc01f869122fd041e02f943520c2330483d8691020d05be7fb89fd058241ec06ec05f01ba50d202fc063064e017a0a0c6af267603f623e805c815712041de4063803a0b740308ff713fa0b5c042906100c650d40c58955198241ec0559135233e14dca1b81751cd636540e6813d00b2452a055cff7007e007416e811712ae01844fe82d70cd61ef4504939b079a110430082c11b5e07840b78949099a0fec07e80ab017242bc014858f02810f36a1a801d05ba3fdc4fe867f14124e6c83d86010582214a0c5c01d05ba41841e6866b0d4e0f348308ff7003a0b743ef811700c650d4660907b0882062a1e6c7df00c6041e7fb89fd02ea007416e943520c20b5c660907b0aa6041c4a4919f141207149cd410782ea154c6ca8e6b022e11040e6810706f63f32087c37b020d018e7fb89fd05ae09d42d59061010a007416e81171fee27f43c4864d105a05d483d81830a8a00144aa8e870fca15e438285e9214244d400e82dd13fa1e2483d882d00c219ac33b867d1f3a253c92c8e430c021de4165810f0b5a47a40e440619fee00744fe82d70d72018c68b806104ea33b416e811712ae255498b85aa8627031441f852e856b16bc21383130a5a06f427b415d82ea0f4c378406180c600744fe82d705ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c3e5812124ca29e2090c121196a25da090cda5196a44a44c040b1806a081405889b1137e45044eb860913ae263c37e8f7927ce2592058c0b102422652058c0b113f2423c8cf858481631bf401a82050c1202c44e28a1105c23de44b040b1840a02140588def0cf214ec04087c2816308149e9919f14220bac170892d0106257a01cc34b016200e4167803901620aa40e340f388fa12a201cc039006a06943ea828300f21ffc1b3836f199a29dc6a387be8163071c4d880b1135a00e414680348073071c01c80f305520b3e2e489be855319e48cf8a1105ce2522079c9b101630b3c4a34039838e1c0c01a81a500721f5405889bf13ae166430480f30fd62c741b3836f0f7e2592058c1c70e0600d40d287d5050602c459280f31a8e182466689c106ce0d22058ca39068e0a0c50882d705d60b8415580b1124a15cc1b385b8851b34f40d2c3470b12099c0d28c4b0d3e045478141c7938a26dc10285c105e227e20d2c347050616241338c4b0dc204542b591851baa16a40064035840a00d40e381a483d313cc51341c7838e0c341548998838f02140f481c713b626c44a6860f1d7e2854499844113ad071e0e38def273627e433c8441176d071e04281c7051a01e460282cf8c1e2842146c6fd078a07ee20f9359090245620f4c07909a215340fd866b13f219e43af841f22b207a44c08d8b0b2e034495f41fb8fb607ec7278993132a01e42af8f0505020d9c1468a1105ae0b3c86880d3017907ee3ed839703f61c0403c8cb50abe3c141b3828d22f50e5e03c8981072e32d21f5c84b12710e5e1e2898100f21f6c283859722b10c963118da4834b00d41028325079201e40d284d30f4906964fd81a500f20e5c1fc4325879201e401a832507d627e48ef43eb93f2069404283eb078a1f6c50f8cb51d2e491c4bb43eb878a3692192c079006a081419283eb09a719e4268c98f1ca242a21f5c1fb072f1c040428e3b23be0bac3ed855f196a020c4934325840a26dc4e282f1995602064ca82d715ce0bac0828938806b021404089f113be19e401a92c91c7500d60408999006a0aa604282a905d60b8449e884b12dd0aa64f8891713bd02061028035010203b403c854d05523b5c178898f173e275a178c7d3078a33c494e83670b2e284416b869516fe0072154c9f9010a071e3cd895281db107c2a6915903d21a2c2d984810ebe362c9ac8291222e0344128888d0649020610280350a9a0214141834701da27e404086b9072e2c941338aed09a217340e38fef2599071e27b83ea8103081401a80ed078a27e404081c703f726d404283c11c7623a465341c780f23c143e983671f3604ac0fd869b25f103b61a3828305e2355426987af05521e1c076913716f2395c0e384f689a70bc46aa823100ba136c252868b149511be2fd8a3e81030d1c1418205006a1534042899501021ae4592826715da0bc42e684d113f213dc7f7896b07d733fc29683eb0c2502064ed89e90bf6265401a8205010a02044fc8737078a278c7f7896b02560e441c9869918261204006846f08161354264412b85061eaa040c347040a00d42a6841f05e20204335812b088207a46c58c911c690bc61a38283164a099c57685cd09a213dc513408193d21f4c01a82051aaa02044ed89e90bf640ba040c34705061ebc154878701da0bc457585970bad00d601a808087f30fe44c589c5229e27021fcc9f907f102060428081138a26fc4a486790f35020604084d3136217263ce894c89a719e41fcd19f0f5902064db879d12a500d601a8081164a351c4fc834705060c6416b92a8834b17044db4081868e0a0c6aa808113da27c44ef843703221ebc15482fd0f0d020601a89f923be27e46888347050606941fc89bf06320b5c04082a887f30f144fc83f906ce3e6c0fd919f136a26c43e98a7c87f327e48cf9236834b355435c89f9068e0a0c04289db13c63fbc4b5890303221ebc3c482a8806b081401a8b2504ce351c1e481a509a50d262cc8b1c834b0d1c141868b034a04ac154834913fe0bf489d8a0e879326ec4f889df225227221a5c995131e04860c4939880fb0d1c1418d470b12414403e8121015a1e1a01ac205068e0214345812b0b921a2c14182fd1bc600fc1548781044608c4056873908320fe401a4349810a37bca0440f385060d1c59280f309810c762c484f30ade1f5c2d38571089a12141a482070236003408e8291063a095c9454205840a2eb2160c5890ade11f49014205840a26244c38cc1132908161a582c106da08144ba8cc112e50c3e279856f090a0f22102c7bd040a1d5c30186d905820d9c1a5830f051233fc0ed84f70412003470887d122650c3e1b7830e8f7b08143ab86030db20d2c07387bc8faf351c2d384f30ade15c423e811500b91f46396872b17d600323dfc289068e16e46d08c4a85b316b400642c1869601e41028757058232d43ff87d5020e0b623dec085151e0f043e1866b05ce218c4a242c18c061b6437e87030d5e47a43de82c127b91ef616089b280bf180c36c83bd00be1a74089c1130ae11d5e1a582050eae1efc3de47cb8fae0b623dfd411010a1dac6608fef17aa1ea6075895c8af716943d4802a87ef13a41fb857a8f7b08141a587570f6b504474c47a99d360b623abc75712be1ea43b580eb17a91ea64cd808501ce2a3a02fca3900bd) (ReplayFast.packedGroup 6 0x2e40d7828d13561a1c20f8aeb0b660b92146c545189d091e41382470dc61a04133c60113ee1de2123c67b003a091c126896512be24fc57c895c848f00743ed80851c761f0c33585371f4a007456182b70abe1e3454541fba2b2091c0fd42619a861d22030d0011299017e003882700c21b4c33d805f1ee6180c55287f11a86351c2c48225047308bc77486b51afa121a02fc00700c219ec00e86d3104e017c102c0850f8638ec29b913b01ce19ac270803f0e6a1db2030c00703e6018473b41f38cf60072030c00700c23dcc3ed86e3104e07cc2e5819283e702140f5c0e70f85063e51989568303272427d89e680c3021403089991376272441a896e80c300e400e805f00f2511c0308cab06b901860428061288d05364da85fb1361017e02f80070072007404287c30d0e138441385372276053401f85411c8611b420c876d0dd2101a0bfc8270b121fd43f88b0f026e1c142f885ad0a25054e7b98006829b1a1c2708537227600fc2a0816b08da10645d785f4823f046c2d6857080c338ec65588fd00c1017e04280e70b6e00e633d8006806b0b844b7403385c2257433e8964800f017c0198039006a08143488007016a1b64301830f1cca1df408f91f3082e106c6a18486816b024c042814d00ee054c04981810169024e2a682d70d2a032c48f803f031e0aec0818b79082e024c0bf418190b201da05ac3c500f2264465a897c80ef27c44ca858f0169017e0c0801d0066081401a803900be01dc30186d90a9a02143488657023e399452686371a861fbc15383fb26e204dc0cb81f32499065e01f82388303081401a803300be1a440f540778c061b642a68e7d0d06107c2ae872b1cca1d7c16783ff090e47ca02fc0330ac200e401a8205010a017c03b801d028e02d63ed884c80ef081401a803900be00cc3ed8561010a092c84e884d028d017e2a68e7d0d06107c30086650caa43fc27b819700ea2de406a86ef1592351c0b8875a806700d410280b5006a00e4102805f051201dc01981b70d2a06044dd89f113ce486449e4181830202140f9ca1503df26cc738894e830327a40c089e2836f0a2482b83910bed06060428d490b2e0aec1be87c281db13cc2d38cff02ce14ba03bc683083e308478a405f840a00e42a6803500ee03b402f801c81db01dc04280ed028d054e50a89e681e728544c840ed81e601dc1e28085142a278497c80ec823f1fdc8ae863881e701dc1e289e9209e03b63e98a7880ef0814076803880bf0a0c1a38691049606a433480b315ae3c0c8c2880315ca21f4793800d03e6056c299844b04ca38d431f4039840a00d401c811f00ee03cc02f8079000e4b243078e6f180903ce03c80f3000e4b2430783c51809001e3488d290352485409d922f1592001a08fc077007200d410280f30066041e3078949128e28248cf40f385ae1a0c130407780ee39da02fc15300bd02d630186d90d2235b469c407780f200d4102808500ee03cc05a8107023e0c440a9c6030db21a0c2668e6507fe0fec8f9931f090d047e4c489ad115225d2083c9950b1e159205ac0f3006a01dc01c8205010a281c083831100bf162436c805f0f9e180c34184cd1cca4dc41fd91f3026e02d4529869d0ace111461041078db202143488657142a1a744d9811114a503ce03b8085036e281c04dc3111d0501de03c8077064a2f3403b8079064a047c04d848d1385026e03b807919560c9203bc039006a0814079811f00ee32ac4e18701010a1f5453c836706221934509917109fa106404d4077840a00d401c80f3023e021403b831081e726d44db89ad1d06226403bc31f02a500e601a820500720074125909c80bf136c1ff80f2807339dc08387cb0742158401a80390c061b6410280850abe149c37e85970d5e1ac402f861d0d0639946ab848f193601dc243405f8c061b6435886af0b121f3c23e8483044a017402f8359026e04c4945818102c23994249845908b60562083c039010a06dc083814793ce04ae50a89f0820f00e40db8085020e15a44ca4107807200d408381b700f202140958311028d06de01a86d9040a1a0c26683ff1a71051e82785648257041c3ea89ad12be16645aa403997c600e473b87db0abe158403c812b023e1c048f2412b936a3c144db40399cee00e403c83c500c2021450a8a0680c3278497c8cf0807301e40f780390fa647da01cc205006a1a0c3008039140e01840958bf5028d054e3e7931b099904ae5fa895e80c3188c3808e6d13864f944b440398b120a0c1a381530c3e099c56b8633230a1bb45728803002e12240e44035840a00d401c81c7051a01844c4899902560f042a380eb125104ae01682d7213a2a7c2208a391ca60b9c1604061851a0a8c1028039006a0bac03082f1025603ac49e412b836e02c403c8703025632d40d2c0eb124d04ae0d287d502550bc607586948257373c09540b181d624d2030c28d05c200d401c82d7054608144b78061213a02c42208a3912ce0b0438182e78faa157c141834721ce2c92167c4f30b4e14b20dbc2cf036e1cb424041b7859e06dc57542cf8c12107c6118e8109ee120451342a3807226541468ae705ce0bac1f58952851b081401a80390632071e2a6866b13f2107c30482b514320a8a0d2c7d70dc20c7201cc03907910486304868b0386103a058ca9f213900e601c80790162)) (q (ReplayFast.packedGroup 6 0x334c733839f15d613e204ac1cf00a2001c5c180950a7602dc07c81170c1e02140c483291942140c2b1911a839f001c5c18051058a299c08b860f103a02140e785b11a36334c7338aeb03a750443e241cf800e025405b8b8300a2158c08b860f010a073c4c789950cf21f120e7c1170c1e073c65589be839f045c3b48fa5055213a43ed912b13d102560038b8300a2045c3078563012906ce40d8528817318ac53040b18b6a286c10d90d080a302e40588051021714dc003881d2146228c3ae82db073a2f5426a8ba680a302c405c8537000e039c89d81b302ee19ec109862b0c62014440e803f08f6016c25084a503a6042c39a40b1800e02c40d9c81d204902c60038631036602e429b8007103a19ec02885b12146346c16d8add03a612640588233046220141cf8a991cc644dc27c41b38172001c14581890cf618c417080950a7626fc50889c4812b26c450889b6811734a40d4808b0129064e17781a9096e2f6c8f0415385020bbc1f240b9800e18c405c410b88ca16d453a8fa08173001c33d80b90216054c4d8417784260b14399821a8217042c0a9c76b0b5629fa085d399136d02e604293ff0cf602143e1939915cd02c6028881d0ed20d1c14187f51a8e089c8288f9b1e060e640098722812f09744c74093850e02b415640278526009a02fc6d90fe22a9409f86030d621abc1128a6f00b900e61a387f2803f13cc2344007800e007c01c80930172151404b85470a76017c33d86d3104e0214085860f1c76081405880eb0cde24ca085c0610582252205cc0070072017c33d80970216001c01c80970171043674b897d129e1c5453c823d1d9902e602f867b010a043204bc007003e397c01c409380be19ec04289470c1e26c472f8efd1365017e369882700bd00e600f8007104e024c4dd80970dc600e429d85450a8e02e44e489ab039e24f201cc0931376001c41380970dc63dcc4c28999003e021401c92c9019a255c194815313ce328405191a70d1e195c51991d90cee064417b89ab0c7e13840c983fb0aa600fc52c873482a7024c00380971ee626144cc80390e8d025e04989bb000e025c4f381530a7627247b9867b259206ca0a9c09313be025c4f380070cf64b2406740978126007c04b8006817314ec2a289c90f3e26aa049c01f000e209c05c86e302a6024c4c48177031215142a389871252073e270868d0326032c3bb901516f23ab20bbc093000e02e47b988270dc6054c4c8867b128600b48d38677130e2aec138826b09c2064c6a387410ff2131c6e08d1c8127001c41380b90dc61a9400f81531ee601e404281cf0072024c2a28547053e0a8c1608cb5063605dc49382850901024e04282b714fe1f0c3078c33012619dc4a2417792fa19dc4b984e10326153415d901502ed073e00380b902a63dcc0e741538d02209c37182668173007c00380b902a626244c9898f132219bc33d8943005a469c60985470c5a24a20fec66f0e16033c16b88bc82a7054c0fe80b9003e001c0428039039e0b9c9ec810d0a76151c186866f137e0c14499430d938224d4182c2850bed0b9e15b8a7f0a8a0b0671d860f0126251215bc079054717642cc89c312ee49844e042618a76091e4df866f138102a6274857f015108e60738c29136507f600388270b120a8c003867b017202140fe898f132200b40c48bec83fb054c003867b017202140e7810d2276039c29d8541137e270c4e081f3881619bc609410d8f86043461941cf80f205fe44f8da48217263c4c8802d019d02e600f8007017200e43cf8085035a1a54063cbd50f8502e6003801f01723dcc3ed8039018e26244c9898f128625c427485fb04fa372a063c0b91ee6021406387db0216183c37d410b89d21f6c03c8cab1c9a10fc3c540c792ea2cf44d640b9904e162415181c30d12162441387f102fe13843a88763004e199c052c60b0a3101ae16b8695215a031c0e84029804e070c72182d51e7a02e489d802880bf1fc40358588803f001c02f801f0cf6007405282b700d6042c4f38f73036501ae33d86d3104e3dcc3018aa50fe201ac6a182391a8d063e35a8487045e35f2085c00700be007c33d86d3104e042c4c4898f12b6250c5a7898709c21a4c5b490bb1a8e1204706410b800e017c052801f0cf61b4c4138f730ac2007404294471c7632c462a8061048e3b3412d8abb26e6268a052c007003e023636987170c121ac4035c82700d6073c465401f80be143403c8007010a054c2b087db031e0adc0528999137625bc4f6898513ce0b8413f8ae9120e06c40d986150cf6255c1948a3302161e9c6508305011a07f400f884e836726ec0038827010a277c14680cf135614dc2a384e10d2624f42a0803f082e19d42368407175e0982052c18f02a615840d98007014a07cc371818f02a61f6c2b08827246e32c4633829f8dfa064c6d640a5831e054c2b080a5036725a46628966814b063c003805f056e054c3ed856100f200e400e80a5111226244c9898f12e2250c4c8870b0cde2ba440386c30d8206cc196859d0b3e20f2052cfa5003a1f6c2b0850d00f20214a238cb11c763154030824716b20ca42ce859f053e157c0528850856f209c153c589054713cc2d38468848f1c1c4b9418f82a6158402f8079000e02141238999137625bc4c282a313be3a2433d8191031d0a8e170890715d2) (ReplayFast.packedGroup 6 0x1f14554818f0036275c499894d1776268200dc743003625144a78a8d181e06440d781f080372f541fb86c301520ba441b892b0e9a006a0c7c18f12a101460388013000e00640284229800e09d4414865922da3d7412b84df156247348a5422792ae26ac49e8bbb13cd04060b6838907b501469ec8bd500a1023600388290a6a1bac587858d174901c60098101000e09d43448019010e007468b8bd500e226c4627899a80e3004c0038019020209d43448087003a111c04689df12ca24cc4a68f7312f60dd4009800700321a240388ae8811b004c003801904ea1a24043801d088e345c0468213851a26aa046c0130202001c13a86890032021c046882904260a9a080c00719da0bfc080421397aa084a112c5e907b101c615081af00e1084e3ea84e9042608944a2833512b9089600e8d170519084e68b85fb042326941fa8478810f0bcc0d68041178d01c60c880708027001c009808707a22a5c40f82f9042201741ad82c88423001c009808711fe207c54b82f9078e0e341c7800d070a0d443e0813d0f1e3b1c8718d5519b640ec4084087800e0fcc0038013103e021c1c5806906ca002452084cf01ab0b1c5069250810f001c009881f042202e41098537010e3b842d88d1b071e3c7c24c85331cc6112427b817501a9084e00989f9003a469c08b42118026229c0034205a79e44d20e9c4f31d3d073e9e783c0838f180c16e84830b29063e174893682ef24b4174894680fb13cc29e807c82bb02141e08bf30f86358486f407d889a15c408d800c8027001c1f9807d002614dc4dd8547127a15144d58007062e220c0ae4137936e15144d3407d80fa0fcc003407d800e220c03e80130a6e021c0b7813705762f5209bc16f02ee001c179882b0b7e1cdc09b85eb0b221eec7c1841b099214b41f6844282df001c179882b09020e1c25882c700921eec3c787910a56387a09bc00705e6135426d8f830f7501f604280b900fa27e409b801d163504de0098537000e20ac1a882f9026e05bc6a382c9152905be108800680fb02e40098087023201f400e816f031e151c2a28a11036724cc22089a0831f01e40854177800e20ac2c4856f0b4e0b3c2f5849507cd05be29b80070682036c2a38137027f28444994137800e05740b740878a6e001c0738087227504663db80e9936e0df42a28441134d01f6003835101d2023a009c00707e6004a031ca8f14621f0c4d18c3d0f05017e17f8062802702e40094021838e5042009c085023200840098007078216fca08403982ea30942fb402180be277c4f889ed0cf225bc042807d137601e4010803911ce261202fc08500be04664fc913480bf02142db803902323af402f40e981d205ba085c9b51fc23c1202fc013010a26dc4b589e9021600744a9827b00be139427485a7144e074a02fc05f13b5042e003882b21b100e6003882b0072311a043c15d062d01f600e87c48027004c9e64021800e16241084013800e004c03e810b1392220c4f889df0cf2255c4dd808513da17ec35d91a705ae0ba40e1893d0c36021c23781370af20082085c0071106042c09f89bf1ca234f209fc01300fa3edc9cc80071056276c4a9813f05d240646a38b1f1271042e03e80b9021601f47db8589002602149cb813f85ae02144db914d12a627a417485fb038624e409b94110536269a09bc00710561a2c6e4803f062e08a437a410b93b61624003882b00f239444ec8cf1185e0d9c2cb82f30f7624443f8849b0cc102e64418006812b13a46e3407d802600747db405f8fa644aa009c0070026379c35140138ed6001c04280c100be00e45f980128073164c0038883105601f401c405f895e001a028c01d1a2e1f12009c96b1ac227c44b5898106ea1422003c013000e017c64c8c17027e1b8c40d80950a6e01447b98d470172347411786cf01ce16c48518d1b089e140454340f9892e121a02fc051000e045c307805f012a05dc08581890f6e2d8429d941a80bf063c0098051000e1da440e8b651a86017c0c78137000e2074028801d012a03e48518d1b100a398a09bc0510026001c40e8b651a86025429b8601058a194c564804b026e17bc85b86831c79063e0098007103a2a9a05bc6771335017e36c860300be377c7a5872f044a063a04ac00700a2045c3078fb68027001c02881170c1e004c0ef817713f2469c08581b28027001c40e8051022e1da404a80b70a6e004c03681b30b62428c68d8ecb09321cf427b815108aa232c00b85ef090e351c0259288836706247c2853b138241744e24013816e14dc04a8007103a004c0d985b12146346c16d88050932398c1cf8f9909ee054429980170be6138421541b3812a02dc0288537000e045c30780e7227603e42708155017329a400340138a6e014400381170c1e20743b48f7301f216c48518d1b0172412c24c8c3909ee12ec2248aed18a605c46a3804b0026306a07cc0851d0614ec4e08a15138902de04a8051000e045c307808501f201b405b40f9812a014400381170c1e207407c85b12146346c16d81b3100a0e7c7318151234e2afc9ec41b3800e03e404a8051022e183c04281b3016d03e604a8051000e045c307881d01f23dcc3b291a70cd64f6401f855309c2348439a815506d201d41cf40f98c1e021405bc9f90f890256003881d058a2e0c53381cf0a6e02542d88d1b05b6))) (q (q (ReplayFast.packedGroup 6 0x6160028c81124d04e6002806d02522a8201cc00709c2004c3b48821022e00644f2866f007216c42a68e0d0be604e462c85751276128c01f84dc8073001c0098039225e0f3a01cc00708a60612009c0190072004c9ec86cb134107f608a8d8507a5004e003803913ba277c00c89d7002613840fe866b045215341168547126600fc2a0846d082e2ebc15e898f060a25942ed87a0845b001c00c8013007227744eb822d278908a60038019002600e44ee89d7137e14ec114822d83022b7a114c9bf0a764f120fec00713ba29fc2a381fd1265018627985a70a9a138470685ed0ae220b473f4039800e44bc00c801300c24f640f490f31c762f54307801d105a00e2112c17517de17da0f4c0e701974f6453f40a9800e4512030c007000a004c03c8019225e138403080df0aa60604054850d03d2032c335866f007e1504186846d082e259c1f88baf15be0af44c88c27009e186430b84ff0531032e003912f0026032c03041fd8302231a0f4c00713ca19bc065c1811c7502a6003801300c2060400c912f0152032c3378eff1381060630790050a8223bc2f08aac8197231c0c040a9800e018405482d7030a366415e804b0e1d02a6003801913ca3e1c06740618026006405480cb0a9a01840f4866f1ce107a600284e100f2231c16b8695105a1c3c13a88af0dfa0e8c3fe83670b2e0f541e3916a80c3001c49d80070a8e0182065c9e7127a19bc62c40a9a27602a453f866f126a0d344e040a9800e44ec49d806181522792009c01900c2004c36589448027001c4ab801900c21a9c4aa8013003a231a009c0070a9a01844ab895503d2032c11381fd00260bc446341fd800a001c4aa912f02523ef20f4c0071246151c03090f2817f15f405f408d800a42d200cc007011a44bc00c81170e3e2084112814d03fa266c4d8867d0bca346c4d6414d90421c7c03686870aa613841d887750eda286c1168bb30bd50066003808d03fa251c4d889bb1372089400c84411d92266a00cc1e903fa251c4dd808d01ce1a1c00c86090e2e397c457895f0cbe062200cc007135a039c29b89b900f2053400c803f12be11cc25f818906de14e428788ea83d307f44a3822503d107f6046822f0462001c00282290a7607f4112822f0e2e01e489780e71f0e26fc72f88af0516062439f827b067213fc810878b0c2e3c82118c7170d12093c1dd81c4845f001c002808d225e07f411485370a8a08bc22089a902521a24062883f1f7a089a117c007000a14ec29b80e71a263e1c4df86bf007e11cc25f8a29031108a60fe822500e1089e2d384f30a5d0896108860e80e3001c038421180a2007200cc2f7003107f604681fd0a7615144a48441128907f60468007129a44bc87987c30cfa0b5c4a2801d0033006408241d18cfa266a066c8210e3e346c89d408d811a033400e81d103d207ec5ea41e9800e4f520e8c007011a07442e78bd5019a07f20efc48507dd074600380cd003a44bc0ef81d11265077e003800503be033400e808d225e07a409482110a6e2f5420f8fbd059d084600381fd803a01c20f4c005000e44bc4b6933d04f6372c27284e90b4e289c14689a883bf001c066801d225e251c49181d18a8e1f0a0b7c5a703d10336046879f17aa03340b78b45125905be72f879f2786038e0718129168a24dc7ed892a81c7001c897893b13520ba414640cd800e02343cf8bd5129a251433e90f281730cfc112408d800e023400e913b00e10236028800722761a54038d12f0f850146416827505e604040e8401f82361c347758752803709d43448bc880331a1c41682750386118c17988af0202196c1724005800e0012009c2f50d59001e03c800707e6004c00f800700360064028867b003a01c44e48949114e0232038c0510026001c00c801b003e007403888a7022e0236073805480e3007468b864680a3004c00380190036007c17980e303be02e44f38d1113924a4c4ef89ab0cde14fc04684ed00a207f44dd4051803e01444e44055a7b22a4a028c01300e21f6c27680cd0f15006e0098f730036004c00380190ff6014433d801d003e49d40b789bf129201544ce416f82de166427680b90fb6004c0038019003e1fec00d805124ea345c7d2878b210617ec52b4051800e20a402841838cfa25720b7c08d0025006e003801304ea007c179807101721f6c0718d1100324f64073808d012a08e40c189d71382268c2cc81fd02de2d2c00d41fd83fa001a0c1c0b90026038c00f80070032023411c809501ce4f64688808505e61fec0c18d7f16961c2c6d681fd0421060e05c801301c6007c0038019011a08e404a80e727b2344403887db05e6060c4df8977133a343c4a481fd86a21e8a0c1c0b90026038c00f80070032023411c80e700e21f6c1798599117e26944d0816f050207f20b7c23904ea006c363880681c7001c17982750d12001c41480e315621ba424f87f081c7001c4148af080e3001c179834106fe221a028c17503061d8200fc0790026014433d801f000e20a43478a4d0dc63cbc0718228803f004c00f800702ea33b417f854f09c6356c8a5401f8026001c00c807100a2007c11340a985d2033a028c02f000d007e0098007105201440b780a90b12007a054c051000e01c4009801901722f5405489b1136605dc06740a9800e09d4179801900374f646888bd51a2e) (ReplayFast.packedGroup 6 0x11a42b0802b12ce26440a48004805710f41bb895b002600aa234c4e10d1a1b4485d86030a9a14c46a7871b0dfd119627089751d7e3d8449381590595113e001827308ca251c4a7844f128911960018273244611640018273105a169c91187c30a6e2f54739831a84e720b42d38e0d04e6162c3794463856e253c4a2845b8cee231a22cc2a308af0aa422ac29f08a319dc730444f8cee1b2a139c82d0b4e383436782730ea504d6379813520190c8683c805d03fe114205cc27509d620b483c83210de605cc38280b8889b20b43828f8307b501c636880708367488c3e1414183fa3a9435886af02820ef41068483067e06ca223ccc5058d111621e895c872f15e41cb41f58512047c0df81bb001a4a540fa811c8887167c5bd443f83821cb41c0820d144110f667b864308ad04361448db509624b9a002c00502190a5e0028fbc80af001414b4007800e015a0c6c007031910d600385748857001c8eb4411800e4e1a026c0070099103e00391a88023001c008440d800e1e5a203c0070ba10fe60028aa087ef001c44b4053800a014a1fac00723a5090e0028242829300140a4402b800a00aa1f9c00720710fbe00287b287db001c7f243eb800e4e121ebc00711290f4e0039042807b001c01e4125800e04921e8c00718f10f3e00392448793001c354439f800a157a1cec00727bd0e6600285fe872f001463941ed800e07b21c8c00726cd0e360038a028713001c3384387800a319a1bac0070c5d0da600392fe86cb001c9524363800e411a1b0c00708790d760038f8686b7001c8344277800e09da1acc00723590d460038620869b001c937434b800e46ea1a4c00724c50d1e00391728683001c8504335800a33ca196c0071b1d0c960028ada863f001c208431d800a2b8a18bc0050a4d0c3e0038bc085eb001453c42e7800a1ff216ec007105d0b1e00389ea858b001c4b642c1800e265a15bc00712a90ab6003893a8553001c4dc42a7800e27ba151c00713c90a8600389f2853f001c4d4429b800e271a14cc00706c50a360038360850b001c37c426b800e2772133c0050fc1097e00287e284bb00143f3424f800e260a070cd6501c22c52114c007045108f6787893c84730e548b48f1c845f001c13e827b130625b48828010845b13844578c31111508a63378ffe80e320b438d876d0ede136403840fb8d1603ec1cc8262844b2dbc4c3421d800e265c03c898324c609f41948cb51d363b34009823d0966217c10e825e82f70dbc0bd41d78d121d7c38b8435049e0eec80584811fae14ba071c68901c506ce0eb800c830b0d9c6e2411182e602e2071c6b902521c5c42b40d7800e3ffa038c26d0019008e1c58a82802700146734003800e004c0018947136226e44db91230d92262406d8acb12e9000e00380130006008c4ee894d0c1e01c4067c9f91e4101c64ed80710cfe0442011c0070026000c897802313f2033c3cd8116819f001c4fc912f0f363f32011c0070026000c89780230c1e033c3cd94110cf2265406b8083088222ea06bc67906fa2b7a067c0070006008c307801301ad008e00980032736089416b801d0d2a04140d68e988007001c0028013225e008c3b488250006277445389f900e2007488286211f7901c60038f2113b9000e00380230ed2209408b8013225e01c406782d7003a0ba4882801107161884001857d030a05d45068c2507ae09bc50d8cfb06c600568f3873a8007001c067801d0046045c16b838b1222209488282e900e224ec00181751cd600fc8ba855307ae3b1409d8014819f001c002801300e2008c3b48825225e08cc2be8a1113c6033c3db85b123e230643108cfc80e3229c011c00701c6008c114801303d201c400e82e91b723f92071c0070026008c4fc912f1c76001c0098023045200741748fe50e3a177a038c0072055008e0038013225e01c401189a113b608b44ef402380e208a400981b3003a1ed401181ad17aa038a0d9c007002601c4a088ffe80e308a4009843301d201c4088cebf195606cc4df40e9800e0b5c00e82e908c604440e181210c1a182c541851d06ce24ec49e89390bce0e8a038c01300e208bc50880e88467001c06b422f80e2004c50887b68453001c009912f12ae254c1148945045b151454742298026254c4a68229003a08b42a3853b12461c744a4422d800e2c2c4aa4229929a089600986aa827320b4112405584ea22bc41682f3020207c40df81bb1c02120427b8ffc807300143c54019800a20b438786b91f7a1f842d385791c19004e0038019225e004c4d889b30cde00e402a89bb1c76251c307801d02ee0e2c55640559366251c09c8bd501ce01543078db90039060633788c682732ffc4d94039800e004c4d88019136619bc4dc80391e410156003866f118e26e201cc947030205da009c007000a01e400c912f00261da403684e91a2200e43c58007022e4c9c13e801112f500e60038019002601b46888821022e44bc01c93d9000604a402a8bd501ce228c294801d0636186c1978503194101560028769022e01b441080030afa31d49ec8c590252344409c8d2711be261c0ba805505ae007413a8bd280ab045c03c8054827324ac2b689348007001c9ec8d110ed213a403c89a913ca27ac2a28b4f177625b449d88a317b210344e38a6d0b36000c6544039802600e43b4857d0271)) (q (ReplayFast.packedGroup 6 0x69e3468b3e834703d44ba8ebf124e01c617f86ac8057488c01581eb0056488c0bf802b24461164038802b244603b43e18bd5118e156c33b81a3130e36b465a41a3918e19dc21e87a88343253c9bb894480e300ac911807102ff279c0b7c9ab02cb11444dd40718056488c0388458823711441544071905a00ac00192230f8614dc5ea8175118e17bc335859700e20b9c6d68545113d03b64be897508a225ca015c02b149e046c0158e77042a154c001868d09c20564076824e82b3488c0d3411b8056488c15e846e811b0a8c14d82a9058e17f4046402b80060014911801f00560adc4a08947159a250a015c003003e1534002802b2392000c07a922301da31a43e18e8701c309f44c4892d06da038207ac24f12ea15f4203402b8006007c002802b01730a842e189ba8057000c00f854d000a00ac0768c690172180c743817e81db1a3427082a305820d241948ecd075e096c0b185ed0b2e352416386d10e360c0a05cc0050006007c0158c690172165c74d8e87131102e62a6868d09c217b40b886f3080a06847b0805c8057093c4be897512e213a43d0830512b1007e2a684e1105a3d542f5817309021bcc13686ce800b000c002802b003e000c05c821481b30704972401f803e1a0430080d90b5a046c0768353023e068c2c5871881db05ac08d85ad00ea1a042708553077e05642f682910de6161c3a98eeb072603d46c684890346068434e40d981b203b207ac22b044103b672180b90d020d4c076800d0382072c17286f31d76162c26140ed8d0213642d480ed0cba1d4a076c68103ba15c408a86f281b313842a983bf0c020c54076401f817203d40b2816d0b5a0e0c08d801f02c20a4414480d882cb20b43408e4302ca05cc0b740f5905a02e4340860102ea094c0b280f50b0e35643a940f5823616b497d81c90eb203d20b2c82d0d02390c0b2816f8de61db43b784df1a590596416858b067e1c1436b4123905a13ac83c876081db1a0430081230b7902e6340860116ee13cc2d3816f1976003408d811f0346162c3a991e90de64b2a015c02b1cee00ac00180050d021804911816f017226ac49e85490f8500ae002802b149e000c3408601244605bc05c86cd0f8500ae0029223005603b40e982c10536093c1a483291d3632d41f7827d1d9a0ebc259885502ca31f4156416581be059419b82a883a703b4002802b0006488c0e94215a44611ba0e9c1eb0d0213840d3c2150f8606241b68ecd196a096c37e8fa9159503b607680048283488c06340b989e6153c05c402b81da000c911802b03d503b600186010d0206cc279816f0a6e2f5405cc655107e089a002c005000603b44f389bb017203bc4ab80032446169c27984510f8638ec75f89ab0a6e19ac49e84e103a605642a0803f0de6106c8bf805d04e2069c3b88f0904aa0782076c0ed128e3fa407682b7129e251c00280032446169c0a0894305963fe42288c55128a248c0e9886b03c505064a78003244609cc228894481db000c91180ed0f8614dc89d80e709c21a342348541007e16a4262917f02b2197402e40ed8282000c30a922301da26cc1288cb1134509464c882a30b4e3afc49a81d301fb05ec4b340ed81fa050407682a906b20944658829e84a3169c75f82ad03a60f5c1c382c481db13cc2d380fd02820014001922301da094422887c3134a2f5486192f484a3000c002814101fa03b428684e10d1a3afc23d83b500c224dc2c587530e16078c7dc86f304e2069c1b3836f06e20dcc2d287710c7e249425590151c021d0412883fb05120b541d980d0876b153434684e109e6169c1da447b8a9a1a3427084f30b4e24a41dac1590a8200fc1da841b082e45fc686805d0346069c08d811d001a181c21440ed9312227c232854d03c60dbc076895e88f313d44e040fd80060014165922303d61b4407e846908df44ec3e1446989c20512165c1fd0c06169c27985710b0e162c1654141800a000c05cc1410171094e416900502ea0af42d485ad0ea6094c00641418c061b440fe80fd0bd20504752871b0d3a047c2c381c70ea502e6275868f017241e42c586f30e41119622d899a800b000c911800513ce26ec4ab898508a226ac270868d08ca47244cc8cab0aa627242d381d3007e05644b7917f00ba34bc0d38271035e4ef2232c9bb054211444d5868d065e32840538a91127a09d40c88e14829320b43478275020201c2002c00502920f9e07381b28293001400184e10d1a05241f3842a889f32ac14d43e798d2000c91182150f8614dc89d818906da3a6c65a83ad0b2e1bf412d815921a505260019223005720b427087c32276401415e85970b161d4c17386f30dfa3b0a002c743089e0524002802b043b251c658894480571d0c2278149000a31a427985a70a1a488c10e83e71c761f0c2ec8bd5218600aa1f3d22306361f0a10ec743089e052400280030d1e484a0a4d223043a0ada002c44f000a251c4a7894312820db40a48ff0848715e46d441498006180c2a684e10b4e315449183b502b20ffc1654005800a113c634850d0006488c71d84650bb20f9c015c27d0ac200ac4b3831d048605242d243e78a9a13cc2d3830500c20b3c29785870b160f9c7c881a288cb153427985a712ea119475f86050c0e1f244934005889e488c71d80030c061a5c634854d09e6169c286874308ca) (ReplayFast.packedGroup 6 0x154c2708065000e0014410801902aa16d47554065800e000c03883e6800f00144108019000614a403280070e3e08ec66b81af06160cb2003c0050296006403282c1104214a41278329045e16c43b4800324460a8c1548ca108a2029c14f829d055a1a3470685230322001c0b8802880cb001441085b11566001441085b1003201940d98bd50057138414a802b02a24152032c005104214a400c8c690b62052c3b480032446228c7d280651c7603b43e140658d1a3834291800702e240840c880298de6376c02e40198052001491180190536019445382a280cb1acc229829e80330014453801880bf05d441184e10aa60af48028b7d009616d450d8a8919d500660148019000a052c3b480030d1e114c03f806500be36dc448406584ea2ab417f85771511017e9118fa500be13b44ce8bbb125d017e93a87c50cee26744ae8645125500a60178004803f15f412e401985a6001603c80050032007c150807512ad007e00c8029003e0014215922300be15f43e1853b07ed017e4d68c871311006600f82150032007c028c00300be0f9a014c01f00320014001805100ca44ec03982890d0218045848a131a7600a46d582a080e724bc1ab89ac80cb014400c80030d0218045848a1305ee34ec6c84051803e488c0f5801f00a239dc270801f0006006434080050de20564215405180a20062005c3930015007e0018019003e01942d991590281019603986810882019200fc01f000501967e181c4803f1a0418486011976003200cd223003207ac00c801f000a000c9118a4f00ca0a8403ac07513310196215806501a601945e880950f42257c23780718d1a13842a984690a8200fc17b84c522fe4dac02e817106f501960c487c280330014001922300ca00644f3816f09c21a344dd8357018e24f200cc019043a007c00280710171034e5e889b280e3006403840c999620aa200cc01f000a006405c894e8033000c34684e100ca001400c82b70552031c75f82ac8033000c34684e100ca007c00280191286251c06380de8033000c34684e100ca007c00c80050192153434684e1018e034c46380e109d20d5c3d0892481c3257c64b836f0c860e8a069c2891a9e034c1c993c909ed031e2a685b3018d03262a685b313120d5c49480c782d603242f68007007e45fc80180fe80cb007c03282a112ae2664002807597a226ea032c06508c6019403a92230ab61f0a03ac06500e3007c00c80052446115c91180c7244606dc23284e90f8615144c387a112b901960018065128e007c4a1894f00e2254403a80df98aa248a03ac943060a2fdc49f40658006007c00c80052446019403a80b9854626cc5e8899080eb01d4160809d85523154156407580ea0d5c5e8892880eb01c44c489b51cba15344c4833900e226d464e82b300ea08dc10487111a92211c2cb885d0a5a102c0bc865080eb153434684e1001a12045d3841b074e14c41fd874f08fe1322038c54d0d1a138430186d1034e1c6c85d86af0ee2003425e81e508d501969118003000a007c06f868d09c210cc28683050a82106c006806500e20a8c4d98c01132101c603883d7088d01c63e1807117a213a44c9895b0bfa09ec01c40719312223c4af854b0f42325c43384f109de06c441840658da242ea00fc019000a000c0328957003e0a844dd857d0246442200fc06513ce000c0028019003e26ac911816480cb488c03281eb00ca00640028071070605042d9816d105a153c0648db10bde058426f8133086901c6032922308b2019400c80032446031c4168175174209b47b88b110cd63c82032c019000a0194001801f105a13ac387812304ea41e4379817307ba0f641798367069501960018019105a13ac3878275115e41e437986fd030a078a00fc01f0a9a20b42758275115e10d40b984490221006600280710172488c03282a308ae019415b807100320aa475f844f055a16cc2a6816b01920aec01f83a101fe368c0b0406580e2001463486b7013a01c400c8143000a000c30a92230f8614dc463806501c201d474e82250cee0db4568899c80eb01d42d98d4f01a60fa2070c0e101fa2642070c13d118d019691187c318d210cc070814500ca14342cc8e9b0311051663480f59d0e26ca032c7c306ee1c4403288691d0e152a04ec07101ea0012038c019000a488c03889e712ae05bc150807509c202344dd89c90afa2f840a2893c80e3006403882b7129e251c4388949011a06ac4a2408d82da20b4270802a80e300640028003244601c404e82a30552115404e882d02da1384015808d0da21c3a04ec7c3065e231c04e80ed8ab619dc743899a813b14dc1978397251901c60b6882d244603b44ba84e1013a00ae2d9854d0be50066911801908b2006491181a10032488c0bf801900e200aa0cbc97d0cee25ca038c57917ca01c209ec677088901c64be845b12e5006600c807108550236127827d011a0a82038c019149e006473b801900061a34270802b0af2001491181590d1a20b423790050aae3f4c3944019800a00641508957130a26ec1978e8680331534001868d0056001400c82b7049e0aa403882c106920ca41d783ad1d7e058c12d82ad0a8200fc20d841722fe003421a813d032e06e40ce93bc80e30aa475f8071055900660158579000a068c84f8947244600620d1cbe50345038606f854701c1)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec027804d001227f4021805500061854911905d01f901ee00489fd244603ca027c04d001227f40218055000a488c4f18995136e25ac3d0804f09fe1f0a034c00524461c9a032c95713ce27c482e899880a30a8c82e82a6809b00140048051009a041a028c0052446014404d8063800a281a028c063000a002491187c31c7628542ad8a051322014462a893480c7001491187c306fa04dc028c003001200140db80eb0169010e0028042808b488c71d401589e6169c3a9803b0599002600a88a7001100c603d8044802b00240029223002a0adc1538031003a03a4034829f1b7a0a6a018c0152446019400a922300120014153800300d6335414f401580a200740188015129200144a980090006251c55589450cfe467a00ac051003a00c4002800901d200540ba8063000501ce1bc844280a30144018821480e304bc4a440518062014400440638d0a1804002888103864e041478a131e7a389c98e83df1df200341fa834111c100c60188069003900c601880630012000c911806b1c7619fc4958357133501ae8ac841f0b66122a018c0050012000c0ba803100d6018c034922300e233544d540718012000c91180708063153c300803080e3153c03c84410d0a067c038807306d617a406d8e3b0cfe15f42208e8710ea0c9c4d28d9d087e0712039ccf7079a1bf42cb824080e311044ae895f0a8a283a035c54f0012000c27982cf044e1094213821901560bfc34282690379018e0028063000a00240018601244605d42a787c3026e00c689b86831cfa107c47a855d00623be499183ff06ca0c3c3ad406980121414001406392720d5c4db40578d06241473e841f0aa22ee43998b3b20c90056174800524461e1449c8dbd125500260028009054e0a8c15b9223002a1dfc15640538a9a001c2964015800a002415382a32446014c0018015053630f46de829e80a7001400482a70546488c6dc8015803a2852004c00500d60b5c00e8009129e0ba449a817500a6279c4128c6b07162f4c04a8195184a09bc50d8cfb002a0a62029c00900d600744a782e9126a36e403980052446018c0014009801201cc02989490ce61052029c00900e6003c4ab800112a219cc035801d244644d40758ffb12450026039867300d6007491182e900e200240298069012a27242768057014e277a02bc6730bf21b2402b409598d60042034c2170479014e035801d001201cc339922300a601a404a8c3d01ab039c89a4095a44644ec518406980e619cc038800900a61c0c0028d3d03d9014e035801d06fe0b5c787810d24e624442d7842102ee13dc637852c801301ac17480730ce6007491180530012025403480a7927a272461e8b1313550256039806b003a014c004809500d320941c580691482133c13480d4812b261495689de801336e417480091279014e038806b05d201cc339801d05660b5c03c83ab24461c0c0018095226a0cd458c87110b3e1e144bb8c3d06ee2674421885f00a610e40704053843e014c3a540958e06000433982b300f2025489a833507460ddc38885370b2e167c1b3891109ee14b420580e0812b06944bf407180d60ba400e80050ed20254038893d036e000c0538c3d19c501c6035801d012a0ba40398005000201c400180df244628c429d80da81bf1e1405389c280e30dfc3b48f0f126e01c41f640958ed201ac17480730ce6007404a893d11ae034e27985a7218502563b4806b00e619cc00e82b300f20014911870301a6025407680ff0b46168489a85110c9e19241d1823f01bd03fe381833481db00743c28c3d133a33044d640958e0619cc03c9071079210bc19a8377012a0c9428880e18c9e192406fc17d0369034e00e8005244613cc2d390c30f0614dc167800717a901c614480d30ea6161c61a81c680c701c403140d38b4e13cc2b8811500fa00ec0fb832080d701ac0399223142a11e2038ce9d187a2362035c00300e6488c0358e3b24e201c40f740c7823e07dc006407380e600144a99223018e0074174893901a630f410240d3800a01cc9e640c780e606ca053c2ff02ea062c36e84130ea60cfc1aa407185fe05d403840958b460de45bd4073800a000c3db800506fa0bfc0ba813700e31a44087833c807713cc01d406ba446285202ac00524463f52021d22305462854153402da79e38ea002c00500aa007402182d700f2183c016806b022e0a240c392c90ece250202ac04304220012021c0050086052c3078043000a0b4c00e4043800a007416b807312ae253c038869504ea20b402a814909d61a3c0c78043198a0d9c1ed83d5073a05cc14c870f04b10156038805500e625244918543278e253a038c07300aa25244a78005003a488c0018071025901ce02a800505d2183c0398935127a0014174860f00e624bc4168275003a0b5c001814909d6063c3858b37198a24ac1b3839d0e1d010e1bf804280e720b413a8005003a2ab43b081751f0635d4347800280ab001400e82d7009a04e4039894f0006015436689450cee0f0203ac3330b0648ea039c00505ae013400e813905d224d4001817700aa24ac5ea8cf480ab13842a6870f000e015431a888a809b0074178860f009900660dd8e18800f105c20d8f8324e5001603c80070032001400183e70e3e208427080bb076233ea032c35d0f8500660038215000e488c0f5800500fe) (ReplayFast.packedGroup 6 0x5d417d88250716171c5e940778182000a038c013019d017e53f89b68057151415440138026017c16082a3000a093c03882ad0eaa0b14207827f00560a7c33b8cc680570ab40158ef5053501c60018013054601c4125829f010a046a038c013054600144fa845700d3208427086930aa6150401f8cb708da0f7c50d920e80bf004c00280030546011415680f708a627d49b99187053d004e02f801300e1017e0028069002600ac050402f80060a040d482df1a5248541778c43068e04ec712805d043609c439284d70dcd004e001802f0cd601a4009800510421d5403b81a905fa403c6c1863b01260f8c402809505b60782017c0ab005e001403480ab00561e5402f40ab80ee02ac3ca80f0815701dc00980050b62153c00181a90d1e0bf48078d83008e029e27b852c8137146c00140778006092c0094069800603dc009c795000a01b409480131e4201a433791b312f901a603681290f2a25ec54e898e80bf2f543e2402b8b622084015402f8f2a44ec3e24013800a004c3ca80050f8a00bc89d805f01cd0116001827505f205d45568be71b31004e22993d8800b011400982a305420d6c042800300260a84022800500d21a3c02a87c280d32d041ac839e802701dc034800300ee1e540028013118e1f0c9e7824b013d004e03b80130f2a011404d80a70656231c6428a04814f1e5450a898081371e5438440778026011403b898513320cac74389ba80ef004c022807712fa264419580f480ef011403b856100260014053809b065601ec74392368137001402280770ac2029c3ca89591fde026c0cb40a7800633145a0899280ef1e5400288c70f8619ac02ac0030a6e0a040d482ef242a34a416f813b1a9a3e4c3c6913b0ef6310c5ea80491a9e2de457d40138f2a004c0a380030026011400280550ac2103403b896707222db49e78b85013f26cc2a3893480ef000c009804500aa15842068795000a285446393cf140a2e1470d405580261e54022800500aa25f44c889e30bba010c18889b280ab004c3ca804500aa285403b4055800a180c46380030cd60b7a009c0030f2a0114002801313ce26644dd805508a231544d58b85127901564dd80ef1332034c9064013808a015400989911366259c04f8a2b1381027e0228013132225f419589b300aa15843ca85a724920ebc65887c30af2058c4d185371fe9004e0018795000a004c3e180e7049644ea046c6fd073d004e02280550ac201e4286808d0025026e001897112ea31545c2892680270e7c662831d23961c4c69b8012811b011402a8561000a01e430186d10b4e13cc286839f062e0c7437e8713077a1ac435785a508fa120c0a1800d210e08043a9811300b9015602a808d012b039c56f408d918e19ac0228005000601ec3ca81a905de139c90a8d2903ce09dc31f83270166027c2bc820280f72d040014055800a034c02a807197aa2b7a02ac0030a9a089c0b38460808b0154151804500d72164153404389e6180c02140558f2a01544f38045025501a63ca814680cb000c0d4851480b3000c41682ed00b205cc2c58f6f0e0a3e0a031c0ad0205015600188c70f2a01149e780c10f86013c028c67306f9011600180f70009010e62b80028027004c2bd4005800a010c4df8cab1361010e002822908f100164fa800500a2010c4eb898f142a38ec4ed866b27b2000c4d889f50f8631540328932808727d40228043000a01442b089f5029e01544c889b3065638ec4fc93d90a9a1384642806280cb19d42a0406393220cac2d3924904860eba02ac1810009014602889b1000627d43e18e3b0a8e4f64060893280a327d402289f503021f0c027c0031366156c2a380c11269013600189750636151c06089268087010c002401d81a60074030858b1b09010e00180431362212c3e68932808b3bf44f340438a1a27d411489b31c7627e49ec87cd06190076279854d1a9e0b3c113871b0836105c94580d0800f000c176828113f24f6409c84b10a9a001c04680bd090214ca007c0031a1220b417681010d7204a438d87728013132c4f3400593ea0a8c77e826a8007003c00280092446010c4a98003003a1a5404181ad00e1000e02189471fd2010c00780050012045c0018953008a19fc4a2860112ae0adc5b18e7d10d63a8a021c0090c1e0134154844f000a01341538003001e010c33f806b053d0136004860f0006003c0029223009a0ce4027805100aa010c3358e770f86039c05d82631ba2344a02ac055212901460278051009a0024307922300c6010c3e1828b06de0e8c3a28e46809f0134027806500d2010c33f89ab13362f443b44069801e002430780030c02488c341841f0f8614dc50c865480cb013c028804d0012183c0018615001e1904911806900ca010a034c00f00d6000a032c67f02f62572031c0090c1e018a028c0510012183c00780052446019404181ea80cb0024307821480a3010c027867f001e002430780030c02014400780030c0206b45b18307036501460078b631335013e004860f001e001491181190f850136004860f13122f34004800f000a2654021867f130e26242208ebf1251010e004860f0089003e021800f000a01340288043001e00243b480b9009e010c007804d0ed2001402acbd1136d013e021800f20ba01360048043001e183c0344043800a0024032804d009e)) (q (ReplayFast.packedGroup 6 0xa2c1708188812f000c00280cb213a0b5c2a780970d1e06a46c188631f6235341588a8706c605c40708058812f0014065810f0186001404b810fa13a03d4080c86505c23b6207ac0030a821a4c33a40cb85820b841624035806a266200ec003000e001416b801d05820bac15684e7109601240f482a8803b000c1408007000a0b5c00e80cb007203d4335866f0cee0b4427080a7013648545a081a91a520d1c62191e10276017471281bf04e21b9c6ae874081eb44ec1e040cb80060074042800505ae139c02493d901a9012600182810a42026a00ec0030502001c00282d710960074347809b242a06a46948c2b0ef618140b3834704ee04ec0df8049203a017421d8d5d1786112c9ba401d80060014003884b0072032c0018005000e212c03b8085003a44d400280f505d6249c496832b0afa48ea07ac9890a8e24a200ec003000a212c01c8085226a000c425853717aa0b3c00e840b1826426a065c66f014f24cc175898e80ef10b44cc4039926a0bac4c840078006001416b8007054600e415682e3058a03dc135866f00ee000c07b82a305420a7c1548275105a0404684826b014e0b1c60781af03e206441c440a7905a1c6c7dd877280ef000c00382a3000a00e407b826b0cde09d404282d700f21c3c45786b90dfa17e407a40398006001c12782a3000a0b5c03c8077058a09fc07b89f504d617e405e83cf007101de00382a3000a0b5c03b829f054236e406586f70535003e2d482d8800f000c003800501ee003c053913b021a3024814410d926a0b8c4b340df800621048f682352422095c6f6405980f223aa007c00301ee09d40038795000a0b5c03c800f00b2029c06f89e713be17e433789bb11be26ac45786fd01eb192c0d78c8903e1037e00180f704ea01e489d91430cd64f646bd86fd01be302433189be81bf198c4e040a7800603dc00380c127b20266073914280b3000c07b8275001e001c04c89e713be17e433789bb00b234044d540598006001416b80cb0e1e0164164875280b3000c003809904ea001416b88af0dfa1c3c07b89e713be032c33785f900f2113402c84a5093608b432585d5035e072444e8aae8133000c00282d7019603dc13a800f0f2a01e406f882d115e1c3c37e809916420f1a04cc003019620b498b8a711f0616a4053405980b2026206fd3d903b1032e001827502ea366422685871081001e001800505ae01e407b8007017a3a3406480df060e032a06fc82d115e1c3c37e82e703c6165c1b383c71c1903264af82e3125902f6001854f02ea2ab46cc80bd02be0ea442084df15e6356a05ec0030d8a3662053c00300b209d4226809908ea07240598f910d420ee456040998006210404c805c800f000c6dc800505ae0a0413a882d020212c4015805717aa03dc003914280af000c05e8b788057000c97384028037000c34283e0800b006c215801b00ae0a7c00282a70cfe00ac3e34005800a0324053805700061c7c34094490c0203d202bc003000a029c0648057011e3eda053c01b04d6029c50882a6814f006c00280c904d627d406f871f13ea1f0c29b8477014e0a6c2a1814d0559029e20f85c5014d032600d80c9054e043414f82a10cfe0f0a068c00305de070c57e81ad08be01040cd80d0821b006c1508005021a043c162834d085639f437e8386821f000c0028153021b006c11980c98036043414f80c90541043600d82a1049e00141548cab053609346f8915881bf367c14f402d81be099a00dc01b005a1e540868004816b2f5405a80e6821b000c3008e3b0f8619ac29b8bd501ce031606280f58352011a01bc00308260d3c3008685006e0f82066c1370d7a460204ac199000500c600186810c0206641f081a91216318c379401b805a025400d802d000a1a2423b8adf019a039c27b8030803700b400d8095a8223c8200dc01b012a04a401687951e4203d454e80ff930e19f44c7401b800600b400282f90d1209d407f801b00de15dc02040ff800620b413a80050d120be401680ff0006210456f853717aa20b40ba84df093e17d2083c4f30d1214dc5ea85a7062503fe6cc823514e201040b69211170d03d64b9867d12f502560168795012a03d207ecc6d136102560168095000a1c5c34483bb09ee4e4c0eb40f5a82238ea079c00309e6182433640e18b2e4032016c003000a0384125802c81c3038400280f10006110401640f18f2a2b7c71d87b71bde284429d89be81df000c177812081db1a2c00940eb800618047d840e5a2fa25d2070c003000a1a1c07080e5005a03a600184e10aa6092c17e803f26ea11b4252828481cb000c07080051b0a2a7c01640e18006001405c802c81bf0f442be93e08173000c27086870aa60bf401f85410f0211cc20c80b9015a1ec2067c57907f102ee193825e8173390c85c800c8143000c0e182ef01c901ae00188af0e6208d2016c08f15bd004e0b48002800b004c002806b054500160098795000a00b2038c84b0005017e09b805e800b02ec0508003000a1da400980b900e21e540c98691019e15f40018dfb04ce180c9c440cfa6b6262205dc003049601c205cc0bb002602e47908673140a1f3449a40bb80060014009807101721e543b489b706fa15f427487c50cd606a417c83e114ca441a05cc795002601dc01640b582ea20942d8854f04f2422c82640ab8006) (ReplayFast.packedGroup 6 0x1c0a98193279e026200fc0030046021400282d70352360c00d80070ed201243478b5301962a1c35c8c63064e007c013c01b232e0012011c9f50036001c3b480050046032c013803300560014011801b004e00cc217803b821e0382013c0050036008c06589f5000e1da4013805300572b9c2f186c90059009e03480068047000c425802701ce1dac001884b004e001c01193d901ce10ba013c003000e212c233818d13f202a40018007031a119c4fc89f5226a000c003818d1096006c3b481890f6e039482080fc8047000c38f8026803b26cc33789b08037000c0038005003a02140118087019200ac00d80f7021a388401d8bd5146100ee001876912421b7a015c0070ed2001400e8023010e03242be8085205200ac71086c904cd00ae0038005004600748148087019201b445384530252043446f80971255008e00180230182001c01d800505ae06a46c1802b000606a4060866b279e282c31c8047150a0494252842310820174991826f071e336201dc0030182008ca088007005702d41e04023808a001a00ec003000e001416b8281161a00749218003003a00ac89d80070502008c16993cc8057000c003828100460b4c4fc85d3035e0e2c2678079167600ac86a803b04d60a8c1f980888077000c0038281099e2c3400282d70716244427b81570a6e008c16989f9228500760558007800600740038005007642740258153009a2f540e7404d8006001400e803b213a012c16b81a90502310c03b800708c2180c71288e506ce0bd2025c003000a007401d909d000e01342568afd1aba399c02780d10095013e0018005003a00ec84e8007009a12b457e815b074a09240e180a705ae04849c8909b032210dc040404d80ee0f4c17583ec8077000c00e8005007600d4026804f0352092c3008685008e0234860404f800a007401d80cb000e013c070914300a72b9c86f867927f9013e0268005003a00ec065800715ce1104a0885e302023af2026c005003a00ec01a8561000e2b9c20682e112ce1c0c1cf403b80060074003800505ae0a0401d81ad07ca020c3cc404b8006001c00282d705020f943cc403b8006001c01d824b279e212c3c9403b8006001c1b0884b079214ec05c40378b0e16a423a81c8803b000c003804b009e0074047815d0037180400d401d8006013c0258007018205d401b87990006001c060804b009e05d401b801d05523df414f4037800603043008685033232e40d48047006e049425290c11efe12e200ec0030182012c2a7801d0c021a14062401d8006030400387b90006001c0609411085e000c02580070232013c02680c100f2007408591810a8a38cc4ae401d8006001c0258119009e01340608085007615144d0895d0d92324c2cb8297003900ee0258079000e0464027804d010a223c7f089b116f60bd43648597003a01cc06e83311a0a01d42c08836803b000c060801d0b0e00ea027c0030096001c0a9804f011e1dac00184ad06ce054c03781c300f203bc076868b083a0edc33391b50dfa06441c681e30b76277a027c0030096054c00380588097001c0028053014a012c9e7805b009e2f541e0405b810a001c154829f0a8a1042027c007000a014c052804b279e1e4c003800500a6029402582d700b62eb400393cf0782013c09b80012301016e001854f0352360c0ba809100b61b6c31e849d09460ff41cd85ed0126120410581268123000c42080910f222ae2048c0030352210455c8c63050e104c02e84b907964b4468583a88097000c0d482d700f2030434886df1d1a021c61581e701920f8442086050c06441c1ff84db01220f1405180650936012c0338caf05ce14dc2cb916a814b000c0298007000a004c1b080c11efa00f601e89aa80a7001c0428053014a0a8c1ae83ea814b000c02980a51a52028c90a88410352001c00282d7017a03041ff81e72276019424d804b228614946578a04817b001c9e7879280a7000c05281a90502001c00282d7109612c462181e7090214bc0298537039d029600389f9014a0fb49e88360817327e453f40a5800601660608db90f31007620481df01e5004e1b482e307d9001e001800505ae001c009801d213a158401a80cb0d12029407583e5033232e40d482870de60f7c6a682b102e243041b180590b2e224a052c005003a004c0038035014a42740708031078200ce01980fe814b001484e86890a9e0c5c1cf85970dfa0c4c1dd84f68063000c3448a9f01723614074401d800600740098007000a0b5c3448275105a02940438031008229543ba87771c86037c253816d0aaa356a018c03101c627d405d806a814b000c41682750d1203045568d991082137c6e6849f1c86057c97d409785c6257200ec003000e001416b8689006209d400e882d03f6010452a80d903f21dd43bb84810e2e390c18f81d51e0d021e16282e305590076009800505ae02f2009c007000a0b5c009801d00060a0434480a1038612b457e8d5d1c62056c8c782932025007600980070ab2000a009c007003a000c1408689038643e413a806f191e462400990671a8a029200ec6890b7e09d404340078006001416b8007003a42742b080350196025c061868f170a2d040d48d8314163ec45438ca71a9a0ac454283e302620d8c02c82030b3233144e040c3800a038406580c31322263c33791de81c3))) (q (q (ReplayFast.packedGroup 6 0x340058011213a3c82005c007001a000c0368013085e44ec001800b06fa151c84e813e8027001c006806d13ea000c4c4892d136e18944d9400d800a000c01a802f004e02440598036800f000c009800713ea000c8b3842f001700140118f23006a002c006800300ae2f52003c003000e004e89d842e800f001c094800501b627d414b8005000e035c00184f3002a004c1bf8399017e15e40fa4015825227d413384f3000a009c0178003006a15e4416806f0b4e00b4386824502e615c400680b308ea020a003c00501b627d40038297000a0054067807c802b0e0410680ae800f001406d80030d7210bc2a38007260a24f2003c70f17a9000e00280350032000c003837501c60082003c003000e00540658318802b000c03880a88007000c00a80070032001401a801b016a007c029801f004a467c00a8795000e515a012c01f0f2a001ca05401f8006001401a801b016a00540038105003d000e01080250f2a017c001805d00be01a2001c015000a00d401f8003002100fe01f805f8042017a034c769007f008400a8019007d008600c802113f10096012805f802a1e5404c80d4807f0f248cf8360804b0054003801923d6009401f86c9131e26fc5158964807f005400c85c0804b0064002803506a200540128003872a08e400190d500ea0032012c01923d600548cf83c8804302649e740158042001400a8795006a02ec0634021802a1ae404a80050032005435c8035003600ac04c809b018a01a49e7863d07fa47a40468c9f019a0f0200ac0210f2a099c00a8019007e1104a08800700e21e542be940907a1008601f80710032001435c83510042009402f8481226e289c0ed800c807f00fc03880150f2a017613380070afa511a01fc071003227e402f83510d72153c002805d0b6200fa02fc0190f2a001c02f86c9021100fe00d803f080a189c397903b18722404752405d80324bcc00c807106d227e43ca80071fde49e200ac54f000a169c279851f000a001c00c801507f20064069876906d227e400382dd09e6169c002854f0f2a00d42bc802d023e17bc2f58171092a12d402c805d001a07fc6458fef081900563b480350d720d4400a8207006602c4260405380a603c2071c01b016901d61c98074816318441914019800a01fc00c40038162000a070c1530005037e3c3800281bb088c00140d99ef6000a068c43b0005032690a8002818f506400140c59b06000a061ca71000503065318002817f0c0400140bd9416000a05ccccb000502d61f28002815f20e400140ad8d42000a055c51700050296230800281374a8400140998496000a04bc90f0005024e152800281232b14001408f815e000a046c0ad0005022e16f80028113023c00140838572000a040cd29000501d69a8800280e74a8c001406f846a000a034cb390005018e903800280b730ac00140599f1a000a027c8db000501366b88002809731dc00140499972000a023cb3100050116176800280770abc00140378556000a01ac283000500ce1a1800280630d14001402f8676000a015c1a90005009e17c800280470bbc001401b85fa000a00cc003000a0a0c00d8018803b30344c4401b80060bf40d48d830135006600c826b055200d40018005003209ac17e8007007e139c349855309c22a7c2a0802726ea032c236805d07be0b1c215835f094a327c31480628033006400e801b13be26ac61b89ba8037001c01193d9003600f4019857d15be27d4073823102523412011c42f0046001c01740238006212c04c401d8032007401189bb14fe467c07a89c8803b1a4c2708553007e11b41f8803113ea007401580be804710bc00184e7000e03d407088c680330014011826b00320aa41638027006b30dc14f4027854200c42a081f30545008e4fa80070046009c01b89df137600d41094037800e00dc01993d900762b7a01ec1d1136100ee08380e6806f001c8a1802f8076231a00cc003050612440fe80190ea61a7403380c708fa2342013c00300460bf401f86930062154c2708a9f26ea11b402e875306be00b42348037215e040c0518693007e154c270846d07e200c44fa8027003a00ac5678246805b169c22e402b8062007407a8260804f0f044fa800701ea038471d40238006034c273801f81ce007a00cc00303fa006200fc3c10037000c17e8005050619ac9ec8d9103860a4c7184019841e2f2c3088f8d0daa10c2003c003000a0a0c19d94190006001406d80c100320a7c0038f7c8033000c002833b00320e1441281948033000c00380c1000a036c04280190ed6006c09482968037000c00280db0182001c19d853701ce151401e843f056a07842f490be8033000c00380c10ed6000c00280db0182001c29b80e70a8a169c279851f0079001e001800505f60cec6cc40058006001416b80070036007c84e82810056008c3ca81a91a52485413b813b064e0a34115801901162d1c84d80271ba24672013c0031a52485409d8f93068e06a413b868f087600bc20040238056001400d801f13ea029c013919d0d92008a015c01f0036001416082eb0559009e003806d025227d4011c01b000e00b43b4401f8006008c125801f004e0aa41538cc1053d009e001801b003e008c125800500562b9c01383c10cfe25741708986804f009c00d80050a8a2194170895c8057000c00f80230496) (ReplayFast.packedGroup 5 0x49e780090f2a000c0028011001e161c02c80c91949003e002802b000219ac00180350026016403180c901664614025801b001e200c3c681c91a1a18ea009c005000219ac1ff80bd04ca01943c68605023a126c0334011800e000433580050c06022c01680b8801b000400180510019002e00487950006002c5ea8ca500160044000866b000e403c0018bd5008201ec0048005006a020401192ef01664a54507836700ee00e4662909a8023000405b89b28017002c003802b0f2a00043358005006a004401d809701460fc4009801709d2142a00bc007000a02ac004807b00f226ec44f801d03c5004e0038005006a00ac008803b01560024001909d0016000433585790afa24b463f89ad0a9a004c30386570852120409a4013800e00ac000866b0022025c1fd84e1000a00d401d807b011e46f4379802916f209c423887410dcd002e003802b000219ac001800500160d4c80780130b0e01640318f95012d004e0158003000a00d4009803b0166006a009c00500f600ac000866b00b200c43728a8701a2181408e82028017001c005800500f600ac00480010cd6000c01a84e1002200ec05991850096004c40187530e821972009c0090f2a000c030913b19490046000866b000a00cc0188028801700043358003000a022c040878d0c0a02cc01040098086001e0088009000e2b7c000800b0cde0032004c00127b227e4229800113f209d4002802f00224f64335882d1af6030c37e8367074600240004011800209ac33782a2800f000400180a70cde00e2000c0030002022400882ad010a001c16082eb0f8900060018011055a0a8c0428001054e001c31282c08003000c00882ad0552151c0428005003e0002008c0050002000c3ca8007002600448b34013800e1e54001801722cd001e02180068003000c00082ad0552151c04280130002000c15682a9000e00fc00c4001800e001401a8f2105ae02d479080070006010c03b8039213a00940008017800e180c00b80a50f2500960038003213a1a3c02a83c08003426c0128001008b0bac49c4021819200c4379807b0041010e0268004807f00140178003008a013c056805b10662b52016c0350d3a01cc10781b9005a013402c8d14805b180c36d8430804b26444c980011329005e0018005006a005c5a386db09ee016402d807305863672010c0ab01a22ec410140178c06010c67f84f703b6005c06c80f9193d007e03680110025006662a82c08027021c3e24007800e000c15680130551001e00380030031006e01a9185001e15c200cc089085d005603f80048027151c217400d8006027a005c003057d001e0018005000e)) (q (ReplayFast.packedGroup 3 0xc044800d001f2b7c0008003014e19e40228994801b0024001800701120014440815c80131e540028009009a001c00180e101123292004c00d0002003c07f803d18aa0022007c00d0006001c044879501423292006c003000e02240028881001a2b7c0048001000640a41718182801b0014003802f00d5002e002802f000600d4023803701660372004c001000624cc33e892a800f000400382a30ce6002c153400780121da40038001000a01340058a05001a0042005c0150013001c001800500120ab402682c118aa0aa2004c007000200240058a05001a003c008c795000632bc65280a30101003e005800d000e) (q (ReplayFast.packedGroup 2 0x19f4035829e8013001c0018005006a0024005802b012a01249d284a507c60164031801106ca037a005c00d0012001c000800328220224009800f004e002a009c00701f60012006c795000e000c002800d011201340708ca4802300140158007012a01242528063006a02d4000866b039a024a006c009000e) (ReplayFast.packedGroup 1 0x1400180010cd6001c004800b06ea0224300804d01823eda005c00900160b04001809c801700140268009000a001c017800104d6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h84 h106 h112 h122 h123 h125 h173
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3234 u64 64) u191 191),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1034,(R Z1741 u106 106),(R u121 Z2516 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3904,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1246 121),Z1890,Z2674⟩,⟨⟨Z576,(R Z3993 u106 106),Z576,Z576⟩,(R Z1424 u124 124),Z2130,Z2808⟩,⟨⟨(R u65 Z824 65),Z4086,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,Z2337,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3298 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),Z1783,(R Z2565 u178 178)⟩,⟨⟨Z417,Z3930,Z417,Z417⟩,(R Z1293 u154 154),(R u70 Z1947 70),Z2732⟩,⟨⟨(R Z628 u69 69),Z4014,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2203,Z2838⟩,⟨⟨Z878,Z4106,Z878,Z878⟩,Z1582,Z2399,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z189,Z3376,Z189,Z189⟩,(R u7 Z1129 7),(R Z1824 u164 164),Z2594⟩,⟨⟨Z501,Z3955,Z501,Z501⟩,Z1349,(R u71 Z2000 71),Z2759⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,Z1511,Z2232,Z2858⟩,⟨⟨(R u84 Z931 84),Z4126,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1621,Z2424,(R (R (R u60 Z3074 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3670,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1189 u20 20),Z1844,(R Z2642 u123 123)⟩,⟨⟨Z540,Z3975,Z540,Z540⟩,(R u60 Z1382 60),(R u112 Z2054 112),Z2788⟩,⟨⟨Z735,Z4067,Z735,Z735⟩,Z1531,Z2307,Z2900⟩,⟨⟨(R u84 Z987 84),Z4153,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u65 Z1673 65),(R u112 Z2476 112),(R (R Z3179 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R Z1745 u106 106),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3913,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1255 121),(R Z1901 u69 69),(R u84 Z2680 84)⟩,⟨⟨Z580,Z3998,Z580,Z580⟩,Z1455,(R Z2141 u170 170),Z2815⟩,⟨⟨(R u65 Z834 65),(R Z4091 u106 106),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1566,(R u112 Z2358 112),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z1794,Z2570⟩,⟨⟨Z440,Z3938,Z440,Z440⟩,(R Z1317 u122 122),Z1952,Z2739⟩,⟨⟨(R u6 Z647 6),Z4019,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,Z2211,Z2843⟩,⟨⟨(R u84 Z886 84),Z4111,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1586,(R u112 Z2410 112),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),Z1828,(R Z2615 u179 179)⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,Z1360,Z2005,Z2764⟩,⟨⟨(R u7 Z704 7),Z4053,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R u60 Z2243 60),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z939,Z4131,Z939,Z939⟩,Z1625,(R u112 Z2462 112),(R (R (R u60 Z3078 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3729,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u84 Z1194 84),Z1849,(R Z2646 u123 123)⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,(R u60 Z1391 60),(R u57 Z2070 57),Z2793⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,Z1535,Z2315,Z2904⟩,⟨⟨(R u84 Z992 84),Z4158,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u65 Z1681 65),(R u112 Z2481 112),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1051 u69 69),Z1760,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z399 65),(R Z3918 u106 106),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1261 121),(R u6 Z1918 6),(R u84 Z2689 84)⟩,⟨⟨Z612,Z4004,Z612,Z612⟩,Z1460,Z2175,Z2823⟩,⟨⟨Z845,Z4096,Z845,Z845⟩,Z1571,(R u112 Z2369 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),Z1798,Z2580⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R Z1321 u122 122),(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4023,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R Z2220 u123 123),Z2847⟩,⟨⟨Z913,(R Z4116 u106 106),Z913,Z913⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2414 112),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3425,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),Z1833,(R Z2620 u179 179)⟩,⟨⟨Z516,Z3965,Z516,Z516⟩,(R Z1372 u123 123),Z2038,Z2780⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1520,Z2258,Z2888⟩,⟨⟨(R u84 Z979 84),Z4136,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1629,(R u112 Z2466 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3757,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u84 Z1202 84),(R Z1874 u5 5),Z2650⟩,⟨⟨Z559,Z3985,Z559,Z559⟩,Z1404,(R u57 Z2083 57),Z2800⟩,⟨⟨(R u112 Z778 112),Z4077,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1543,(R Z2325 u125 125),Z2908⟩,⟨⟨(R u84 Z999 84),Z4164,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1693,(R u112 Z2485 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3263 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1056 u69 69),Z1775,Z2554⟩,⟨⟨(R u65 Z408 65),Z3926,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1277,(R u70 Z1940 70),(R Z2721 u181 181)⟩,⟨⟨Z619,Z4008,Z619,Z619⟩,Z1468,(R Z2194 u171 171),Z2834⟩,⟨⟨(R u84 Z872 84),Z4101,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1576,Z2394,(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),Z1804,(R Z2589 u122 122)⟩,⟨⟨Z474,Z3951,Z474,Z474⟩,(R Z1345 u155 155),(R u71 Z1993 71),Z2753⟩,⟨⟨(R u70 Z674 70),Z4028,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,Z2225,Z2854⟩,⟨⟨(R u84 Z925 84),(R Z4121 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,Z1616,Z2419,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3489,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z1837,Z2630⟩,⟨⟨Z524,Z3969,Z524,Z524⟩,Z1376,(R u112 Z2045 112),Z2784⟩,⟨⟨(R u71 Z727 71),Z4063,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,Z2278,Z2895⟩,⟨⟨(R u84 Z983 84),Z4148,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1637,(R u112 Z2470 112),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3866,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1216,Z1883,(R u60 Z2658 60)⟩,⟨⟨Z565,Z3989,Z565,Z565⟩,(R u84 Z1412 84),(R u121 Z2107 121),Z2804⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2329,(R u57 Z2914 57)⟩,⟨(R u84 Z1003 84),Z1720,(R u57 Z2490 57),(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3235 u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,Z1742,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3908,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1249 121),Z1892,Z2676⟩,⟨⟨Z577,(R Z3994 u106 106),Z577,Z577⟩,Z1428,Z2132,Z2811⟩,⟨⟨(R u65 Z828 65),Z4088,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1563,Z2339,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3299,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),Z1784,(R Z2566 u178 178)⟩,⟨⟨Z421,Z3932,Z421,Z421⟩,Z1303,(R u70 Z1949 70),Z2733⟩,⟨⟨(R Z631 u69 69),Z4016,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1479 u125 125),Z2205,Z2839⟩,⟨⟨Z880,Z4107,Z880,Z880⟩,Z1583,Z2401,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R Z1825 u164 164),Z2601⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,Z1353,(R u71 Z2002 71),Z2760⟩,⟨⟨Z686,Z4050,Z686,Z686⟩,Z1512,(R u60 Z2233 60),Z2859⟩,⟨⟨(R u84 Z933 84),Z4127,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1622,Z2425,(R (R (R u60 Z3075 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3689,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u84 Z1190 84),Z1846,Z2643⟩,⟨⟨(R Z551 u140 140),Z3976,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u60 Z1385 60),Z2060,Z2790⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,Z1532,Z2309,Z2901⟩,⟨⟨(R u84 Z988 84),Z4154,(R u84 Z988 84),(R u84 Z988 84)⟩,(R u65 Z1675 65),(R u112 Z2477 112),(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3246,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1043,Z1746,(R u121 Z2528 121)⟩,⟨⟨Z368,Z3914,Z368,Z368⟩,(R u121 Z1257 121),(R Z1902 u69 69),(R u84 Z2683 84)⟩,⟨⟨Z596,Z4001,Z596,Z596⟩,Z1456,(R Z2142 u170 170),Z2817⟩,⟨⟨(R u65 Z835 65),Z4092,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1567,(R u112 Z2359 112),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3306 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z1795,Z2571⟩,⟨⟨Z448,Z3942,Z448,Z448⟩,(R Z1318 u122 122),Z1958,Z2742⟩,⟨⟨(R u6 Z653 6),Z4020,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1485,Z2214,Z2844⟩,⟨⟨Z889,Z4112,Z889,Z889⟩,Z1587,(R u112 Z2411 112),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),Z1829,(R Z2616 u179 179)⟩,⟨⟨Z510,Z3960,Z510,Z510⟩,Z1365,Z2011,Z2768⟩,⟨⟨(R u7 Z706 7),Z4054,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R Z2245 u48 48),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z942,Z4133,Z942,Z942⟩,Z1626,(R u112 Z2463 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3732,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u84 Z1196 84),Z1850,Z2647⟩,⟨⟨Z555,Z3980,Z555,Z555⟩,(R u60 Z1394 60),(R u57 Z2074 57),Z2794⟩,⟨⟨(R u112 Z772 112),Z4073,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1537,Z2317,Z2905⟩,⟨⟨(R u84 Z993 84),Z4160,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u65 Z1682 65),(R u112 Z2482 112),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3259 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),Z1763,Z2537⟩,⟨⟨(R u65 Z402 65),Z3920,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1263,(R u6 Z1920 6),(R u84 Z2692 84)⟩,⟨⟨Z613,Z4005,Z613,Z613⟩,Z1462,Z2179,Z2824⟩,⟨⟨Z854,Z4097,Z854,Z854⟩,Z1572,(R u112 Z2371 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z1799,Z2583⟩,⟨⟨(R Z469 u106 106),Z3948,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1322,(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z668 70),Z4025,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,(R Z2221 u123 123),Z2849⟩,⟨⟨Z916,(R Z4117 u106 106),Z916,Z916⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2415 112),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3427,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),Z1834,Z2623⟩,⟨⟨Z519,Z3966,Z519,Z519⟩,(R Z1373 u123 123),(R u112 Z2039 112),Z2781⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1522,(R u112 Z2267 112),Z2889⟩,⟨⟨(R u84 Z980 84),Z4138,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1634,(R u112 Z2467 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,Z1879,(R u60 Z2652 60)⟩,⟨⟨Z562,Z3986,Z562,Z562⟩,(R u84 Z1406 84),(R u121 Z2102 121),Z2801⟩,⟨⟨(R u112 Z781 112),Z4078,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1544,(R Z2326 u125 125),Z2909⟩,⟨⟨(R u84 Z1000 84),Z4167,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1701,(R u112 Z2486 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3292,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1065 6),Z1777,(R Z2562 u178 178)⟩,⟨⟨(R u65 Z409 65),Z3927,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1283,(R u70 Z1941 70),(R Z2722 u181 181)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,Z1471,Z2198,Z2835⟩,⟨⟨(R u84 Z873 84),(R Z4102 u106 106),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1578,Z2395,(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,(R u7 Z1118 7),Z1810,(R Z2591 u122 122)⟩,⟨⟨Z484,Z3952,Z484,Z484⟩,(R Z1346 u155 155),(R u71 Z1994 71),Z2754⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R u60 Z2226 60),Z2855⟩,⟨⟨(R u84 Z926 84),(R Z4122 u106 106),(R u84 Z926 84),(R u84 Z926 84)⟩,Z1617,Z2420,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,Z1839,Z2632⟩,⟨⟨Z525,Z3970,Z525,Z525⟩,Z1378,(R u112 Z2048 112),Z2785⟩,⟨⟨(R u71 Z729 71),Z4064,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1528,Z2303,Z2896⟩,⟨⟨(R u84 Z984 84),Z4149,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1638,(R u112 Z2471 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3868,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),Z1884,Z2659⟩,⟨⟨Z568,Z3990,Z568,Z568⟩,Z1413,(R u121 Z2109 121),Z2805⟩,⟨⟨(R u1 Z806 1),Z4083,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1552,Z2334,(R u57 Z2915 57)⟩,⟨Z1004,Z1722,(R u57 Z2493 57),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3236 u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1037,(R Z1743 u106 106),(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3910,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1251 121),Z1895,(R u84 Z2677 84)⟩,⟨⟨Z578,Z3995,Z578,Z578⟩,(R Z1450 u157 157),(R Z2138 u170 170),Z2813⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,(R Z2351 u48 48),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u112 Z3300 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z1786,(R Z2567 u178 178)⟩,⟨⟨Z431,Z3935,Z431,Z431⟩,Z1309,(R u70 Z1950 70),Z2736⟩,⟨⟨(R Z632 u69 69),Z4017,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1480 u125 125),Z2207,Z2840⟩,⟨⟨(R u84 Z882 84),Z4108,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1584,(R Z2404 u48 48),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),Z1826,Z2604⟩,⟨⟨Z504,(R Z3957 u106 106),Z504,Z504⟩,Z1354,(R u71 Z2003 71),Z2761⟩,⟨⟨(R u7 Z694 7),Z4051,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,(R u60 Z2237 60),Z2866⟩,⟨⟨Z935,Z4128,Z935,Z935⟩,Z1623,Z2427,(R (R u60 Z3076 60) u188 188)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3690,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1191,Z1847,(R Z2644 u123 123)⟩,⟨⟨(R Z552 u140 140),Z3977,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1387,Z2064,Z2791⟩,⟨⟨(R Z761 u48 48),Z4070,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1533,Z2311,Z2902⟩,⟨⟨(R u84 Z989 84),Z4156,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u65 Z1676 65),(R u112 Z2478 112),(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3247,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,Z1752,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z370 1),Z3916,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1258 121),(R Z1903 u69 69),Z2685⟩,⟨⟨Z609,Z4002,Z609,Z609⟩,Z1457,Z2170,Z2818⟩,⟨⟨(R u65 Z837 65),Z4093,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1569,Z2363,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u112 Z3310 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),Z1796,Z2573⟩,⟨⟨Z450,Z3943,Z450,Z450⟩,(R Z1319 u122 122),(R u7 Z1965 7),Z2745⟩,⟨⟨(R u70 Z661 70),(R Z4021 u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R Z2217 u123 123),Z2845⟩,⟨⟨Z896,(R Z4113 u106 106),Z896,Z896⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2412 112),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),Z1831,(R Z2618 u179 179)⟩,⟨⟨Z512,Z3961,Z512,Z512⟩,(R Z1370 u123 123),(R Z2033 u48 48),Z2770⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,(R u112 Z2254 112),Z2886⟩,⟨⟨Z950,Z4134,Z950,Z950⟩,Z1627,(R u112 Z2464 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3746,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1198,Z1851,Z2648⟩,⟨⟨Z556,Z3983,Z556,Z556⟩,Z1402,(R u57 Z2076 57),Z2796⟩,⟨⟨(R u112 Z775 112),Z4075,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1538,Z2320,Z2906⟩,⟨⟨(R u84 Z995 84),Z4161,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u65 Z1684 65),(R u112 Z2483 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),Z1773,Z2541⟩,⟨⟨(R u65 Z403 65),Z3922,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1269,(R u70 Z1935 70),(R Z2694 u124 124)⟩,⟨⟨Z616,Z4006,Z616,Z616⟩,Z1465,(R Z2191 u171 171),Z2829⟩,⟨⟨Z863,Z4098,Z863,Z863⟩,Z1573,(R Z2380 u106 106),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z1800,Z2586⟩,⟨⟨(R Z472 u106 106),Z3949,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1328,(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,(R Z2222 u123 123),Z2850⟩,⟨⟨(R Z919 u20 20),(R Z4118 u106 106),(R Z919 u20 20),(R Z919 u20 20)⟩,Z1614,(R u112 Z2416 112),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3469,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),Z1835,Z2626⟩,⟨⟨Z521,Z3967,Z521,Z521⟩,(R Z1374 u123 123),(R u112 Z2042 112),Z2782⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1523,(R (R Z2273 u106 106) u124 124),Z2890⟩,⟨⟨(R u84 Z981 84),Z4139,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1635,(R u112 Z2468 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3824,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u84 Z1207 84),Z1880,Z2653⟩,⟨⟨Z563,Z3987,Z563,Z563⟩,Z1407,(R u121 Z2104 121),Z2802⟩,⟨⟨(R u112 Z784 112),(R Z4079 u106 106),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1547,(R Z2327 u125 125),Z2910⟩,⟨(R u84 Z1001 84),Z1707,(R u112 Z2487 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3293 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),Z1778,(R Z2563 u178 178)⟩,⟨⟨(R u65 Z411 65),Z3928,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1291 u154 154),(R u70 Z1944 70),Z2729⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,(R Z1476 u125 125),Z2200,Z2836⟩,⟨⟨(R u84 Z875 84),Z4103,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1579,Z2396,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3372,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1120 7),(R Z1820 u164 164),(R Z2592 u122 122)⟩,⟨⟨Z495,Z3953,Z495,Z495⟩,(R Z1347 u155 155),(R u71 Z1997 71),Z2755⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2227,Z2856⟩,⟨⟨(R u84 Z928 84),Z4123,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1619,Z2421,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1184 u20 20),Z1841,Z2639⟩,⟨⟨Z526,Z3971,Z526,Z526⟩,(R u60 Z1379 60),Z2049,Z2786⟩,⟨⟨(R u71 Z730 71),Z4065,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1529,Z2304,Z2897⟩,⟨⟨(R u84 Z985 84),Z4151,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1639,(R u112 Z2473 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3898,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),Z1886,(R u60 Z2661 60)⟩,⟨⟨Z574,Z3991,Z574,Z574⟩,(R u84 Z1415 84),(R Z2112 u106 106),Z2806⟩,⟨⟨(R u1 Z808 1),Z4084,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1553,Z2335,(R u57 Z2916 57)⟩,⟨Z1013,Z1725,(R u57 Z2499 57),(R (R Z3232 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3237 u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,(R Z1744 u106 106),(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3912,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1252 121),(R Z1900 u69 69),Z2679⟩,⟨⟨Z579,Z3996,Z579,Z579⟩,(R Z1451 u157 157),(R Z2140 u170 170),Z2814⟩,⟨⟨(R u65 Z832 65),Z4090,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1565,(R u112 Z2357 112),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3304 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z1789,Z2568⟩,⟨⟨Z437,Z3936,Z437,Z437⟩,Z1312,(R u70 Z1951 70),Z2738⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,Z1481,Z2209,Z2841⟩,⟨⟨(R u84 Z884 84),Z4109,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1585,(R u112 Z2409 112),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),Z1827,Z2607⟩,⟨⟨Z506,(R Z3958 u106 106),Z506,Z506⟩,Z1359,(R u71 Z2004 71),Z2762⟩,⟨⟨(R u7 Z695 7),(R Z4052 u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1514,(R u60 Z2239 60),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z937,Z4130,Z937,Z937⟩,Z1624,Z2434,(R (R (R u60 Z3077 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3725,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1193,Z1848,(R Z2645 u123 123)⟩,⟨⟨(R Z553 u140 140),Z3978,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u60 Z1388 60),(R u57 Z2067 57),Z2792⟩,⟨⟨(R u112 Z769 112),Z4071,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1534,Z2313,Z2903⟩,⟨⟨(R u84 Z990 84),Z4157,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u65 Z1679 65),(R u112 Z2480 112),(R Z3183 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,Z1754,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z396 65),(R Z3917 u106 106),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1260 121),(R u6 Z1914 6),(R u84 Z2686 84)⟩,⟨⟨Z610,Z4003,Z610,Z610⟩,Z1459,Z2171,Z2821⟩,⟨⟨Z840,Z4095,Z840,Z840⟩,Z1570,Z2365,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3312 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),Z1797,Z2579⟩,⟨⟨Z453,Z3944,Z453,Z453⟩,(R Z1320 u122 122),(R u7 Z1967 7),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R Z2219 u123 123),Z2846⟩,⟨⟨Z898,(R Z4114 u106 106),Z898,Z898⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2413 112),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3424,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),Z1832,(R Z2619 u179 179)⟩,⟨⟨Z513,Z3962,Z513,Z513⟩,(R Z1371 u123 123),(R Z2035 u48 48),Z2771⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,(R u112 Z2256 112),Z2887⟩,⟨⟨(R u84 Z978 84),Z4135,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1628,(R u112 Z2465 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3756,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u84 Z1200 84),Z1852,(R u60 Z2649 60)⟩,⟨⟨Z558,Z3984,Z558,Z558⟩,(R u84 Z1403 84),(R u57 Z2081 57),Z2797⟩,⟨⟨Z777,Z4076,Z777,Z777⟩,Z1541,(R Z2323 u125 125),Z2907⟩,⟨⟨(R u84 Z998 84),Z4163,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1687,(R u112 Z2484 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3262 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1055 u69 69),Z1774,Z2545⟩,⟨⟨(R u65 Z405 65),Z3925,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1271,(R u70 Z1938 70),Z2700⟩,⟨⟨Z618,Z4007,Z618,Z618⟩,Z1466,(R Z2193 u171 171),Z2833⟩,⟨⟨(R Z868 u20 20),Z4100,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1575,Z2382,(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,Z1802,(R Z2588 u122 122)⟩,⟨⟨(R Z473 u106 106),Z3950,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1344 u155 155),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z673 70),Z4027,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1493,Z2223,Z2853⟩,⟨⟨(R Z921 u20 20),(R Z4119 u106 106),(R Z921 u20 20),(R Z921 u20 20)⟩,Z1615,(R u112 Z2418 112),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z1836,Z2627⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,Z1375,Z2043,Z2783⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2276,Z2891⟩,⟨⟨(R u84 Z982 84),Z4147,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1636,(R u112 Z2469 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3854,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,Z1881,(R u60 Z2655 60)⟩,⟨⟨Z564,Z3988,Z564,Z564⟩,(R u84 Z1409 84),(R u121 Z2106 121),Z2803⟩,⟨⟨Z786,Z4080,Z786,Z786⟩,Z1549,(R Z2328 u125 125),Z2911⟩,⟨(R u84 Z1002 84),Z1710,Z2488,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3294,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1073 6),Z1780,(R Z2564 u178 178)⟩,⟨⟨(R u65 Z412 65),Z3929,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1292 u154 154),(R u70 Z1946 70),Z2730⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),Z2201,Z2837⟩,⟨⟨Z876,Z4104,Z876,Z876⟩,Z1581,Z2398,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3373,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1127 7),(R Z1823 u164 164),(R Z2593 u122 122)⟩,⟨⟨Z496,Z3954,Z496,Z496⟩,(R Z1348 u155 155),(R u71 Z1999 71),Z2758⟩,⟨⟨(R u70 Z679 70),Z4048,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R u60 Z2231 60),Z2857⟩,⟨⟨(R u84 Z929 84),Z4125,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1620,Z2422,(R (R (R u60 Z3073 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3545,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1186 u20 20),Z1842,(R Z2641 u123 123)⟩,⟨⟨Z527,Z3972,Z527,Z527⟩,Z1381,(R u112 Z2051 112),Z2787⟩,⟨⟨(R u71 Z732 71),(R Z4066 u106 106),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1530,Z2306,Z2899⟩,⟨⟨(R u84 Z986 84),Z4152,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u65 Z1670 65),(R u112 Z2475 112),Z3158⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3902,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1229 57),Z1889,(R u60 Z2664 60)⟩,⟨⟨Z575,Z3992,Z575,Z575⟩,(R u84 Z1418 84),Z2121,Z2807⟩,⟨⟨(R u65 Z821 65),Z4085,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1561,Z2336,(R u57 Z2919 57)⟩,⟨Z1032,Z1731,(R u57 Z2503 57),(R (R Z3233 u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
