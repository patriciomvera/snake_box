import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136905775456441) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582280) (lf 17046741118) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161633475) (lf 14832853149)) (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 128107132035209) (lf 15369789603)) (node (node (lf 14564139157) (lf 3440955) (lf 14564139157) (lf 14564139157)) (node (lf 30239992635415) (lf 16107044928) (lf 30239992635415) (lf 30239992635415)) (lf 1712209) (lf 1117020815994978472)) (node (node (lf 1319071) (lf 3285391) (lf 1319071) (lf 1319071)) (lf 35738222026781) (lf 12617969311018801217558) (lf 69826572574823))) (node (node (node (lf 565253) (lf 8255266907) (lf 565253) (lf 565253)) (node (lf 58827831894059) (lf 14228185172) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 69825364451415)) (node (node (lf 10134659219) (lf 3326223) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 3375433) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 125358553464916) (lf 1515577) (lf 1515577)) (lf 5704933443) (lf 129207851638955)) (node (node (lf 15235080355) (lf 3539321) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 119311441764553) (lf 1144046262788374702))) (node (node (node (lf 9740205138888510980100) (lf 14093884496544365527102) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064422562) (lf 16912539772) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 140202699612367)) (node (node (lf 12147925139) (lf 3227941) (lf 12147925139) (lf 12147925139)) (node (lf 92484965266054652776169490) (lf 102266795671606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315628109) (lf 66527500755045)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 16711622839) (lf 14630568026) (lf 16711622839) (lf 16711622839)) (lf 8043744303020015894674) (lf 68727060930661)) (node (node (lf 125905692565667) (lf 1106053) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 1777865) (lf 1085498367919587536))) (node (node (node (lf 1679533) (lf 8389599297) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 14228267092) (lf 15906250925) (lf 15906250925)) (lf 40136939708425) (lf 122060556402848)) (node (node (lf 12282159251) (lf 3211569) (lf 12282159251) (lf 12282159251)) (node (lf 11363464596172608782372) (lf 117660227125306) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 66528037642281)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 17046683750) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237829) (lf 139104396091621)) (node (node (lf 56628540137507) (lf 14362386518) (lf 56628540137507) (lf 56628540137507)) (lf 4362592313) (lf 8191345281055680184474) (lf 1859795)))) (node (node (node (node (lf 1597573) (lf 136905708339384) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 11275395112) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692867) (lf 139103053766861)) (node (node (lf 1187977) (lf 3227913) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 100066832859176) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 972865490509791368) (lf 3178813) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437233557518980268054) (lf 116561655005256) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 114912858317001) (lf 61030211084331)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 9076798002144061571270) (lf 61030076833871))) (node (node (node (lf 1613957) (lf 8389501021) (lf 1613957) (lf 1613957)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 69825364418639)) (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026295952) (lf 12080119860) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558569) (lf 136353669906516) (lf 35737953558569) (lf 35737953558569)) (lf 5839151123) (lf 1062978719843958954)) (node (node (lf 55528088969251) (lf 3391869) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 16711885015) (lf 1974385))) (node (node (node (lf 368657) (lf 140204243271902) (lf 368657) (lf 368657)) (node (lf 7315234859) (lf 11275477032) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 9371950412022486253726)) (node (node (lf 12147990677) (lf 3375401) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (lf 14027432133) (lf 62129454243913)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 138553095848026) (lf 16711622825) (lf 16711622825)) (lf 46734814781461) (lf 68726792429613)) (node (node (lf 125906229469349) (lf 11275378728) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 104576584825608357357961290) (lf 1085498367650955440))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 14630920282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527523827993837576) (lf 1859683)) (node (node (lf 14429905047) (lf 3424565) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 132506789388489)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (node (lf 103916399583387) (lf 139653681234026) (lf 103916399583387) (lf 103916399583387)) (lf 8117540287063797563540) (lf 139104396091565)) (node (node (lf 100616656707747) (lf 15301910628) (lf 100616656707747) (lf 100616656707747)) (lf 4765294659) (lf 999919527894007962) (lf 17114800375)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 12214919222) (lf 128104984289417) (lf 128104984289417)) (lf 46734412161093) (lf 14832803997)) (node (node (lf 1204243) (lf 3260685) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 13422608456) (lf 105015777091735) (lf 105015777091735)) (lf 14027432137) (lf 61030076604459)) (node (node (lf 3422904355) (lf 3506547) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 9076798002144061472918) (lf 140203907735787))) (node (node (node (lf 319495) (lf 16980476124) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 1106022) (lf 129205167038635) (lf 129205167038635)) (lf 8412634141899923931268) (lf 17114587355)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023605) (lf 125358687682646) (lf 66524816023605) (lf 66524816023605)) (lf 14698586323) (lf 68727060930667)) (node (node (lf 55528357437477) (lf 3506557) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 16711885015) (lf 132507192107241))) (node (node (node (lf 1286289) (lf 1148553160883421374) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 12215001142) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 14967054545)) (node (node (lf 7822230220957683957892) (lf 3162411) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 57731273269289)) (node (node (lf 12684894365) (lf 3473755) (lf 12684894365) (lf 12684894365)) (node (lf 33539064487963) (lf 131956697071716) (lf 33539064487963) (lf 33539064487963)) (lf 51132995510293) (lf 139104396091627)) (node (node (lf 8412526037914533249156) (lf 12214902838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 860289795624386718) (lf 104576584825607806998102042) (lf 1007667))) (node (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1187942) (lf 7449485359) (lf 7449485359)) (lf 128106595147973) (lf 6778806307)) (node (node (lf 10805764245) (lf 3359031) (lf 10805764245) (lf 10805764245)) (node (lf 846777897163571348) (lf 139650460008506) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040730831) (lf 128108474212521)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 138555109113976) (lf 855787295844221098) (lf 855787295844221098)) (lf 990910679573102740) (lf 9298240007368016167084)) (node (node (lf 819747502366670982) (lf 15704563818) (lf 819747502366670982) (lf 819747502366670982)) (lf 97322144410151951708749891) (lf 51133398294557) (lf 17114783927)))) (node (node (node (node (lf 1089541) (lf 8389615675) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123400) (lf 1105984) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 5570207763) (lf 3211535) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446953) (lf 11275124776) (lf 62126769446953) (lf 62126769446953)) (lf 12175328513094859710530) (lf 130307766132963)) (node (node (lf 50031738740763) (lf 3457347) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 138551887888456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8855378520966094717072) (lf 109412288176132714901618730)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 66526426882133) (lf 140203907735727))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 16107233392) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 14967038111)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 131953475846196) (lf 3691405347) (lf 3691405347)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 136353804124246) (lf 12416639157) (lf 12416639157)) (lf 14430134467) (lf 59930565189709)) (node (node (lf 88255274378863047984037892) (lf 3441023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956091) (lf 136903762026697) (lf 132507192074417))) (node (node (node (lf 1417349) (lf 8523817073) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 1187904) (lf 12684992683) (lf 12684992683)) (lf 963883583378350214) (lf 14832836769)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (lf 6376005711) (lf 66527500738633)) (node (node (lf 14832607389) (lf 3244383) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124558541550600218) (lf 15704342630) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12544200348022960848916) (lf 130307900350669)) (node (node (lf 56627600613411) (lf 13422862408) (lf 56627600613411) (lf 56627600613411)) (lf 1144019320927797406) (lf 122610245066955) (lf 1666398938913718322))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 16107315312) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 10805747849) (lf 3506487) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 14630469696) (lf 1499191) (lf 1499191)) (lf 14966972615) (lf 136904835670185)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 52232641470535) (lf 1957999)) (node (node (lf 31339370061863) (lf 16644087928) (lf 31339370061863) (lf 31339370061863)) (lf 15235326147) (lf 12839492372788972978204) (lf 8121032761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136905775325369) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678565896) (lf 1105937) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235375299) (lf 121510733455565)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 15772442819)) (node (node (lf 12416458889) (lf 3473723) (lf 12416458889) (lf 12416458889)) (node (lf 34638307581975) (lf 16643981376) (lf 34638307581975) (lf 34638307581975)) (lf 62127843434569) (lf 1117024664621220008)) (node (node (lf 1319069) (lf 3441009) (lf 1319069) (lf 1319069)) (lf 68723839311931) (lf 12617996332616565440534) (lf 62129856897103))) (node (node (node (lf 1122437) (lf 8255266875) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 14362001415) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 52232909938719)) (node (node (lf 10403094675) (lf 3490067) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 120407194837147) (lf 3457353) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 14227914836) (lf 35737953558581) (lf 35737953558581)) (lf 5704933395) (lf 1071986469458690250)) (node (node (lf 8338730055520019054755) (lf 3187075) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 136903762043093) (lf 1080995317913600174))) (node (node (node (lf 13490266249) (lf 140204310388927) (lf 13490266249) (lf 13490266249)) (node (lf 1417261) (lf 17046683655) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 14295408787) (lf 3260709) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 12214337590) (lf 12282405043) (lf 12282405043)) (lf 13758980293) (lf 57731273498697)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 12416622761) (lf 128657491050586) (lf 12416622761) (lf 12416622761)) (lf 1744981) (lf 62129722662989)) (node (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (lf 96114251527134608856825886) (lf 2040025) (lf 1085498367919587504))) (node (node (node (lf 918828892453732484) (lf 8389533761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 14362001425) (lf 12684992677) (lf 12684992677)) (lf 48933166948361) (lf 122060556337312)) (node (node (lf 14429642899) (lf 3309875) (lf 14429642899) (lf 14429642899)) (node (lf 11363464596172608782356) (lf 119859250413626) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 62129453998121)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 131957099724906) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237781) (lf 132507057823949)) (node (node (lf 56628540203047) (lf 14630469637) (lf 56628540203047) (lf 56628540203047)) (lf 4362592305) (lf 999920078253867162) (lf 1859763)))) (node (node (node (node (lf 1204359) (lf 136905708208312) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 12080021511) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 139103053766813)) (node (node (lf 1319057) (lf 3178765) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 102265856147496) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 59930162520101)) (node (node (lf 972878684649324680) (lf 3277119) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437260579666835849238) (lf 117661166649416) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448521) (lf 59930565173323)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 8191327264458147414166) (lf 61030076833839))) (node (node (node (lf 1105927) (lf 8389500989) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 15301640199) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 12913288357382577569822)) (node (node (lf 12013756563) (lf 3277077) (lf 12013756563) (lf 12013756563)) (node (lf 1080961228892078224) (lf 109963242962996) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 102815008776339) (lf 3293515) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (lf 6107586627) (lf 1071985919098699946)) (node (node (lf 29140078338083) (lf 3416479) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022429913244) (lf 1777879) (lf 62129856946257))) (node (node (node (lf 630801) (lf 140204243271870) (lf 630801) (lf 630801)) (node (lf 3288703013) (lf 12080021521) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 14967087321)) (node (node (lf 14295474325) (lf 3408169) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (lf 14832771277) (lf 62129454243881)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (node (lf 1116994424628740264) (lf 139652607492186) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 51133264076869) (lf 110016824881924623630434348)) (node (node (lf 125906229502117) (lf 12080021509) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 104576584825608357357961242) (lf 1085497268139327664))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 15301640209) (lf 1433647) (lf 1433647)) (lf 99135754527527676485877768) (lf 6913040483)) (node (node (lf 118209782145171) (lf 3473717) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447603) (lf 131953878499386) (lf 103916265447603) (lf 103916265447603)) (lf 14027448523) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573217428) (lf 139104127590605)) (node (node (lf 100617059377319) (lf 835589) (lf 100617059377319) (lf 100617059377319)) (lf 5033730115) (lf 1810525) (lf 16712130775)))) (node (node (node (node (lf 1597587) (lf 8523849851) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 12482723847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 16980353229)) (node (node (lf 1543675923) (lf 3293453) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 117659019165736) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 13134568226422340206628)) (node (node (lf 50029859676187) (lf 3440961) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322663) (lf 128656283091016) (lf 135802505322663) (lf 135802505322663)) (lf 132505178579145) (lf 109412288176133265261609034)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 9076798001593970114710) (lf 132507192090831))) (node (node (node (lf 581639) (lf 16980476092) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 15704342535) (lf 102816082649251) (lf 102816082649251)) (lf 8412670170696942895236) (lf 14967070879)) (node (node (lf 29139004465171) (lf 3244315) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 837756402579759250) (lf 3375445) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279119913) (lf 14362132566) (lf 66524279119913) (lf 66524279119913)) (lf 14295916739) (lf 62129722712141)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244535) (lf 14564368585) (lf 132507192107217))) (node (node (node (lf 1417361) (lf 8523849849) (lf 1417361) (lf 1417361)) (node (lf 90673421238059478307651620) (lf 12482723857) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118211393151171) (lf 14967054497)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 66528037642341)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (node (lf 94902964506261946789871642) (lf 136354743648356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12544200349672429731908) (lf 132507057873101)) (node (node (lf 8412526040113757855876) (lf 12483338298) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019321196298414) (lf 122610379350219) (lf 811091))) (node (node (node (lf 1302663) (lf 3293443) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 15704342545) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 7181492323)) (node (node (lf 12416376981) (lf 3408183) (lf 12416376981) (lf 12416376981)) (node (lf 828761849185206420) (lf 13422362688) (lf 828761849185206420) (lf 828761849185206420)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 139654620758136) (lf 855787295844221082) (lf 855787295844221082)) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 819750800968704134) (lf 16107044869) (lf 819750800968704134) (lf 819750800968704134)) (lf 13356277955) (lf 68725718605901) (lf 16577650871)))) (node (node (node (node (lf 73733) (lf 8523833451) (lf 73733) (lf 73733)) (node (lf 8560118009301034107016) (lf 13422362631) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 1812127763) (lf 3244303) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 128654135607336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 128108474425541)) (node (node (lf 50031738707987) (lf 3490115) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 139651399532616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728595) (lf 131407546245323)) (node (node (lf 15235063971) (lf 3449251) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 66526426882121) (lf 140203773485263))) (node (node (node (lf 1630343) (lf 2089087) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 16643981319) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 17114587343)) (node (node (lf 10182836931262867980292) (lf 3359011) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (node (lf 136901614297269) (lf 138552827412566) (lf 136901614297269) (lf 136901614297269)) (lf 14430134419) (lf 59930565189677)) (node (node (lf 99517145063587) (lf 3473791) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 14564368585) (lf 132507191877809))) (node (node (node (lf 1679493) (lf 8523817025) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 13422362641) (lf 15906218155) (lf 15906218155)) (lf 963883583311200390) (lf 14832771233)) (node (node (lf 47832447049751) (lf 3391789) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579221) (lf 12482773050) (lf 31339638579221) (lf 31339638579221)) (lf 7449747535) (lf 66527500738601)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 94905178115550791936065562) (lf 16107044966) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510330785989) (lf 130307900350637)) (node (node (lf 30239724216359) (lf 14227767301) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 122610245066907) (lf 2023651))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 16643981329) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 12416458901) (lf 3522871) (lf 12416458901) (lf 12416458901)) (node (lf 31339772796951) (lf 15301640256) (lf 31339772796951) (lf 31339772796951)) (lf 16040714439) (lf 1117024664621449416)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 47834326425623) (lf 62129856929895)) (node (node (lf 89462576903014139050622984) (lf 16912449541) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624729795) (lf 14832853205) (lf 8120901689))))) (node (node (node (node (node (lf 1204357) (lf 136904835801273) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 1187975) (lf 128104984289447) (lf 128104984289447)) (lf 8338874188302428700867) (lf 139103053766869)) (node (node (lf 401425) (lf 3178761) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 15772442787)) (node (node (lf 14564139169) (lf 3506491) (lf 14564139169) (lf 14564139169)) (node (lf 11437260579666835947558) (lf 16912449600) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12396576851988690042896) (lf 1925227)) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 122610110882003) (lf 62129856897071))) (node (node (node (lf 1220741) (lf 8255135803) (lf 1220741) (lf 1220741)) (node (lf 10994520702001000833058) (lf 14362402902) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 69825364451407)) (node (node (lf 12013707411) (lf 3522835) (lf 12013707411) (lf 12013707411)) (node (lf 797232803100295312) (lf 100067638165556) (lf 797232803100295312) (lf 797232803100295312)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3490121) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 6107619411) (lf 1071986469458690218)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 14564384981) (lf 1144046262788145326))) (node (node (node (lf 7379454313395251101828) (lf 140204310257855) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703019) (lf 17046757502) (lf 3288703019) (lf 3288703019)) (lf 56630151012419) (lf 140202699579599)) (node (node (lf 117108525670547) (lf 3309861) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 109963377180726) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 57731273498665)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 136901614280873) (lf 131956025983066) (lf 136901614280873) (lf 136901614280873)) (lf 48933972369477) (lf 62129722662957)) (node (node (lf 99517413531813) (lf 1187973) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 16711885001) (lf 8892402629997261095088))) (node (node (node (lf 253969) (lf 8121098305) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 14362484822) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877828) (lf 122060287901856)) (node (node (lf 12282224791) (lf 3375413) (lf 12282224791) (lf 12282224791)) (node (lf 11363446580124630417428) (lf 125356808634426) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 66527500509225)) (node (node (lf 6375596055) (lf 3457381) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648939) (lf 136355146301546) (lf 103916399648939) (lf 103916399648939)) (lf 121510330671253) (lf 132507057823917)) (node (node (lf 88858040197222780681601030) (lf 14630821978) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96716463925156082222497824) (lf 999920078253801626) (lf 1728691)))) (node (node (node (node (lf 1335431) (lf 1121531562716496056) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 12080701492) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 14832804045)) (node (node (lf 1450129) (lf 3195149) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 11274813480) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 59930430971941)) (node (node (lf 972878685320429704) (lf 3350935) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11437260579116744491030) (lf 119860189937736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132505178595529) (lf 59930565173291)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 9076798002144061571222) (lf 69826438324303))) (node (node (node (lf 73735) (lf 14020088513050138345532) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 15301927012) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 14967070935)) (node (node (lf 14161240211) (lf 3211543) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 120407194820755) (lf 3539279) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (lf 6107586579) (lf 1941613)) (node (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 136903762043081) (lf 7584211025))) (node (node (node (lf 368669) (lf 140204243140798) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 12080783412) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 14967087313)) (node (node (lf 14295670933) (lf 3457321) (lf 14295670933) (lf 14295670933)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (lf 15906513101) (lf 66527500755017)) (node (node (lf 14832345243) (lf 3391835) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 15301656676) (lf 1531963) (lf 1531963)) (lf 51133264076821) (lf 110016824881924623227781164)) (node (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833775) (lf 104576584825608357357895706) (lf 1007715))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485861384) (lf 7181475939)) (node (node (lf 118209782210711) (lf 3506485) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 136904835899593)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276699) (lf 138554572243056) (lf 105015911276699) (lf 105015911276699)) (lf 972894631594852500) (lf 139104127590573)) (node (node (lf 100617059360931) (lf 1089638) (lf 100617059360931) (lf 100617059360931)) (lf 5570601027) (lf 51133398294605) (lf 16712130743)))) (node (node (node (node (lf 1597603) (lf 8389615723) (lf 1597603) (lf 1597603)) (node (lf 8560081976655523119240) (lf 12483354682) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 16980353181)) (node (node (lf 1812111379) (lf 3326221) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 119858042454056) (lf 35737416622121) (lf 35737416622121)) (lf 58829979607107) (lf 13134550210374361710628)) (node (node (lf 32437539397651) (lf 3522881) (lf 32437539397651) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16174948557) (lf 109412288176133265261609002)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311901) (lf 1777753) (lf 132507192090799))) (node (node (node (lf 1122439) (lf 16980345020) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 15704580202) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 14967038159)) (node (node (lf 46731190509587) (lf 3277083) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557187603) (lf 12080431156) (lf 3557187603) (lf 3557187603)) (lf 6241755211) (lf 108202919607636519910162470)) (node (node (lf 981871590655615122) (lf 3391829) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023593) (lf 128657222615126) (lf 66524816023593) (lf 66524816023593)) (lf 14295916691) (lf 62129722712109)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244527) (lf 16711885013) (lf 132507192107185))) (node (node (node (lf 1679505) (lf 8523849841) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 927851487757353094) (lf 14966988961)) (node (node (lf 30238650327059) (lf 3244331) (lf 30238650327059) (lf 30238650327059)) (node (lf 6863008549520194945170) (lf 136351656640566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8707854109071898132676) (lf 62129454227529)) (node (node (lf 12684861589) (lf 3539291) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558541550665770) (lf 138553766936676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200349672429731860) (lf 132507057873069)) (node (node (lf 1368103) (lf 524293) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 122610379350171) (lf 811059))) (node (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 15704662122) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 6913024067)) (node (node (lf 12416458903) (lf 3424567) (lf 12416458903) (lf 12416458903)) (node (lf 846776247694688404) (lf 14227767360) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 139654889193596) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775721031) (lf 9298226494919463764140)) (node (node (lf 819750800901554310) (lf 16107217008) (lf 819750800901554310) (lf 819750800901554310)) (lf 13624713411) (lf 68725718605853) (lf 1144050661371592886)))) (node (node (node (node (lf 172037) (lf 8523833435) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 13422878792) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 1826911)) (node (node (lf 3422740499) (lf 3260687) (lf 3422740499) (lf 3422740499)) (node (lf 91882494649641645491191824) (lf 131952670539816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206509478091) (lf 128108474425509)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361651826838) (lf 117661971955796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5839167571) (lf 130307900137643)) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 66526426865737) (lf 140203773485231))) (node (node (node (lf 1122313) (lf 8523735135) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56629748359235) (lf 17114587295)) (node (node (lf 10182981046450943836164) (lf 3178789) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 1908841)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (node (lf 12416639145) (lf 139652339056726) (lf 12416639145) (lf 12416639145)) (lf 14698569923) (lf 68726792478797)) (node (node (lf 125905424130211) (lf 1105925) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 16711885013) (lf 132507057856721))) (node (node (node (lf 1417373) (lf 8523751489) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 13422960712) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 122060556402896)) (node (node (lf 10256632915856606773254) (lf 3457325) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33538661834773) (lf 109963645616186) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 57731139051561)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124557991190806554) (lf 16643981414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 121510330785941) (lf 139104127639757)) (node (node (lf 56628003282983) (lf 14228168788) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260913) (lf 122610245001371) (lf 2023635))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 16644186232) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 15772459235)) (node (node (lf 14563942549) (lf 3359035) (lf 14563942549) (lf 14563942549)) (node (lf 31339772698647) (lf 835648) (lf 31339772698647) (lf 31339772698647)) (lf 16040845519) (lf 1117024664621449384)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 12617996333166656897094) (lf 69826572574827)) (node (node (lf 89464347826477860678582308) (lf 16912523388) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161600707) (lf 14832853197) (lf 1693419987324829752))))) (node (node (node (node (node (lf 1335429) (lf 136905708339416) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 11274616839) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 121510733455517)) (node (node (lf 663569) (lf 3211529) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 98967321215016) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 1053967672365564066)) (node (node (lf 828750302433935496) (lf 3522875) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579666835947542) (lf 17046683712) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 12396716465226540220432) (lf 61030211084363)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 122610110881943) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 10994736874783114616866) (lf 14630469639) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 69825364451359)) (node (node (lf 14161191059) (lf 3178773) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 102266661453876) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136309) (lf 131955623329876) (lf 66524279136309) (lf 66524279136309)) (lf 5839151171) (lf 1071986469458493610)) (node (node (lf 29139809902627) (lf 3375485) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 14564384969) (lf 1144045712696787118))) (node (node (node (lf 237585) (lf 140203773386943) (lf 237585) (lf 237585)) (node (lf 3020251173) (lf 11274616849) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 117110136283283) (lf 3227943) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 116560447045686) (lf 12148170915) (lf 12148170915)) (lf 15906480331) (lf 66528037642343)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (lf 48933972369429) (lf 68726792429645)) (node (node (lf 125905692598437) (lf 11274616837) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 1794139) (lf 1085498367919390896))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 14630469649) (lf 15906349229) (lf 15906349229)) (lf 99135754491495030974873608) (lf 120960776274080)) (node (node (lf 14429708439) (lf 3391797) (lf 14429708439) (lf 14429708439)) (node (lf 11363464594523139899412) (lf 12483084346) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648923) (lf 138554169589866) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573217476) (lf 139104396091597)) (node (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 990912328639266970) (lf 135255098540210)))) (node (node (node (node (lf 1597575) (lf 1121531562716496056) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 12214255623) (lf 128105521160357) (lf 128105521160357)) (lf 55531042021443) (lf 16980353237)) (node (node (lf 1712273) (lf 3244301) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 109962437656616) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 59930162274341)) (node (node (lf 972878685320413320) (lf 3375425) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091763) (lf 125357748158536) (lf 105015777091763) (lf 105015777091763)) (lf 16174948559) (lf 59930564976683)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 9076770979996205891734) (lf 69826438324271))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 835591) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 14967070927)) (node (node (lf 7748434236364146507923) (lf 3227927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542185) (lf 119861129461846) (lf 35737953542185) (lf 35737953542185)) (lf 14430150867) (lf 62129722712165)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 14564384969) (lf 111225344864161882050265136))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 12214255633) (lf 7315234853) (lf 7315234853)) (lf 118210990497987) (lf 14967087265)) (node (node (lf 117110136348821) (lf 3522857) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 12214648886) (lf 12282388627) (lf 12282388627)) (lf 14832738501) (lf 66527500754985)) (node (node (lf 10805813397) (lf 3440987) (lf 10805813397) (lf 10805813397)) (node (lf 33539064487979) (lf 128658162139236) (lf 33539064487979) (lf 33539064487979)) (lf 48933972254741) (lf 132507057873125)) (node (node (lf 8412490009117514285188) (lf 12214255621) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 104576584816600607743361050) (lf 1007699))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 835601) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 7896026205551422750854) (lf 3522869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163571364) (lf 138550948364346) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (lf 990909030104334484) (lf 9298240007368016167116)) (node (node (lf 783718705347707014) (lf 15704342533) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644392003) (lf 68725718605909) (lf 17114783959)))) (node (node (node (node (lf 873787397950718084) (lf 8389615707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118005452542083208) (lf 524295) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 3422724115) (lf 3162383) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 125355600674856) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 13134568226422339960868)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16174948553) (lf 109412288167125515646877738)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 48934106603593) (lf 140203907735759))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 16107044871) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172896167501956) (lf 17114587351)) (node (node (lf 46732801122323) (lf 3178785) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 981886983818403986) (lf 3424597) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107974313) (lf 131955757547606) (lf 101717107974313) (lf 101717107974313)) (lf 14698602707) (lf 68726792478821)) (node (node (lf 88253503491431971867082756) (lf 3408255) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244511) (lf 1777877) (lf 132507192074449))) (node (node (node (lf 1286277) (lf 8523849793) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 524305) (lf 11611234469) (lf 11611234469)) (lf 963880284776317062) (lf 14832836817)) (node (node (lf 47830836371475) (lf 3260715) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 62129454227497)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665754) (lf 139653278580836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544182333624451366932) (lf 139104127639781)) (node (node (lf 30239321546787) (lf 1089600) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196232862) (lf 121510733373595) (lf 679987))) (node (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 16107044881) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 14563942551) (lf 3473719) (lf 14563942551) (lf 14563942551)) (node (lf 846777897163456660) (lf 14362001472) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 132506789159081)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 48934106488855) (lf 9298240007367613317292)) (node (node (lf 1384489) (lf 16643981317) (lf 1384489) (lf 1384489)) (lf 14161584323) (lf 68725718556749) (lf 2039929)))) (node (node (node (node (lf 303109) (lf 8523833403) (lf 303109) (lf 303109)) (node (lf 58827831877675) (lf 14227767303) (lf 58827831877675) (lf 58827831877675)) (lf 125907571876035) (lf 52232909938767)) (node (node (lf 82814444134824463330082835) (lf 3293455) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030849709) (lf 136350717116456) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 125909316706469)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6107603027) (lf 131407411765419)) (node (node (lf 12013854883) (lf 3506553) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 14564384981) (lf 1144046262788374734))) (node (node (node (lf 9740061023700435124228) (lf 8523735103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944579064430763) (lf 16912449543) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 10537312403) (lf 3195173) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 62129454243941)) (node (node (lf 2214830101) (lf 3359063) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297257) (lf 125358956118106) (lf 136901614297257) (lf 136901614297257)) (lf 14698569875) (lf 68726792478765)) (node (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 16711885001) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 8389599345) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 14227767313) (lf 12685025453) (lf 12685025453)) (lf 48933166964805) (lf 999920078052524192)) (node (node (lf 10256777031044682629126) (lf 3178801) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140480991253) (lf 116560715481146) (lf 29140480991253) (lf 29140480991253)) (lf 6375989323) (lf 66528037642313)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559987) (lf 16912449638) (lf 105016045559987) (lf 105016045559987)) (lf 117112149942421) (lf 139104127639725)) (node (node (lf 56628540153895) (lf 14362001413) (lf 56628540153895) (lf 56628540153895)) (lf 4362592317) (lf 999920078253867210) (lf 2023603))) (node (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 128107668971721) (lf 15369789635)) (node (node (lf 12416360585) (lf 3391803) (lf 12416360585) (lf 12416360585)) (node (lf 34638307680279) (lf 15704342592) (lf 34638307680279) (lf 34638307680279)) (lf 8781650092566125297862) (lf 1080992018976014504)) (node (node (lf 1297054836638056464) (lf 3342701) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 35738222026797) (lf 12617996333166656897046) (lf 62129856929871)) (node (node (lf 89464347826474012186542088) (lf 17046683653) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235342531) (lf 16980353243) (lf 136905775456473))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad6157830685b3069453a866d0b2a023c04680891a0e1ad439687370d1e1f1c3e58a810ef21bd437b8a7d1062342410981d50d6625ac44189970ffa0b646808a4d14b20cac5288d030b56298428e8a649a030cc452c42d98bd6262c49a81a50aa629843028d0114d2340c4108a4d05b21f62684ca7d14ba24d4683866d0b2a0c843fe8997110625ac358844314ca16942f5859514c2154c28f85ff14d1341e36086c314fa34162e28a5c8d6b25840d28a750cda1a4420386b514ba10542db8a609a070c845c2c2c317093406190806f140a29440fa8327033e2e145264cff8b3e299235ac595011e0234044807100de281437b87c9042a121c10d877903aa10e419086b512d6220c4cb87fd14fa0cfc2d68cfd83ea005422d4cfb86620ac41be82e099f31de44254cf790b62962445c88b009d33d636c8cf3882a1a4261ecc3d0d2121a66758a5c90cf21a44334cf194e233be221857c99db1f2c53c4ceb8d9a29c2674c4150d2225942a94ce7843e088c2e585c9022e046c24a8491174d0eae1fa84c308690ea61d5805d0751339629885e299c720d441986191925325628a8c9499c3133426486a699bf2f9c2564cdd89a6018c30a877499b7133c2174cd9899e10d266bccd7153a2a3c3648a9899af335c37186d116b5335e58a86cb1621335601b803b0b262892669c05300aa023c3ba87ca99a3333c58886dd1531333e36186c5151d2ed63058bb48a1b1e5c28687c8997b170433248e7997a239a62cc5a518b12f765ee87fc98fb054c2698c7c98e316646384ccd8f960a143e04ccb83ce085a664c1e90635248e4c38922998f098c0314cc5868e202a661c347101126ce4af8781110626cc4204cc18d7a1bb46144cbf8f222e7a65ec9ab119532ee4da895e99732ee42be4cb7936a24fa65ac34718b932ce606895e99631af43738c2993d630a44f3490b913a26044854caf8fb632b60e486eb0d5132ae3b48ca9874620ca450c3a507462282653c4430d61329633e87e69947146c2c948a18ece018a43bc06b10ee2282650c38706ad327e4b589b51241320629b8c80993b0c843f5880a99370fcc22a4c998ec6018a467c881119d325e61e8c089853008400f8c28992b1d8c3e54c938ece31f243dc87b11d132463c08c8f8cd61ac2646c66b0d6d322e33587810d7e1aca644c2cb078e0dca643cc7f119531164258c4510992426145807e872f24241cb4c859356239a641c5a70b193206316858c98ff26ac4b04c7d8ed2018a63dcba311912ffe3f58bfe98f31bcc4034c778f0e1aea638c021003a31c263ac50f0f8d31ce216806298e314742ab48cd8fda0b0c19d831890fb21f44664c6f8fb223944da898898db1fbc635c637109931a63b68062989f1fbc6274c67910224f24d4c9ab135131962d4880698c7168c4054c618676202a62fc7eb0b5218dc332858d0b2214e4276880708e6115262ec5a91015316e2d18c598a5e163a62bcba311c931564b086b318a721e44b64c518b4e145c3324c4f8a5e167c626c6370b19311e2988c4698970df41aa4c498c2a018a623c5fb0bc523be44088ee988b191c3cc807e98871d843e54c4185860cdc18d4c3f90fe24ea61ec55712cb25944c38938987724ec61cc95d11d930de4d58934986b0d144064c33978e23aa618c5a9185f1fac4034c2d8c7e164a615c4410d6130a63358694984f248c4c3899c984b16d440348c7932a231a47ec88311f9308e4cb87fc924b21fc4924c218eae20ca60fc5b9100d250e4208943133626e260ec6390cc9306e33987d89833149430f84490af9305e16187ed06760c6a60ac4490ce61e2435848d79302235a609c2b1070e0b82608c2af064a077c17286b7181f2394606c9b512d5302e26780629813105434a4c078cd61a4a602c7e91807170c4054c019042147c3ec4be7898a2f9a5ffc52f0b4616325fec6ab0d5213443b2806297f71aac35484d1085d2fd627d8bf497f308e43954bf78cda1cbc38a4977936a25da5fac28f00fd2fce263825b00c52fc6119837897df0c8c35f87cd0532077c0d986b317db07f44b589b511912fae2ef8be98fba21325f3c4c710612f963f283670bc52f8e1e583c900fd2f863cb884897bf25845eec9ab13312f6e06d80d9172d2f6618286b317af23dc5eac98712e12f4e27b884897a302c42aa4bcf834a1ab25e6c7ef0796191c4284bcb8262178a5e4c5eb10692f1e43e8964978b1f3c20a85970aa52f0e1908bc183be0c125dfc57f0aaa2ee65dc893e977b0dcc3ef884a977721e447382e29773220c4994bb78d5a1a9c37781cc974b000c0da8ba4976b18240314bb387422e6a5d8c7250e56099c2638062975f2e6c4194bad8fd2213244cc1a50345223644c886d809e21b44464bab8ef61aca433c86700052ea605c8ba780062e9602788671346222a5d1c9b511e12e863698692973f1fa4424492f925e23425cec7e9109524be4d1892e97371d7c3ae8062973312a432085de972f07840f18b95800601ac43589a511312e4e44c806a90f721ec4d64b91931226d44cb4b8f87f20fd43914b8d81d2163a5c5c0c70ad92e260dd82f2970f03342b64b85819a0bca5c1c1c90d552e061988ac296ff2b0c5bec33515112dee5bc8ac306622a925bcc32706562aa25bbcb7716a62d7435f8b6a96ef2ddc5a686c716a12dde36086d316b5) (ReplayFast.packedGroup 6 0x25c449f8d150aa602c4203841514da33c4689489b913601aa689ca5d01160224037807114e21e8c22187570cfa160435386ad01a61c0c107810699e31de443f8d1299a7110c2c0486990d233da621c0b119e121a602880551886334c6ad861b0b6621a26adcc671ab629e2621ca690a4a165443c8d611a5e29443f8884914b2219453c85c1188629726b0c05100aa16dc30d4cd394d214942ca87fd132e26d449f857d19a633fa621c779011e023443f8a71088615f44a2898712e21ac435e86c31885357e3b0883298cf023c04686bd18cd35763f7858c9ab71b1c5384d51878e212a43ccd51150221e453e886114b121fe3c88a710ce629d243ccd5b10fe1fa443c8d418b6a202a43ccd5b0fd23544540887f0b6a21fc4038d5d14ca17ec5348d41102e149435e8a5910c629e437a86f30dce29245388a5d14da077c221866b0d6e25b443c898b0fb20abc6628a4c9abb18dc6adca851aa22a046acc85714b1318e3f58c629aaf19ac67e4d55858a0dca6a9c0cd021d3546307887e9a9f1dec6a6c6730d61352e15782e09a930dec39688329a8f0ec44254d1d8872347265dc0b1197533e61d88cf89a8b031c17a4d43819a0d2a65dc4070ad923c60d98c06910732ec478487f90fe18dc4414d3d8e5a1a4269dc553181a24ca69cc1df0d65220e542887f14c2192c3168a690a3e207467b8a7d0fd6202c4038cc5149a34f44418a490dea34ea441ca7114da19ac35e81b31a7229e43798a5d1812257c44189890fb20abc6a0c34114a134fe0ef87d90d66314e629898a9a7b1b9c69dca791a73217452c48f5933623d24b7c99b12dd34de0d982e11866302269ac7d91312220c699c8e512be34c6172854f0d29310e6218a6c99ef33dc5424d2f86562962696c94712ba23e25dfc9411356262a5dcc51d088610542be8bb90aa521fe5308a650a3a18742f5808f0112192c5df887f14fa29642cc8d2f1a5a265c4cc888310f224fc49a857d0aa610e4203848519a62972696c8611a5a2a02697c08b01120c840864d2d811e02343fe86bd10ca29e4633c7cb0ec229c43608a6c90ff02245df808b021a2efc5328a610c3a17ac047808b011201c45028051138a0c841a38a4d02120d041a480b101a229445248a5900260abc43f88070fd229c422d8a8503be122c1df8a5d060a165c47d8c671a2921fe5308a65011e02240388a0500aa27146968a6d086a06cc17288ed10fe24ec68a85971a622972696c51d0dda29745388597088632e665c8d149a1b06cc1744bbf81a62984532851d0c3a17ac047808b0112343453e85990afe2efc49f80b1110624cc4cb810f0aa60c8420387fd0d7a12344344d0d94c217ac30e8d2d149a022c0448051138a3434070834101a2043a686c0d314c2299428e808f011602240368a0500aa271452880ef055e004c050810f06420d245248d0d11f221fc4a3857f0b06165c21c8a5d09161bb421a84849a5b022c0448d2d1a5e29f41a3810e9a5f034c532851d011e022c04485990afe24fc4418933132e154c203810f06420d0c6974d3188b61212697c7fd14921af4372848d14b934b60698a6500da281405880a101de318453e8599177d31863f68c60977f14745df4d2b996e265a694c06f00da0e7463083d09a4f023c04687910ea21f1a692c37b05c1348e2f585ef14d2348631886629a3f14742a94d1d8ef21ac268dc53f026534663bc88489a2f0d144044d158a3a1552689cca714e134464cc87fc97bf2f7c3494d0f8d822e463ec8b910ff930b62ff8834922b1fbc616488191022452685c7870d6134162e18a7c99e3034c0834ced856e0c1a2b1c5bf0dfd04062ca810110f225b44cc8a59034a29d4336808d011229c436087fd06420cd452482130b5617040ea8a6514ba110c35b42d98f0e1aca080ca5905b229242b18a7d19da040468285950db60c843fe8997110624fc047808b10c22a0442d8a850c1e16cc3318a5d0c3a18c4534852519e1104e20986909a13149c4334d05820233b42b982d9149206cc52681a51a09341e1d983069a0b022c044806d140a0334179810705920b0c077410199da0b6452481b3149a262c49a81a514ea165453081011a0a105467f410194ea262c16c8a49036629342b18ced12c229f4530866d0a3a341c0d28d0902022a02684ca610cda1cdc67a8cff8b822972080c10106720bd46858a5099db25842b182d914ca33fc5308a7d14ea19b434485a714ba33d43808cec99fb077c35b4a558cda1ce420b86908ac70b6452481b3149a262c4b08935034a33f452a85630b6229922b1c59514ea341453085b914ba1b7453a866d0d221cb439b8a81106218142b18a6905e614946834d058cda1474683855701620bca52aca750cda201419d8a5114b233b434886dd14ba16e42d68a6114ca147452a4ced811e0234396872f19d9334e2218a7094ab29d433686890b2a02342ab8d0701620bd46848a55073a2a04669886314f133f667e8d049a1b0c240ef8a7083430c6c3f381a103dd342e1ce8a551a13208c15b87d89a0f0ab416287d91046295216cc2d914e125ae336872f0da61a42435c9a510d52236446806a85b325840d28a750cda0b6453c872f0d7e1a444b58a7d1a07219452c496b880e25ac52e8cfd882a16d4530496b811e0234044807100de28142d686f9042a086c243833f19f9)) (q (ReplayFast.packedGroup 6 0x9406842a5811a0a92154c08d05510aae04682aa97eb00ec5fa41f3807207ca077c03701dd10be014842e854f023415341d3804e074a0f8c03903e107d601c81f483df00e40f74435805210d2218c029086110de0148436839f009c0e741d1804e07420e6c0270399067e012819e9b0b130c6c243ab80520eaa6f2c6ef1019378e2e18810983712a42ef498b9356262c60d4de189fa13bc3e44ddf8086122a4bec98712f93776021810e91d3266c4744979935625e26edc229052137663ac872309861a9a6ebc17306e537562928b1c98fb20cc63e88349ba71d4c3aa8062912f225c0354dd184b608f26d5c4431b5535362218d4c84fb09f413d83049b6b36d43574893809e256c4494dcf8c423736292857c9b97055c32f4dc98f8613343e44dc7910e21ae43580029b8b02c41714dc3989220d26e0c6f91b7f17144084dbb8df236ea0cfc0a3029203420cec19f033a0dc26dec043091936ee2e2880c9b73095c1b8490b83c219dc35943c38f061e14035890b078536de11c83708b171f742c54db5834a0b82407c7eb101d36ae6d586b09b671bbc4044daf90aa2caa407c6f90b5a203a6d6c525163d36ae3e985809b4f145c3e44da588521a9a6d1c37906e2052c5d84c998e5a1c923b8c76519311dbe3b780610ee1367e02f805d0ee50f562988605106a33941e9c5df04ce052c5f38062863b0f5403c83d2862b0c743ef831499d3186430b80629893184c6244c6b80be01841d34c458fd2201a5fdcbfb17c700a435545858cd633a2028c7eb00a231e42c28be3188a00dc01c807300ea27045068c1718be31ac68288351066338c39687510ed2324c0ab87611382003451681cf05ea0ab46d54d998652365615b8d1787660c12635c7eb18d5317e37a8d16988b1fac6d68051188a317c3cc85869aeb26ac28f8d2793161f6262fc0510fd636b462f807e99ab19cc5ec4ccf837a1aa2600c1df1aea1ac25f1c7eb1b5a01442b9863f0a6e21344248cbf19aa1e6403f817102ea178c2f485930c12367a2c2c7eb1b5a31e4028857305ae161431f8537109a212466a8be30f3201fc1e781751a4d16163f5893b0b0a30045168c678dce3192600c7eb1b5a014462287eb1b5a01445f18da6921300e4484493b8f22161a2c2c7eb1b5a31e40288d8b1276168c4038da31b4a1af437a837b1b62319c2c28d949277362c3f58dad18f201446d7872d106220cc2f5837b1b3236c46338d95146228745148a351442333c20a851f0dea201c2ca8553127630044ae89909b5f1fac6d68c7900a2369c6d78db18f320f244254daf98ce36ac6ca4dad8c8a2f826d5cd8b146228745148a3514421b0c0294da985421e643e44da78b52369663c8d9910661fac40387b10b0d368e2978ce31b430094014856c98f31fac2d68c789b3f0fec2574d999b3220bc69487eb00a2161c3cb879918ce1e441bd8d9f00b2098c6d0800f146228d43398ccf145a1b9c6cd88070ac2336a667cccf0b0936863f5807f0c8e213462fc16b02ea317a2c2c7eb006e00ec50c8a1d0b0a28226cfcd9902b20b5c1d34d9d836610544b24d9b8dce1aba6ccc7eb0b0e36644184d97879e2132694c7eb0dea3192633c2ad05620abc6cb4c5b84be0e9a2c3c637126916161978d3718b628820d0c2b1055e2b02029c41518021a445e3898e80a31fac2b9805100a602340478d65106220d46338d9b126a212c3e486f5074e15cc6b2883500de01b450287eb1a520f4440285870b0a0b0c0d04d9b8fd63662633c5731aca20d41bd88310e5a1fac1ce8a59149a319c6ccc7b118c9319e6338a6d011e023442587c9078e29c435e86f514a2292415783231b0d365e6cb8d95006e00e46bd8a109b2b01fc5f18d949b2f2854560807f079e3656323884c9b0f06cc6c388f09b2728f403f4d9182ea164a6c7c7e90fde2ce2693cd270b2536362f185e5080212ba6c5c66b0cda2d626c4c14b0bcd321e64381fe98a71f6462986b09133226460348979346225a6c3cc3305c136161fa84ae9b071ac465986909b0300940aa8c92977f1f645df857c914327a44508ab29aff0094014856e81bb01ac06e889d130222c26bec2b105c125962a989650d2935ee1e3831e9af334bc2be4d7783be0c9435c8d7597ae0c126b9c6bf0d2124de4cd89369ae30b2c3f349639336258a6b3cd67137535be0d98c109acb35945324d6d8ce61e1c69c4d6b85ea293247dc91711f535a633e86a69acf2f543584d6590f2023c04585ab0cc91c8639083789ac717fc02a4d618886356e2be86b11a5f2f544a24d2788aa004c00a83ff1a270b543f34d05873a0f4202ac05510f2340e047808b0cc926164c3898499e31b246534ceb8fde1622633c761011e023437387ca987314bc2c4405580aa16ac5324bdd927630e417149358fde2122434cbdd12690406397893e80ab3414534887900a201542f588690c422a142db81010c35310e37487ca927f19b4349430386061ae2080c93f10921fc45288a71020225c663386c714f104060808d0314f125861838bdb060904062ca808f011a349c3e38a750e5a1d843398a6d02021a4c4b089ab133234bc3fe493f94c214942ca808b0112170452e8ceb127e0c8452c886514f233c4538896d12e2110c4d58987126a251468a8c430b0124fe52e8ceb0fee1ff44cc899d132e26ac4c389b5126a) (q (ReplayFast.packedGroup 6 0xac41c28e7b81720b8a73cc00f001600e273bc67d0eb61ab26c4c78716bd1a5e0d9869687a720d441883d30bc50f5630288351062099c2988d7f07aa36243ab876b00c6052c0aa85e70ade39d627a8d849b13181441a883104ce14c46bf83d51b1205540318be70bce028c6f94d8984ce14c43028d7f0ad615bc2dc84d10862018c1fa8d889ce719dc5ca454985ca1f4c2a486949ce3315c5044e6f926e154a736c5210a46219a735c66b15f939a61838a889cb7396c48d8e678a5a21ba3a5c74b009e25fa5c6c7f3171930be2d18c2e9ccb29bc517888c9cc71b3c5a64e61836632ee63f8c850d2a32ec1724e5f8a5e169472ec0e90b19396e33c8e598a56246a72bc1dd03b22e5272ac5a50acd394e35586a704ca0732728c7610f81393e0d782e09c9b1d5c7268ce9106139363b6867d1066098c12c86ad0e4a1ca421284f719bd392e480894f19ce0d52724c67d0eae1aa4418883304c633a2723c6e70d5139161e083069c872d3c3398b4c9c832d3c3c38b4c9c7f1e1c5ae4e3b817a21c4455437f8fda38ea129c1b106fe0a5c10f82529c7b1fb42de8e3b8682202a71cc787156938de08d8ba694d30ecc583491d89ae225a20cca69001e002c006894a80071064001891c9c6b23ec1824e338cd62ad2718c2b1123538be48b897719ce1c52129c73b04a538b61a088089c57207c4128b4a89c313845c948af915e226a714cbe7080a134426788308933126443789289c4f19ac48d4e258a4a15fa711ce23066a0cc45434e23951a0ccc5544e219c420cb41998aa49c432a1c1938a8894130df45044e1f903e20745714e1d856e0c1270dc22b0e4d38663228647001d385e27784f90915385611c8da29c272ba457f83b306ad384656887371599383e0b981349c1b1dc40318e0b885a1ab2704c289051a068a703c2391ba61c92702cdd30e45380e03e84f50e56279411d4e01903220545744dff807600dc2c74dfd89f2116a6fdc817102a2d0a16cc67305b137e61dc83c1158537c66f88df796d21cdc5ab4df58ef61c4a6f9c173026537c65b48deb16ad37be6c587370d2137b64c4895b1bd719b43484a45948a2d8c39b8b5097c7009c5f14d5796ae2a8c5b08d5715b137a6013802505e5379e3428dd9858e1f9a6c3c81910262bc2693c5330d061f9a648c42709092ee60bb80ee8dc31b5c3708b52808b02240224a458e621d045a74a41800a001c16a4a3d959a28645524a398ada055c2b34a35902e20645714a3184aa1c92510c3f508422882508c01105922842516c05f026528a6013802505ed289648d86b70af60c22510c72313ca1dda4e0c199138128761a08aa4943306cc6094a1586822b32508c0c7141b0bcc1788263039d2826158832f140b06cc1704a03895610124fec6ed10192796391825b0e55270612b81cc937b06c460349b58d8a361a4d5c5971771269635f8c90802f27d400b49a393c2268a4cdc9dd133526564eb8994932727444c9499193fa26424c7c9f9131d2636500898c931327c44c4498793b2261a4c0c9cd130125764f6895c92b727a44ad49539392254a4a6c9d31299252e4f2894a80ff271403f4947938a251a496c9c3125900d60118034805726fc015490d80322432022c0230089006e040801a807f020401f401b805a006a01fc02d007d01fe4e0807e801f003c03f400d801a01fa005c00b00fd005e51c80169347289400b499b9442005a4caca19002d264e50880169323290400b498f947a005a4c6ca45002d262651a8016930f287400b4981941a005a4aeca31002d256e516801692a7282400b494d942a005a4a5ca29002d251e5028016925b280c00b407580ea005a039c073002d00ee01d8016807300e400b4035806a005a015c02b002d24364de801680ef01dc00b4037806e005a027c90d009d000e486800280d7256c035487392b621ca495c95b125522464c0889090eb260443a4871930221c2461c981118521be4ca886e9183265446048af932a22ba454c995115122264ca8888924f269449348d3934a234a45fc9a5117d23464d188d09177266c45d491b9356349a44ec9ab113924664d5894c91ff26ac47f48a5936a22920cac9b50329245e4da894a813f245c04f4907922e241a44fc95d113d22564ae889491c725744a948dd92ba251a1f8c98707e1094e4c382528fb3264c3ec48db93221f6245dc98d0fb122964c487d89147263c3ec44e9925a13a21f8c91907e1227e48d83f08583238c160425391ba094a44ec8db04a5065645d8194813f229404f48959146027a035c89f00d5224644e806a809f2254027488f911e013a43ac891009d000e43a800290e721cc001487190e2000a437c86f00052fe63428bf899cf208c67340538cda014a1e1c781078534de36e8d369b0719ac6c145858d8616125edc02f17b52e5e0188b9698fb022c63e4dc18cfa3762450c761114131de3398c769b770d246e048f1869236ea282c6c511e1037e01780de853b021414e429b810a0a6a0bfc08302fd02f600e80bc836f007c0db41b9803e06e20f2c03103c9112e019844a8833008420c4041810e141200dc01b008100fe00d803e8a0f021c28340bb803a02ea64dc03b1935336e0148cda99b300a466c445b8076116a22bc03b08ad116601d845888ab00ec22a4433805210ca022c03500891466047851881a3) (ReplayFast.packedGroup 6 0x7ee7b48b5716ea040420387ed15b20abc16b8b610fd62cf440088030fba1f6c19081fb1636110c58383491546077c3688dc512da25cc61b854d124a2374596851d0b2e3b6e68f84650afa17ac280861d0cb9371635c86b70ef219cc5b4874f1db515361c889a9190a3d746e241fb960e1fac59e81011ed22d5c2158b2d0a3a107c2148b75080e1fb456c82af05ae2d8440088030fbe1f6c1908a8514020e441a48aa303be3dac05880b91eda06944e082e111d623942a6887d1746090c14b8309060a018c0fd80d307620ecc01e8af10212051c1bc4f6d950a28043548bfd0e9e2da440a8673117626b441685eb0a2e1f360c186668a9b14745418a4313fe23ac47288ed11d22f545d18cb7187e26b4184830501b60eec2a685530bd617dc4368b930a2e112432e861d0af915362bb854d105a1f3440a85170d762da43bc874f0f813dae1908b3d0a3a0b8c4768c3f0ab217ac28b86670cba040c6fe848a9ed3040420387ed0fd62cf419083491e113d9e28b848a9ecb0fcc22d4f638a2e199a7aec5eb105a205c2fd8b4a9e132d84335868915b20abc5418a431546077c0d986c51d82257c4b48c0d1746233c6ab86b3061207fc221844904fa036c78441018fda2b6415782d716c220043ef87db064204045ba834915462c1c0ef8f6307220b8447588e510fa2f545d1830507620ecc5788f5d16ae19ac4da86c50e5a1d040fe86b316de0a4c3bc87c29ebb1aac72981c113820dc41bc8a6982960eba080c7ed15b20abc5b087eb167a200440187db06420d2455181df1ec604045788f5d0e5a29a441a8f6516ae26d41be8b069ecb2a14500876d18423a943b08ce916d22d2c7158b6f165a19cc28f891b0d961dec7afc96d0d6529a60ef82af06f60b844728ba314d20c127aecaa31ec62d8456c81df055e20cc353837b16ae0b8436288eb10fa2f540ff8f5f1aad04065428a01020220cc418839f189104061a48aa30fda2b641578b6106422a14500872d02020dec1d089b518d22d5a080c3490fb61f74401880105ae2d843f58b3d0fda1f7c1908a85140220d47ae8f65165a2d5c51c8ce3175e2dbc0808b689ebb17ac396851d15b20abc16b8b61150a280455181df1ec63d945ab866b0d8a14144af896712d230344528c3f119e355c5e281ff08723d727b2c6ab18d227040a683769ec706940d98f6297770c1c5dd88f29ec71aac5ab4f618fbe0dcc1bc8259075d3d7e21c84431ebb00f42448b1a9eb70dcc12c837887870abc35f866b0a0a26d40ef895f072230345d186b306120c140b183c298ab218c58341018ef61afc336834706920d0455f8aa315b204040ef8c549eb33034359418d84e606341124f579aaa0ddc1438dd09eab07243544f538cda3c640804f51860e09e41de88969e9f1f541704f4d878e0dc27a5c4150a3e3d2678c8690974b06b45d24f478ce20acc48d4c3b85c630ec2aa4279860e09e41844c738ad615b40ac8c729e8b2da45b08bab8ce62eaa7a1c00d001e00da7a0c025005215c279fc58f09f2326a79ec66b13d93cee1728f3998663b0279bc62116613cd628f85ca9d0316647404f338312091c1134f318da62a5a797c27717253cb608d811701793cae2ab8f29987e236a793c51d15213c9613383a69e4711c41f984309e4314c42fd856a9e3f1b5c0804f1d86f635f2080c1b302013c6e31c86351cf13c665e388a29e2f06cc0ff4d658116023c6b2866298d31dac6344e959d2a06cc5354f15829e199a681c41108c921e643c8d029e27009401489dd0c1e15c243cc08b011e21e43334f118c1e3c3e297856a9e1b183c41a4f0b806600bc2c04f09912e0a76442801a84db080c0ff826d05393ace2ff862d0cc10e1615883851d653c1e39786909e0b17b42a94f0386660cbc5814f0194122cfa77fc42b0d4d3bf615f83569df7077c70e4ef98cee07643594edb9db61c9277bc3f51deb130c2184ef3971e10ba778c51f0aa53bbe21d8ee49ddb024c06f426f84de0802775c5310c0a15aa4fec5c513f93ba626185e69dcf1aa435686ed085d3b96293857c9ccb27ac7324ee38a4a246a48fc51d0af9112e48f844a9be737cc2f34ed39da6177a770c74f0d4d3b7e3568edd93821ca276dc9c10d513b665b2866d16a53b5e10e83549dab05cc0574ed382e6179a768c757106d3b3e1fd84f308a93b363ab86ac9d9700fc2354e45856e3912764c6e90d5111b6208846c949b2934005800f001a2602763c6cf16813b1607487f306313b0e0af809b023d3b0633586c50d293afe00689529d7b00344c74def8e0a37ba71fce3f16c93aee21586ae9cbf1fcc72f4eb98856159a75bc1a7174d3ad621285669b8b37142b54eb381720b9a758c523016e1552757cc8b1d5b2f544514eab8cd634da754c4e50af9103644b840d17253a9e55c878115693a9641a88330eda2ed2751c41508d11036445840d10d53a86338866f10d538b63f68e2c9d3f19f43544e898b8a3a2274ec51d16793a6e58383b315b12f765ee8d149d3322944af86929d2f2f1c3494e9581020214101427184e209ec0fe440d8a4210342a94e5d8fe63972749c5530cd2101c3564e91936a2bf2747c3a710693a36580878115f93a2e4f487570ec227c43be89f49d131bb44034e878b620dfa742c5210cf222ea741c685045e1c92740c51d0afd39fe28e88ba9cfb)))) (q (q (ReplayFast.packedGroup 6 0x1f8c5f189e90d820ab40148023114622947a48bd5132e1ac43fe843908be121c4c34f91860a077c4f64f8f8a2e12327bcc85b14012f9636089ec94832f944eb87df1ef228047c28f6b1f1a01fc6d883cd14813e3631d8be09ed700940118f6a9f0b1f7c4574f798012001c00282d51eb3216c4c74be597ca2804600c009000e001416a898f10b6275a5f2cf590c6e3d645f282c313a20024003800505aa263c3ef82ad0fca1f8c0118027109a21243bc87990f2e1e444ae81f500fe27c40ba867313ae16342c9832b0872115423a8be3042e27a44a986c118013d663ef802500463d6442688490f321e5c03f8f6b82d605d40834f598586009401180051772042c329c653020d35fe3cc879700fd2f9616189d1058a274c3ef83b107822804457c84b109a1e643cb863d00fd0b5645782d50fbe3172457c8af068e2732457c2d50fbe3194002800700122f944c882d51ed60ab43f1805b004e1af47ac89e91dce1bbc373875712ba254c00b89f10ce61dec7bc89d7115e3e147438992915f002400380051eb227a437789530dce005c4eb829905aa15cc7bc895d17ca26443f1802700b63dac773875713e21dec339872d1afe276435e89dd055a270c4df80b70b620dfc4e881df0d6625d44b788fb13060c2418287af02c6037c1dd8503115d3e160ef86b312da25d464288fb05c60f7c1824f798012001c002832f13293d666bf89d905aa3dac4ee84150d7a0014003800917ca264415689d71f0a3de44fa80511f161bd4500837b06fa25744a98833129a19ac0d9875105963b044f889d112be1e1c0ef8f589ef30b547bc87df1f1316c47bfc34910153de63d48d7f0d121bfa6bfc6bd000a001c0048be513220b543ef82ad0b5a1bb437c86f3101627a44a9895d002e0c840d98d7f12d21414396883306f63e2417089d111d6077c4eb887d053207f26bfc321119e0d044eb89d10532077c0fe4be5855a0024003800517ca3e146bf89870dda1be437989e912a6257400b87411efe26d26bfcd7f0fbe0024003800510163de47bfc39113293de616a8f6b13ba3dfc4f48f8517ca0ab47bc8f7f08ba2f941a486fe9eff2f940048007000a1b9c7bf80169f0b35fc1908eae9aff16a416a4be598620b52514c5bf100d0b560038005001228a44c08d7f13ba2f9416a89910fbe0ab42e189d70722201c7c58f85002d3e2e3738f7913d13e16003800500120b544c88f7f90c6275a757c7df101528a616a8a289aff1f942da8da097cb0c847c242d58fbe0b54601430f8886353a16aceaf106a0dec418872d0fca35fc4f082ad0012001c002832105d6260416a894b061e27a41a48f7f12a50b565f28eaf106a001400382eb1f120b541b389d70fca0024418805b0c62179c3178a01095e1d447c1c85d002d2f9600280071d5e20d41758f8905aa00247c18be512953e26175805900ae0b2c1d34f838642001c00280091d5e20d41758981055a0dec3f28d7f13c20c3c4f4834912a620c43968f7f936a27b2757c9e10fbe002400380050c1e17fc4ee894b1f0a0c3c4f48f83130e16fc40386f30df2257400b89531d5e00a401180090c9a37f42424eaf8a3a0d0433582ad13a2077c7bf8a01103a3aba7bfcf7f068e29027c1c7df1f063e1e2e188069f07278430789dd000a002400385ff12963e1418789e90bd63e1c30e8f829f0f3e1435e85eb13c2183c4ee80050012001c2ff894b061e27a43ef89ed0a3a165c20a855312663034335844313561ac4310877910922802187c32113ba14743ef82ad0fc600a4004800700b600140138ee70d561bb437786e70eae1af44ec895d12a6005c4f88597088619cc3bd8d5b0c3a1884500884d07620c3c60089d09f0b1f7c6014f83935627b27c0c7571dcd3dfe3ef884d13ae2e7c14783b10ef20ab43f1805900520024003805b000a009c16282cb07960d7c4c089d100fe20cc19187970f3625744f887730ce61aac37686ef0d7a27644a9844318013df642a80169ef71be44064f798012001c00286f50de625744a98eab13b128a602c8057058a0d1c1d68a289eef02e47bac417081e2e9a7b9c8a5134d3dc63398d5a9edf13d42f34f6d939a0b144a64f6b8fca168c6d04f4588aa164a787c59f1e1d24fe0da893e8eb71d6c3ac80629e13077c33a830901b221ba779c3471db70334178477580be01743ba4e498b0234be69786b69b831bcc2464c0b888e11245ca480387460e9403141fb906620c41d183a5181504065b087ed15b21fac59e880110061f6c1908a8514020abc080840703f60d2455181df1c922cb428e8f0916ae370458d84291db62da43398cc718d21d845b786cb1e8a25b448d882116963a9441183a115e1331e41988310d5205646634edb8eae308441886a904c631226e0cb2d080e117422186d11db61adc35c86730ef22da46e087571de53b6e2cb851d12da25cc61b892511ba3b6a724cb6115b22a8c0ef8407055e2a145008a69169614947848b571c9210ac5b48b1b0ce6208422186d112363da64b686b69b8b0e7c1d08dc49ebb23ec3ec4dc599d2018c268883094d30f54302883510620e7c1d084d100c507ee3ed8f6916ae20040fd872d0d5206945ba87ed15b20abc16b8b610fbe0c841a48aa313822c1c0ef839105c223945d1830507620ecc578837906e2098c53441fb96ea07ec2a6cc5516dd) (q (ReplayFast.packedGroup 6 0x268c7ac807d1402002400380051f0631e422a42d5851e0f6202cc0050012001c00c89a30b56009478889d1055e1fbc31b8849109a15f41478059131e0b541a580f501ce3ed4332434b8b5627140128023021216440c08bf485ab0014004800713ae3dac6bf805b90ca005a02cc009000e016c0028027180a0d2416a8952803327441578009000e016c00280270ae6368400c85c31f7e0d244a9805914021fa41a5857d0a820b5616a86691e7a3e544f48f81131115064e882af0032002400285730b863efc1a4805914020d2c3f488071b4227744eb832304e600a401280230c622ee42a081090fce193c32a8dfd1f6620c42428f8b0d321bfa2bec9d713a209cc02b8009000e00141d883b3109a212c4a6863b0c7a18c470744d9846e0f241bc42d58b861fa440386bd10921de416a89ec8697002400380051322275c1c8801900b228043f485c31b4227744e882af0646218c4fa829b9f16201a02cc009000e00144eb8059035f215c4c8405993ae27441df8009000e001400c85730b863efc1a489531b42277428e82af0646016c013805912962074310895d03be0c1447988f5123626e4334866b108227a47458ee680b300644eb89d1077e002400380050ae6170c7df834912a60abc1918f910bfe20c47d98009000e00144798c8505c206cc4f487611f0500666d089dd13a20abc4eb83230012001c002898f0b3201642e084bb0ffa265c5d181ab00320eec493830483570abc19183bd01b60c1a00cc9d713a20c8c1578da113ba00240038005131e166402c85c109761ff44cc8c85071e265c65b899d1246276428e82d7138626fc01280230356221c5c9843f0afa160426c80d301b211942358411081200fc0fb834b020e196400c8fb105c100664e189bf003206bc75b41ab93ae274419182af1b4227740048007000a263c2cc80590b8212ec3fe8999190a0e3c4cb8cb7133a248c4ec851d138626fc00c829b110a222444b843f0afa160426c80d908ca1044204888f10d60e340d582e0871f0e3c73d429b8b321ff44cc8c37138600240038019000a0a6c1bd8391071a264443684111792347a25dc9d90d9a27b214dc5990ffa26644ce8c8512460b8c17080b7138626fc00c84bb10d6069c0d5803f053512ee4e18019081210ec68f846508d212ec7d4803e88db18a421f857c853721b44f8846c849705f4084405985ae15cc7df834b03ee36844ee8009000e00144c785990a3a274415789d70646219442d886113ea28044c88f4113b23e3c0be81811afe3ee41d88e8f1092257477187fd1332265c4d08c8517462204183830501b6078c02c8835106617ac39687610b0a27a202cc3b105ae275c4e189bf00b2015c1bd83a705c20f941e4824b053601fc48e88de9d1f016402b88450c9e396c7474fb98012001c002884b109e3b8c30e895d0ffa34ac6774f8f804a008c0038005004e04240778bb900f205d4332884f03ea1edc3dd82149edb002400380051eda1b644fa89871e8300a401186f71f1d36860048007000a150c2db8f9f13223d042fd894b102e14946d085731f7e3d042f589d7072227441578323005200240038005004e1f8443089f91f720b841a48953036627a435586e71f83218c00b4fbf804a008c0028fbd8216043c7ddc16901dd3ee60148009000e001401388e511d222944d6882d0e5a1ab47dbc9e90cd6257272dcf8d1b6201fc1e58e5a9f6b13c403f4e0f9c1e01fc14483789f67002400380051f630dec1c8883513213ebe3798f7c9ebf077c7af4fad8fb6201a7d5c6f310213ea60d7886c9f4f1e3444b4fa58d9e27b204ac09502393e8e37586ae9f4314c42b74f9f800a0024003899b0b6e3c4a7cec5a30a5e36827cdc66b177d3e66429898e9f2f1f744054f958ce627b27c9c3eb092d3e1642f80169ef31f744244f6d8d8e27b2771c009000e00143ed8ee312b93d4e32185de9dc700a401386bd0d821aac4f44e5b8c7a213236bc6d71ea52f963658be497b322944cb42d583be2f641398321064a37a44e642738012001c00282d5131e09cc00b8c0190ca26525f2c77b0ce634fa5f1c51f0aa929062cc8d1493e312e425d8d1e93c305140a08d14924f078c4f643ed8c622132175c1b5071a0b82139c27313ae29041908009000e001416a898f0fbe30045008849124e27a41758be517c50bae4cc892713d209cc3ef8c01140221244eb8009000e001416a898f055a218417589910ea218dc31889f113c2252c33683ec97c70024003800505aa263c3fe88610b2a264478986370b322782493c9d70012001c00282d5131e1f8c01480270d5a1d8426ec8611321117e1df830484e7275c0048007000a0b544c78f7914820c8413982ea87db208477142eb93ae29040048007000a0b544c7805900ae21844c888331f0a0bac1af83a684e71e643cb807f02b61e444f88009000a001c4ae867305aa263c3bc87e30046009c39687b10f661ed45f189e90d823e4c3fe8999133a31fc5ea8ded180e1acc0ea821512a609cc0d988231ed909ce0048007000a0b544c787e317c627a436086731f261ff44ce8bd50d66266463f8c07030e1ac44bc82ad138626fc00c845f0e2a1c4c1f6827309ba12cc5c9889b124e396c24b4f938012001c00282d5131e1f940148025004616542b6848d13ba16744ec445f8012001c00282d5131e) (ReplayFast.packedGroup 6 0x356c358861d12da25cc5ea8663186e26a44bc834b11ba26742f580550aa61c5438985810ffa155441685c7082210240c8834f09be125c0498d0105f624ac1604bcb8f5a1ae2273c4e71d51270e29f8bca92e3070c17a4071880e1a9a037c4ab0bbd01b67b68a7d19ee3dac532806d00de01c46b189c3083214947b68a7d011e022c331861d10f229c44b88f6f14da1d843ab8a7914ea19cc3bd8f1b19fd3dbe43c85b714e219ac532806d00de01c46b189c3083214947b68a7d1ed61cb4047808b0cc6187443c859514c2170452e8cef1aca33d27b6c5c310f13dae6b1883087ff0ffc22a4f5987fe116a7a1c31f040e0c627a0c13106ed3cf639b86929e37166c6b04f138a3a358277dc3f9086933ce36a8cf29deb04c42f34ee5864a26d26b2cc7f1281299653286371ac93b8e066856a9d9b122c7b2848c9d6f1fb437a833f10113a961ce82c506e13a3e39787129d172e3c77a4007800e0c6a73dc2390e51393e17982ef02aa393a73cc2c505de399e1cc839b00c5396e163868105e60bbc35486ab02aa1344727c26700c5393616882d3132538d63ed87249c5f1f7c1b9837902b209640314cf38e5e33ca70ac53f0a7a264a707c4d302b2018a706c52b1ccd381e1628eda9c0b37a430a89f913ba37fe1cf88329bd320d441883a113b9374e28f859d172137164e483a51069370e4b188e91b473d3c34a4da18a2e16cc32e44138e8e104a6bfc8211c5d2946528800d0016003c4c94d219a2e2c1442d8b749a2f214c4308b0699fb2c145778d1715ad33a629182b910dd338e2988f6f19c933761578f9a998f0abc191830499271dec55b4c7d96663bec5704c3d88f6336a1f4c415187907ee1f48ee4800b00140fd4a69800a29a2639c0051b89200e002880298d3001478d4c49800a3d0a601c00518d11d6e002875a975f00145d74c01800a331a5fec00518e50f4e00283d297e700147524bc9800a39e25dbc0051c192ed60028e4c976700147034bb1800a385203ac00500e92e960028e0480e700140394037800a00da03bc00500ed00e60028038973700146ff403b800a00ea514c00518f928060028ce88ee300143b849f9800a31224fac0051b4527b60028dd293d3001467149e1800a33724eec005192527660028bb493af00145f949d3800a2ff24e8c005176d018e0028062939b00145d849c9800a2e6a4e2c0051765270e047808b1a410f0e19283c2937f13442184947898612b2493c14b02652476307883091bf095c11d48af829a04d2450c005128e2e6c1d2875f1b85138e20b840f17490ba62c084e30afd061e0ee82710d6501fe0d881a9174d009e28e85570366009c20782e505d21f5415a89e10d2621bc128888e8053001401c8037055a0abc1588993129a1fc46bd4027835a0acc17240198de628a2004c5bf06fd001e0138318800b00640048007000a00a44c7807f0fe2280442d899480ff002400380050052263c0c389f513ae216c5008f8d00fe22ba32cc5c306fd0a5e14b81b103f918a61be82b11369137629284dc8afb102c337869480ff01fc00c44dd8c4215fa01fc885007d12ee3cd8848853714742c042738bbe13f4391407f879a0f3c03f41878012001c0028c00805300641a080190fda300a013c28b03dd00960c7818705c1008e33e8ecc803300a44e88009000e00142be898f0046165414d8019139a275c1398025004e2184179899109ba274c1a185c112a612ec3fe899717463bec4ae45238576148c48d40298012001c00280288afb00644e68273004a009c1a382f2804700644e689d713a20024003800500460adc4a684dd1322218c42b886113ea28044fc87e91cb513761398025004e0e7417a40238012001c0028023005300a44c789d113ae0ecc4a68019139a09cc012802705ea0e7426e434b902a262a014c9d113ae0efc50087e90af9008e00c89cd04e6009401382f300460d1c4fc4023803227341398025004e0a6c17a89d7138a00a40048007000a216c4308865140226444fa8f1300460d2c3fe86bd1f4a27247b689e911421aba1a5c29b000a001c0048273004a009c00c89cd05e627444cb8ba3060a25740ef83431391008e0048007000a16644d180230fde18dc6bf8848853700644e68273064237a2125c51f0bde15520d7c0d3049501661c68e4e80af23040dc401993a20abc4eb83230012001c0028019134616ac02b89910722016450087ef10c2218c4fc89f51f3a0a6c4ee40238b560094011818101ce042202cc9d7000a001c00481af00af016450080050012001c00c89a300ae18b44a5881d1f3e147c4eb89d1077e16ac157832310b627e43f5880b06920d2c4a9895d0a831f640ef8e3480af275c02c8a01000a002400380191346015c3f58f5880af275c4e8805914020efc0028009000e00644d185ab055e0c8c02b80d3060e23dc5ea85410b1210e44ae8f5904e60024003800510160d2440387e712a61af43348cfc8a83274415780591402275c19183bf00ae034c18388f3000a00240038019134616ac28d85371296207448d834b8012001c002885b10ba27e44fa88070dce3eda02bc05914023e7c0028009000e00644d185ab13a20abc4eb832304e6015c0128023021232042c88181026a0d2c1ec885b10ba27e44fa88071f160dec1be837312990d2e02c8a01000a002400389d70032))) (q (ReplayFast.packedGroup 6 0x39e2702c0551c0937a602a8de89cb7015472d400580aa0012534c05514d131ce02a8c72900701544014c6980aa31a2601c05518051d6e02a875a975f01545d74c0180aa30025fec05517f90f4e02a83d297e701545f943d580aa0f525dbc055176d2ed602a8bb4976701545d94bb180aa2ec25d2c0551749003602a800c80170154005400f80aa003a70cc0551c31280602a8a008ee301543b849f980aa27e24fac05513e927b602a89ec9b0301546c049e980aa27a24f0c05513c1277602a89dc93b301544ec49d780aa275a4e9c05513a52fd602a8bf480c7015403149cd80aa27324e4c0551391271602a89c4915f0ddc1b88171115d094636081b5180e094417050358cd61b0434850338ea21c9a303c0550c0e180c03150318a5e16942b6502f819a05440a98edb0fca15aa669c59b19a53cf63368f3ca05b099417a4ebd80aa003c75e4d9380aa19043218d92a057212c754831e9eab01540e48f550d5613447275029981a2e8c80087d506113ae63ed87dd1d71409e330866509961462812cd4f17ae0c1a239c63718da24d414783d11f5205ac2c884730cc9399e02a8e66a047098c0ac83aca043099c13282f69f3b01544e487249d7f01540078ebe9baf13dc272c5370bd221fc2ef83dd829a3e721cbc85f10c22c02126c1791bad061e19281df0d8a19ac0d9869512be25a46068ba3119e23bc1a786b7060a0c240c381fd05c20b942728163049a0f740a08897072d31362d48c4ca03f15ac2b785b30861407602a860d0c22018a03fc7d100fd406e42e8b04a033180c2f35017a02e2dd440b8b4aa02f204c40e8b48a02b2db44098b6e91430154005800f1141404e3948723051208ea808c055001a002c007894ca01301546e29009074627e2806c723201a1c9a807c32b12c14036342900b850e08ea804c0551b8a18545d74dc580aa3714418500795fe216c5b24d219a422dc2802cadb10b62bb2801c0550ec236946004eb980aa10ac75c86a70d5628e4269826500c540060ef86d10d6d3b563f187e102ee3b5208ac015094e08f205ac0550946018c30081230bc5027e436886b016a045404f4fff85a60b444c04f9d82de3e727fec59d0db210542324ffb828e198a7fcc12906ed3fde22885889aeb0adc4128d749feb234444540958b9e17240b080949fe71bdc3e54ff1853e1f1a7f7c66d17213fb615b8b909fd718d431c8a4c9fd31cb428087c09fcf0d246ee4fe58a3219727f1c857157d3f8612a82a49fbf16a42c44fdd90ae2aa27dfc4151f7d3f6e1e08fd992363f5e4db88409fab38e455f4fd388863f463c38d829c7338e455b4fcf882a165c28e866b19de3f2c4a04fcd882a165c28e866b08861b0c7e5894112da33bc41e86b09f9731fc61b86911052154a7e4c7371b053f1e1f98cd89f8b10547e1c4431f7f1b0c6c14fb98a3a165c2c24fb78de616fc2414fb5954e0adc5524fb3898a12ba683c3231a0d28f651e8a889f630c8c1978a889f5305d41e84fa58bd2177c0a681329f3f2bac3a08ae49f3b02a40994f1180aa213478888489f371b0c35f8b14989301540058c489ae719ac6b94c939572324c55a4f9590423e467568d4e9f1f07ac18b4f8b82aa0eba7b7c3cd1edd3e0632284ba9edf1e744254f6d851e1e8a7b5cc6f14113d3602a800d001e002c4c84f1b8912122c26484349e2305d45fa4ecb96622bdc59b8a9307221d0419789b49d530a345e44ce981da16325e4c055179124fe39d893e8f4301540a480628f3f1e7c03e87a080ff1f54674401f803e01fa271c01f09c5302e0198c0a9caf00c472b4e8f8d9a3c6a047c3f9011d39ee3368e8e8c530cbc3144059865e01624dec6c51379380e27e8e029a1719cc6854d6b8d920c3a679c66d19e5358e3428e7a9a831fa46a04d598b3e3c426a5c2cb1e9904063f4810091bf066446f4d23891213b42464d0180aa0034005800f12b933fe02a800d0016003c4ca490980aa24225e4c00d179133de00a81cc99db1fb41a089fc996b0adc1844a8587823872540c7ed0676202253ec39114f30c8c6a54a7585a21f9a538c9c106e129b620084ac94cb1fc416583c7062d298616187f301d20ce418d4a5d8fd632d252cc0cd14930d0c1794a21877e331a34bc32503661a5c6198d7c925706640e74915873a20da442c5bb0ad521fe29b891490f3004406845f7876633b226fc3430b7603346ee43c38e820f0a24bc2af061110462b8856b0a6610c21a7c66b0d650bee0e981a285bb1d1444542c18ea220c20c8c391055e0b8a083c7f31ae1024e292862119dd023e2128a2080db1e94392405580aa29842db887880ab01b454080551ab22a12046c5f70822154a045c32b061501560368a8110f2170c53e805510be29e2044c8851d9501565388055011621e42e08a5d0b8629f4532859500da2a04044808c811701b4540808f0116348a046c08d011e1f1c39686bd0a3a1614536874f0dd61a8c53a8a49012626643fe833514b1024e40a8c3713520d2c2aa882d055a02c416e837b1ad5022643c85c114ba299422180550d7a170c53e851d0b2a023c04580890ef221fc6ad86b10c3a25b44b98bd50cc630dc46e899d0bd616043fe855501a60c84058810680ab299443c85c314fa170452e851d0b2a01b4540808f011a022c3e587c90e5a1de43c8887f14e229d422186cd102a) (q (ReplayFast.packedGroup 6 0x13ac27a90e9085d4416085810d029e0342881c6730d654406593851d166d43fe29b8cea9a43041c3178d20a1ef2b8428e8ade9a4301ec00a80110bca04cc02f8147085e11ec23c865e8bc319042f242058c5e1782083c07d05a208140838ce30a620dbc69086810d4a1bac87b4d21820e14c410280151a421bcc21884c321dd43ce5a78b31169a2c3c2218d0aa1e31a546f78ab703662a6a876c81310362d9a690c205020e338c1b18d21106e115a690c0150c82439c24d90f2840f06fc73c4107840a005408386f30dce10ca083c62f040a43b4083820708af345c69041078dd219043cb810708ad43b63178015086a13248748432a1cf19043cb90e69c870a943e343138fce068c18987f4840b0b4403e820521e2338c298836f21da1a0435286ef1c861f9a82fc34520bd3f465228b6f16b62d8c5a88b3721f23f4287ecb55147e29fc5af8aa115ae2af40c3c2af030d43ee59b8b6f16b62d8c87c8f718f0e3dc287ccb5b08862c52721c7ed03e6068a6c5cd8b1c8543de0d181f306261f9a87acb6f10ae2c0286bc813102a2da2102c20505a201ec87686810d4a43c4671842b06de068c70590d6a1e318bc87690eb020e081400a842f08ae130c6b1879e820f1a9434082d100fa005429b81070bbe178c24d836f085e068c37881f2a1db00548768ce321e2126c2ee90f389d643a421850f1a1da14c4877c62f0bbd43b63178205075600546b1879f21cd42361a182ee97a72db45ba885916e10816168807d002a0f1c3208207040a1fa45e986810dda1a9437787e703e614c40d1842f06de130c2f24bd38c82081c10287e9211a14c45e985dea11b00543208435075610cc26490e708f64232103c2070936411a103c5e506c620da102c2d121da1a04352820719c610ac216836f06c604a438181a300c608141344207a1da1a943408641078e0b4403e82070de207cc0d1836f0bca178c27b8f78840f1a9434083c705a2005435e842f0e06130c6b185df0bca146c29b836f06c6068c10382ef21de43c45b68b0510ca2dc2878c39715aa2d7458b8b6516d62ce41578443102a3e42877cabd072e2aea22bc015085e130c264845709fd43b632086fb21d711e4874c47b0cb9439e2ef8531086a10cc264847109fd4396319816b0cbd4236846865c88ef11dc871c4c9085d438619083270636294286fcb970609437603184a31749436e16287250ea627b47fcce671ff143660ba816f06f1435e14583d8a1ab05bc05480eea1a71cbc868c66d1e91433e5af85ef16814336221851d08ca249446d50cb83660cbc0ff4eff8dd23bfa864c2d306f1431e2cc862d167901be29e806ea18b25e44b650c38fc2163c2c684f907fd43060ee878b0d6542fe31c8635211f003484750bd8992133c3334f918ce63e4285dc53119c636142f350b98c0a14c45f988310eae300c0a5815519c6179c6c2856ea16f219458350b58f8e1f0413f82550dd60a92859c7db174a27b47454d179a2e2c0c42b8b72a16301e403d87a2997b145c65e50af8dd63d52856c2bf114942ae3f182f2a15306f45fd45a5a0a2169477150a7838a0bda852c0cd206138de08b8e36a147191c3228bc8a14303a42d5858b18da24d41e78bf49fef1e6442545a18b423fda84fc3cd079e003a84ec1eb0629426e31d88489c33003c2298e18a123423484850998a32199a84bc85f16dd425614187c6a127123c2e4509182f213f4147908f8016003c4c6508d89fa05e4147800c92d7101c4b540eb81d614ec2c9508b960e21945b742618f921f0413082a4a11323044475087801e002c00689a2a10b21845af42a78432085c12e82a69f1f0b0c19b8f8ea107018c2168566a10316dc80e856aa0ff070c1794317879a0c5a83ec1cb1c9e1ab270cce190a72164a83dc4510b1541e61e38850816b18cc05a50778f2a0a843e24fa78d820c9c3fe4d038f1e3e9a4f8c9f11a053a3e3c386731d1d164606482f08b17162c2c850758bde173a838d0710bc541ce2988ce520e3177c09484a300c5258647a88bb0cea2582056c39f0fca20cc12d88af015a0dda661c53d0a7e25722b1ccc30ac63312837c7eb0b4630e2836c82310422b8a834cc030d4205542b8505b93d2416c834506b8b721bcc6225069906620c4833c6171005419678f8c331431418e0c083cf01ca05ea830c21d0e49417e0dd82eea0bb20d4418905b8ece200a637ca090cd631ba63ecac918fa2a4a82cc1c30d594146297905120af413c59d4235846a0032828c52f20a22bdc4328b3720a71d4448e50518a5e14c4597905115c2209428d8b3520a62cdc4f48af70c1e20c43b0876713ba3604598880302a219b4557903905620cc42ca85b316161b645c850538a5e414a82ac90106a9412e3ee884a9c1707a4381455d8aba0e8c1d28e0a8abb1f9417a904b0aba300c41b50518a5e414459b905390ca2bda828c52f209e40f459d504f90c22bda826c37702e204d2825c7e5019e0bd2824c7a310a1411e41b90458742410e1cf8062a08320d441883a1180540fe248888c9c171f840318c031c1540f66f489e9073e28026a1c2ef1a860bd281dca93066a2bda81cc60f0ae215ac33385330a2e10c281bc3290572075c22f488581862212731d0371cc62a5a81bc6c10db62a62707cb550db62a8202ac0551c1d38be02a8e2e9c9f01547274e7980aa) (ReplayFast.packedGroup 6 0x1f41438283225e361477a85e700ea0d8c094842319c545ce00584f51deb14fc77a4d93a2c20f248b986411b2645de67f917590c23d328b9c3c922c2270c8a8913d19fe3d344308ebc9a8b0b246a251718e120d52747c51d1d1d45be3748bd2a2db166c2cc8b08a2d7458c596516989860fd421740ab906202aa8b3caed15760ac41ab4ce384d2018a055c0ab078a338c8b2c6e72035458e58d859716793bce5b48b1b16de2cf45b084430a3a19cc3bd8d5a99c7115c055c3c50d36041c67185310c623bcc3f880aa99c718c4671516180f63614690515f85620df41ab515b8a32198a671c10719c63bcc29e853f225e01cc1e84ef38bc6177c0b88d851bdb01f41e84ce3878a1a6c08383cf0fe202ac29e853f006a00dc8a885e5047e04cc02f8147085e11ec08440ab8fce178c2ef80ab22a10f166f6853119c6041c85d813122a2177c1b1883706da04a41b79125078a456c1ec828300ea1084031826908ae406c37a8ef303a145763c38840a2b714c48acc6310bbd0f161e283c70c5e455e8478f4d22ab215c67f51538b462e6a8a8cd8507ea01da671c83119c5453e16182f2a1e7258c4b7869121e53f4e39b8fd2a29b2d5c5ba8b3d163637dc5b091458886360a671cded19c60c7471e9144a2972bec8a4c85716ad451e57f878715f945166718456a28719443e3511388f61bea6c4cd8916cd338e3188ce2a21f2ae44318aa8a1df0d0c1784ce39bda42ec0b8823f0a62177c26183f519c537b64188dec9be314746ad4ded9be2443c1d58d21020e37b4877911307b145060058016a22737b488991410756348489c86871ae214fc89f4d718fda35c28a0c3ab1386177c29e913f93223df44c650ef820e443c6f891130756348437984330a7a43bc00751139bda0eac6909111a22218bc847800b1e9a214c75e51118756270c2ef8f998a7a26447cc898c9bdb0eac69084070d7a0f1c89e8a5119fe003c0058f4d086626244ad87371bda257c60688611d7a1bcc37c80171d7e340486bc1df175537c688783ab020e0a3c1e48283078a44bc2f385df06c620e46f84b8197022b541918b0297032de45c04df1a23e101c35e8df12222115c37c90d6a2231bcc37b91129be31af43e3862d222235ae5b48b6f1be22cf45b08b1b12be30346b5512d95ea0cac563510f820e44b41d58d2107ae0eac89e8a2d221d44f632085df227714f429f8076945b003c0058a2d086944e6317800ea26f18bc007800b211e3e647a6512d906244b289ad135103e206c574513595e2208c5b4512d820e44b489a423f814608fa89ac3ab225e177c318901a9943328448387d8a267218c57a513190c62bda700ce0115de208c5b3512f8a7a14fc03a509796ae2cb458d8b611f9e2cf2783cb5516ce3c1c5b64bd397a6425c5b9885516d544b61478283223e1f1a893cb130b3a2c926f8cdf116e944862198437002628b288fc479099210da1edc4c90f8d083e23883f30865041e083820f224a00341ed91272242447a893c6810d4a0a2a88fc3db020e083c892800d079242ec1b1883705060a3c00a911f224e406e2a6901b16e91536883854ca2572bec1c88ab2a2532d5c55f8ad915462d845838df7055e0c941c889b4a24f1bcc3e384c90861447e1ed820f21760d8c41b8107224a00341e4845687b7041c1079125001a0a1c147911f0d021c942db83daa12f214c84b512582f205c4672512385322bea1edc53100220f6c85d50e5948a43945aa511fa23e44863429114a23f01e41078531002a004485d8133047e017c671d10d0861083e083801519c6083c34086a505f60a2c006812f02f217946c284a3047210bc39286e90f490a2e168828b223b08cc0d142fb87920f2c006420f99c60b440838015080e1af421a83ab0866017c03084c91ac611ec23e865d02f20034484823307920f1410786f90de6435c48a90ed05f5435e86b9111a20e406e80d8b6ca20f215487a50e596ce1cbc5b6420f82f200341e283c904662424168801108ae245406890ed0346074c10790e501de042a872c53721c943b63f090e5906e0d8c2f350d795462dd45b08b6916de2b646f881df12be30345d54df3a1ae43b2671c0150022338c3f0869b086a0eac02f8df30bbd338e083910708f211ec88886a519c6361488a90e50019446e6c3881f15dd445614782870e49338e671911502f20034484828703461f942f381470ccd44562f28123001a242414381a30fca177a888c107220e11ec00a84350756348402f8ce300c2444488a86f903a64466630831ca22f15345ba51159062115a876d0ed16e9431e8638b2ca2271f1c37e5111802204cc887c6310bc9441e00a8433085e1a04352805f0986338e6718d2182f205c42f24ce3802200344848133050e179c3f281a2840b0f3c1e6800c820f041c690820508f601ec298801119c60f6e11f856a86272bc442a8aea847f05240994205820e441c69082050d4a18bc2988c1b0a6201ec03e83db0d020b340088ce30fce04cc3f687f300ba08fc189420580f6041c6908531002a0044218805f098604cc10251079a4214c4083807d00f6004432085df19c6126c27b81330292441c886c47b0ad544261588ca0a20f14c400a84310d02441c884510b956a2abc55b8d6b155544263f387f107a1441e3ef8848a1d31f9c0d187f103e5348600a8d210936))))) (q (q (q (ReplayFast.packedGroup 6 0x439c7a9813300161e6415087c686bf0ecc57d40ab8156133c2e9836d06be14f41fa83f90bb228b48bd86a50dce35c489c916f23020f623bed1830f021df45ac518396b61e1c5b15181a2fa0e7c80d517b815617ec2e9835f0bb214f451683f907ea0db405584cf086e1bcc89c916f1bfe406a27fc62f09fd44e629e91830fd246021afc0ab099e0db48bd869b0d4a44e2154c3c90fd20aa41af87e6a2f702ac8bcc4cf0bf610d287fc2c521fd11c637386f308610db62e980ab22f64584238917b084a1a942e9853d0bb228b41fc83f307ea02ac26791790c02018c1b68bd2a2fb0a1c141826886db180429e801307920f1c8c1800f0bd20dbc1b1836d04d21f9c154821110861fbc84684ff01de034432b865b021145e68bd86a50ba611c429e85d9145a0fcc1fa80ab099e180403191790a7a17a41b7836304d21efc8be45d987f20fd429e8729222a2e3c1b785e902f217628bdc0ab0ba645fc8bd8f84a3070f24320800ea30317a41b687e6a2f702ac2fd917b0ba602ac8bfcdff13b145ee2e9847107ea0fcc88f917b08ad45f61348d130f7213fc007517b87920f2c00786410f2e13fa238c0ab0bf611c2516c179145943fe16881d0a01b18fc8068bf51269403631f90fe99c70b1467144718156336466d86e908e24032710c4a90f4915860ba8c4888e302ac66c8cdb0dd21bc423c86a50ac2174c35e8471099e17ac20386310bfe0f1c8bd839716562cec5b885991c42402a1afc36b06be09a28bdc2c51cce39e417a80fb0cc945864ec8c3d873e2fca238c63f08e115862b08c3ca27317ec77341078a7a041a88cc33520153c1e3f38de7059201ca083c0130956041a238ccdb187a11c487f45d38ba61a9405584cf227205e4783916122f618bc30085ff0c96003c0318287050609a488c83a8a2f745847839139015617fc5e9817922f318bc3268d13001d45ce42d8859160145be3008062a2c318c489c51539656147459d513981563c1c009853d07ea041a886c33905dd442e0ab815905e9425619b914ea123442c55c4f07815617ec2e986a50d3602ac66d86e91e0d40362ff8bd29e0f17fc783500b90d2347a783c4cf1dce3e121cbc3971e0d3ebe15b8be49f0b3ba478acb711e0f2dac4318b029dd30e5c582886516d9221619c914e8bb313f400745d38bb202ac44285d3078a05e42fd84cf19b23bec00a8e03001d221605585fb1109364e1c383831551176605585fb0bb1344e1479094945b01ec0b88d850bd1176605585ff0bb126ce4018d128bb302ac267843719b2447c1d584070bb228b40bc91390c3a38041d886bd1b261bcc88b8d8b0a9a2db478389b316bd3b4615b8f48983705ac3324a2d8156221666c853d0756004c083c1070bd1176600981070a7a18c42f44107829a05c409940ab820e02ac51688850d361a9488a8c1b0bb210942989125085610b47688ee922e601dc89b86e70a321e94392823106d6018c65287ff1e2a15aa774ced1222a270c8398ce500ee08c41b1872504d21ee43d24ed18a623b4442388450e4a0dac3f34ed18a6241cc672823106da1c944218ca498373b441cf83a106c2018c26187288bb302ac442869b222a041c2ec8c1b02f23ba437691369dd3306c0bc8a2d0156221434d91150bb2041c8b48f8509fa403489b4c1b8bb202ac442869b0d4a28b40378c1b094645a4773916e8bb3221434d8a2d01563ba442388451f0a1c942ec836b19493ba651683cb0156221434d91150d4a041c03789c3183601dc4c884a322d23b9c37483971d79338e73382f4910b28b48058531110a20dc1cf83a106c63ba4031488599c6402c8928a2d221a22148b980ab020e1af4848841d131a26447d79136a12344948b9861d0a620ec477b8f850bce1de427e909106de003c7a688130e52261c89b86690fb6340442089b912de329c8a9908699c718c48864885a01614c451680ab020e0a3c6718f85110a3bda886d00b0a62177c8758ef6a1db11e432e500b945a02ac08383ab1a423bd460d8ce31f0a211c27e800f201643b43948361106d402e2198077226e1bcc3d24f858e461c9c3f0836f0bcd338e1478b8f00e9306e2ef85e50fc20dbc3944a2d945a338c89280ab0d3644541eb8ce3224a02ac516869b020e1094215842d0c6214c488a8ce50bbe306c09984a900ba052c0a3900b106e1c944c88f85131a214c4c7900d8dce1e927c2c5df09521e448ad4ce3815628b434d9115020e3e140bc8e03001e002c67186ed0dd2005c80688311e9940360bc800b10be3af27c2c0ab145a1a6c88a810700de338c37686e91f0a306c4188e8a983714fc60d800a9f0b05c4039853f0bc53a2e4c88f85131d338e8b48ce3085d28b67458107015628b489283d7020e02ac51691250c623f0629885df0bc63bdc11f910c9d17041c0558a2d0a620a3c1e28b8f1d16221403a4d9385060a3c3e38bd2945b0eac69083c5145a44ec2ef8e0309fa3bec030900c945b0eac516800f0bce10d43f08ce380c2404a1e2c28f1c364032055c831020e0f1435280ab19c6458434d8d93084a14c485d917902620db43f38845226e1b9c89f4d93820e0f1435280ab19c645846c986e70dda45a477a8fc1227e14f4007862f22f13f0677a913d19fe003c7cccfc11e99364e08383c50d4a02ac67191611b2644dc4e18f9922f3270c8a885de99c7) (q (ReplayFast.packedGroup 6 0x1c863f185dd0e410d961688db680db0b4c1b2807500d926062f383690e511e961688db889931e4471a8850886720c422b820f0156465a1e1c20f025a41c41cf8836834708b40d1420f825a0d343d080ab080e1f843ee87e50a6214fc26487a508660eac37986f9041e358c8cf8981007200dc4ad802b125a01dc0398cc3002e254c18f8a510786061a107c831041d2fae1578ad31e3e2a222edca8314862d5c5518abf030e2b62107cbeb0a7e1e9429884c908661bcc89f879f041e0eac88f87e5025a02ac8ed84ff1efa08cc1bc85db21d52fae26480ab06d91e9629884c90a7e1f8409680ab0dce1bb48b48beb06da1e925f5c83109921bb437387a101561af45f58e092035411e5b78aa315b20abc5f24e1596b621545b04e098dce1a943f287dd0fc221345ce86411c121e8a5f5c53f0a6e1f943ee851b130200e44c380371322330c4d1801713120c7c22188151c2a17661578f90899320c409684c917d61764298843500c21e8421986f703a611ec1d5911f208e476c87650e7a1ce2a82876c7e50fc246d488e50478a6214fc03a807322211766298843308f6447c2ec4beb815644e45e944c9899211ec2989169106202ac5f54e8b95fa0efc56744c99d1620c40968531085e1324030805f0f4202ac1d787e506e6176c32e4e8b825a10a482386e90a7e3a2c3f2812d015643b431786330bb62fc40064db984720de23d0c12d01560b143d091d9099e15943038e671b72338a8ecc7a10a6246ca8e7cafb0e6e2bfa80cc42d19c5245631891368f4304b40558915099e336466d8e670dda1ba46aa81310bfe1e8248ad1cf0b8602ac0969019122a2fae22b863117d5473e09680ab239e10cc8ee86f323b14476006911d1c120a043e351dd825a24548e7911f22a2115a8edc12f0c6617928e7c12d0156473c37391d9922a474a8ebd12f0479474e1b6901aa23b447400651cf825a24548e984570dd2473a86ec79121b9474e096891523a6115a3d2cd6300ee1c8c8cf87a4a3a704b405590191dea24543d091cf885e13248a8c6310cb91e8635282c50852399c67183711aaa1e841168e8aa0330b1426183ab1cce1a941b88d5519c604c43d08231045a4542096d165203204b28e2ca1314a62b945458ae7030e2b028c5c7df1002473c13182f0825b04b48e985b51e4245948bc8531238a1bcc77b918aa3ab028400351d3825a459421986f3238945968b290b922ca04b437691d199b620c2779cef31659473e3ef880105e547365438d39154947168e2901aa39714c48c590bb1b0a01ec11f51c995d6471e4318adaa2cb04b48b291c581560db409651c3969a2a6457e8a0915693ce60d98f3914112836161833b229e1f9c0cd8a0ca3832bf41d98acea37f23945d18d98a37b2a4457a8aad0e8218a21f6c34705dd0db63f483ec825b04b42ff836ca37710e468551b98a3a15dc2a94d9983be36628d7cd93235e2a9a1b6c12d06da17ec66d86e91f0904b6418812ca357110c8d551b78a6e18b42ef51aba3561ff28dac62f0cb946ce2db8ee2a3632f246248314a35b02a401b51a38b6e198274dce9b15e1456e1df8ada9d3b3a74596412d825a115a874d0b50e49412631985e502ce198a7fdc0cb210109ce25482729ea72afc1988b0697d30b0c19b82ee825b02ac7fd864317d204b213ac35b06ae09d4113412d81563fec321836d2346412403c807b0d4a1a6c7a985e30986059c096918900e61c7c8d687df21d21bc48ad51ad9ff6190c055884ca093190c03c807b1b0a177c3ee9048a347190c03d80ab109a1f747a985e3098636143c891889ff70db434d80ab234614c4216842b0c6233942ef91ad232e2e6428c919d1ff604ca8cec00b024e467403151978c62465c2ef51af87222b6a8d6c631232e1e4442751ab933a2f5480051a995da2d9458b8a9f16ba2ce45818ad5056e19cc22183b320020d5c4838974a34f110c80051a595c22b2457b83b318f9468e055863117d218c42ef90eb22d1468615b8bbea32f36148cb8641109d422684481b6a30b2c041d98ad28cbf197c5635123a2462a5a889c2b715a9028605080368cbf0ecc57a436da032444c1b687e10a6214fc66c84350866447c1d5805f00c211ec39187292026197c31991848cbf04cc11a84fd0bc90db61b6865f17a5467e39182890e51197e8bc863122f6177c2f1847b08f20eac32f81671f813df60058f4d001a3df484741e78456079c03a4e1b8f3a386a0f3c1e7034546763ce822b0e49466e0968072a2270db488985310a7e336421a8433223e0eac02f847b230a46663188bd2a2270db48898bd2a32b0714177518390aa2c028acc51d1e91444e8bc9159222646528acccd9075645622e9c5d32176460c2b5519789ee36128cac5d3217615ac321823ea3272b6c1df8ac0a323163c0508b9aa31f1a1411a8724a31b1a141178728a313048c096918900c5462e2ef91830bcd46267418072a30f2cec5af8cef16313ed60d08fb4a30b179409981670cbd0db61b69019a03220c28c1c173047d3eee5bc8b81154928460878a111f76042a8c0cacd15a238446f5436d86da115a8bdcef70862133c2ef436d81560db489cc7dd07d9439e0d98abca033181466c436d86da11ec23c85d8945b002c09945d98c6245e432e45d38bbe3f0403d8d8486db3bdc21884330e02017c26484cf2032) (ReplayFast.packedGroup 6 0xcc01886b69ac314c42d98d609a7b1af42038d3d00d924ae12b892aa3db105c3a38690a3d717fc82e51e98a2e169c32e51e78bf636828f2c1b31e79478e54b8d39159941f6030907ca3c32b742ce8adea3ab2b9c3c38ae8a16f115c8ea8b73216e45cc5b751df818e3e828eac45722e6257648a895c81370adc8af8d0702be026c5cb51a980f618cc6c651738ec246a2070c0e1006d3c2616186ad05e61f6c33f868123a936ae06482f6970f14c45c344758b2611d42c64bcf829a17a2498c72d179d0c0e2cd8443060636aa43bc531019e45ca234c877126211a2283c38705620d5225cc6771e1109be0ee826e88d311a423584b90a0d477629885fb23654766545832d158144f6350806c88e311c45b9447b88f644f28e9c64117c146d658c8443167546a62ff8830a333077c6b682af17ae117a8cbc2d106f20a44097800c9e830b4c7a051738c0e15ba1d7c2c502620ebc4e1516f8a7a178c2ef8129093e018a8b2c13113863d6c8905161a24211fe331847f0cc13af60058ebca29b14746695139801a003c00590870b36261a726c2cb1c9944862fe916ea23f3b3c2c94f45801e31247a24ff189521e4c3914d618bf6159a272c5971ac1083e0e58ce281d71fcc075820e834f1e1c6ad4195834e0acc0ec819488f7129403b4453894a003a107c7db041e164a1d7c5e9098a399c11ecd5506ee0a1c11e43ab84c60eba1bac5370bd204c411682290076114c055420f8cfe1a0401b40ab8a7a003c09785e880db01b42ff80ab06ea0db4107806d099e3fc41bac20f09ca01b426784350a7a004c21b847b223e0eac1ba85e90c024484055806d099e083c27284350a7a0dd422b83ab0bd204bc7c28fd3001e44de3cc884ea24304cc0b38664a2332c0c1c88aba89cb01b42ff84e501560db403684cf041e13947f8ce35203537e612c883289cb01b42ff84e4987b37e474d44e59f0a30f48b283f506ea0fcc22b84e50a7a17a4009806d029a04cc0b38079041e133c0318111083e005435285eb0156101c35e86eb1fe22134120884f0fe21edc3dc866504d216541bd9118a23b2a4c5998b351592077c88151199c0246a488e886116562a8488c8b3aa23b2bd457b8ac30786402a61ec375015644745d68c3d22c201b261ecc3d1f09447661e8e8f00d9444673382c507d9376e3f58fde987b083c1ba806d099e02ac37386eb0dd230f4217884d002a1fc47178fd303e20534097800f00c61e6414f8dda987b083c1ba806d099e1ba48b4842f0a7a17a40a68063187a115a87fca9103be2b1a879c85715fd43b688186b908862c4a84bc1c505e5130e67182c504ae130a845c66b194d410e3f8884c9fe31e445c74fd38f2e213a7bec6730d6d3bce01d80370b150dd61ba80ab06da0dd403684cf041e38d4747c5ff203538d637386f3086d382612c87289be32d845518b69160e2b6457890d71b732f5c6cc49a395ba2a3c5888ac51b322bca1bac06d0bfe0dd22e9c7991fe1083e2fd806d80da14f41fa8831041e177a20dc5b50cc10fe66c590f2841f083c20d80ab23a50d9e1b390ff04d1083e418806d07ea0fe4319862f001e467c20d86f30dce14f410785d32242179a2e9c6e70a7a16d42e9420f80da0fd41fc86330c5e003c8cf862d0156106c1b686f50de61b9c30e853d0d7a179c09489a30caa083c4c6c98d212e2dd24c6cd8b1ae22d9c58c8b2b16be263459d4d7190ae2bec57a8af715fa3f3c579420f841e0d341fc8015080e10846b88063053e1f1c8d9877903a243f48a6826910ae0dec57d8aff15862bf45468aa90e6e0c946dbc2af1369268e1fa853d0bce04a4319862f001e1b9c4d1911f1987170c3334bbd90ae2bec57a8af715fa2dfe7e68af293471bd41fc80150b6a10846b8866700c607c43df87b71bb5106e03683f50a7a177c03683f50a7a004c20d83750bce3b4c4938838931b1e1c3d04423978e37aa1afc35f15c9106e03683f50a7a179c09483750846106a4c0c91516e625765b5885d160524568b9908a8f43110c2cb8df08e3f401c42d8af315ea2bdc7478afc883737a437d841b0e3d1c8655681b31521108e211871fa08620da2eec3911a6d130e733837088e32b541df8b028867147467743db96fe0f0e195832d15190d962cd8af6841f09fc114828907b6018a036c0ab041e0d94418806d0bbe2eb42618471203501b61b280ab06da20c4036901a825b45ac779406d825a083c1b284070f4220c40368e751dea0f0c16885e702523b4c055847100c210cc1d78370886708cc317800c87871af44c48991131a215400b86e70de618b44ad898712ba3f4c4d1406d81560d941b680ab025a330c1b285dd00da0f0c21945dd8dce1bcc77b8ef51322263442b899489931fa46d842738b6a15aa036c0ab025a330c2198273015604b4661820f0f4213d42ee872107563bdc23d856b00da05547b087e684e702ac0968cc306ca083c3d0869b0dda09cc4c0916900da17741bc8ca504621ffc7b0815517f910ce77a913e878717741b982d3227d0d96219836509920f0c7c244c9906246621b2c433041e04b405583650e3e178c1e183690992115a38fc83106eb18c422b436586ca20e41ba89c320e2263c4c8823110a613244c6437586ca0dd477a8ed300ea24521bac3650bba0dcc1ba82d3046e1c7c0398bbd226d330e6b185dd0f49))) (q (ReplayFast.packedGroup 6 0x2b541d882b703be0d2c45188f312da2f1c18690c1191a301c06d80d90352302a7b4c0270c7e2ce45ae8aed0d7a44f43748b1708863da493b8ad5056e3ab480050c5804e18fc59c8b5d0ce62dc457686bd0dee1bac58b8b530e6e4a9459485310bf6311c86285df0ef23bdc93152a58886147420a8fbf1e921de415b927b15a9375e6eb893487bb177c1ee85e8a40b208c15887d91146241c4be915f1bea044490244e38172138a5ddc0d9016e2eea951c90106ad39fe73f8b38a5431db40e086aca53f2d6c94ecb0115a6366454e529996b22bfc5688d9915350c3e5738aeb15ba2ba41878ae0a12b072484a49278bfe4a3c858929b0fba14fc616884d124e4a647b6529b8bfe0f4a94cc4f70bc94a5e57f832b15a137b603d8dec894b01ec00984a5026617a294ac14b00c54a4e5268cff19f64042948c5ff08fe4a3c3cd879d145a179438dc71b10614a3e2ff8f7907a547ce25e91f29c6738cc559528d99fe0ecc528528b81b62e4a5f4c1c517d14a26580837d1571375e6eb8f6d18d9101627d84f7080a01da943c3ff0b254a162fd8ce4a50722e40bf41238eb61c6c3008122816b448405a85de8247048c2f252818ce649726ebc4fb1bad46762f484c50bc5463e8c7919d00e949fe0e180729beb19cc6fa49e58952279211fc5fb188e43ac23f8167047d48ee3f8884d051e48ea7a1d1b101ca0b0c7a143ad939a09641d65231a202496c5694fc19f8248c22d0caef16562cec56b851d056e22922b4c7ef0b4108fe29885fb188e16cc11f8568a4fb017c2698d1aa4f71fc492f884a9ed32bb43cb91d3109e1fc49328ad516ca0adc0ef867306963da2930d26116b949e62219272a4ef1fc493a884d079e3af293ac7f1079a2132939cd9917ae4002938c3cb22ca01ca937c5e30cc628b60b3814714593e862fd8c471f42198c936c167047d49ae0b583d0a4d3126c031526795be43fc70e8ac6a4cb1e443a78ff08a0f20642834ce599ca3e840b8823e9fe319f488a872511be1ab25e7c2fd0d6d2e662548ff1179e2e626fcc7910ea237e44244ee5856e0e1c7724ff193da3fc2931c84f02e248c2930cd9915a9497e3f883cf079a474c75e525d9046484a92dc2b7123528964cb8ba3133a2f544cc832d03be0adc512525986662862921cb2b0b322cea914c00d001e256a821c3c7208518fe31f92292485495e39d89bca4a3494458752558d6e0c0445250798fe241e2923c5ff248d494e5f087f1249548a629b87ef245211d48e9884d0f321582928cb4d164210cc598524f95ce2b8456e90f719dd49365918b1d21162c22925c07b00fa1e5c924c3d1109d491e92387dd07a5491e42492458f6220c2921c5370c7e1fbc91491d3109a1e6488f8f44a47b1fc48e9923ca4832b945748add15be1cdc67a523f879a212a91ec7f1109221343cc923b879e3d3288fc63f02ea05c488f85e8a4732d3491bca9715f63664566511f8fde11d488f523587922ec403a52338fe23dba918c5310bc608fc2b74df99bf22764418522f8e4a1f8c1bc4df980ba1e443ed8df91f3948b63c886310a2e21243e387db146121de02e8876a4571f7c17852298c7e24d2501c53d1405489e3ee88450fe20dbc2f1522587960bec007800b133547fe0718036a313073c885495d8f7a27b43aa91fe86df46241b783d0804f009c4ae891516e5138e05b84e282bb05740bf495d804e2572911c1290bc5488633592208c17272430589c51069488660384e30d21482e1bd8838a18f08c47a050b7826201da718c81f1c613bae0658f2092af2bf41988ab48bf3013c4ab85f89b5f0c9c35a414f829e054417840bd9b5e2c9a013c4570e3e009c05e86f71636115c9058b6116e61af48638b2d0c3a47ac3168f53167a1ff46958432817b009c85b8b732416115c5518b570d7a47ac55f83331dd61ff44cc80bd160d3bae2ff8595218e3bac90fc9e92433360441840bda3d62afc6428a0924322bc204cc099017942b64458e6d215a219a8fbc75323ed068e16881a2a43b0b441bb4027a16e009c5ae8b5308ae482c30e86bd160617fc8f5862d15762ce490c8aed103e0ee416090070f0e21044dc88e912de28246a68a9f0dee2c5a90dc7bd23f2277290cc5ff1bd1485e34a8c3314f14856157881b0cd606cc1928d6d0a9225b2909c2b11149481624785e4a18b2c5c2fd853116a62d7433585df240a123c59c8713218a3532908c2651c9d346e2ef8d1b0bc948260588d148a830adc2a04ba991e60c12013c02708ae1c7e30289e9058220c44ee8d81029642ec7d04027a41618b422b91eb0c3a482485b885b0d7a2bec57a8afd142e295c4ea8aa915ee19ac2cc851d0582401c38f881b0f0e1bdc6ad8e23151a111c3fe899918fe30dc642891b1e8e295449f8ba9004d482e22b9209241620c43de91ff13b9483e28b920d8b821972905c7691061152663f8c850a92246a904c5ff08ad481e2988566a40b17ec8db8ef70bf614c472a42df85be155a26ac51509a9480e1cc81c5058a0bba900caf30b3a2bd28ffd1210306198a8fec41515e947ee34184ab13c947e60a88662a3ef128c6b14ff9858a3fe403151f5900620d25d8c68505a22ec25d4c2b5175145961699164a0e7181c8394ebf80163afa26ac75300da1352501c683140547ce2608690a3e308c403144d58ea6128c2fe84d4a3df) (q (ReplayFast.packedGroup 6 0x35aa31fc41b0626027c6c58e01239218fc88b51c9847e106c37f91618b7e318204fc41b013e44c65a8886315f5325e5a8885516ad027e11f809f068a301464b4ed19da2218c5794ed18e8210548a291309a370f3c7548c49182d325e20d8313047e027c37c86bd0cb2361c3358c970e8221545968e9d16362b6420a8ed0992f2cdc5b78b271f9a2c52251c05f00c2128c2fe80b51a35027e20d823f0d7a1bfc2df8f5f0fd20db463088490ef21e741e8815b02d6458412191c90cd6206464b87412266218c4ea8a57142e2bdc04f8ac29ebf106c80d463f90aa18fa64bca9d15a648c47af4b7f801648a231fca9d15a648c458088f31b3111960d280b1229d106e11f841b16be119465f915916c1106e11f841b047e1b9c2328cbf16fe2d5c3358b751b0e2bc43798b1b0dea2a8c35e8b2d1fda3a7431f9241157d18fe59e844316ae19ac55192470c7d2dfe11f841b047e1b9c5bf8b550cd61bcc58c8aef08ca32fc88d86f50d7a2cac7f68b3b0a3a325c9238bce992f2af487382b1192d2dfe11f841b16fd284606683470b7a28427e5c7eb0b463f2a93bccbb12d902863f680a096ff08fc37386f31fda215c57d8af516fe2bda936ca9315ee2abc19782b11a6d498e42b8af4a48f170c6305241856206cc64bc8a512be3022506c41505e20bbc05881a5192d065e0cb803881430cec6f382c3141a1f9c0038683014118fe583927315b1119611f84650a6217ec2da865d0ace1ef403644658c7e119491ecb61244f2d7c8acc85715f9119611f86e70c7e1bcc35e85c71fda362c916846516762dd45b389fb14fe2c645aa851d0b2e110c6c484151b061ac439c873b12da3e8661b91591a3d1196913914b245a11945b48fcd166911962328af710ae2cf2232c4151bde259c4928597088611942808fa0a45b2cac57a88571659489e58d91d990ae2bca8d5c85715f53b9656f8b25158e2c845488aad0e6e3b9220dc5310bf6311c2da841b24da15aa8acd2630aad3fb63f585a91f9714dc64085891d9e0f727e4cb3d0f0e2cd27dfcb130f0e2c6a7d0cfa10bd63eee2e1865c9c8339045ab4fa19f723f346fb4e83964a1e1c5964bcf95de2c645508b0524f22b5a31fc23f0fd221243d8806d179e08fc3f488490f321de48e9863f175a1b9c37986bd1d0648f41e78205213e3404843800b130e256c4c4899b088610547e44e838f6e1e641e8895d82d6170c33248299b1638045738b591f422d7a37dc8a30fb22f5447d8ca713450c3622187371f7d08fe013830d047e37e42ff92910df611263ab8830847f08fc7c2409f856e19ac28e88a30fb23d245ea8417081e1ac4359890b0892078c5ed809f17250dbe3ed8848847f0c3401387911092213c3f8836f047e490489e928486df009c1868791109e0dbc4ae882900da3fc438048298f223de442487db1732213c4ae8517245a4454890926e86df009c186879110921fc431f86bd0dee1bac1b78aed16ba2dc45948b1716722d4c56a88190a3a165c3358415254a0adc45288291266347a1b7c0270c7e0c343c88f7910921f6c5cc86f708b21bac3f887df109e1af426a895d086e1c9488a8a0311be0f447d4836f244e02d42f582591d0601cc05780b11ed23eec82b88698b3221a45204fbb86420bbc7dd4f6996563c9e4308af4944b14c430283d2861b0c340138a25124d18263b58609106128960139247061b289411f8a25004e0c347c291591f961c0489e8bcf9ed24312512c027061a3e148ac8fcb0c7e380435e8bcf0dd2362c5128ae715322c8c5998acf065a14742cc8fec944b46ac4308e0115ee2b6c6c58ac3144a0f0c57a85990ff9289615b8999144a3c9c48d4bcf861a1af40138f850c7e45647e58bcf235738045778b3b16be2d9c9218ad7154219cc1968a250ff92f3e186886115fa0c344308aff004e0c347c291591f9618fc35e8673179e2b8454591d915ba47848d58ac0979f0c3443080271f0a45647e5863f1c021af457b8ac30ce60adc93b851d0b32228c452834b17aa265c4a087fd065a2f3c547527795222c241968a250b361ff28acd23d10c245627e5cfcb1f0a1bac37b8027248314c42fd85df1dee492c86287990f6e49ba862d285109d3f2e1868f850dd6362c37b80270c7e380435e8fcb218a2b845738aef21ee490456e8ae510c2257c2219159181a32dc4528ac1191a0c046694fcb8dd6362c37b863f0d7a2c945ac8b67166a449c5898b4f0a3a2184221841522b23f2c568894112da26646698c8d05fa1ff2862c30d1f0a1bac6c586f7004e18fc70086bd0b8e43145aa8b3b13f629fc91e8b2b24862b5c2d08b19082a147415b895f12661a542a985571e9229541279263828617e2862c30d1f0a009c430915921893e865a68b2316662c447d08acea2b31fc493a884d23a60f3c67f50c5861a21847c286eb1b161bdc013863f1c021af457d8af715862bcc57a8fa18e6e105415b9158979f110c5e78cd299cb2f3c3fe430d9c022d745b286731e2a43141868ce5047e1c02672ca9f004e18fc59c8b5d227a1ba458b844319ca3da63db8fa099cb2bb493d8849109e2b543ed83b119ca077c800860712ea1d9447d86ad1c3a072c1928aba861b431454f80270c7e2ce45ae867316e22bb435e8b290a3a3da45a9830d0ef21e5c93b8ad5056e34fa186c7370ce629ec4fb927b109e) (ReplayFast.packedGroup 6 0x1f6c3ee8de3033e43542e1881106920114084818303021dc409986a7002645a466d85de9bc71f743ed85e30bd244848b487650d4d376642b8ad89baf16fc28b88070cca19743ed8183224236e64e9877104ba1f2a540c67d0e9e1a9c3549169038e06f480949fda33e237c3944313868e27f2050c31301422cac577809f1ac22dd488d901b16762d545af8d9d1632346c15b82b115ae2a0455e4d1b8b2e14743358d1a9b3b16fc6ce88109ac3027c6a2c7e91f0d180e29b87eb0bbb16a41d6c58d1e223f7a050c0a106271fac2d48123813e201a050c5dd2262180c2ee809f01422b9c7cf831315c21fa442487791f8a2b742df8c45062502862ee81231a8a17741d68f9b0bba406c04f8a810fda171c1b680a110910eb630185dd013e170c4088349068e0eb43434d458b7e177404f8828992f1fa480d4829988a406a301c6030bbb027c6188d45068235146b08321013e20a45738ae515b619ac2e18347069236745538fb51516177456e48299a8a027c64b8b4d0b860d246ce915919a22d8465f8828992f351404f8c9715f62b3459885c30692367454b8b0f088649cc42b8d8b197e2d5a64bcd451ac2027c33585c3192e2bdc1c18347069236749368b0a992f19ac40c8d61013e14741a383491f6a246c479896d1b3a268c2cb8c969b3b145c65e865d0206370424583f322f135ae3e587c90eaa1e9a6b0c5c3013e35843f688069ac32c8c1a3834924c63b9465f8b2c9a8b027c6f14d4190ae2d8268dcead192d346615b8f5d1b3133f61318062992f147433588a3178e1054361908b219a1a443bc8fe8981f19ac20a84a4970b1b1490a48778da22a5a3bbcab5155a2acc5578fb915551a766078a788d0f2a745758b5b16a22ae45808e71253911d6559872f156d027e04f84750bfe30b430488310eae300c303c14b02a236342f284eb0cc511fe5f98609100511d604f84750bfe30b4418921b04ce31ac1d38773029605442f28663095211fc28c44a59e52154a23ecabf16362a8c74e8d9c88eb027c20dc5ff185a20c440184c7099a412493e423fa27a349a04fc09f16be106c091cb5b10c62bf204fc41b047e027c7af8659024608fc1b687e910921e6c14786ed0c0d0f76624800b2209059e7568ca6813f027c1ee85fb1ac211e43318c4702ce3f0204dc3b301350f7604f823f0a6217ec6938fc11dee3b4a04fc41b047e3d7c3f4809f0a6e11d429b823f0fd235aa04fc09f08fa3ed420d823f094a1be41ee8aef16aa2a8456b8abd064a077c5828e7119f90f76898823f0df20f72252cf5f047e1fa420d86bd0b8e12944fd8a7f16da2d545958b191676346405e44a5883611f404f8fb51ebe08fc3f486bd094a2d445908ae5161e2cc440c84430a3a3e445a7836d1bda21243ce860787a205ac2e19026894b3d7c11f87e9013e106c35e84a52266346476844a58fd23464303447d9ebe08fc3f4809f08361af42e384a506da212405086f908fa2bbc5aa8aa1157a2c1491d86290f36439223ed13107bb0f7434391c7075b1d04335881908fa1474431910f151a0ac41d646878cd62bac8808a9d15722c0440c82b11ed502863bc80a1079e0f343438b5116422b945878ab31662206422182b10a3a3e445a7879b213e081434cc00b12b51a1e3bc86030c0e1de476846078cd62bac59b9101162a2ae440c908b05623ab2301d133164d129611f87e90a6e11d429b823f0fd2375c5d68f6f1f020f3c7a2447d955e0ac476543dd964e46f456f43ad9e32141219dcb6d0f022dd2050c9fb14fe2db45aa8b2b163202f459d409f8142027c89e833a83cf1a046ec40a1813e02840f3823f068a3502091c7e90245079e11f80a1013e106c6dc823f068a1be4298841b03ce3bdc8bd806d0bbe10843bb85652041079e11f86f91f960d14298841b10ee0f7423e913f0d0a0b1c6f381bb20be1ffc2b386030c0e393c0f3918d1c420eb223ed1df0592031c84b860687bb280c25284588143028404f823f08361bfc1ee8c9708f9048e0918bac88fb349c23e8a1087bb027c11f841b1b72106c37f8531047e0cec0368427083a1ddc13382651a8a44fc1638de71002393a19dcd27047d028604f8531047e0cec16180a1227a1bbc1ee907d0c0e14fa1eec69d0d323c22050c2c3047e0cec3f6809f0a62106c05087e71a361dbc036887707ba1a1c0cd8b8487bb0b0c3f687e7094a100c84f83dd1199346e3f68bad10923dbc3cd8d1a814302846dcc76f00da349e29885fb0a7f16d42b340a185860cec3f685311bce028469386f922f644fc8ef80c70c0e07148a7409f9ebe08fc3f4841b1b72027c1b68123909237b47b6409f9b723d7c11f87e9013e1bb489e867d1fda0db4424879d0f36116450183d102463c1c356853f24fd3e8600691409b733d7c11f833b1809027e04f8f5f192f14dc11f87eb0836325c37c8d6b975a375c49a911f1f020a3c7a24c978a6e08fc3f5841b0dfe11d62d684750e8b3c44675463f882a2c6a17ac25d04be0bd204fc41b047e1af42e3809f15de27ec53f8b6d16aa2cac59d866b1ebe1fa44248779017a2c6437c85bf154231845828ad70ac736e469c40bd8a3a10542cb908b228a25b43a287431f41027e20d80bd013e325a05ec23f0fd2158c1a28c04813f027c20d823f0d7a18fc37c8d6b10aa02f458a84151fa135ae5968b1b082a)))) (q (q (ReplayFast.packedGroup 6 0x1d5c5b1885d15fd3efe57d885d16a13b465ab875716d12a06318923d0c620b5c33586731da2406c7df8f630dce2a048704fbf96ae2da43738a809da318c43178633203619cc335866905ae3b447df8fc90e9e43868798b669f9316fc37988110a2e33343e586a9001a097410581cc9f7f19ac7b1d1ab16a93b468478b5716d21d3c66643f9918618c41fc8b2316662b9c5b0851d0562207c45288e505ae2bf442e885716b62d7c2e18477238633c637a8e2087f3230c318861d07f22b845788adf05ae2b6c66185ff106220d413383a702a23b4456e8433128a2f547b18aeb0f0233c27b1c72d15be11dc3a88ae523aa3f12768caf10a5238ee42e8aea99872b6c5e1c85715dd0fe646186310c5e18745e185ff106220d413382d718d60e9c0a8815507f238ec28c8cc29d072bdc42e8b369c7738ec2df8ed11d063a7428e910110ba2bda768c72d103e44d4583875716ae18a455186f91d6f43844034e8385621f6448d88fb136e3b4475b8659187a3a0c94e4eb7960e2a8c32c8d9915b13a0e3c088409c772bd4596852790ba2c9a1fcc5ff106a0b5c4188267074e054409c837b0e5a0ac423b8751226a149c2948e3b167a2bdc5858b311f920ee420a86c310820fe44dc4e3b8a3a236c48d88dd136e10cc5798b1b1f7e0ee442045298b7e3d8a293c2b115ea2c744ed8a1f165a2c84741862907722a444208eb713722b1c47488bb0a4e14a471d4bc3918618c431786330c3a2f0a874cb3d10aa2cda5e1d22d1786437e59e906995ee215c59d4bc38a3a406c86f8bc3160a2dd45aa881f077238c44a089b70866210458c87791b12145c8344bc38a3a0ac440c88db0fb2237447d84330b8643a442b8afb15e61b9c6dd8ced10222a3461e8bc3158543a658d8b570de63a24870c1011021437e80d851d0562437c5828b75103e38c4452894111ca10cc5048b191b762a8286fc5c30a3a0ac41c388191f9e435c45288e521be215c57986f3199a36ec408872d151a0c844da50df960e2c6c5048dbb1545435e8aa908e999b1bcc28b8ccca17f002c00790bea19b46fc50449878016003c0068986a1830d246d950bf801a266a71dc32314f20b8c0d68e3a9f5b19f43a791149e532c2c1be926c88ef1b9c23b8fad1e513fc637985c518893f1e75892209d3f25f445148c381422d7446185ff1d3e19ac3398b5308922d9274fc8c30bfe02845818b391652027c74f8b5322e620c45b5875710ba249c5b94e9f8bfe209c576851d16ba29ec4fb85c71d3e2dac7e3885d16ca2dcc7cd87790f3a1e6c05e8ebd162e3f9e2e081810cc13f1e5b585ff15da2d74382872f124e48141dc8b729d3f17fc1588e9f1a36483c58b48c381422d7404f88c30cd219ac3398b5316ca115c7618f849bbf170428b8dde85cf222c4478867118202dc17182e7065e06e2761c74f0f22213c3e087231fe2145c8b448c381422bb459c809f16520ac45b888190a3a1f6448388fb114a2394581837d16ba171c22b8f851f8e42e456a8b8124c20ecc53c8d07198e07842838fe7048e06e44618e7d116a3b0a85cc7f124be21327e3cb2905621a245048d1b153e2c5c02185170b82427c2458fc7091942861db915ea13f145c2e09150a12f02e42aa44738fde11ca181c6cd06053d0e7c78f42a0d31d3c83450639892418a7e7c6c31f9d400e3749002a1171b0c845507f8d96435a7f6c51f1fd93e063f78f80976b42e45da4cab995627e482e507d860e036c06c90de817b1b5405e4e4b9042392a83ac597219926ce82289b288e7169c2394f958ce63e527a1c3431e8541a633e90e893e3165c4f8506397924382815c7f12055417e1979198847b0b1411e500b8b32402a814c1df20513d5e1628f56973319045cc44c380c2130a824c565239520be41790689fff19cc8604fed902e41d2450c00d1141341e1578d069fd316dc77544338b2e10ca0cac79d2469041e33b819481d71f84075406f820e01ba7f3c81922113f7e31e90629c331fbc70c4fd18fb6430a7e5c6c10ff916962b985a49f8318dc8504c4d8fd631327dbc5171f6d2ece3428bb2987b0d3461e46038c5a180a7cfc68125413e6e318928e8c0b18149034b8185ae2e027c9c83b220d3dbe31b90be9ed70b1c83f411580fa0452259c4b31f253d7e1628ffe928f0fd44a3405584ce015274fc823103e2d946fc8b7293b31d5c74f46078f16078c881441b8ec220c21e9c74b2441028604f80a113b2181c2ff841b185a20c41e98c6b13921f740a58151100e179433185bf0952146229ec7e10a7a2fea6f8cb611be21b2c5514d8d898e1dca406c7eb0b622032303c0a10bfe106c616883104ce31ac30383a697e72d5c35f8df093b302844ec85ff0581276605091eb0bfe30b44188c6b13ba05440a586630a1e363223bcbf30ec23ca4418867f13b2098c12f8d9b08ee1f2a7a2c2e324ba2392794c6090ec2300278ccafd15f62bdc57f8af31046346a784cb4f162634dc54d40a1813e30c40504f0797ae1ae2772cee50da21b2454e4ee5962a1b2c5474edd95ae36645504ed3898e1a9a684c5291a11396e0e18e5a9da317147f34a8195023ab2765c5c31c410286050809f1c5b170c6b0c347102102860508d612035379e0d28a788143028404f8e2d1bcd3ab633e874f0d4e1aa48b48edc9bcf027c6eb8de69c430d244084de79f0e) (q (ReplayFast.packedGroup 6 0x257609680ab17722ef432c8e051e26257428a850f22ae399c162812f06ee355649583ec92bb0b144ae83d91d1e3eec3e385fd2242275e132911092bb257409782c51d1e35547ad83790f8e0e6c89089d723b52ef60968e0501562ee41a68659245a2ef47b04f719c5229327b0cb61165a2c6c5838b5715b22afc5518391240a0abc7554e299d7e33fc0078d011c5229425dec34d177a48b2789c62f0c66455a769ce2d1da53bd659d8b2b16be2d547e28b189da72ee40968e0501560d342e186591022201c9168bbd07f13ab67e68af49d1f0a9412a825f06e11e9603d87a50f4d38a682f8988977304b4538c6f51d95149e890916e88931f7471785e287f3040455f43ab88922b5a108c2830f9102ae1fc80ab0c6618bc30e8659025a1b9c2e18e2d100e3ab43ed87dd04220eac16a82830f9232543e1864d0ee204a42f39169095e005472943ab8fbe1f6c70285270252274c1d58a708a4f1f7c3ee87db1ec20de430082330bce45a47294211a10e261c85f859704210fe61fc812c8893215c56140ab825a02ac32c83f9008a1b9c70285c31c5a201c3ed87dd0fbe378c09490d5033e1dc44e981090d4e0eac4e0916906e2177c16a83d90506196c3e443f98dce3b2a055c6e700f601e40978de3100e02ac76987a70c02195c3b887c08157452c05587a522d2336c6904211a17e423c007800b001a421c4c38d011d7e262428e84430da23dc2096c7f7025a08261fc8448825b3a3c80d91650c3a49b4096879f0cb2497c3178459106a20c41d0839d208a131c77a8bb901a2170c93d87db0fba38a42f3836306d2082466b85270efa362c9388e830b2e147487d8f131f7d08261a48811021608441049197006949ee2e18f7f24f31bfc40345278a4e2bd2938cb1510ba2bca936c60b2035497e304901a825b2d8458d8b6f0d9204b2920c8e514f118263048834a08f2da48238abea2cb3a9c80d5071a24241c23d2c0ab025e45943d28072815701e403d80aa9da704bc8ed85e3235245a43f08ed29bcb0d246f24ea78bfe30b47539045099a3eea91ec6f9101947264f78a3314e622322c9c03b006e164a8d8c7eb01d20d048e48ec487af0f5c8d8523b854207ac10c4edd95de3b745824cb396be2d543358cb294eb1a0453a52358f961f0414282a4a45b2cac5aa8b19082a43f2914c737156d32ce3618c0885b32d5458c8b670d86302465982d8901b0d244065225a53e2baa8adc3071c8a456a2a3c54705c5486e45e81b8a40f1bbc1a29130982f2bd435a8aac919b305c48488cc9ef70cfc7bd4fb38bd23ecc2f1520586460ca4543447588ea2ae235ac3230d6947de5668ad10e5e2b4a8efcb5b15722a748ead05f16c5472e29b85891d9e177a664c0e91991182e3058ea6a393242418d4039806e00e418d51c792560dc2506c66b0d8628328dfc7e90992474c8a49086a37b1fa462f50db858a1a1411c919f21b61e4c006812f06ee47dc7334cb98a3a32e28cfc795046e436a0e7c92b039e098c7a051998ec636928bfc05d0396274a8bcc347058a399c73c82f1039603240314e4d8d5a01b43544d7b9792003c6248a511c9a35ea8aacb130da22a6a8a5c6e71dc14526321913387962132884ca91065e2b1c87f82af08bd182630490449ac31fa426491d31ac242fc3218bac9acb359460450df806600bc0188e489d4f45fc4184e3b879638ea0cac19505a604c426c4e3b825e1e9471d469987920bec1e5800f0d3138ee03c8643015649c2255c3c9079633fa055c4ab015506563ce8237032a1a0c255872a9ac30f249124bf389c60b8223fc0db01b22e52224c449154e11fc56d4bc38652117a23fc0a10c622bc423f91eb1c7511fe5e18af0889311245f9847f014218c480d86e71c5935062df8d6097e71124050863117e62bf45b08d4116be47ac42e8b5a9a8302843188d4097e7112405086310c3a3a9c86f91eb0bfe37146c5913517e61df432c8e830a3a30f442089b7246230f442089b911760adc42e8ac297e72d5c5b786bf025a45846dd8bf2a1bf028431890df014218c48a091330cd644228a2d14916a9450640c881f16e944ce050863120363a9c05086310c3a491c8994fcf96ae3f3c58d51338a3a44cc8a08b0515ae0adc48d88f31c5a366437a8aa0a283215c57d8fcf15e61bcc7165133960e2b6415b8e2d12361bd44798d9915453a9e050863115ea2cb475391eb0a4d3a9e05086312459112655480a10c622afc1dc881f155e2ad430e9133227e17fc8b98449106230b47538ab9156e1cb46018841029626e44db896f12f242446fa85bf0dda123c40387dd0bcd44fe5548857157944ce55480a10c622afc5568ab515663f7455e85ff106230b43968c6b04ce018c0a88ea71f8a2aac2948fd590ba2ae2753cabf1faa0b0475351318392396c0fac21b042e0a040fa4ee18cfa3b8288fc2b71a3515ee2bd86b6a23725b48005109a2962d52883ca8d20fe2b0a879cbcf1675230e1fc88c30c622bb45948b390a3a2d7430e90f30cd619cc5a98b650892115a879cb7316060ee440f8e31136e210422b885d0f0e17fc5b582c116c911de19e909c87f3230c23b83f89da32bbc578885715b511262ff8448950316fc3768eb688ef18c454085ff106211dc7688b5b21c32d847dfc85d15f93b4633586731da243843358fbe88ef11dc1608d8aa1c3) (ReplayFast.packedGroup 6 0x13cc43f419d801606724c6cc37190a2fcc2a9423b89521f6c3ee89e50e562634008823a869f1e141a74dc983be08026dbc0c1212936760949268869f078c1a7429b806600bc14d8a2285d3225c43380d905d1363657483b315a1280e1af8acc90ef421c005800f001a40445bf8a4d0a3a21dc4c446e18dc22dac5018b508dc31b847988a9e9b0b2c5c20a8b529af72b746798ae49ae30cac57d4d6193a6071c0314b7d86562df26aaca4d18823afa6a0c02f01b93376190909d1c4533463f8923e988f2b6c92e8aa898671dbc5888c1f8db22d325decf29155d2ee65668aa50c162a2243bc66d24b91b7e1bd8a788c9720d4325883088a721dc58886df16b5048e22981230c62479a5ccc2e3150d13ce27985e8842b010c10a4a758fe20f340f682cd063d29a619e8043247528b65258e95148d289691b8ae4941b010c7664a038db62a724facaa10e822a724ebc0552059263603d84a91f4921465c08b7b157513ce27983fb1f65127e858817110a104ce02f849f00e604ca251ce3b1d79114e31884530a62048c3c8884f10921f6c5cc89d7013e128c862806f0bf6311c8bd91251319048e3188a2502463e124c6c74f231e26324ebc28b20e5263635488df0e491f166bd87f114a1114e29886310bf6177c6238a2502463e143e284530a1e36148628799145a468a495d08515f921de36386cd1629114e623812f0a6217ec2ef87c50a2a143c2578453079244da3e2c5fb0b6e45423dfd26106862a7a3d8c6c31e7a422c0d6878b0f122e5210dc2a3038a086a3d2cafd156a457c573479f8d020704354476f8d821b3458746d58546086c13287c48c97367c792464198e620d2317cb6516a61cdc5b8460b941230cc78f4609858a338c1cc825706ed06be05881ae88b319ac1579001036649da1b6c0c30ad9048e3f484590246182c304836d0c5e18c4424462f8f3608a2091c7e90b6a18c4091460988b218c465f46038b7a3dfa2eac3452405116622c86410fd214c442484f70bf6177a2c9d0f316bd12ae8e18ae688b314c42fd8d270c6236142ef443794d21812202c6ed183d0fb656d8aeb10c62bba1bacadf21ee2b745728ae9082a43421b3c92b06ed0c365b78b570daa2c6a16cc64b100d0a2e11887550e4908b61168376833b003c006859281432acc1578acc80db067431880a106da0f2c3f4884917ea3a9c14585bf100e202c37686f30452142c3cd86650ede01b408184848517067431880a11d4e1fa4424877906da0f2c1e4860305160b646b091d3197e46fc4c382fb001e2dfc0058d011e9a0c344c442d9833a0a2c155c7e924f50a2e0ce828b0dce3512148c34718090a2e0ce86310142170c3188ea706da0f1c1e487e91092201c377913d03e608a4278865d22420a2c3f0913b0382068a145c4f714ea17a409883ed080908a61e583c905f612ac007800b1f31084627686648413110c66e41f180860d24882419d815618b40508ea720361fac31685370b5216346ed8c79100e202c8e58ecf0dce1bd489085e906ea03d4332850f0f7a1efc1ff83670fcd02ae3fb8209015616fc0ce86f30a2e201c3f682111a8207c2108c2110c66306a0f8c0ab0b7e067437988070fbe1f6c408851703e21bcc6eb862f0c663f243b28771224204a4294815106e5084616a821107b107c66ce862f1d9a040c29485fd0baa38ba0cec19d203617fc1ce883483a719cc38a419d8156067432c82d91b76406c2ff8835106210dc1cf904506c6131c0e985e70fc20a2c897419da036116403e865905b202ac2df85ff106a20c43058dbb06f60e7c822872d0f3e3634155851109a2067414881f1002a116c24186bd04522d845838b5715b22afc55192051b6d08a626a860915ea08a457d460990ba477a26acac310ba2b4a226c50b089a114c27f44598cb20b64055901b086f3a9c3058dbb0c5e18cc526908f1a0200340058b7f1d7e1b1471442d985b2406a1f6c67f0d0201da1b4c7ed1ef50b662ff860881571fdc05582088467334443b8b0e833b08cc1b491d70bcd04b65988b0f169a2b348d38a96815704b470280ab0f4a2ef4162819d0f2a0a241478d8b06e2399c28a85fd1f76187471686bd1405067609680ab17722ef432c82c50f4a38140ce8283050e10dc35e845907da14543de8e671ff245f40d282d90f62362c8d591d924c630244af8c0d1ae2215c41e8afd194e2bda16ccd8b16562d7c5ba8ad71542077c16c43ed825a38143d28bbd01562ee40ce8287050610dc22c86bd1a261cb426a83ed0c3a35523d8cb61165a3a748b18b1b16ae0d1c50643ed858a26341f682650f612636733836300aa131c2f244d596ea362477a4459a33e436c26a86831cce3d0403a44379b921f0c4eb8ff8833b01f422c89f51cce14540ce861d1c5a1af421b898c9407280c6aacd7116c22cb47e78b3c94072cec5958b5f16ea2c646c487a093eb0b146aa837090ef21dc5a6495d8fbe1f6c11b89f4886f08dc26a84371c6a48bc098895c886f1d4c4f68437025243244ae422995fa2a345548aff242a2b0a0cecfbb224208a414f87c7052201540ce8371059607c24aecbb1140601d23d8d1211f751e965dc80ab025a38147898ed3177a0b1432c895d0f6e1e941ec8fbb0bfa399c8e391108f4b1ec403687b700f61e9422c87a702d6436c26a8a030cc6399c03990c72241))) (q (ReplayFast.packedGroup 6 0x1e5c42783b102462ca48e98d8f0a3a365c5b890b915aa1f743ed850f16ba01ec5b287bf075e2c0c1b1813103e62a7c130870103be0ca42268207055e2aec0d181bf039e263a0d1c0610346338c060898e840f0d2c5d4413180fe04bc5b5810523a61e5c28787dd075e0d8c5a98d970c5e2d945b8881502462ca46c7851d0c6242e456a87df16ba19cc15187c90f8e1af437b826504ce36148468f49055e2aea097c07f020a1ea478a86310bc2249a082c07f0f7e18c475e810509e631b2082c07f1606041403f87bf1d7a04bc576864315aa0adc6728e0102462ca459c851d16ca2d7433988bb12022dc41a588f311862aec318809f02b629ec51d89f707660e0c6cc8357153e04440c08cbd162e165c68d8b531bc60724424853d0ef2081a082c07f0f7e3af46728f8480ff01fc3188131020a0ba43f891d3072d0ba6925839682631efc31881310a6e1fbc63684f3033904c608281310267218457f41318bae2bdc03f87bf0bae04144138f85024618c4098809f05d21f7409987df0fb6209c4958adb15ea2b0c28e8599056e0d2c4cc844906422dec1e18f55030232f478c44498c623f2c3fe8afb0d9e1b345468af30a2e49bc3009121038e274a099c631001e003409942e9904e3804424884d15ea1de43d1851d0b3224ac67f8adb158619cc0b582b7123625b44cc84490ff2353417444498ffa1b34174ccbd15e5081e15b851d117625ec48088a51266246c4a086311f6617a42f183e7091e17ac89087130e321554121882b0e7a0884111835705d204f4445418d8d9a2bca098c64319fd04a63b78ace80ff04bc03f812918d901fe03f85d715fd01fe03f87bf020a048c2eb862b102a18c48218827072e24ac57a8af70a1e474c3cb86730a3a16643ee818d128204c41d7806106c62bec7e58321040e2dea1d7c631089104c68e987dd02462bd42cc851d0f2e18c48218ac3025e11ec49988a5055e0aec15c8aa9093601dc4e18131075e17f406086088937275450b812315ea135c41d85c707ce1134437849a88f71e5c8e9850f0c62410c23d852713862dec8908fcb06c62bea0c6d1d30ce61e5c287863120862b0c0918af5102a31fc61b891b055e2aa4293818d15f61b0439b8fcb180e33d42594527a3a61f740918af50c6211ec4e18131075e17ac2fe8bd10c1111ee3cb91d30a1e048c57a812f0c62265423d8527089a17ac1b18af30aa6105457d407f8f7e041409185d70c56135c40a8631208604bc4138999133a265c5ea8ba3196e21a428791d30f2e1f7442783b112562bd457b8ac30ce6147448d82af155221dc03f8afb06c606341d7807680ff2b0c0918af50a3a2054339891b055e2aa44ea8a1714ae31fc1a685c70d821cdc6038cf500fe12ce0d28af3064239e42fe909e831b1f7431881c306c6320c89092230ee101fe28e88150ce6246c4bc8c7f0d821cdc81a8c070c0e103c03f88d51252226c25980db0e2e0c2c123818c90ef275450b812315ea135c41d85c707ce113403f849b95e6256424d4869872e0412315c12f19fd175e43081048b431cf439f888e89ff003c005800d1311126e219914d02ca18aa082c631020a31b427981298b564032082c8770f7e18c4082812900f63e148e987970fe24922094c877020a38043df81230c622d9c5af867324863d343218ad70b42265c7c28b0506561ff43668181197a2c62082c87716ce1efc0918b5f0ce6490c59d8a3f13f629fc5958631025e3d3426b8f850a1e474c3cb87f1109e2b5c1d88b05065604142f585fd22420d8c5aa86c11f9604a443489970872111c0588ba309fe403c2eb82af0c122af21b1c765190609743e341298a3a1b047e5900b133a265c2078bd5196e1adc5ed8580820b474c3f88ad70c621e5c4278b0506561f7428784d7147e27ec53f81231656177c2f191510cc6126c094836301fa018c84f81052456090c58c8abd0d9a110c15787fd133226744cb8c37190a248c5ea8ba3071e27c430381ab1119112689085df1b3a178a097c631079604bc8a484490fba467243bc7bf0c623e6c2ff8d97109a33945fa887710fe46dc27b8c4890ef33946cb87bf0c62048c61689271f1a45cc8f58d01217e421c007800d16fe21dc526859902661b044cb87e520c61ff2616c5ff1f3617846f487a28bc318c46cb884d0bfe3e6c27b85e106c630b2672c6311b2e21342ff81711a422f9c8d447bf8c62048c6eb927519ca2ca45b28b3916ba2b5428e8e2916e2205471d8b6b0f3221244278b030fb61f7c1e48283013e230c57687c915760adc28b834b162e23cc68d8d990f7e2d4c7aa8a9e9c7738a471ac7a91f0938a63188f9b1b2e0a3c4264ce58c6249d46eb81231c52027c71a882710c224ac71d8799109e2bfc56d8ac315ea2bdc1418673056e166428e87c90696145c4a0896d13322bcc366844319ca453271dc3971c6b18c4714809f24ea375c0918e351c7639343cc8f9b109e380456b924316ce2c14141867306561f2428b8b190d9a16846114e4d8c62249c5b64e3b96be2d6c3cc8f9a9c6b38a431887a910ca249c5824e298c620f24426884f1b2e1e647c24dd798da0a3c49a4d978fba18c494d4c838fb63932321c7f10c86365a257c79919a104ce0058fb31f4a002c09984ae982f23742c0435385620df41a94bf3982e2b1a4f2c0e7190513ce29b817502e2) (q (ReplayFast.packedGroup 6 0x1654007800d001600d4624810b019a215c4c8860f14e20b047b843d78fd62e6a01cc00f001a002c3f6803905960f5a1b4c3691869320e641908e86d3338c3d481cf07ba16541b487dd0fd2348480d4369839e0f742ca800f001a002c01a8c491736421c32c8369068e0d245288a4d1d7e0abc6728991086e183c20c85251062300c4e4895b09fe208436b4d218c1e12242b380fb217a42625cdc52f1735338e6718f4d19cb218c67f4ce387ba1654006800f001600ec01a8c490abe3c345d4904510060da41d34c9d8366112261accff039e165440587e919c50f760e78595001a003c005803b006a266c61a90870b2e261c6488017193a0f7467f829119c721748474c9d801a002c0078035007616540e7899b186a421c2cb89871922005c0f8832106820d1c1a48cff14a2293475f82af05323274376895b1a0206cc0ef866b03fa232c63f8c851a6132760e7800d001e002c4cd8c35210e0d1c5268cff006a00ec2ca8597130e324400b8f1b10ba2a02648c6f31ecd30d60e787eb001e1654005800d100e3bcc7b78c35130e1bcc00b8c8390ba33fa61ac00b001a16540078ef30c6e3dbc0e787eb1736202c4038c350fca46c41a3834919fe435c5288a4d1d7e21744c882af025e3814373894d1a02256c1be8eaa986b165464e81ce86d3032c0c18108839f3af4006800b001e0da40e7801697533c3430782671061157e2888c908913183c2b543699d7a1654006800f001600ec01a83690912266c2cc859d210e261c77986e90abe3dbc21a8cd909a2003c006800b10a620c44c8448986d23af40138595001a003c005803b006a12245d4855f8a2e1212244cd010b2a003c006800b006a312461a84890abe04240c18cff10c22644640c9dd106130d630791768913101c2ca800f001a002c7718a4d091244e437486f712b63afc19981b31d8225a447790eb0c9200a467f929305c20e446f4899089131654006800f001612221b4cebd0b2a0034007800b06d22ea689c84899de62ea47b743698b2a0034007800b0076320a0f8c595001a003c005803b006a1af468081f11d7a1b343638c3483e3340435e8595001a003c005803b006a312464080170d7e1b243658b7f130e254c24483690856481c0f84c819902261c2ca800d001e002c01d86bd190700d47b34c819a02003c006800b0da230f65388952986b04bc7b38986985b21845f6c41b13212f6e66f87229753216c67f4a678b4e162a3c2ce05129916be06c8bdb0d721adc3c28e7281c7056430d40378b5e010c1a180e701c600dc01d4a3185863d524e1c7bf1de22d224cacadb10ca21845758cab15dd263e4dc88409313124c3c4871287eb01540ac868307e9256602a81590d061ab41fac4cf07ea382403149298a6610942b780550d59249e533806f1505247e2da8f2086cf0b146f4839d10662774885814d06cd2426310891e91873a7403784a891330ddc1b8817105a91d0e1d88371111912a63a184a91639223674d8c3d232521fe7088ad690ef37dc5ba4869967e2d2439b8b428ff3092c2ab87bf963210545aa478395960efc57c4743895236b238dcb050bde2bd238ccc3d1c391c5e31c85a90b191c0637a8c348c8718dc32e463f83be11043c186b886e73d6c7c583728c63183c320462b95562bcc56283bf0d69182640d881d168508b6168822c8c03465403145fd8b4614bc3f58f3f17fd0db62de853506d90b763a182dc8bd320d43af89f88bc303a488245dd8396018a2ebc63520f50c9e19382af0db2374a2dcc83310620e7c4fc453d8cf6246a293cedb20ce3b8a232c4650aad13ce0318c031b4912ce31b8cea804f01bc01344a98a3e14745974037802a06ec72d8ccb001a00dc2288f1a806f00dc07784a3837607a410b449b802603ba23dc5b51d6d113641884cd0ccd050627884fd0cc9025e04b8141174d043e37685b91d71033e06783470b7a40bc08744498652077c5f68d38875f147c5a54397906620c41b1c613100508ee58d8b2d0b2a16748b58b730fd633120f9c345157e040440341bf8fbe1f9431b85dc833b1e6c22a41958cfa1d6c35681cb0386404c262806282630554601412780861bc4898412395ee166457a409f965a18fc5ab407f9b0a2ca2037c12300da18c403f8127024601bc594807f0c622d740ce8b39032a1f6c3ee87f11b2e2b545b8813115da027c40c82b71f0a1e4476183af109e2d4c05a8d1b1d7a2c5c1418da6832b01bc318807f109221343ce87911d7a06fc7c2413180de01fc0ca84a280df01fc318806f024f01f43cd813104762122037c07f06c61124318819d024607cc4958f850f2221247bc884f0fb61f7c1cb809f00de3b0c1d780b5224243742f18147024e113433188610a2e2bdc56d8af515862bec5798819223d11364849243160a2b5c1958b550d823f2c7a68999050e445463f872d113226421cbc7910c620e5a224c6310fe248cc32188490f2204ba1d7c75514621f0a1cbc28b20e10d8e03f81f31c690ba60e586a8833b18c429b87ef18da375c0ce817502e2320443f85e90b4e3b3a0f9c6311bf2365c714884d037e04bc0e7c86519fd06fe2ff8f9b0e3634820d1c50b1b7904c6254879b0c622fe489d90710bd247ec85b412f801e3e82082cc491792355203fc63100fe04140978b6b0f2e42e44278ded0c62041403f812f16d6) (ReplayFast.packedGroup 6 0x3af4007800d0016091a001ccff00723af4007800d0016000c526824790c221944c88cab025d000e67f80391d7a1264847806f08320034007800b0006205c41083611321000e01c8ebd19fe45d46808499211e33fc01c8ebd048e01bc20c85af03e2003c006800b121a00ac001836189fe016c3c8806f0ea217a44258cdf10660d8481945e98fb62f6a001c32b0a3e19cc45d87d911b6129448d894f11f630fc4cc85c9198e3ac43fe8fa709220fac0f086cd0005091e01c8ebd19fe003c006800b0b462644432812f1c0a1874006800f0016168c4c88cff00723af4432812f0932423c6558a4d04260be401483311a0201bc20c851f0b5e07c4496890d005625341e8882506fa31b442785e905c6421c3c882e11cfa02dc30f862309fe2584339890124ba0d544998189048e088420642138932423c007800d001600a467f80391d7a0cc4680806f0832147c01a8bc913261f143f8894d109220941be85e905c2069419e82170f72084a2d7c00d001e002c2d189910b5e253401c8ebd19fe2194702812e8bd300e475e833103e2239464288a5133219a4339866b10ca1ff427f8b7f025e1af45da9003186916be1d88c4917924a3419e83148b4733fc01c88611d79126667f803910b63af223fc9c9106d062e28b86f7091500e6007800d001600e400b8c8303163512231c47f0b710f762828d4905c107d630e8d5a83171964006800f001600e400b8cff10c6264435e83dd149a00a40c5908700de10642928d0114a207d42dc847f09fe1dec339882117ca118a23fc9c50bd107d667f8a5106460034007800b0072005c0c5908700de106429287e91a0207c44a683d1175a18742e18f7f1d7e0a646cc88f903ea23742bf446382ce254c37c898687bb1fa4037800d0016003c01c801718920b5c4668cff10c626441cb88a11ba21e8c42583d11a0a3d7c457883487af0ac463742719af21ae20fac18b210e036c0ef800d0016003c01c80170d9601bc20c883b03e224b4486802b11ee23e443e8bd511ba07f460c81b316fe2a044c38443200219d42d7418b8b520034007800b007631242c5863719fe003c005800d211e3e0c01cc03908c6261a01cc00f001a002c61e818b0b7a002c006800f07ba421c1eb8b7f1a02110c373803914a233fc0fa908f077e07c40ef827124e640044a6897312ea237447d8093198e252c5268b87085a45e2138c1df0da20ca422181f1001e0034005892d121a00ac33487d30faa19dc339867508be13fc47b88f90e9e21f45ea88dd0d521ae42c0846d034a09c423f43dd8fd60f721ebc00b001a003c0c585bd07ae421c3448cff0072294401a8d010d8619ac22184990fba33c475f8a1106521164526449980160034007818b0b7a0f5c8438d01088600e45288cff03ea423c1df8603198a3afc52681df20022f5c66341f5831633fc01c8a51001e003400587e907ba3404843844303ea26444f4905b06f6293424c895b0cd6180c75f900103661a720fac18b03ea2dfc24cc6e706cf16d462241f580de106440b8d0100160034007818b0fd21a2433581f50c06254a0facd0100160034007818b0fd20f74843844300de1064292803914a200d40fb900112da284448d80291499062e01c8a5103e2003c006800b121a00ac4cd8b9b12b610540fa86bd0dea34040368ebf0cd6106428f85a306ce205c2f7858512ca154c60787370e8e062c49982bb09fe303448b8cbf20021874220843d093217221b3c5a3001e00340058b9b12b607d4680866b0dea3afc4cd841519fe00e4528892d005626440289087088649cc4a6818706ce29322d1c00d001e002c4cd81f500da106428f8b9b12b63404335803914a21bd475f8cff211e207486b89910b4617ac6f48d191299168e40e851f03e2003c006800b181e0adc3c241f5801a003c005899b1736256c20a803914a207c449c806d0832147c680866b03ea423c8de8a4d055e168c84380511e9a205c2f784a48b47266c68d8825102e2534702899083eb003c006800b1736256c4cd893900da1064680866b0d8600e40f880350b46293462f83450fd607d484381a51aca024a2d1c06d08322074007800d00162e6c4ad899b1a0200e452882af1a36168a49cc00f001a002c49c806d129524e6006800f00163afc49c89911c0a2534648803914a20adc67f8329001e00340058b9b12b6266c1be8eab1a0124e6006800f0016266c28f8b9b12b63afc36e8cff00722944194841503e217bc2a98939127a2f1c4778e2d149a06cc1c88da2973711743738b9b192338b45264bed89a2018491a4b9b801a003c005806d0832266c5cd85eb0bde2fb25cdc00d001e002c4cd806d0832147c01c8a511a021b9c67f81f1173626443b08c350dbe208441884ff19b6452a36fc2af0fb2129447784070d5e069436f8832986b1d8400786690ce61a9c27f8cdb05812e6e3738cff10ae351484745a39862421a231c00d001e002c01d803506d10f762d18b9a86d316fc64840398682301401c41f1839e0f7471e8369025e002c006800f0b2a073c1ee83d7210e07c45288cff186a423c3f4906b188a3dfc6628d01130e1b9c75f8a4d03be110c4ad8c8d036619ac4b6897518fe233c34a8463219530d60e78c35068e0d2467f800b001a003c1ee8369025e07c47b8885720a6264261accff06d204bc0e783dd03e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262e29d853900e5261e06581590ad525962de8347019a042a4b0c6f912c2256c55f49618df20d146df495b8b7e3ada1ecc37706e205c41ec46dfa0061d8433486de92a731fc61b8fc6929b367c419494b87960f24001493d8c8e000a49cc7eb1f1124b62da88370ad63ad4062c0c500e524360cf837291f33eac80d48ed96c22c1c56c8aa31b322bc2469c2392439233633a8e58915f1f747c648a188622e2c0394837a03a420a402c6a90d4e072c2168062896f18442b5407793f219746e28831099a1dca03ac1791b2101ce039807700ea000a1f7cb290bde2d1a124c6211691064e40b8901129e26b41ab83550b9220b40c983ef096e092471b47c586723b12078c59f189e18dc07886608f7318dc427418b8b82010c0c54785a496326a38bc34b15f91a7606685b7091100de2278036801735b45eb800a8ca7207c4128b0700de2be2093c343024d18ae2c5858d0872146c62945e9805e00c424b8a0e8b5f234c435811b04e9168e292816689ff000c25dc63b097513960d9860f0912159c05884071e75126628f862109c9121e26a8ad88833101463686371bae37b49359026880b16e46018615074220d2201c54300da2b2c7028ac1104a2b3c335851f1592165c2218403100e1bd45448cab154a0f5c56141a78c42069a201ce05158220943f48cab15b23ed43108bbe88031f7471691b3019a462c80e43ff821e10121eec83b1d6d0f4e33e875706c320c435384cf18010c7658a8dbb15390c0e1e78002853b20d430a8bae84af2be47808a9482f720d441880cb1e4904de7ea8aa88073118c1608cab0ea2184c30a89f90bfe20cc131825f04b2091c12887790f2a1e4c001813700722ad45538e2b02f61edc28b825713b22aac3f687eb15661b0c7da8167155d05ee6558247157e118c5538aa9058217fc558860f155a1d443098615106627e412f825904a22ad43c987950bd635ac40286e70de61bd45598aab02f62ef431089aa82f7000c7f5826e826f17fc307851b09521fac2d486390e2e095c0b48664807332ac231803906823ed201cc7510582184c30a85ff106627e412f825904a21e4c3ca8003048e098c3078cab0642118c01c87db0fda1fac40083f90e52223418e87cb13b2387c25685170c9a196c48d801311e604dc0bd80d30c56456c5f98acd159e346c56440398ea20b0430986150bfe20cc4fc825f04b209443c98795048e0c8412b8d6b100a00e439484ad002600542008341136500e63a882c10c2618542ff883313f2097c12c82510f261e5412382571ad61bd437986bd00061de41bd860f0bd6118c3f086850cfa1a0c1ff803901624644171865911d62394476888d17aa2e8c4528c3f18fa04b44d18bc5249900e6341868500723b54137c1810cc9095e3db8657100d094639389cd0f8e100c28784ac848f0b044fc8751106609642ff87910fd23e34109423d91ea22ec3358a24842720c439287270c261a0c25641f19bda212c27e884c82c737c45b7412f80fa0f6201ac2c5073a0d1c70382ef05e201b406480c1006a095c031883309a620d201cc07700ea01cc01c4035858a0e748268ea480530b141ce8833106a3084601876d029a442c0e1823c801f18dc6eb400d8db64792001cd0100723af467f800310b6423a005c32d03be2a12001c0031d7e00e475e86cf03e200343fe800b133100360018ebf00723af419a8cfe8017002c2d18f4c8017321463f800f001a002c01a895b00723af40018ebf048e2934199802903660f72082c8211315016e3ab867d1dbd00ee4cb8ba303be0cb44ce8bd50d9e1acc3ea8309060a058c33a86b91df232dc43e830301b2302c433829d04dd00d60018ebf00723af43678cff00de10640018ebf00723af40f8800f001a002c19a886110ca26440978c2d0ec2381412385eb13f2183c419894d149a266c131882500521ff428f8999005730dc749891a800700e475e800d001e002c67f8003133600ac5bf886110ca26443078c2d025d00ae67f80391d7a45d401c8ebd001a003c0058cff00b60034007800b0006266c307800f001a002c001899b20b6293467f80391d7a0cc44f48de9058220c44a68c6b09fe27746c081510cda00e475e868903e2003c81c901f0b66146c4c3925d0db2308a001c499211e01bc20c8cff00723af40f8800f001a002c28f80030bd62194123812f149a0cc40148c2d12b600ac3e2894d104a34043358d0e80571264847800f001a002c0378419000617bc4c88247149a00a467f80391d7a0cc443285f10bda17ac28f81f1125a2434015803510720dec680866b0d823e9c4cc8c7f190a246c1718251104202dc1e940358d121264847800d001e002c0378419000617bc4c88247149a33fc01c8ebd10ca04bc2a1803b006a1d443b384ff086a20843368327130e1bdc28b8486800733fc007800b001a126484780030f8a25344c981f70fe204141be802900723af41988c49179231042a181f1006a21844328991025e084c7b7908717ba02c419e86532209000e24c908f00de106428f80391d7a33fc0f8800d001e002c01d892d00560be41958003129a0f4441282b710c221944c88c6d025e421c6558a4d06fa2f741b0895b131a26643fe86bd0db2377c4c3436190c226443b08c2d0dd6184c36f86691801000e24c908f001e0034005800300522934123ccff0072) (q (ReplayFast.packedGroup 6 0x3664208ce05154d0d86335812d041201443f586f50d7a23dc5ea8361157e47342a08e3886c323cc63f866b036204b435e86f50de60824028827703fe22ac1b08a891f6a06cc81e8c09158d07fe47b8bd510fa23cc63f866b151a2b0c0ef900103660c9420881fe86c323cc6428c7f036204b437a86f30412014413b8fb111562a241b08d490a0922ae47a89b90cd601443f5871f025a1bd435e84b1152a2a8c1df881d10821e1c54d85418b5200e440544b191ee2f5443e88f318fe19ac0ef90010366432c208c4611d8109de5878aab151e2bcc5628b1116360abc0d9832503be0efc22f8a4d11e61cb46428d251065082638f812d0de61bd40d88209207a3ed413b8b0f16162b745868b1113461494412866b1eb909de104903d025a1bd40d88277152e2b945988acd15f62d34221927320a6362a13bc209207a04b437a827715c22abc57b8ac9152643345994277841240f47da812d0e3e1bd40d88277156a2b9c5a08afd09564704292882506fa239447e8917114a0d543348d8b043a0b043a887290bd6424a13bc209207a04b438f86f504ee2b0c5528a8915822b2c292882507ad09de0d8812d0dea1bcc38f82090b7a40f413b84430cd63ed42a19001138e291c54a8a8b151a2a1c2928825076648141be823d114a1f6448088e511f6457c40482e10c1e045c79680b1036a22ac20884b110e909de4b68c8504ee1494201cab104ae2b8a13bcbd50cd63ed430782c118be228a104ce050e3e12a409686f30dea1af40d88fb5041209dc2a08adf15c22b742018ae68a8312a434b8541161a1ffe4128cfe8d2f2c7c4128ce48a8312a413b8fb50a8219ac2018bbd15ed150620a8fb5156a2d045678afd153212ac8e08825240a0df44728d370d2e23f43348d8b0e5a0d543c890608807165c335844313562efc2f582c118bd09de5908ae516622c3c5a68597246e34b467742098e3e12a409686f30dea06c464c8e1f19ca33fc68085970ffe15040d8812d0dea1c7c2548c99111a387c11e89b91082240468086f319fe33947da8827082a170c201880b064209dc10491c484ef06c471c8e33007108262cb8e1f041227ac5378a2f16822bf454c84ab0f4a0df4472811902360d5469b8cb71d4209dc2368b928a8306c409686f50e3e12a464c888d0a81326655f8b5715e22c1c5518b611c560f5a2a0c71f095204b437986f50362387c6728cff1a02165c2a087ff952e2b945668afb24a22d346968d988a8306c409686f50e3e12a470f8d010de633fc672823d137221043bc89010ffe1af4413840319322a1c5538aa91c662ad41948540993310542cb8fb5238a082457e8a99240a0df476b84150fb634dc34b8c991b1534065988ae1155e2bdc54983d7166533fe5878aab15ba2a3c57983d7162133965908adf15222c8c55683d715e91c7e38f806c93d327a430792190911338e558851f1559324603d80790f4d2e167c6827399c612bc181412d825a3e1a105ca8b05622a1a096cecb04162774648883502a2360482e8de90ea21cb40d887dd04e61fb47da8d8b0fd244d43f580ab170a12a43ec891b114623bc47d896d178e12ac2948233134604b43498d1b0e4102be057807299c73fdc670cb871099324610587690ea206c44f04b85967a2abc58e8a9316622ccc5648b851669320e4258179109131f65578a930c522bda637caf105622afa62fd06d15d220945a143af875e2cb2629c3c122b9082e418861304161fac3f687e9106220cc0ac81b100c6200c822825f111a3ed43e587c30ef2183c2ff86570a2e12a4408832107f2387c538823d137221045028b990cd61f6448d88fb12da268c84591a497332ccc3108b40940b3cdc59f423d9f6a23a411e84aa90133ed4255836117822e621b0caa5159a2814544420b906220cc0ac88070c26018c12f86570f9506c6373876103620d843ed8809106220cc0ac825f00c6133c2658d9b041648d21b0c7610dce0d820d8c7610dce1f2c0d88ce1180106c63b086e70f961f6c4038657106106a60d881a9044931265558cf31559017e813805f02a63f92620c6e9233130f67118a8d10c221945508cab153930d654d8737152d0a161428002831f19dc48d818f0d6d30b63078838929b03045244905868636aa20cc35d120a173a1d2c3a512990c463f58c650b520c44376841880b7016c5c54bc58fd23a22279c5a918890c4e69c8ac285d31bb418987db0fbe0ba427983a51789308e16382c900e5305e5e483a3074a300c0ca403d807a12125edcb2d0f0232ac5934029819200a20cac9f9106100a619c82f0800b00a43ab8dc5184200140ac8194979320cc41a876d13f10ba63b682e888df11bc8714b878c762e1a188c7ed18da16a431b83cf101621241888bf50b152f0e5488ac721fe2f0a2eec3b117390bbe2ee82ee978b0d1c2c84b9b8cfa1d3c7234b8b8cfa1d5c610883102b2018c13189591dcd016e3ae883117ce133c02d44f38dda13ca5c3c63d00052416471890485a70b4c03949fd982e236a3cac67d0d4e1aa44fe89c1128e13dc39247938f261e540014b7f8b66169c461412f80f604ba542c85715f116b63f585ad13161632528c325149b0abc282888317812896162837693b30adc7ae8e1c93670adc1578aef07362af24cdc7e113271c9427b872893231f8429c8537098f1c9439584c70959) (ReplayFast.packedGroup 6 0x2f844c58635025e2f6c5d88cfe97c3077c6c5891b11e6366422f912924592f6e526852f0a6e14e45ed858b08aa13b403e84fb0cca19740c1861b00c2134c7214bdb83be0c8435e80d3092e12c48a24a4d8a7222bc31b800f08aa000c073858a9273121c2f085b112722b0c5628aa515a634a45448fb10a5e2b1c29b8acb15ae17bc40b83910fd6319435e86e71016285420a81b31b8626b442b882d15b221fc31b8cbe8bc3262c3f287eb068217846648044927300e432c8ad2890f1ea45268939008a17845ed8991090d2f6e56b8863158529362d887eb1efe293417c852f0f5222ac2d885370a361fac4c8927b177e101462f8fb51be221745e1ca8d17ca2bfa5dfc80700b61bfa526c7a90b6214e43f5880b140a18dc5d68935033a3db40a084fb1499067631b8f81033a409c526c0f50b1528163d4901a915716c43f58f7f115600e45ad90e113231fac632803906221bfa455cab5153201142f088ab16b62bf449dc86316bd22ae29787eb18ca1af43738b2315fa2c445af8b4d159e0e4420a81b310ae485c5b0893b1b1517862d8852f0a760d042f04871a3062c12406c16b204d1ffe5a2882116c51c7e322879712691c664108b488bb7262c11a89908af31e6c3ce80028a832ae46248ab288232c9c5488b2516462f9456343c1976a001402d42478d0242a2104c6ef101906c6249903e8073196401c412d8562236a028c4431a5e33ba01cc5790e3e04b437986f5008a06c401c903d0a8228440288b0d0ffe2b72028c039025a1bd40d886f3008a15045088209207a0f0438f8051152e2b945668afb140a2cc45ab8443048e362c9394051807204b437a81b10de601142a08a110412187481e83c10af21c7c35e887100a2422c3bc8b9f193218845264403952a18845514051807204b437a81b10de601142a08a11207a1c7c4b68c85080600e409686f503621bcc02285411422082430e903d0af21c7c3108c99173e183c9224039878200e409686f30dea1af40d88b2116122a445638af50cd6104458e805114ba2cb455684b12211104622192731c0a2b7a1e0c039025a2c8c81e86f3162206c437a80450a8228441e0841116c1150629788aa878300e40968b230e3e1bcc37a8045036228445cc820883ff0f044ec4039807207fc7028541195610422a0c0390fd212bc2a0884d17c20c0a2a0c039095e2e1a208c0510af21c7c09686f50d7a06c41048fb50c3a2e7c65f87791b16317c4528d0111ca059c255426f876627620ffce05025a1bcc38f8b0d0af21bd40d88add104a07fa01cc12d0de61c7c01c8b0d163620742bc86f5036238140ffccab19fd00e665586590af21c7c09686f50d7a06c41048a4d0072381464c8e1f0c42340201cc1b1025a1af437a871f149a08242bc8827007227ac55a8b4d145e2b3c57e8a9916c23a2c15784151c0a06cc40e8627238a08f4255837d1202239490b8357174619bc08d8540807304b437a86bd0362209c01c8afb142e295c5468ac3155210540ef832503fe1c640c34039836204b435e86f50e3e2934104861d0af200e455980a1152e2b345ab832503be38142d4881d077e417c11e8ae5169e24041be89d905820d543348615043a3e743db826f0f2500e609685790dea06c4413841500722a245528ad9103a38141eb91c4807319ac09685790dea481401c8abf150e20741df81df13b2104201cc12d0dea481433584150fd615e437986bd0362209c15785db138e291c551881d0c4a0efc3ec88db11f6241c70285a9060a4714405837d013600e4784843d092a227a2edc2af240a077c2588d9908be176a526cb3f152a2b2c5a08b4b15f22ac415781df17b515e638f812d0de61bd435e81b10fae15e42548051075e23b44d58a4d177a2efc5e1851f1596077c52e8af919c62f6e19484b108bd2f0e5df812d0e3e15e45de86f3149a06c44d584a900a21bd435e8af5158e23b41d787d70fa62f0c47b84b117aa338c5ed8d38977f1c7c2bc8e8709512ef65a0851f16452936586851f161126ae59f851f164123b654a851f152115e671e903d0a361c7c09686f30dea011435e81b10b7a22ac4388a110a4a082459f8b0d152a2ac45658b410af20c9422c48ab8b7a04b40d887eb14ba202c104861d17fe30e4079856b0ada185c791487195ee2cc45858ac915262ccc5708d990962416c55747a5959214945654361967a14945a542779b16317c48d42098e3e04b437a86bd03620824028827715662a5c5668afb167e2d345ab81df20be20741df8cc7169e23d41608751137220cc42081590ef227e4309825184b2097c1284277836204b435e86f50de6082402882770e3e0d844f58ab5145e2d045678afd15322d8440e81b3077e381457384ab11d623945e388fd0afa1e9408c811b174615061df8573206e1ad443888b101bd0d860d8812d0dea1bcc104805104ee209c1b085411156285c52b8a8d1586077c192871915b6061c81e91fc9157082402883610a8219ac0d8812d0dea1bcc13b871f1f6222ac5448acb15b220747028fb515820df41eb85a91a6e146c2728ac6915704b437a8fb10412014437981b1104e22ac55188ed1b3240f404f85da91570abc3f5871f025a1bd435e83bf0d6a2f040698a95103a16a4702880b151600e454d878718a63f644dc851b12de46ec2c74541825a1bd45438aa51552))) (q (ReplayFast.packedGroup 6 0xdb417285c50196204440586ff0fb6300c1d086ad05da20ca172c1c116da15340b48ab91c7a16f4004845911e63214172445996022b4c54e832516b6077c157922508be04041d0927885cb07045b68169157238f4569854d153a0c9415785bd08b215b405882e305ca4a240d98aeb07422d4222cc5bd03822db43028169157238f4569854d153a0c940048b5b1dca0db4157851b0fba14cc220801708b215c405880cb05c60dec23f44598a66185c500875f231a08bc4cd84ac838300242a68b5b1dca0db40b48ab91c7a2b4c2de8b15104e108422c81c1016240c42b68571166e1f8428d85330bd6110c00b8b0107221c644d388e5105a24c453c471996022b4c5ad8a9d03be0abc6068ba3114a1ae49128cc70ce61de41d88bb116c507062a68459104e10840b48ab91c7a2b4c54e832506da0abc5ad85bd0e3215b42b8851b0a66005c580839105c6239480e88a5038219cc73b8b628e3305a455c8e3d15a6153454e832516b6077c0048ee5055e16f487a87e910162c04079839105c623ac4728bd51746331c1d8884b0ef21ae421c90f918b22cda2e2d0311f7911660b48ab91c7a2b4c5ad8a9d00123b942de8b1516a21bfc1928807185e1f7459b844308b115362de82c90ace3dfc3f4860f0a9a2db2210cb6d102e40540378b4485930d242de8f9682d338f42de8009019a033c0b482c90ada1f942998719002d0b260048e3d019e05a41a385bd1d5e03341a385bd14b23b6c38c81c500e60fdc210898700c505a62de801100260b2429a836d129a3b8c0e484cf1141033e06683470b7a01140678d5312ca05a42e28a5d01de2844164842d1db633f417945c592ca0d1c2de8d5302d20db485280ee8a4f0334442408f9dee023c4df872287c70abc33583250d8a398214bc1df064a1b1478b40099b762c042e28a9d052e2b4c293800911122d445ad86c50cd60ec43f483e3198a212c55c8779193922265e285268013002429387e9153a2d6c14b8ad303be2c044448ab90722331c4798c8514f206cc7448b5091130a44293c54d00110a5e14b80090682153418eca65078e2eb45ce863d0c763aa2174c5cb0b9204f41f58ba6852f2a74575829716de0ba46768b510fd2002440c8b010b8a2d6c6628e3d1f822ae488083d685d30a5c5b787e90b8a33147448686852f3e4c004c2e9166e002452e8ab880132db41748b37247a2a74580832f05ae1fac2e28b5b14ee28dc004880b100e3a2456986bd16a21a1c15781df0cd606cc1a681870d96101c5a282970882146c28f8b27197640c44b680f3191a10e462c4297855e077c14b8a77146e0d340c3840716da06cc335832f08ba1c141cf8b27082e0c7409c838f01722ebc4e488eb18224114418887d0872132c01e90ca863b29dc4f9888f0e962224603801b190d0a5e197805911ce0a5a174cb6d1602171422e8b5b0ae60ba455c89c5220201b45a28dbb063a00247d88ad303be016c5b78eb7178a1af45a88a4d0d0d016e55c82af103a117c479891b020a19ac5b1805b16a10ba62b98b5b05d22d44335803515d60d1c2e28dbb198a318475792250fba1fa44798527015638ac91849c59c7a0ffc5a882d71602171422e8b5b15a636ec18e84370d0e1b145a28525073e2d8c220905f0fd22dba1cfc619073e271450088308c3320d430c8bae949b1b2c2dc8463168a1cb42438b630a4a19b449c4991855e06cc452924092730abc0d98e9891e31fa462e4815902a1bd403685b51c412056365806f20351ffe5b7830d16ae027c8694719868a2e22176c15504c60bb41d34487890e01bc6f986cb80da16f421b4487890e15066fd871916cd121e62f84050a82121c5ac87e90072317c0548ad115fe00d455b87ff169e18243b68a9a8c130a640ef86cb06461f44304454198be121c4108af90fd200e40548acb16821ffc2a084050fd200e43b6c8f124f51ace1e48b868c1306cc5f781fd0ef223244258ba307622f021d0d04114021db46ff40a985960f1c821884b09fa42c43d1902b0512352c1bc83a1015204d22a0c821152a1dec40a8b49006a2ac45f78405167d121e3048b6910422d2a220c03916022ae45a28a9d16c64814157810503be417c33988f312da2dbc5e08cf90d65026e17c803900da176c90285411156026c5198a9b168627bc14c81df100e1bfc202848715d23634480891306fa457c1f289d90236045c08c86770cea21ac941409b8bb61504455803905f2104466b877b0ce62f947c887d91146271c5238a8f087a110447d8907178e2f5467986b323c6026c2028a8a91572a1c5f28ab68a830be401c8cd70faa0abc7da8c93156e47344b68c7f080a15022edcaa9055e2f0a243c8f5117619cc94c8ae8833b16c43f58f7f1272121c45585b10a5e1fac0ce803915722c047728a9d13222efc8ea8b6e833b22ac49c84870b6214e428d85db15722c045b68a9d055e0c8c42b81df16de18dc6028c6d126a0ec40ce820716c5176e2f085b10fd63194373880b149a176c5518be195422f6e42b8a8c8bb714dc52690170a5e146c2ed8af515e62aa457d82af082a19ac0d988a512be3b022edca4d0bb63f8c55e45db8a6e293480b83210a5e146c1578be10bb61e4c3db81811839176e28d852f0642293429b9017055e2f8429c8bdb08aa176c07386390b152f6e28d852f0642293429b9017055e) (q (ReplayFast.packedGroup 6 0x2bb20d0c09b15da265456d8aa706622b7c56e8ae10b3601bc5718ae90eba2b9c33986cd1ba61ff40d0899d0e322f54187409b907600e416c8ae5182e2a9c540809b106220d4601876b02a2170c172409b85b22b9441d8c17154e2a040378ae306222b8429287e90c1e00e4575875d0cb243042e18ac101362b9a16cc03915d61fa40378ae315d21d741ba8b9d173e2e1c31b83cd15c22b0429287cf0bd6183c16c8adf0d7e1be45738a8b17ca0a447da46bf8d122b746bd84150b2e1afc4b347cf8d1200e43e7437580721a241ba87cf8522192a1bac37505222a9a35fcc3f1a3d0dd630780390fd20b5c32c8ac103e23ed40378ae315be147c5758ae90e5e1a243f4875d15ce1e8c7b68be50d7e003c5d68a8b06ea1be416c475d83821d7436ec6dd18bd070657781c100de28d23aec75d15b6185c57882510d4240245758ac1154e20a457688310fd21f3c309860f15ce1de45c58ae517de2a2c2e18f7e9053185c57882510ab5185e30b8ada8ebb2b6c3ae86a10fa7185c57846a18fe21a823aecadb0ebe27e43a88aeb0eba272442e886515e22bb43f482d3053a1f3c0f8884702a2198433185bf0a311f3e0378a3515de0a741bd825115d640245538adb0fa2084c396875715ca1f3c3508ac1064621945768ae7136a1db454547cf95d62b6c3f4886515d9084e14e806f1062065430a825904263e743ed909a84a301bc3a88791058218544fc861304a20a723e2cd59053a20c43adc15513911d664c58a610bfa07ac63446478c8a191c808455d8d3a15740e180d08e331fc45c246dd80de44d2352c7cf0fa61f5c2a446a1845e48cc67046179986401442e803915d518162db856b03de030a2fec5ab1cb90ba600e82e88baf00e45df447da2d611f2054c06f0151025e00e8096834f19cc0d344b18dba12c22e2c81b18a5127e0b9849e8ad30abc5dd433b81a20cea123c015048d002e367800a862300e4188453b91f2115a29cc673131114d666e8b7a859b0b3466440b58c6602d2014c2c300510f3e3078da0869f1afc1a740ab80de02aa167c52f0ad107be2998eb481a314cc0f740c7859a0342039c0c700e504960928072825704ac03940bf817e01ca061c0c300e503060608072814b029403940a7814e01ca0f7c53500e5028e051807281a30b3c0394091812201ca009c01301a104d600981348023004409a40ef802203ba0f3c71b15f1065e16181970fe61f140748a61079e0f3470c81e703de36dc03941978fe61f843f2852f0a76262c29c80e906360c6453a8197040a428c2eb88f10b89175e2288a668b8b2fec38f8e0a8b13219457e455b95b615364328aea89ff219459344e7964e219457a44bb8eae117c5b8874f1dd112e60658611085615c223fc62301b63a0222fc05f08b31bbc76544419656205c58f42098412017a0a3c151028e234a164c8550011017e3ab805f0591108657c83dd8a3e2bd21d6c0b101a6042a02fc7e905a6017c117d233079e13fa02fc2e705a61fa4117875b0eb21d3c33e81f10306170c744804500be0b9431b8b870c7a211c0ab82870e56042424d84ac86771844496430190c62cda173c7e905a60f2c1e484fe85a71fa45d6884b0f3a2e1a168c62115920efc57b42c98e9e406a154d0cf164509f619d8b5e845f1d5c037874f02d22f4a0e0d1411b0e2bba0b4c75b1fd201b206ec2d105a5024e2d385d680b71b6c7f7403b8ffa005e196899d132e00ec5ea8ba3196e40a480080db0fa61f5425c84e704fa226a004c5c3055207045b780dd002e2c9c0368b450a3e2d6c004881106420d241a38a9d1602077c02d4009802e01b45a281c116de207406e8b270a3e002458a8b5b0d7a05a43f58b370886165c049862121f6252447d82f916b6118c575922523421bbc3358b5082d3037400b8b2700da2d1428f800916b63dfc66281688383037400b8b2700da2d1428f800916b61fa4403837f1efe331435e8ad302d32efc22040dd9052406c3f48169198a2ae41bf82af15a502763ea85970886147c4a0896d086630642c08ca70d6e188c04e830104f603720b4c017164e002458a8169166e165c5ad844320361af40368b4516da17bc210851f14ee28dc4f98c0f16a21bbc54e8291180a2ae4580832107222f7405c81c111e625b411782a986fe2b4a117cb01153a2d6c0ef8cc70d720ec43bc8b9c83830e442cb85ef0a3e303c61b8c851236233404680590cee0b9a0bdc2af181d05a680d87e900120a4431b819d0759005e5808017168a01bc5b7816910ae2db20b4c0170d962d1200bc169157207042de801707ba16f480d88070c1e18c43ee817b0ad5005e1648b6f0fd2070400486030dfe1a84352869b0382109421687e90c062a742e38e3d15a605a455c82af0b7a002458a8b5b002e156c80e822f16c60aa464d836d166e18dc2c4436d8886149417642a98c761fa40f882a9109908be25d89471c362e1c0018181204d005e3f48603153a16f440585c7038238f4569816915720abc0048b1516b60b9407a80fb030617f42b58063166e146c29a8443002e0bb45b1822f1336251c8c642ed8ce6041488d42e58cc2199c31d851885932c040e08169157238f456985bd001220ec80d860f0c620b9416486ef0912032c41889c90c950b9635e8b5b153a1bfc82f8bb516c507062de81c116da38f42a68009008a) (ReplayFast.packedGroup 6 0x1ace3f486990cb23ed234cc84b0d6621222f9d09b19063344001445196762cdc8328b34863b2d245a29065168506260c482f90b861fa450a880a86230d0418e41898fd20c440c4845111e21e5c34c4189940606fc148831100722d548958ab315f62b3419180a100de2cfc3af89e7145629ac2e18c450dea2d3454b923711e623d44d48c8511fe23344898a7d00b2141c8af81891c6e045c08c811b0be621ac437882d1172235439e817f044e0a5614a83e48d7f183c78687e90b86202c31880fba08a15c407d844c86230c445a88291159a02840378b3f0ebe1fa435f82e7169a2d3c5f2876a8d7f06fc0378b3f15f61d7c35f890105222acc501915f0236046408b837d12262d44566832313ce28ac5a687cf0cea19dc43588b90fa6448c0bf83e48fa71fa43b647cf959a2d3457d829115660c44191806f167e1d7c3f484c90ed71db454b475f890e2094173875c8d7f0c4414880a10d7e0b9c40246bf91ea170c3f481bf1efe48e2188c06f167e26ac292831116611a3e01a85c30fd231840f8839700722e1c42480770ebe1e8a2f0c2b700a5177635e91028993077c137445189922e1c5d642cf8b7e1be46224101a39e209c2ee8827059e18bc080876b1fe22912167c861239d073e3f7893d059e27940014037889e11440218595006e042c08680c1030206ec66581ce8947010c25185170b82377c24683f30182038408545b18fe618e46744101a39e209c08088610c5d09ee35b827b0d6105b619c8eda820321a43e987eb0b62040466286be820320a408086c310d21f4c2d8882702da21fc8e78d8b148a178420384150d1e1f3c53e852f1a5215b44758c35016221f46088461052d17868e783911052040436188690fa616c4413816d10fe362c5229217036633c461a416d82da21a42d487d282db21a43e9845d148a31842f08cf11cba0d040748b8d008a043427c816d1d5e46c2434c82710ee21a48e78827131121de413865910fe20a422184871b1614944cd8c35200225b44ca887712361fa415781c10d7d266e5388a44932b215c8e7498980de17724b2c0c3021524f6322893c929b40746d049318a2e3fca496c5250b362e4247cc6c5055e06cc17088eb11ca2f545d18d39107e2f02478cdb1170e2122473c2830005228666c865c91131dbc60f4829969a1cdc5ac48059b1622ea080c7f7148a170c32c8cf10201177642b8876820330d4413862f169a291443f81df020246ac7f888768203209c31785c3169a2d3c2ee8c85100a0c841a0834722561afc05082e323560d2c05888770202146c0378869135614945988eb70ada15ac2678f230c6e30e22eec8270c5e20144b688f3169a362c1a48341142a0d1c57d823323c61afc3bc8e410bba331a402c8270c5e46ac60288768a7b0ae429e47d3966a1cdc59847cf964a1cdc590476b96261cdc58746df8dbe2a84582833506520cbc317887f248e2af236fcc350ed61b7c57d476b986a1cdc57f86df866a0ca4197862f10fe491c35fd22915651a965c3884e865b0adc196805a82df1a940b780108d4b46b40b781348a7f1f7429f464785463fca2adc5ab17190fb64308ada86cf29042a98eb11eed0c3e35488050396070c19d41c18b8633120dfcadb038206fc37685bf188a1f4a0dfc65915b606fc14887d2837f06fc5708ae715820c3c54585c315ba0d9c0368ae303823ed41b68ae907da2bac01c86e71a8a3b421f6cadb06ce1ea442e8af10fd2175c1f641bf95822b6c1878a8b0b861d741b38adf00da2b8c28f81c115ce1fac1e28aeb14ba06747da885d17ca2bc457481bf194915363f6822f05a50f16373880686cf0d9c57583c515e2217456d43c586ce07041e2809b07d90f165da83ec86cf07043738367078913962da881080e719fc03941c1861e0702188c7e90c6e313c788906e838307042da8311158238f40e043638a1e326a188c2f903820d8c3f4880715162b94573854d0dfe1fa44058321198a0fb45538fb50622146c272454d85f20d8c3f481c110160c845458ae515ce00e48358aef15ba033c56d8aa71f6a46bc25889b517821cdc1d882d315d10f1601c8ed0838307041b1c61715e107061b181c10fd200641f6436383822b7c0368ae30a3e2b9457383118fd219ac3ae85bf01361a84403829d15b62b0437c837b1516264455383631b8907061558add15be2b9457381c10b2a00e457787e9188a202c37a8321068e0d045458aa7235e3ed475541c180da2b8c56f803915de17bc0e08add082a1fa428f8ae70b0a154c396873712662ba465b8917197e1e4430e884b0b92493c24783c50c8d0c3e56d87d30692301216cc1ad0d4a3d1a0d0c51706e9026e04d8aed15b62ba40d082d915c215340378ae30a4a2bb456d875d19561c6428b8aa715822e047da830f170e1e641888ae50cda0dd4545805b132216641bd8f0d15bd0dd637b8da886231ba4728430f99562a9c38c8fb51582145c0378ae30a4a1d741e78adf15ce166408289990ffa3f2c2e086bd15ca19742f586de85b3068431b8c6d001e169c16c87190a2e306c1e842d98136156c57641a181362bb40d0899515ba2b6c574854d15b62a9c198800f18da01bc571875d0e323ed47d48ae7189e19cc3668dd315bd068604d8aed0342183c7868ba910620b6463583a702aa05442ad87610b6e40e216cc09b132a)))) (q (q (ReplayFast.packedGroup 6 0x146c3eb84a9197625b41018311014e4472101c06f02ea02b425482d70fd2170c4058321188a1af41678193014a2e1c3ce84870f3206240df83010227183c32540ad831201ac0d985c3188a1af40c980a5170e1e746c584870f321de403780ad16822d1457c83d7053206fc2248311159502b603582cf032602945c3879d1b16121c3cc8189015a06fc3e786590562246c36b88f3253102b603580ad12f61fa42e1880b0642311435e8193014a2e1c3ce8d8b090e1e6422e877903120c4400481130e5a16e48724113836624e434989cf141e2b0c568896905321b5c73d88cf04060ad415984951b8e006a035c0ad12f6253c0c482d70b86311435e82cf032602945c3879d1b16121c3cc826b0c3a05d43bc806f151a2a4c4e38a47140e2a5454d8a9d0a4a218c73d8bf70e5e2a842498495092208141a683110d7e2a2415788a311b63a5c157852505ae06b40da82250e422364449887300d602e408980d9112908160df864b0bd6339a056c18905ae1fa42e1880b0642311435e82cf032602945c3879d1b16121c3cc817500de08140d98a93152a149405688bb0622082a102c8e912c61a4c39690e50b7220cc78e81be815b258c45d8beb055e2b42053c7a50a4a34e45a040a583262eb414783b1040a05d40c485c30fd201bc41d8c4510160064167832104261a3c05681bf0452153414e83d106f605ac3438fe70cca1854307848111860424058801310f2029405387e70cd20c4c412865316822b2c54a860915610c4e7da891b114a23cc472880884533db432c8dec815b2eb40c982130b86311435e87e90032202c0ba818900de20ec17383cb0b721afc2438f6d1b162fd439688c30a16050432e810313f2184c24280ad1df6101c3f382ad1e91084e2e18c450d7a0b3c3f4801910162eb40c987790312084c1a682e7078e08a46c5850b028213ec08181c10012121420390fd21e2257c4318c0d151a0c4c57e42138fd2170c4058321188a1af4167801903262eb40ba8779031201bc0df831d0a9a084c228cb0515ae2d7c550866b0ac50c760df84871eda0c046308dec840b064c3f4820505f62132180c76b063a0ac440242fb851e1582102c1930b861fa40a080f5101505d60c985c30fd2202c1808175012603d40a04175860218dc27981750b5a2eb417d820508e505d627985c303260bb40ba800f000505d6858817505a50c062e1819309e60aac176c6370f321e5c3db80030cca05ac63641938522064a109c06f146a06fc10983b123824614169886304af2a3457c8ac315ee2bfc2928fae842728d41098a8d15f22bf45618af703be149433589d8842728d41808863168a2b4c54e8b5b0a4a19ac26441938fd2095c0c988771665064e2e18c450fd20bb403782571682149432c8acf0fd21a640df8ab515fa0df48e081890ebe29bc4f58a2f0426170c62286b30dfe2a6411e8039132224045af86691b16141c65f821d0c3a1c940c987bd13da17ac3e64257831219ac10987e90b86202c1908c450cb21a640df806f04ae2ac45528aab15521d7c22886f5150e49cc26484390886146c2598aae88a3084c15542578fd2170c622825705db1bd43b6427796922d144318af884af062410987e90b86202c1908c450cb21acc34c81bf00de1bfc01c847908a2095c31b819d0f7231346758cbf0762034c21c8277151a2bcc57f82ed158509de13b88f31dba04043148e6888a301bc3f48699037e11e42e1880b0642146c28f852508a218dc3dc8c4d19d6492c1d880f3193615b493388ed158e2bd42588b0888f32c345658a9515f212c46cc44519616469457b8ac909622a4a12bc66b0dfe00e42c98a350d7a06fc68088bb1146246c4528cff12022f1c43e8bd511e6239422181671962104c51691ef04ae304c50c8a3d04f606b40da8a8d076606ac8af81171c6e21b420584e107e1084e3f485c310160c8462286bd0cb21acc34c81bf00de20ec37982cf08a22e7442483b10c3a18dc3438213090e362c32585eb0c1e230c45287d904ee340445d895f1192239447d896d10523304516825723864a642f4910706fa392a109c7e90b86202c167865908a22e74641909b0006212431b828707620c8462286bd0d661a640df818900de20ec14e821306f61cb44e480550272060c0aa866708f212042b8810911861a5c069849b01de337c048872b0cd218ac3e98b41156a2b3c3af89388fa701bc4da8ab1154a2aa43af84c88c572a645438a89148e281c18388832441114616785c3188a1bcc3f4880b06421af432c86b30d3206240378451109218dc00488050c562a645508a95152627d43358a350a4a1f4a315c7e90d3206fc3158869070e218c748486996be18a4582462b85a61fa44248b87050e18dc34c81bf00de1cb43a0872516922d7c59d8b0515ae19a43af85250991114616785c3188a1bcc3f4880b06421af432c86b30d3206fc0c484871b1621a43158451100918ae54c8a89153a2a6c549877b0c6e18ac4278f7901a60ec467584392049114622888778c6e2122434c487059e170c62286f30fd2202c19086bd037e0624037831c90532ad45588aa515721494455431da1ca362c18e8805a21e2af218ec8050a4a0c7454a48058f9e1f4c5ac8b5f20ca2a623e9c8a512be1a4c28290e710c62a323e7cb01153a0f5c5ad476b96662cd459d873718f9) (q (ReplayFast.packedGroup 6 0x16fc40387eb1d990066379851705222fb414880ff0b7e1bcc4088517003214a432e81030302060c70b836900060fcc66687710869006614880ff0b7e1bcc40883411c5a145c01c803d18f2006403687db0fbe038c30d805d030648d4332824d0e9e0b3c13081410f4d093602e9235202e10d43ba824d002a380c03e8de1025e3a3a126c61d0952192403c824d04c232643bc825485570184269923485233edc28b85bf0de620446e081030cca13e430e866701fe0d047168039007a31e400c806d1bfa3d643ef83f9202e12a4324801500f205e40b98e5304c21de43d3825505221d4c7174255911a08f44c740ff8b7e1bcc408851700321f7412a856d01fe370212ac0190fba1f6c3798c2f0b7e204428b803d083a109c155836901fe040c48f90810cca0954167c07d00f2192212ac261028212b46b587a70f6a095439442ab9eca01f427d82608523145c6668e8f0f9508ee0369016844b176c57e4163855e229207dd11716d22dbc0b18b57044a2cb42da823b157e09dc07d81bf1efe2c1c3058aa284ef183c29f86410c9508ee1128b2d0476095e307853f1e1a0e5c26888028477089459685b518c200d45b7880b068a37c20b1c225165a445c2ae8659044a2cb42da9117157e3adc377840502c508a662a8b74844b150c5b78193044a2dd45a583af0452095c2a18b6916de080c2438b5704762afc13b865915b20abc3ff427784062dbc11d84870df22d8432c904684772da4243803504762c6c37c91611be108ee01a81bf0cda150c54189ff1486117467984150476257c4b38977187e2fdc73d8553043e088c25a84950be242b212bc4050dde19646f8422996962da45b78203090e095c58d8c31167a08a42028c1716c231bc33986c90b45095e2df895b12c2201c55f87ed006a058a114cb3d16d22d5c5b7872f04062d847e28b1a844b01bc3658b748427044405740fb8b6a202c307863101f63c32108cc7f186e119434a420b95a22ee456142058d3615b2101c77d040600f45b742038efa080c01e8b6884071df43bd803d16c108063608b60835f1b3c0828d10833b03cc0e58bfd0ada0bc42128c2281e70bcc07982f68327209c03541898fee24747c241758c3e188c44d40f588862bca079c7e31252308a039c68100e502b65c391330005029e5eb8bc0802716a43f58cc500250296166875880271fac009927a80d700f480d40418bf601b2009c7eb0b523794022819d007a01042c6858f1fa218d464d8455002a01ac00981830c9e029435689d104c620e480d40a59806406a009c03d0212199c0ab80130c1e406a035c519099a01844e840418fd616a4405819d01ea010430e90270cca13b46ed40418fd616a440580f301ea034c32c8de5001200f40208059880a406a020c03d0fd616a44058321037e223480d8eb31ab238ac2eb8df10efa21044dc88f51c8a135201ec7e90b8600f41e28c4510161bb40e08041033a313407a80a680830104243803d0cb2170c3f483c5001207044058c450dda1bbc022832100de02b402c806b037e3ed40c48193145e27ac5378b4116222a6456791c1156a149414c886306fa2d7c0ba84110b2e15a40d489490fb219e433d886b035e029430e8b870afe09ac94540a58b8600f43f483c5008201ac0528b9e835f140c3bf843f0926187c27441a986fa23bc47d888105c617dc0d783e483273ed435e883b0ef619cc0c9817510c62f3a0c9c8c30df5062603581bf0082121c01e86590b861fa41e28009188a1bbc037825715f905d648e882f1e1901ae02c80ad007a19643f481c10b86311437786ed00de05d457e8af315f22a34561806b155105d63f4803d080a170c1e28009127600f420285c30fd20f1400481c102ea218c55e4175807a016405686590b86010424387e9078a002462286ef0dda1af40378175151e2a5454484430a4a17620bac0590b861fa401e83c5080a02b432c8009188a1bb4037886316322b5c5a4806b855e0db202cc0ad007a19642e180410fd20f1400481c1188a1bbc37686bd00de2d0c54d8b5915fe2adc02c840500d5016656881df055e2c4c2218aff13de29cc5198487037e36341be8d9924e623cc47b86750cee321447f8bd500b2384c1aa90ed0c7e16bc08c8f2e815b01040568b34808300f432c87e90b86311437683c505ce0b4c22f867d03e2445402040ad807a196456487e90b8631143778a931666202c57b83c500120c84431907f167625d420288fb2349029e31b8ceb0422409a052c229175901ae4318b6680832e1c001807b101900f60c985c3188a01045d6828f007a1e5c3db8c1b000500f601e82aa808300f40c98b870f320aaa01ec1750326170c3f4806f014a2e1c3ce84871b16202c167832100d600f40df829115622aa455a8a87155e14942648a1c807b0a4441d8175014e230c0c980a5170e0c441a6806b0fd2170c4058321188a1af4167879d1b16121c144879904d6211c31d863d08ba1de40c4806f154a2aa455a8ab9150e11d445591cd053201040ef82ad12ea16e41b88379119e367c822813504021444268845b0079029e0358193014a2e1c3cc86bf05222012020c29904ee34e4224886312da25bc5b38979130637d45fb85390f5e12440d4892f008101ae3f485c310160c8462286bd059e064c0528b870f3a362c0ba8779031201bc03581b3015a) (ReplayFast.packedGroup 6 0xfbc43081e684eb206415880e704ea246c430804106390d2e3358b30863b2bf4339866b02661d3c57d4275856201044d4838710321cb441685eb00de0fbc13f8b5d04ea2d9448d874f0cd62d4a13fc6370b3e14bc6d0864319d60d8c2b340e780de0104158827f063a0e445ae8275069601bc5a387970f32000c28f8b2901ce313a1c8c31d0f2e09fc0378041056221841ec82fb15fa0e441a58c4f075d0f661f58c6d07b10fae13f882705620d2c49543d990c201bc02083af86f2149457b439195fa10841a5437f947627dc5ca4379968e218457c437190c2285a1b4c86116710c7613f80410562161c037831d10c22be457b85250e2d0c76037827584ea2d1a13fc06f00820e1c15881330f22161c13f8b4716722c0c292831d06a71fc42f9431d808223fc40c82b115aa246c1d9866920c2141a13fc7910b0e206447f831d091e01bc48c882710c22be457b8525123619a4392821d06aa0ec4425884f0d4a1f7430e863b04fe17244a391430bd6159c0f3413382662d921a2c67d0f221c92197c7db109909d659c827516b90c763938723043a1f6c6a38354808300f402042758a4a0d2a020c32f00820c7413a8819056216d40718b571d6e1bd437c801316c20d84713432f80820c7413a89a910320e1c2e1803d16ae038c5a58b2d0bde20b43a08b6f03e71bd40f9881080830c7413a806f16ae010463f8b6100da19ac29885b50ace34f475b431d8b8609d475b86e7032508163f0820486272f040ef8f0684eb0b2413a85b510ae32141c382b1063a2bec37388110642304c17181a501620c4a18ec27510ae16d46428a71151a2864192837f15850c4e2da86e7078a1f6c3ee84b713a509d6036885715f209d442b8af510ae147c42a8e310cd2002428f85ef15f626a41c38819105a1cb46428c370dce1a9c3548407034a154c6be85950642204213ac9a910320e1c413831313d62c8c5178b4105522ef441687370e8e1d2418888ff190a20641c382b11c623d1c337868b1c6e09d41c28ff48627215c40c82b10cd6108448d431185ce0b4453d4301807a2a0a179c33114ad0b9e4308a5685a704148e442d1807a2a0c42b8a56859f12fc25e882c820f088c083429780c2017430d429181c60d141fc42618ce20af4452424d8ad615b41fa8430812b21d444788b510de0fac04a4227818615b20fec0150d0a08920cec26302aa018a0bec2d10f0505c628884290919058e46f807d128d0576066819c82770f8c4b640e381c604ec2da815d18c2033a0aec0e316362a8c07f8b6f02762d84368803916ea2afc23d86e716ae06cc0ae8b3d0886196456c8d57160e25b46428a7c82bb2afc09d852f01fe2dbc5b0847b0dce2d5c3358aa30366038c58d86d10b6a00e45ba8659160e2b641c883e3242e232c4b6829708c2355a09dc5c3165a03fc5b7803916ea038c5b0806d169617bc09d8abf02ba058c5ab86e71d6d058e58d8aa30da22cb4335847c82bb04ec55f806d075e03fc5b78039202e2d842e180e315461fac1e28b57013e06cc3358ec112be19640b18ad88277297407f8b6f0b863184596803916ea01b45a585ef075e038c58d8aa316c21b4459e916b088638b4373809f1a76355a07fc7a901f603fc5ab83c1140903fe3d480fb0e0a038c58d8aa30dc601144ff8a4301fe2dd4231829d201206fc583837b157e0a640d9832f141223ac4728c85178e21f45d188fd122215f40fe86590b86004c56c888d167a341c0eb81db07ca034c06c817d0212219c4398155116e23641d3815d048604ec113835281ff1ea40c9408f880e1a2407d8b1b0fb6023c3bc8fc316c1038e07186f301fe2afc07d90092035040e0b8801081ff038c37980fb04c216fc55182d7160e0cbc88b824d08c606fc32c810301fd098637680e284ab00e423180fa844b1c9439484f70959040e00c803d01f62afc10581030dda10ac02f8d68841700f47159017073e1d72081c03d16ae2d845518b0701f6445c307839f0f8a06fc1b083d681ff38ac3438103026e03fc1bd837d09aa0a7457e84210bb5040e1d78c9881ff04dc42e84d515f62a3457e866b11f1038e00c85bf007a204419080e30a2203fc40387db0fda1fac14885b9072e09346008831106606fc446868707f227e430a860f103e082c12c84a9047a273468089b90ef22174420862115f103fe00c85bf10220d047168321007a201c3f583f90206406c3f58009049a0894231848704ee03fa126c43700d908960df881f0fd61f7401e800904160a744e480550306261c33084a90c3a0b3a105c03d111a1fac10182770952082a081c01900120ffc02f806d090e03fe254885d044a1352071c019007a406c2df881101c61974126866681c700f42df88111c5a3e1c1fc87df18620064004834101fe0c8402a89f90bfe183c30a8baf1792096c25482030e86082c1ec807d00f2038c32481030cc9082e6c58487037e340412a820b13b2100c0ef8b9881ff16fc4088019007a098407f865d0cca040c246848b07e6201c3ed901b0c1e300466c40ff84c216fc40880ff068e040c33383410032002430e85bf102200f41488f87186216e42ff860f0fb60fe470f84a918020b3e12a885d1d190a4600c806a81ff16fc07f42618b7e204400c803d04c2123408186670c26406a130c5bf1022133c85e865d049b040c07fce1701c7))) (q (ReplayFast.packedGroup 6 0x21c50f85990536437c4a086730cd630dc5198a2b01fe06461e98a3e81ff166442f85ef146e03fc68f408781c6289c2928031005e00cc0438a430c42214c42c8583147e28dc4a2860f05822f5463b8a32810f038c513852500620dc451f891d0c1e021c51b8cab0e321d8470282c1141e2dec50b8a130dba362c13741898ec21d9c4ee8d8102a240e207fc4071dc1038e0718a3b00de290c07dc85b142d038e0378a43000a03ec51b86cb01c503ee036891f016217ec2da85310072139451f8321100e1fb450791b31416285c2f48c570321038e42a8a3e800b00c401986bd000a28ec07f8a2b0cd632344b6897318fe237407d8a370de6286c0718a1f0312289c69e8d268313001451d803300621af407f8a2b191a25cc46e802f0a4a160c095c621007a023a07dc03300621af407f8a2b191a25cc46e8005147600bc01e8a4310aa28fc36580fa81ff001451d86ed14361b9c51b86ef0d7a00c40178033007a03fc3c086b912e623740718a1f047e03ee51385250c42160a071c5730b2e0a6a013ca072196285a002c6bd006200bc01987f7004e289c29280e30b36166450d8a1f000a28ac646897311ba160c30e812b01e328dc043c865142d00160718599143e166c50d800514161ba404380f081c7001450587f7004e289c29286bd006200b401780331e16392407d89450cd60ccc4918bd51456281c35c86eb0de228dc50d87ad08d5001600287f7004e289c29286bd0ae600c401780330b2a166c2cc8a1b143e038c5158c8d12e623742c1861d03121bf4095c3cf0255062606684df038a010c1a1818118460b0c24d810a81c7166450f859b14361654374842b010e038a002c7f7004e289c29286bd006200bc0198e490ce619ac5198a2b000a04ae18e8a3e81e328dc3fb8027144e149435e8031005a00bc01980f10de2286c669859b128a248c5ea8bcb08d503c651b87f7004e289c29286bd140e1c0c199842b01f6165425c80f10d5a04863f086810cfe089a07dc7fd1a563c2a078cc0310be28fa071c0cd0ada08142b887e50d5a275c80e40878d460622042cac70b322b22041c75d146a20945a44081a2da2c2c2ce8b1c80d308e4118812b0242128403140678cfa400a032cb4500722d1a025c2491675012635583f317f5011e02382d114f5011e0408a5f0676249c28f8a83061a29dc07d8363149e0bcc034806700ca012c0238049015a294c15b8a5704aa21845258a7f06fa020c1288e6505a62442040c3d5010a296c188808514b60bcc040808701e2166c1d780e281e3298c828859f05ce03c43078a7e81e303c42b543d586762a0a1d7c44314dd021653780fb010a0c3453b40858676249c5418363149e0bcc0428a4700d2019c032804b008e012437b8517015a36a45298b8714ae09544308a4b14fe0df41e782510106297c8e4890f0a3e4a02056c8f11b621e5c056439180e615ba07dc39100ca019c0248069008e012c73283af14b6295c42d8a830fde298c2cd80fa875f0cec54187ef14c6294c3ed8363149e0bcc3fb806900ce01940258047009215cc3fa883b124e149452b825510c221945258a7f14ee09441be90032392020c6c5925d121d0e4652b886110ca29fc7028a76824b049403143698fba16dc84080cb106d0d8e52b885b10ca2a0c38c8a7681f70bcc366844301f50cde36c87fc838b06ec0e240a5866e0292188c6cd14dd0bce1b182f3149506ee52c81bb01a107160668a59038a4202052c7f301490c066fe855e810b0b4453d833b05a229ec1b48a4b14ae2a0c1808a77062229fc0328067009201a4023804b1cca1b3c38c8e05149e294c0428c7b1b310da61688a7b06c7095452b430185a20c3453d42d185a229fc01c8a770602295a042c06500ce01240348047009639940428081064a37221b0c41d0acd0cee42d8a56861b219452b430190ba0c02148c6db0ff909564308a7f10ca32ac53b4229898a1ca2105c25913f1020e042808307660f920f9c41d0ad903ee040808701c711ac61387fc813f466c31985e2811f023c4b080e2811f023c22c80e2811f038c538927b011e027c5ab8b2d1636038c3f58b3d11862d8403686c30cd62d2c0f986f516de03ec1058b7508c640245788c6f1c5641d40b387ab1e95082e2f787411f7107ce76580e2837b1a9c354842d037a071c19d8062811f16d404783911015023e1b181f301f6082c12a8b6f0b6a2c6c07187db0fba1fb43f5829115b22cf41b08b6110221b243778b570cd6023c55f82af02ce1de43918ef70452159a047cb6116ae19ac0f98b6f16361b243f58b3d06c60d843f68ad90fba03ec10582550b6a038c1cb8b750e820f5404782b70ace2bc42ea901c83e716d40f980e284ab0d8c105836316de0da4344830d00260d841d78abf16c216d412a8c6115b109561b4866b0e5a16d407183d5056e2bc412a901a87ab22947a4895f080e1a4c0d280cd14b21f942b643af86d22d84335872d0b6a0e4440587ed15b20abc7a484070a7e08a6307822887230d24071436996ae0da422f80fa86d3038c37785b5078a0a442724363902a038a13fc39f07a909d63b887651ff5079e31c800281cf039c0208d1681cf01044138f8500de01044d48819070e039c396882d0bd609d40f383790a4a09fc1b483ae863b0dc451d41e793520e1c40c80e70e5a20b40378041104e) (q (ReplayFast.packedGroup 6 0x7f43f4808f17c219ac3ee83e3223502563f4901b012a16d43ee848904ae183c41888350eb609da04ac5b50fba325c244860f179204c4418404b8fd21fac055809504fe012c80d40958fd605cc36587eb015607f43f4808f0fda027c80d9069123e349c40a80b12092101c00c834d23ba02520bbcd8910ae451a04ac23321fa476442b91ab15fa110c0bb4047808e0dfa002c005008e02520bac005008e05d21b3c047000a0d9a0d8c047000a06c204ec005008e0272174c005008e0ba200bc005008e005a16ec04705b9100e002804712a5025e0028047012d0ffe00280471ee90fe6023908887eb011c002898c87d7011c2d043d9808e00143d843d5808e41f21e9c0471a810f0e0028d08875f011c3a540bd808e02f21b9c047000a138a1b8c0470bf10d8e023800524410cfe023800508d10cee00280471c6d0c7600280471a05061e0238005030d0c4e00280471afd0c460028e0c803f0014023801e861f011c0028f50861b011c60542f3800a39b2173c005008e1032169c00510d50b4602380051c950b36002886e853700144334297800a011c5c94255800a011c44d424d808e001444b4249800a011c448423f808e224a027c047009d08f6023888e8453011c43641ef808e222a0dec0471cad05a6002804719cd05260238b96813f1b2c3f580ab0fd2247c69385b5047e42ec04f81490ee2406a04fc1490fba07bc41b879f0145012e3f580ab0b6a349c0b987db009605a411f81ef085a2e6c0de830f1382027a025ca710fd602ac2da8d271dd6089c02590b283fb1fb40fe8ad70fd2023c01c84d4816b1fa43f687df04c6226204fc7eb0fba1f6c112872502e61e4c04f879f0169012e3f6804b0f25089e538801883fb1fb441387e90756023a0f9c4430b2e32e20e8c6d1194d066e0478fb5111a2f6c1d591d922b21b44189844320d1017e5508ad716be017c58c41998dce012c3f5803d03360504324819883371f6c32d8153055636e403141998dce012c40880390fb6050433280030f660a2435386a903320a5c67b8cda833300f40478179064201143f587790fbe40742b28263021222643a180d31f6a06fc0208aa115ae2d7c02fd1b50da20c4a020c3211fba010447983070755012e2e180450fd600e401e87790fb601ec6488181044e066c190880100be199433087b302e6405c0258b9b0d4e27044a3872882e717ec055404b807200f404786611ec61fac83481790cca1ecc3dd85150ef206640b981d1009505e68ec8b188097489c11987dd0886422c5ea89bb0756014480e823104d20934058817710ae0efc025884082ef19ac5548d6f151905ce7da81bf0f2a08cc0f9885715f22bf457d8af715e619ac2d1405f8fea170c0228181011e1f7c30e863302f205dc0b9901702120dcc44681bf108226e447488f512de46944d181fd00be1e520fec4ab211648da0ccc0150ef21fd401c90170032199433085150f6612b40fe81991ac6463410e8b9b1f6a22340df901d046607cc254823d1b2641520cdc1810b8604340cd8810844f06042e183471c5a04340cdc7b702ee19920ccc19b0332089a102c20516a5089e11481fc8413358c26281fc840b2d74335812a83e711445aa412b82562d720c8c7f10f2248cc11786a48077011c002859b08860f0c01d4051a0d208cc254819110ae2d7c5508b551632012c59581df0cd6165c02841e7a03a3c3a0c8cafd15f62c147568af282572bb45818a9f1a322b5207fd11315d903ee39584f5098d03c62c880628063308c3f285bb006100ce0bc8648806303340f9402f8e5a123c393402d8c6a079a013c5b71752183c786869d0ace261c63983a6800b28bc0028a23005e009c35e8c30804f0014511802f0fd600c401980270cd219cc3358a331456082407886b90ef200b4521878118ce28da016c84b126a445449e4027806200b48f78975119e03c451580fb004e03ec8f780f1145625d447d8973124a00bc0028a230256203c07f8a1a82570c8419f85e881ff0014511802f0fd600b40198c631016287c2ca8ea281f700bc505800514ba288a078c005144600bc0788a5d141503c64ba88fb000a288c01787eb01e2283c2f48321064a36cc50340f1805e00147438a22811712bc49e402f942e28ec0788005144603ec52187ef006200bc01986371f8202b45078a130766022c18e88f7147e2f5442482510ef228cc33986ba81c719147e940878fe60cf41664067834a29f2002c00500ce00f45214005947600141b88a3e800b021c3608a2b0d9e281c3668a1b0d8e28dc0338a43000a15cc01880330ec220c480186690fb6038c50f8599053625145ea86bb0ef22124728884b0f86320c27788e681c73aec0e38a0080cf021c0718a270a4a00c401780330c42160c4a28bd518ee28cc07f8a3b0d8e1b343608a37143628ac4298067147d03fe019803101c6289c292802f0c42160c4a28bd518ee28cc002812b0d7619ac07f8191145504ae019803101c6289c292802f0c42160c4a28bd518ee28cc04380050ef21e0451b812b14561b145388a06825719f422f914b0f82143c4a3872281ff215c50b408781c6289c2928005006200b40178033010e28ec0958583128a248c5ea8c8d0d6e1ae451586690ce61de4519845f0d4e101c01e8a430f0228dc3e085010a2e119c50d408781c6289c29280050ae6) (ReplayFast.packedGroup 6 0x1c5415e806b892a124410f80b48073029c01985c310160c8432c803d00723dfc004808f080a0f040df888d10ba01aa053c033007249ea020c03d011e004c01c803308ba16fc40386ed0df2070432c8009008200e401e808f0d9604dc0ff803310160c8440386bd03ca01640d981cd13aa2b0c7468afd03be0abc64580a712da2bfc6428d25053907fe01e808f10ba2a32053c72f1e3e1b5c4af85250a5614b46068977191e3be429c82d280d72bfc5808ac315fa2a3415b80a68027004c113806a830f105c2f68d1e8027004c067c0330381004e0098187078a2d5402290e71d0e2cec58c80cf1656165c0c38341007a07fc02c83c50f7e2dd42e18cb30a3e257c1928966802700f40ff80591632033c59583c516aa2dd45af866b0d8629c413e849900262cea192ccb7187e13741d6855683ff033c03641878b862b5c1e280cf16561efc01e823b16aa2dd40198b5f00da016428f84011542061c6628abc830f077c335832503fe061a200cb19019e2cac2008597167629c4009440195ae00cc2068aa108022af4380806a8803033c595803d00da016428f83c516aa2d7c3358b750f7e2c6411d89fb055e100448d8c0f114a25b42f6895f14e232cc5b681b5035a269421e837e881b033c595803d00da016428f83c516aa2d7c3358b7515ae1efc11d81f703be103455e90fd064a07fa206c0331989100601e80cf04762cac1e28b5516be01b433580590a3e3caa09dc66b027634e2067c0330c0638f420085bd007a103406783470a7510365828aa115ae2d7c0ef803d16ea0f145aa8abd2036288437984b11631017e157805e880300cc612405f80be2f021e2c03300d6170c1e243f9a12a001a1f1cbd5077d0b4e169844a877f10e464742c7858e25c21bfc0b7017202d21a5c9fd12da0bf464643038c0e0c32180c999132e23345d183d484ff2c041958ad2821747fc08540f98c1e05541338063089a133426885670a6619740aa806301f20c0213bcaf310b62c6a090c42b02423bfa138c7e10ad5097637b85130919086618482178aee32320f4c043067a09c40318d23083a085c0f480e112c9085e10b825d043109c621385090919095e5a38af910b61c645a542558dee128a0ddd01703761a62101c95d0d4907f6335832511f107960478487202e118c70f41cd807a21740474059807a023c57c87f7039a01645a441cd807a2a1404741bb902e00cc1bc419f84aa231c0f240658fae1f446068cb700c9067622181a683371d9c41c41998442087c0d840a7814e41fa0b6c2c302d905f61a190a682bb03340ae8f6b01a105e63f281ba81e703341a181c901e502ae21680aa82ef00cc2da83c482e70f341814131859a05d2097c1170361043e3f0905901a1035e06b829a81df16ec2b840c18b3e2cea05ec67f0d020302055c7630d5d027e07f88a4812b265c65b899d17aa019692a858080bf0f8c479404b968233bc586403586962cca019c04b0fd2023c3fb803315f200d402cc85d00c900d63f4808f0096016457c4033813e00cc04a804b03fa1fa404787eb0fda207402f83bf111a03bc1df84a9007200d42318b011b76176a02fc7e9011e207404f80330fd6012c04a84a903fa017c57b8621017a00e40558e8d1552210415789b71fb204143358aff15f636ec1e040ef844e21c2061c857011d017e02f80bd8066089c64b40b5853607ba02fc7e9011e00e402f40ab80721fa4047881d0fd6012c04a84a903fa305c01a9009037e080c6c582b71fb21884741409f80662bf411387e9011e017e42e800880b3215c5a44051882a3024348824f07f100ce3f587e9011e00cc5388e83006629c400487e9011e0254028885d15e901460198a710fd2023c938803314e200243f4808f00a21e0402581fd0fd61fb4364805f077e05f402c8afb0cd61e8202fc597088629c400487e9011e1e0402584592036209c02f881d0c42250c484405f93c602f459f4051806629c400487e91f7e023a019c5c3012a012c0fe87e9011e1fac019834700be00e440886e700a101e612681ee80bf002466b8fbf0f0221742548af715f22a345798af50c42077c221859704e100ce02581fd0fd2023c3f587ed0066002466b813700be3efc157808f0f02016442e8af7151a2bcc2218d7680b30164446405f80823efc3358781055e217457b8af915e620742d1404190ba2bea019c7eb009602540fe87e9011e00e40288039008a170c04a87e9011e1fac3f687db0dce2044190804117f6274c5cd86a90066223402f4033830600e42e1809500961fa43f587ed0fbe01e40848157121a1984097803280f300543f587ed0fbe126c03c8dd121b101062e186e710220c843f48039012a023c3f587ed0fbe270404f845f0ec601040ce819f0e860ddc02fcfb500be05dc0cd409f8dce02543ed86a7013e097491a81cd0a2a005421740419382170c3738811064200e402287e9011e1fac3f687df08be1dc43b28183039a042406980ef21b206fc7da888d0082017e6c4805e813f1b9c64a89c10b8620441908039012a1fa43f587ed0fbe1f6c35387c3085e1de400a81cd04c602d43a18fb50336017a04ac04b0fda1f743ed85b5012a027c08786e7080229c413a83690d4e1aa43cf842504ba030c3e181990ad5027e20087e9012a00e42da808f0fd629c41138f6320d205e4913913f0886))))) (q (q (q (ReplayFast.packedGroup 6 0xa44041901701ba13645c340fb8522020c07d814700d21f6c34c901680d31c940348722817f0a4480b836f052202fc4279016817f00240a387250522020c07d872300d208dc0258817202e41e456b823916aa2dc41d883cb06d6000c58284a709d61274195822505a21f743f78b5f0d8202fc47d89a10ffa165492186110cb902fe3e8830701a602fa168c2911092405a11cc291028e19f439180830e4a08dc80b82390796000c2758009216a3e1205fc0bf015d08e61489017109e0a440419017028e19f4104c725046e2e1a0a3c2910096205c25d8147040700247c2414780120a44025881716aa1cb45b889fb0106405c3e8875503ca2cec0a38ad711e22d7c3608b050656040c1d883c90796211400184d704062c644a6844124861ff44cc899718fe2e8c81a840f07a9080e36087d10b361ff44cc899718fe2e8c81a840b07a9051e3f88d508207080c05640fb8522020c00a82390d0a2fe407d84c709d6040c469820923f22732081c29101062ec45fc801504721a1426380fb09d60a440418103029a051c3314291801201bc22b40e38f72038c3cc8002826f010c37b833d00de145c2e08b870082199432e848d02a6133c09b861a850700244fb8aed16ca046c08b80b483331f843ed82fb250d01b615b8f5d0bed00ce037804a80331c540cc8712802704641ac40098066004c004806d15ea16d400c880b068e2aa213cc723171e128451c8062841308e402a820884d315e416a42578562046445d92a2837f06fc576408f811e2dca05ac495092202d2044ca01011108c619882ea845f0a8c13440298586200c014860083770ce4161880300520bba039c0730d3e406205ec6810fb602f4070833907f105be16287f106720f1c0148c8902de0c62033c0670d5101664cb8ba313320abc6d7891b01a6328a025c059168e2be44328059168a012c12b8aca807300e42fe41898fe208bc426411f84222662025cb4500962ac457c8059168e21841d6404b80b22d1c57c832b05f22d140c4804b13c6218442d8b4916962d047028ae304a22d0c36e8673023e06ec2cc859d165e2c34636800f24d632f20ddcb4100b22d1c57c832b0ffa3e9c16886cd167e2c343b085170c8e065208fc3b306fa0abc4cc8997190a23fc5d1838f1a0e3654171802506ae02dc0af811f123622cc29082cc831301641bc8af900b22d1c1488b1f1e1a24742db8188807f093401f833e82bb22fc0dc40c58b6e0ce40ae408981a20d84062404b95f201645a382d306822cbc57c8059168e0f04565832b01122c342cd804b04f21ff2025c059132e32dc1bc8059168e0d045978089161a166c30e8325009502261e08acb07562ac41578059168e2be41958283170e0d0459780890462145c1ba8a951682077c3678349133a265c5ea8ba31b2a125c57180ad12ba2d0c7028673169206ec2bd88a4869301645a38b870506145c5a08375152a1b3c57c83c115960cac1a08b2f011208c43fe88610b322d2458f904b06910eae02c83ab05050f06141805904ad0d26786891d0b6603e4244434195f201645a3863705a5022602c8b4715f2022414843258a36009c254428380b22d1c1488af881130c94141823115f201645a383410c6e0f245978ae306922cfc0448b0d0a2e0dd43e38a9516821cb4314886115620eb66558b48811301645a38231064a0d0431b8b2f06922cfc1e48ae3079a2b2c15b8af906560ec430e89e308ba1b642cd87fd133a265c4918bd5174632dc6ca8eef075a2d04025908b08860f540f083c309b602221d6caf900b22b8c4cc8c8514122ac41d5ccab06f10d2602c8af9079a2b2c1e48ae305063eb45a08b430ce60d24586844324e62a5437587c30ec20de61bc8b488693145c37487c886832be402c82d3168d0c9657c8059168e2e1c169c85b169508c657c8059168e08c45a58b870f320a464328b4484632be402c885b168d08968f88224824b145c37487c0822b0a4436d81b317bd01a611b823100d2000c24e81150249025604a87fc85a32a5402c8ec7168d04de2dd86f7026d049e37881c902ee28c409342c9877a0a5a13ec7f10d4202a213cc6cd168108ee3f8884d24a605ca062c0d10ace15ac21380c500c500f601e823383fe2b52113c82112360afc053421d8cd624b20ffc861158500f65618013007a3762090c5bb024107f641081fc805f20943ec88db1176241c47189ad06aa1724416821d005d07f645d82d083d339c493041e58fde1c7c6d88003127a44ca0e6cb290a3e04120e0c82d1a2e01bc1f7419383c60eec182405780ae08f20bbc0bd215501b6036801282930abc13c413b8b7612e209bc1e914d2000a086c0c9017a274a067c4910bda172201cc0871315006600c8e3d0071006601e808f00da2bf401c85b510262b0c0678a8d032605dc00c8afb046619ac0fe882b14a224e441f851b0275033e01c85b5007a023c6788f92818714b40a4406d807a030a01cc03d011e498c004c039007a023c42a806d0dce0022036c0331f0d00e6067810d007a023c42b8039104e150c11d806d0466016428f8aa915e62bec5468afd1f9a19ac0d98af71812257c45282af1d0e0eaa086c34914e200f40478855007200cc58a8b511c2a3f3462e90e881cb1c947f087c680830604072810c807300f404782270591004e00980410071029e4bb88a50e26) (q (ReplayFast.packedGroup 6 0x33a1a2c01d06fd0d062e084828557132c155425586720952010c02107fd068e2e081a280530ce401440bd984602f213ece0504f9073e29781ce867f208429c43258dee29a2093c343024d09fe13f817e84ef09dc0b14085810a064218dc45d11110806100808e8247048c0f9431992ae04aa18bd24302f50c5694b81a085fb47840df42efa24e0682175cf53011d0b56707817a85a70fcc23742a7987a0822147cc7104090a1e3f88316810f021c11dc98b0ab502a64ab8b010d8e2aa4711829106421fec77489150d4201bc3f8804b1f820d4c57f80a90dba026c1928af70ef219cc1588f9502ce311c45188db08722bcc4af8bd511ba010c2e08bab03aa08ec1e69275062a18740698e2484772c0400182a70a161bc4242896b15f507ae2f2804a80831bdc53480430082145c6ef800309f613e43e08e510daa19743a889e08383410c11d40c781d2021c4c585fd0ab600b40f5847703820a1c14787e3018e0fec39541378dee29a409b42d1957a05ec1988b0483831fcc074833d0635002600481c08553002471f41e9801207a20e6c00903990a46004885085170024370409f8012027a07fc00901fd011e004804682670024099427980122602128c0091db100de004803680ff002403f4249801218ba122c00924c108e60048e7e846f0024238423380124462115c00922cd08960048d42843b002422b42198012401a106c0091e0508260048a9e840b00244fb41f380122c0a0d0c00916c906460048ad482ff00245b5417b80122dc20b1c009162d05860048b3882af0024594414980122aea0a3c0090e0504ae0048b5c823b00245a9410980121bf2081c00916ed01a60048204808b103c1c48096805f0024022879100de012c0c8858704a2020c03481030d4a03dc0178b0315b62bec5618af7056e19ac360852512360244479896d13322bcc28b837507b62a347e581df043100be3c880450322161c1288069020603dc352808300de012c084811d15de2cec56b8b5507661494195866b005e132428b837515410476430810980121e4402281910b0e0944034810301ee1a94041806f00962b5459c8aed16a614941d9866b005e068409540f7801203da034c00900d203de4958b5c80d300241d887910b0e0644022806f009601a44a58251010600bc28b80f716722d4c292866b007a04aa07ec86115f503de1d880691296094407b83ed15dd03de3c882510b0e415c3c8804503220ec4034894b04a200bc2c3806f0096149428b808302120adc07b8afb0cd6246c47985c101f60f6c5e08a8c81f71bdc50640f78a2e020c195886116aa19ac2648aa1007b1bdc02185c11d9900be2c3806f00961c1401e85eb005e04243b780fb15c22b6c29280f681f71dbc82b852501fa2bec07bc32b01f603da07ec2b70106024458c80e590c22bca048c66b0a4a24b42cd8443012100be004808313ee03fc59c8b1716062bb45b88b530a4a1b0c22183830cd6246c45288bb005e25b44af89a71202187c311827b082620b41ab824d0e92014608b81ee807b0024037804b0106014401e80e513ee03fc59c8b1716062bb45b88b530a4a1b0c1c1866b13b201b448d88a51176078c0f080db01b224444af890108260d541ab811701fa22dc0f7817f048a0f9207ec8d105363ccc2be40e5807a020c3b780e515b62bec5798af7056e0872072c76f01f603dc29280e481f719ac4308b5481ef020c072809510c22c62072c861167502562cd844301290146004805104662b5a028c08300de012c028876f06562b6c57d8af315ee0adc33584430a4a166c048c91b069501460048b8110a201bc025808313ee03fc59c8b1716062bb45b88b530a4a110c3618383065219ac48d88a5117625044b6895f12023234209835705fa078408b89fd0b0601442ca861d16523de4771403d807a2b5a034c63b0a1e024432e86630f2218ec42487df0fb6064492588af030603dc07e8bb313da2e9403484a7015d02463c881910c76492c42487db05161f7c702850f09ae161c022806f009620ec80e88c301f6054c0a681590cca234c04887230e5a32f42ca815902ae17ac07290ef2311039600480dd0ede020c42887770ffa266463f8c2901ca04260ff8ad681cb26641578301006a246a048c0090a1e18ec0c8924b1c0a1e4442487db0516407407d81530cca16540a687df02b20ddc4698157027220ec2c388c30bd6020c1a688af09ae01f4022806f0096123c253871d012202bc3e387c101ca034c35e86f7041a29240848ad5162e2ca45a9817b15750426004885101061ff44cc8997186e24645d185c90b9e2fcc0b0811d0ff2270c45988b51152092443080bb02922b0a07dc79100de186c2628ba481bb002459c8b1716523ee45a940458cfa1e443a7872301ba01bc85a850f128e01147d6800307964992022c0090f221d3c06e90b50a1e19f4391806f0a2a29b42568587024a06442478103109e1a94128861d0caa194431e822b01f609e424d86bd0dd601140a38b39162e2d745b88b2907de07cc0588108828f20ec461808300de012c04083db0ffa26644cb8919174632dc2e489a3234a33bc15440fb8e9e19f435481631dc103763a78344817f00247c287f10159020e041854100de37ca041c00901060a4480b87911f09020e1489017010602fc0a380dd0d06082206ec0fb017e) (ReplayFast.packedGroup 6 0x2e40f0805714f102be0558291029206fc0f9807302ae0684057824902f60874019851f01ce23cc39f868906fa06441d98205198e04ac122867303c2497401c88e501720f1c53e40af8e5a02bc0e5c34b106102be0df81f3015605241be829103220ecc07f86dd00e6055c0d082050e5a147c0e5812b0ce6073404f8257007222ec03689d912da239405880b91202034c0f181e114f208ac1aa81a5049e044438480af0e721a341a281ef0d62111412640af823a1bac19286a90fc21f8c33f80ae841f093c2e2810f0c4a1ce4126921a839701cc0ab851f037e07cc0c886dd0342082409581398ce63462055c0ab049232ac0ad410f86ae0d5408c81170e1208840f788410c4a0932055c191037e07cc1d980ff0dba01cc0ab81a1040a1cb40878139025602ac33982090dd632b46558caf064a1abc3f087e30cfe05ec2038383043a00cc0f885ef0a3e07f404f88bb0c3a24cc480832f109215641ab82fb042504e606b8c1702f5043e39681cb021e035c0ca817a821f072410481bf0dba01cc0ab81a1015706440f9812b0ce6346428f803319560872039c0ab075a0f143968139055a03fc03981cb0386407406891b280e701cc1128e6707320e6c306842d176e043c1c84139834202ac39683c5075a24740bd808303e60f040b18139037e0e0c0798191076604ac1048041048a1b440ef88f319aa23fc8b84139825607cc0b1819100e6082402086d103be04e405687dd236603341b4860d041d04e609581910342023c11b82a919a901ce3758072815706843968191078a0eb448e817b0e7a1cfc04181f30d120f040b18205029208cc14882af10ae023c0198067037e0ea41d980e711e60c4453e81a5025609146ca820903c21bac09d81b90156018c4628139047d0c460df820511ca23f41ab8355022e1c3411183eb0622027a033c03303220abc0f280ad02c204ac3ed852506da19cc452820911ca1bac03343c7837223041f543ad8e5a0eb21e2c72d07890f0639683c1078b247412443c18e5a04841d6c0d7123a05ea194c173109d0c963408cce845f0934117431d8a5e3952174c5eb0aa501ce0e48cad00e61aba144c2af03be0524656820884830abc0df80bf032108be39a873303dd013e027897f0e99089e1108223008d084e058821283f703fc7ed41a790361e343c787070b9a046408b80788027206c38480130639067e4108919033e12542e4419f9232246c79a82bd0675063e062808082b706840bf872f0239035e0d0873102fd030e29288bd118209340ba857f03f6035a045caa90292022c017818e81170ba40198aa9034e030c0cf808b15562adc4108e3315662ad40a48e050e32145c5538aa51f6a056c0828d1913322a1c7e586f71b5216545c386650cba28a44fc80550c8d056e019883b0a36147c5bf89e91559030e0a4815b1551022e554814901162f544ce80c302b70a4438c818e8187052455a81a715662aa47e5886510c216542ce859b1572030c55e408b88ba089c0d38ab3064a0ba40ad8149156a2adc36081c71552067c0458fcb0b2a16742cd80c3955a41444f4408b954e00cc4108ab51552272c4cc8997174608bc557808b154a3ed46ca8105119a030a045c08b038108be0a48ab5034e2acc3608e33006624b438c8fb482b711740ad822785221c647e0909082b7069c559815b00662adc4108149156a1b047198aa910ca2ae438c8fb5125a2abc636800f07a1069e55a8aa90292069c1928329044d071e3398789185504ee37582a30f3e1f0c09d81c7045d04ee1448240824304ec3b8812086532a9c0178ab70ce600cc4108aa90e321d846af841b032a2a9448e8c6b0c2a097c1318aad0a3e346454386eb126205bc357867f085d0c960d38e0505d32aa40a4822790c22af20d3caa9033f05240c7c865157102a64cc8227132d01065be81910652082201cc2b11e8900061488e2315fa02a407a800115ee031c01c80e9075a2bfc30e863706c20c9429a88210ce62c1c57983b10f0e1b346b3884080030a4471180a90642000457985c1008204dc10e4001852202a438c8aa901520a4457e8e2301ea0f042cd86cd160e0874000881d0c42069c6e78aff128225148298c371232248c5ea8af513e2063c1e285eb13f234542a98eb104860ba2000c29116f22aa41068afd0152388c07a821d160e0f042cd86cd0f520d2c1e18af5078a25146778cd308da18740b2883d000209ac0cf81810cc614041e3841b15f50f1e8458c9f1ff9067e1a580030a1e198c01fc1831901000601f83d312420004606819f0d710f1610e8b0717aa342c1608afe878716dc00e89e88783146c28e852515ea00cc2db89e90439062635b827b033e00041e940f58872021c0c580f515ed02a6148827901521fc431e8189093e3f7a1d6c02d00710eae329921283530abc0d44077995601da07cc0f9123901963ea8064802f110c00b40cf9042033a05ec67f01790dfe2e3864886f3171c30d40118b8e004209ac5c702690dde2e384ac8097179c025436f8bbe012a1b5c5e300950d86316804a869717fc02543238a6e012a00ec5310095001600e800483530c8c0d440918d86024200cc821003100de1a1803686930fd461d40f981f23c3200bc59b002d0676292819c865b208c19643478c2611320d3c525034d05be3758d6080df01bc0b740cf8a3e))) (q (ReplayFast.packedGroup 6 0x3be21380ee808301041ed81f2829f023c828801d0a3609e410e891d1c0a3c34307872d1b0231bc7a4892d080e03bc58d414787760b22035c8210e0a0014102871300d61c5209ac19103f606fa076c04700fe171430e91e8819f0ee440d8841019e26dc10f897903a5011e09581f30f0e19cc1a5860f02ae147c4fc82430bd6206c3828005040a03b445d890112f61c4c0e984951c0a06fc1dc80cf0446189c023412f8d86014a076c9f90ed216e44fc81bf056232a40a4407f82c60474361881b0f0e1c14002867302ce3d240b08407063a01fa075c831106a099c1b7836b17ce4a52023c1bf0342001438a82210e26081400c849305060e0477e804681b7053c3b840d78a5a046c65040b381b6036402340af840a093402380b303dd02ae02186f10a1617046ee8e171b95004e56b80bf15dd0016396801301ae05ec002891d02ad021e2ca859f0269001639680050026056c06b817b034205fc39a808702c214740558279034204ac339820500661fc42dc883106a6026c60b8173104207cc2f587a302922134135837d0562187445d81fd129e0edc79a812f0b9102ae009827909ae021c0b0851d0342004c0bf87330e6a056c06b817b000a081439680330fe216e4418863b0136305c426882103e617ac0a483b102560ac41be80af0ce6240412b915f06aa045c110822e810f004c00280ed034e021c00280ed0156004c0768005034e03ac00a823a81d7004c0ad80ed0c6a001406b817b034e03ac2a1872d028d06ee2f58be30695051e0a391d10d4d069e27d835304f103b6009800502fe03b4047885d03e503b60b98c6c80271cb4009883101d9067665685170dd245fc91a413f8a2e1f1c3e0825f0dee0a9209ec831043901c63ee88af04e5004e076834b0c1e055c28f89f9034201c4047881b0026143c26b85eb03e60014396812b055219cc09e86210c4e058405581631c0a06fc1dc813f06f60e8c12f81490f960ac471886bd117625b448086b122be0d5421e811b044d04fe396883301d904f63398243040a033c087ce05037d033e28f881b077221044db8919019e067a076c071043902ee3108432815703a404940138e5a004c32680ab0c1e407410e85d3170d02ae009864d0c3a17ac0f9800503421cb40ab80ab06c218dc3f9802d0a3e023c689821d13f20a7c3e3828d025619cc07682ad01d20c7a055c0130c9a17ac0f980ab00660d2c05d808e81570684095867302ae058428e861d03e60814396882100e2023c1bf82a919221f0435e849902c61ba4124811d0e721cec70281bf0772067c7eb40718e320012009c0050026023c3f8813e80a3018402e8378802704f4055801300a201c40bd40bb90ae05ea028c68902ae058428e85eb03e61ea400281a1040a209c38c834b13f2184c202808f1042090c0df8621077206ec0a4837d0562043c07680cf0e1a25544838354802704f40ab80ab02c214742f581f3000a06841028249023a094438c834b13f21ce439d808f104218840768e05037e0ee40cf82b1057e0af44db88410e12069c4a78955126e241c05d83590026014205dc51d070208f401088a901761562076c8211176253c2e585c902221c1c7ec83b1077206fc1658f5a815704f40ab85eb03e600140d082050e5a03b4124811d0e320d2c39c873b011e20847028cab106606fc0a4837b07720ac405780aa81db04f4002872d033a074400180ed13f21c643d3812503da1f1c32b85b10b160ff422a41ed84be2f220e8c0050b5627e439685fd01d21f944c581d10b163e7c1698d1283a31fcc18f81ed051a0a044c5858d0cae1f1a0cec0050fe6087409fc173109904f6002872d0c1e40741248e5f0242058c0bd81f30342058409e80c50292215c0479043037e0ea4073813b12da082409586d11a9904f63bc82a90652023a09ac19d02c1028e24584fb1d9901ce375820880af04d4051400580ae00141248e0502b500160028033011e015c038840502f501c642b81f2800b015c002817b00e210140ad407180ae0014702817a80cf145c6214005800a209c10e400583421cfc06b81011042015c03981570322081439681e5015a058409580050ef21e243c58707024a058c0388209195e052403381f280e3110c2cb86730bde147c0ef836d0da20ae415d8e4900ca027406d893312320b9c125813d1fd9001602b80d7015a1f6c09581e502c201cc0ab85ef0202147c1a6819103421cb403882af051205246578005129e24dc4b785dd044900161048191055e052439682890ce61cf439f882103e601040028c0d2206074435e816322fe145c91a400583e60824157814905760ae40ab85ef0a3e1cb4499890f044a1af43748d3902c625cc2cb84430f42237468f824b183216043118005081220ac17f813f052a011a112c15722fe1a9c91a84070a2e154c2cb816280e304ac33980ad0fb607940b081570bde147c4108191039a2294479896d126623940f98225029232bc104804103be34fc35d83090d7a01c48dc4225815a1f6c0c88a7d00ce06947648162842716ac2c5410f8a3e013c2f88117015e24044a7835d0e1e173a057c51f1d0a22ec33d870d0e160cec20c40ab920226e408740578dba01cc0d081f301560a44057815b02fe1cd439982790d1206fc0a4837d03220ecc0ab82050066147c09586731a32497401c89d911ca) (q (ReplayFast.packedGroup 6 0x3b62078021059a0cec2f881751e6903ae57886c10cda27fc1758c6f157e3f2c4cc8c7f190a246c16c8a55127e39f417981ee81d302c40dd40df8366208428f866d0ffa016c4cc82b3056a31fc61b893f0d2a02ec010401b801609e400e801b0ec2216c57a80df0246167457980938a2e1ba409280e90f963244049828481bf216c13c801b1c0a1d840e5801d15ea147c57e8aff0ce632ac623899715b62aa415880010ffa06bc3668a8d15e624c415182a10a2e04944fc87a7107213f48fc8c5a805b1b344988b088037002c13c87a9003a362c016881d0226216c4ea8af515fe2bec57e8adb0a3e1b046558aa90002311c71882b112be2324472896d1ba6295449f8e7d1a1608a444388e1003603d454681b304d902ee28f85f1212d00b61a580eb04f232ac6c5801d02261b7442d8af515f62bf45548adb00022bdc09186c105621ff428e8bd8801709e4005808f046e00b43a880bb00f320c403c834a817706446558149055e0a443a88705003a055c0f9811d025619ac70281bf00fa0df40f482090296147c09688bb0fb209bc036825711ba24044dc88ef03c608ac1aa807f1afa046c06f8f3311ae22c203fc81d0c4202ec42081630ef2145c37b87c0805b002c04782790342011c20d800b0342064400e8157011e09e4128812b0552044c0df80ff005a05840cd851f039a26dc076402d81fe206c023851d026a01fc30e920e801709e400e8129001632ac148819b00f200b45838b2d15b22d8455f8b570a3e0abc3358e0515e220941eb891b15462664012407999561d44702867d184220c403c8c6b02a227e209ec72906ee098c4ac402d84f204a40cd881d001632ac1488751003a216c57a8afb15862bf4554851f0cd60abc193891b15e623cc28b8e05111a2f0454686f70c8e41dc4fc802d23d101e6160820b0539002e094857304f20074089888d0dba066c0058b07165a2b645b48af116c20cac28f82b7027219cc08288a50fb22a8c4ec806d1332239448381e1004a1a246558abf06fa33ec08c803906aa3bb410f815d1159009600e8b2d04f22d5c0aa8fcb1636165428b86f70316010c2278037091a10d466c813c8017069c13c8079029e04a40cd81130dba223400e885b13aa2bd457f8adb15fa147c6558bc9056e002c3c38673020a311c554837b0fb222ec4ec89b711ca39f412b82e1004a241c4bd81e3041e006203cc079034f216c56140799b1604a40cd81130dba223400e822505223ed442d89d515ea2bfc57d8adb15522bf428f925d0f0e1b044ec895f11ca3f6449f8a5503c639f4312862700f1066e1a580eb86460d8407541558b3a0cda09ecc6b033504a613c813d0ea232ac0948e050cfa30844188c6b13f20d2c12c815184c6264c394895906ed04a613c813d19560a4438287a9003a209c089888d1f6a04a44ff8b07165a2d5c4618b3d15b22bc455f837d040216642b487fd133231fc6428349071e08c45b0866b06c647cc1d7412984f2044c42d807d15f639ac094414b86960b0209ec279003a052c3b08e050dba053c09e8b07165a230c59e8ad916d22bc45b085990ce60adc68c891b1546266437587fd0d9a09dc28b812500861704051413d84f2052c70286dd111a1d8400e885b0432185c57a8af715862bf433982b70a3a04f43c38fd90c420d2a0a7ccab0521052e13c801d1b16044c36e8129160e2cb45ab88c3167a2b645788b610b320cac15b8d0e8253007442d861715ea2bec57b812315862bf415b851d19561b0448d82911a21044e702827881f30cac09440ef852e093411482dd082e35ca065c4bf0982347a044c66d1741021e63f8c3712360b7c604407d903e1d72025c51f082e3c12013c409092a10ec44f401d81de00741cf861918d6012c019860f17520e9c0aa8151004e16cc330808904e218ec31e8015046a0ddc2bc872a804f007430c839f01de2ea41d38155176a009a025c01d20a609e200ec01d009603bc3078f0d175216cc11380f90ae210ac3188113074e145c0a88666809709e4307807d02963c3a00ec04b074203bc00e860f1e1a2ea420d8c6b074e05442db82e48097012c0a580268097069c00ec2790c1e106c13c8277003a0684047812b123a183c07781491c0a06fc158807f0a36047436189dd0096021c0658488803b24740a780ef04f2000413b831b1b1600744ee414f84ee0c6c6c580ef04f2381436e885b157e0bac5ab8b6915e231bc0a7837d123a2d5c307872d13ba012c4968b3d1ab2167c058856705c6101c21188ea803b03bc5548e0515b60ac436e860f1e1a052c00e8d59125a2bda025c60f00963c3211dc205000a06843bd80188233209408c90a0845f2bac59b8b5b15a607ec4128c19119a0f5209fc34f17ae064a03ec3c30b6e183c1e785170cce060c0c089dd06fe30b403e84fd027d052e307921e809705540a5856f1dee012a0b3c3310001009e30788310b6e059c01342278a5e1fbc2cf863702b507b6412875c834f009c06887e50b6e183c4188ba9006603bc3b9864b1b3e13341a3865d030218ec5c3801112962fc200ec01d02aa052c0f6856e81df069c30780ef23e9069e2ae860f034d08966558278834f069c1cb41fd887e187c6e641fba30a2baa0f6c04b1cea0daa0e8cd4f15f9069e06685b70d3a059e0b3857081df0334077416787ee26fa0adc7451ab9) (ReplayFast.packedGroup 6 0x40198047037e209400e81570a3e07cc1028cab072e40241a9807d02fe040c39681a10ef205847e2816300fe08240848299012601bc4818951014e228c03c82bf0099029e3358d731b06257c2ba831280f30af415f8825082e03b41da80a6809b19ac412804d00f226f2053c2bf057a103c14d8417104a03b40f7833b04420e041ac406f978e26145ea8deb0f5e353c203850100dd024e036803f000232ac014807d02c20e5c396811d025600740ab83530ef23f140b1807f0212040c2f5854b23ea360c28884d100df10e41a0403fa0120004019801d0052055c28f82510342208401f80ff114625f446d88e3025607344b6809f12be06fc002811d00da0814655806f02fe040c0b0877b1ae6353c047cbf70a9615d40b4403f800232ac1d2803e80db305c0364089a1622f32036c06d00023f04804806f00db01b41618397011227e402a826522190226000806d1956305c014801d040a055c08e900903420e5c396812b04fa06fc36e803306a61de4049816300fe0424081825102c2147c8fa84d10a220d04906843903e901fe000900919560d4c1cb807724ea1e8c285920d13f201545f440778fe218ec5c381731f1d01b60148161005206440008033003a055c28f81f3040a32ac1cb8c1720120e94396811d0342094401f8821037e03fc1d9891b114a236c45188f31266238c0c38077008208241458e1d00da075c0ed82531e9203640764077805200740ab800120120684655817f182e047412880331042147c1d2803f01fe22944af8191037e246c45d897b12da25041cb872d040a0b5c0fb812b02063064303877b121635cc0e986930186087c0db402980ee00a403ecfc1000101de8048c17005201be00087ef195631b42c383a5007e01ae0f88f6c805300a400e81231956015e27f859910ca2cda014cc17005100963398024808f00041ce806e80530004019801d19560e5c3969009074a00fc36e809b09ce014c023835305861de48588d8b020600a443289d515fe2bf40498af300ae1ff4190806b12da2eac0ea8287170e000c285920d13f2184c908406b8a3e31fc61b8979123602243898715057e0af40d2821f016a01ac8a7405793aa147c4cc80a918fe30dc2f88057011100a60008cab2012014c02381031b160d4c85887790fe2007427383a5007e026c36e83970e5a00cc58089f316c62d6c0498b1500fa1ff419a82a70b82010c0148061099a134403b848d090a18ec5fa8f4280fb27cc28f8999015231fc61b85f10d26015e02b855480a72bec4328b50808f0004019801d19564024273851f074a00fc04d86dd072e1cb402388650da62bfc561866d056e0cb448d88a500a63d24546896d133224cc57984070ffa0c842e0804300fa14443b991f501d2408203ec48508720742023c00100660074655900909ce147c1d2803f01361b7413f80471332040c3fe406b8be22f4202bc0b1034a2212023cb6315a619b492d403f872e00cc1ce82c5106a27e412d89d71d4a28941e5801100ad00964cc891b133a2f544cb80650a4614f4181401b8eae20c461081590cfa1c94391825917ce018a005c28f13bd000600e8279001600040f9808f02ae006c0128cab023a05240958113037e01f401f80f50a3e0f5c0638208807f32ac0a481bf05620ee403e812b0cd61d440b082390a3a26e471883d71282082403f814a803700740008157011e07cc00582790342011c053859502560aa400d8113037e01ac30e803f0cc1006e00e815703e6006c08740a78002023c0d0881b04f2011c002801d02ae07cc102800b022606fc09582a9003601ac30e862102c247a40b1809308360472049c51f0ce61b0c09784150b0a1a4415f85f100f3029c4af406b8a3e068433983b91036001410280cf1fb221042f882bd057e26dc4bc806a803706841548047000a32ac0a480f5056204ac33983b91036058411c851d120225ec7ec915f0e261874088848f03d500060058279003a006c655802500022d5c5838b2d157e01e42cc8113167a2d8457880f5018e147c41283d7154501e600d800104f200945ab820119562afc175801d165a2c1c4ff87510e0a002c3d488270ffa266461b8c8502262bc46378e7d141208c455180c716c22cf403c80cb075d01e63358c8518fe1a4c348836308060dcc15a85eb24160b8a000c27900360094655800b003a01e4049811310b62bec57e8adb15520004091866b0d820ac40638a8d036603d428f83ab1a6503d619183610bf9024e13c800b003601e40128cab1c0a01f442d8afb15fa2b6c55480010d8219ac7e582b11332152471881b30a3a2a340638af680f3007442d8af4804b1d4403c401b801609e400e801b165a00943b080f50b32167459e8093163503d600e801b165a09e401287610396147c7028af10dba2da4583800b044a0bac6378abf06fa2d843398105035e229401c89991546239405887fd0dd60c9467d86cd034a0cf458d86af0a2e049420f85c10086042c05140eb838e19cc28f8443004e10cc7be86230379009600d8b69003a2cb4583827916ae19b45b080eb0b322cf470286dd15e232ac1758c6f157e0df407a8999004a2a8c79c854507ad03d66428547123503ae00e801b165a09e45b48b5716c2044c36e8cab01d5007e92b86c114aa147c33680ed0d2a155c2a981430cda007c05a8447113d)))) (q (q (ReplayFast.packedGroup 6 0x44014800100662f240258c6b003600ac0258011005200040198bc918d6006c02580010046007401f87ef18da01ac2c3404b880a0042011c0010052022c011804b005a06441578033005e06844108011083617ac6af837b0ec200740ab851f03e610140df812b027201cc02a404b80960132027ce9f0e29012e0008033003a008c0ab81f3002200a4045840506a61a840df81ed02561de400281a10ce63f04025404d802200a40008033080a2f24635801b004600ae0c881f30002004420281bf07662f241bd803303da00a404582af052205fc00e81570a3e06840958673114600e412b897d017208ea011c011000200a40458033003a059c011802f1abe106c3b0837b0bd600b40158ac315ea2bf457f82af0a3e208433981af094a1f64546840711de1bac6da402b804600ac016c719000100ae00880010046106c2f587611abe00bc014808b02ce00cc016851f009a013c0158ad113f2208433981af04c6129454484071f4500ae011804f005a01340088001083617ac6af837b0ec200bc014808b02ce00cc01589990ffa1af436686cf00aa2c4c54d89f90a2e191a02ac51f104219cc25287d9080e23bc6f386ae8057008c027802d000200cc28f8011083617ac6af837b0ec200a40458c8514f2069420281ed0055013e0148e051f69013600080330a3e00440118d5f083605642f58761005e00a40458167003a2d645678821055e10144fc8c5b04c600ac4cc87fd0d7a274c3e586af0cfe145c66d402d802200040118d5f083605641bd8761005e00a40458167003a2c8c5928ac7080a026c62d865f009a23cc4cc9267005a1ff2026c2af006620844ed8c8511fe233408282e306aa457c2968223022e0a6c4538098804700a4000808b02ce0044019801d009a2bd457e8b010a3e10145e486c703da2b6c1bd87fd0562266448d8105186e32147a78aff034a008a026c00100aa00a4045816700221a240198827080a2f241a986a103da0dec3bc809b0562013428f886513e62d6c5b1867324ba228c45d8039126623944be890101720b8408c80191f82093c59b80cb009d015601480010116059c0088033080a2f247da81ed06f631ac026886515a62bac0fd805516c6006e3ab867d003620c40ca879b04b204f202acb5b0a3e19cc0d7810524ba09bc3ec8a9d133223940ea87fd05c21af422981a5042a170402182930351008e3ab80231062101c174404d803a139a00ac12b03220abc0e64011800200a40458033003a004410281f302ae047428f801504fa1c641a986a1037e1b740bf81030ef200140d0825102560ac403e81610472012c7c88f49129e25ec047404b8562147c1028239114a24044bd8933023202ec00c4015800200cc00e801102ae147c08e81f3040a00a4045819105220abc00a8705005e118c0bf8103025606fc0f6813f0cd6229445d83b306fa257c472890105c635f41aa838f016e3ccc1b188d105b900560008029011600440c882af052200cc00e81570a3e04740f98205000a068412888210096165409581cd025e229445188f302c6257c472897d032614141c78015067e082402687ef0c6e31b42c3815b07621de44c586b50e2606140d880d5016901360958595003a055c0f98205000200a40458161035603bc0bf8e05008e145c07d404b800200cc00881a1104209440028029011606441578291003a055c28f811d03e6081409581cd114a236c45188f312662394471897d032602ec025833f002a07bc114830f049a051c0af80d502ca0c142e881e1016900560da838d14f100460008029011600740b380110e32040c00a87fd006b01f401f4015800200a404580110d4209f404d82b11b161c6436e8033003a266448d851f09cd00460008033003a00d42ca8011005e00fc3f7863718da161c7c0815b04d2262c0b58347053a0054330837713f201548c64011806a16540008011009a1fbc31b8c6d0b0e003c0f8815b1eda014e1e88fa9131605ac2c580150cca145c22a404d806a004436e80291f6a362c2ca80010116059c41d801d0102230c01f8517123623cc02380fb19ca16648d24047800218ec92940118b2a0004019801d1c0a00fc3f7863718da161c044815b1296262c27881410b72190c0c189f900aa0044116403f80ae048a01ac0290002022c0b380331076007401f802f02061ff44cc899d17aa118c7da81ed006a1fbc636858704d21de4023891b0a36147c03a8b21077e2c8a023c0530cd6011c5ad403582061ff44cc8c7f1852265c65b8ba3118608bc4cb8cb71332246c01a8047159a2d341af8c190601011e3358588807f00a4000808b02ce00cc00e8d8b008e1fbc31b8c6d0b0e003c1d88779007e3ed436e81f107a23db40b5804d0a3e246c4cc87fd18a230ca026cd8b158e2c8459186c11f4e26741f1804c807f00040238c6d0762161c31b87ef1b1600a40458167006600740f2894b020613ec3fe8999132e31fc61b8ba3009a147c05d803f12362084568830701a6084a026cb25158e208402c40479b1600a4000808b02ce00cc41d801d1186011c7028fb50dba246c4cc87fd0d7a398c61980430b82145c6d480a301f61a9403d83d0808f362c0b381030ffa26644cb8c7f186e139c05d803f114a20845b1886515fd00fe08180a1055e0ad48fb8363159d00a660b8029023a01b401f812b0cd6) (q (ReplayFast.packedGroup 6 0x22c0178033017e01c4033800d10c201ac0998af715b62bcc00d867305620352029c86100ad003613a800d02764072007c03503ca18dc3f78fc10b56492c636800f00a6056a031c6cd01a9005e5ac89ef166a2b4458991551536166c00b87fc80ab0abc0d7403d8dd2145c2e0803d0316010c19e84fb02e21b540318183015500fe4308afc807b145c01e40398d9a16743fe401b8d9e1b34547400d84ea181437583248007003401a802f016e09440a4811d003604ac07f820900721af436181630a2e16cc1ba8b870cca2534151850d0302000a01cc00d00f608cc01a802f016e09440a4802d0066047400d8039037e079405681610fba149404d84070b6e00fa01cc00d00f608cc0f98035005e02dc12881a1029200b4019811d0036039c479808f0322341c0698c4f02c2149402a809b007216dc4d38407016215c42f58058811f003403d814901ce25b408e8035005e094405b812b01fe082411981f3034200b4019801b0206058c0e38fc102c214942218055013600e4047802b04f6269c074840b120e06d40d68119015d040e01780b7006601ec37b85170b6636a47e08b8702c2197429285eb00aa269c02c40ff805a00cc03d81b3136a1b1401583870a4a06fc0f2816080573a5c04c40258056009200fc02b003d03b601580ec81af00ac09c40518056035a000c00100a103de000813681eb00041bc4069805601a2048c02b012102560158094817f000405f40098056002204fc02b013d03be015826081d300ac16740e38056346206fc0010dbd0366000902281ab00ac49640cf805627f2065c0011365031e000871a818700043df40c18002454a05dc0010b2502e60008edc816f000412440a980020c5a053c02b0471028e0008202814300048c3409b80563d2204cc02b1145024e01588ba811f00ac3ec408980562292043c02b1235020e00089fa80ff00045b3407d80022b5a03dc00102f501e60008b0480eb0004595407380022d7a037c001163101b60008b3a80cf00041d4405f80022d5202cc02b1059013e0008aa080530004577400d80020034014403f8ace15b42f580b1009d0036000800d0405004e00082b10025003600d8035011601ac33586c1005e0164080800d044e0004015866b0d82022c019805f017e019c4cc8fcb0b2a218457b80571586149428b86f7055e00fc7a44067805619ac033891b0a4a413a033c2af03fd017e015866b0d82017c4cc8fcb0b2a218457b805715b6149428b86f705623d2407d84070345017e07383ec801b0004015802f020200cc4308133151a00344b488ef24b22b6c05f81e51586019c57b4059806a006c045806b00be089c000802f0cd600cc59d852500b23f2c2ca859b1632145c37b804306ea028c3e48b870546253202fc00100562c140178b6713f619ac360808b00662a8402f851b0fae14942958b3b01821fbc31b81e518722bbc21c8e6114120df4314896d11ca1ce439d8c8f11fa041c19d870906b5017e000802b15422c14017866b011601641eb8fcb15de165405680bf0fba2b5c02f83df132101ae00080f680cf149449c405b80560ac46254059805600045b38999132e246c92e8013855e004a02bc36515e501560158251005a229200dc0010406006c08e8035000200ac0a4802f005a00140bd81570066147c095866b04663dcc004404f80560b8c43d882c807f101c6de402d80020ac4120401b803600047b4401b8002006c014c0fd16a9006e0158035005e362c019851f011600a4619802d0202006c04082ef1f8207941488fb505fa3d241c3854f0071006e01580330a3e00bc01f81e51f820a447da801a807f00cc045802f005a17bc430851f186604046c5803f0b0a2bca01fc02b0a3e2c44599841507d23d2c16d900a805b00ac0008c331b1600cc28f8b190f7e2d7c5b3859d064e00fc56b894112da26647e09187038e3f2c59d91b50c460ccc0c48cd28053000401486c101ed00a60008035005e00a408080330a2e00b42ca804b0c6e07948f4866500a227847e08181249601360718d130005012e4308122805b022c01985ef10c22bf40b387fd133230dc05d8402805300ac0008517006a00cc017808b16be2d9c3608047005a18dc2d381e523d21994577815305620de401484cf1542010c12e402d8056000401a8047005e2d9c28b8d8b0066147c045831716761ff40168999132e0dd448d925d170e0abc577904315ad011e00082d0807f00ac043403580020872016c00100562d544fd82d51542439c3fe80df022a016c4cc87390e760acc63f8c37190a0d9c34a83710aa20514686402b8002020a014c51f03661b6c3368d3501bd008e28f81ae803b188c0c4401b9b1630cc5c84015996e11fa008c51f1ba9000600e8001006600a404580110046165400d802f1abe106c3b0802d02b238140f6809b0c2600ac62d81f302ae06440d080670a3e00540b1812b11e6165c09c8d0702c2363c10480d3218605ba015c0110002006c6af841b02b21d8401185950052007470289f9008e316c1318067010218dc636858703320bb44e9401b800200cc00e802b02ae147c0bf81f3003600443448029011609f41a986a100fa07b404d812b0ef200140d082b10ce6013c92e8239043e088c11088e5120225ec08c833f04760a5c1c78385117e08340dc402b8036008c00e80348037) (ReplayFast.packedGroup 6 0x25b405081fd003a1602028c03500660404027c06b10c22bec57b8af5018e3ee4579404d806a03dc0514045808a2bd200dc0f9003500de042832b024500361ed803724020cac00640378006062c37b8036809701e4195807c80932a6419a8afc808f40ec2cc8123008b0cd4548404380060b0c05e803e807701e419a804e807324cc61b809d011100b6339844301a603848a68e49019e0f9c4a081dd03b20afc098819e805321845798afb15ea178456140238bea00b200dcaf30db22bea000c0010145002e3f8804480030004011804f006a01cc017807f0ce600a4019801b007201bc01d807d01760adc045800b0b3a01d201dc00300de1b3c0418033018a3f040c7807500da002c3fe82bf133a265c4cf8bd5196e03aa01cc0790052048401e807500fa147c071401b800201cc011804f0d9e01e401a802f00fe19cc0148033007201f405c80e311ee147c2928bd500ea01b400d808a8073017c367802f00fe020c01980611f8201d4054806d1f96002c4cc899d133e0af415f8c7f186e24645ea801e8047000c0008073006a00bc03f867300660d0c011812703921bac079801700de05dc08682f713a601d403e80cb0071008e0008073006a00bc03f8673005200cc02f802300fa0adc018806f012201b404580750073147c01c8089132d00c600183430a2e1bdc2e0818b00860dd424683f304362e1c4a688a08047000c02f86c1068600bc03f8673006601847e0825500ea0044040806f0186047c01c400b804601d2000c00b000201ac430818c8003000c000800b024e01ac36788611519005e00180770381002e0008035005e00cc01d800b0062011c00b806b006a00cc339805b00a61ff44ce899717aa2e8c65b91a5134614942218c1919de018c02e8cd304f6188c15f83d2808f000c0e486eb01e60d0c0bb8f550102004415687fd1332021c0358673026500c6005803b000200d401786370b56022c02383ed00d600d401980490ffa265c5d192991e4e19cc28f803101110126793859d01c9011e00181c90dd60d0c12381770092262c675400b800600d401d8001005e00cc16180c5017a3f0419c803f07da01ac04087fd133230dc0058997196e26745ea899f00223c9c4308133151a2bdc5798105057e03aa022c00306720b0c293816d019a070c06c800701a215bc21280e0807f42bc001403b8006000401a802f0dd2049c090803d008a00fc01a80330022012c3fe803b1332265c5d1929900620412022c5c10a2e00cc31b8643197a0aac02a403d8006170428b86e9058602f419c819d188245fc06d8e4f01e20364333403b933230dc005801100a22b82000c00101fa1b04035400180d600ec01a803d13321ff44308afb15ea048c0aa8fc100022bca01ec03b006a00bc6c581010066011401e80470002004403340018c6e492c000404798fe011c1f682b710c20f7404340018c6e00bc019851723d232f400089e103020132022c9a9186e31fc08080331f82004404383ed057a218457d8af5018e048c81a91ed0496011402c401f9ffe007a01dc057006a00bc6c5803300c200ec3fe886115b62bec5468ac303be0adc1138af70a4a021c479896d042e32d201dc03500c2015c4cc8c7f185201c404588610075022e00180610b6e1fbc31b90a50f0a30e2038c997174626745ea8999006a00bc03080571b1600cc00d91a50a4a019e04383ed00630adc0ff401b800600c428b80cd0a5e16940e781e70036275c689406180060334038852702da098c8404057806a00bc6c5805680b72b045708add0a4a017202bc003006607141568031044e2184579806315ed01464cb8cb715822ba456f847f0049011e5638cf5158900f65728acd1aea2c82016c38b00b1006e31b859f0f723474675400b8016276a00cc01b16221b9454c401380ba01ba001c00301450036562859d158d000e0018291006a00cc017808b017e01c40238167063208340f9823300ce081401681a1000a06fc104867301ce25b407b8fc102c60584221852524ba024c04c895f134e24044bd800900b204641f0800d0bea014402d811d00320f64388840b07e1000e009807b046607cc01a802f000a0684045802d0066000c0958673001e058429281050112024c04c88f3134e23944bd800900b20b8c19f85eb016204840b184430b6e00cc292802f034219cc2b585710fba01c40688407015a06440c281bf032617dc059849507e1004e0078035011600bc0198003007a01b403f801300e61494339806300de145c09080a9035e013c1ba8b8702421ba428b85c1008632f432e817100ab060c07a403d806a00cc0078057002200bc01e805510c201ac0998af715862bcc339805d8d9a025202ac035006600bc045800f00ae00f402a800300ba02b43ed806080ab0044430806b02662b0c09180551519018662085c10a2e03ec0b7863b0306199202ec5c10a2e00f402b800f006a022c017803300c203ec31d924a807b015c0078035011600bc0198003017e018401e805c80c30044430806b0266048c56d8a8d056206ba02ec86100d604cc57b8adb15e619cc158806280af000c090800f006a015c04780ad0fb60da4030805d02de026e43089d500772bf457b8ac315e62a3400d803a811f015c0018121001e00d401780331f6a2184035813315ee2bcc339806280af000c090800f006a))) (q (ReplayFast.packedGroup 5 0x2fc0c8804103be007c4d6896311ea25bc0498deb0c0e305435b82bb0572103c059830d077a0c2a00fc001001a055c0f9812b0ce600241c9839507be081c15d82b9004237bc4af8967181a2e8c61f86b723720c2a00ec00d00261b142f785250ce60e0c02c89ad135e269c4b1896f0126094c48b80ef1bd629547ff82bf01d90066000800d006a00cc00781610a4a07cc095802f034219cc00280610016027c03481bf134e00a41c180590bd60092009c0010409003603d80018146000400c8035005e02fc006800707b6007403f807d015a002c0f287db00e6030403680030ce6004a00ec001003200340038035005e02fc05681e50fb6026c001c5c10a2e000c6208771004600740c1802b0cce053400f4003833a000a01bc10d000500b6079800280570b1c001402982f2000a012d1b30005008e7338002803f3d5c001401d8192000a00dc2f7000500661628002802b072400140118686000a006c001006a00bc05f80331076079400588c3001a01d4054808300be01fc025807d00e601b43608010801b00d441d800103ca002c461802f017e00cc00683db1cc62184099806b13aa2bec57b8ac302462bd4008cfcb004a00544cb400d806a00bc0808001001607940198031009d002e00180ad0fba0b1406691b32102275c26182f51296210c63a400780060d0c0e48177007d0006051800d003a0064001801d006a00bc000800d00160c8400883db0036011c81d8033007601142f7851f0fe20b0c1f68861054e04cc4ea8af30092110c3398039049602340588f6b05e22214003837b034a034c01685811c921cfc10f894103f2227200ec00d0002004401e83da8037065c001400b800200341ed8011001600d2006c0a3000600440798001064207240bb80350066010c3758cad0096274c5c1872d120a101c1bd801b0bde01644d68937001a3bc200dd12d0001004605180010022006c1ed80351f82011c81d8033008a147c01780df00760c840248e631b162184153813307da275457d801d135a269c4d88963126e25bc049891701de0afc00f401d8bde147c011805906f60e2401482bf057a00740108e6f129d00a6001802b01120694499920905ed00761c482bf057a0d4405a8fec80370004008803500c20f6a008c0a30002004400e801b009600d4019802f062a0404026802907d900360068036809b000c008801d0002012c0808315003603340bc85b7210215ac2b6817d0bd6101c1bd8059135a258c8c08deb1ae100760518031006900460518003014a0b0c0e2804d010200d4019801105f207dc0008321005e362c619805100be01d4037806d00e6030c22182111282) (q (ReplayFast.packedGroup 3 0x1f6c00181630b2e110c368900106da019401c89730572269c125808d004e00241c98096800f0004006800b02ae004c007812b006a00bc0d08673000a001c375801500220ab401b801b014e0dec4d68008802f0004006800b02ae004c01a8033001e058429281f3025600bc0d08673000a02fc00b81bf007a08241c181630da200244d689a9013a024a005c0010032064400980350066003c0b0852503e604ac01781a10ce6002c01681bf01c6082200cc0610069004e0068001006a00cc0078161025600bc002811d0032055c2f780dd0062003400080130066055c2f7852503e604ac0d08673000a0824362801d037e) (ReplayFast.packedGroup 1 0x28c000800d0016055c00980350066003c0b0852503e604ac01781a10ce6001400b8191000e082406b81bf015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h59 h64 h76 h96 h112 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3087,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z3938,Z976,Z976⟩,(R u65 Z1684 65),(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3339,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1844,(R u121 Z2523 121)⟩,⟨⟨(R u76 Z569 76),Z3593,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1336,(R Z4098 u96 96),Z1336,Z1336⟩,Z2011,(R Z2697 u115 115)⟩,⟨⟨(R u112 (R u76 Z772 76) 112),Z3823,(R u112 (R u76 Z772 76) 112),(R u112 (R u76 Z772 76) 112)⟩,Z1484,(R Z2194 u59 59),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3122 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1019,Z3958,Z1019,Z1019⟩,Z1724,Z2394⟩,⟨⟨(R u65 Z396 65),Z3390,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,Z1884,Z2579⟩,⟨⟨Z609,Z3652,Z609,Z609⟩,⟨Z1375,Z4116,Z1375,Z1375⟩,(R u57 Z2072 57),Z2745⟩,⟨⟨(R u65 Z834 65),Z3864,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2251,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3237 u59 59),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1056 u69 69),Z3976,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,Z2422⟩,⟨⟨(R u76 Z450 76),Z3491,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1237,Z4063,Z1237,Z1237⟩,(R u6 Z1925 6),Z2649⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u76 Z1411 76),(R Z4134 u115 115),(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2112,Z2764⟩,⟨⟨Z878,Z3898,Z878,Z878⟩,Z1547,(R u112 (R u76 Z2267 76) 112),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3277 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z3994,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1803,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u76 Z503 76),Z3546,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R Z1291 u58 58),Z4080,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2665⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1456,(R Z4157 u115 115),Z1456,Z1456⟩,Z2154,Z2790⟩,⟨⟨Z913,Z3920,Z913,Z913⟩,(R u64 Z1594 64),Z2324,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3100 u122 122) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z987,Z3946,Z987,Z987⟩,Z1695,Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3353,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z4033,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,Z2541⟩,⟨⟨(R u76 Z575 76),Z3598,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1346 u59 59),Z4102,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2038,Z2704⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2217,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3172 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1731,Z2399⟩,⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1214 u96 96),(R Z4050 u96 96),(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1892,(R Z2589 u122 122)⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,⟨Z1380,Z4120,Z1380,Z1380⟩,(R u57 Z2080 57),(R Z2751 u125 125)⟩,⟨⟨Z849,Z3874,Z849,Z849⟩,(R Z1529 u96 96),(R u112 Z2255 112),Z2859⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3258 u125 125) u128 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1067 6),Z3982,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,Z2434⟩,⟨⟨(R u76 Z459 76),Z3508,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u121 Z1252 121),Z4067,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1944 70),Z2653⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u76 Z1421 76),Z4138,(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2126,Z2771⟩,⟨⟨Z886,Z3906,Z886,Z886⟩,Z1575,Z2297,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1105,Z3998,Z1105,Z1105⟩,Z1823,Z2488⟩,⟨⟨(R u76 Z510 76),Z3566,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1295 u58 58),Z4085,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,Z2685⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1462,Z4161,Z1462,Z1462⟩,Z2165,Z2794⟩,⟨⟨Z926,Z3926,Z926,Z926⟩,(R u1 Z1644 1),(R Z2328 u125 125),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3104 u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,Z3950,Z996,Z996⟩,Z1704,(R u112 Z2368 112)⟩,⟨⟨Z368,Z3376,Z368,Z368⟩,⟨Z1158,Z4037,Z1158,Z1158⟩,Z1860,(R Z2562 u58 58)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨Z1354,(R Z4107 u115 115),Z1354,Z1354⟩,(R u112 Z2048 112),Z2716⟩,⟨⟨(R u1 Z809 1),Z3840,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,Z2221,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,(R Z3968 u115 115),Z1039,Z1039⟩,Z1742,(R u112 Z2411 112)⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,(R Z2615 u59 59)⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,⟨Z1388,Z4125,Z1388,Z1388⟩,(R u121 Z2096 121),Z2755⟩,⟨⟨Z858,Z3878,Z858,Z858⟩,Z1534,(R u76 Z2259 76),Z2886⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3263 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z3986,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,(R u112 Z2466 112)⟩,⟨⟨Z472,Z3517,Z472,Z472⟩,⟨(R u121 Z1260 121),Z4072,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),Z2657⟩,⟨⟨(R u70 Z673 70),Z3738,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1434,Z4149,Z1434,Z1434⟩,Z2135,Z2781⟩,⟨⟨Z895,Z3910,Z895,Z895⟩,(R Z1581 u96 96),Z2302,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),(R Z4004 u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1828,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z554 76),Z3572,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1318 u122 122),Z4089,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1994 71),Z2689⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1476 u125 125),Z4165,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2169 u122 122),Z2801⟩,⟨⟨(R Z948 u115 115),Z3930,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1661,Z2336,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3112 57),Z35,Z35⟩,⟨Z1002,(R Z3954 u96 96),Z1002,Z1002⟩,Z1716,Z2374⟩,⟨⟨(R u1 Z377 1),Z3384,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1181,(R Z4042 u115 115),Z1181,Z1181⟩,(R Z1875 u5 5),Z2568⟩,⟨⟨Z596,Z3627,Z596,Z596⟩,⟨Z1371,Z4111,Z1371,Z1371⟩,Z2060,Z2726⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2226,Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z3972,Z1048,Z1048⟩,Z1746,(R u112 Z2415 112)⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,⟨(R u57 Z1231 57),Z4059,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,⟨(R u76 Z1404 76),Z4129,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u121 Z2104 121),Z2759⟩,⟨⟨Z868,Z3883,Z868,Z868⟩,Z1538,Z2263,Z2892⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3269 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),(R Z3990 u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1797 u115 115),(R u112 Z2474 112)⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,⟨Z1271,Z4076,Z1271,Z1271⟩,(R u7 Z1967 7),Z2661⟩,⟨⟨(R u70 Z679 70),Z3753,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1452,(R Z4153 u115 115),Z1452,Z1452⟩,(R Z2142 u58 58),Z2785⟩,⟨⟨Z902,Z3916,Z902,Z902⟩,(R Z1585 u96 96),Z2313,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4008,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z564 76),Z3578,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1322,(R Z4093 u96 96),Z1322,Z1322⟩,(R u71 Z2002 71),Z2693⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),Z2181,Z2806⟩,⟨⟨Z956,Z3934,Z956,Z956⟩,(R u65 Z1676 65),(R Z2353 u48 48),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z977,Z3941,Z977,Z977⟩,(R u65 Z1685 65),Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3341,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,(R u121 Z2531 121)⟩,⟨⟨(R u76 Z570 76),Z3594,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨Z1339,(R Z4099 u96 96),Z1339,Z1339⟩,Z2017,(R Z2698 u115 115)⟩,⟨⟨(R u112 (R u76 Z778 76) 112),Z3828,(R u112 (R u76 Z778 76) 112),(R u112 (R u76 Z778 76) 112)⟩,Z1485,(R Z2196 u59 59),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3123 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1022,Z3959,Z1022,Z1022⟩,Z1725,Z2395⟩,⟨⟨(R u65 Z399 65),Z3408,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1202,Z4047,Z1202,Z1202⟩,Z1886,Z2580⟩,⟨⟨Z610,Z3656,Z610,Z610⟩,⟨Z1376,(R Z4117 u115 115),Z1376,Z1376⟩,(R u57 Z2074 57),(R Z2747 u125 125)⟩,⟨⟨Z840,Z3866,Z840,Z840⟩,Z1525,Z2252,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3255,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1057,Z3977,Z1057,Z1057⟩,Z1754,Z2424⟩,⟨⟨(R u76 Z451 76),Z3493,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u121 Z1246 121),(R Z4064 u96 96),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1938 70),Z2650⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1415 76),Z4135,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2117,Z2765⟩,⟨⟨Z880,Z3901,Z880,Z880⟩,Z1558,(R u112 (R u76 Z2268 76) 112),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3279 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z3995,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1814,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u76 Z504 76),Z3560,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1292 u58 58),Z4081,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2666⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1457,Z4158,Z1457,Z1457⟩,Z2156,Z2791⟩,⟨⟨Z916,Z3921,Z916,Z916⟩,(R u64 Z1596 64),(R Z2325 u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3101 u122 122) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z3947,Z988,Z988⟩,Z1696,Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3372,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z4034,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,Z2548⟩,⟨⟨(R u76 Z577 76),Z3610,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1347 u59 59),Z4103,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u112 Z2042 112),Z2706⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2218,Z2819⟩⟩,⟨⟨⟨Z88,(R u64 Z3173 64),Z88,Z88⟩,⟨Z1034,Z3965,Z1034,Z1034⟩,Z1733,(R Z2406 u48 48)⟩,⟨⟨(R u65 Z411 65),Z3417,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1215 u96 96),Z4051,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,⟨Z1382,Z4121,Z1382,Z1382⟩,(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨⟨Z850,Z3875,Z850,Z850⟩,(R Z1530 u96 96),(R u112 (R u76 Z2256 76) 112),Z2862⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3259 u125 125) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1069 6),Z3983,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,(R u112 Z2462 112)⟩,⟨⟨(R u76 Z460 76),Z3509,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u121 Z1255 121),Z4068,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1946 70),Z2654⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1423 u96 96),Z4139,(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2128,Z2777⟩,⟨⟨Z889,Z3907,Z889,Z889⟩,Z1576,Z2299,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z4001,Z1110,Z1110⟩,Z1824,(R u57 Z2490 57)⟩,⟨⟨Z516,Z3568,Z516,Z516⟩,⟨Z1296,Z4086,Z1296,Z1296⟩,(R u71 Z1988 71),Z2686⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1465,Z4162,Z1465,Z1465⟩,(R Z2166 u122 122),Z2796⟩,⟨⟨Z929,(R Z3927 u115 115),Z929,Z929⟩,(R u1 Z1647 1),Z2329,(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3106 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z3951,Z998,Z998⟩,Z1705,(R u112 Z2369 112)⟩,⟨⟨(R u1 Z370 1),Z3378,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4038,Z1163,Z1163⟩,Z1866,(R Z2563 u58 58)⟩,⟨⟨Z584,Z3616,Z584,Z584⟩,⟨Z1366,Z4108,Z1366,Z1366⟩,Z2049,Z2721⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,Z2222,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z3969,Z1041,Z1041⟩,Z1743,(R u112 Z2412 112)⟩,⟨⟨Z427,Z3445,Z427,Z427⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3707,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1390,(R Z4126 u115 115),Z1390,Z1390⟩,(R u121 Z2098 121),Z2756⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,Z1535,(R u112 Z2260 112),Z2888⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3265 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1079,Z3987,Z1079,Z1079⟩,Z1783,(R u112 Z2468 112)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R u121 Z1261 121),Z4073,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2658⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1449,Z4150,Z1449,Z1449⟩,(R Z2138 u58 58),Z2782⟩,⟨⟨Z897,Z3912,Z897,Z897⟩,(R Z1582 u96 96),Z2304,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3325,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4005,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z556 76),Z3574,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1319 u122 122),(R Z4090 u96 96),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1477 u125 125),Z4166,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2170,Z2802⟩,⟨⟨(R Z949 u115 115),Z3931,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u65 Z1670 65),Z2337,(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3116 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1003,Z3955,Z1003,Z1003⟩,Z1720,Z2380⟩,⟨⟨(R u1 Z379 1),Z3385,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1186,Z4043,Z1186,Z1186⟩,Z1880,Z2570⟩,⟨⟨Z599,Z3629,Z599,Z599⟩,⟨Z1372,Z4112,Z1372,Z1372⟩,Z2064,Z2729⟩,⟨⟨(R u65 Z828 65),Z3861,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2231,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z3973,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,(R u112 Z2416 112)⟩,⟨⟨(R Z442 u12 12),Z3477,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1405,Z4130,Z1405,Z1405⟩,(R u121 Z2106 121),Z2760⟩,⟨⟨Z873,Z3884,Z873,Z873⟩,Z1539,(R u76 Z2264 76),Z2895⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3271 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),Z3991,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1798 u115 115),(R u112 Z2476 112)⟩,⟨⟨Z493,Z3528,Z493,Z493⟩,⟨Z1272,(R Z4077 u96 96),Z1272,Z1272⟩,(R u7 Z1968 7),Z2662⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,⟨Z1453,(R Z4154 u115 115),Z1453,Z1453⟩,Z2148,Z2786⟩,⟨⟨Z903,Z3917,Z903,Z903⟩,Z1586,Z2315,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4009,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z565 76),Z3579,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1325,(R Z4095 u96 96),Z1325,Z1325⟩,(R u71 Z2003 71),(R Z2694 u115 115)⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,Z1481,Z2185,Z2807⟩,⟨⟨Z972,Z3935,Z972,Z972⟩,(R u65 Z1679 65),(R u112 Z2356 112),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z3942,Z984,Z984⟩,Z1687,Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3351,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,(R u121 Z2532 121)⟩,⟨⟨(R u76 Z572 76),Z3595,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R Z1344 u59 59),(R Z4100 u96 96),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z2033 u48 48),Z2700⟩,⟨⟨Z792,Z3829,Z792,Z792⟩,Z1487,Z2197,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1025 u5 5),Z3960,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,Z2396⟩,⟨⟨(R u65 Z402 65),Z3410,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1210 u96 96),Z4048,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1889,Z2583⟩,⟨⟨Z612,Z3658,Z612,Z612⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,(R u57 Z2076 57),(R Z2748 u125 125)⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,Z1526,(R u76 Z2253 76),(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z190,Z3256,Z190,Z190⟩,⟨(R u6 Z1060 6),Z3978,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1758,Z2425⟩,⟨⟨Z454,Z3495,Z454,Z454⟩,⟨(R u121 Z1249 121),Z4065,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),Z2651⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1416,Z4136,Z1416,Z1416⟩,Z2119,Z2766⟩,⟨⟨Z882,Z3902,Z882,Z882⟩,Z1571,(R u76 Z2269 76),Z2908⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3282 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z3996,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1820,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u76 Z506 76),Z3563,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1293 u58 58),Z4083,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2667⟩,⟨⟨(R u7 Z704 7),Z3780,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1459,Z4159,Z1459,Z1459⟩,Z2161,Z2792⟩,⟨⟨Z919,Z3922,Z919,Z919⟩,Z1608,(R Z2326 u125 125),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3102 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z3948,Z990,Z990⟩,Z1698,(R u112 Z2366 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3373,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4035 u96 96),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,Z2554⟩,⟨⟨(R u76 Z578 76),Z3613,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1348 u59 59),Z4104,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2043,Z2707⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,Z2219,Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3183 u58 58),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z3966,Z1035,Z1035⟩,Z1736,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z412 65),Z3424,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1216,Z4052,Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z619,Z3688,Z619,Z619⟩,⟨Z1384,Z4122,Z1384,Z1384⟩,(R u57 Z2083 57),Z2753⟩,⟨⟨Z854,Z3876,Z854,Z854⟩,(R Z1531 u96 96),Z2257,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u125 125) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z3984,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R u112 Z2463 112)⟩,⟨⟨(R u76 Z463 76),Z3512,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u121 Z1257 121),Z4070,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1947 70),Z2655⟩,⟨⟨(R u70 Z668 70),Z3735,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1428,(R Z4147 u115 115),Z1428,Z1428⟩,Z2130,Z2779⟩,⟨⟨Z892,Z3908,Z892,Z892⟩,Z1578,Z2300,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1825,(R u57 Z2493 57)⟩,⟨⟨Z519,Z3569,Z519,Z519⟩,⟨Z1312,Z4087,Z1312,Z1312⟩,(R u71 Z1991 71),Z2687⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1466,Z4163,Z1466,Z1466⟩,(R Z2167 u122 122),Z2797⟩,⟨⟨Z935,(R Z3928 u115 115),Z935,Z935⟩,(R u1 Z1649 1),Z2334,(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3110 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z3952,Z1000,Z1000⟩,Z1707,(R u112 Z2371 112)⟩,⟨⟨(R u1 Z373 1),Z3380,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1168,Z4039,Z1168,Z1168⟩,Z1869,(R Z2565 u58 58)⟩,⟨⟨Z586,Z3619,Z586,Z586⟩,⟨Z1369,Z4109,Z1369,Z1369⟩,(R u112 Z2051 112),Z2722⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,Z1497,Z2223,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z3970,Z1043,Z1043⟩,Z1744,(R u112 Z2413 112)⟩,⟨⟨Z428,Z3446,Z428,Z428⟩,⟨(R u57 Z1226 57),(R Z4057 u115 115),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1914 6),Z2617⟩,⟨⟨(R Z628 u69 69),Z3708,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1393,Z4127,Z1393,Z1393⟩,(R u121 Z2100 121),Z2757⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,Z1536,(R u112 Z2261 112),Z2889⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3266 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1795 u115 115),(R u112 Z2470 112)⟩,⟨⟨Z486,Z3521,Z486,Z486⟩,⟨Z1263,Z4074,Z1263,Z1263⟩,Z1952,Z2659⟩,⟨⟨(R u70 Z676 70),Z3741,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1450,Z4151,Z1450,Z1450⟩,(R Z2140 u58 58),Z2783⟩,⟨⟨Z898,(R Z3913 u96 96),Z898,Z898⟩,(R Z1583 u96 96),Z2306,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4006,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z559 76),Z3575,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R Z1320 u122 122),(R Z4091 u96 96),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),Z4167,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2175,Z2804⟩,⟨⟨(R Z950 u115 115),Z3932,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u65 Z1673 65),Z2339,(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1004,Z3956,Z1004,Z1004⟩,Z1721,Z2382⟩,⟨⟨(R u1 Z382 1),Z3386,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1187,Z4044,Z1187,Z1187⟩,Z1881,Z2571⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1373,Z4113,Z1373,Z1373⟩,(R u57 Z2067 57),Z2736⟩,⟨⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2237,Z2847⟩⟩,⟨⟨⟨Z141,(R u64 Z3219 64),Z141,Z141⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1749,(R u112 Z2418 112)⟩,⟨⟨(R Z443 u12 12),Z3488,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u76 Z1409 76),Z4131,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u121 Z2107 121),Z2761⟩,⟨⟨Z875,Z3896,Z875,Z875⟩,Z1540,(R u76 Z2265 76),Z2897⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3273 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z3992,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z495 u12 12),Z3531,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1275,Z4078,Z1275,Z1275⟩,(R u7 Z1971 7),Z2663⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1454,(R Z4155 u115 115),Z1454,Z1454⟩,Z2150,Z2787⟩,⟨⟨Z905,Z3918,Z905,Z905⟩,Z1589,Z2317,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4010,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,(R u121 Z2519 121)⟩,⟨⟨(R u76 Z566 76),Z3589,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1330,(R (R Z4096 u96 96) u115 115),Z1330,Z1330⟩,(R u71 Z2004 71),(R Z2695 u115 115)⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,Z1482,(R Z2191 u59 59),Z2808⟩,⟨⟨Z973,Z3936,Z973,Z973⟩,(R u65 Z1681 65),(R u112 Z2357 112),(R (R Z3076 u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3099 u122 122) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z3945,Z986,Z986⟩,Z1693,Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3352,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),Z4032,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,(R Z2537 u115 115)⟩,⟨⟨(R u76 Z574 76),Z3596,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1345 u59 59),(R Z4101 u96 96),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z2035 u48 48),Z2703⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2203,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1027 u5 5),Z3961,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2398⟩,⟨⟨(R u65 Z403 65),Z3412,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1213 u96 96),Z4049,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1890,(R Z2588 u122 122)⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1379,Z4119,Z1379,Z1379⟩,(R u57 Z2078 57),(R Z2750 u125 125)⟩,⟨⟨Z847,Z3873,Z847,Z847⟩,(R Z1528 u96 96),(R u112 Z2254 112),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3257,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1063 6),Z3981,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,Z2427⟩,⟨⟨Z457,Z3501,Z457,Z457⟩,⟨(R u121 Z1251 121),Z4066,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1941 70),Z2652⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u76 Z1417 76),Z4137,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2121,Z2770⟩,⟨⟨Z884,Z3905,Z884,Z884⟩,Z1573,Z2276,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z3997,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1822,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u76 Z507 76),Z3564,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1294 u58 58),(R Z4084 u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1460,Z4160,Z1460,Z1460⟩,(R Z2164 u122 122),Z2793⟩,⟨⟨Z925,Z3925,Z925,Z925⟩,Z1640,(R Z2327 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3103 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z3949,Z992,Z992⟩,Z1701,(R u112 Z2367 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3375,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z4036,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2560⟩,⟨⟨(R u76 Z579 76),Z3614,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1349,Z4106,Z1349,Z1349⟩,(R u112 Z2045 112),Z2710⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,Z2220,Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,(R Z3967 u115 115),Z1037,Z1037⟩,Z1741,(R u112 Z2410 112)⟩,⟨⟨Z417,Z3425,Z417,Z417⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨Z1386,Z4123,Z1386,Z1386⟩,(R u121 Z2093 121),Z2754⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,(R Z1533 u96 96),(R u76 Z2258 76),Z2882⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3261 u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z3985,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1774,(R u112 Z2465 112)⟩,⟨⟨Z466,Z3515,Z466,Z466⟩,⟨(R u121 Z1258 121),(R Z4071 u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1949 70),Z2656⟩,⟨⟨(R u70 Z670 70),Z3737,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1433,Z4148,Z1433,Z1433⟩,Z2132,Z2780⟩,⟨⟨Z894,Z3909,Z894,Z894⟩,Z1579,Z2301,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),(R Z4003 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨Z526,Z3570,Z526,Z526⟩,⟨(R Z1317 u122 122),Z4088,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,Z4164,Z1468,Z1468⟩,(R Z2168 u122 122),Z2800⟩,⟨⟨(R Z947 u115 115),Z3929,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1659 1),Z2335,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3111 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1001,(R Z3953 u96 96),Z1001,Z1001⟩,Z1710,Z2372⟩,⟨⟨(R u1 Z376 1),Z3382,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1174,Z4041,Z1174,Z1174⟩,(R Z1874 u5 5),(R Z2567 u58 58)⟩,⟨⟨Z590,Z3620,Z590,Z590⟩,⟨Z1370,Z4110,Z1370,Z1370⟩,(R u112 Z2054 112),Z2725⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,Z2225,Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z3971,Z1045,Z1045⟩,Z1745,(R u112 Z2414 112)⟩,⟨⟨Z431,Z3469,Z431,Z431⟩,⟨(R u57 Z1229 57),Z4058,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3710,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1403,Z4128,Z1403,Z1403⟩,(R u121 Z2102 121),Z2758⟩,⟨⟨Z866,Z3882,Z866,Z866⟩,Z1537,(R u112 (R u76 Z2262 76) 112),Z2891⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3268 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),(R Z3989 u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1796 u115 115),(R u112 Z2472 112)⟩,⟨⟨Z487,Z3522,Z487,Z487⟩,⟨Z1269,Z4075,Z1269,Z1269⟩,Z1958,Z2660⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1451,Z4152,Z1451,Z1451⟩,(R Z2141 u58 58),Z2784⟩,⟨⟨Z900,(R Z3914 u96 96),Z900,Z900⟩,(R Z1584 u96 96),Z2311,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),Z4007,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z560 76),Z3577,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1321 u122 122),(R Z4092 u96 96),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),Z2692⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),Z2179,Z2805⟩,⟨⟨Z951,Z3933,Z951,Z951⟩,(R u65 Z1675 65),Z2346,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1013,Z3957,Z1013,Z1013⟩,Z1722,Z2393⟩,⟨⟨Z391,Z3388,Z391,Z391⟩,⟨Z1193,Z4045,Z1193,Z1193⟩,Z1883,Z2577⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1374,Z4114,Z1374,Z1374⟩,(R u57 Z2070 57),Z2742⟩,⟨⟨(R u65 Z832 65),Z3863,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R u112 Z2250 112),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u64 Z3220 64),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1054 u69 69),Z3975,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1751,Z2420⟩,⟨⟨(R u76 Z448 76),Z3489,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2648⟩,⟨⟨(R u6 Z644 6),Z3716,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1410,Z4133,Z1410,Z1410⟩,(R u121 Z2109 121),Z2762⟩,⟨⟨Z876,Z3897,Z876,Z876⟩,Z1541,(R u112 Z2266 112),Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u64 Z3275 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z3993,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1801,(R u112 Z2483 112)⟩,⟨⟨(R Z496 u12 12),Z3545,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1277,Z4079,Z1277,Z1277⟩,(R u7 Z1973 7),Z2664⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1455,(R Z4156 u115 115),Z1455,Z1455⟩,Z2152,Z2788⟩,⟨⟨Z907,Z3919,Z907,Z907⟩,(R u64 Z1591 64),(R Z2323 u125 125),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3337,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1842,(R u121 Z2522 121)⟩,⟨⟨(R u76 Z567 76),Z3591,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1334,(R Z4097 u96 96),Z1334,Z1334⟩,Z2005,(R Z2696 u115 115)⟩,⟨⟨(R (R Z761 u12 12) u48 48),Z3817,(R (R Z761 u12 12) u48 48),(R (R Z761 u12 12) u48 48)⟩,Z1483,(R Z2193 u59 59),Z2809⟩,⟨⟨Z975,Z3937,Z975,Z975⟩,(R u65 Z1682 65),(R u112 Z2358 112),Z3086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
