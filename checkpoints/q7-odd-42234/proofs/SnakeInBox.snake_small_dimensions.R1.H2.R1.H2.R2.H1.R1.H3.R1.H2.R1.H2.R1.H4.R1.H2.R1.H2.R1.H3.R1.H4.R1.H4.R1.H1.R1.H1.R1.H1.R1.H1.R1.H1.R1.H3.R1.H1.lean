import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2303510 : Store4 := (node (node (node (node (node (lf 286739) (lf 450611) (lf 15101272265) (lf 3359063)) (node (lf 84628054252200188107210772) (lf 4362575917) (lf 9445746397716005191888) (lf 109964048269376)) (node (lf 123708011454623) (lf 118210990497987) (lf 61030076833871) (lf 123708011454623)) (node (lf 58827831894059) (lf 7449862223) (lf 3416479) (lf 58827831894059))) (node (node (lf 1679517) (lf 1499191) (lf 122060556427466) (lf 3391851)) (node (lf 10404368998033204142098) (lf 106115691405471) (lf 195719646969892) (lf 10404368998033204142098)) (node (lf 93469629776035) (lf 128106595147973) (lf 1657386792662171696) (lf 93469629776035)) (node (lf 3020251173) (lf 62128917192777) (lf 3227925) (lf 3020251173))) (node (node (lf 5570224147) (lf 3825655833) (lf 14832853149) (lf 3424633)) (node (lf 10805813403) (lf 141300197695649) (lf 128108541313192) (lf 10805813403)) (node (lf 10846928735012546469922) (lf 129206375243971) (lf 1007715) (lf 10846928735012546469922)) (node (lf 3288719399) (lf 1777813) (lf 3244337) (lf 3288719399))) (node (node (lf 47830836387863) (lf 94905178115550791936065562) (lf 122610245099679) (lf 109961363914776)) (node (lf 4228112407) (lf 1613893) (lf 7584194667) (lf 4228112407)) (node (lf 10920724719606218145828) (lf 14027432139) (lf 7315628093) (lf 10920724719606218145828)) (node (lf 1450033) (lf 1777753) (lf 3309887) (lf 1450033)))) (node (node (node (lf 1597603) (lf 3959873587) (lf 1008925627905540248) (lf 3318163)) (node (lf 101715094462613) (lf 499741) (lf 9445746397715736690848) (lf 117661166649416)) (node (lf 123708011454617) (lf 127008023060679) (lf 132507192090855) (lf 123708011454617)) (node (lf 10994736881380318609451) (lf 14966989007) (lf 3383707) (lf 10994736881380318609451))) (node (node (lf 647199) (lf 11437233557518980268054) (lf 122060489179290) (lf 3309935)) (node (lf 120409073885339) (lf 105015911309471) (lf 1612349146651181094) (lf 120409073885339)) (node (lf 3020234789) (lf 128107668906181) (lf 141303419347177) (lf 3020234789)) (node (lf 7315365933) (lf 132505178595529) (lf 3277083) (lf 7315365933))) (node (node (lf 10403111059) (lf 466985) (lf 53332690034775) (lf 3539321)) (node (lf 12684894365) (lf 9445602264933327044768) (lf 109412288176133265261609002) (lf 12684894365)) (node (lf 127004935774371) (lf 129207314800843) (lf 811059) (lf 127004935774371)) (node (lf 4228243495) (lf 120960776175764) (lf 3391797) (lf 4228243495))) (node (node (lf 87421443301523) (lf 105015911211163) (lf 53332689952801) (lf 100066832859176)) (node (lf 12819112095) (lf 13490495683) (lf 925805) (lf 12819112095)) (node (lf 101716705222823) (lf 14027432133) (lf 208914457788476) (lf 101716705222823)) (node (lf 11215908654132681343016) (lf 5973401673) (lf 3522881) (lf 11215908654132681343016)))) (node (node (node (lf 145140366901257) (lf 3422855189) (lf 50033349713947) (lf 3514795)) (node (lf 7969822186296669536392) (lf 105565801365660) (lf 811075) (lf 1785946)) (node (lf 2617548835) (lf 963883583378350274) (lf 132507192058031) (lf 2617548835)) (node (lf 129205167038635) (lf 16040714443) (lf 3195149) (lf 129205167038635))) (node (node (lf 1695919) (lf 101167352037526) (lf 6241869853) (lf 3482023)) (node (lf 120409073868947) (lf 864796144030826654) (lf 127558852591782) (lf 120409073868947)) (node (lf 11544076450) (lf 8560262138234951729288) (lf 141303419314385) (lf 11544076450)) (node (lf 15906218155) (lf 132506252353737) (lf 3227943) (lf 15906218155))) (node (node (lf 1946361877) (lf 106115288719529) (lf 52232909938719) (lf 3391869)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 130307900137643) (lf 8117414157133615939732)) (node (lf 100617059360931) (lf 1053962173398221003) (lf 3080248) (lf 100617059360931)) (node (lf 12819243183) (lf 12617996333166656897046) (lf 3359031) (lf 12819243183))) (node (node (lf 118208171548823) (lf 103366643761306) (lf 12986944728738600517664) (lf 102266795671606)) (node (lf 14966579355) (lf 47833655337027) (lf 893005) (lf 14966579355)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 17248813248) (lf 6789194545579406164104)) (node (lf 106114751783081) (lf 6510288921) (lf 3342661) (lf 106114751783081)))) (node (node (node (lf 13423018121) (lf 1387141674337452052) (lf 122610379350219) (lf 3457381)) (node (lf 50031738724379) (lf 35738356244535) (lf 6913024035) (lf 1884262)) (node (lf 87650737709102135901454371) (lf 40136939708425) (lf 1080995317645164718) (lf 87650737709102135901454371)) (node (lf 129205167022243) (lf 62127843434569) (lf 3326221) (lf 129205167022243))) (node (node (lf 1812111379) (lf 4362543159) (lf 15101305051) (lf 3473779)) (node (lf 4093911069) (lf 11806208974138999439392) (lf 128108608430249) (lf 4093911069)) (node (lf 56628003282983) (lf 50033081278531) (lf 8892402629997261095088) (lf 56628003282983)) (node (lf 15906218149) (lf 5839151171) (lf 3244331) (lf 15906218149))) (node (node (lf 10537312403) (lf 1531963) (lf 123710025195679) (lf 3539325)) (node (lf 6375612447) (lf 13356277955) (lf 1071986469458493610) (lf 6375612447)) (node (lf 819750800968704162) (lf 6241787981) (lf 1007723) (lf 819750800968704162)) (node (lf 12819226791) (lf 122060287959238) (lf 3391803) (lf 12819226791))) (node (node (lf 118209782210711) (lf 4362575931) (lf 141302345490593) (lf 119859250413626)) (node (lf 53330676293657) (lf 56630151012419) (lf 131957301805228) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 3219847) (lf 8560118009301034123400)) (node (lf 132503030833321) (lf 14564384921) (lf 3342667) (lf 132503030833321))))) (node (node (node (node (lf 548883) (lf 483379) (lf 15101272217) (lf 3391835)) (node (lf 84628054252196339615170568) (lf 532541) (lf 8302034753247350751392) (lf 117660629778496)) (node (lf 106113677893785) (lf 127007083520195) (lf 61030076833839) (lf 106113677893785)) (node (lf 58827831861283) (lf 100949364644900102929465414) (lf 3449251) (lf 58827831861283))) (node (node (lf 1679533) (lf 34638307581975) (lf 999920078253801626) (lf 3457387)) (node (lf 102815008792731) (lf 106115691372719) (lf 195720318058532) (lf 102815008792731)) (node (lf 1351717) (lf 128107668906183) (lf 1657386792527724592) (lf 1351717)) (node (lf 3288703013) (lf 12396716465226540220488) (lf 3277077) (lf 3288703013))) (node (node (lf 5570256915) (lf 4362543145) (lf 15101305037) (lf 3449251)) (node (lf 10537361557) (lf 7121298999747529801888) (lf 131957033337000) (lf 10537361557)) (node (lf 10847144907794660253730) (lf 129207314784459) (lf 1007699) (lf 10847144907794660253730)) (node (lf 4228259887) (lf 1810629) (lf 3309873) (lf 4228259887))) (node (node (lf 47832447000599) (lf 105016045559979) (lf 1008928926440472734) (lf 117657945423896)) (node (lf 6375858207) (lf 4899512387) (lf 893035) (lf 6375858207)) (node (lf 10920724715757726105608) (lf 13758980293) (lf 208915397443676) (lf 10920724715757726105608)) (node (lf 62126769446959) (lf 53332287348809) (lf 3350935) (lf 62126769446959)))) (node (node (node (lf 13020446866) (lf 4094107699) (lf 1794139) (lf 3342687)) (node (lf 6789122479188201341064) (lf 106115557187757) (lf 9445746396616225063072) (lf 1638472)) (node (lf 864779649745649816) (lf 118211393151171) (lf 132507192090831) (lf 864779649745649816)) (node (lf 129204361732267) (lf 16040730831) (lf 3211529) (lf 129204361732267))) (node (node (lf 148439304618014) (lf 105015777091751) (lf 1810525) (lf 3375473)) (node (lf 102815008776339) (lf 864796144299327662) (lf 1612345298024710182) (lf 102815008776339)) (node (lf 335909) (lf 128106595131529) (lf 141303419347153) (lf 335909)) (node (lf 11879686315) (lf 132506252353743) (lf 3277089) (lf 11879686315))) (node (node (lf 84672462880915) (lf 466969) (lf 53332690001999) (lf 3187075)) (node (lf 14832378013) (lf 9445602263833815416992) (lf 109412288167125515646877738) (lf 14832378013)) (node (lf 100617059377319) (lf 129207314768067) (lf 679987) (lf 100617059377319)) (node (lf 7449468967) (lf 1761367) (lf 3424565) (lf 7449468967))) (node (node (lf 100615582834835) (lf 104466222637226) (lf 53332555800657) (lf 102265856147496)) (node (lf 14966595743) (lf 13758963909) (lf 7584194637) (lf 14966595743)) (node (lf 97318121824393) (lf 15906513101) (lf 141303419248833) (lf 97318121824393)) (node (lf 11216124826914795126824) (lf 48934106505241) (lf 3547567) (lf 11216124826914795126824)))) (node (node (node (lf 145140367032329) (lf 4094107685) (lf 104576584825608357357961290) (lf 3375461)) (node (lf 7969822190145161576584) (lf 864795044787617948) (lf 811043) (lf 1835104)) (node (lf 2885984291) (lf 1035941177416278210) (lf 131407411994831) (lf 2885984291)) (node (lf 102816082649251) (lf 14966972615) (lf 3244301) (lf 102816082649251))) (node (node (lf 13825851550) (lf 855785096552431766) (lf 6510321741) (lf 3359091)) (node (lf 837756402579759250) (lf 1581121) (lf 130857387475110) (lf 837756402579759250)) (node (lf 11544101029) (lf 8560262142083443769480) (lf 141303419117745) (lf 11544101029)) (node (lf 11879686309) (lf 1008921229322191048) (lf 3309863) (lf 11879686309))) (node (node (lf 1243008891927830546) (lf 106115288719513) (lf 12913153249393756454942) (lf 3416479)) (node (lf 1302559) (lf 5570601027) (lf 131407411765419) (lf 1302559)) (node (lf 127005338427555) (lf 1679437) (lf 25233653816) (lf 127005338427555)) (node (lf 11745452199) (lf 12617969311018801217558) (lf 3408183) (lf 11745452199))) (node (node (lf 118209782161559) (lf 104466155389082) (lf 12986944728738332016672) (lf 105565330604086)) (node (lf 12819095703) (lf 56629748359235) (lf 892973) (lf 12819095703)) (node (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 3162371) (lf 8560118009301034123428)) (node (lf 132503030849705) (lf 5973286937) (lf 3227975) (lf 132503030849705)))) (node (node (node (lf 13423149193) (lf 1387139474911428628) (lf 122610379350171) (lf 3359079)) (node (lf 50031738740763) (lf 11732417495893935505438) (lf 7315677221) (lf 131957099724906)) (node (lf 11208532131) (lf 44535120437257) (lf 1076488969238724782) (lf 11208532131)) (node (lf 837765199746654370) (lf 62128917192783) (lf 3162383) (lf 837765199746654370))) (node (node (lf 5570207763) (lf 3825655833) (lf 123709890977997) (lf 3252619)) (node (lf 4093878293) (lf 141300197744825) (lf 132506789159081) (lf 4093878293)) (node (lf 56628540153895) (lf 12175256455500821782594) (lf 9445818464107209818288) (lf 56628540153895)) (node (lf 15906349229) (lf 5839151123) (lf 3309867) (lf 15906349229))) (node (node (lf 10537345173) (lf 33539064487963) (lf 123710025162959) (lf 3383707)) (node (lf 2080595991) (lf 13624713411) (lf 129758144315562) (lf 2080595991)) (node (lf 1035927981531652258) (lf 7315529805) (lf 1007707) (lf 1035927981531652258)) (node (lf 16040452263) (lf 122060287959190) (lf 3440955) (lf 16040452263))) (node (node (lf 819742003801809042) (lf 4094124061) (lf 141302345474257) (lf 126456320278586)) (node (lf 10625612834976808796184) (lf 56630687883331) (lf 1957999) (lf 10625612834976808796184)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 3227907) (lf 8560118009301034107016)) (node (lf 132504104607917) (lf 123709622509769) (lf 3408207) (lf 132504104607917))))) (node (node (node (node (lf 141841429446674) (lf 417827) (lf 14564270233) (lf 3277149)) (node (lf 84628054252200188107210760) (lf 4362575901) (lf 9445746397716005191840) (lf 126456722931776)) (node (lf 123705863938201) (lf 118211393167559) (lf 13503521126143666798638) (lf 123705863938201)) (node (lf 10994520702001000833058) (lf 14027448523) (lf 3482023) (lf 10994520702001000833058))) (node (node (lf 13691617436) (lf 11437260579666835947558) (lf 122060556427418) (lf 3162479)) (node (lf 120407194837147) (lf 106115691372703) (lf 1892455) (lf 120407194837147)) (node (lf 2751766563) (lf 128106595147913) (lf 141303419363561) (lf 2751766563)) (node (lf 4094009381) (lf 12396716473473078771788) (lf 3490073) (lf 4094009381))) (node (node (lf 10134659219) (lf 4362543129) (lf 15101304989) (lf 3473785)) (node (lf 12684861595) (lf 9445602264933595545776) (lf 1925227) (lf 12684861595)) (node (lf 96218610196643) (lf 120410416439491) (lf 1007667) (lf 96218610196643)) (node (lf 7449485359) (lf 1810581) (lf 3326257) (lf 7449485359))) (node (node (lf 47832446984211) (lf 105016045559963) (lf 1843297) (lf 123155503644696)) (node (lf 10805829787) (lf 5167980613) (lf 7315742765) (lf 10805829787)) (node (lf 10920724719606218129416) (lf 14832738507) (lf 208915397443644) (lf 10920724719606218129416)) (node (lf 62126769446957) (lf 6510288983) (lf 3408193) (lf 62126769446957)))) (node (node (node (lf 40134926082057) (lf 3825623077) (lf 51133398278171) (lf 3440993)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 843875) (lf 123159664394326)) (node (lf 1008894837821505688) (lf 127008023044291) (lf 132507192090799) (lf 1008894837821505688)) (node (lf 102815948431523) (lf 13893198023) (lf 3227913) (lf 102815948431523))) (node (node (lf 1433759) (lf 104465954168998) (lf 6510321755) (lf 3441009)) (node (lf 120407194820755) (lf 864796144299327646) (lf 130857454854342) (lf 120407194820755)) (node (lf 368677) (lf 8560262142083443769540) (lf 141303419347121) (lf 368677)) (node (lf 11611234469) (lf 132505178579145) (lf 3359011) (lf 11611234469))) (node (node (lf 1220629) (lf 4362543145) (lf 53332690001951) (lf 3219847)) (node (lf 12684861589) (lf 1597507) (lf 131407546245323) (lf 12684861589)) (node (lf 127005338443943) (lf 981897982156300482) (lf 1666398938913718322) (lf 127005338443943)) (node (lf 7449600047) (lf 48934106587207) (lf 3473717) (lf 7449600047))) (node (node (lf 118207768879251) (lf 104466222637210) (lf 53332555735073) (lf 128654135607336)) (node (lf 10671579287) (lf 112163609419970) (lf 7584194605) (lf 10671579287)) (node (lf 128105521160359) (lf 14832738501) (lf 17248944352) (lf 128105521160359)) (node (lf 11216124835161333678124) (lf 5973401625) (lf 3359043) (lf 11216124835161333678124)))) (node (node (node (lf 110512261243017) (lf 4093943829) (lf 104576584825608357357961242) (lf 3391845)) (node (lf 7969822190145161560200) (lf 105565801250972) (lf 7181492323) (lf 128658296356966)) (node (lf 2886000675) (lf 1035945575865442498) (lf 131407411994799) (lf 2886000675)) (node (lf 129204361715875) (lf 16040714439) (lf 3260685) (lf 129204361715875))) (node (node (lf 1204243) (lf 104465886920854) (lf 6510321693) (lf 3391859)) (node (lf 1286173) (lf 11806208975238779568176) (lf 132506789404873) (lf 1286173)) (node (lf 1368103) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 1368103)) (node (lf 12685025453) (lf 1080987069898670284) (lf 3457321) (lf 12685025453))) (node (node (lf 86321931657363) (lf 101717107875993) (lf 123710025195735) (lf 3441021)) (node (lf 2214846487) (lf 5570617411) (lf 130857723322570) (lf 2214846487)) (node (lf 127005875298467) (lf 5167996997) (lf 25233653816) (lf 127005875298467)) (node (lf 12819226795) (lf 12617996333166656798742) (lf 3522871) (lf 12819226795))) (node (node (lf 118208171532435) (lf 1548349) (lf 141302345490641) (lf 128655075131446)) (node (lf 14966579351) (lf 56630151028807) (lf 132507057873101) (lf 14966579351)) (node (lf 8560081976655523119240) (lf 1695823) (lf 3187075) (lf 8560081976655523119240)) (node (lf 132504104607919) (lf 15101272279) (lf 3457353) (lf 132504104607919)))) (node (node (node (lf 147339658756124) (lf 1387141673934684180) (lf 121510733373595) (lf 3408231)) (node (lf 50031738707987) (lf 106115691405495) (lf 195720318304324) (lf 1917034)) (node (lf 11476967587) (lf 12101460473106039095364) (lf 1974385) (lf 11476967587)) (node (lf 1053937981860438178) (lf 53331750395977) (lf 3211535) (lf 1053937981860438178))) (node (node (lf 1812127763) (lf 466999) (lf 123709890977949) (lf 3375481)) (node (lf 6241361941) (lf 141300197744801) (lf 131957033582792) (lf 6241361941)) (node (lf 56628540137507) (lf 120410416455883) (lf 9445818464106941382832) (lf 56628540137507)) (node (lf 8707709976289488486564) (lf 6107586627) (lf 3178801) (lf 8707709976289488486564))) (node (node (lf 85772108734610) (lf 94905178124558541550665770) (lf 123710025162911) (lf 100065759117336)) (node (lf 4228112411) (lf 13624729795) (lf 130857655943338) (lf 4228112411)) (node (lf 1384489) (lf 6241755205) (lf 1007675) (lf 1384489)) (node (lf 16040583343) (lf 118761685827734) (lf 3522875) (lf 16040583343))) (node (node (lf 963857191877664914) (lf 499771) (lf 123709890896033) (lf 131953878499386)) (node (lf 123705863954589) (lf 56630687948871) (lf 62129856929895) (lf 123705863954589)) (node (lf 1400875) (lf 6375989319) (lf 3293443) (lf 1400875)) (node (lf 132504104607913) (lf 123709622509721) (lf 3211601) (lf 132504104607913))))) (node (node (node (node (lf 1335443) (lf 417811) (lf 123709622395033) (lf 3211615)) (node (lf 84628054252200188107194376) (lf 499757) (lf 9445746397716005126304) (lf 1572928)) (node (lf 123708011454621) (lf 127007486189767) (lf 13503516619794991923246) (lf 123708011454621)) (node (lf 10994736874783114616866) (lf 14027448519) (lf 3547567) (lf 10994736874783114616866))) (node (node (lf 385055) (lf 11437260579666835947542) (lf 120960977551514) (lf 3285391)) (node (lf 120407060603027) (lf 105015911309487) (lf 1612349146651181126) (lf 120407060603027)) (node (lf 303139) (lf 128107132035269) (lf 132507192074449) (lf 303139)) (node (lf 7315234853) (lf 114912858317001) (lf 3162395) (lf 7315234853))) (node (node (lf 10403094675) (lf 532537) (lf 1826911) (lf 3506553)) (node (lf 14832345243) (lf 9445602264933595480224) (lf 109412288176133265261609034) (lf 14832345243)) (node (lf 100616656707747) (lf 129206509461699) (lf 811091) (lf 100616656707747)) (node (lf 4228243499) (lf 1613973) (lf 3375413) (lf 4228243499))) (node (node (lf 47832447049751) (lf 103916399583387) (lf 53332690051153) (lf 1245208)) (node (lf 10805829783) (lf 1459208065542299714) (lf 7315742797) (lf 10805829783)) (node (lf 101716168335525) (lf 15906480331) (lf 208915397312572) (lf 101716168335525)) (node (lf 62126769446953) (lf 53332287348761) (lf 3440961) (lf 62126769446953)))) (node (node (node (lf 145138219417609) (lf 4094058533) (lf 52232909905947) (lf 3490145)) (node (lf 7969822190145161576596) (lf 105565801365676) (lf 876643) (lf 1753174)) (node (lf 1008911880453079196) (lf 127008023109831) (lf 132507192058063) (lf 1008911880453079196)) (node (lf 129204227498147) (lf 14966972619) (lf 3178765) (lf 129204227498147))) (node (node (lf 1695903) (lf 104465954168982) (lf 6241869901) (lf 3457393)) (node (lf 120409073901723) (lf 864796144299262110) (lf 130857454854310) (lf 120409073901723)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 132507057660081) (lf 95119098552483)) (node (lf 12684992683) (lf 132506252353741) (lf 3211559) (lf 12684992683))) (node (node (lf 1677893651) (lf 4362543129) (lf 52232909938767) (lf 3375485)) (node (lf 14832607389) (lf 4765294659) (lf 131407546245291) (lf 14832607389)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 3080280) (lf 127005875314855)) (node (lf 11879702699) (lf 12617996333166656897094) (lf 3522869) (lf 11879702699))) (node (node (lf 100615985504407) (lf 855787295844155546) (lf 12986944728738600517712) (lf 1376296)) (node (lf 12819095707) (lf 1630279) (lf 7584194605) (lf 12819095707)) (node (lf 128105521160357) (lf 15906480325) (lf 17248944320) (lf 128105521160357)) (node (lf 97318524526761) (lf 6510288969) (lf 3227973) (lf 97318524526761)))) (node (node (node (lf 11275534473) (lf 1387141674337452068) (lf 104576584816600607743361050) (lf 3424613)) (node (lf 1269787) (lf 1564735) (lf 6913024067) (lf 131956831289446)) (node (lf 3422871587) (lf 1646665) (lf 1080995317913600174) (lf 3422871587)) (node (lf 129205167055019) (lf 16040845519) (lf 3293453) (lf 129205167055019))) (node (node (lf 1543675923) (lf 1515577) (lf 12839366271999406604316) (lf 3424627)) (node (lf 6241361947) (lf 11806208975238779568160) (lf 132506789404841) (lf 6241361947)) (node (lf 56627600613411) (lf 1663051) (lf 9445818464107210014896) (lf 56627600613411)) (node (lf 12684992677) (lf 6107619411) (lf 3162411) (lf 12684992677))) (node (node (lf 10268876947) (lf 106115288604825) (lf 123710025195727) (lf 3473789)) (node (lf 4228128799) (lf 97322144410151951708749891) (lf 130857723322538) (lf 4228128799)) (node (lf 127005875364007) (lf 5436448837) (lf 25233653816) (lf 127005875364007)) (node (lf 16040452267) (lf 122609976533143) (lf 3359035) (lf 16040452267))) (node (node (lf 118209782145171) (lf 4362575931) (lf 123710025113761) (lf 1490998)) (node (lf 14966841503) (lf 56630687899719) (lf 132507057873069) (lf 14966841503)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 3195139) (lf 8560118005452542083208)) (node (lf 106114751766697) (lf 14564384969) (lf 3162443) (lf 106114751766697)))) (node (node (node (lf 1417373) (lf 1387141674337337364) (lf 122610245001371) (lf 3457383)) (node (lf 10404224882845128286226) (lf 106115691405487) (lf 195720318304292) (lf 1966192)) (node (lf 11476983971) (lf 12101460473106039095304) (lf 1657386792662171728) (lf 11476983971)) (node (lf 1417261) (lf 62128917192781) (lf 3244303) (lf 1417261))) (node (node (lf 3422740499) (lf 4362543159) (lf 14832853197) (lf 3408249)) (node (lf 6241624093) (lf 141300197728433) (lf 131957033582760) (lf 6241624093)) (node (lf 56628540203047) (lf 129206509478091) (lf 9445818463007429755056) (lf 56628540203047)) (node (lf 1433647) (lf 6107586579) (lf 3211569) (lf 1433647))) (node (node (lf 1237015) (lf 94905178124558541550665754) (lf 122610245099727) (lf 105563317338136)) (node (lf 6375596059) (lf 111063963566275) (lf 1941613) (lf 6375596059)) (node (lf 26940786663461) (lf 7315628109) (lf 8255266875) (lf 26940786663461)) (node (lf 8781505959783715651750) (lf 122060220711062) (lf 3162431) (lf 8781505959783715651750))) (node (node (lf 963870386419851410) (lf 4094124061) (lf 141302345441441) (lf 1523770)) (node (lf 106113677910169) (lf 12027664488512367419458) (lf 62129856897071) (lf 106113677910169)) (node (lf 58827831877675) (lf 7449731143) (lf 3326211) (lf 58827831877675)) (node (lf 864788446912544936) (lf 119311441666201) (lf 3342673) (lf 864788446912544936))))))
set_option maxRecDepth 524288 in
private def p2303510 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf6a1cec39d08dd1abe039822e81370efc1de809b0d5d027604e86b68f9716842c94669849208f433447c9831613623e3c38907260cca3e2c29904f20ad23e1c19901890e6e1cf839b0b391f0637e873c8f7f018c1ea410d81d604323dec1d703b604823ddc15309651ee60cc87ab09ad1ede3d584d48e7f00c41c784dd0bc6066a34dc4b509591a361c9838f05bd0c561c983148ca7194c33cc4e30d39199607880b28ca7194c34e465b8d2a138c24e4653891e1272325c4e909c61a6a321c66f0d321cfc33b463b872e146401684628a53149429484d48c73157433f432f85d20cba31bc0f500fd1826304868d07da19922fdc43f0bf518d603b822e8c67156c2ae86788c4f06ac26b460987ca0fc4331460382561b8a2fdc4190882178c01245ed86960b7a2f1c4d503621372094c1290dbd00762f1801c800b178c00245c58bc617122bec6090af915fe313857e8af718ec2bd45a18c7616822c6c63b0b19177e32585de8b6f192c2db454d8c8615322f5c6530c69177632986028bb3194c2ec45998cb6166216bc65b05ad046632d81188b5b17ac2ee454d8c6e15322ccc6330a99165631c854c870717ec1c142d78bda0b5a08cc5ad023100762cc801c8b27164c00e457f8b2a0072002c57f000915f62be80048af715ec002477f87d21dfa3b9c48d0ee51c8e27e87228daf156436b4793835a1e4a3b7c3630edd1d3e1f6874e848b03e412282b68f6b008c14a47b3802a024a35fc3490a261352318c23b0d7d188e31886228ca319442a947b1802a02522e5c6430b95188632986208ca3194431f47af81e209b23d6c3af090d1eae27a84f70049166e05e85668057166c01547a9886a1e9e1448566839b07340e582248f4b014414482188f4702f410c47a1815609b22cbc01d0c12165a055c0ab00150dae29b836b0a791e7e16a84a68aef15dc002479d83d215e600e85790b7d1e6e00e82e70b2617be31d85ee8f33070c0e082248f2f065c135479584ea09aa3c9c11d02611e461bd85228f1f156c21685628ca3194c32885648f1b04f424c84a88f1706641354789824605ca3c2c785094d18ae13a85648c37147c315861a8f0f0d1c16f47858a8e0f4a3c1c56b076214f2062c27304d6031435e4781893e128c24882e6855b053c11642ab855a00b4155477f85ee153c3a883d48efb195430684350ace02e4238477b80c60fac1e9477985521b5237cc5450df11dde36782168eeb112c2398377079d1dce2a886ef095518d631a854c8ee3080c10086708d2b123424786948b37192c2cd476f85b60d3a312c64b0c491db610182168ed7156427185628ed315042b146178c86185a358c3f70d6117562f585d48ecf095c161476587e6155a317c6310c5d1846247849e8b3f167c015460f8c22183a3b1c4e909391d862ae827d0acd16d62ae85b48d57154427486aa8e7f123439f462b8cb618aa3afc6ab0aa11d36177874c8ebb01cc395458387e2160a3adc12b0dbd1d6626f849c8eaf01cc12980928c8301cc0494583849e03e42a984710b0619023aac2830ea704ac10f47518c0218f23a7c06307a11d3627d84a68e971ca424f46f38da2127a2f4c6f3043d161e2c385e88d531aa430b47498742147a3a3c3a10a451d1617b84aa8e870b9424e4741877215ca39fc13b09551cf62ac84e30ac9138624784e10939193600285af0aef19342bb459d8b3a00aa39dc201044d1ce602882188e6f091c1018277042d163e2c7801c8d571aac32045758496154a2b9c5750ae51cd617b83ce8b03158c2c086508bef0a0c2b342918c9617da147c291003e0a3a399c25104591c9e18787268e6301e4019472f87220e1429e472d860e12b2395c3f907b91b6e28886da8e3f19142a845cf8b9e1c7c2a847298da2153a2c0c5810c7e153a2fac6310be91c9e28784ac8e4b055411846018cb61802391c4950e430bdc253471f8b0e192238ec27d04bd1c6e1d084728e3302c42144717816209ca38ac48d094d1c4e24684aa8e230a74117470f861212b2386c1d90065160e2c1860c8b93194c2e4470b88aa0f6a30ac6530c29169630885a48e13160c32045a78c96169a383c6410c86179a382c4e90dbd1c0e0fe82c88b6b09e42b345858b0a16d2380c45f069210a237fc5670dfb18fc37dc6530ca11be637982168def0d2c21446f588721092379c5c90b0218fc2a946f18c7e194c2e4821a8ddf1b8431e462d8c82190c31645d7885a159a17ac2f5094d16c631d85b08b1316242eb46ed86121b9a375c2fd079e0e0425346e9861212c22f9c63b0be5113e1db844f05fa0f3a373c3f707b91b9632285548d9f1b3c2e446e3840609f410b46e18cb6186a36fc48d093d1b561ca86d48dbb066426e46db8a1e00ca36cc50909b91b5e24784e3098d1b560ee80328da70d9c21346d18c2a1b3e329863e8d9b019c03286ca8c3f18c430f46cb827a04fc357c6af00091b2613686c781ee1092362c0b108491b0e150826c8d83191424e86198b0a186235fc063044d1af626b84dd03760d9c01246bb83b204822cec59d0b2300742bcc5790b211ae627e84a88ae715cc00246b7800a00742b9864b0b1d174632d85d08d6b13a4359c2830ac91ac618483d88d5f00ac2bb864d0b391ab62ce802a8d57158c354c5830ca91a9e16d84d48d4b095404946a3847e154a350c2470ce5) (q (ReplayFast.packedGroup 6 0x155e0fe84b702f1079e412876f084d027612681e701390ed62de81e8813b0fbc2ab87468133026404e438980da012a1a8c27d105e200412f409f8b4e027a0e1c0f905061ad40e1432f854e0aa4019430d80f20c34333869f096212cc4668725002e130c35883f705d20e2419782df076a0d8422a83508e4b01e425988cd0d3a21dc37482a30d1600cc4688764861b01cc3958253061a1c9400548d7853a09b246ac14f04a212dc469c88d10ed0e2635883f707120cba209c397082523461c8863f05be185417084e0919f01dc1ef48cd8a2a144c01948cb869622aa464c0c9021522a622c88a88ce7095c084808e8cbf109421080a906860092127c24f0cbe08fc32e424f849e09043394531888a1eaa0cac195006512162988484918f0a341458024918b0a7411648c38a161434019463389aa136c0eb850b0065175e20586330bad2306135826d032222fe0548024917b04b436f81a9042d190612a86409177110421f80249173091c2a846f9891e1be245bc1b7026122d612a86ae9087210c43a488d846212c444684ae8f5f03dc3d748b38886111401248b187c61cd2457c43f084d22b62ad86909157136c26a81d703350d361c682dd069922a61a18025087a029421246e989721ba244bc0ed112d20de242852b0905105e07b80ef0849104e0ee80f70065037e20b841301be20da29fc4bb0a7d229e079804a914b0e143f448a3835607fa23bc477020e1eac29d48a18b1e16dc0c246bb86960d0c05480b1004a1aec005489f88ae00ca44ec365069d226e095866a913310a421080c7016519f6274867c912f01240594895891a12721dac38506c20ed2449c14b045922460cb80c4911f033414a488d81e61b52445c01502f5221e0ed80328cb701e41ed4611898a196a272c4e50c2121860618024906315744184829849220a213fc55d04fd1cfe1cb873e905f157444345118a2221823efc251105d1cb60e987de86270e34189433186620e1c19a47238e5a00ca30dc0570095155e316855689fb0e8427e861b0e450176003805c91130fbc2a7488784fa1592442c19909ad1c7e141812b0b96195442882b78c321c7a0f5c1470459070e15b82b9038607aa441c4ff03d1220610082288c9b19340a04631840218c243fc48d095121f60aa8133024121ee126855090f305ec0bc811b02610c4e16e83128af315e40f5459d8506080410c41e383c6167243bc25105591606274858090eb157413c856486f30de41c0851e90e70d2c21048718026021a437c54f0da21282436c0b104e11be6271849e8b37172437d8289043e1be42cd486b8162109a434c1fd0a6d219e0cc84da8d7713340dc86bb01891ffe37086010ffd21961b880cf00490efe1de83be90c70ec4200848090c312dc42fc14d095d1d0e278874290bb0ec42b5848a90b7126c40d48598aa21b442704825904a10922cec1e50b39213e096884e8feb0b3c3fa48338df617ac2b187a905a610cc3cd47779066153a046c40501191c1e1b1834c87a7093c07c870686fb08f410087770aa10586141856882730f4c1be83d081b304e40b084a8810301841e880d90101215e128829d0559215609382050435214e1288232905b145441648518aca150424f484f902e0a1c37c484d85ee0edc22483ce80a30a24028821e90970b8c24884a0909310841cb84d4908f094c422c0730e211c2e03983fd0e15210e37d85e4908304d411a45af8b5e050208bc1170222085a2e0c5b10b8120fe140821703460ad241ec19704e520ee0ee82b08e0f154c38382b6907313c43e9835d0ac520de01c809e89df0a1c27747518aa61d441e942d185a20cea033c06707a120d62e882289067166431e483184fa1942417c14b054608ca416c19709ad20ae284870e905304ac379c6f30aa1124e24884930ae5209e04a809101ce043a412c38f084d1846096861088971104348405580aa002a1f3c3e708961efa411c0630ccd208613681af04e5207e07284828b970a0c121812b0c2e172c40ec49f1037152410b4819884a10a406783650049205e14384f30ac9205624982050bd5204e11381c904510bc61dc82f107a520463d485450f49203e02782070431203600a83308d73125435c45cf8492173a405c509095d20261d7848a900f07ec29d46cf8d9e08620d0c1130342061a402c3e90a9d200e274851e900316b432c41ed88ba059622d803282c705940b181c103d91ffe2538547079d09fe21a827f0acd0e76306877d073a163a277c4ef0ac91ff60d385648fb70a943ed47fb85b60d8c1764605849218123fcc2f10fe91fde24686988feb0ee41e747f385de0b7a3f7c7ef08411fc62d080528fdf03c4213415182a208b2023c0c3008e01723f6c20304f61e8a39cc20304f61ce23f5c17d09ad04a627981288fd30d841d940db87ca1a3a06bc66f0492035a01ec0db007a028206bc6050cdd021607080d70109038e071844b0d591f9e24684a08c0b09f42e74437886e15fc30247e587e215d23e5c7cb00a50e76219839c8fc7000402947e183f614fa387c4b50e1d1f7e08f819a8fbb117c3edc2a300650a6634382990ced1f6630c849e8faf117c01947d5861e00ca0b0c1c503960582275c18f09ad0e7e275839f0a3d173e09585cf0ed91f4e09584a28fa30e3c3b747cf8a1212b21dfc3bf0af51f361fc86b780e6) (ReplayFast.packedGroup 6 0x43e046809104ae043a03ec13b0cca001c170826500f90656016851911f101f62a7863d0c02191430f863f0bb21bec31c819f012e0574262807d006602cc3b881bf03de062c01a84d7037a13ec13a867b0aca19f4347826104be04540c385bb0b7215f42d881410286088c17d878480ff029405380c100fa00cc03f800b011a06540a2860902420996091854f0da221bc251848d04c919ee2a786450c3e18fc37d887f0cf61a5c335c4e9105d0996274869681e312e435f87fb05da0db426a88af0a2a03c401940498cca0b8406b866b113619f42518249056d001e332813b05c20f0c00387bb0092116422b84550ede109c42c807d80fa00ca024c2e10f760f0c0f388fb064221dc07886e708be00cc024800b028a216431c873304c91eee1e182e106da23642128329064e21dc47b84830ade0304480407d829608b411a825500f9001e33284c3064212fc09d82e103ce001c07887bb10ee115c42c803302ae23fc25988970092075c00f887d00151eee37687d7112e012400f800b02661ef43dd400789860c9c1908329097e0b841ec842110ee1dbc48188f7090600bc01884b30ade041c1608897016608bc0038158849f15bc24380e50215043611b810d049e07c4164490387221dba480c897058208bc42c489f88b2227a319c7ef0c6523f6080885c91c709f413048ab832a135a332c3c30cc91ca60c784da8ccb1ca447688e109760084011836306da109c3328007115513ae3f78343005a23e421280f508b2012c27588e291f30294056802509d713ac00548eb8ae60e72394c8eb11f223f422a866385c21ca2330c66307d21982394c68b0d1e0fa439448ff82ae08d247ec8eb11f5054622f84610c6a00cc0a8800a91f70b8447a48f991d60db247bc329064e120247ac68b0d260fbc39448e586420ca4472436d8ff60bb41b6842082770f0c09d48f38322136a3b1c7630d3d0f4e30486930d0e0f4c33348e189760bb23ebc7d70d611cfe15080328d7306640054681887a0092338c1210015105e07980ef04610f4e14183d28463012c005413b882e1ae4470867106a208c409d86810ff61cfa470c6b9046204ec46dc873119f1b1400547dd847e154239fc41309a91ae6338813b0462105c341873f00651a0e210834900651a06174800a8ce323bc11842bd8d8a0af421043df80160d46019838f10d50c363428550846304ec20b823103ce02c415e842106a20a7c1864351846204ec0f380b1057a108420b82e106a21a8435c4351854e0c3644f82e10d050af616d800a846304ec118867106a2105c15182bd113e0af420b87dd11b50af618682bd06521a0215ec4210ede0e1415e436987ea0da2186c2a3082e0b84186887706d20ca425e430d91b60a8c20b87cd0d621f5426183df119e053c005866704960c32338c67105c21ae4342c23d0ced19c63388231082e0a8c44f82310ce215ac43186818ff6108233ac3ab006519c6340835185c20d4435c44e3808a002a1a8c639052e079c3b8823d012e19c433a84e306a11a06118841702760b8415186810d071f5c43b4681882e0b8443b82a305c20da41f0872886d30f6c1ec803300ee0c2c0054231846218e4170826485b30c8416c42af86420ba437382ab80ee002a118c417055e07740e888f300620da422a844703b20b8447086b9046e0aac11888e7048e017c25d86830d021dfc34248e1896a0b64259436986d22382479c0310ede108216cc2d9062101f6024807c86d30c9c1b483b291d3109c44cc0b100151a8611e86a08d730adc329455f8cfe157c34e44e18d3a138434f40c3809201f40618094867b192c2b2413b867a105c01988ef0275099634f86870ca61aa435a413b9132079c132833d0ede1084054841700660a9c14f81d103aa077400482e10d7223a409d84bd05d6009409781bc91d323a446e82ed06d214ec2b884550d161a3c33b86870cf20fa411e82830ca11ae644c833d082e00cc153829f05c21ae425b861291330cf420b803311de00b40ec81d511ea0ca40908123000e0cf43b7889905c2079c05980c30182007c09984bb02de1ec4479845500fa08c442cc69d0d3e19dc11e885891e71a4c47983f10ccd23d60168009000e0bb401080b303cd23ce34e848f10dd23c60ec88cd83260482370c24f0aa11ae634e86870d3e19dc11f88588c27233443d413b8cde1a6434e869f0cee194c09d86130dc21ae243dc66f10f61a1a477c1dd03aa135a468c56b0a75209607b80ef08450cf6170833d11de0ca41908327104a0d2426a8413084120960178007104a02cc06088d107b2120c43b487d897221f2061c0c3016523be017833d0012001c1768021016620923a2c68f0d321d1434548ed81ae19fa38ec2030e390af624082bd09052366194832107b10cf6170833d08be0e3c22b886710ed0cf646c800908420cf41a482ed11d712d4474c4bb11cf1a5446f48e585c20f6443b48e383fe23862b8853a91bf19bc33c882891bb156434e48d98012209446c833d083e0e14176832911ba120424182bd0add237641288d9071a107c004833d05da0ca41ec834911b70b8443b48d985c2219c21088d188be115c43b48cd8c7e185432948778e52036e06d86928e531ca43294809804a0d0c3db480181e603b413946ef90fe1bbc2a847658ad62022395c4e90e951c960f882a30591))) (q (q (ReplayFast.packedGroup 6 0x16842df81870b9e080c02481c30fc603220e3c1c7014d1a5e34086550b6a1a1c33d88dd099319e4359433b830a13242658501067519ee3628873001606643c5827101de02a43d580e48b6b1a1c21586890b6a19ec33f468991ba19e42b186838caa1a06384867d830e154233dc67b09ee0eb233dc2990cf60394338800b06921c6233dc0af067a0644138467181ca00cc005819710d919960e7853a8cc7075413646618516231c16c87ac8cbf07d4286847682a3100c0a8465d8f5614343e4463b918e0a7c163463584a214960f58635001502ce1a580b30152110421341db887211541fa81db06260f621c4c29d031f231c460416d89ca1aa440b412f80ae0e22053c12f11760cf42108343004a0294053800b01cb04940728032825f002446540e58a1a22aa059c34b05be1d343db401f884a21cc0fc801f004602cc00588f901de0394097818f0c76149414782c902da04820e3c023087221cc0e388c30d06062e0c584d68c7704bc0c781bc88fb040423e88c311a118ce12b81090595184e1a585e28c230b6432f45cb8686219a0c6c18d114e00ca14cc34b024a0af414c457d815210a221dc3af087515be058818d0e0209cc2308197006515b63fa82e6875b22ec32f432986960ca21b9c4f506860eb4175843f06e5149e02b800a86ef0ddc25345198a1a07d414f8477058d13ae1af849c887713d41a1843b06e5042e1708759000d030607280c1021512061d883fb0901130e2f882e6892f10e4431448582561be2193c6210df61dac19386d688471164212441f80d6002a1efc497094d0f1e0068666878709f4101825c86db231c46b4351853e00ca0d8c28b036209aa19ec8bb08490cae1a886c486530c0416f432788560cdc210418d8162063436243219042206413642ed91de1e5a16cc43b0d010af647781378a1a2242092c3490a16135208cc125040a04dc08c41518212054214cc033015e10a2133c48d0e4108b6463826e8447172c32a40078786001a0c9c41b031b208445d41538212199a086c29504d5001e00382db021a10820a8c485090504ee0fa80328267052c0ef410d800e0ba4086800705b601b447d410d800e1154174800705b6198c036c7ef032a01b2003c151000e04ec086818d02a2065409981530276001c0c9810c82a704ec0038151021a099c11682230276001c0a8810d04ce04cc260832702a5099e433841f055d054e0a9836302a6107c1398191032e134c012828d019a002c2758350845b23841b188e8844704340a88007027608b20c9c193044508b63198193883e09b20c6c15306c6107c1578153083e09cc0c6819101ea002c01280cd009506360a9841f04e6065c1ef4153884e099c26d410d82a2001c09d8421084a197c1a4819104d6064405786c5036e04320a8c007031a1f443f7815102a604ec170822d09760a6413581930066115c47a429982660b8413a82990d3908b609988e6831b0544099869506da12ec46f4151826612f40038153027605443e8842701520b8446e822d067a09d4135818d05d60092116c6550c2e194a0a8c4bd064e08b40c6826b0516054447284bc845b10842128363117d054e00382bd0fa223a2099c007027604cc35f882d02a60664019816f815e09ca0a9c133000e20b4467800b01620d4407a83c7009504ce003816f096a0db43fd87ef096e21ac00582ed004604cc0a9845711f505be003813b05c2079c05780b1001608b425c836d02de12e447a42c587260e5c259416f88ae054c0b782ad10b108b60f380a905c2130c1758025031a09ac145861282a708b40a980328583063409042af833209ca14cc6110d521cf2132c0af08b2108a127c00b045b2334019422389aa01ec28c415782ae08b20f7c6390acd076e22a8420811308b4044823483af19841f983ed0d11074e14c867e838f116421288f901ca1494293848682a315bc0a88403090106561a48848830f091c34341518ade109424380c1049d05161a484570841043626b88870ce103c606e80a08193098412f81c7030d01f6052802480ef1574471406d80f600ca024c6cf0aa1001e0248439000e11641b6842506520c9c40f40078cca001c024813b00da115c03b84bd097e0cac01982e100fa135c0ed81450aa208dc116868480fb074c0e7879302e208dc0ca407b89aa075c26d4077800e0124036845508ae0b64019851509ae074c259406d8cca001c024843902760b841b688f70842109419483270ade0d241a18483018204241608025112e00cc117818b09ae14540a28551047a092c32e4049800e199402480f1097a0cac03e806d08c203d407582e1078e023430481450a9d01b63328007009203c403e806d0c76118c1a484d480db1994003804901e212f4194832100fa0bac2b6813b05c2117c01983dd00ee00940c584d703b605140f7855100160abc036810c80ef1994003804901e212f4190832900fa15b41ee845f006604ec170807b00ee01b40a285510dc208dc0f882c501920b2203dc665000e012407884bd06420ca403e83dd078e117c019813b05c2002c45587bd02de054403d87b1020605143508550832b15440a2c63f0c2a043e3fb876280ff062c0058145024101f63328007009203c425e832106560ca409d82e105d60f0c1e383d9084210941a4819500fe009444b807d021e18220f7c12f0241) (ReplayFast.packedGroup 6 0x15dc27f85ae808b20bc40b85650ac619fc13a8289086e0a7446b835304d60b0c0d58860803f119434f84e90d32102c30a86fb021e1c144178123025a19fc00f80a6807b1194003869f09d21a6424684bf02ba12f4205863f0c8a18f432386150df61724317861f0c02169408787050216048c01e868f105e04b433f807f014e0acc2a18545003e199c12583ed0f4a1bac08a843908020f2402680470092020413a845311ae1d3c33b401f91ba095c0848407002a025404980450872051400f84590c6e00cc14e8892803f10941d680af003d00f634c848d0c7e185408580070d3e1c14087863d0ba21bec23284e9097a12fc205845507f620bc096867f00fe029c2a288dd065202cc21c803d0de90456303860b0b2217141ab851f1106148a059c3fb04ae042400a870b012a024c33b8685009a017c27182270092066414b8794814f1bec2b2856305120d7421b407f8d0e061c359828302c21514024835d017a10da01ec047079100ee11e873a80470664090401f90e601fc0194007803e111c34c848d0816001c25d868b00461a4c1f7854f0c7e191431e87090c2a1bec2e485d90c3e180408580a7016618e433f877d04fa080c40b873d0bd60e742d385b700761a3c3a2877f0ff20eec01e8573022a01da01dc40b08be118401981bf007608dc342824b05461abc333403b840609f43718219024e068401d80c901e20f0a059c699091a1a2c34983ef0a9e18fc37d863d0c02191430f8709088e02cc347874511621dfc3fc83bb026a150c02f8817073a15cc09e867704a20a7411940b384b21a2c246869307de153c31f86150e86191430f86210df61c24223840b08be118401981bf053e02cc46e86790d3a23d440b874b05c60e7409385b705220cea059c0b30a1a15bc3e1800a814f001c25d868b0d321234011869307de153c31f86150e8619242c386fb0e12057400f84470d0e029c31c867f0efa09e443a84f30b2616442d085bf030e080c0e185eb0092045e01d8052814f007c223800709761a2c011869307de153c31f8699091a18543438571021618f430086450c3e172437d8709030e0a0c427873d0d3a02cc053868f0e8a22c43fc81170a860eec47540a785061cf434e868b0d260fbc427848d0e86117c230803303e614340cb80a709be1eac3a58895016a048c09382e30b1e15cc09b803503b2093a053c53b0fd21362011c00709761a2c00f845508ae1164347803307d2008c31c867f014e15ac0948555046e1a140b681530e4904a622b8459006612ec345869908aa1a3c17b83e9088e18fc31e85c90c021cd41ea854b00be1f7c342827d02da0864333804d080619ca053c0230cfe18e434c801f088e001c25d868b08aa1a3c1f4846508161a1c34082790a9e19540f785650c7e18f427884f30b92180421b8735017a152c0c382188047001c00f845708b200cc0f984bb0d16115434783e9088e1a6424680230ad60a7c0538555046e0a2c16440a7853e1a2c34c868f05ee191431e861f0c021ffc3a287f907aa13ec09a805f03be214c0cb86770d3a14043664023800e007c22b8459006612ec345869908aa1a3c1f484470d0e1a042a786550c7a180439a85430d66137c15e8678800f23b426083170cde007c2238699091a008c05388df0256092441483730aa2137c27884f3118e18fc322863d000e185430f8601094202cc094868f01b61fd42cd879a8253117c2308670814f008c33784c1003e1a6422a845708b20ec43478033014e100421c885d021209243ad86670c320fb437240a783ea137c33c850d11a1008e26083170cde007c2238699091a1474343868110f6093430686550c7e191430a85c90c3e042c09480230d26029c3338405050604ac10b821f0a8a0134072c5f7015b10ac1e440a787e2160c07c8433086a11cc2c885fd07460dec1bb402390f618fc2e4866f0d0e09340118401079201343aa402388ae1164019842b083210f416c865d0d11007e072867f00461a4c0a884bb0d160fbc2a7863f0df620bc3b084df0cf210ac053801f084210941a480ad0066230c0c5415181ca23b2011c0e50cfe18e4011856b0872125c345816d02a2199a0b6c20304fa10e434c848d04960fcc2aa863f0c2a17242f5810b0e8622f440787390dc608642c78127009a15cc1e483b907ea1a3a072c0230d321234072818d11ba19e434e88df09761a2c210833702da15ac0ed81c70d1e09d433083e90ca20a2e08481d78496199a0b6c68b0d3a23740b6867904b2123434988f507de0b942a7874b0c7e049c37d8621064e1ea426585031141071e34581fd02da1a64246840b08ca15ac31981db0cce075c2ba824b0c7e194430a86fb05121d0c21b876a831b1b1433d8873118e002c27a85ca81cb008c34c848d085610e445d869301ca237433c88df0ac612ec32a868b0e122222072c28b09ee064414c81c704e1025e103857a80471a643408655012e0a3c13a873d0d3a0eb427b81b7036a0a640c380e50aa218fc2e4873d0d3a0eb427b8299004610ac21c85670ae215140248217009a04ac33784bb038e10a41a483b30a7613ec28686ef031a04d4160800a838f1074058872900150396362800b01ca02bc21240978d0219542f385db0d0e16d434b86390cfe09e443a873d09be19e427884f3084a025c0e3869304fe163c2c985910b6e)) (q (ReplayFast.packedGroup 6 0x8fc25b814902d613541b28363068212b403a83e109060cd40f6831080eb002c01780cb03da01d41fa83da81970bbc3478311076e0cd420388230ea103060fc84b70a120084060826509a903060f980330d7e008425b838a80b30f8c33b84b70a1201640f081fd03f207cc343823f02d200940b3803305620eac29a84df078619fc06580c10652121a060c1051192030413640cb81960b6437e836a82cf142425b8167095d0b6621582d9115a158a1b5c55307c20daa0b4c4f5075e14d20b3c3e300b207f40f981f9096e05a40b586770d0e08fc09a840b0d4618fc31e86fb0b92174421e84df0f5614bc07e816702c21a3c21581ed090d059e33b81671102013402f80630116199a21ec5090879102e284840b087b135429a836104c9102e1f087ab0a5e03f41b5c8b30915016625b85090a6e0dac29e83ab0a2200cc02c84f70a121374132c3e70f9d016625b85090a7a0eac29b84df0f56144401984f706d60f8c33b84d1087a12bc07e81490e5a102c00580a30d0e1f7431f86fb1166016413280d1115a18aa21ec509096e14dc26887ab0a7a0eac26f8511006603f427b836b07c619dc004840b03361a1c3ee863f0df622cc1328419915a1aca205c02d03360b1e46382a1058d0f9e454834c87230424203839087c7053c162c4b7101502c6380834908be108406385130d7e178c058812882b30c1c34d403180620b1419484b702b102ee093800110aa085c05d87ca87bf095c38143d787ca11c21eac3ed0aa50f4e0fe84bb0f050b6e45688dd1176142416d43cf87ae03d416043c390861f12115c22b0bb2172414b873704ee080c091825d043205f41d1c04d0242105a1cec6870aa20a0c3e043978dfe15421cac06d11d10e2e3e78509069a13520d6c821111e09b20b3c6870b3a19da0a6c5ed0e9a184a098c17902ee07dc09840e9802a095c0a681fd0aae054401980ff071606e40d681b702ce1014074438b802a07f412b855702a20524098411b84ae005408d81788437040c3d8414d829a07c40bc404f8496081c027821a8383185437c812709ca1bec247876b0e7a049410782890bd6164c1df843683170e2c1cb848882871da43a54111822207040d181430b8207a20c2c7af0065056e0c58185099504e627b86270a6d04561a486d9022a14a439684ae8237054408d815a80cb164c2c7857b027201944094139805615cc032813880cf1134033406980d2186a046c0150119090e1218428871b1014406427984aa005413c413383e604ca03ec07d0679090e1c682dd04850e4612b87b286f71bc42a8431585ba0c52191c35d06ae11ba17ec323095d09864398421084a0d0c05287ab11f106f617e83e681e303c4130416783ee0b0c0b381bc86ef03fc3b34355850601221a9c51510bd0ab644682ac86a3145426e433b8e2e002a195c02d03390ca61c98397095906760ce8272864f1a3c33b86310ccd0bb6057824285b7064427b84d685a300843da42cf85821c3436a84ae858312c444384ac85470e441c684ac853312bc1ca84b0852702bc079832085230d24197428b89d21a7a13cc1f3029605e2127c66304e1090e214889d084908e61538892846708e439d4229836e0bb2113c349084d07d627c81290da507be36382b0833b20840ce41df85f60f7a0edc3490afa02c20ecc34b0d710756276812d0dbd0726121871e818703b406141c789a21aea0e1c47908ed06d623c865e835f0fcc2ba41198932046203bc20300ed06ae2ae871c831b0f8c426418b86aa0b420b6c2db0e0d054e0dd886482a3095c44540398072032209bc3bb0e8104be0ec815a82530dc427c412586ba13aa08ac3490bc5043e35e81af052503a607480f30125042e0fb82c281c715741e140b38776113436540b18f560492053c42b084d025613c855d0df6176443a825d09be1faa03fc2490c0501b61a5806c8097187c31784ff10fe0704290403d81ea118a00fc1b7036a05c2003c007097a0c5c25f86990d3e1234274801f0d2600f4025866704960fc43f286f3106218fc322863d024604b433f86150c3e1744300810f021601142a1854511ba0204035868f012a002c058807f118e0d0c457407f816221b413681d503220a8445d832a80d70ca400580b10ade1c0402bc2a106a1012e003801f097e12f401e84050096153c18680db0d6e01cc22f84610fbe00ca025c0070d3e1a64246801f0d2612fc25e84e9062e18fc322863d0c2a1bec30f85d10c02043c382810b105e048c096867f008a150c2a288dd010201fc34780db0dd6025400580350162015c025805f00d60f4433b844d0d0a1d4417d86cb045102561a582df05de0f3c253844709f6178c1d6407f80fe0ca400540818332048409a8147095219dc34284fb044a0a5c062407f816204ba022c6fb0aca083c419403d803e1a4c003869f09d21a6424684bd062e1a1c0c388b905061bcc31f86450c7a04b430a86fb0c3e1804087810b0d6605842a18545085610cc21a80490b26164402685ef07920b9c1f0840507ee0b3c1e9868f079e1c4c0e480e2803f001c34f8699097e057425e840b08ca00f42a7855107c208dc33e830d049608f43338109002a1c2c04a80930d1e01bc21c801f0c3a011446e8639028a0a74019814b0111011611b84e9091a011432a86170e0a049c106854d079a0eec1dc8713094e) (ReplayFast.packedGroup 6 0xd5437d804d015a0582007c69307de1a7c2a7863d0c0219142fa862f0c7e172437d868709d21d1c120826105c20b8c17282650a82150c2a2872b03ca13a404e83a107de091c141816106aa049c2158435009a163c2c983c90ae6163440780370cce003c1fc831f0d1e0dfc1e8844d03c5099634983ef0d3e153c31f86fb0d6a1a1a130c4e90a9e18fc37d8615093a1504359425d89721a620e4c4e90391029606780cd014a0d2c118425b887202bc2114253872a23cc45d424f82020b1a121c32f04d5090634f87490d2508f602d83c8845708ac1278425084e0e3c019422b815e1b22085c2870ffa206a00fc7db0066042c0a5801e82cb01cc0fc87cd0fbe05920d1c51f0a46068c0e2879c8073014c000803884470bdc1f587be841310c42c94061876e114403083d083f3117432d41cb8956072c25341a98a4e024205cc30105d20e3204fc3ff002a09e43ab80ff0d6e1f1c019403f889210b431f863d0c8e1bec300860f0ace06a42ee83e5076e0f4405c83d70bd6105406a803f0b1e096c04f41f38ad607f41d8853e83c310c43d34071900e22ca034c3dd07b201c403441db880e21720ecc3f5061e0f620e9c201047a0a243d183968337100c1e44185891a185437d85eb0e0a083c2b24183821215ac1ef418184461aca0bfc10904a60b22015c381038a00aa0bec4ed050204b440e416d848e05ae2a886fd0d6905a6075803282cf0ff435b415985b618e20a4c3ef0e3502ae055832a806b03d4149400b806a002a08ac0150d490416091837c81fb0abc20986dc817302e405f83d6800b001426140ef8d1e1a4c325869d0d3e1a2c27e869881db052437440e9877e164a073c02f005a146a065c2030cfd030629c82bf0a6902361b881530119026e25b83e3029e032c11b82550cce026c11a805f096212bc17786db00f203b407a868f07da1d441db80fc8137030406582510d0e08dc1f1869d091e053c25b8297096212bc14c82cf09f61de420980ef0cfe157c101827701ce03a404d87370432048c0268417024205f412e85ad0cb21cf204dc2ef0d3a123c2e685c70c46162412f825d030605fc0c0809b01fb090c348409b81360ef42078411070602641ad84c681d309dc10182970a9a16642ed85c704ba1cdc10c817d02460e8a073c2370455032e0a784b70559031e33c8650818312dc0a784b1060612bc36d800907c6031c0608686818f053c25b81fd04a204c41528059003222dc1bb40c18d3a0acc123839c816b14342858033018e137c060867f016a20ba060c50d099e142c01980ef099a030413840c7818e0aa433f40c789be0a94341882e8183137c0a9882501820a94154828e818322b413a8565016b1954384830c814f094438840a3854e20f204ac27104d603bc158408d84da06c4063802480fb231c1364075833209c2034c3290581016625b81fd02e500c628483e300b201a426f80310cfe1a1403e863f0df620ba018c069006201641f1850900ea0234342807c811b12dc28481fd0a7a13d446384f70f56137c34983e30c7e18f437d85d10f1e1a44054808d0e5e134445280e904de1c3c14b8326811b1e3c34888bb084d01d603487ab09be00c402c869307c619dc25b850902ba1a1c11f807d0c7e1bec3c78691015201d40f0853d011a137c3498509047e01f431f86fb0c7a17443d580b50a3a229438780db040205844278799086615e203ac0690f56137c02c86930a120f8c33b8687047e01f431f86fb0f1e1a4405484b700ea023614180a70ad101d6284807d0c92161c27a84d100ea0d2c14182b5052e1f0c19d407d8d26154c44480c101b501d61a687ce80d300c41f18677096e142443485350a6e1a1c0f0823f00fa01d4034407d8d0e19dc33f81d304121f1404a85e480d3142425b80310a6e07e401283e30cee21a4343823f03e6078429a80590d26135c26a8385114a00cc38780a301b61a8c324858700fa09b413a80cd019e0ae407c8667080a01a41e481d902d901f614b8283056900c602c857101ce13dc3d584df096e07f4046869307c61424288880b095a0524065868b111218fc37d878f0d2201f401881db022901f6349868b111218fc37d878f0d2200cc07e846100f903f618882dd11760292065c4b70a1212b4177880b026a01641f1867702b2032a073c4b703fa023402c83e30cee142429c82c5026a12b417783870766032e074870f0cce1824347824100c60f543a8863d0a9620d2046c50909ea14e403ac36109a9016625b850900b201d404684f5075e14e2046c05900ea0f8c33b856b0d0e12dc28880cb09be13dc04682d90caa1c243ee40c18e1e1a2a046c3e30cee15ac343823f096e202c03a85110196137c27b87ab0a561424256808d00661c8c3ea81450d161a3c1f480c0811b0f9c05280fd005e052426e819b01820f8424181ed01ea1a3c1f483ed0d16061433380cd0119029605284268197142429c847b08ea0eac0198261071503062a9863f0df6106203ac3e30cee15ac343823f096e14cc29681f903e601d423c847f0182009407e81050066199c39386bf0d1e1a441db83ed00c61d4417787ce818307cc25b8509101612b40b584d506c60d04151833500660c4407383da80eb07cc0fc85090182009403a8033067e135203ac509096e12bc01781f90a1203044048691004a07cc1f186770d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x199c06d809f0d15007e00f806b08821eaa00fc4df008a19fc00f87ab04fa000441785cf0c7e195433785510a9e185c018824b07c21a64333889505c208f200fc00f008a19fc13e80010b9e18fc33785510a9e0c3411b824b07c2199c084870b0d1e20143458391002a051403780c3003e07d2022c04509be011c0318197053e09ac06282750a2a159434c8655091a1c24414855100e619ba031c04500ee018c046818f11b613d444f800e80c701dc15080330692018c2f184dd04c609a403fc8bb0455018e1a48045016a104c00784290c22018c44c4077808a066403b86dd00fe00cc461800f00d6051203fc2a102dd01de26683490e7e1f0a031c34b0c2606c4209805380d61082023c8ad11ba18e40228047001e1eac22080a9051a08aa023c0530cde22b446e86390872096c0a28033008e01cc2a840478c7222b412d88dd08720514019829f032e06fc23280530cde011c345804509be15142a082b30c7e191432386150df6172431785a5093e12743a182e100ee199c031869f08761eac054822c80ef07c414f84390806095c08483c90586013413a80730431018e2ad854507e6092c3d2884f086e16440d1856907320c6c10a86ad010603540434053915a237431c804509be150441440478c722374456804509be150402388290cdd0116029806306860d2446380450065018e4338252808f22b446e86390a82011c349800f097607f41b98031118e0e2403182a1053e230c08d80330cce0ea41a487e50a7214f436e863f09be0aec09786150f12127a031c3731181011e45688dd0c72150421c825b00c605140198197053e07c403980470d3212e41a94047880210e425280070aa218fc30a849f112a048c17081510792011c1394073846e08e4342406389be13a40f9869e8087010c218842f0b2d010e2b38563050a13c42cb4039800219fa013c2f700c608ec2e8860111021dec1788223037a02ca000c5c9000201fc337400180ee01cc03b80390bb21bec2ae827d0406096434985d7105e159c0d3835f0afe126c2d485eb0086009c000811301e10206200885c80ef01dc34f85d90b921bec2ae827d0406159c13f80b70fda1a4c12f824b030e1a1414b80850ccd010e37d855d04fa159c01c85d901c606ac089840d004f00e437d882f034e157413e856706be165c2dd857f0b521764101873d0192010c050802701ba0202039c55d00721bec13e8567105e0d7c0d38465086e00e437d882f034e157413e856706be01cc104408583fa15ac0bf40398b9209f43b6824b04061bec4178679098a172413e821d0df6157413e8567017a20bc1af85d90406205c2bf85970b4616ec01c40778df619aa039c6fb0aba09f42b3882f0bb2080c0398076810306840714077893617aa039c40d077e044c03b406b8872003a033c63b00650196124866e808b02bc361402b846e1a14124866f0972053c46940138b72164c04c827b0191003e34f800300e6191c30786450c5e18fc2e486fb0c2a13a41598693001e1a2c1f783a10482004c015872b10521d0c0d1402b89d21d1c0e283ef0a821234247858109de10cc2c7857f0f3a189424985ab0256141c027802906f203ec0a4400f862e1a7c00180730c8e183c2d2863d0c021744322861f0c5e18fc2e486fb0c2a13a43498013001e036c04e866f0fa620a412485410922042c41c879a801f1a7c27486fb00260c5c30f862f0c2a0204095812d0cde0114035800f0d1d004e14484350ad1003e2748317010204b40ae882f0cfe1e3c348862f0566019424e80670ad20854109801306ae0e7c191800f089a00ac0e283b48027048c0ae83170c5e0acc2c981a30b1a17bc00982e70fea111c2268469075a0e6c04381f70096199c12e815080cf10cc2c981a30bde119c2b64065824e04b4274882f0cfe15042a38549091a12442c085650d3210cc10988570cee019c03240818e96128c0a18851092210d421982870f3501ae34f84e90df620bc33f83170f1e1a442e48615013a0214333824b1022213c022808109461b7c170869901da01aa040c15d09d220bc33f83170f1e1a441598123012215042a2849d05c201ac04080ed0d310246125884f09d216042b28433042a164c0d1858d08da21c2022c6150d3e13a402240858d3e13a437d882f0cfe0c5c3c786910c2a005412b88450cee1a14100884f010a017c44081350122011646e869d09c21be42478044813b057427486fb105e19fc3c786910c2a0acc1f88667002a095c42286770d0a0804042805f110204d404888dd0d3a158c3d486f9086611ac0d1409181221a6405886b109720f3a048c4a50e0a12340038123010204c2042c01507ee13a437d882f0cfe0c5c3c786910c2a1bb40488699000e1c140ea848d112a02e409180450a4e020446e40738d26153c2a8888907c20fc406d868b0cce0c3412487cd00e61d743378305002a19043ef816880f700ec33b4053853e01ec1a1818e801f153c316852280071a7c007828b013a1a1c2a7863f0df602b40b082e10d0e153c32485870c8e183c2d2863d0c0218fc2e486150d161a4c21584350866061c14181c902d605f42a185450b260d542c685a10bde013400982e70792000c1fb80530d1e03e41228775057202140f1409d87c2027417080ad8d0e061c0b585510a821b0204ec687030e05ac2a885450c7e) (ReplayFast.packedGroup 6 0x15cc17380ee815302a43d580ae81eb0fec1d88481091606d40f640198ad607f412880f30032230c0a5867511a103ce08082a5059103563ed80d481870c4c06140f181560f62058c0b10065025e10280968027080c1df801281df049c43740ed81060314057c0ed015e230a06ec2b7094502de05b80dc808f042420180468113185c384854d093e08342a840498092087c3a980cb0402048c33780890ced01163e686af008a1d7200cc17102e612ec00c40ed815203ac3dc80b881d7027426a40e78e2a1e3417782f30ae6002c04e86a705bd0396279812d093d0346416888509aa028404e808300ae00cc46387a08127144c0724015802a12ec43c81b902f501d630a86fb01250156054807501a2015404e80c481cb028426a40e38142037605680c281af02a406240d582ae1cc411740cf835a08c2059c0b90181016605780b10181007e0fe801f00b1027e059809f0065033624a850105e9023e12b82cb019a023a064c64f105d009e1f580268087156c02140bb840a02ea063c45b03b1031621386908187108434840c1884a1a4205cc8990d2102de1a28690816b10fc34840a981521a42057c0af0d2102ce23086908163116434840ad88ae1a42055c4550d21029621c869081430d24348409f88be1a4204ec34b0d21020e1a1869080ff000c3d4407b80061aaa036c0030bed00fe2ad803e80d715640e0405d8ab20172034c1ed06d1014e25a808280470b8444a401f82ea095c00c400785f6077c0e58504800723744568639000602bc00388990332007c26e80c5110a071c1a48057065e0ac200fc6390006001c44c8199003e107401184da803f18e400180af1186001c44c801f001e02a4029814500661ef40ee81b9052a1e2a029c5cb032a009401982290f79008e31c8003015e230c27d80071132054c094878b0372007c41d802301121a1c09a81550cde09340174007800e18e4001834b0152106c03687ab001e007c44f819706a2137434c84fb0cfa137c1a585410c8a027430f8025094e0dbc3f940078c72000c05780070c26230c1a58052800f18e41d68639000602a4057841b06960094036836f0d1a00cc0cb84dd0826007c0864003800e000c1a584270dee064c31c400780060d2c21386f7082617ea001c639000609c40c8807e800718e4001801f04ea001c03580a1019e19dc082809e800f18e4001801f05a201a446d822700f6028c01980f701ea001a03dc22711b61a1c33b807b004a0334118805f01ea00cc0cb8273052e08cc2ea8649061901ee0c881bb09ad01a631c8003003e029413a854500d2054c02481911042013426c829704620d242a8805f100218f401985d1014601ea052c01f030d028636e8291055d027e31c82af11e207ba001c639013e0d2426984cd04e623bc0018032813f10a431c809f01fa22ec474409f832209c40dd84da813b150431f86450c2a187c24e82e1029902660cb82a7026502560af811080d3033c14a40638aa6222406d83f10d1601a4333405d8866139c3af405b880a016c02e80ff00c5024e24f82130ac9024620181648043123438981cb004100de11f82010c7e172410c86490b0e18f42e8883f007609142c980370fe102360fe86328117135c451853a8113051c011408786161e1a02dc05b010d00162a48205040e00142504077849201da043c2570435020e18383a9066501de095837a80df0a0c10f881b042e0134250854505c2039202ec01504aa0174019814b02f207c40e88089104d018e037811480bb005412a805d004a0cc41748063028e107c0d4406382ee06cc0bc405d85d60e9c19a403591a20eac1d7824f006500b63cc879c8043167c2d8814080371c3c35886ed096a143c1e74009817e10da001c003001202bc016803500420a84190801b0339008601a8003001202bc00380f70552109437b86a10856237403b4007815e00b4410826d033a029414a400384b602bc0038021084a0cf42158821032203cc15482a100c609d40a981b7078a135c350823109f6048409a8003005e05641cb402f8dde1a62010c00701ee03d400dc19301061fba003c02f05da03dc0c987ef015e09cc055811d023e079c3d780f508c2096c11a80db04ea001c11b88dd018d001e017834f05a211841b08367004200b400d805d07921024043800701ce03040074087810e0bf425940878a2e016433480858aa618fc30a869d090a19ba00dc02f069e0b441b0836701ea03ac230802d010a0f2404584050036023404380590a2d0236230800701ce0232042c02f069e0b441b0836704ea03d40758461005a01341e08093010a001c18a80e7065a023606080ee810b021c28b80590109021e25984af064a0c42042c6690cde04ac2f44083815e09b44108343055e029401240778cf21d7a039c10903b501a625c830907fe01a2035c6bd0332043a031c02d005e090c04a404788861d92022c3930fb5007e031801f008e011433f80010c7e01ac2a8830d046e06543ed81ea80d7011433f80010c7e01ac023801f032a011433f80010c7e018c039868f061a1f6c45a4073808a19fc000863f00c6007c023806d0796153c186880501b6107c1c8868a80d7075c2a840638cde0114302867e808f011403580470cfe00c406b4047887201ac21580450cfe001c06b8693008e09f400083970c7e1a14125854f1112)) (q (ReplayFast.packedGroup 6 0x164c2cb8591012e18a416686350cde021409580d9059a1544322861f002a1ab417c87730e2a04d427d82350f860aaa00ac4c50a3a034c01488c30a0a1f0c01782ab108100262a580770012045a009c0b509ea03b2008c251013214940198347010e008c26a4009825604643f3804f05a615ca002c465001a001434c869f000612342a8863f0df6205c30a84e900f606143828565024a049c05f80e900110016001800508ca0044018848d0aa218fc30a86fb0b920154343800109921acc036867f09e210ac00980a9086e016406081d3118602b433b80990065004e00185510c7e1bec35984f1000219fc141848d0c2a01542e4815d03c2010c2c985b300261a3c1fa806f024e0efc2f58201042219dc02481f900d2230c04c401380061544322861f0c7e12341db88150bd6080404b82fb0ee6072c0a04011800a00342b581fd002e00c400980a500221a2c016868f07d2155431f86450002187c33f826700b202a427d80528027000c018848d002e131400281fd0ad600642e9863f0aaa0f8400a868f00361a2c0d78667012202340848047030600fc33b877104ea0a5c33f803b044a017c09e8673011e01340128219033e17342e386190b1216643a183bd0025006624681fd0c2a1724000867f007e199c010868f07ea006c01a868b035e1d0c1f986450c7a17d400c80e5003d006633387a500a2080409180190ced007e001848d0a3a11942c9801f102a17ac103809701de0b8c179833905ad00861f680210aa9007e2e486150ad6007a010c0030c7a1804322861f091a07f42b5815d076e0fb42cc88150dd6018410086770042094417b80f30d16230c1e94055800613cc2b281a5093d014e06080c5038602b40418066806b0fd43d58445020e0a340398836803f0efc09388550942013417082bd079200d4221801e807f15ac01f401587da0fa433380150d1500fe0468047118d00c60068698805b029405580c30059008e26f8022805b0fd4078401b8ad603d429881f2802310041e988fd11850016001802d001a11942a8863f0c7a185437d85c90c02205c34c866f091a04ac41c8705000a1a1c141806d00de085c02983e107ea10042a584370d1e1a2c22780f8800b000c2a8863f0c2a1a64337812b0e0a1a7c3ad84df0fce1bec41c80010cfe205c31e86010c8a187c2c284c5056615ac00881e1000a164434785bf07ea006c0b184c10d1600fc18c81f90c850046052803100b2130401f40058006185409587e70e0a123406c86fb1072205c1db81e10bd6163c2c88593000a025c312858b0b7e0b8c282816300220fb4227403f8ad6230c29a8537075604ea018c56b014a01644318081015a06d4019402d801a119433c86950aa220a431f806b0cd9006e07a88b3088613dc0fd801b003f11f416388c280370ec403880f4800b123439081df0009003600184a5001a05b4274807b0aa21a1c31f86450c7a185437d80010c5e174427785650cfe0a2400d835906ba20e409288030a46128c3378549038a025442b81e90cee16f411288810bbe038414d401b8006154431f80010cfe1bec277863d0ba2191431785c90c2a1474007846500d601ec215816d0d0e13a4252858f003619bc42b86770402007c0168520803f165c31481cd0f3a1e44283401b82561f4c41482e10a92124c03b804f007d0036001800d0d3e024c349801b0d1622241f7863f0c8a18f430a86fb0b9200042c285d1102e01fc33f8055096e00c404d869d0ca6132433b848f00ba1be41718687040217ac2c78123024e007c2b981350082220202ac003102e1a7c3378085025620e442585970b26025c2e1821705061a1c0b18055078d006e00180930d261a7c18b808b0062026c00d80630cf21a7433b868f01b618fc328848f04021bec14382890bd61dac21980ae8117000c04986930d3e003433788ed0256154431f86150df6205c03f88390b2617bc3c080dd0115024e001869f001a119405285510c7e185437d800100d6205c33f869d012600c426f866f0aca02c43af408b8ae2137c33c850909ae135405984b5114a199404540b389ae04e429b81cf03fd02c641c80088127142404980eb105a221405880b280ab034427a87ab118e112c081805481bb137c0688678817b083c09b85ea801b003434f80310cf202f434980630dfa1e3a05ec031002f1a74232855100d618fa006c0030cde04ac2a8863f0c8a185437d858503c2205c41c85970b26170c2f78017030220a43af80dd0f1e1e040b1854908560b84349800d00ee00fe333804d0335005e001866f0aa218fc37d88170c2a20e40f085930b9204ac00b8687050601bc036885b042e10b425080970d260b8c200868a802f000c33785510c7e1854242869d0d3e142426f84d5066e1bec41c881703c216442c585970b86163c32285850b9204ac1598163017a1a2c008882b002e013c3478693092600fa05ec0030aa218fc30a86fb1072205c0f0857f0b52164c2ee85c90c0a04ac425800d012e02ec03b8217077e158406f40738ad614640f640178ad612d400b83b10fc222ca029c0bd017e087a00bc4b5080201cc47e80170db6014c09d878281f7019412580910ccd034628480d0802b07cc0fe8257002903e6001854f0c8a17d431f8777102a081c077c01d0b1e17fc2b983a505c60bcc18e40af87720eec00e858f0be2) (ReplayFast.packedGroup 4 0x1bec3498687000201fc00b806d099219fc215842d01520314060809d0142002404f8033007a03dc15780ce801318fc000867f0506028c0cb867704e60a5c01b4007800600140068031091a154431f86150df6015400086930cfe01fc00b858f0012036c34780070cf2127c2b281270179001e2cb86290b1e164c2a8863d0c02191430f863f0b92123428e84c5000e0edc05781370152004c05d836d004e19da003c0030bd61bac00380968013005c2a8863f0df601fc000867f091a185402a863d0ba2191430f8585002a0024005866f003619dc14e80110e661a7409a85030ddd006e0e6813f005d002e246812b01b10026001848d0aa218fc2f586150df6015403f8017003a17e42cb86290bc216ec2c985ef0b1e0004322861f0c42002433c869d0ca6127c3c782d305ce049c066815a8013000c24685510c7e17ac1e585a10cfe18f42e886450c3e172430a851d098a0624004866f002219dc005829700ae089401d8375027a0104282879f0af5002e159800b0536089409e83bf0152004c03e400b898a17cc246851d01a600a446185050f86129c3c682d505fe0efc2b980e700161eac04e844b01ad004614e80a700f2230c00840158402005433b83f10033211c3334017800613c4219875e802b080433b829d0aa2191430f8585091a))) (q (q (ReplayFast.packedGroup 3 0xee41dd81270c9a1c4a00ec0ab02cd005602c80e30065001e003869e801f003c003c005030e0014003868511aa0192003c007000a092c03281870cce15ac0fe80050d0a060c04681090fb60eac201818b0916054c4684007800a0194125801d030e1a14003801f0ccd001e06d854f0c7e18f430086990d261a2c347848d0002063400a867f000e19e200fc4bb00b5007600281d7000a061c34282370089006e01c863e802f01640a581470066067405b80b880271f6400940038006022200ac00300e9004e00185948023000c2a6400b80061662004c0030ac9001e00980a906d90016002800f0006001c00285510c7e) (ReplayFast.packedGroup 2 0xc32a80090416084c009400b801e001c002868501f6000434783b70cfe032c24684e900160322000c00f000a1a140008065053a08dc0528011002e2312008c0a504720052000c0050496092400386850442003c33f80cb0cce000430e863f0a9e0074347848d09d220bc32a86570c2e00440258705079a)) (q (ReplayFast.packedGroup 1 0xc342868f00560194345885700362012003c003046e1a14000800f018e0352001c00d00031a6400380050d0a092c000800b00321a3c1db848d09d2) (ReplayFast.packedGroup 0 0x1030e0012000c001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2303510 : (runProg 6 (evenMask 217) (s2303510,get4 s2303510 0) p2303510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h52 h58 h59 h63 h64 h122 h127
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u106 := (R (R (R Z4122 u42 42) u63 63) u127 127)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u26 := (R (R (R Z4062 u63 63) u90 90) u127 127)
  have u50 := (R (R (R Z4152 u63 63) u114 114) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have good : Claims4 f s2303510 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u26 Z1220 26) 57),(R u106 Z2260 106),Z3716⟩,⟨Z550,(R u26 Z1492 26),Z2482,Z4090⟩,⟨Z775,Z1774,Z2818,Z775⟩,⟨Z1019,(R u7 Z1978 7),Z3331,Z1019⟩⟩,⟨⟨(R u70 Z278 70),Z1322,(R (R Z2323 u105 105) u125 125),Z3803⟩,⟨(R Z602 u5 5),Z1563,(R (R (R u50 Z2565 50) u52 52) u58 58),(R Z602 u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z1828,(R (R Z2881 u52 52) u64 64),(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1063 6),Z2028,Z3415,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z383 1),(R u60 Z1385 60),(R u106 Z2362 106),Z3860⟩,⟨(R u70 Z661 70),Z1632,(R (R Z2697 u114 114) u124 124),(R u70 Z661 70)⟩,⟨(R Z919 u3 3),Z1884,(R u57 Z2923 57),(R Z919 u3 3)⟩,⟨(R u7 Z1116 7),(R u122 (R u106 Z2159 106) 122),Z3547,(R u7 Z1116 7)⟩⟩,⟨⟨Z481,Z1453,Z2421,Z4020⟩,⟨(R u7 Z703 7),Z1693,(R u50 Z2754 50),(R u7 Z703 7)⟩,⟨(R Z973 u52 52),(R u70 Z1935 70),(R u62 Z3178 62),(R Z973 u52 52)⟩,⟨Z1163,Z2223,Z3611,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1229 57),(R Z2274 u124 124),Z3756⟩,⟨Z556,(R u62 (R u26 Z1500 26) 62),Z2486,Z4103⟩,⟨Z784,Z1780,Z2833,Z784⟩,⟨(R Z1028 u5 5),(R u71 Z1993 71),Z3341,(R Z1028 u5 5)⟩⟩,⟨⟨(R u7 Z296 7),(R Z1346 u59 59),(R (R Z2328 u105 105) u125 125),Z3824⟩,⟨Z616,Z1572,(R (R Z2616 u52 52) u59 59),Z616⟩,⟨(R u50 Z858 50),Z1839,Z2896,(R u50 Z858 50)⟩,⟨(R u6 Z1077 6),Z2043,Z3446,(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u60 (R u26 Z1390 26) 60),Z2383,Z3864⟩,⟨(R u70 Z673 70),Z1638,Z2722,(R u70 Z673 70)⟩,⟨Z928,Z1892,(R u57 Z2927 57),Z928⟩,⟨(R u7 Z1127 7),(R u106 (R Z2165 u105 105) 106),Z3564,(R u7 Z1127 7)⟩⟩,⟨⟨Z501,Z1468,Z2444,Z4033⟩,⟨(R u71 Z720 71),(R u106 Z1721 106),(R u62 (R u50 Z2764 50) 62),(R u71 Z720 71)⟩,⟨Z982,(R u70 Z1944 70),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z982⟩,⟨(R Z1184 u8 8),(R u60 Z2231 60),Z3619,(R Z1184 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u26 Z1277 26),Z2294,Z3763⟩,⟨Z577,(R (R Z1530 u90 90) u126 126),(R u57 (R u50 Z2496 50) 57),(R (R Z4139 u63 63) u127 127)⟩,⟨(R u1 Z795 1),(R Z1794 u67 67),Z2839,(R u1 Z795 1)⟩,⟨Z1039,(R u71 Z2000 71),Z3373,Z1039⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1372 u89 89) u123 123),(R u62 Z2339 62),Z3830⟩,⟨Z625,(R Z1585 u127 127),(R (R Z2644 u113 113) u123 123),Z625⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1849,Z2902,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1093 70),Z2054,Z3501,(R u70 Z1093 70)⟩⟩,⟨⟨(R u26 Z433 26),Z1406,Z2395,Z3874⟩,⟨Z682,(R u1 Z1647 1),Z2736,Z682⟩,⟨Z935,(R Z1902 u69 69),(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64),Z935⟩,⟨(R u71 Z1144 71),(R Z2193 u59 59),Z3572,(R u71 Z1144 71)⟩⟩,⟨⟨Z507,(R (R Z1479 u89 89) u125 125),(R Z2458 u64 64),Z4063⟩,⟨(R u71 Z727 71),Z1748,(R u62 (R u50 Z2770 50) 62),(R u71 Z727 71)⟩,⟨Z998,(R u70 Z1951 70),(R (R (R Z3313 u124 124) u126 126) u127 127),Z998⟩,⟨Z1194,(R u60 Z2242 60),Z3641,Z1194⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R u26 Z1292 26) u58 58),Z2304,Z3780⟩,⟨Z590,Z1535,(R u57 Z2503 57),(R (R Z4157 u63 63) u127 127)⟩,⟨Z814,Z1803,(R Z2857 u127 127),Z814⟩,⟨Z1048,Z2017,Z3380,Z1048⟩⟩,⟨⟨(R u1 Z373 1),(R u26 Z1376 26),(R u106 Z2356 106),Z3839⟩,⟨(R u6 Z647 6),(R Z1613 u64 64),Z2683,(R u6 Z647 6)⟩,⟨Z905,Z1863,Z2908,Z905⟩,⟨(R u70 Z1102 70),(R u57 Z2078 57),Z3521,(R u70 Z1102 70)⟩⟩,⟨⟨(R u106 Z454 106),Z1428,Z2412,Z3879⟩,⟨(R u7 Z695 7),(R u65 Z1670 65),(R Z2750 u125 125),(R u7 Z695 7)⟩,⟨(R Z945 u67 67),(R u6 Z1920 6),(R u62 (R u57 Z3110 57) 62),(R Z945 u67 67)⟩,⟨(R u71 Z1153 71),(R (R Z2217 u105 105) u123 123),Z3591,(R u71 Z1153 71)⟩⟩,⟨⟨Z519,(R u62 Z1485 62),Z2471,Z4081⟩,⟨Z758,Z1758,(R (R Z2805 u114 114) u126 126),Z758⟩,⟨Z1002,(R u7 Z1967 7),Z3320,Z1002⟩,⟨Z1202,(R u106 Z2253 106),Z3670,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u26 Z1223 26) 57),(R u106 Z2262 106),Z3735⟩,⟨Z551,(R u62 (R u26 Z1494 26) 62),Z2483,Z4092⟩,⟨Z777,Z1775,Z2819,Z777⟩,⟨Z1022,Z1979,Z3333,Z1022⟩⟩,⟨⟨(R u70 Z279 70),Z1339,(R Z2324 u105 105),Z3806⟩,⟨Z609,Z1565,(R (R (R u50 Z2567 50) u52 52) u58 58),Z609⟩,⟨Z845,Z1833,(R (R Z2885 u52 52) u64 64),Z845⟩,⟨(R u6 Z1069 6),(R Z2034 u8 8),Z3417,(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z386 1),(R u26 Z1386 26),(R u106 Z2366 106),Z3861⟩,⟨(R u70 Z664 70),Z1634,(R (R Z2699 u114 114) u124 124),(R u70 Z664 70)⟩,⟨(R Z921 u3 3),Z1886,(R u57 Z2924 57),(R Z921 u3 3)⟩,⟨(R u7 Z1118 7),(R u122 (R u106 Z2160 106) 122),Z3550,(R u7 Z1118 7)⟩⟩,⟨⟨Z484,Z1456,(R Z2433 u127 127),Z4022⟩,⟨(R u7 Z706 7),(R u50 Z1696 50),(R u62 (R u50 Z2758 50) 62),(R u7 Z706 7)⟩,⟨(R Z975 u52 52),(R u70 Z1938 70),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z975 u52 52)⟩,⟨Z1172,Z2228,Z3613,Z1172⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u26 Z1270 26),Z2276,Z3757⟩,⟨Z574,Z1509,Z2487,(R (R Z4112 u63 63) u127 127)⟩,⟨(R Z786 u72 72),Z1783,Z2835,(R Z786 u72 72)⟩,⟨Z1034,(R u71 Z1994 71),Z3352,Z1034⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1353,Z2329,Z3826⟩,⟨Z618,(R Z1582 u127 127),(R (R Z2618 u52 52) u59 59),Z618⟩,⟨(R u50 (R u26 Z860 26) 50),Z1841,Z2899,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u70 Z1086 70),Z2045,Z3472,(R u70 Z1086 70)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u60 (R u26 Z1391 26) 60),Z2387,Z3866⟩,⟨(R u70 Z674 70),Z1639,Z2725,(R u70 Z674 70)⟩,⟨Z929,Z1895,(R u57 Z2928 57),Z929⟩,⟨(R u7 Z1129 7),Z2170,Z3566,(R u7 Z1129 7)⟩⟩,⟨⟨Z503,(R (R Z1476 u89 89) u125 125),Z2446,Z4034⟩,⟨(R u71 Z721 71),(R u106 Z1730 106),(R u50 Z2765 50),(R u71 Z721 71)⟩,⟨Z983,(R u70 Z1947 70),Z3310,Z983⟩,⟨(R Z1186 u8 8),Z2232,Z3620,(R Z1186 u8 8)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u26 Z1280 26),Z2297,Z3775⟩,⟨Z578,(R Z1531 u126 126),(R u57 (R u50 Z2497 50) 57),(R (R Z4146 u63 63) u127 127)⟩,⟨(R u1 Z798 1),(R Z1795 u67 67),Z2844,(R u1 Z798 1)⟩,⟨Z1041,(R u71 Z2002 71),Z3375,Z1041⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1373 u123 123),(R u62 Z2343 62),Z3833⟩,⟨(R Z627 u69 69),Z1587,(R (R Z2646 u113 113) u123 123),(R Z627 u69 69)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1850,Z2905,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u70 Z1095 70),(R Z2059 u72 72),Z3505,(R u70 Z1095 70)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1407,(R Z2406 u63 63),Z3875⟩,⟨Z686,(R u1 Z1649 1),Z2742,Z686⟩,⟨Z937,Z1905,(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),Z937⟩,⟨(R u71 Z1148 71),(R Z2194 u59 59),Z3574,(R u71 Z1148 71)⟩⟩,⟨⟨Z510,(R (R Z1480 u89 89) u125 125),(R Z2460 u64 64),Z4064⟩,⟨(R u71 Z729 71),Z1749,(R u62 (R u50 Z2771 50) 62),(R u71 Z729 71)⟩,⟨Z999,Z1952,Z3317,Z999⟩,⟨Z1196,(R u60 Z2243 60),Z3645,Z1196⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R u26 Z1293 26) u58 58),Z2306,Z3784⟩,⟨Z596,(R Z1558 u63 63),(R u50 Z2548 50),Z4158⟩,⟨(R u65 Z821 65),Z1812,(R Z2858 u127 127),(R u65 Z821 65)⟩,⟨(R Z1051 u69 69),Z2019,Z3382,(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z377 1),(R u26 Z1378 26),Z2357,Z3854⟩,⟨(R u6 Z650 6),Z1620,Z2692,(R u6 Z650 6)⟩,⟨Z907,(R Z1874 u5 5),Z2909,Z907⟩,⟨(R u70 Z1103 70),(R u57 Z2080 57),Z3524,(R u70 Z1103 70)⟩⟩,⟨⟨(R u106 Z460 106),Z1434,Z2413,Z3881⟩,⟨(R u7 Z697 7),(R u65 Z1673 65),(R (R Z2751 u113 113) u125 125),(R u7 Z697 7)⟩,⟨(R Z950 u67 67),(R u6 Z1921 6),(R u62 (R u57 Z3111 57) 62),(R Z950 u67 67)⟩,⟨(R u71 Z1155 71),(R (R Z2219 u105 105) u123 123),Z3593,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z521 u67 67),(R u26 Z1487 26),Z2475,Z4084⟩,⟨(R Z760 u8 8),Z1760,Z2806,(R Z760 u8 8)⟩,⟨Z1003,(R u7 Z1968 7),Z3321,Z1003⟩,⟨Z1204,Z2254,Z3682,Z1204⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 (R u26 Z1225 26) 57),(R u106 Z2264 106),Z3746⟩,⟨Z552,(R u62 Z1497 62),Z2484,Z4096⟩,⟨Z778,Z1777,(R Z2830 u63 63),Z778⟩,⟨(R Z1025 u5 5),(R u71 Z1988 71),Z3335,(R Z1025 u5 5)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1344 u59 59),(R (R Z2325 u105 105) u125 125),Z3818⟩,⟨Z610,Z1566,Z2594,Z610⟩,⟨(R u26 Z847 26),Z1835,Z2890,(R u26 Z847 26)⟩,⟨(R u6 Z1074 6),(R Z2035 u8 8),Z3437,(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z396 65),(R u26 Z1387 26),(R u106 Z2368 106),Z3862⟩,⟨(R u70 Z667 70),Z1635,Z2700,(R u70 Z667 70)⟩,⟨Z925,Z1889,(R u57 Z2925 57),Z925⟩,⟨(R u7 Z1120 7),(R u122 (R u106 Z2162 106) 122),Z3551,(R u7 Z1120 7)⟩⟩,⟨⟨Z490,Z1457,Z2435,Z4024⟩,⟨(R u71 Z714 71),(R u50 Z1705 50),(R u50 Z2760 50),(R u71 Z714 71)⟩,⟨(R Z977 u52 52),(R u70 Z1940 70),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z977 u52 52)⟩,⟨Z1178,(R u60 Z2229 60),Z3615,Z1178⟩⟩⟩,⟨⟨⟨Z161,(R u26 Z1271 26),Z2283,Z3760⟩,⟨Z575,Z1510,(R u57 (R u50 Z2490 50) 57),Z4124⟩,⟨(R Z787 u72 72),Z1786,Z2836,(R Z787 u72 72)⟩,⟨Z1035,(R u71 Z1997 71),Z3353,Z1035⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1370 u89 89) u123 123),(R u62 Z2332 62),Z3828⟩,⟨Z619,(R Z1583 u127 127),(R (R Z2641 u113 113) u123 123),Z619⟩,⟨(R u50 (R u26 Z863 26) 50),Z1846,Z2900,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u70 Z1089 70),Z2049,Z3477,(R u70 Z1089 70)⟩⟩,⟨⟨Z421,(R u60 Z1393 60),Z2389,Z3868⟩,⟨(R u70 Z676 70),Z1640,Z2729,(R u70 Z676 70)⟩,⟨Z931,(R Z1900 u69 69),(R (R (R u57 Z2929 57) u58 58) u59 59),Z931⟩,⟨(R u7 Z1130 7),Z2172,Z3568,(R u7 Z1130 7)⟩⟩,⟨⟨Z504,(R (R Z1477 u89 89) u125 125),Z2450,Z4043⟩,⟨(R u71 Z723 71),(R (R Z1742 u66 66) u114 114),(R u50 Z2766 50),(R u71 Z723 71)⟩,⟨Z986,(R u70 Z1949 70),(R (R (R Z3311 u124 124) u126 126) u127 127),Z986⟩,⟨(R Z1187 u8 8),(R u60 Z2233 60),Z3621,(R Z1187 u8 8)⟩⟩⟩,⟨⟨⟨Z187,(R u26 Z1286 26),Z2299,Z3776⟩,⟨Z579,(R (R Z1533 u90 90) u126 126),(R u57 Z2499 57),Z4153⟩,⟨(R u1 Z804 1),(R Z1798 u67 67),Z2845,(R u1 Z804 1)⟩,⟨Z1043,(R u71 Z2003 71),Z3376,Z1043⟩⟩,⟨⟨Z368,(R (R Z1374 u89 89) u123 123),(R u62 Z2345 62),Z3835⟩,⟨Z633,(R Z1609 u64 64),Z2679,Z633⟩,⟨Z898,Z1851,Z2906,Z898⟩,⟨(R u70 Z1097 70),(R Z2061 u72 72),Z3512,(R u70 Z1097 70)⟩⟩,⟨⟨Z448,Z1409,Z2409,Z3876⟩,⟨(R u7 Z691 7),(R u1 Z1655 1),(R (R Z2747 u113 113) u125 125),(R u7 Z691 7)⟩,⟨Z939,(R u6 Z1912 6),(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60),Z939⟩,⟨(R u71 Z1150 71),(R Z2195 u59 59),Z3579,(R u71 Z1150 71)⟩⟩,⟨⟨Z513,Z1481,Z2469,Z4072⟩,⟨(R u71 Z730 71),Z1752,Z2782,(R u71 Z730 71)⟩,⟨Z1000,Z1958,Z3318,Z1000⟩,⟨Z1198,(R u106 Z2250 106),Z3656,Z1198⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u26 Z1294 26) u58 58),Z2311,Z3786⟩,⟨Z599,Z1561,(R (R (R u50 Z2562 50) u52 52) u58 58),(R (R Z4161 u63 63) u127 127)⟩,⟨(R u65 Z824 65),(R Z1820 u52 52),Z2859,(R u65 Z824 65)⟩,⟨(R Z1053 u69 69),Z2022,Z3384,(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z379 1),(R u60 (R u26 Z1379 26) 60),Z2359,Z3858⟩,⟨(R u6 Z651 6),Z1623,(R (R Z2694 u114 114) u124 124),(R u6 Z651 6)⟩,⟨Z913,Z1880,Z2910,Z913⟩,⟨Z1105,(R u57 Z2081 57),Z3545,Z1105⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),Z1450,Z2415,Z4017⟩,⟨(R u7 Z700 7),(R u65 Z1679 65),(R (R Z2752 u113 113) u125 125),(R u7 Z700 7)⟩,⟨Z951,(R u6 Z1923 6),(R u62 (R u57 Z3112 57) 62),Z951⟩,⟨(R u71 Z1156 71),(R (R Z2220 u105 105) u123 123),Z3596,(R u71 Z1156 71)⟩⟩,⟨⟨(R Z522 u67 67),(R u62 (R u26 Z1488 26) 62),Z2476,Z4086⟩,⟨Z769,Z1763,Z2807,Z769⟩,⟨Z1004,(R u7 Z1976 7),Z3325,Z1004⟩,⟨Z1207,Z2256,Z3690,Z1207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1226 26) 57),Z2267,Z3752⟩,⟨Z553,(R u62 (R u26 Z1499 26) 62),Z2485,(R (R Z4101 u63 63) u127 127)⟩,⟨Z781,Z1778,(R Z2832 u63 63),Z781⟩,⟨(R Z1027 u5 5),(R u71 Z1991 71),Z3339,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 Z295 7),(R Z1345 u59 59),(R (R Z2327 u105 105) u125 125),Z3823⟩,⟨Z613,Z1571,(R (R Z2615 u52 52) u59 59),Z613⟩,⟨(R u50 (R u26 Z854 26) 50),Z1837,Z2891,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u6 Z1076 6),Z2038,Z3441,(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u60 (R u26 Z1388 26) 60),Z2382,Z3863⟩,⟨(R u70 Z668 70),Z1637,Z2721,(R u70 Z668 70)⟩,⟨Z926,Z1890,(R u57 Z2926 57),Z926⟩,⟨(R u7 Z1124 7),(R u122 (R u106 Z2163 106) 122),Z3563,(R u7 Z1124 7)⟩⟩,⟨⟨Z493,Z1462,Z2437,(R (R Z4031 u63 63) u127 127)⟩,⟨(R u71 Z717 71),(R (R Z1715 u2 2) u42 42),(R u62 Z2761 62),(R u71 Z717 71)⟩,⟨Z979,(R u70 Z1941 70),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z979⟩,⟨Z1181,Z2230,Z3616,Z1181⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u26 Z1274 26),Z2289,Z3762⟩,⟨Z576,(R (R Z1529 u90 90) u126 126),(R u57 (R u50 Z2493 50) 57),(R (R Z4131 u63 63) u127 127)⟩,⟨(R Z789 u72 72),Z1789,Z2838,(R Z789 u72 72)⟩,⟨Z1037,(R u71 Z1999 71),Z3372,Z1037⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1371 u89 89) u123 123),(R u62 Z2337 62),Z3829⟩,⟨Z622,(R Z1584 u127 127),(R (R Z2642 u113 113) u123 123),Z622⟩,⟨Z872,Z1847,Z2901,Z872⟩,⟨(R u70 Z1091 70),Z2051,Z3500,(R u70 Z1091 70)⟩⟩,⟨⟨(R u26 Z424 26),(R u60 Z1394 60),Z2393,Z3873⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),Z2730,(R u70 Z679 70)⟩,⟨Z933,(R Z1901 u69 69),(R (R u60 (R (R (R Z3073 u52 52) u58 58) u59 59) 60) u64 64),Z933⟩,⟨(R u71 Z1139 71),(R Z2191 u59 59),Z3570,(R u71 Z1139 71)⟩⟩,⟨⟨Z506,(R Z1478 u125 125),(R Z2456 u64 64),(R (R Z4047 u63 63) u127 127)⟩,⟨(R u71 Z726 71),Z1746,(R u62 Z2768 62),(R u71 Z726 71)⟩,⟨Z992,(R u70 Z1950 70),(R (R (R Z3312 u124 124) u126 126) u127 127),Z992⟩,⟨Z1190,(R u60 Z2240 60),Z3635,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R u26 Z1291 26) u58 58),Z2301,Z3778⟩,⟨Z580,Z1534,(R u57 Z2502 57),Z4154⟩,⟨(R u1 Z806 1),Z1799,(R Z2856 u127 127),(R u1 Z806 1)⟩,⟨Z1045,(R u71 Z2004 71),Z3378,Z1045⟩⟩,⟨⟨(R u1 Z370 1),Z1375,(R Z2351 u42 42),Z3837⟩,⟨(R u6 Z642 6),(R Z1610 u64 64),Z2680,(R u6 Z642 6)⟩,⟨Z902,Z1852,Z2907,Z902⟩,⟨(R u70 Z1100 70),(R u57 Z2076 57),Z3517,(R u70 Z1100 70)⟩⟩,⟨⟨(R u106 Z451 106),Z1418,Z2410,Z3877⟩,⟨(R u7 Z694 7),Z1661,(R (R Z2748 u113 113) u125 125),(R u7 Z694 7)⟩,⟨Z942,(R u6 Z1918 6),(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),Z942⟩,⟨(R u71 Z1152 71),Z2214,Z3589,(R u71 Z1152 71)⟩⟩,⟨⟨Z516,(R u26 Z1482 26),Z2470,(R (R Z4076 u63 63) u127 127)⟩,⟨(R u71 Z732 71),Z1754,Z2783,(R u71 Z732 71)⟩,⟨Z1001,(R u7 Z1965 7),Z3319,Z1001⟩,⟨Z1200,(R u106 Z2251 106),Z3661,Z1200⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u26 Z1295 26) u58 58),Z2317,Z3789⟩,⟨(R Z601 u5 5),Z1562,(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4164 u63 63) u127 127)⟩,⟨(R u65 Z830 65),(R Z1824 u52 52),(R (R Z2880 u52 52) u64 64),(R u65 Z830 65)⟩,⟨Z1057,Z2025,Z3385,Z1057⟩⟩,⟨⟨(R u1 Z382 1),(R u60 Z1382 60),(R u106 Z2360 106),Z3859⟩,⟨(R u6 Z653 6),Z1628,(R (R Z2695 u114 114) u124 124),(R u6 Z653 6)⟩,⟨Z916,Z1881,Z2911,Z916⟩,⟨Z1110,(R u57 Z2083 57),Z3546,Z1110⟩⟩,⟨⟨Z474,Z1451,Z2419,Z4019⟩,⟨(R u7 Z701 7),(R (R Z1687 u105 105) u113 113),Z2753,(R u7 Z701 7)⟩,⟨Z952,(R u6 Z1925 6),(R u57 Z3123 57),Z952⟩,⟨Z1158,(R (R Z2222 u105 105) u123 123),Z3606,Z1158⟩⟩,⟨⟨(R Z526 u67 67),(R u62 Z1491 62),Z2480,(R (R Z4089 u63 63) u127 127)⟩,⟨Z771,(R Z1768 u3 3),Z2813,Z771⟩,⟨Z1013,(R u7 Z1977 7),Z3327,Z1013⟩,⟨(R Z1210 u72 72),Z2258,Z3696,(R Z1210 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2303510 ok2303510)
