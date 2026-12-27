import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2434271 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123157785346106) (lf 155655) (lf 155655)) (lf 12819226795) (lf 1540282755446358086) (lf 141303352131776)) (node (node (lf 1712273) (lf 16107044966) (lf 1712273) (lf 1712273)) (lf 106115557187757) (lf 53332690034775) (lf 3522881)) (node (lf 120409073868947) (lf 112713432342723) (lf 843849) (lf 3473791)) (node (lf 11476967587) (lf 15906480325) (lf 110620845065368920025317422) (lf 14227767313))) (node (node (node (lf 1220741) (lf 138551351017536) (lf 1220741) (lf 1220741)) (lf 3959857203) (lf 104576584825608357357961290) (lf 3260685)) (node (lf 46732801155093) (lf 9298023808194401697948) (lf 123710025195679) (lf 3424597)) (node (lf 14832345243) (lf 56630687948871) (lf 131407546245323) (lf 15033171973)) (node (lf 1368103) (lf 13893198023) (lf 1153054011731837136) (lf 1187966))) (node (node (node (lf 630801) (lf 14227914836) (lf 630801) (lf 630801)) (lf 103366241058964) (lf 51133398294557) (lf 3227927)) (node (lf 1237015) (lf 12819325087) (lf 141302345441441) (lf 3490145)) (node (lf 6375858207) (lf 972891882211819656) (lf 68726792429645) (lf 11275395112)) (node (lf 58827831861283) (lf 132506252353743) (lf 8523833451) (lf 98967321215016))) (node (node (node (lf 9961593105864873607174) (lf 128657491050586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104466222637226) (lf 139103053766869) (lf 3244331)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 1876069) (lf 3424627)) (node (lf 88521357631641) (lf 1053955576194228418) (lf 139104396091565) (lf 16107044871)) (node (lf 7315365933) (lf 1744981) (lf 140754468831420) (lf 109963242962996)))) (node (node (node (node (lf 9518817198302440767492) (lf 131953878499386) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 12617996332616565440534) (lf 3219847)) (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 103916399665309) (lf 53332690001999) (lf 3342661)) (node (lf 2214830107) (lf 125907840311491) (lf 827433) (lf 1187845)) (node (lf 55528894275619) (lf 5436465227) (lf 131407344681134) (lf 14630920282))) (node (node (node (lf 319495) (lf 119860189937736) (lf 319495) (lf 319495)) (lf 11289668610479358230546) (lf 122610379350171) (lf 3211535)) (node (lf 86321931657363) (lf 1564735) (lf 122610177917086) (lf 3424599)) (node (lf 12684861589) (lf 113263053914246) (lf 130857723322538) (lf 835589)) (node (lf 11745419427) (lf 16040714439) (lf 1153054011731607728) (lf 105563317338136))) (node (node (node (lf 1286289) (lf 14228111444) (lf 1286289) (lf 1286289)) (lf 532533) (lf 68725987057749) (lf 3195163)) (node (lf 10671562903) (lf 4362592289) (lf 9445746397716005126304) (lf 3457383)) (node (lf 14966595743) (lf 12175256455500821782594) (lf 139104396091627) (lf 12886007872)) (node (lf 129205167038635) (lf 132506252353737) (lf 8255266875) (lf 116559507521576))) (node (node (node (lf 1302663) (lf 125359358771296) (lf 1302663) (lf 1302663)) (lf 104466155389082) (lf 123709890928845) (lf 3391797)) (node (lf 50031738724379) (lf 6644342851) (lf 130307497435301) (lf 3219847)) (node (lf 106113677893785) (lf 7315529805) (lf 9298226494919463764140) (lf 1106046)) (node (lf 15906218155) (lf 1531270608053633044) (lf 69826438225983) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 123709622395033) (lf 3326211)) (node (node (lf 5570224147) (lf 16912466044) (lf 5570224147) (lf 5570224147)) (lf 106115557138605) (lf 69825498701855) (lf 3162443)) (node (lf 4093911069) (lf 125908377215173) (lf 13282160192310947151912) (lf 11275378728)) (node (lf 125906229436579) (lf 7449731147) (lf 13577312605488510795824) (lf 15302008932))) (node (node (node (lf 1368199) (lf 128656283091016) (lf 1368199) (lf 1368199)) (lf 33538661834773) (lf 122060556427418) (lf 3326223)) (node (lf 117108525670547) (lf 69823216705567) (lf 12986944728738600452128) (lf 3391835)) (node (lf 1302559) (lf 5436416071) (lf 1941613) (lf 16107217008)) (node (lf 92919941079177) (lf 62128917192783) (lf 811091) (lf 119856968712216))) (node (node (node (lf 1679517) (lf 835670) (lf 1679517) (lf 1679517)) (lf 532505) (lf 68725718556749) (lf 3211553)) (node (lf 1677910037) (lf 106115691421857) (lf 7181475939) (lf 3342701)) (node (lf 12819095703) (lf 129206509478091) (lf 130307900350669) (lf 14630469639)) (node (lf 837765199746654370) (lf 6107603027) (lf 1711436586065690716) (lf 125355600674856))) (node (node (node (lf 1695903) (lf 138553498501216) (lf 1695903) (lf 1695903)) (lf 68723570860085) (lf 139103322218653) (lf 3391803)) (node (lf 87421711769747) (lf 13624713411) (lf 15369535652) (lf 3441021)) (node (lf 8264866511433774596240) (lf 14027432139) (lf 69826572574823) (lf 11275477032)) (node (lf 12684992677) (lf 121510330671253) (lf 1720444884026638398) (lf 131953475846196)))) (node (node (node (node (lf 172037) (lf 125357211287616) (lf 172037) (lf 172037)) (lf 132504104607917) (lf 123159866572952) (lf 3383707)) (node (lf 10403111059) (lf 139101174472861) (lf 69825364451359) (lf 3211601)) (node (lf 6241624093) (lf 8412670172895966150788) (lf 59930565173291) (lf 12885991488)) (node (lf 125906229502117) (lf 14027448523) (lf 141303419363537) (lf 16107315312))) (node (node (node (lf 7379382255801213173892) (lf 14227783764) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12617949348) (lf 53332555817045) (lf 3277077)) (node (lf 117110136316053) (lf 106115691405471) (lf 141302345490649) (lf 3318163)) (node (lf 2080595991) (lf 972891882211819716) (lf 68726792478765) (lf 1187847)) (node (lf 96768366002312) (lf 101553901283135817486237712) (lf 8523849851) (lf 128653061865496))) (node (node (node (lf 385041) (lf 1032278) (lf 385041) (lf 385041)) (lf 94905178124558541550665770) (lf 123709890977997) (lf 3195173)) (node (lf 119307817394325) (lf 869299194305052832) (lf 6913024067) (lf 3457393)) (node (lf 53330676293663) (lf 129206509461699) (lf 139104396091621) (lf 15301927012)) (node (lf 3020251173) (lf 5839151171) (lf 1711436585126035516) (lf 138549740404776))) (node (node (node (lf 663569) (lf 131956697071716) (lf 663569) (lf 663569)) (lf 68723570810925) (lf 9298167940976811278492) (lf 3162431)) (node (lf 120407060603027) (lf 46734143692867) (lf 7449927751) (lf 3359103)) (node (lf 2885984291) (lf 14027432133) (lf 61030076833839) (lf 12885426193)) (node (lf 7449600047) (lf 118761551593620) (lf 141303419248833) (lf 109963645616186))))) (node (node (node (node (node (lf 286727) (lf 125356808634426) (lf 286727) (lf 286727)) (lf 16040452267) (lf 1540282755446358038) (lf 3162371)) (node (node (lf 1204243) (lf 16912449638) (lf 1204243) (lf 1204243)) (lf 106115557187741) (lf 53332690034767) (lf 3547567)) (node (lf 837756402579759250) (lf 117111478853827) (lf 843817) (lf 3506559)) (node (lf 11476983971) (lf 15906611405) (lf 132507192090831) (lf 14228267092))) (node (node (node (lf 1351813) (lf 12885934144) (lf 1351813) (lf 1351813)) (lf 3557187619) (lf 104576584825608357357961242) (lf 3293453)) (node (lf 46732801187861) (lf 9298023808194401632412) (lf 123160269373646) (lf 3490133)) (node (lf 10805813397) (lf 98530627489893313900199942) (lf 130307900137643) (lf 15033475168)) (node (lf 96218610196643) (lf 14966972619) (lf 1153054011731837104) (lf 92369177608216))) (node (node (node (lf 368669) (lf 128657088397396) (lf 368669) (lf 368669)) (lf 12819161239) (lf 68725718605901) (lf 3277079)) (node (lf 47830836387863) (lf 864796144299262110) (lf 9445746397716005191888) (lf 3514795)) (node (lf 10805829787) (lf 972891882211803272) (lf 68726792429613) (lf 12080021511)) (node (lf 10994736874783114616866) (lf 123709085556937) (lf 8523833435) (lf 102265856147496))) (node (node (node (lf 1302673) (lf 131956025983066) (lf 1302673) (lf 1302673)) (lf 104466222637210) (lf 121510733455517) (lf 3309867)) (node (lf 972865490711134344) (lf 1153027620096835744) (lf 59930162520133) (lf 3252619)) (node (lf 106113677910169) (lf 1679437) (lf 139104127590605) (lf 16107233392)) (node (lf 11879686315) (lf 51132995624981) (lf 140754468700348) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 8781505959783715651750) (lf 123709622493385) (lf 3227907)) (node (node (lf 5570207763) (lf 15704506474) (lf 5570207763) (lf 5570207763)) (lf 139100906021045) (lf 69825498701911) (lf 3162439)) (node (lf 1946378261) (lf 125908377182403) (lf 925769) (lf 1187973)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 1974385) (lf 15033171985))) (node (node (node (lf 581639) (lf 123158724870216) (lf 581639) (lf 581639)) (lf 1482805) (lf 121510733373595) (lf 3244303)) (node (lf 99516071190675) (lf 69823350956091) (lf 1843297) (lf 3473751)) (node (lf 14832345237) (lf 1646665) (lf 1071986469458493610) (lf 1089638)) (node (lf 783718705347707014) (lf 16040845519) (lf 1153054011597390000) (lf 109961363914776))) (node (node (node (lf 1417361) (lf 14630469718) (lf 1417361) (lf 1417361)) (lf 434217) (lf 53332555767837) (lf 3244315)) (node (lf 10671546515) (lf 4362575905) (lf 9445746397715736690848) (lf 3178857)) (node (lf 10671579287) (lf 12175328513094859710530) (lf 132507057873101) (lf 13422362631)) (node (lf 129204361715875) (lf 8265082710607389065360) (lf 8255135803) (lf 11274993704))) (node (node (node (lf 1433735) (lf 15033221216) (lf 1433735) (lf 1433735)) (lf 1548349) (lf 139103322218709) (lf 3424565)) (node (lf 50031738707987) (lf 5570617411) (lf 15839568068) (lf 3375485)) (node (lf 123705863938201) (lf 6241755205) (lf 9298240007367613317292) (lf 10200743953)) (node (lf 11879686309) (lf 121510599237829) (lf 1720444884832075870) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 12885606464) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 123159866671304) (lf 3350935)) (node (lf 5570256915) (lf 106115557138589) (lf 52232909938767) (lf 3244363)) (node (lf 6241394717) (lf 125908377247941) (lf 1925227) (lf 12080021509)) (node (lf 99517413531813) (lf 6375989319) (lf 141303419363565) (lf 835601))) (node (node (node (lf 1630343) (lf 131954818023496) (lf 1630343) (lf 1630343)) (lf 4094074901) (lf 120960977551514) (lf 3178773)) (node (lf 117110136283283) (lf 11732417495893935505438) (lf 1585320401457250336) (lf 3440987)) (node (lf 2214846487) (lf 5436416069) (lf 68727060930667) (lf 16912449541)) (node (lf 792726454291169416) (lf 53331750395977) (lf 811059) (lf 123155503644696))) (node (node (node (lf 1679533) (lf 15704342614) (lf 1679533) (lf 1679533)) (lf 335897) (lf 68725718556701) (lf 3277089)) (node (lf 2214797335) (lf 106115557105825) (lf 6778806339) (lf 3162479)) (node (lf 14966579351) (lf 120410282221763) (lf 130307900350637) (lf 15033171975)) (node (lf 1053937981860438178) (lf 5704933443) (lf 1711436586065690684) (lf 11275124776))) (node (node (node (lf 1695919) (lf 15033417824) (lf 1695919) (lf 1695919)) (lf 68723570860077) (lf 139103053717709) (lf 3440955)) (node (lf 102815008792731) (lf 13624729795) (lf 129757741613220) (lf 3473789)) (node (lf 8265006124671624773776) (lf 13758980293) (lf 69826572574799) (lf 12080021521)) (node (lf 15906218149) (lf 120960776315076) (lf 141304224686305) (lf 138550545711156)))) (node (node (node (node (lf 303109) (lf 12885737536) (lf 303109) (lf 303109)) (lf 132504104607913) (lf 1794139) (lf 3178765)) (node (lf 84672462880915) (lf 139100905971885) (lf 69825364418639) (lf 3342673)) (node (lf 10805813403) (lf 1630279) (lf 109412288176133265261609034) (lf 14227767301)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 141303419347153) (lf 16912449553))) (node (node (node (lf 7379454313395251101828) (lf 119860995244116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12617949332) (lf 68725987057755) (lf 3326229)) (node (lf 117110136348821) (lf 12953575599) (lf 123710025179297) (lf 3375457)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 68727060930661) (lf 1187975)) (node (lf 96768365985928) (lf 114912858317001) (lf 8389615723) (lf 131951596797976))) (node (node (node (lf 647185) (lf 123159932829786) (lf 647185) (lf 647185)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3227941)) (node (lf 119307280490633) (lf 1153027620231151792) (lf 6913024035) (lf 3482023)) (node (lf 53330676293661) (lf 129207314800843) (lf 132507057823949) (lf 835591)) (node (lf 7315234859) (lf 5839151123) (lf 141304224653533) (lf 11275321384))) (node (node (node (lf 1187977) (lf 138553766936676) (lf 1187977) (lf 1187977)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3277119)) (node (lf 120409073885339) (lf 55531042054213) (lf 13208364209366475784230) (lf 3383707)) (node (lf 6644080675) (lf 14832771277) (lf 69826438324303) (lf 12886089792)) (node (lf 11879702699) (lf 120960574849172) (lf 141304157569248) (lf 116560715481146))))) (node (node (node (node (node (lf 286739) (lf 12483084346) (lf 286739) (lf 286739)) (lf 12819226791) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 1543675923) (lf 1032294) (lf 1543675923) (lf 1543675923)) (lf 139101174472891) (lf 69825498701915) (lf 3178821)) (node (lf 981886983952629915) (lf 125907571876035) (lf 925797) (lf 3539327)) (node (lf 93469629776035) (lf 8707854109071898132676) (lf 132507192090799) (lf 704529))) (node (node (node (lf 1613957) (lf 116561655005256) (lf 1613957) (lf 1613957)) (lf 3557187603) (lf 104576584816600607743361050) (lf 3326221)) (node (lf 83417800140907063963435012) (lf 9298010295745849426076) (lf 123160269373598) (lf 3359063)) (node (lf 12684894365) (lf 98531217785703672605851654) (lf 131407411765419) (lf 15301640197)) (node (lf 11342766243) (lf 16040714443) (lf 1085498367919390896) (lf 98966247473176))) (node (node (node (lf 630813) (lf 131955623329876) (lf 630813) (lf 630813)) (lf 1368215) (lf 68725718605853) (lf 3293463)) (node (lf 10256524826167014998022) (lf 1581121) (lf 8302034753247350751392) (lf 3408231)) (node (lf 10805829783) (lf 1663051) (lf 110016382146554406048989228) (lf 12080701492)) (node (lf 102816082665643) (lf 132505178579145) (lf 8523833403) (lf 105564391079976))) (node (node (node (lf 1433745) (lf 138553095848026) (lf 1433745) (lf 1433745)) (lf 855787295844155546) (lf 139103053766861) (lf 3277107)) (node (lf 972865490711117960) (lf 4765294659) (lf 59930162520101) (lf 3449251)) (node (lf 123705863954585) (lf 7315497035) (lf 139104127590573) (lf 16912449543)) (node (lf 11611234469) (lf 1531274456545771588) (lf 139104060407996) (lf 12080300084)))) (node (node (node (node (lf 1335431) (lf 12483280954) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 123709622493337) (lf 3260675)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 139100906021037) (lf 53332690001951) (lf 3227975)) (node (lf 6241361947) (lf 117111747322053) (lf 925737) (lf 10200743941)) (node (lf 99517145063587) (lf 6376005711) (lf 7584211053) (lf 15033573472))) (node (node (node (lf 1122439) (lf 125357748158536) (lf 1122439) (lf 1122439)) (lf 4094074931) (lf 122060556427466) (lf 3260687)) (node (lf 117108257235091) (lf 69823350956063) (lf 1585320401457348688) (lf 3490135)) (node (lf 14832607389) (lf 44535120453701) (lf 129758144315562) (lf 15704342533)) (node (lf 1384489) (lf 8781650092566125297862) (lf 1007715) (lf 116558433779736))) (node (node (node (lf 1679505) (lf 15033172054) (lf 1679505) (lf 1679505)) (lf 434201) (lf 68725987057741) (lf 3277083)) (node (lf 711652314142883974) (lf 11806208975238779502624) (lf 9445746396616225063072) (lf 3391851)) (node (lf 12819095707) (lf 113813212455107) (lf 132507057873069) (lf 14227767303)) (node (lf 129205167055019) (lf 8855446076609906966672) (lf 2072701) (lf 119858042454056))) (node (node (node (lf 1695879) (lf 128657893703776) (lf 1695879) (lf 1695879)) (lf 68723839311931) (lf 123709890928797) (lf 3522869)) (node (lf 10404224882845128286226) (lf 6644359235) (lf 15839568036) (lf 3391869)) (node (lf 123708011454621) (lf 7315497029) (lf 1957999) (lf 10201735192)) (node (lf 12685025453) (lf 121510599237781) (lf 1720444884832075838) (lf 12080431156)))) (node (node (node (node (lf 1597603) (lf 119859653066816) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 123159866671256) (lf 3514795)) (node (lf 10134659219) (lf 139101174472885) (lf 69825364451415) (lf 3260747)) (node (lf 4093878293) (lf 7822338331541218279556) (lf 61030211084387) (lf 12080685108)) (node (lf 125905692598437) (lf 7449731143) (lf 132507192107217) (lf 1187942))) (node (node (node (lf 110512261243017) (lf 138551887888456) (lf 110512261243017) (lf 110512261243017)) (lf 11363464594523139899412) (lf 122060489179290) (lf 3195157)) (node (lf 99516339658901) (lf 12953575611) (lf 1585320401323032608) (lf 3490139)) (node (lf 4228128799) (lf 119310502125765) (lf 68726792478821) (lf 1089662)) (node (lf 96768366002340) (lf 62128917192777) (lf 679987) (lf 125354526933016))) (node (node (node (lf 918828892453732484) (lf 16107044950) (lf 918828892453732484) (lf 918828892453732484)) (lf 1531963) (lf 105180088500219139439820828) (lf 3293473)) (node (lf 88520954929301) (lf 141300197728433) (lf 6778806307) (lf 3285391)) (node (lf 14966841503) (lf 129206375243971) (lf 139104127639757) (lf 15033491552)) (node (lf 1417261) (lf 5704933395) (lf 1711436586065559612) (lf 128654135607336))) (node (node (node (lf 927837191354318982) (lf 15301656676) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723570860061) (lf 139103053717661) (lf 3522875)) (node (lf 120407194837147) (lf 111063963566275) (lf 7449927779) (lf 3506557)) (node (lf 8265006124671490523280) (lf 14832738507) (lf 69826572574767) (lf 12080783412)) (node (lf 15906349229) (lf 990910679573102740) (lf 141304224686273) (lf 12080627764)))) (node (node (node (node (lf 565253) (lf 128655746220096) (lf 565253) (lf 565253)) (lf 8855234388183685070992) (lf 52233044189211) (lf 3195149)) (node (lf 1220629) (lf 139100905971869) (lf 69825364418591) (lf 3375445)) (node (lf 10537361557) (lf 56630687899719) (lf 109412288176133265261609002) (lf 14228168788)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 141303419347121) (lf 16912621692))) (node (node (node (lf 237585) (lf 123159530176596) (lf 237585) (lf 237585)) (lf 12148048020) (lf 51133398294605) (lf 3162391)) (node (lf 7822122132367603810436) (lf 12953575583) (lf 123710025113761) (lf 3408225)) (node (lf 6375596059) (lf 936859236700815496) (lf 68727060930637) (lf 10200743943)) (node (lf 1400875) (lf 123709085573321) (lf 8389615707) (lf 138548666662936))) (node (node (node (lf 253959) (lf 125358956118106) (lf 253959) (lf 253959)) (lf 94905178115550791936065562) (lf 123709890977949) (lf 3309861)) (node (lf 720660063086346376) (lf 1153027620231151776) (lf 7181459523) (lf 3359091)) (node (lf 53330676293657) (lf 129207314768067) (lf 132507057823917) (lf 1106022)) (node (lf 3288703013) (lf 6107586627) (lf 141304224522429) (lf 102266661453876))) (node (node (node (lf 1319057) (lf 15301853284) (lf 1319057) (lf 1319057)) (lf 95507501207548606221221916) (lf 9298167940976408625308) (lf 3309887)) (node (lf 102815008776339) (lf 55531042086981) (lf 843877) (lf 3408255)) (node (lf 6644129827) (lf 15906513101) (lf 69826438291535) (lf 13422362641)) (node (lf 12819243183) (lf 990910679573102740) (lf 141304157569216) (lf 12482953274))))) (node (node (node (node (node (lf 548883) (lf 128655343566906) (lf 548883) (lf 548883)) (lf 16040452263) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 1812111379) (lf 131957099724906) (lf 1812111379) (lf 1812111379)) (lf 103916399665325) (lf 53332690034719) (lf 3195205)) (node (lf 1286173) (lf 117111747289283) (lf 827465) (lf 139269)) (node (lf 1351717) (lf 1695823) (lf 131957436039342) (lf 1187926))) (node (node (node (lf 188423) (lf 13422477384) (lf 188423) (lf 188423)) (lf 3959840803) (lf 122610379350219) (lf 3162383)) (node (lf 83418980732527781374738436) (lf 9298023808193998979228) (lf 123160269275294) (lf 3408215)) (node (lf 14832378013) (lf 113812943986883) (lf 130857723322570) (lf 15301910628)) (node (lf 11745435815) (lf 14966972615) (lf 9445818464107209818288) (lf 102264782405656))) (node (node (node (lf 9887797121271134814212) (lf 138552693194836) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12752044182) (lf 53332555767885) (lf 3162395)) (node (lf 10268893331) (lf 4362592317) (lf 9445746397716005191840) (lf 3424615)) (node (lf 12819112095) (lf 58829979639883) (lf 132507057873125) (lf 12885426183)) (node (lf 102815948431523) (lf 132506252353741) (lf 8255266907) (lf 109962437656616))) (node (node (node (lf 1695889) (lf 14630764634) (lf 1695889) (lf 1695889)) (lf 103366643761306) (lf 139103053766813) (lf 3375413)) (node (lf 1269787) (lf 5033730115) (lf 7315693605) (lf 3187075)) (node (lf 123708011454623) (lf 5436448837) (lf 9298240007368015970476) (lf 1032199)) (node (lf 12684992683) (lf 1531274456545771540) (lf 1153060608667254972) (lf 119858847760436)))) (node (node (node (node (lf 1597575) (lf 109964048269376) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 119311307448473) (lf 3293443)) (node (node (lf 3422740499) (lf 16107159664) (lf 3422740499) (lf 3422740499)) (lf 139100906021021) (lf 69825498701903) (lf 3342663)) (node (lf 2214830101) (lf 125907840344261) (lf 598057) (lf 11274616837)) (node (lf 125905424130211) (lf 7449747535) (lf 7584211025) (lf 15301640209))) (node (node (node (lf 1237127) (lf 13422608456) (lf 1237127) (lf 1237127)) (lf 3557187605) (lf 999920078253801626) (lf 3293455)) (node (lf 99516339626131) (lf 69823216705583) (lf 1585320401457348640) (lf 3359067)) (node (lf 8117414157133615939732) (lf 4899528773) (lf 130857655943338) (lf 16107044869)) (node (lf 97318121824421) (lf 1712209) (lf 1007667) (lf 10201251864))) (node (node (node (lf 1417373) (lf 15301640278) (lf 1417373) (lf 1417373)) (lf 532521) (lf 68725987057693) (lf 3178785)) (node (lf 1253401) (lf 106115691421873) (lf 6913040483) (lf 3457387)) (node (lf 14966579355) (lf 120410416455883) (lf 139104127639781) (lf 704519)) (node (lf 129205167022243) (lf 5839167571) (lf 68726792364093) (lf 123156577386536))) (node (node (node (lf 1433759) (lf 131956428636256) (lf 1433759) (lf 1433759)) (lf 33539064504349) (lf 139103322218701) (lf 3359035)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 129757741613220) (lf 3416479)) (node (lf 123708011454617) (lf 7315628109) (lf 69826572574827) (lf 11274616849)) (node (lf 15906250925) (lf 119311307415701) (lf 1720444884831944766) (lf 128654940913716)))) (node (node (node (node (lf 873787397950718084) (lf 123158187999296) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030833321) (lf 119311240331416) (lf 3547567)) (node (lf 10403094675) (lf 139101174472877) (lf 69825364451407) (lf 3178833)) (node (lf 6241361941) (lf 8412634141899923931268) (lf 59930565173323) (lf 12482723845)) (node (lf 125906229469349) (lf 7449862223) (lf 132507192107185) (lf 16107044881))) (node (node (node (lf 6198790635083801870468) (lf 13422805064) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915996881045) (lf 1810525) (lf 3227925)) (node (lf 117108525703317) (lf 106115691405487) (lf 123710025212121) (lf 3277149)) (node (lf 6375612447) (lf 119310502125705) (lf 68726792478797) (lf 139271)) (node (lf 92919873962120) (lf 101553310987325458780586000) (lf 1666398938913718322) (lf 10201382936))) (node (node (node (lf 253969) (lf 16912449622) (lf 253969) (lf 253969)) (lf 34638576115739) (lf 123709890978005) (lf 3326241)) (node (lf 119307280507029) (lf 141300197728417) (lf 7181492323) (lf 3342703)) (node (lf 1318945) (lf 129207314784459) (lf 139104127639725) (lf 15301640199)) (node (lf 3288703019) (lf 6107619411) (lf 14020088513050138345532) (lf 131952670539816))) (node (node (node (lf 270353) (lf 128658162139236) (lf 270353) (lf 270353)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3277117)) (node (lf 102814874558611) (lf 1613893) (lf 6913024071) (lf 3539325)) (node (lf 1335331) (lf 15906480331) (lf 69826438324327) (lf 12483436602)) (node (lf 4228243499) (lf 120960776315028) (lf 141304224555201) (lf 105565599039546)))) (node (node (node (node (lf 1122437) (lf 131954281152576) (lf 1122437) (lf 1122437)) (lf 8855301943827497320592) (lf 51133398278171) (lf 3244301)) (node (lf 46732801122323) (lf 9298023808194401697964) (lf 123710025195727) (lf 3391829)) (node (lf 12684861595) (lf 56630687883331) (lf 109412288176132714901618730) (lf 704517)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 132507057660081) (lf 1032209))) (node (node (node (lf 368657) (lf 125358553464916) (lf 368657) (lf 368657)) (lf 103366241058964) (lf 68725718605909) (lf 3211543)) (node (lf 7822230220957683957892) (lf 12819325103) (lf 141302345474265) (lf 3440993)) (node (lf 4228112407) (lf 972888033719779464) (lf 68727060930605) (lf 11274616839)) (node (lf 58827831894059) (lf 132505178595529) (lf 8389615675) (lf 10201579544))) (node (node (node (lf 385055) (lf 14630568026) (lf 385055) (lf 385055)) (lf 103916399583387) (lf 121510733455565) (lf 3195179)) (node (lf 972865490711134356) (lf 9445602264933595480224) (lf 7181459491) (lf 3391859)) (node (lf 87045020344130017658339344) (lf 981897982156300482) (lf 139104396091597) (lf 15704342535)) (node (lf 7315234853) (lf 6107586579) (lf 140754468831452) (lf 105565196386356))) (node (node (node (lf 1450129) (lf 15704342630) (lf 1450129) (lf 1450129)) (lf 106115557187765) (lf 1826911) (lf 3350935)) (node (lf 120409073901723) (lf 97926681079912863791333380) (lf 925799) (lf 3441023)) (node (lf 11208532131) (lf 14832738501) (lf 69826438291503) (lf 13422960712)) (node (lf 11745452199) (lf 52232641470535) (lf 141304157438144) (lf 119859250413626))))))
set_option maxRecDepth 524288 in
private def p2434271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec46446a58db61b62315c62b00ca019c2c3462b82ba0cec040807d009201342ac87950d4a18ac23b46a58be6132a315c50109d60c443bf415d82ba1e1a25fc2ab0bd905763c4815d092a1e8223cc62b00c10fae280879482bb1e840ae84bf0f1210dc1f5846b0f060fb43b684110efe170c1eb807f00fa11e437286b30dfe108c2f780e705520b843bd82490eee1dd223cc6a10d520f94197840087db0944126877b11761dd21f5c15d097e012402684370f3a11ec206895d0d021db20aec78900fa01ec024804d0f1a11dc23c83ed0d4a03743d083eb086e0572356c50b0f3105763c684850eda1e1c20c83d70d5a1b9435f86ff02b91ab6040807b0d52100418d833c82bb170c242815c8d4b10dc06087a1090a170c4b3876d0f0e0f5c20186a50d5a1bec36186bb0e0605724b3c5c3090a10dc20787870efe0f5c20186a50d5a1bec36186bb0e060ed42f587990ada176a0aec07f00fa2424257824d055205743ba877b052a0b62351c6a3095d1b0636186c092cb16fc13885d492c71e644b0c4ff0f2923962df88e486770cec0338063094e115c254495f810201ec284834306221e424aec5b900fe01f417082e3055209ac2f7895b925a17524aac5d1125a17aa478c4af0baa1bb435e48ed84a21db22edc08100fe16a42ed85a491a317044aa43b5876a12b2363c6e50d8d230e38188d107c922ee03f807d11851dde03e88f10ef617bc15588ed0eed0cee03380630676129a25bc6a70dde1b7a19dc4b7067622ec3b6807f00f6093412987750ee206ec3ca8197117b13f43c848bb80fa01ec07146199176254a19dc0c10f061e1c23f843700fa01ec19d8775117a027405080e50ed90cee4ad80c10f0e0f3c20186a50c321a741f282f712ba004c063876d06761dfc17d8791047a065c12987708677020403d80670e760ca419d495d80fa01ec031873b01ca03324adc0c10f0e027445ec3cf117925662b685a492af0f3c1f249558ade17aa4a9c3cf07cd0fb6026804907da11da4a8c4fd0f291a06128877a8c2f185c340494f891617aa4a6c3d90c0522ae2dd85350ba5181e37486068a3f22ac03043498a3e14741b283488c37186c023460585ee0cf2301c6050c05252e18e8400929309ac171877a928f09dc2ea42a185e20dcc18c429f8542013c14f48dd8bea2514469855f11b925162f185e108ea242a487c3c7121d234e14c88d2928325044a1c46f0ac6177a4a0c8df0bbe178423888d2927f229c1af4569870601542388568927b24f42b18565116e015414c85e2927b177c2f08297116f119c45b493b82de038a49cc411099524de14a823a9203049c1c18900926b086c16d49338a6213aa1fec31107f91cb639685350e4924c60f88054925f1744496c6f90dd524ae462840092531b9435448bb91761002493c6fb0d4919ee03082b30c5a1b5433d4925832e13b2491c56105361782490c1970a8e13b2481c63d0dce193a1c6c38d1205247e13f82388c63086c16c461380c2184c318491d84e2096a2bec57d0bd5246e14585e4923304041344917850a178a48ac55b00a9244e18884ea9223157c2d5490f8ab616aa486c2b504c5242e2af89009213122c2f749078bd61a8e37c86ba840b081403a46158d46175430a86f4920b123c2598903871e17aa334c6ef0cd124062b0805491ff09ac13148fd8aee13ea47dc30d07e5191e373864691f317bc1cb85ec8c931ba432448f7852a178a47ac401072a17aa479c5730bd523c614a82dc91df086c17048ed8516098a475c23709e523a600e801911cf0f3c1f448e584da1752471c28504c5238618383f291bf159402a48dd88e6177a376c6ef0dd9236e24285ee91b30d7421a48d788ae10c2336c6170cd9235610d81b891a70a5c02a48d18c2a1a8a34fc6ef0d3d233e188846b07e51be637d86f8919b065c11c48cb88761752337c6190cdd23261888342918f153c2f048c58d521b9437f468d8dc61a32249c3d709260c8420048c3852a0b8a459c2950bc1229e1ba88a6916313c427683810aba0152457c1cf0a5d22b61d2842c914f0ddc2ef47238e46229c43646c98db61b22451c8a300111d5604e83e68e4721cc4598871115e22c40e681cf03921e343aa87230b8622b442d835d06b60d5c00b807500aa040423388c184c6055421848bf820210c245ec40307ce22ee45d86a4915f22c40e681c90f1a1d5439188af10e616e42e1887110b603fc07d80750aaa01542938465075610b245cc3830a4d22be45881c9115e1e34391843310e616e443888b908ce015245dc6190d3922e62328432916f119402a48b190e622c43c687230b7221c445b8267115b16e4438828f115922de2968555051e099a458c78d0e4622c408f88730b7222b443885550a5922d6294852f03ea0ddc02a48b18f1a1c8c45780fb04c222c4294855510e222ce2dc8872916305343c687550e46082403a83a510e614b42dc85c310e2216c07d8554915f216c2e18872915b1e3439185b90b8621c442d828d06ae0152455c6290c13011c304861c8c07180c00448a986ba14b2453c5c110e51a4634886e70d2d155e0f482608aab155c2aa8054914b09fc13148a380c2181c3748628914318a4030489f89fe207a44ec3111137065c27848998fda225e27f87f0912b210427f88449127224c43a84ff10f1224e27e85051101) (ReplayFast.packedGroup 6 0x10e44e986ff0dfa1c0c49486750d82100c21184af04a6093c3b149d38bd615dc3f6432d8e76273c3ac82210b960f5c19688e304961f524e8c6c10959273e2a785df0bc213ac1bf812d08ed273646285ea937710e41f348e389ae15dc34186fd0bd516c64e585b10f821d04471850d0fe1238e38a877511b916c64e389bb0e76172c47185b10496273437f8929080213dc3e949cd8e221dc42f782ab0f8a26f43ea84d70fa5238e11085cb04961f341eb84b70d061bf42f584f90fa51d16471874493971fcc4e2c24b0fb1238e4e288e293930ac4157851e938f092c3ed49c58496270e27e87d29383092c3e749bf80f201dc25949bd920211d4239855511a617824ddc24b0f950bb6360840105da12b24a0c7cb04961f92471c5090f810cb612587d280130bfc004868885db0bb41c583e707ca027c196836711c51d163a287d09207088434145cb8b8a172c43349018bbe178c14c855491c70bfc342868b0c06136c1924769855e190a3b1c13301d203ac0af890301891d763e1824b0fb91d6612587cc8e93193c0af4745849614243f547418e82093c12487c08e831f1412587de8e771cec3a0885b092a21323a0c4850916212a39dc87310b212044334735873a0e9c1a04731839e047a38cc0bb052608ea103c203040e0612385c9a50a4d1bee1d383288ddf16f42dd88608dd3222c29a887c8dcf053c08146e592a21e42299c533110e14d443c44a580de129a251c4a500e2128a371c5bf0b72203201dc07b007514ce299853b10ed0fe61fc812b07e5109e19d845f084d1b862de85bf0ffd066e0c0819a884f109c23181e900a91b7e11e823b03e2067236ec35d05e907a629381e90a5d066e0f2819a8dab17dc4a040178e62005a361c7190da91ae639a86c28d6b1c5435c46b18e561ad2357c7270d6119fe38886ae80eb0ad4471402d8e1619fa00fc01f005900ee00f803a806f007c01b4039803e00e2007c00f00e9003600680748017002c03a40178ec6005a36ac749002d1b0e3b480168d731d1400b46b58eba005a358c759002d1abe3a080168cff1cec00b406b80d6005a034c069002d00ce0198016806300c400b402d805a005a036c06d002d00be0178016808f19fc02340098cfe002232bc67f0cad18ee33f863a80c31ae4030460f8d72183a32ac6b90ca9191635c86448c431b5431046118daa1842306c6d50c191a5636a86948c171b8c305465b8dc6196a320c6e30c8118de37186368cbf1ba432f46598dd2196231ac6e90c6919e637386788c7b1b9c31e45b78dca16da341c6ef0dbd19d637786b08ce31bbc33846258df61892332c6fb0d5d18be34186748c5b1b0c35a45b78dc216da312c6dd0b6d08a6332822880c318bc03046218c5a0182023c625008d187e30f80468c23188402340098c220022307c60f0011183630680088c17182c00448fd80fa24021e6c4d711f9057e03b815e814f0064053418b8036062a062c02701890c8e0158322864b00ac19242ff803a0bfa1dbc079076d0ee603c83b8814b0064052432980660ca201dc02d00750f2e04083ca817b02041e64021804202f205fc021017d087603f821c806f00b401b417580fa05d201cc02d007105c603e8170819b00bc0664315804a0c5210fc07f043d05ce03e8172835700c40d54319804a0c6218bc025062d067e011819e833b008c0ce419b8046066a4c1c07d13052636010898c92bb0dcc4ae42a1804a0a824dcc12d08fa014c15349b7806a038a38ec2b50e3926d61d5839d0b5126ce2d1839f0b551b6e01a83408d9f1b6c36749b1806a03924d7c1950375267e29184328cd71b9433546cd832a13b2314c6ef0d9918762dc89a10af6018431486e90c3a267c29c8537008d26b618282f493571544293837309d526a60a78262934f0f5c41c49018bc224042f149a58a96153402a49a38aaa1782313c62700c12686227827b0ba9267e2e985d104f609e42268046933b12442f74623808e1ae4311499b892a0f5c2004999825613124cbc5bb0a66174a4cac43b10750df62d1837d0b51264e37686a6932305b416f498f8b72174a303c60700111a1e34c86e90d0d263604b811d017d262e01a80dc931316f421d85d0930f00d41a14985861e13ba4bfc5770bd525d618284ea92e706840dc471d8f061c74420889509fa14044ba883f104a25dc3f1897312fd260e0a1811b02e125ce10d803502d206ec48a819512e526060ab84b292ff09343d6497d87ae20ea4bdc5f9079216a24bcc327060a0cfa4bbc197123d25d642087830e3a225427e85030a0220fc3e4882504360b641418281122a25ce02a8971861e13aa08fc26904c2047c45a49158aba2452345c6e70d1525be218842d03ea047c453805492db1bc435f844f0baa0444257496b88ea11cc02a496988de11c402a4489891212cc1c584008dbf1b7c2db4967831e13b2102c0310409133e26784d110fd189e373862692bb0bc41b048c9804204a448544b78b6e12dc20046d38dce1b4a321c061018a18b436a8642917b16ec29a85d0917716e44a747898b721742350c6e50d411aa62e085ec8c5717cc4b145db810201ec39d806706820d0c181832880931e5402488bc88f71404315415d8ada17b2024c15d009201342ed847b0d521dde1f5877e8c571aa43bf45db8c5625842ed87988db3065c3ba46a98102)) (q (ReplayFast.packedGroup 6 0x75e4f786eb0cde1bcc35286f10cd60abc15886130d36194432482710b8a0884228845313da0edc29f859103ba075c11a896f04b915ce3eb8901138a2342249c24d0f46104448040eb8fae171412680eb0926237c37544938e7e1dbc3878667056209c42e2822112ca174c13989ef08a2114c29d85730c12188c2f5863f0cba1bfc3e58929079e26542db823502f705ec0c540eb8b8a03ac37586f90e221f5a075c7d704e2171411089650ba609cc298853d0a761f4435b85eb0dfe1f2c075866b0c5d03ae2e285eb0dfe24a439f870f0ede03ac24987d28c5f1c3c3b784ab065a045c221c68b0469107624c849704e21714110896504e61074221844504b6182431788a10e0a15d24cac3cf013e26524f7c5c512ca09cc4f6c45308a22722075c443088a2722074c0eb01d2029a4f3c4d10b6d26f61e787c89347115c1fb493d88e2178a230c741049611843eb89018a161f1a46fc6f90e231adc2f5446184961f6431a85f70fae11843e587110ee21f6424a87cd127a234628287d088c31f5c31a84610f95231e4808471134511862fb87110ee21714110825508c21f241e785050fa2231c3ea88e30fa511862fb87110ee2102c2358461137a1f343ea83d711a21bfc2db84d113d21f422bac5c5055e15d42f648cf8ac6237a19dc8cf00fa020419d84cc93b711ac1fb49a39202268c14b8968919f01f404084ca84df102c46740a3844209bc05148c7918e0a6436a443d887a0f924ecc40b138b115c4f44275889e09d42ea427384e6270629f85d28def0bdc4ab46358dee18d24cac0c508051dd61788373062d0ece1d989648def010c4e3466d82fa27b2333c2710b8a199c33686f90dee17ac4b285d30ae61144229853f139119661ec84008c9f0384071812302e5139e1e78400821f199435d4109855617ba083c3a106c102463ba842c810b151c27540439382041c4ca85cd0bf6162c2ff82c504e2092c126876f0e7e02143e4844912ca1bc437586f50cd619bc37c86c113b6010a042c107132a17342fd85ff058a0f84125870f0ede093413885c50442024437f86fd0cd61bb433889651342174c22680850d6a096c2738258810b0f842e282b1055e0212048c24b13b6093439f876f0b1609c404889650de21bac37a866b0cde1b04021c5c50bde0abc15882210dce12b4257810f0ca2189c11a86590c9e1a5c0af8043008a04241dc825d0a0e2762048c5c50bde0abc15885eb07c21cfc3b7844d089e1f2c04286f10dea24a43608090932b041c4e2824b0e8217d44a0c7d7120b13fc3e94775829e10ca310c15f0c42194a3a4c54f0bc91ade2b887d28d6b09cc2e981db04b1194615882af1141041e0838634825f02c4097463d8bde0abc15885d50ba212b4373827306d2147a31ac9410f810f2e1b883ca88ab1dd4005800f001a1ad21c7c4491329043e4df86e7095e189c08787488273049c0724107820e271a046c139011a03ba083c10713810cb622a86110d6d041e1c78221065a09c412a86e3020e092c3b7870f13b617bc37f86fd0cd61bb433889651342174c12d8259089a076c273c61f0c6e196c12681db0c3a029c11a817909cd18760028087046a139e273818a820f0e3c12a832d0dc6092c08343b38dea1b04257438b889a0eca083c24d13b60aac3e2873f0ede0abc15882a90b9a095404286f10dd61bd449486f90d8217ac083844d089e1f2c048c091120a0e540af84070802193c1ed863d0189024615582af0562188430986530d36057c259858f07720cc4203840101221da2042c9db0e7e1c3c3b7822104e225944d085d3089a18742f586ff0e0619ac49486c10f960e2c31a860903be02121c5c63f0ca222840af838a8c3b14c44d089db0e7e1c3c3b7856d0c3a1f543e589e70c12150c3e88529033613b24f3c63f13ce228449483950913101c20080910189021611a80a7010a0f6c201438b896612241c583db018a101a4f6c519038527ae18884ee93d30c441f949e78dfe1afc32888a1071a057c259438f871e271a4eec135095d0e3e19682550dc60e3c4e0844912ca1bac37c89dd0bdd028e051823493bb092c4ed49d982f2062a4b7c09f01dd0f561ea809f07cd0e3e12a832d0dc60e3a47ac49b11e924ae1ca84008e2b126c495857c871f0aac15782b10552173412a824b0f9e1dbc39f87c50892259437586f50df21b0412689db020f12bc2f584ad02ae0e3c16e82e10c4e07b432782a5020e057a373c48f13b10cb619689dd0e29118623085df0bc61b9c4b747158fe61f0428487750e2a1fac49e874093cb122c4ea49e38aee21b24eec9dd138927860c181d08ed30ac43b449dd93ba0cb24efc3cf10b1277612587710e221d0449e89c393861f424edc48b0f9527661c684ac93af15c440d43d387a613742db49d5879e100a4e9c00f001600c2453c55309e51b9e14c88d3114e0e0421986e707f525be2f1896f0bbd272e1d1895c8dcf025c37349418a061fb249fc2f707d11d8e1e983d50c050f7e1ef860a8e8b1e4c3ad851e8e77143c41643b3876612b2345c18709d91a162ac85a08b971a2c34245b18a9e16c44b585de8b6315942f081f103ce13cc294852d06160e9449f432d8e8a16c419689ca85db0f3c37f87030d4224a417685b6865b0cb43ed824b0fe90cb64a0873b0b96273c19687e30f821fa43f387ef079e) (ReplayFast.packedGroup 6 0xc144a88791009a13aa03dc8f30ee2094c3b6807d00f6031c503404d809625442c68790809725443c8804b009a08e427682950dee1b642b348f392a21e4403f807b032e06ea2c6c6f7032e16343cc46e588920f3c3724677852a19da3bbc69f12ad1b664a887910a62153c36c46f792a21e4429885590db311ec3ce448f891e23ca2edc013020511ee3d080490f1a0fbc3c187870892020403d87890d5a2804378831b08261a8437b833c87df0194031806707de115423d824d0ed915f6247857c88f725443c885db12be11ec0c7802d015a281223dc95f00fe01ec0dd43ef92a21e443ca847b12a21e444af81970db20fbc11e46d992a21e4444d895e8bb725443c8830b12be1ddc27885db081e1db412686d8941b09c42e9495f8ee2143c3bf895f081e094c3b64a0b81720fea4c9c1cf0a51258620783f69293103c05c89b09257256c2f648ed88921e22356c48b079e112420089930f111a0637f892913a90cee0dd81b902fe067a024c0490f060cec3bf840b14010cee500833b009223b219dc33b0ef617e4356433b80921e0c19d840b0eed18162f7813f08051636286877088a716e434e86a10df21bc42f5858d0f11105e22985d48093012450084110eed012602487a082bb138c17f404982ba1e1c040807d0d020124264847f06760f3c37f86a11252100c200831b079e1db41f0808100f6105c068860507d10126024879d0b721a043b6807f00fa10dc0ae86fd0dda09444a485d482bb0f84340833b082e25843cc80490f3a16e43b6807f00fa09443bd82e112f60aa40ae40c3818612742014397872e24aa47ac9270df223d2340c76d12c21e642fc86808dcb1bfc37e86a10dda24cc1f2462b8b7e09b42e940498c5601221f6c35d0859012619d804907da1db4208877f0a161e642ac86e4809301242ef48ed8f061034476445b84921152024c45b009126ee1e889ba941317d447b4a0781560372502c07d00f6031c06e4a03820210ca114c60d045124ce17b89330ba128063ca808100f6019c28084610efd27fe05c83f688c30d04230834293fb1544184852707520bd24fdc21b0b4527e60e7852c93e708f411c812913e527de11c8287850e0a2402a49f5847a08e427684f102520e044f9c1f500a90ba63ca82e909d927c60e68261041214a21efc383025a01521eec3dd07bd27be1fd84e9047d19e61388279056619e430d4695879217e42664659808e1b442a245438a8610c224bc34b0d2a19320adc15b089612ba172c2e50cb1008e011849683af008c0eb48cf8046233a29fc0230a7d0ba601182e88927008c24949d38046274a2d8c0230b611cc6011873080d7008c035470b80461c2a213c023084d01a60118068805f008c017406d804601b2018c023006100ce011803291fb008c47e496b804625aa48ac023122925a60118968823f008c08f49a5804626924a2c023128915a601185689217008c48548dd8046237236ac0230da9234e01188d2916f008c45b48b1804622c202ac02300a922d601188b48aab008c2aa49ed8b8612542f549dd86e60d7a10fc1ed043d06760ce801709fe1ac24e2c1e503a127060938170833b17d414a89c1043608642f08559033a08e24e0c0230bea0a5447e82e2918f008c463499d891612b2463c5f7118d052e0a580cc932b1654264496f87ae1204200490187ae2402354c5770d5124c61d7833c9203125420148f982ae262a46fc5c3092a17ba395c3d70902100a393c44912ad008e011872709fa1caa468c3cf0809228e26c84db0c151da621681378756149a09ac135026e17ba388c5bf0ba51bce21f85bd0ba91ade1e8843f07cd1a9622489648d17073413440258cb6062a011c025004613c233bc5f50bc119ce13c89c08cdf12344ee427d8c2219dc13e466b850a0982333c5c5056226721dac4810769197e0d382bb048d18be0e68528897f171425f44e38dda174434f868309c60f9230ec155029e099226ac21b0375134e26984d50c05039607280e1028a05ca2c8c6250dd515ce0ab84ae8a870e8c219453f8aa6154402a453d817208ea24dc31f0642228a24bc29b053a0152249c5e10bbe13b4096893088c30bbc194441d84c609a40f382a6876f098c0f3826885d3065c2a98551047208f4094805484e709e42a185d283bb1354111868283b300d419f41d7801a003c017413d892e15f2075c6f112c903a61e384cc81470f44211408d8c6a118412587d701d603a439f876f04e21714110808d03ae1bc4375866b0cde1be412c825b0aea17b447c813d0ade2284324865f02fa08d4051809f01de12543e541d78e7e1c3c3b782710b8a08844b285d304e6107422884530c22188c304864d0cba075c33587cb093a126c45085750dfa19c412d861d01dd075e2e286730dfe096c2ba88f9027a2282046c0e90e1e1dbc13885c5044217bc37f86fd12521bb4338896504e6096c21f845108a61844326808d13aa1f2a0bec17903b2070a074c70f0ede171425580e90d6e17b2074c27104421bfc37e866b0dda19c44b285d304e6096412d853d0a7604343088623065a18e432e841f0b6e05f40c58235049a03a2075c7d701d6124c2f482af05621f5c39f870f0ede171411084ab049a1f2c24d84950c261f3434785730f920f3c4f786f10d4224a42db8901065613fc0eb83d512ae1da417483250809))) (q (q (ReplayFast.packedGroup 6 0x2aa61ad85830a4d2a9e1f983fb01721062552c3b70f39188602986209547003c07f843495430a3c1324a9f893e12840074a89951221b252eca5d0bd5082e0d3820a953b07ec1304a9b83c6098254cc39d0756169a54bc0910ed2080c007441d8252107254ac43304be14b2549c24d0f7d2a460178031048d2a065408844951f071c02a4a8d839e09a2545c8190a6a2072544c44910852a1e29382030b0d2a164f28850894b01cc252410380e2040a541ca6b10812a06446844910dd29ae53588828ebb18d43ae4a7f8dc6251e2ea826d0fba251c3fb4a6f84da29bc3ee4a7d881a27fa52ec5ef14ba15dc4ef408d901202343f84a7b9046093c3ed4a539016200422487fa93bf2014155881a929f277c42444bf929e12fc4058a5310011da61ad8768826f0d6c09b4a799002122c3fe49d793ae207a53bc35b093e10b253ac8111042205c393881294e70964538c13b01dd070e12e825b03ee070a51ac5bf146929be13b87f694db21342248838812b02540174a6b889221aa101c527040614b2534c1a30309299e037858694cb064c11c4a3584e209724a7c8231026205c51a894e94c710b42198a61829e040a52fc8030556206252ec8070556207252dca5b0ae215bc43f4a5b910215dc4434a59839214b252bc6a9143929561d584a694a722ec3fe4a5188ba0152527c847079e215a526c1e70a5905360a8814c949709443de426d84e209b43ef414d829a026c0344a499006239440c4a47852208ea51ec21914792916143823e906f20dc280888494870dcc17883149483208c12487f48db31b643f64a3f911215dc44140178016005a51ec5f50b4d28ee51d85c50b82201a51dc80d0b92222a081c097020528e60288053054528de15f800c945f16ec5174a358dc617144054a338bde17b450d8571143928c610482010a5128be5128890945b17e42d34103823a040a48ec221123928ae42283cf10a928a61488238944f1ff41e787fa9427284c41f4a258b7217044444a238fe628861248820943f224442b848b10e1285650a884e943b21ac24588509437223c42a848b10dd133e267887709ae21d250cca1910b116ee2dc85bb1115286643987271091285e282887a8c0317942ef82850c0128562458868942711244344a118a021f8237bc2870ded24f6028805305491b562fb893d0da927f600689fc81d317e40744a0f841e283615d82e0940f22d414b82b505b50dc6180833d06e20bd2502c05505221a8a49cc3c9127106ce10781b2940303241234345868a0bd24fec00b001e1ae24fbc3ab02aa082400649f58cb6187a4f9c35d0ed9278628687d293131bb44c449d383d608724e2c1910479241e01d80e28e13128438444b1920e12c225bc3cf096d1a8e05a823a859716e422489c50baa122c16382cb0d4624224e2c4490b72122c37586f50df21b0448489a9859212ba212c43f08490a46149829100a92696218842d01f60d5c02a4995831a08e22f1c5e30bbe157c011496b83960032147c28305020152146c28f051a01524b4c7cb049e204a465c7ed10821f4c3db8949105d1b8620d86e11195258e4b187d10a0621d24b1c4fd0a121f4a1efc87b0a121f62016c02d07bd257e01689f292ab00b44fb4951805a27d2463c02d118d008e0168022919f00b4467453f805a14fa249c02d092516c601685b08e6300b4398470b805a1c2a006c02d0019002e016800a801f00b40074945805a25aa48ac02d1229242e0168968823f00b408f48f3805a2692464c02d1191238e01689448ad300b42b448dd805a242a469c02d11b91b5601686d4916f00b446948b5805a22da458c02d116100de0168036807300b401c4055805a01523d0c02d11691556016855484fb078413e479d805a118c22f80548f33049429e419f83e2067a3cac02d032e2494278838113e51e4627f8884850f00b4143478d83e204b415145938b2626523c3c02d004615644b8478382aa26a23bfc02d08d211b402a477b8ef622442de88668ef716e42e188648ee322342dc888e8edb14b4293820303a11d16016855912e2124a1fcc02d062227a427584f107f20e0c0f980548e7300541ac81d28e1300b41ab805508ba03d421846f781f6099a36cc5770fdd1b0e10c82e28d6b00b42d185a104320f1c4b488d30bcd0f2e0a8809a87330e641e546b18b72255233cc3a7009918ae315892d02110d861ba83608cdb16442e84621809e11f20ebc02d0016075a1c7c38f107a10fc42d458d806a06ea2b3c035037101260168048893709dc24d40438456010a24dc27b0cf111ee015849a811b08ac046445b8b7e1ad21f7c5c111c50d361a689fc87d701dc310439b8e521d12084c5c5021109d62df8274840b16fc506413d8b8604f20a5c1db0cd902660ff89e0810306044e2407f867e0e6c1a14067805a0034005800f0d610196016800d0016003c36140638132052a026c02d0409012600689d2805b0124033806500c600b422d404980920fbc3c140498ef601243ce804d12c501f62d685ea809311ec29880490f1a11244a8806700ca018c01684550e72020403f87090f2a13fc3c38799079e16942b687a1117616e424586ff05da01ee350822f07cd0136040807f0dee17d42d5404b86220fea016c8f30ee200b4127877a805b25443c8802d0322012a016c07b07d61dfc4a88791005a) (ReplayFast.packedGroup 6 0xde410b8054834702544db803501c202ac5bd816303462de40194b7b812a00d407080ab16f61e544494b7b806a086c1df81b90b1a0d040bf83270061068e0c681a300192de632f800e964302d44f9c16913610df61e883cf1095035e0c680d5852a08e204ac0c905ae035c01a80ab016a03541be809513e60cfc19381d7041e2c821bec01506f927ce04a83010522015410a89f296ef0eec19e40d781ae0b5a4f9c1b904860b62026c07300de083c0dc804d05b10df60178371831a06940db42d7806a08ec11e8a47031a0b5c0dc820f05a6037406481d7018e00bc193837085af00d416b824501b90b5e11e81af0476291c3ca803502c60b5c0d38049077627cc19e83a906fa224a4f9c3810b56224a454c8a913e5261e1de8986802f003c00b4b7581de070a5b9c7c504a61ea20e0c1c104b10d8607f836096e303bc0bc825c96df22e423e4b6d81de09725b5c86b09fa21a25b4c19709dd07960f281d291a300ac01388d10e9d2d9e285850d0f8d2cce59988790a0e20ca599c50516652d963ca87d696c722c40ca805496c321ac27f886e96bf009c3214b5d901213fc4024b5b8266190a5acc2db05c20a3c14881f5024a0a925abc50111012d5627e884e96a7210427e883e905721ac280882a96a313fc42a4b4f89fe21025a6cb3f105e142c440412f81f204ba5a5c4fd0fd52d2627e824d0f692d1e48a8912842300d4591420b8422082a20ec41d04c50dae1b5836709590fd620783f4968b07ec0404b4389fe220a4d2c54d13492d064a6868294e329c412e4b3f89fe140441949af842a26ba10bc217032606ea4acc3af12b12cf627e850110592cee148853c9673233c02a85e503e213b256dcad909fa2b6a59bc217037607cc2d24b3589fe142c4174b338a1620b250bca1711192cc60b182d8965f141c28487c6965b01bc551495b8b72256c2f54aa3954609a22a6c1c90a9a14a21e5c20107952cae41f884f10fa2854273451d9102221c26b851c925b16e42f7892d131d24ae2dc892a8c5f151c3174b29839214fc2964b2780c610c255ac5b9156913c627881f309d52abe31080ff155e2a34034462180de01c43104b25814208d222cc4591081147e39287570f1e147a591c2111643069c0dc42018402099a58fc5350fdd02f61a0833f06f202f21b0c43506c210c2366c467116a233c36649f183e227c258ec35b08651a06340897e8c330f3c30c4b1b8ab625c2501c04f033222c235cca030d712c6614389550476066405a80548def154437b4ab78a9e2adc2764aa3876e074a0acc159096518861ae8aa28ad718842b54b178b7e1714448493388921a7c37689330e4d2c5631980a495db17e410985470b0a168a4e7c215032a16324dfc30f00a91b6e20883c90db524461e28910884b0f4421249438be6248c48585e28dab17dc36a8943116d18f64df863c933f267c02a43cb82020f2a174c19705d11c56190871491b7170c46d44258b7a109235ac5f90d6916c62d889ce947b103457645618ac228f251ac221146924762df891c95bb17d456e473980e61ce24eec2f113b900b60fa802c8b23088422485bf0b222592589c54f09d912362468b1182b212ba587c4fd10312c36245897e9553151c5544b0b810e070a584c54f09d62c1658284ec95df0664276449395de1564249494d87b625324a8c19112a12c1e1bf84ea960b290c08ec203010214b204bc31b075e0ce2010c097023a00823aac5b50eaa08ea581c38306f616aa580c08d111d299e0388a668ad70e0c2b54017801a005a357c00b0d5d2bfe0bf8030937b26f43e546d98db21fd222cc8430aee21221a7c459069d2bbe2b18aee88af115c21648eb91d6179257ec19704792bee12887a495bf05ac26248a983ca22a2453c195114d079e3d081e7054505460a3815101c522e61ab88b8958311244204aa58b7e2b021a7c34f085917262e48ade8d5f003400786ae885310a4552471182da1322136c26d0e212a5e1ae8a969567013c5594a6394c60fea57cc7ed15ef09343db47a78fba09343d34af58fe22bce12687ba95e3054c25349038b8a240a577c4650bbd2bb605b89a295d715542f24ae9903609243f6499f81f6267c37b41b394ca01520d1c1a30365048e09181250475232646485de95cf2b9443e49ff881e27fa572c4fd11092b8e0e4826695c30e741c242018402098a56fc2210c492b762b082970bcd2b6e283882e92ff17044bf4ad9905a140443a4ad78fba04243ef49f3802a27ca56ac16f05c507a61ae81e891cb2014472881a95a70d5c4fc43cb955e0f2c0054ad18dee0d5c29646f78dee0152503c8b50432281a1c9c28f056a0e4a567c1ab048d26963ce89a4959b0a3c1c9469789161e1220bc0230bc90ffe34b83b88727098c13080fb0392015213dc27b082d0c8e24587ce85d70e4c1ff82eb064524e62fc816f12712b2e12782510f452b264028577100d2b1e5638199116a1d22563c1f10a9e064401183570ed92b16063802e958714043d54ab381762aca560c2710442096255fc24b04a61e922abc2810aad2af6147890c95771e742184ab9906a0c7442b4a37858228da55bc91b033222d255ac92f0bd92ace3ce83fa956310c421680fb06a60152557c101117e0edc13184350f3a2944096837508f92ab615a8260955729444d2462f8b0a18ba528c45914a1)) (q (ReplayFast.packedGroup 6 0x258a12fc915138504c617c81ed0f9e1f6c3a087c10c6a1f0c12687cb091625041358283051e0a143ec83650262097c4c786eb0dea1be436088bb096615b41d78281122a258a140c5a505aa168212fc53104be0d5c1b987d50a6a13ac3e8425f8a6210b42198091094e0e741d5825f070a14ac18987d50a6a1f42098c7c1049a07b43e787db0e8218d43e182b50f9609ac14287d906ca16e4147836305020be424582490e1e1dbc39f80610dfe1bf449486ed131e2684298837d0c361844329815f026204cc201894d02ee2a441a98ab1060e2b84253437d84d61f6c4c7853104621f541ab8a9480c316e424588bb12120bec09a82b30cfa191432a806102be0e544b6892909110d962dc87cb09161dbc39f87c9137a11242ea86f10dd60df437a42f983da1f3c3ed87410f8218d43e1824d0f96122c4a0876f0e7e10dc17c87d90b720d94135828f0baa117c37886eb0dea1f244de837d8d4224a437c88f50d820f544ea82fb16b612ba1b2c74103da18d43e182b506ca09840cd837d06fe13bc4b1437d8e8207b431a87c3056a09840cd890d01f60d944a082f90fb210dc3e787db0f96122c23e8055159a08640e387d505b22a440ab84af0d7a1bb445e87d1061613ca1b2c383005a155a17cc5f5140d07b63e0824d0e8207b42fc8940843b0b6454d8a9d043907b64a087a302de26341b281ed081a1dfc10c82e305c200b415e800b07822a6426541ed8f4605bc1b282cf03da1f22167c6c3121507b63d1816f06ca10dc3e087d903da0b7417182a9056a08643ed87c314a225943e686eb0df2237c3e541ed8fb21e8c0b7898d099a002c1e08365086e09ac01681ed05520b3c3ed8a2d0ada24aa0f6c26b0fb21e8c0b787c10ede1cfc17081ed14a21f341e885bd0de61bac3e587db0df20df424a82f911bd13363d1836502de1f043b7873f02620af44df82dd05c21f6413581ed14a21f343e5837d0fb50d960b7898d0f8227341b2800b057a032416e8247099a1044206803b01ba04a405f8011035513360b78695120d0df624a83d70b7210fc37986f10dd61a8449486f911ea0f544ea82fb0c850d963ec816f0e1e1dbc1e0897d099a13243e3840d08fe127c3e589bd0f921f343ed877b087e0df435986f10dfe108c21085d50f12237c17d83650276126a1bec6a112520f94197837c939b05bc4c689bf00160f0426684c9081a127c1d589bd0f9a1f6c2e189cd0c5a157c35a49cd88fe0aa415a89cd0bde1f0c2ac85490dfe08843e889e70fa91b0e14b86c2939b179c1678a98937f05bc15e862d08de157c2ef498d842628324bec16f0822133226fc4df021125c63f2848b0fe904e605a8138815f02bc03445658aca2bba49dc2d70471067e0cf8b3091ab16842d183c113ba2d1429545858b06161400547098e12024245fc4fd11051a2e15f868a8e2301c403982c2892f0e2424b46e9890a1ac22abc2630aae048402a46d1816201a21f6c3ed117e01a220ec98d083905c609181708d73073c13345ed8afe0abc2f646af8bf21c4210ac2b9001501ae02a8477042a2b52034c06900d51a3e38c806d852206ca035c06d00d6002a07ac0f5086519fe0b78411136d03ae1f085cd10e6067450c86a101d518b62fb88b705b915160f1821c8a2f140c3e244258ab224921c0c0b9081a276a1b6c79d14c50bee2f581f90bdd0be621f82a902760b74211826b0c5a1bd437942f187020fca13cc485021108c629c8279131d078629b878883470dac1f240678516233200fc3c90681005e10d897a801b240424a89cc8017003c006800b003e012400b8065049e0924033867f08aa13f40db81970d5d005e007800d0016007c024806709fe140c00b88d50cfd06764248449112105761d48340822b00b4096837f05e2293402a4047952e1ae2003c6ed0d3e16f41e886f30ba20f940f0811506da186c30880470c721a2436882f9000e0294118819d03461a0a003c0070112057217cc69f07a20f941b685bd0cea0bec17c8545033a029404480870d06145c212419d8d3e0f941b683d5033a180a26fc9d10e05137642683cf1079134e2458909118a139a1bec49509cd0c06180837d10710e3e374889086f32174432853510c10c061be897c82e7208421f8810824b04940a1817285af066402a420f871e21944388439108d068e26984dd0a8906760ee82230a8a137c34140d98c261a3c1e789d50802190c003832481af273c4df40bd860a0cf204ac055119e25c2018c031052a24ec04a8035017a08541078055126e02ac06b819d006608e40d782bd048d02f60188937127616340c98055006a06e40188295017a02ac06c8aff009a0de401940318062027416b40338602003c1938b76806302f4207841100620c6c0198afd0346226e5aa88508347068c5a9433f89fa21020d1cb6b079e068c353869f07ce2a0c224833589fa21ea0d1cb2b09ce13f42458884806702f40188335082200d405580d90346226c19f818d046e00cc193800f06f206e410d85fb057a0b721bcc1af06f10cfe19f858c80631e5405e82d701b202ac49d8411006a0cfc0dc858d02fe08dc01885fb05c524ee04a80b502d2262a1bcc2bd16610cfe10d88928347025401a80dd041e013411b858c806300d410b8055006a086c1e28567067a0c0401840bd812a00d449d8b2116f6068c230833f017a) (ReplayFast.packedGroup 6 0x14d443f45538656141c56c453f8a7e21a22a8c48b142a14fe29a886c8a3b104434a449d893a181225dc8530a6a213a25cc8430a6a20fa24dc8310a6a20b215dc2bb057a002a24ccb1f0fd512463dc85350f6911b62fc829105ba0b6c0b6821900a90ab624c82ad0bdd10160b785f911dd0566248815887fb05bc170436d85fe1a1c1dc40078d3e001c35b40f1805e03c404d41018b7218f207ec5c50bd902ce0668b2c80d302cc03440f781ee01a2078c0f100d1033607e8068815302a403440ad815a01a2055c0ab00d102fe08080688107020c0344013802602fa008c01101990ba63d687b10de61ef214fc18f036909de21c8b1083b302dc23683fc833b1254358415f82be195c34441859686223207cc0f90a8e154c2a882e90a1a1e54482412f833a21ca07cc54f0a8e02c409081a90aa614fc29880f9025e1d843cb888d111e21bc44088090fe2211454082050de21bac37a824d0d4224a437c86c107aa17b433386e70c86279442a412f825e13fc57c412f835214c406784ff100a210444188850eb61e4c535886b0fda23b437886eb0d4224a437c83d50aea123c3338643150903e63ce80f9025e13fc3f6412f825e13fc57b412f816e258459a40f991021fc412687bb016e258459f40b18aa629440ec8a7709d2002c2a784050a8e14fc0908277147a061403480f90162235c4d184b9097604bc14f8abf141e25020c2c53f0aa6294453b849b09d2002c1b6818489d32944384449b8a4603d44b5440583b214fc2a88ab309d2257a0ecc54f0a8e04840d485530a7e154429881d9111a2204404885514560ba458087f1040a092412682210de2207c3dd89290b6e05b427b8b3f080a104406089b685d32d941278253103e28143dd41d98a9e151c090853f0a6213fc4028841110621441e7850b0a1a20bc3e982e911322ba4102824d02da1bc43db86a1125210444db89b10182027420283e906360bdc0ec43ed81f201a20e5c951015e08ea0d4cb170dc6202a0c2c1cb0a8e04840d4818503222c041e5c50d00190db60c78a6884ef0d74185836c8243048429f80fb04ee128424f868b001509de1f6849b024214fc2a8827708fe03ec2988abd0796290458e83938b7217bc21b892e84ef14fc07d82a911fe151c2a8853f0936048423f854f07da147413b85310b5e1bac37a86f90d820e4c3f887f50fd216e422485770bd516be2e9898f0bb2067439143938a8e1544090847f07da14c41c9858f8f22223a1c9c5b9131e1bac37c85eb04920e4c4eb45778b1e12b213bc531108a21242dc8277055215dc4c786eb0df217ac2b888408aef03ec47f4557824e0b7a13bc8490fc624b413b83931021150e54689f7115d1476090853f01f6154c28e43ed8936153c29f855107d914763ce84330a86148c1348155094d0fb63f980fb157a28821e5c0fb0d16002c3c182c1025a09a429180f4824314fc07d81210d7204b421841218a7e03ec46c85530a9e0fb40908069005a04ac1e5449b8a7e03ec2a9851d0a4610d42a9853f01f6154414382010f06126c005451d8dee2b4224dc1370aa214fc143899f025608ea090c3ed06b610d4090810100aa0d3403443f9879e23d208cc41110de046442a41fd881e0fe20f1c16f0822131203dc07b0fe20a5411c88930332065c3eb82530a1e1eec0fe8832837b094c3eb41438b6a0f9a03dc5b50b5e1e5c3b08221044a202414282b500ea19ac07384cd0bee21bc44781bd086e01ec0f181c505b2055c0a189830016033c1c38855143612bc35f86bb12521be420182fb093617ba03dc4370b6a16bc45a894510c6211424280a300f61aca0dec2211012133444785f710de0ad433582850bca06f42a78892837b14c40de85af110e220452d851d0d9e1c045868854899b0ad4265c285122e17840f7c38305ba0b6c09381ef00a90b8e2558a1a83fb1a8c04a41198956128c2078a810ee2223451588450656033c3cb8761111e286c2fd81190d3a1bac35d83e70baa12bc04e823304d6055c3f882e304820b7401881fd13a5046637c892711ea22ec2f782fb09ce279409f84f901b104460888119095d128e5ab8832893704fc321423d817208f21d6c43b0dd10e7637e85ee872b0a7411d438b89161124393869d0d3e1a8437c86bd0de217bc17d838b0baa19bc24d4385817203921bec86b13c621ca0a3c2e305b6051c4e04365903a170441143598fde17043fa42f98dde22242e3886485ab027457e425f890a25fa0ffc8fd05c507b6029804f08ee2b72098c7c70f96252c3e940cb91c611ac46489da818f01c403785888137026c034402f819600ba030c16f0bf20b8a006c1ed001a18d43e1400d82621f340f687cf0f82093412487410ede1cfc12a82b50f9612041eb800d0cd61f6421d80c70d7a1bf425780610fb5031e2de86ed0cea1754211826b01ce0992006c7c1049a1e8c3a082b5018e1f2c09887cd0fa607fc12f81cf0306003212fc741056a04c44a081ed0f8209343d1825f152107fe0ff81cd001b091c3ea80c10fb6171c2bb800c84bf1f4c3e687cb0356091c06080c90fb6128c280800b0b861f1c1df8327001a15b42bb83ad06b21f52063c011018e097a098c1ed0f8209343d187410c6a1f0c15a81310022031c48c825f848e07fc0d5413183da1d0431a87c3056a2504098890d04c203ec0cd825f09da)))) (q (q (q (ReplayFast.packedGroup 6 0x106c370814b0f5a2044202820e83bb17e41fe414b84aa13b4275818f0616026c562802f0f661ee43d485850bf22352045c669044209c411a86ed0b7e175408b820508fa19c41f1808b0296076c22d825d0276107c077864b0c6e07720a5c08b07c6045c1b780190c2218e40ee409f8cd2088413882350dda16fc2ea81170032027c1f1808b0296077612680a682971bb42df82710baa08141b7847d0ce2088431986390c8e184413981db08b621f412e82b1083e03ba04fc24d0b7e088434186ed040a031c289866904e208d42ea811706de0064012847d0ce2027c3ab887d0cb2076c22d825d10ea021c26d84d90c1a183c32686390cc6052c0bdc6f3014d027e37685bf04e2175408b820506de006423e8671044209cc0ee86110c46193431c8663053a070c21f809e823300941388669049a1eec124881f044208d437685bf0b9a175421b825504562c0404e817b150205bc0fb8119136107de01284a282f70fdc20784a2804b11f433886690dda16fc1388221040a17544cb867306de121c1f08025088a05ec11a80190c22188c31c8663097105ee01286710dda09c44cb85bf0ce61754102836f08fa111400d86230cc607dc20f865d04421a0c125817a890f12ec012c6ed040a14ec2df867304e2265c2ea867109e2092c243810d146a07dc0bc80250cc1121e00d86ed040a14ec2df82710baa0dbc339899708fa19c411086110c461244326865d0cc61a0c0c581f7012605e4539409f8dda16fc13d82710baa0814338822107c6027c34180ef0276121a278c6ed0b7e09c42ea820506de19cc4cb847d0ce219a41108235049a006408b86110c46187c32686390cc60a741f1809f0d06121c0a58767114622120a5c2af0562052c5b64487954a2474243814a89771bb42df82710baa08141b78673132e11f4338866904421bcc222871b0e9a1844311861f0c72198c12583dd046a12e6126829c87bb1bb42df82710baa1114102836f08fa19c411083dd097105f60be8aa483ef16fc138822104b628d40fb817c8973124434144a985b624f45ac43dd883e0f740bc8a348937217c24cc4ff10c512460ef89f502f5121e02f80ee8907062c0bd853b0ec22d0442a447d808200f402c805b007e015c23e851f00b6016402b8041007a00fc27e839a88fb11f43c086690dda16fc1388221040a175429884370886016c02c8057008200f401f824d0ed625843be85010735110e04e844288fb1bb44b2847d079e1e1223ec22104e210fc37682050a6219a434f85bf0d0611f404f8235030e13943c7893f09dd11f62df82210d061bb4102805900ae00f4338847d0c961984077814b146911f62df82210d061cdc383847d0c16136c3c9447d89b21e4a0bdc4e502f50c9617f85cb064911d601c89ae81d7120c23a87f5138e290407c888b070600b436680eb14a21e7423e40eb88ea1fd44e386cd01d613c223ec849112221cc2c7847d0436049c16c82b5101a221426b894f0b21120e23a87f5138e13b40ca88b501d613aa23ac4870906066445a823b08ea00b4583448389060902243c12b090e066402a8383160d121e11c8483805a13b223ac23b050e00b4148878d09d903ae115824d049629043df87db01d621243ce8463032a22c42c740eb81d629444e7883681d70f841bf82f71122163c23e821b025a049c16c82b501d620321d8c3b1090612b21f8c3571599085e10b8a0a84ef121c13b40f5825a04a407a835d01350e960f8812900a9067621f819c86bf0f0c04bc30f068502064ab82f7095a025c27340739626153c08e84eb13ba0c3c182807301020d7a1c7c7a10d710d7e294852d074a0d7a1c3c07300de12a21bcc4e70eee1a9a190c0ab013508061908201086210cc1d1800a864303fc460431d8916208a14ec0a7000a2c2a14dc31d101d08fe11f8217928a0a6c10b423f847e233c05d829d13dd08fe190823f11d50c861fd823f8626105a10bc945033208fc4a2819908ea233c1f884f281cb111430f4007887e001a063c5cd071e031c54580e5097209442488553093614cc4b182490932070429f82cb0975070601a83710792104436d834305de02ac56280e081cb031c5458553093614cc4b182510492124424c840f01c9067e1d4858881cb252401a80b90f32085c072877f14f9031e2ba80c71679044605680e0818f12ec2de85cd071e154429f832b0aea1cb42a085330b16258c27e821b10ee1e3c29c897f0e061b04063826b0b9e04444ce84af0c12055c34c82d907720e1c15d40c78b9a16f44b1857509fa0e3c29f855110ee25fc37e86ed0a66086c2dd85310baa10dc21d8379033e16940638a55038222b42c441c184222c9c32f419f8e5a15d427e88770a7215043c785bd0a7e16ec2e6838f0aa225fc37e86ed0baa113c304861b12c61bfc38186c10ce224a43ab85330a620ebc1df83c50966055c2e98599033e0aec31880c1051e100c20385350b6a253419086510381174e10d89fb0aee082417045c78bf2086c2d545bd92c614cc2fc85750a62086c59e85ab879216aa29ac8070a6a200a2a0c5410a6e21da2d7c68f148e04ac23e419f8a66086c29885a5033e1244299855309360f141df82bb049a1264148863114ca048c02a419f8a6614c410d865f0b4a154c24d858d0ace0efc0d282bb001600c40cf45778b4626cc2c4457590ea) (ReplayFast.packedGroup 6 0x244c3a1874d00f21d943a285f504921d1a03cc5c3087e1adc11985d480ef01e43a987670056009c245840709fa1d5c01486ab0d920f343af80f912521bfc03b876115521404281874b0e7e24943a1824d04921cf43a3803504360aec26a82110016058c0648b3113162c6c1d240798ece00a401584ff0ec214043a5807d0e9a234428184fd0d561cfc3ab86c9079a1d7c05885c7124a01e203ec9d909fa1d5a03cc74704921d0a03bc029005615c403e84fa80bf0fb404d405d92e21fa202dc4eb112501660e781c9019a03cc1aa805480af11a4074404d8436159a020c55f116d00fe07b8054807b05bc208867f006a26c44e780c906be0154094812b009a002c1de873503c5000602d805900ae010401e803f073600043bc824901261dca023c19701a9000602f805d013e1dcc126876b00021e6c2fa80470ede086c02d805900ae010401e803f00ee1df4108839b09fa1e3c03c85590aed01e624985b080ef14043c9400180ba1e2c3cf869700ba1e2c04f87730f3e01dc03c84b30b720934162805b00b2015c020803d007e1afc35e86bb1252000437c85ef0bd60acc1cd87850cfa191427c8488813f1e4c049c0470ede016c02c8057008200f401f879509fa147a02ec05d0ed6093412887730ef2017c023876f00b6016402b8041007a00fc10d85f9073613f43c78197121e28a202ec05f00ba1dcc1248779008e1dbc030c21b0bf2018202ec0470ede024c02e87950f1d024e023876f0382017e3cb84ff0f250176283877c808f015c02c803f00b600f402085030735006e589801b0aca153c275811d00e60dcc5218945082d006e55b8ac6800b011c00d800512ce2b9a002c00500362b94276887c800b006c002811d06ae0174023805f032a2b9a02fc7f50036010c54b805507da017c12687bf01072b1404d405f81522a4a02ec0470036249457340478fb6140c442404381d62b9a002c01b000a163a012c35d152e2964528400595ce03ac554862f000a27f41ab82b91599006e07c8ae6803301543bf88fa800b27e4023400380ba271c02e822b00060094520400380be06b402e8019003611f433886ed0b7e09c4110825510e61b8410285d503be0dbc30884910c9a1a0c0218003000a05e45384025804a0174447821b0bf209343df8061880a018415d405f804a017444786710dda16fc13882210456175413a810d10e6096c1268a41055210143df405d8dda16fc04181ad00be09ec02e4083800208ac3a0405f8dda16fc13880010baa081429880190ce219a41108255035a0174227810d088a096c51a824d049220540bc87a910221d1c40b840d1026039c08b8a5e80bb1bb400082050b7e09c42ea836f0032077c00d847d0ce2088430884910c9a1a0c02182b105561d1c0728003000a2dc2021c6ed0b7e09c42ea80190ce22a9448e8179083e000a000c0830032061c33886ed0b7e09c4110822b0baa027c000844f021a092c12d800d0552086c0ee858d1055000637682050b7e09c42ea836f0032077c00d847d0ce20884308861f0c46193432d86630232010c0d684910d0600040728003000a05e412c825d056203ba001c0190dda08140ef85bf04e217541b7847d0036188c331861f0cb6184432686710442062c45581c3012603bc02f813b02f900062df825500020174001875303161b844558b748233006400d86ed040a16fc13885d506de077c23e86110c9a186c04f80830ce2088411584ab0bf205bc12584910d06003447782a9154a24740bc8093083e0cb4077805d0ec5027e37682050b7e09c42ea836f0106006400d802508fa08843b0824b01ca027c08c83e104f6124451586828233009443788630ec21bb410285bf04e217541b7801903be14c400d847d0ce219a41108845065a10340868a3510aa05e40738879022f110c4d140e783be006c33886ed0b7e22ac27281c30d06198c1ed83d90c1d027e012824b0dda08142df82710baa0dbc00c81df003611f411089a10c3e186c32d809f0312120a04fc531030e13b443c4083804a2bcc376827104aa027c02181ad0106029c370875301c9029e12687b081071bb410285310032061c27686ed013e081429885bf04e2175421b80c7152e010c10d836f0032077c00d818708fa08840da81a50106093439e87b30f6a26840c484e50c3e182c34183d90f5d027e05385cd04aa092c2fc822b013e0032072c0190dda08140ef85bf04e217541b7801b08fa0f7407240a7878217e400c81870dda081429885a10b0613b4063408b81ba037c208803a80c305bc0458060813f086c15d82e10952059c2e3800b00722c8a045c3c1136616a44da802d0b250066334822104e208d400c802508fa19c437685bf040a17541b78117013e138404580a70c2219643268639049a1a0c28c825904ba04ec043817b01dd029e334822104e208d437685bf0baa045c338820503b60974043845b0276029c21f80ef0c922c9422483e10a720754045809f023211f42e6822b0496092400680e70f661ee417487a915522bb4274800a81cf0aa42df825501ce101441187470ca2204c38a89de81cf11241f085bf0b9a21cc3a9865114d61c5453640a78cd2088413882350b7e19c4376820503b6097404380e708b604ec1548539013e175408b8531023202742e6822b04aa092c124824d001a029c319864701de)) (q (ReplayFast.packedGroup 6 0x3ac409881102760c6c27c833d0be20bdc37f86a114ea1564158413b904604ec269804115520d92158c31b09f20cf42f882f7061e1bfc14686a10bca10dc4ab42a7842209541614275903613fc40f841101d6204c20788111036090c182830f16c602a40784243902e02142758823103a0d942ac897f0dca20820a8c0350422054413a81a50486193c071807102c211841e28b62848703241214275806a06dc1238a01031e090e032897915890546108803502a2019432783bf00fe090c1a082ef036e063c56241e583ca2bec3ef41e5849209343d441818302079210ac45f0f3a0a3c571413b8276237a0f6c86b150a21020f5c0f704cd06ce09e814a8083010440a82490fce093c13a87cc828b008c35181b2827f008c351893a80df08940bd404190be01041808865093217d426582b5008304fc0a2830110ca01bc3ff80410c6a1404414807309fe218c2fa8559043607b44fd85771222082445b80550aae179a0a2c30110ca13fc46988628283149c1cc85a480df217c27e850300de217209fc4fd10b901ae09f814113a901061808041102a126c432824912861f9a020c1eb008201ac1d583870b0d01ae0f58863028a1f9c18088650bee092c12687cd0f6205bc03584c708220d820f5c041042a07ac2ca85970bf2157c46e88b708e205b416f84c9050308240aa83ab001508560a287e7065a20a42e38758814f086c48740598792168201fc03f0a4d01060f5804100b2218c05385f9042a0a0435a84bd0b3e0b7a140c21500b2218c2fc80410562179c46e816d05b9085602c8863116e0f1c2af8280814f17e405388b708de0f1c2af84c905a6169a053c5f9014e1ad446e859f1321029e2fc82b10bce1abc46e4059860221942fb80a7028a1f9c125824d0f9a1ec40358214807f07340e4805900160d4439c803e814f029c0f5c30110c9029e0a287e7014e01040b7862d07860be2020c1450fce07ac125824d10ca1f343d885f705760104431806b042a0ef41b0406b8bee11ac238890b08de0a5c035421592fa0d82020c5f704360f045168041054d081615b821482ff000c1ce4145860205120b8c0211219051643286d510ba1414432894310c503a62fb88c7116608140f9856880df1e543e6405785760b640b8814500de05fc12340118d1e11a415980570bf203a4261816705e20b4410c81a50022091a10cc8e104310bc6347821b05b60aec1788a9880af05bc206805716750d862858828865b140442f430186021f34196850910b90cb6196830183d609d613a879510b909d627e885e841f00c409cc40f027227fa0f5c7e70492092c12687cd0f62083c40a82f90373103c13a81b902c607aa17cc85f0a0220a2107c2f9041e217a17cc249102a092c3e6824d0f62018424d420f8602212c41d85cd10b6083c1b0886105f2135c1aa86ff161a219a1b0c5cd0ef6216c42583610d421c9c27e84ff05ee2174042886286c31bc437f85d5046608b44a9869d0c4a13d445d886686ab1a842db822f12a50cb63e682530f62093c12588150fce1434287886300ee20a20e1c0a901b902de1fb83f3016e0c4c59c41018b721afc37886ff12da12b42e885d502020da40e142178626085a18ec79506072b2c5b942ed82de09fc15a82dd0bf20872174c24f0f2a1f4a16bc31108160f2415c8343032a00da15cc40b0efe27a2159c3c707820aec23642b18ac2242a153c21b15a90a7616c859d05b907860ca89ea82cb11340f0413b918a266a085c1650192038a076c4850df219942f782fb0afa108c09d81dc810f021c08580ec83bf1bfc0ef8702819b033413141ab8dfa19d437f86a108820f9c085842282970ab417d814a82330e3408c83fe82ff05fc0d5428b8ab62c1a13ec3990a5509d605b89f284e7046c04d4139806a04e41c241b9806a044400581a703720154186834306f60fca0f5c0c9136d044601a827300aa01fc18181b9034a2b1408841b9836e07ac0dc4273861a0eec1a1425d8e6a2bc4253814901c5077e350892903bd096e095839484b3055433c421980d20fda0a3c8dd0bce251410c814683cf0c4c0f3423585ae28a2114cad70fe908162fb88f68057065c015895483cf156c27740b383ce02cc310835d01221e740e48a5903ea18720f3c1e7016507ee06385d0830703fc03783b704c62a8c07a82a6816703fc0598abb05820eda059c0b302aa054c21481f7012102ce038836102aa03fc13480b30306054c0aa824683ef03fc13183b706ae2a3407a805483cf005416080ff1659078e05f843283bf1b04040415d873e0572013c2370375001e14782da8003009c000800683bb009c000867a83b700041c540d9804e000406c41d580022d7a004c0270011070e000827c8317000423d41898002009c4e44187804e0faa080c027020105f6013860682f7009c3054179804e180a0a5c02700022282094c027000211e208cc001004e189a08bc0270002184a086c0010c3d03ce01382ec81df161438540eb902e0c7440940e7804e08a2072cb2f0e761f42058c5031101027e3518054812707ec2a2407d82de147203cc28b0a79009e013875a80ef2c6c5018a048057156c4c24027804e1d3a014c7a1039e079a013c76700ee1d441eb8029004e00ac24a84090d4e1aac34f86ed0d920f343af84ff0a02140c27e87610e961cfc3ab8547124a) (ReplayFast.packedGroup 6 0x32407583e1079e01cc37f89291296203c02e8275027606941234073902e2c3440e8b13010a063c039828b13560c2418783730ada2c240f189ed008101ce589818f010a15640648b6302c2017c584841301be0a3409585e480bf0c14054898a80bb01740a88b0e80bb084401a810b07921b6c2f980730015007e3a08211006a2ba400f805d00be042c1e486db0be61154039c3a9074e16843428b37098615242b4405f8fbe1d0400f8ae900ba29043f489710fca017c041871303fa01cc3f187ef079e25fc34083ef0dfe023c49480db09cd017e3f287e912e21f7c01a87dd0452171415586ff0e0624a436084fd0fd607f43f184d313aa0c6c0608341136e0ebc4c0405d8fea1f9420787e3079e1f7c20887e900ba1c4c067858b06561d0402f87ef06b225fc34083ef0e2a1bfc381808f0d4224a436084e7010613f40ad831f01b61f74113817d02f218fc31980c5014a12340ac83e9088e0db206dc559063e084412a80e702ee13ac58d84ed060a0a345b1818103d5017e3ef874100be020c039c549006a2c4c0428b1b031e0c141468b63158a1794054812701b9017e2a487e5081e1f8c3ef841100ba08a437f892913aa020c0608b13163601cc0c788a916c602a402f401f8fbe288c520801f0822103c3f480f50fc9007e00f8a410fbe036c3ee80ef0556010446f87e4803f007c52087df14461d041088ae901c21fa404187e50a8e244c07ac2cb0fc5036e00f8a410fbe288c0028741006a036c3f487e504ba25c416588bb12121f8c2b682c7059223c404889a50081036e00f8a410e82084401a810b07921b6c06d87e508aa2cdc19383a701ea0aa446f8aab008103be00f8741042200d4077822908fe017408583c90db611541a1832707420d3c5548457063103be51180050fbe2ba437e80e10dda1fa44a38449086e020c4f487e281c3036c3a087df04a21e9457486ff0dfa1c1435086ed0c2e14043f080350822042c22a83bd0fbe09443d284110e8200d400f87e51446290439a898706820bdc19383a101de22bc56280e1013a02b447387e281eb1cc456280e1015a1072077c7df0fba29bc53f82ab04da10dc29884c3098a17f40ab85a5041a0b3206dc7410fbe09443d28ae90a021f8401a84110216057422a401f803e1f7c51182510f4a2ba406d8a40803f03bc36c801e81df2ba40778896803f1f943ef8ae90e82010412887a50fea27b437f850112521f8401a841113360c6c00f889681df1f7c51182510f4a2ba43a08a4101b6284401a86db079210442308343093e0e841d48b3714a210bc262811b00aa0c3c5a540db8fca1fa416587e30a02020c0fe87e0815f01540578a4681671c9427e872881231fcc21d87e8810713f412487ea808713f43da403f87f627fc18b402f8fd613f43f6402989fa21aa012c03508221182002c005145d004e01f8528800b00143bd400f822e1b5a002c1a9000a003c05f81cf002614bc059811e802706a400280ff0b0a004c2dc858e802700140d4800f017e03fc07d8083004a04840094025800a06a407f8585142d004e569876900aa002c4f88206801f06a400280db001e2b942dc81a9000a036c07d8083152e23cc50b400f90f616e443e4005800a00942dc835d008610ca002c1a901220014100800f0352001410085b90085001600985b9005200145204029812206a413f828705120d5c01488b903c5004e04881a90026208412882490f7a1fcc077802f0641004e04881a9051e0d5c4578012805f06a404880ef0d1600bc005800f163903be4578a8d01670d6c51b4091835202441ad85250a4209a451882c10015024621a81a901220eac2a181e314a21e74140826315e2026c10585b9000a26e441180ab04a21efa048c1c904ce07d4296402586ba00942194083835203ec2158083012202fa041c42b035203fc0e788af0a5a161407c8a16801f00940d4800f017e10ac457400f83520094041812d0256118c35c805f001e20845628a4a810706a404181cf071d020e0128013104209443de820b010500960d4835d004a03ec048c0ff01de06a401280db142d009642b835d002a10dc0d485ad00262364410847f004a02cc0aa814902a6211c128826303061ef408a82f50636186404e824f01ba1f640488afd006a2cca012c8d9035200940f4842714a203d4253402594aa294454f8025039207d4104826481b703fc07d835d02422ca41018055069a002a009c1a90026036c10a800e81b72c74219820507e1003e0d4800f056a06a445287f3049a2b143de400f83520d7446c80f502a6081409b800e802706a40fb82150026036a09bc1cd04060e0c55040db83ee06a404d80f5040a229406d40f591b203d424f813701f215aa009c1a90256082c46c8013114a0814140849f16dd082e0d480db01561ef41288821056a229206dc7f30496003406d818483ef06a4219835704020a3c1438a2281eb1dec4488a2515520f7c4488a2501b716b40d4877b01221614105800b11062aa419a409191060b0405980ff155e211c1318a8d076e11fc250815303ee03d442b809111e601541bf837b01b6139c35582470d920684293856d09f5036e18d8ab90dba0ce419e809b01b61052105c1cd057e082a09dc5030f8a00d40328275034a063c0db40658a061f141088035055210442078065054e1fdc41183bf102e))) (q (q (ReplayFast.packedGroup 6 0x170402d8559009200640bc86ff049e05ec08189251379040e49486a1036e15642db81530bca040c3c381308207156457e8b69020605520bdc795064625a20bcc1ab034d056e02d80890ab2019c48d811b16320c0a0a6c019102201240448109803e093c3ca87c88113022457340e1863e062c0bd81bf0af21a4c1a4408980f203842e1820d00b6162c0248019011221a441f88770872032e1e880e7014b1bfc37e87030d4219d436083e5084212b41738347066601ca044c08909fa21fa044c01900b6083407085c316a609441e8858b09a2082c21c85070492039c37f86fd0e06032c35085b70cea1b041f381e9084212b404483470772029431d869a81cf10e41e885c30bd617bc03881090af60b2407384af0c921afc35e86a1024b19d41f380870145038603c84cf041a016c024801916a609445b582090492258c2a98adb01c213f439288770f6a17044bf884f028a1bfc38183cf0d020d8c2af811b0d4224a42db86c11236139c047815b10060c7c113800902f22c541f440e180b6012400c887f0f6e17040a2803510a2157c08d83c5123617944ef80e109a61bfc18d8929067a07b4150814d01820554092898a841b082c2458049109e13f450e420b80922daa0dbc5e3124605620d9c11b036505f6474871e8093016c2f980490ab206dc3a081e5035a05f406d404980b6250c024805b128608260418ae882fb0f2402c8035082205f20dbc94300b706dc44982090f2a0c0c09f8563061e016a104c1ad113107a61e882fd087906ee2aa81e8801f003c2c041b7966606dc05e850b101e09243ca87e0836f207c05e82490f2a1fc2037c22300dd02de3ba8154815303e40098040803302a400c801e815302dc05481b681b7036c3f040b7816e09bc44940b7966611ac0db840d016d06de00c81e4835b0924024414f8082053c2c2852683570aac53c80e0834f295c070417593da17ac242884c829b01044e5813a820b12b4072c481090a216202fc48501c100e646d88df1099008e10c80548033017c1818019004600e43ca832b00a205d411583e1060606b4072825100f103963da84fd119501e60a88818807311cc01c841906e2086202fc02308e60064028823d017201e429e80e5031a0fec1b98307158a026c09280dd0362091c0a68711020a129c02f40e5804611cc05c81a7042e03920d3c30d07e900661c08943060600640cb820b04a2082200cc02300a2014c18180190356250c01c81bb036e069c10f420b92861eec011805100a6006428587aa8357250c29e82390606065c10482510355082640f85051031008e011853d047608e405d805503260c0a0ddc0390375081e2da82570845080e4ca8068840304740aa824083ef03e429641f58216149a0f9c1c914b208140908aa083df11fc02f41e983d2149a0f5c5270a9a07a607c8054802703fc2c2801283c717ac4ac84ac83b710fc0bb41d9806a0cec0f981ba83af24540b482830539073e01a83bd082226c439a89988387044402f4117822e017a0d9c0f900bd057e07d804081af00d4182816101ad04ce1b584ad09660bfc225813302bd06ae3da85050f7506a6115824b0019063e00286ed00ba17443f94183913a07f40c0c89902ff2bdc12684ff0f7505f61a083a908c1029e2fc80a682ef0f0408b84c8820f0bcc083410f8842043c2574173860a02540b0c1690385057618584ea82b3049c0ac4097878a025a0acc11b00a9055602f8a610081040e4e5895d020604ea0a9c4370bba1d5205ecb670fae143c4194065817a01945a340bd85ae0ae42ae89ea80bb08ac12687a700061ef2024c813003e1d0440d87df049a1ea4024815302aa203c01a86db08220f241a1846107520c9c37d805d166e0bdc411815d02b2058405e877f15bd0586408817306f10566208803502b20d0a0aec7a90792104401a8343092a05660ac8055061e2c3a0acc16b022a13120aac501103502a620680a882a70c6c36d829b1025054627e881a82970ad410e40139326004a027c04f1651052620d8476820b106c08240418866010209dc431008102fe05f8040826f117c020412b88c60102093c46700810486215804081f703ec02040ff81fe010208fc3530081046e2328040822f127c020411588ba0102088c35b0081042e1ae804081f30d5c02040f58b9a00144d040ef8b9a00142ea40eb8b72076a073c5c30295038651d8a5c81bf170c0d940cb87a206aa05ec40f022102a62f980ca8033102c00c407386ce0db2038c5c3055900762fb82ce80130074004402d805a07ba032c40f03b1012640f84ff15d1007e00f82491036007c12480490a02203a02fc42d008101260328245003e092444f8049003e1d0403281a5049209343d48071006a193c207881101d6204c27e881904860c141878b6300be02a4139404980ca1d040d38049003e092444f874100ca069400f8249049a1ea427e881904ea0542032c01f04921d0412687a901d6204c44f8211017a091c15480650016290403982c1000a288c0bf87f680cb1d0400f8249049a1ea405e8247113e00d4038864f00ca007c1248b0e817b227c1088035036e03240eb83bf161e00d40c78ac5064e02f200fc7df04a21e9406d87e1003e2ba206dc5010fd9007e00f8896818b10d402040738492206c124824d0f521d045208501101e01742078811161e) (ReplayFast.packedGroup 6 0x17ea08cc00f0bfd044e0078820821f003c3f94109801e1ef2081c00f108d03a6007888281cf003c43840db801e224206ac00f106903360078856817b003c15240b7801e0a8a055c00f10f50296002851a814700142eb40a1801e1f6204ac00f10150236002843b01d9021e23f80c480df0c7c03740678bf216142d085a30782019a03ec0cd0015019e109800a80530284000401b91262b6c5a9800f003600a443d8a1310d21fac03d887510fa001442788690e4a285407985eb09f213d425b402980ea2b9400d802f003e06a4126802900f613f4002844904361edc4288a1d00ce0f3c27186bd0dfa078a03dc005089208bc1168615028501d600788be80cf086c0ec401d8fc60074044401b80362b6a009c0fb11e6004a00dc02f003621d400e8b4880372b6c017801b003b06b40d489390db6013412c8404803700bc27e8af6803310dc0ed4005800a003e00780750daa01d400d801900ea003c03d816f00ce06a400e807d01b501ee033807080eb006403a807b001e17d40db8a090cee096c1c1814880f7003c14a85f50a7a1c640a34075801e00642fa84cd0eba019e00c800f0436003c2fa8067116e157c58185de80cf003c2fa81fe809f028c3f7402182ce0af417040198b1e003c4498021003224dc06a813f0322158c055830909d50066010889300ce003c00c8075010e21bc03d804f110e22041718a2b07dd013e2a7804f011a039c05b40878032224c0338b4d021e1d7403388930042006403a80a5010e1bfc28580bd12522d340878a3b0e061b04350800f019e138416289cf006a2d3c27f8b5d113221fc11083d3143a21440f683cf09ce030418d809502d2037404e83e905ee24c409940bd8a9e013c05e80e70c6a2d7205ec04f0ff202dc31a40878032224c0338b4d021e1d74033889300322d340878021001e273c0ac808714b628ec2f584ff143902de2a7804f01d2021e007854f0e9222dc14b829901f206ec5438a6714aa070a022c6e7095a12bc08c8045030d013e2a7800f010e056408d804e8033019c0078075003221bc422848507a202dc443807b07de220205bc0190fe20084449854f0496040c3eb401980ea00844498067003218d405e8109001e0a140a580b702d2066c467860109e60c3c0a4401980ea170c44984e100ce044c52d8b61090a17ac37f87030d4224a436084ff10820f4400c885082270084449854f02072d34073c00f139e00d44b384eb02e60c14562407580ea1fc40d480751126060c25140758796224c0c18b4c808f044c0c3402180421eec449800f00ea011c0de407595ea00864498067001e039c0818047126e03540108191033201d40ac804102760e8c57884a505762b3a03ac00f01ce040c49b802100ea224c06a81990322027402380670b8604840928485024e17ac28686ff0f921a844dd41278ade14343ea41258f66094c3e74121801e0a542a787490eda096c1ba8148821f003c03a80b701f603fc467860102b204840e281c7001602fc19389ac821314343e1410389fe2bdc44c40e982b2049c08d88a714860c542938a8714ce0eac2ed80c481cf224c11f8180809f07cc088804e81bf170c0ba40cb823e055205bc00f056a19aa052c06709fe21aa051c24d0f7102263d6824d0fc5021e00782850bca2bac0af81110a4608143354083816e0fda038cabf0019019e00786d51125016e28584ff105e00f40c0401b8036003a024c7e3079e1f92015c3d1134d006e07480d4803310e41d883e5090225bc1da82e500be0c92007c0890056016c0078a7b12422b9a007c05b0056152400781511032006c275831d12360dfc58c400f849e019c015851300b6162c02480190106003c3e789210415003e1e885c3090a10e400782ab04f2137c0a686fd06ce0ccc33a842105ce0e241a586910771003e21c848507a2170c00786ff0dfa1c0c35086750d82017c1f383e50842028c13b84ad05ce125c043400f887212141e885c300e2236c17d85eb01be0b240078391021d020e3e4892116a5019e02d802b0106019c00d80898092007a041c079014a020c052805b00561524127825109fa1f443da8145023603e40a78088814b012400f805b0056019c2a4824f04a21f4c3db814500a603e456d803506e21db2044c11b0a9206cc20b40678a92004c033811b0151019e345828d04c6099c16081c900160154088812702bd017e22381a280570224024802b003e1e5453d402b805628ec081805b0112162c024801900ce0f4405284850872007c065881d00be206c37f83ef0a061a840a182d50f89032e270824f01961e543ea40cb8872121406540a58092022440b801f049e1e543e7406782122042015c089009200ac00f806714f500ae12a810300b602242ac84e10b16012401583d102a610e4052881d10fe037c37f86a107ca093c17b801f16d21f5206fc439090a170c46d80df00e2192407386bd1351039e1e8869f0249029621c848507a2170c052848504be039c40d41538112012440b824f003e019c3e7402b8112016c02480191082140c28087c9104a00ac00f414d87a2236c21c88c28207022402d8103103a09243f78425049e1f52081c10309ae022440d824905d21fb2081c1030112016c0248a7b084a007a081c0490206007a098c81710262c3440d41038112040c40d87950a2d040e044814d02b6)) (q (ReplayFast.packedGroup 6 0x6a40d680610f6e1efc12681a9035a01842fc821b0012019c053804f000e017437e85010d521eac15481730b8d001e15a8006801309340d481ad00c2010a002c0050fda284400287ed00121fd427e87eb003e1e943f287e912e2043c389801b0622021402786d9161a1bfc38189290d8200a4019872b013500ce00f87e901a612bc048809a805301c41888085009e2c3437e86290dfe1b1c3d3802907ae00cc0958137122a078402a403389ae086c0db89e9009600cc18d833712e613ea019c311122614c448a80a5068a1b42014cb0d0e061b0437e86290dfe24a426b814507de100c20080c3011e089c06980e1087612ba00dc7e50fd225c40878713003e0b1402484150112112408081df125222ec27c8400801328443fa84fd0fd61fa400f82c503fa0cac3f28971021e1c4c2c580490fc6051422481010a061a8449487c10e4e254c201840105ca01cc04e80c109f223e40a54005803e093400d80090f5e1ecc3df87b71586122c126870d021200140278b0d0dfe1bf449486ed00ba03d41188165021a00a41eb809b079e0222014c3ef00de1002002c32b0916093438681090352138410d82c50b16151c4898089079e01ec22480f302f201f400287a68013006c27081a9049a007c0228009005220dc0d4824d058a011c38e882b01aa01ec22480330e5221444178a1d10fe03ac079832f11761ab428a814c806700cc37e80f08067112434f86ed01de08cc4a98501104d00a600f81a9003600241268045082600a42a3821b056a05042c280c902c6280407181b109d900a600d8009003e09340d4804501d9002600f824d0352006c022806b0012036c4428873109204bc4a7888b00f6135c09f813b0de21a74077823307cd002600f801b00d606a402681a10656093402284e10052059c06680e701d2040c098815f024a05d437f870309ae0fbc35086c70d8213ec111822f044a017c18f800907d100a60d48211003e01340d2801b139e01ac0e981a1006a0cac12680450436162c04382b50e3a075c01980290d7a1bf40ad837d01bd00ce1308aa3051e03fc01980be810f006c270824d003e0b142c580870e5221ac4288841143a20140ac807b01e605e40024087849a007c162858b010e1b1437e80950e422134400886d09ba20f40a2827109ae1aa42e486eb02d208c40518188812b062c04a80fd0cce04a434680ad09162c345448004815b214c41c84d7079a25fc1758590812b1ff45868806810f06ac001880114f2201c513807b07dd01ae0d4804d034a086c2c68035139e0934022858b0a8e01ac06d888510e621240978859129e021c07d802901ca1a9c35e89d509ce0414060831b075e035c19e408790b2036c0d28099101a0484001859101ca1a9c27b84e680d7151c0d4821b0b1a00d402689cf049a0114270806b0266059c06680e701d2040c0ba809504aa03ec21c80870dfe03cc2d981a2812b040c09981a50436026404a8121044210e407989ed031e13d448186bc80d7151c289832b049a06a402284e10436092c2c5806b0e5221ac4288841143a01ec22480f30a2222ec0c781790d961aec369817b0b0101ae0d482c50b1602b412a871d01f610fc01486a70dfa021c09e80df007221342bf806b03b900a634f817d005103ee07d8084815b151c0d4804d034a086c2c68035139e0264056822100061af437e812101be056c01c84f509f2213441e85e90299056e072843b031d04860fb811d00aa042c5628160815b151c27087170ffa200453c87fb02b601ec079816f0d7a063a022c2c5008a07f40568837008f0354415812100061a9c35e86fd0cce03c4428882f143a21fc45d81790af604a432084890662267402384b281e314044138b0d106102b60fe80450436151c042815d09da259c1898ac5015a06545b1865f03a203c42c2827d0365006e0d4824d003e006c56d81b916921eda0dbc1a5053d06ce2a385850b49001600186fd0d7a0ecc09a8004835706ac3f140258792104401286db006a0ea41af8b3700aa05ac0e740298d3e00a435b4121900a14043fc40a388a214dc05140fb861e0c141478abd155a03ec54780be804b0f2401240678bf2086c010806681db151c5828084811b140c28087c680cf151c033408783160b1404383d1090a03b409081790d76077409a84ae80fb0954162807d031e023435d41ab8206000c3fd40878a8e01f615a801300fa09a42b68525010e049a03ec013151a14a429381eb03ea0734088828300f904c6074816712fe049207bc13110390356074850101a9026e4898b1b122a03ec55e4045856a075c4b3815d158a02b404d84eb01ee0c4c5b14005800a0112070c00501c1069e0028206831f00140f1400f801e063a02ec00f00b9061600781848123003c04841a3800a0d52076c00501d9066e00288f0833300140fd4191801e16ba0c5c0050af9061e002849c8303003c3c6412f801e04ba0bdc00507f105e600282fa82eb003c5274173801e2d620b7c005126505a6002827a82cf003c50f415f801e28fa0adc00f14a505660078a6a82a700145194151801e12fa0a7c00f1471053600284b6829700142584149800a123a0a3c0050cd904d60028134828b001438a4143800a1b9a079c00501e504fe00285b6827700143124133801e1cca093c0050bd504960078888824300142f7411b801e) (q (ReplayFast.packedGroup 6 0xa2004c00d00060024006c001001d002600489628017002c01a81e7122a004400b4003800a003400081710005002600280150032003400082b5121a018c12381af05b60b644c184c1001100060008893006e001e003801e800708ec0014019923e000a00bca450005005638c8002802725dc00140118176000a006c27f0005002e0cb80028003002c00080370039002e002800100062c6c58c400192c6004c56d80010382000a000cadb0006002c00881390656162c0678b530166000444d86a70dfa2b9c015803901be12540c3839703f2003406c400b8016004e03a80aa8017000c00581c115b5002e56d8003002204e41088b531136005457381190016004c0cc4015942613f40ac40138dd61be45b582cb01ed002e0028013002a098c15482c1001616141df81110b420314020853108fe0e4a00ac003000a09ac14383c5000a004c2a580f90152168406284370ada11fc4ad40118006001413f8011119a0bb40018017000a09fc00888cd0029005e0018011000a09fc46680230039005608d800304fe0ad416d8093155900460248962800f13fc4f04005800e00440028015007a278200ac03d110100460018795000f224c002c005000e004453d80150006005c1818963003a140c4a88a030792104458d87c50f86015404f80b502d604b404584c5158a11fc4ba85310c55005e3e9824f103500460028019002213f401b80168033000c00381c1006e2b6a00bc7b504a22062008c7b704a2206a003c005000e004400ac113049e0282008c005000e29ec4b48011002a093c281881a802b1f143e782cb0f9100460018303017214f411e81f1030202dc091801103fa271401d804501b9004600183030a7a08f40c0814f01721b7c00a803e800f000c003801101d1001e0028007000600143ca8adb041e003e03c82510085001e01b80070de21bac49486f915ce0544006886b10822144165881a801b13f427c8b2a800f003427e800e800b000c00280e9000e042412980a100231e5427e80aa800f001406a8023000600c44b14005800e00740038005005e258a003c0030f2a00140038ae700061e5410d801900222b6c4bd856d002e13f441f819d109d005e420819d10a1004600187950022102c56d400780060014003879515cd001e00187950436006456d85f9002e171c2b6801b086e001c016401b802e15b42e385f900360ddc0108935022e0aea010c26b131e1bac37c81ef024d006e012806d00050016002896300520072002c0030f2a2b9c001800500361e5402482c516d6039421d80210166040444d80430d4224a448080d10d6e2d4a010c0030d1e1c6400d879501ca10ec44d8adb07ae0f1401084cf018e06640a383ad13121bac56486fd0cca069c01c40218876086c4798047057616942b680df12b61c0c13586c10ae618c200dc0270066008400d801c8067258c013c0030f2a2dac001879515ce000c3ca8adb00061e540248027082a00cc44d804d01f2012a026c48b009e1bc437586f50d4224a437c86c11176116422480808097014c10d854b03ee047404c81b48067000c3ca8049004e105410d82910066013c37a86c1009a041c1508339075e0efc15d804b05b1013e063819911da0cfc509403380060a443ca8027082a0134085811105420ca415d8339126a166c0c88032809b000c148823b03220552025c157096612d42458a6c804f000c3478137004e10640418aa6804f000c347813704360c341fd83f3009608dc01381b5066e0694034811f05e9012e001868f026e0c341fd80cb04050126001803115b5011e1df85830b49010e02187b68067000c1488239006606340c980ae805300a400d404587f60c2c562403d8006140c27f8b64806f1e540014035924a000a019c00302160802017c00305661e540118037005e014414981cb08da0c1415d8327067900be0018795004600dc15985f9122a08d402c85ab061e084c19e8085033d00a60018719168d009600185f900a205b408a846d02ee0aea00dc023082a00dc04b8003004600dc14882351452072c182834300fe006c275402380ee000a010c0030e32245411a8313026e244c553401f81621f5a00ec08d105e143c3e9401b8b3e015a00cc003056617e40108531018e16142d3400f94262922006c86b15822392004c003032606343bf8022800b08ac001c0051132000c0d6400785522ad2001c00d00061fb40d48007000a016c004400d89fe001e00287f1035200143f88003049a1eec004803d1699000e0028899000a05fc001800503522262001c005113200145b0800700060024002858f169a09542708005058a07f438e844900f60034394888110a22874079845302a605240bc895303ba08cc09a819a801b112400284ff0e5e286c42a80f3117613e427a814c80070024002858f019e00340fe800316c100360028b4c800722545ae844900061a9435386bd0dfa1bc40a1866702a61a8415783d503aa07b44f28b50801300144494007830a001600280090fea1fb4006807103ca086c2fc801b00ce029c0278007001e1aa415482e105b605cc0b680bd0b8e11d2007c1e500e2086c2fc80a7000e043c37e85010fc201942e3801d0a6224540b9800f02da006415d400d80121fb4002800d0e82006c0128a1080370024017400d80121fb400280610a060032004c005049a) (ReplayFast.packedGroup 1 0xc00280010605001601b80088007000c0048005169a060c0034005801a0024000800500160c0a006c009000a004c003801d00ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434271 : (runProg 6 (evenMask 217) (s2434271,get4 s2434271 0) p2434271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h58 h60 h64 h91 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R u28 Z1375 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2434271 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u71 Z1150 71),(R (R Z2191 u44 44) u59 59),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4154 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1509,Z2383,Z3619⟩,⟨Z625,Z1720,(R u60 (R u52 Z2655 52) 60),Z3884⟩,⟨(R u65 Z824 65),(R u70 Z1950 70),Z2829,Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4100,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1223 57),Z2297,Z3376⟩,⟨Z437,Z1530,Z2412,Z3710⟩,⟨(R u70 Z668 70),Z1763,Z2729,Z3923⟩,⟨Z898,(R u71 Z1997 71),(R Z2906 u116 116),(R Z4014 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4117 u115 115),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1321 u92 92) u122 122),Z2336,Z3425⟩,⟨Z474,(R u91 Z1572 91),Z2480,Z3762⟩,⟨(R u7 Z706 7),(R Z1850 u116 116),Z2770,Z3946⟩,⟨Z1022,Z2045,(R u57 Z3116 57),Z4032⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4135,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1476 u89 89) u125 125),Z2361,Z3521⟩,⟨(R Z577 u92 92),(R Z1638 u92 92),Z2541,Z3837⟩,⟨Z766,(R Z1901 u69 69),Z2794,Z3971⟩,⟨(R u6 Z1077 6),Z2117,(R (R Z3206 u122 122) u125 125),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1156 71),(R Z2196 u59 59),Z3320⟩,⟨⟨(R u1 Z376 1),Z4160,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1513,Z2387,Z3641⟩,⟨(R u6 Z635 6),Z1725,(R u60 (R u52 Z2662 52) 60),Z3900⟩,⟨Z854,(R u7 Z1962 7),(R (R Z2858 u115 115) u127 127),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1237 u27 27),Z2306,Z3384⟩,⟨Z448,Z1534,(R (R Z2434 u107 107) u127 127),Z3719⟩,⟨(R u70 Z676 70),(R (R Z1798 u107 107) u115 115),(R (R Z2748 u113 113) u125 125),(R Z3927 u115 115)⟩,⟨(R u91 Z935 91),(R u71 Z2003 71),(R Z2910 u116 116),Z4019⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4122 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u60 (R u28 Z1388 28) 60),Z2341,Z3443⟩,⟨(R u91 Z506 91),(R u28 Z1593 28),Z2485,Z3789⟩,⟨(R u71 Z721 71),(R Z1874 u5 5),Z2781,Z3954⟩,⟨Z1039,Z2054,(R u57 Z3123 57),Z4037⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4140,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1480 u89 89) u125 125),Z2366,Z3564⟩,⟨Z590,(R u1 Z1650 1),Z2586,Z3868⟩,⟨Z777,(R u6 Z1921 6),Z2804,(R Z3978 u127 127)⟩,⟨(R u70 Z1093 70),(R (R Z2141 u44 44) u58 58),Z3231,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,Z2267,Z3327⟩,⟨⟨(R u1 Z383 1),(R Z4167 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1518,Z2392,Z3661⟩,⟨(R u6 Z647 6),Z1733,(R u52 Z2670 52),Z3906⟩,⟨Z880,(R u7 Z1974 7),(R Z2883 u64 64),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1275,(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨Z454,Z1550,(R Z2459 u64 64),Z3735⟩,⟨Z686,(R u52 Z1805 52),Z2753,Z3932⟩,⟨Z980,Z2019,(R u57 Z2926 57),Z4023⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4126 u107 107) u115 115),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u60 (R u28 Z1394 28) 60),Z2346,Z3470⟩,⟨(R u28 Z530 28),Z1616,(R u57 Z2493 57),Z3817⟩,⟨(R u71 Z729 71),Z1881,Z2785,Z3961⟩,⟨(R Z1051 u69 69),(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64),Z4041⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4145,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1488,Z2371,Z3591⟩,⟨Z607,(R u65 Z1673 65),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3876⟩,⟨Z787,(R u70 Z1935 70),Z2811,Z3982⟩,⟨(R u70 Z1100 70),Z2161,(R (R Z3236 u59 59) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4095,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1204,(R (R Z2274 u107 107) u124 124),Z3341⟩,⟨(R u65 Z405 65),Z1523,Z2398,Z3690⟩,⟨(R u6 Z653 6),Z1744,Z2707,Z3914⟩,⟨Z889,(R u71 Z1988 71),Z2893,Z4008⟩⟩,⟨⟨⟨Z189,(R Z4113 u107 107),Z189,Z189⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2330,Z3417⟩,⟨Z463,Z1563,Z2467,Z3756⟩,⟨(R u7 Z697 7),(R Z1846 u116 116),Z2762,Z3940⟩,⟨(R (R Z1002 u92 92) u116 116),Z2034,(R u57 Z3106 57),Z4027⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z4131 u107 107) u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1450,Z2357,Z3489⟩,⟨Z566,(R Z1634 u92 92),(R u57 Z2502 57),Z3829⟩,⟨Z749,Z1890,Z2790,Z3966⟩,⟨(R u6 Z1063 6),(R u57 Z2078 57),(R (R Z3184 u58 58) u64 64),Z4046⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4149,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1499,Z2379,Z3606⟩,⟨Z613,Z1695,(R u52 Z2600 52),Z3880⟩,⟨(R u1 Z798 1),(R u70 Z1944 70),Z2819,Z3989⟩,⟨(R u7 Z1130 7),(R (R Z2167 u105 105) u122 122),Z3310,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4083,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1152 71),(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨⟨Z368,(R Z4156 u115 115),Z368,Z368⟩,Z1510,Z2384,Z3620⟩,⟨(R Z627 u69 69),Z1721,(R u60 (R u52 Z2656 52) 60),Z3885⟩,⟨(R u65 Z830 65),(R u70 Z1951 70),Z2835,Z3994⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4101 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1225 57),Z2299,Z3378⟩,⟨Z440,Z1531,(R (R Z2429 u107 107) u127 127),Z3713⟩,⟨(R u70 Z670 70),Z1768,Z2736,Z3924⟩,⟨Z925,(R u71 Z1999 71),(R Z2907 u116 116),Z4015⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4118,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u91 Z1365 91),Z2337,Z3427⟩,⟨Z481,(R Z1584 u127 127),Z2482,Z3763⟩,⟨(R u71 Z714 71),(R Z1851 u116 116),Z2771,Z3947⟩,⟨(R Z1027 u5 5),Z2048,(R u57 Z3117 57),Z4034⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4136,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1477 u89 89) u125 125),Z2362,Z3524⟩,⟨(R Z578 u92 92),(R Z1639 u92 92),Z2547,Z3854⟩,⟨Z771,Z1905,Z2796,Z3972⟩,⟨(R u70 Z1086 70),Z2124,(R (R Z3207 u122 122) u125 125),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2260,Z3321⟩,⟨⟨(R u1 Z377 1),(R Z4161 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1514,Z2388,Z3642⟩,⟨(R u6 Z638 6),Z1727,(R u60 (R u52 Z2664 52) 60),Z3902⟩,⟨Z868,(R u7 Z1965 7),Z2859,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1269,Z2311,Z3385⟩,⟨Z450,Z1538,Z2435,Z3721⟩,⟨(R u70 Z677 70),Z1799,(R Z2750 u125 125),(R Z3928 u115 115)⟩,⟨(R Z947 u115 115),(R u71 Z2004 71),(R Z2911 u116 116),Z4020⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4123 u107 107),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u60 (R u28 Z1390 28) 60),Z2342,Z3445⟩,⟨(R u91 Z512 91),(R u28 Z1599 28),Z2486,Z3793⟩,⟨(R u71 Z723 71),(R Z1875 u5 5),Z2782,Z3955⟩,⟨Z1043,Z2059,(R u57 Z3124 57),(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4141 u115 115),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1481,Z2367,Z3566⟩,⟨Z599,(R u1 Z1655 1),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3873⟩,⟨Z778,(R u6 Z1923 6),Z2805,Z3979⟩,⟨(R u70 Z1095 70),Z2154,(R (R Z3232 u59 59) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4092 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,(R (R Z2270 u107 107) u124 124),Z3328⟩,⟨(R u1 Z386 1),Z1519,Z2393,Z3665⟩,⟨(R u6 Z648 6),Z1736,Z2700,Z3907⟩,⟨Z882,(R u7 Z1976 7),Z2887,(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4109,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1281 28),(R (R Z2327 u105 105) u125 125),Z3412⟩,⟨Z457,(R Z1555 u27 27),(R (R Z2460 u44 44) u64 64),Z3737⟩,⟨(R u7 Z691 7),(R u52 Z1811 52),Z2755,Z3935⟩,⟨(R Z998 u92 92),Z2022,(R u57 Z2927 57),Z4024⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4127 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u60 (R u28 Z1395 28) 60),Z2348,Z3472⟩,⟨(R u28 Z533 28),Z1627,(R u57 Z2496 57),Z3818⟩,⟨(R u71 Z730 71),Z1883,Z2786,Z3963⟩,⟨(R Z1053 u69 69),(R u57 Z2072 57),(R (R Z3180 u58 58) u64 64),(R Z4042 u115 115)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4146 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1490,Z2372,Z3593⟩,⟨Z609,(R u65 Z1679 65),(R (R Z2592 u113 113) u122 122),Z3877⟩,⟨Z789,(R u70 Z1938 70),Z2814,Z3983⟩,⟨(R u70 Z1102 70),(R (R Z2164 u105 105) u122 122),Z3304,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4096 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1207,Z2276,Z3372⟩,⟨(R (R Z417 u89 89) u105 105),Z1525,Z2399,Z3696⟩,⟨(R u70 Z661 70),Z1746,Z2721,Z3917⟩,⟨Z892,(R u71 Z1991 71),Z2899,Z4011⟩⟩,⟨⟨⟨Z190,Z4114,Z190,Z190⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2332,Z3420⟩,⟨Z466,(R u91 Z1565 91),Z2468,Z3758⟩,⟨(R u7 Z700 7),Z1847,Z2764,Z3942⟩,⟨(R (R Z1003 u92 92) u116 116),Z2038,(R u57 Z3110 57),Z4028⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4132,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1451,Z2358,Z3491⟩,⟨Z568,(R Z1635 u92 92),(R u57 Z2503 57),Z3830⟩,⟨Z755,Z1892,Z2791,(R Z3967 u115 115)⟩,⟨(R u6 Z1067 6),(R u57 Z2080 57),Z3198,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4151,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1500,Z2380,Z3610⟩,⟨Z616,Z1707,(R Z2620 u59 59),Z3881⟩,⟨(R u1 Z802 1),(R u70 Z1946 70),Z2820,Z3990⟩,⟨(R u71 Z1139 71),(R (R Z2168 u105 105) u122 122),(R (R Z3311 u124 124) u127 127),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4084 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1153 71),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨(R u1 Z370 1),(R (R Z4157 u115 115) u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1511,Z2385,Z3632⟩,⟨(R Z630 u69 69),Z1722,(R u60 (R u52 Z2658 52) 60),Z3886⟩,⟨(R (R Z840 u89 89) u113 113),Z1952,Z2836,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4102,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1226 57),Z2301,Z3380⟩,⟨Z442,Z1532,(R (R Z2431 u107 107) u127 127),Z3716⟩,⟨(R u70 Z673 70),Z1769,Z2742,Z3925⟩,⟨(R u91 Z926 91),(R u71 Z2000 71),(R Z2908 u116 116),Z4016⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4119,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u123 (R u91 Z1368 91) 123),Z2339,Z3428⟩,⟨(R Z495 u27 27),Z1587,Z2483,Z3786⟩,⟨(R u71 Z717 71),Z1852,Z2776,Z3948⟩,⟨Z1032,Z2049,(R u57 Z3118 57),Z4035⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4138,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1478 u125 125),Z2363,Z3559⟩,⟨(R Z579 u92 92),(R u1 Z1644 1),Z2548,Z3861⟩,⟨Z772,(R u6 Z1915 6),Z2797,Z3975⟩,⟨(R u70 Z1089 70),(R (R Z2138 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),(R Z4053 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4089 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1163,Z2262,Z3323⟩,⟨⟨(R u1 Z379 1),Z4163,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1516,Z2389,Z3645⟩,⟨(R u6 Z642 6),Z1730,(R u60 (R u52 Z2665 52) 60),Z3903⟩,⟨Z873,(R u7 Z1967 7),(R u52 Z2860 52),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1270 28),(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨Z451,Z1544,(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨(R u70 Z679 70),Z1800,(R (R Z2751 u113 113) u125 125),Z3929⟩,⟨Z951,Z2005,(R u57 Z2923 57),Z4021⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4124 u107 107),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u60 (R u28 Z1391 28) 60),Z2343,Z3446⟩,⟨(R Z522 u107 107),(R Z1611 u64 64),Z2487,Z3803⟩,⟨(R u71 Z726 71),Z1879,Z2783,Z3957⟩,⟨Z1045,Z2061,Z3158,Z4039⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4142,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1485,Z2368,Z3570⟩,⟨(R Z601 u5 5),(R u1 Z1656 1),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3874⟩,⟨Z781,(R u6 Z1924 6),Z2806,Z3980⟩,⟨(R u70 Z1097 70),Z2156,(R (R Z3233 u59 59) u64 64),(R Z4057 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4093,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,(R (R Z2272 u107 107) u124 124),Z3337⟩,⟨(R u65 Z396 65),Z1520,Z2394,Z3666⟩,⟨(R u6 Z650 6),Z1741,Z2701,Z3908⟩,⟨Z884,(R u7 Z1977 7),Z2888,(R Z4004 u115 115)⟩⟩,⟨⟨⟨Z187,Z4111,Z187,Z187⟩,(R Z1294 u58 58),(R (R Z2328 u105 105) u125 125),Z3413⟩,⟨Z459,(R u91 Z1561 91),(R (R Z2461 u44 44) u64 64),Z3739⟩,⟨(R u7 Z694 7),Z1827,Z2758,(R Z3938 u127 127)⟩,⟨(R (R Z999 u92 92) u116 116),Z2028,(R u57 Z2928 57),Z4025⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4128 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1428,Z2351,Z3473⟩,⟨Z554,Z1628,(R u57 Z2497 57),Z3823⟩,⟨(R u71 Z732 71),Z1884,Z2787,Z3964⟩,⟨Z1057,(R u57 Z2074 57),(R (R Z3181 u58 58) u64 64),Z4043⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4147 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1491,Z2374,Z3596⟩,⟨Z610,(R (R Z1687 u105 105) u113 113),(R u52 Z2595 52),Z3878⟩,⟨Z791,(R u70 Z1940 70),Z2815,Z3984⟩,⟨(R u70 Z1103 70),(R Z2165 u105 105),Z3305,(R Z4062 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4097,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1212,Z2280,Z3373⟩,⟨Z421,Z1526,Z2401,Z3707⟩,⟨(R u70 Z664 70),Z1754,Z2722,Z3918⟩,⟨Z894,(R u71 Z1993 71),Z2900,Z4012⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4115,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2334,Z3422⟩,⟨Z469,(R u91 Z1566 91),Z2470,Z3759⟩,⟨(R u7 Z701 7),(R Z1848 u116 116),Z2767,Z3943⟩,⟨Z1004,Z2042,(R u57 Z3111 57),Z4030⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4133,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1453,Z2359,Z3495⟩,⟨(R Z574 u92 92),(R Z1636 u92 92),(R u57 Z2505 57),Z3833⟩,⟨Z758,Z1895,Z2792,(R Z3968 u115 115)⟩,⟨(R u6 Z1069 6),(R u57 Z2081 57),Z3200,Z4049⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4152 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1502,Z2381,Z3611⟩,⟨Z618,Z1710,(R u60 (R u52 Z2649 52) 60),Z3882⟩,⟨(R u1 Z811 1),(R u70 Z1947 70),Z2823,Z3991⟩,⟨(R u71 Z1144 71),(R Z2169 u122 122),(R (R Z3312 u124 124) u127 127),(R Z4080 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4085,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨⟨(R u1 Z373 1),Z4158,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1512,Z2386,Z3633⟩,⟨Z633,Z1724,(R u60 (R u52 Z2661 52) 60),Z3899⟩,⟨Z845,Z1958,(R (R Z2857 u115 115) u127 127),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4103 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1234 57),Z2304,Z3382⟩,⟨Z443,Z1533,(R (R Z2433 u107 107) u127 127),Z3718⟩,⟨(R u70 Z674 70),Z1773,(R (R Z2747 u113 113) u125 125),Z3926⟩,⟨(R u91 Z929 91),(R u71 Z2002 71),Z2909,Z4018⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4121,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R u91 (R Z1369 u89 89) 91) u92 92),Z2340,Z3441⟩,⟨(R u91 Z503 91),(R u28 Z1588 28),Z2484,Z3787⟩,⟨(R u71 Z720 71),Z1866,Z2780,Z3953⟩,⟨Z1035,Z2051,(R u57 Z3122 57),Z4036⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4139 u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1479 u89 89) u125 125),Z2365,Z3563⟩,⟨Z580,(R u1 Z1647 1),(R u52 Z2554 52),Z3866⟩,⟨Z775,(R u6 Z1918 6),Z2803,(R Z3977 u127 127)⟩,⟨(R u70 Z1091 70),(R (R Z2140 u44 44) u58 58),(R Z3210 u122 122),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4090,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1194,Z2264,Z3325⟩,⟨⟨(R u1 Z382 1),(R Z4164 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1517,Z2390,Z3651⟩,⟨(R u6 Z644 6),Z1731,(R u60 (R u52 Z2667 52) 60),Z3905⟩,⟨Z875,(R u7 Z1968 7),(R u52 Z2865 52),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4107 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u28 Z1272 28),(R Z2324 u105 105),Z3388⟩,⟨Z453,Z1549,(R (R Z2458 u44 44) u64 64),Z3733⟩,⟨Z682,(R u52 Z1802 52),(R (R Z2752 u113 113) u125 125),Z3931⟩,⟨Z978,Z2011,(R u57 Z2925 57),(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4125 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u60 (R u28 Z1393 28) 60),Z2345,Z3469⟩,⟨Z527,Z1615,(R u57 Z2490 57),Z3806⟩,⟨(R u71 Z727 71),Z1880,Z2784,(R Z3959 u107 107)⟩,⟨Z1048,(R u57 Z2067 57),Z3178,Z4040⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4143,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1487,Z2369,Z3589⟩,⟨(R Z602 u5 5),(R u65 Z1670 65),(R (R Z2590 u113 113) u116 116),Z3875⟩,⟨Z784,(R u6 Z1925 6),Z2808,Z3981⟩,⟨(R u70 Z1099 70),Z2158,(R (R Z3234 u59 59) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4094,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1202,(R (R Z2273 u107 107) u124 124),Z3339⟩,⟨(R u65 Z399 65),Z1522,Z2396,Z3689⟩,⟨(R u6 Z651 6),Z1742,Z2706,Z3911⟩,⟨Z886,(R u7 Z1978 7),Z2889,Z4007⟩⟩,⟨⟨⟨Z188,(R Z4112 u127 127),Z188,Z188⟩,Z1312,Z2329,Z3415⟩,⟨Z460,Z1562,Z2462,Z3746⟩,⟨(R u7 Z695 7),Z1834,Z2761,Z3939⟩,⟨(R (R Z1001 u92 92) u116 116),Z2033,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4026 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4130 u107 107),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1440,Z2356,Z3475⟩,⟨Z557,Z1629,(R u57 Z2499 57),Z3825⟩,⟨Z739,Z1886,Z2788,Z3965⟩,⟨(R u6 Z1060 6),(R u57 Z2076 57),(R Z3183 u58 58),Z4044⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4148,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1494,Z2377,Z3602⟩,⟨Z612,Z1693,(R u52 Z2597 52),Z3879⟩,⟨Z792,(R u70 Z1941 70),Z2817,Z3988⟩,⟨(R u7 Z1124 7),(R (R Z2166 u105 105) u122 122),Z3306,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4098,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1213,Z2283,Z3375⟩,⟨Z431,Z1529,Z2410,Z3708⟩,⟨(R u70 Z667 70),Z1760,Z2726,(R Z3919 u107 107)⟩,⟨Z896,(R u71 Z1994 71),Z2901,(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4116,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1320 u89 89) u122 122),Z2335,Z3424⟩,⟨Z472,(R u91 Z1571 91),Z2473,Z3760⟩,⟨(R u7 Z703 7),(R Z1849 u116 116),Z2768,Z3945⟩,⟨Z1019,Z2043,(R u57 Z3112 57),(R Z4031 u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4134 u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1462,Z2360,Z3519⟩,⟨(R Z576 u92 92),Z1637,(R u57 Z2506 57),Z3835⟩,⟨Z760,(R Z1900 u69 69),Z2793,Z3969⟩,⟨(R u6 Z1076 6),(R u57 Z2083 57),(R (R Z3205 u122 122) u125 125),Z4050⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4153 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1508,Z2382,Z3613⟩,⟨Z622,Z1716,(R u60 (R u52 Z2652 52) 60),Z3883⟩,⟨(R u65 Z821 65),(R u70 Z1949 70),Z2824,Z3992⟩,⟨(R u71 Z1148 71),Z2181,(R (R Z3313 u124 124) u127 127),Z4081⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434271 ok2434271)
