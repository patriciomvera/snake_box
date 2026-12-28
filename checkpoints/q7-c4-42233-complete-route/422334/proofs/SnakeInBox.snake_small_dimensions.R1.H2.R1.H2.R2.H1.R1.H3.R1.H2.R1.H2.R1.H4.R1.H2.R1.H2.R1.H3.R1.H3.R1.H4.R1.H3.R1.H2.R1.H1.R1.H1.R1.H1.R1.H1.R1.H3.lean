import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260687) (lf 286739) (lf 286739)) (lf 1433647) (lf 1026937276964864197) (lf 123709890961617)) (node (node (lf 1252030385236402194) (lf 3342663) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 99517816152213) (lf 6376005711) (lf 109412288176133265261609034)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 121510599237843) (lf 132507192090799)) (node (node (lf 125905692565667) (lf 131953878499386) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 53332555767885) (lf 15571026104))) (node (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (lf 12819226791) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 101715094462613) (lf 3490133) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 16040714439) (lf 62129722712141)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 53332287332377) (lf 62129856946225)) (node (node (lf 100067236438178) (lf 123158724870216) (lf 100067236438178) (lf 100067236438178)) (lf 11806208974138999439392) (lf 139103053766813) (lf 14020088513050138345532))) (node (node (node (lf 12013723795) (lf 3309873) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 10404224882845128286226) (lf 3539297) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543157) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 106113677910173) (lf 102266661453876) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 51133398212635) (lf 1085498367650955440)) (node (node (lf 102815948431523) (lf 1867876) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 53332690034719) (lf 14093884496544365527102))) (node (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 5436448837) (lf 16175145189)) (node (node (lf 4093878299) (lf 3309935) (lf 4093878299) (lf 4093878299)) (lf 94905178124558541550665770) (lf 14698586323) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 1490998) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 120410684874907) (lf 679987)) (node (node (lf 7315267629) (lf 128658162139236) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 1144037465621381278) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 13490512067) (lf 8302034753247350751392)) (node (node (lf 86871620378770) (lf 3457353) (lf 86871620378770) (lf 86871620378770)) (lf 103915996881045) (lf 6375989319) (lf 131407546245323)) (node (node (lf 2214846491) (lf 3391869) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 117112149942421) (lf 140203907735759)) (node (node (lf 125355869642914) (lf 116561118134336) (lf 125355869642914) (lf 125355869642914)) (lf 140200551833775) (lf 68725987057693) (lf 8389615707))) (node (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 128107668906181) (lf 107598382910851810972958756)) (node (node (lf 119307817394325) (lf 3391835) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552530086) (lf 53331750412361) (lf 59930565189677)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 15101272277) (lf 13577312605488242360368)) (node (node (lf 7046897713) (lf 138551887888456) (lf 7046897713) (lf 7046897713)) (lf 106115691389105) (lf 139103322218701) (lf 16980476124))) (node (node (node (lf 7748434236364146507923) (lf 3473717) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 129207314784459) (lf 16040648871)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 132506252353737) (lf 130307900350637)) (node (node (lf 123708011454623) (lf 1474612) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 104576584825608357357961242) (lf 958563)) (node (node (lf 129204361715875) (lf 2080894) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 69825364451359) (lf 17114710238))) (node (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 14027432139) (lf 16175145161)) (node (node (lf 6241394717) (lf 3441009) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 14698569875) (lf 1957999)) (node (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (lf 69823216672799) (lf 990912328639266970) (lf 8389566565)) (node (node (lf 90673421238059478307651620) (lf 131957099724906) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 117111478853827) (lf 53332690051105) (lf 3514795)))) (node (node (node (node (lf 1245321) (lf 3408153) (lf 1245321) (lf 1245321)) (lf 7449600047) (lf 1646665) (lf 1013430876934635680)) (node (node (lf 1253401) (lf 3260747) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 14027448523) (lf 130857723322570)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 121510330671253) (lf 16040943791)) (node (node (lf 3154436131) (lf 125357211287616) (lf 3154436131) (lf 3154436131)) (lf 9371810785588751548574) (lf 123709890978005) (lf 8523833403))) (node (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (lf 4362477613) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 35736342749209) (lf 119856968712216) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665325) (lf 14564368537) (lf 132507192074449)) (node (node (lf 10920940896786848186376) (lf 123159530176596) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 106115288670369) (lf 9298167940976811344076) (lf 139104060407996))) (node (node (node (lf 46731190509587) (lf 3408183) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 129207314768067) (lf 130857454583974)) (node (node (lf 120407194820755) (lf 3309929) (lf 120407194820755) (lf 120407194820755)) (lf 12953526455) (lf 1080987069898670280) (lf 132507057823949)) (node (node (lf 1008894837821505688) (lf 128654940913716) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298023808193998979228) (lf 122610379350219) (lf 974947)) (node (node (lf 1053937981860438178) (lf 131956025983066) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161633475) (lf 123710025195679) (lf 140203706269886))) (node (node (node (lf 117110136348821) (lf 3473729) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593337380) (lf 14027432133) (lf 16175145161)) (node (node (lf 10805813403) (lf 3539313) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 46734814781461) (lf 69826572574799)) (node (node (lf 6778298403) (lf 105565599039546) (lf 6778298403) (lf 6778298403)) (lf 106115691405471) (lf 53332555817037) (lf 7852564533)) (node (node (lf 15906218155) (lf 139654083887216) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 12986944728738600517712) (lf 3195149)))) (node (node (node (node (lf 1679517) (lf 3195163) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 99135754527527676485877768) (lf 7181459523)) (node (node (lf 48930482233365) (lf 3375445) (lf 48930482233365) (lf 48930482233365)) (lf 93696104730989123407855654) (lf 13893198023) (lf 130857655943338)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 990909030104334484) (lf 17114718383)) (node (node (lf 100617059360931) (lf 139650862661696) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 121510733455565) (lf 2072701))) (node (node (node (lf 10403094675) (lf 3260715) (lf 10403094675) (lf 10403094675)) (lf 11216124835161333678124) (lf 58829979623499) (lf 129757943210180)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 12396716465226540220488) (lf 68726792429613)) (node (node (lf 53330676293661) (lf 131951596797976) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 1008925627771322520) (lf 1085498367919587536)) (node (node (lf 58827831861283) (lf 138552693194836) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305052832) (lf 9298167940976408625308) (lf 69826438225983))) (node (node (node (lf 46732801155093) (lf 3522871) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 1679437) (lf 7584161893)) (node (node (lf 981871590655615122) (lf 3457387) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526425) (lf 5704933443) (lf 139104127590605)) (node (node (lf 2885984291) (lf 102266795671606) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 121510733373595) (lf 1007699)) (node (node (lf 3020251173) (lf 128657893703776) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 954862087519273109) (lf 3178821) (lf 954862087519273109) (lf 954862087519273109)) (lf 93091568025198314593222676) (lf 15906480325) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 7010609527555859234970) (lf 102762974726248130400632852) (lf 13503521126143666798638)) (node (node (lf 6778429477) (lf 119859250413626) (lf 6778429477) (lf 6778429477)) (lf 140200686117047) (lf 68725718605909) (lf 1900760)) (node (lf 12684992677) (lf 954875284611965122) (lf 12986944727638820388896) (lf 3326221))))) (node (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (lf 3288719403) (lf 1630279) (lf 123709890961569)) (node (node (lf 100615582834835) (lf 3375433) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447589) (lf 7449747535) (lf 109412288176133265261609002)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 119311307530437) (lf 17114734831)) (node (node (lf 125906229436579) (lf 138550948364346) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866551) (lf 68725987057749) (lf 15571026104))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (lf 16040452263) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 119307817394327) (lf 3539285) (lf 119307817394327) (lf 119307817394327)) (lf 105015642841255) (lf 16040845519) (lf 62129722712109)) (node (node (lf 12819095707) (lf 98966247473176) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 48933972287513) (lf 13577312605488510992464)) (node (node (lf 3288653861) (lf 125357748158536) (lf 3288653861) (lf 3288653861)) (lf 106115691421881) (lf 123709890928845) (lf 114852565098911132447113276))) (node (node (node (lf 14161207443) (lf 3375413) (lf 14161207443) (lf 14161207443)) (lf 105564995961004) (lf 120410416455883) (lf 16040927431)) (node (node (lf 10404368998033204142098) (lf 3195235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 123709085556937) (lf 132507057873069)) (node (node (lf 123705863954589) (lf 105565196386356) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 52232909905995) (lf 1085497268139327664)) (node (node (lf 129204227498147) (lf 1917034) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 69825498701903) (lf 14093884494345342271550))) (node (node (node (lf 117108257235091) (lf 3277117) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 6241787981) (lf 1908965)) (node (node (lf 6241361947) (lf 3342703) (lf 6241361947) (lf 6241361947)) (lf 94905178124558541550665754) (lf 14295916739) (lf 9298240007368015970476)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (lf 69823216705591) (lf 999920078253867210) (lf 111830139851395718072385586)) (node (node (lf 4094009381) (lf 131956697071716) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 1843297) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 13893181639) (lf 1013431976714764448)) (node (node (lf 100065759912082) (lf 3490121) (lf 100065759912082) (lf 100065759912082)) (lf 846777897163571364) (lf 7449731143) (lf 131407546245291)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 35738222026781) (lf 121510599237829) (lf 140203907735727)) (node (node (lf 125356406513826) (lf 1572928) (lf 125356406513826) (lf 125356406513826)) (lf 140200551833759) (lf 68725718556749) (lf 8389615675))) (node (node (node (lf 1695919) (lf 3375401) (lf 1695919) (lf 1695919)) (lf 4362477615) (lf 8560262142083443769540) (lf 107598678058756990325784612)) (node (node (lf 119309428007061) (lf 3440987) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552530070) (lf 62127843434569) (lf 68726792478797)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 123709622493337) (lf 13577312604388730732592)) (node (node (lf 10920940896786848202788) (lf 139651399532616) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 106115691323553) (lf 139103322218653) (lf 16980476092))) (node (node (node (lf 1220629) (lf 3506485) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 120410416439491) (lf 15973810374)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 1008921229322191048) (lf 139104127639757)) (node (node (lf 123708011454621) (lf 119858847760436) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 104576584816600607743361050) (lf 958547)) (node (node (lf 129205167055019) (lf 123159932829786) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 12913153249393756454942) (lf 17114710206))) (node (node (node (lf 99516339658901) (lf 3375425) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 13758980293) (lf 1908937)) (node (node (lf 6241361941) (lf 3457393) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 981901281160872082) (lf 69826572574827)) (node (node (lf 801734203301724323) (lf 131953610063926) (lf 801734203301724323) (lf 801734203301724323)) (lf 96114251527134608588390430) (lf 999919527894007962) (lf 8389566549)) (node (node (lf 11879686315) (lf 138554169589866) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 53332690018337) (lf 3547567)))) (node (node (node (node (lf 1638537) (lf 3424537) (lf 1638537) (lf 1638537)) (lf 11879702699) (lf 48933703852101) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3457359) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 14027448519) (lf 130857723322538)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 990910679573217476) (lf 140203773485263)) (node (node (lf 3691307043) (lf 128655746220096) (lf 3691307043) (lf 3691307043)) (lf 9371810785588751483038) (lf 123709890977997) (lf 8255266907))) (node (node (node (lf 1812127763) (lf 3506473) (lf 1812127763) (lf 1812127763)) (lf 7583703085) (lf 8560262142083443753096) (lf 130307766132901)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 15101272265) (lf 132507057856721)) (node (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 8265136760400524181660) (lf 2089087))) (node (node (node (lf 46732801122323) (lf 3424567) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 981897982156300482) (lf 15973531814)) (node (node (lf 120409073901723) (lf 3359083) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 1080987069898653896) (lf 132507057823917)) (node (node (lf 1008911880453079196) (lf 131953475846196) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1564735) (lf 122610379350171) (lf 974931)) (node (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 945866985711370435) (lf 140202833862863) (lf 3162371))) (node (node (node (lf 810733705035423890) (lf 3506497) (lf 810733705035423890) (lf 810733705035423890)) (lf 93091568025198314593337364) (lf 14832771277) (lf 1925227)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 48933972254741) (lf 69826572574767)) (node (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 68725987057755) (lf 7852433461)) (node (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 12986944728738600517664) (lf 3244301)))) (node (node (node (node (lf 1679533) (lf 3244315) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 99135754527527676485861384) (lf 7181459491)) (node (node (lf 84628054252200188107210772) (lf 3391829) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855638) (lf 14966972619) (lf 1941613)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 990910679573102740) (lf 9372026984762365821102)) (node (node (lf 11745419427) (lf 116561655005256) (lf 11745419427) (lf 11745419427)) (lf 11806208975238779568176) (lf 139103053766869) (lf 14020088513050675347548))) (node (node (node (lf 12013707411) (lf 3309867) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 58829979639883) (lf 129757943210148)) (node (node (lf 50031738724379) (lf 3473761) (lf 50031738724379) (lf 50031738724379)) (lf 4362543159) (lf 123709085573325) (lf 110016382146554406048989228)) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138605) (lf 1794139) (lf 1085498367919587504)) (node (node (lf 10994520702001000833058) (lf 139652204838996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194036617376) (lf 1826911) (lf 14093884496544902529118))) (node (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 5436448843) (lf 7047258185)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 864792845495992472) (lf 5704933395) (lf 139104127590573)) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (lf 35738356211743) (lf 122610245066955) (lf 1007667)) (node (node (lf 7315234859) (lf 131956428636256) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 1144037465621479630) (lf 3227907))) (node (node (node (lf 30238247673875) (lf 3227973) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447603) (lf 15906611405) (lf 59930564976683)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 102762974708232082422267924) (lf 16175194347)) (node (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 51133398294557) (lf 1900728)) (node (lf 15906218149) (lf 1026932878649893058) (lf 123710025179345) (lf 3162383))))) (node (node (node (node (node (lf 141841429446674) (lf 3326223) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 179225630400578) (lf 123709622460577)) (node (node (lf 100615985504407) (lf 3408201) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 6375989323) (lf 109411845445267746617638954)) (node (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 119311307530389) (lf 16175194319)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 53332555767837) (lf 8523849851))) (node (node (node (lf 148439304618014) (lf 3277089) (lf 148439304618014) (lf 148439304618014)) (lf 16040583343) (lf 119311039013061) (lf 107598678076773038304280644)) (node (node (lf 119309428007063) (lf 3178841) (lf 119309428007063) (lf 119309428007063)) (lf 100617327796375) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 14966579355) (lf 100065759117336) (lf 14966579355) (lf 14966579355)) (lf 95507501207548606221221916) (lf 53332287234073) (lf 13577312605488510992432)) (node (node (lf 7046750245) (lf 128656283091016) (lf 7046750245) (lf 7046750245)) (lf 106115691421873) (lf 139103322218709) (lf 14020088509751603462204))) (node (node (node (lf 12013756563) (lf 3391797) (lf 12013756563) (lf 12013756563)) (lf 131953275027628) (lf 120410282221763) (lf 16040927399)) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (lf 3825639449) (lf 132505178579145) (lf 139104127639781)) (node (node (lf 106113677910169) (lf 109963242962996) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 52232909840411) (lf 974965)) (node (node (lf 129205167038635) (lf 1966192) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 69825498701855) (lf 115457101795695841518534718))) (node (node (node (lf 99516339626131) (lf 3309885) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 7315497029) (lf 15638241481)) (node (node (lf 2214830101) (lf 3375473) (lf 2214830101) (lf 2214830101)) (lf 94905178115550791936065562) (lf 14295916691) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 999920078253867162) (lf 1728691)) (node (node (lf 7315234853) (lf 138553766936676) (lf 7315234853) (lf 7315234853)) (lf 11953940561512800755778) (lf 53332690051161) (lf 3449251)))) (node (node (node (node (lf 13020446866) (lf 3227927) (lf 13020446866) (lf 13020446866)) (lf 7449468971) (lf 13893165251) (lf 1013431976714698912)) (node (node (lf 100066162573463) (lf 3162443) (lf 100066162573463) (lf 100066162573463)) (lf 846777897163571348) (lf 7449862223) (lf 130307900137643)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 121510599237781) (lf 17114718443)) (node (node (lf 125356406571173) (lf 119859653066816) (lf 125356406571173) (lf 125356406571173)) (lf 7084410014100092207262) (lf 68725718556701) (lf 8523833451))) (node (node (node (lf 13825851550) (lf 3408169) (lf 13825851550) (lf 13825851550)) (lf 7583703087) (lf 8560226109437932765320) (lf 107598678076771388835266596)) (node (node (lf 101715631349897) (lf 3277149) (lf 101715631349897) (lf 101715631349897)) (lf 828762948696850582) (lf 62128917192783) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 14564368585) (lf 132507192107241)) (node (node (lf 10920940896786177097736) (lf 1736788) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 106115557171377) (lf 139103053717709) (lf 16980345020))) (node (node (node (lf 29138736029715) (lf 3522869) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 129206509461699) (lf 15973810342)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (lf 12416639157) (lf 1080978823360118984) (lf 139104127639725)) (node (node (lf 123708011454617) (lf 123157382692916) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 104576584825607806998102042) (lf 958515)) (node (node (lf 129205167022243) (lf 125358956118106) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 123710025195727) (lf 17114579134))) (node (node (node (lf 117108525703317) (lf 3408193) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 14832738507) (lf 16175145189)) (node (node (lf 6241624093) (lf 3482023) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 1744981) (lf 62129856929871)) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 1810525) (lf 8389566517)) (node (node (lf 11611234469) (lf 139653681234026) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 53332689952801) (lf 3383707)))) (node (node (node (node (lf 147339658756124) (lf 3490073) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 99135754527527676485877828) (lf 6778806339)) (node (node (lf 48929945346069) (lf 3178833) (lf 48929945346069) (lf 48929945346069)) (lf 1499191) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 3691372583) (lf 131954281152576) (lf 3691372583) (lf 3691372583)) (lf 9371810785588483047582) (lf 139103322218715) (lf 8255266875))) (node (node (node (lf 5570256915) (lf 3162411) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 1663051) (lf 128108474179749)) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 15101272217) (lf 132507057856689)) (node (node (lf 58827831877675) (lf 128657088397396) (lf 58827831877675) (lf 58827831877675)) (lf 869299194305118384) (lf 9298167940976811344028) (lf 69826975227999))) (node (node (node (lf 29139004497941) (lf 3473719) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 120409073868947) (lf 3391851) (lf 120409073868947) (lf 120409073868947)) (lf 12953526453) (lf 1728595) (lf 139104396091597)) (node (node (lf 1008911880453062808) (lf 138550545711156) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356244535) (lf 121510733439179) (lf 974899)) (node (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 140202833862815) (lf 3187075))) (node (node (node (lf 954848893111279762) (lf 3522881) (lf 954848893111279762) (lf 954848893111279762)) (lf 93091568007182266614972436) (lf 15906513101) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 102762974726248130400632900) (lf 69826438324303)) (node (node (lf 3557138469) (lf 116560715481146) (lf 3557138469) (lf 3557138469)) (lf 106115691372719) (lf 53332555816989) (lf 8523800631)) (node (lf 12685025453) (lf 125908377215173) (lf 12986944728738600452128) (lf 3260685)))) (node (node (node (node (lf 13691617436) (lf 3277083) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 114912455614661) (lf 13060772240729089523746)) (node (node (lf 84628054252200188107210760) (lf 3424597) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107957927) (lf 16040714443) (lf 62129722712165)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 1777753) (lf 1974385)) (node (node (lf 12282290339) (lf 1638472) (lf 12282290339) (lf 12282290339)) (lf 11806208975238779568160) (lf 121510733455517) (lf 14020088513050675347516))) (node (node (node (lf 14161191059) (lf 3457325) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 58829979607107) (lf 127558718357668)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 123709085573321) (lf 132507057873125)) (node (node (lf 10625612834976808796184) (lf 139648178307096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557138589) (lf 52233044189259) (lf 8892402629997261095088)) (node (node (lf 10994736874783114616866) (lf 1785946) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869298094524989600) (lf 53332690034767) (lf 14093884496544902529086))) (node (node (node (lf 10182981046451145187346) (lf 3391803) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170915) (lf 5167996997) (lf 7584161865)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 1531963) (lf 6107586627) (lf 9298240007368016167116)) (node (node (lf 6644097059) (lf 109963377180726) (lf 6644097059) (lf 6644097059)) (lf 69823350956087) (lf 122610245066907) (lf 811091)) (node (node (lf 3288703013) (lf 138553498501216) (lf 3288703013) (lf 3288703013)) (lf 46734412161093) (lf 1008928926708908190) (lf 3260675))) (node (node (node (lf 30238650343447) (lf 3342661) (lf 30238650343447) (lf 30238650343447)) (lf 101716973740197) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 102762974726246480931749908) (lf 140203907735787)) (node (node (lf 10773348927599370608674) (lf 125356808634426) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 140200686117023) (lf 68725718605901) (lf 1769656)) (node (lf 15906349229) (lf 1026937276696404162) (lf 123710025179297) (lf 3211535))))) (node (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 113812943986883) (lf 1013431976714764496)) (node (node (lf 100615985488019) (lf 3424585) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 7449731147) (lf 109412288176133265261412394)) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 121510330785941) (lf 16175194287)) (node (node (lf 98967590576290) (lf 109964048269376) (lf 98967590576290) (lf 98967590576290)) (lf 140200551866527) (lf 68725987057741) (lf 8389615723))) (node (node (node (lf 1433759) (lf 3309861) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 128107132035269) (lf 107598678076773038304280612)) (node (node (lf 101715631349909) (lf 3359067) (lf 101715631349909) (lf 101715631349909)) (lf 105015642742935) (lf 1712209) (lf 59930565189709)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 95509714830349899516968988) (lf 1549291054346862616) (lf 13577312605488510795824)) (node (node (lf 3825606693) (lf 131954818023496) (lf 3825606693) (lf 3825606693)) (lf 106115691421857) (lf 123709890928797) (lf 139104127525053))) (node (node (node (lf 14161240211) (lf 3424565) (lf 14161240211) (lf 14161240211)) (lf 131954281685166) (lf 129206375243971) (lf 15637995687)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (lf 4362543129) (lf 132506252353741) (lf 130307900350669)) (node (node (lf 123705863954585) (lf 116560312827956) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971869) (lf 104576584825608357357961290) (lf 1007733)) (node (node (lf 102816082649251) (lf 2064508) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 69825364451407) (lf 140203773386943))) (node (node (node (lf 117108525670547) (lf 3309887) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 7315628109) (lf 1974505)) (node (node (lf 4093911069) (lf 3408241) (lf 4093911069) (lf 4093911069)) (lf 94905178124557991190806554) (lf 14698569923) (lf 9298240007367613317292)) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 999920078253801626) (lf 1720498)) (node (node (lf 7315365933) (lf 139653278580836) (lf 7315365933) (lf 7315365933)) (lf 11953940565911115702338) (lf 53332690051153) (lf 3482023)))) (node (node (node (node (lf 4899151881) (lf 3277079) (lf 4899151881) (lf 4899151881)) (lf 7449468967) (lf 113263121064130) (lf 1013431976446263456)) (node (node (lf 100066162565266) (lf 3195211) (lf 100066162565266) (lf 100066162565266)) (lf 828761849185206420) (lf 100949364644900102929465414) (lf 131407411765419)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 119311307415701) (lf 16040943823)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (lf 9371810785588751548590) (lf 105180088500219139439820828) (lf 8523833435))) (node (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 8560262138234951729288) (lf 107598678076773038304034852)) (node (node (lf 6789122479188201341064) (lf 3277151) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 1318945) (lf 1245208) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 119311307448473) (lf 132507192107185)) (node (node (lf 10920940896786848202760) (lf 119860995244116) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 106115557171361) (lf 139103053717661) (lf 139104060407996))) (node (node (node (lf 46730922074131) (lf 3359031) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 129207314800843) (lf 15570878630)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 1080987069898670284) (lf 139104396091621)) (node (node (lf 864779649745649816) (lf 125356405981236) (lf 864779649745649816) (lf 864779649745649816)) (lf 9298023808194401632412) (lf 122610379350227) (lf 1007735)) (node (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161600707) (lf 140202833862875) (lf 140203706269886))) (node (node (node (lf 117110136316053) (lf 3440961) (lf 117110136316053) (lf 117110136316053)) (lf 93089501971846011145191444) (lf 15906480331) (lf 15638241481)) (node (node (lf 85837127663781805736280084) (lf 3506545) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399583387) (lf 48933972369429) (lf 62129856929839)) (node (node (lf 3557072931) (lf 139650191573046) (lf 3557072931) (lf 3557072931)) (lf 106115691405487) (lf 53332555817045) (lf 7852564565)) (node (node (lf 12684992683) (lf 138554572243056) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 53332555735073) (lf 3178765)))) (node (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 99135754527523827993837576) (lf 6778806307)) (node (node (lf 18143619751945) (lf 3211601) (lf 18143619751945) (lf 18143619751945)) (lf 65425170178103) (lf 16040730831) (lf 129758144315562)) (node (node (lf 6375858207) (lf 3383707) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 972894631594852500) (lf 17114718415)) (node (node (lf 1324087980348203042) (lf 138551351017536) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 9371806279240076607646) (lf 123709890977949) (lf 8255135803))) (node (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (lf 7583834161) (lf 58829040083011) (lf 130307497435301)) (node (node (lf 7969822190145161560200) (lf 3408225) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655861) (lf 12396644407632502292552) (lf 68727060930605)) (node (node (lf 53328528777241) (lf 128653061865496) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 14564270233) (lf 132507057660081)) (node (node (lf 58827831894059) (lf 131955623329876) (lf 58827831894059) (lf 58827831894059)) (lf 869299194305118368) (lf 9298167940976811278492) (lf 69826975096895))) (node (node (node (lf 46731190542357) (lf 3506487) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 6107603027) (lf 139104396091565)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 121510733439131) (lf 1007715)) (node (node (lf 3288703019) (lf 125359358771296) (lf 3288703019) (lf 3288703019)) (lf 46734143692867) (lf 140202699612367) (lf 3195139))) (node (node (node (lf 954862087519248530) (lf 3547567) (lf 954862087519248530) (lf 954862087519248530)) (lf 93091568025196665124454420) (lf 14832738501) (lf 59930565173323)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 102762089264516544363790356) (lf 69826438324271)) (node (node (lf 6778363941) (lf 1523770) (lf 6778363941) (lf 6778363941)) (lf 106115691372703) (lf 51133398294605) (lf 15638143161)) (node (lf 15906250925) (lf 125908377247941) (lf 12986944728738332016672) (lf 3293453)))) (node (node (node (node (lf 385055) (lf 3490077) (lf 385055) (lf 385055)) (lf 16040452267) (lf 119310502125765) (lf 1876069)) (node (node (lf 84628054252200188107194376) (lf 3473749) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015777091751) (lf 14966972615) (lf 68727060930667)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 53332287332425) (lf 62129856946281)) (node (node (lf 12282355879) (lf 119860189937736) (lf 12282355879) (lf 12282355879)) (lf 11806208975238511067168) (lf 139103053766861) (lf 14020088513050675216444))) (node (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 12175256455500821782594) (lf 129757741613220)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (lf 3825655833) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 88521357631641) (lf 100067638165556) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472885) (lf 52233044189211) (lf 1085498367919390896)) (node (node (lf 102816082665643) (lf 1835104) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 69825498701915) (lf 14093884496544902398014))) (node (node (node (lf 10182981059645553156114) (lf 3440955) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12148170899) (lf 7315497035) (lf 1621357445551784008)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 6107586579) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 122610245001371) (lf 811059)) (node (node (lf 4094042157) (lf 139653010145376) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 1144037465621479582) (lf 3326211))) (node (node (node (lf 1252017190694215698) (lf 3227975) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 101716973740181) (lf 1695823) (lf 61030076801067)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 102762974726248130400518164) (lf 132507192090831)) (node (node (lf 99517413499043) (lf 128655343566906) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 68725718605853) (lf 15571026104)) (node (lf 8707709976289488486564) (lf 1026937276964839618) (lf 123710025113761) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195c3cd87e50c4d232648088c8974b28bc3b348139202204a443c901110d216643b885897471e343de4ba1808a035a5cfc2590ecd2426357890b12112e760bc827497371c0c3e44b9984d61d9a5cbc33507192e565c688709727198c326490992121e6a5c8c31b0eda1e7a5c7c729171b23b44754b8b896a10525c4c25f0ecd2e1e1ac87bc97071a745c14b85800e002c2754b838c26189a3ffc7ff00492afe55f85f2917b22fc45e4b818f0e1a7c3cd48758012035443a4b7f949a1a0a5bec76508a2284417b856a96f71e2c189879e90631e2c4184b798e46245648a891711c92dde12d82fc96eb01bc05b4b7395ce1e7a5b8cae70f752dbe54e88b696db092c13847e98fd222f25a9c78d16a529d653a802496d714845b4c13b0be52d9e02c827496cb147c25a85f096c70d745728b618532246c429c90110a52d7e3b7817904e22a1c5354b5d923e2d6e45084f48fd32d0c3f488ee96b308dc0d74b57846e1c925aac3e109e92d4e37587ba96a313a406b4ad98c261a743758ad90c4d2b365668626969f06743294b4d833a193a5a5c5950f592b6e09d8ada90eb11542b547eb8fd621d25a4c25305351f963f288c8968f0b3412c828a968b12d43914b43896a1caa5a0c56d07aa146259fc6a50f392cf630986a707c6189250ac6670ef51f5e48287d683c7285401241dd83c607741d04b3b84960a6a59cc13306b60e7a59bc05504e51fbe3f78014966b016427c4b3387c218923eaca8f0c491f4e3ea87d2966301641394b2f8c4a232c27a48e1804a1be440188b111c12cb60da81b90a92151c05d8b2b817e10f421c8a0e96532a1c3134b2786b21f02592c7550e8a01640bc82c504e90d361e4846b07fd0d2e1a6801706952c8e270856496432c8454886d5153d2c863d687ab0b5e282a3f6c7850f3e241c3f6891514092a461a18a90963f11d42388638963b1c1c0cd864c96372c6c2d486d90f512c6e55187a90f5616ac5484b199486114a58bc7c90f9a0df452f4b1588f600742d586e4962711dc1fc4b11933a14cc4df4b0f88ee0ffa57fcaff0cba19644d14b0d8e0e1d02585c9ab0cb6279a57fcaff13c52c1e58186d90db62c1a584cb030dae1b54583ca2b003a2c161a187ac96071ea43d5834114552c06162800f013d2bfe32d89a695fb046c09383b89457168451548d38fda234c47986810a861d8a25fc709097e1d0257dc3790f992be6205864a94ab1c1c52a4af78cd2193257ac78f15c92226476888895e71a6c31c4af183f20072577c18f0c992bb616b877c95d70b5c3bd4ae98f362b9e54289068dfb1bf43e44ae58eea2b8e1ae87be95c308dc0d84adf897611f2241c4810905201612d832905151f8601287e110092b7618982e295b712d42fb4ad9959a1eea56bcab10835226e44d890b116d2b56166877e95a703541814ad18da20072567c33f0f5920be480882e959b2a144624acb958e1e7a564ca8f14d5282e36a8a0a958f1f94423462f8fca2272314c6290e9218ba554c36d15512b16130838305f92b0e250874095831c5c3e44abf950a22d255ec22100592aee2b985f29573199c3bc4ab7859a1df255ac84510d9120e24187ba95670b543be484592162112558c885118f242c4634a0b8dae0072415ca0b1055205645f8814955f19c43bc484f909e245c43548179206205a27fc7bf091a1ef227bc4f70e9613fa556c02501861ff440cc90510312aae2288568955309841554aa787ee0072552c259059a0aaa418c30d0f3d1f9e3f3883095471b6c00e4aa18e061f2a54fc5ad0f512a76485890895372a144214a45948a245254cc373140d2a5e12c82c905552a56374864c952711442b5484d8fd62132548c341003922863f488a0951f13ec465c8cb11da227a546c2751517228445f884a9513242c44d4883950a220a543ca3310912a1648b8914950715cc3cf4a818a521de213cc2d10ef509be137874d04f129fe170885b8fda216a53ec6630ef1222e3f4888a94f71b143d54a798a5a1de253bc2d50ef529d63ff887f91fe21fa539c259059a0ab2538c81d1073237c41c4a6f849a0c4c1384a6d88ee0072535c76f07c218aa534c5350ef9299e19d801c94cb1e4c26b8762948711b452141bb840606ea446c3c308ba10fc1f2888d120621e2531c63d0c7611e4369801c94c318f431d847907f1297e2508a4894bb1c6452dc4a1005929660e6869894af184c34e868294ab1c140164a538df61a62528c6130d4a1a02527c6130d4a28043408a4d920e292e48b88d2949308940164a018eda2802523c46f0ad1291648b882a948711bc3d44a418eca0bb42b24a3f837e0bfa51ec387070a00b251dc7090f9128e64998059129928de0aa812c946b03542b24a338fce232a506c5d90bae00b23f1c7e3113613e20bdc00502f62832518c569145f13a4516c4e7001928ae2cf801c94530ce45044a2786720cdc00e4a2584ce288e134800c94431a4c34c81fd143f11bc00e4a1d819e282250dc4490039286638a8a178e2600b250ac7fd142700543ecc7d90fe11f4e3e980049423114434b4a0f800a283600a87d312061fba505c917109d282636686cb0039281e12d832905f928163ba83630f79280e3578a0186361e724ffc3e11341101e20389fd88960f4a4fdc7fd00491f963f2890c93f30f2434849f780de145a4fac0f30039) (ReplayFast.packedGroup 6 0x1dea06ecc9b01ba252264dc7910f2e275206ec0dd135932663d487ad0686282206ec0dd1381203640687fe81bb26f463f80dd0a3a27244df8a9b0a42262c64bc92f192b0b643be4c9398ae3246449891881bb31fc06e4891827a1f7c4124881827a1104448882485bf001444040dd82f2135c4e489c7137e2a6c2b7898b191e22dc48c8c570f7e25841b3836505a2037416282de991f2a2464584f505660f844ce8c8d8cd61dea645c24d151221144498275176a185430b805b00a60c3c3e987ef0b020f8c27a4c898c26321e38689c2990b208409e40dd89ae15bc2f885f309061fd4412813d01ba03942a484f9113a22aa16fc7bf190a22e445b884710ee0b7c5da4c858f7e0d941b3824d0be217cc241812f13f60edc447830515222ed422c884310c220042a386150c26110254dc35911ee2a6c3df4c83903227ea16fc2df0a9123de18388f699031e445f44c7f939226fc2df89bc98b7094c14c4be997d2316a63ec355061a0e6a63dc65913291b7e0e686de98f312cc25681e298ef01c419e828c98eb25a4352896698e70fdc31f4c71843e088c0b54c6f8336194a636c1cd18461a4a635cc230d2131a6015849b0d3222fc0e746698cd2192a633c78b0f0e25fa046c129011931961ac836312b52fa63df8c5717d1317662e8c6393da1a944f34c6198ae25ac5a9896898bf049406b4c5d93da31644f34c5b92e22b944ac4c598c261892624cc4913d21a944f14c578eea0d8c3df4c55896a003c20c45df84ba1d9a2edc5df0052176a629c78b0f0a2612628c4e30ecd313e094808e989b0a34149825d0311312e16382bb1249312634f86af13c1311e4b38903127d31162b989be988731042db85129883145c0808512987f097c2728766920316644804c3d8f121e2c4bc4c3b83d61a4a59fc3c907da241247fc00704be23fa532c78b16f61e6c357894e922f0c4c3c586af12062b1c3ce490b8032035a482c691117e1b9a454c1611151240e0bc8a6e920315442ce88bf003923fe03488fd851e0a340fc818891f714b447cc66b0efd23de12688f5858205e413848f386aa0aec1cd48ed84c6099400648df88a20f4a461c66f0efd22fe34881f10d3122c609d82c7074122a60f68186909f213c1cd48a78ede2992434c787167d00564348014800b21a40024025916200923fac8df0fe91f7e46f87de8fbb237c3ee489191be22423edc8ff0fb5203647f880c901323fc404461d920a1872447c905111d20de4828836906b240c41a48039202200a449c90b11e921de48588a890bb242c42e4801922e2002430c917114d20f643b886081df22fc077448f91da123a0f4c8ed03d11d8e47e8762903f23ec3b1480391ee1d8a400c8f30ec51fe647c87628c3b230c30e448f9126123a0f4c83d03d103be40f80ee804b200c01247f59002009200ac7f900291fce3f980148fbf1fd400a40058fbe00123eec7dd00091f6e3ed8004965b1e545964a658c26299256cc78d15b12d7e32d8b5e974f1abc5d34b638eea2d8a5d9c76f176521d6274887494071da45014a4f8f0e293a02ac76d00a9306e3ba8c1a86471db41914b278f222c9a59fc769167d2f961318be497ab0b3c5ea4b7b8eda2dea59ec76f167929be3b68a6e940b1e445024a518f0a2802402c78714a1075e16a88048377075c0dd4bb988d62ee261cc13b05860e7261bc1030b7230d600d83509867113c2b14c31922a1ef2617c73b092e1d0a616c44f0e1e1a4246cc8ed11b130760c784030c9d23565428b52908f240442347fd921623523f8c0f1076d1ab63c283230dea00943fe89050fe2307435686ab002930ae363869108d618e2614c0f705f9309e09282fc984b013404d4c238d821b0c00e4c21838a0bea3fdc7fb0049307e0f881d087cf106420d83c107cd0c8e2c483230f3d30763ce879b06460c842c38014841f0844107829898370da460cc5c50f7d015602a832304e5305e0758272982b058417d47f7802a22c43fb4c138eba1892608c787181f1a7c3ce4c0d8ae626ba605c73b08ea1d02475c8eb11da22ea5facbf50e4520fe3c2879c8faf1f5c00247d9802a1f6441f487b91fe21ea604c32f0f55301e29b8782980b00e407980769807059c0b282fa980324543924bff8f1215cc3cd4bfd839a0bea5fdc11901e205425fcc14901a604b25fbc72517eb1e745f9ca9d11cd2b461f986388dbf0c0c17d80f514411b4e3698ad08dbb1b7400d86de97e31e1c52b4bef8cb22d5a5f6c25306c60b8a5f5ca050f7a2fa61ac895a97cf25843ba89c897cb06741584be38032005c3704be189c2166c3d68b230723158c0fe80f5148600721c7c391004e0e3a5bccb7914092f7e207849309421cf25eec5af0b5a00725edc5a90b5600725ecc01900360d225ebc28f051603fc03a4bd586ee02141554bd392fe0c344c94bd188ea132a5cbc33f172d2f3e1298bcd86aa0a62597c4d70a3e2cba47ac8f50ec52f2e3858bc9870a1f2a5e3c51f09ae2d525e2c66d0c812f0e126824b12b12f063b98771136529961f08a650c4a28cc47c4bbf8012002c5cc4bbd8aca159c1e88454977703d42b447fb92061fea5dcc3c908a92ede296899e976b09341384bb389ea232c3154bb18f0e1a943cd4baf8f0a1e6a395c2370e552eb63b586af07c22eae3cd862f09e92276480889c97531c343e44ba78ed2)) (q (ReplayFast.packedGroup 6 0x19bc3bc4d01923623244238bb5060a0c1c3d687ab19fe340c48d8847176a0c143d5869b060e1eb44648cff0b42093413a8059112233d448e8b8d1a12189c309869b1612282468089e889e705e42798d031915341e3d38cf7876a07dc5154c8b99921ef2279c179034a170c2e28d0309e5320e2d08b0489e7246c4238cf50a76320c4c541a5849a1eec48d89191242232442387eb112206941b38cf71a0e2ed413a83050f5a1eac34d8cff1a06016468486270c521d742798c8a9a0f0d9c3dd8cfd1a0b05e4681cb07138133f649087eb19ee262a448c30f02ea2ed20d2c53b0f76246c48c885d12421fac67e884719ea09340d283631a0634145da8275060a01643d687ab0ada168444886551a1209e46834d058f7605e45818d0704f2195468587ad06863412685c5a11a09340e29d87bb180f246c48c885d12421fac67e898a834b14ec3dd891b1232217449087eb19fa211c12681a5060a2ed4139805913160d041a181791236211c67a891d171a28ac6818c070f51340e6818a2b0f51069629d87bb1236246442e89210fd633f44238cf5049a23243d687ab0ada168467f81a504ea01644488d09180f19545058b0715fe24d416c8c069a13187c32c8b0915fe328c49c489180b21a6c48f88bd12362324682862909e60f8c44885f2834b246c4238cf510a605e46828655034a09e462d8d07960e259a682c91d171a340e34d8a0b160e278c680c7250e4608b463c4cff8d3616845158a0914161b6c4c989951322184c0bc86590c4d33f64238cf5049a0d64183839b176a09cc17182e1045608c40b780530186206c40e8839037a1f6c26c8619100533ee5c6889e99f3016461c8ab504e533de1838133073933d6126831100b609ca641c9210fd6246442e891b108e09341ac830705c60b84139839b0062030c1018c8299e709cc06f82e299e3206441b81bd05ca00c40614cef801e106a676c6610c7533ae0bc862897c301f44e38be113592ab61068aac87231eb43d483910ac933a650487aa97c30b745ddc59b0f5a1ea40fe84e117c22eec36286d9003a03d407f85690a32339e24d8bb899cb331c1714bbb8b361eb43d481fd09c22f845dd80ff003a290c2b4803918bd2eee0fe84e10b36145428c852d08f20fec00e83c91775338e37d864a998f20f449045858cc6331a2c0c5850b02284a278c75d09e218aa670ca8704e9337e1f0889d09e933761628a8d80b22a346684cdb89b2136c3e94cd98ef21df466a82d90cc624d266bcb6512713356331899099a712d429285f099a3148459a44df89be1f6a667c7ab0f5a16bc5044ccd87821012665c4b50dd61c8a661c61909ba224a596c4af0be12c661ea88258c7a18e40fd81868fbb2c7c26546a9846e0e6a33bc2371161024e362809317ba1ea20f4c9e9096a2692049c6db0f5607e40f7863f0d261a5c1f8849d163101f6049807d138e272463f8c9b135a26f44a489bf09ae09342b786631986270c3bc851d0d52246c48c891d123e22744018877117a13e427a86190c362cb42a385490be6016c02c805307aa1f743e984390cee02f431e88250fde05b409e830f046207a2354c7bf0d5233261ac898a998f1efc62b835912ca09e44c74cc587aa05b431e4cc38d8a1ea43d5863908ee330608185b2997f068465ec00b02be298203ec09300fa271a65dc7eb124101f64e4894900fa26fa65cccad12c132de11b82c1073506b616c878280fb31fc64d89bd035a246c48e89210fd601f44c5835905820c1c61c839b125e08dc29889c5091f19b43bc407d90a6093443e89c3196e137c26e866304f21de43bd8c9512c214b4159892f06c60a6c14c899d00fa063c0c9848e996f214c40186190c36198c3bc877b192a14b415982d1125e26744b0836305360a6403e807b031e123e0ca87db0c9a193c3ff86e9080610ec254848e996b0d8c14d4cb392321eea658c4a1081d32be331864a95b308dc5a141ad8f7e1eec1ac86e9131621f44e18b53035a2712403c6cf0c711f6627183f107a506b636786610c721ce432583f507ee037624984ca812727042ed82dd0126037204ac36706ca078a049c4ed18fe326c4e489c7137a25244df8a9b02f209344c5887d1386184c354891b123e2324417884710a6200c45e84df09ba06b44b08363056e0a6414d8bb504ea064c188830f0fb61f4c3f988070ae2017404980950be506b6309898b02f20b4464a877d0ef624bc2968655058a06b44ce46a998ae2d4c4b086a7938a08161688a14835b003c56c8627176a06b40d886a70d520c4410287d9047132b63be82d105a624a2655c53119530b4c3be4ca7817e283a64ac5311929323e40487f290fb32642d785ad14122a443d540dd81ba0d4c647897710fa32863cb89bc90fb21f4644cca1135921f664489c0800b0f94002887c991326b44de8949137e1f2426b824d0ade329444c8c891001329627c84f500b20f84497899d194714dc64bc66b0ef1323e4bb89ad193631fc4e089c9137a25244df87bf02f22a6c26b856f1232262c647851d0a42325a06ec7cd01ba25da451cc830181037606e89c1137a26b44a488a3194314744df851f0ef219ac4ce48a397ce1d4c3a889bf02f215bc650889f114628cc42688f7164a262c49782d10efa1dec29b865514d62672650c4f509f20f8402c899d125e327e3358c9d85a6) (ReplayFast.packedGroup 6 0x241c48888d910b622f421b81978bea31e40cb42398a3a0d641b18cb88007147429d885f121a246c32f8b7b108617943dd835906c614ec00186f1032f1a9c55c896a806b14ec01a8781012f0c4c126884704e6013402a8bb502de240c448882f06ca0d9c356890f120e244446c885b150a22f421b87bb012e208c3f782e5106a08e43fd409786b20d941b183670b0e13cc2f985f1004a025c63c84af105221044688196886f0d941b3824d0626170c3dc87ff13f61f6c5098cf1086e1aac30c86808d5b0c4c126884700aa240c4488bb506b20d941b1836716f61e742c388230fde1fdc3fd88db0b86203c172883d12421eec35686f10d75203e42380550b0e1fbc41a816f037a1a7c35389608f030d641b189ad0c3b32e409ec531125d00d629d885f121a246c32f88431096205401a8b7b0b0e0c4c3ce83230a7604f43dd86e906261e7434d835906ca0d8c1b3853b0d5a000c23f86f10c3a1e044b4896b0cce2ae434887390a5a1124265478186b21a9e353898a8c3b257c4c489b505a21872001c36506ce1fd44fd881d00051876374847f0de226dc333864b0e721a443c084690846132a09ec36506c60d9c12685c30bd21fd44fd881d101e284c0ed82e501862c0461240358a76197c421890d16f6161c2b683130f3a0c8c48d885f06b20d941b388211a3604f43dd800396f6161c189879d06460d941b3824d14261ab40ed86b905ca030c01a8001000618744004d1b86ca0d9c12683130b76170c4fd89ad1426076c17280b91645197e4868d1a84731bd40de41978472197c0cb81ae9a37246c42f8b7b0b0e0c8c1b28367049a0c4c5da8891104605bc50987f705ca27ec41d85c3037a1ab43dd4d1787ea144a688c3f10a25208e126889104e61f7c018881d018504f648d88b9104604f44fd4821923622e440e88170fea20842e1813d890604f42fb44ef939201f416e8c531a2213bc4df4a7f849a0c4c33f84ff123624644238a9d10ba33d44488b7b05c6162c68d88170fdd19fe12683130fea1fec40e867f16f61e742c5858d0fde20e644881db14fe210a33fc24d121a241c423885b1a360b8a277c24d0626160c5bd890710b62a1417182e10f7a1efc2e28d170a42243429d831309de0adc1608d1289df0834423824d176a22441398d1b02de13bc40e8803107219fc0de4d178b062dec4838a850f7e170c2e287bd0626093442d82e1041a0b8c4868847113a14ec68b87f513f62074061805b04ee13e40ac84d89a3b016c13b4d1b849a33d413980530185346613b84f902de136268bc4db00a613e2688c2dd00fa314c4df835913163424162835906c6344c68482c50b062dec497890d113a23241ac83631a2205e41ec8cb90a6e2672688cd111a2b198c4e04d098b062dec48888bd120e2a144868847113a0d641b2836306ce09341898bb519ea2244139816f00a601646848d138a3a32e2688c27912c1342610784f38b8613ca107c7fb041e27ea03ec07d1291341e30989509a0b254437589529a07015c04f4cfd8f5a1eac36d8a2a841f1fbc10787d699f3185c30a87d680fb01f44df48b38fc222cc2e54be193b61bac4ec407d80fa271a26cc4d909b61f5a580c033010117be4258815114221244448a3300b2148400783e107b22c042f7841a813705940e7407d97c201f404d8791139132966418a091605026e04d89c899170c1c67c4b098a6e342a538c99906aa25ba1ecc3e10cb613d43ae8a6a841f13641ec84f480ff0a6c107880d00fd13ce24185f08137093404d82c11316320c5388b0909e62c0a538cc83058a0adc1598b03191616ec681817914e2231454287bd06a628244e1861310021354683839099171eec48d88c9056e0b145818d051a0629c634d8c831a1218a431383e10c2628244b489a5026f19ac13c409b813604dc5818c83161213ce5048cf6826f026c09b824d09e616ec3dc8a71191633f442f886f1a221eb41828bb505c6212c05c88a10aca13544c5839d0bd617a46524d118b4233fc1838a0b1a2129c616e86e90f561ea418285a1176a0d2442281f503de21b453886e91a2226543758693132534461cd8d0f846e2712538c6670e7513ce09b8a711916246c2794d0187c218a267fca0b14120692645c8c9108e2ed4182830719fe1eb2538c7ab060a2ed44218a8509e733243df413782f2322c279817502de05e409b85c514e233f64e086c50d9e33de4e28cdb8dd6270a538c17902da0b743d587a90b420d24538899119aa18ea538c7ab03ea0c143dc81790dd229c4422886d0736270411b8cdb138929c63d581f5060a05d40b781790dd2093429d8cf504e6014c4e08cdb138a08dc37586f3073621b442e82e305c2030c53881bc99b719b439d4137849a0b745f487bf06b2264466a877b05a624a409b86c50d9e264c5a98994826f1eac3d483050ada148402c82731096228445e8cd109ee17cc2f88cdb026e11843f744f382f2322c279836719f9322e5818c83160e2c245048c0793c61bac4f044f38a76301a0d2c9930dd6265204dc1a50b7617142e184f31a021ef4502835306ca322c681824d160633dc421884b102a2c0c6418a0901360e4426a880119bb184c4e1409b8ada1e9c51581f7076a0ee4686812f0a42016466e809b0fea136c407808099ef09345da8275060a01643d68cf71a1b0b6416889249a17))) (q (q (ReplayFast.packedGroup 6 0x270449789ad02f20b1402c8cb704ea270c4248a331705172e46985290a6a178c3fa892f058a354c1b18b11135a34fc4e185c70b921bac502891b108e214c2e5819518b5354e353896091a729f4469891b1192354c4e08d558cb22e0a469c24d006a1e4453e88d3140a1bac6a9ccb71385234e2dd89671aa632dc32c89690dd6184c34e8b8311a623126a9c9630b2a2c0c3d6860708ea2a426a8c2c5056e32e26a7c03512c1352e50289609537000c6a58a9b1a7a262a6a2cce90b561eb269ec2c11a792a6e3c8824d132a0d6418382c115361efc4f1891b108e09cc53e85350a5235126a5c003138a271c6a08d4b15fe32dc6a7891b119232dc4e189c1170705e45c14d4f96a6270a6a6ca8b09f5352e3fa8d4b1236247448c8b8d10a6211c3fa8791049a178c33182790ef21dec29a82b311222c4469f89c312c224bc32e8cc30dd60d8c14d8c5b0d562ab403d8193141d352e3c886a718c135062998c969a1714cc6854b1b963616ac5824cfb8a521df265bcc990b5635023fcca330ff1172e29189fb0cba224467a8cb70b9633ec5564d498f220d9437987bc95471b645514d479116212a6a2c93900b226da6a1c6131001350664c8ce906822f6a69fcb071379347637587bc8aef15342a380bf017615dc50748af849a0c4468e47f594f60d0c58d45cb8fea27ec45785cb09ae284c1ee857709e934f63c883591a7234ee65d87be9a730c1c3544d378cce1dfa69ac2c7032d106e292841a9a670c5469987ef0b0e1ad43cd4d338b120c5c3cf4315862a1ade35b879c9a63198c31d4d2f858e04ec1cf4d2d879234ae23583fa809b0d640264465896611943914d29908e09ca693c36706ca1fec44a858b0b1a025468986b70466197425b8726918714dc46144ef8fee20ec189824d09dd342618987911086213454289130f762dec3ce86f10b16163468446ad93f61bac3564d258c7618fc691c66f07f134865638b7a9a3f0b145984d1b958e09ca666c583135913be53784ef1999345e2708c7e9a2708cc35b87249a131adc04a4cf396f633c65b785f0999b0b940b781bc8c3b0b0c30e48f98a6e23e265bc2c50d5622445094cb586b232b61838cb699170d643df4c8589ca003261cc52d1a2d22064408562984b1af431c4c178c7e30364548696973b13a4132876691a315d44684b3780962e72596c359060e30e2580c6eb13b52ab625886a10e45234605d8548915b11440064881824a15a2420c19f0ca520e6079803900e520a607985188837003c20c8ccd08352076126881c90431b143d7481d8622305a407c467142520264fd86ad906e06f2355c24d06222cda30ec24d191517d60d9869283b70c543ce81db05c116161b3836513f5000e00189488917120c2458418841b094c65a419786b201f204cc469099501f6186804d82760e72001c9c9009a000c16e807d18a60adc1628099032e272c4b28933195631fc4d887bf0af208320cbc2dd18a61e040cb8c7f012e1ab2106cae716f5026602682c5056e000c12682dd00fa314c1b383650132272c4b28933195631fc4d8857909ae2dec48689071006218454285470a921eec24380bf13f633e42c289d68133013416282c1056e000c03e861d0131065e4b18cab1261026616e8c53012e2dec48689071222218454288bd137a16fc3dd89ad0b7e22741b3824d09ae200c2a38549090e19f41e280bb1a2613d42f985f108c2220204bc583181901364df800305ba01f4629804d0f0226f2026c04d109a244c5bd80558ae626f2026c20d06b20d941b18367049a0c4c5da889104e605bc04b85730b7e2dec483891110c22a1445e85f500aa0134355851d0132065a2facb7b122222f44838a85120617d427985f30cbf1fec0728c84812f0d641b18963131a197c65582d112621df428e80968d5716fc27985f113f6284c3eb845b09ba151a106c24d06261aac3c089af0b062dec483885b150a0b843de87bf09fe08342e2867e8f0315cc2df86ad96f62b9c3df46ab86c60d6468489af12be26242b98b7b121a211c48189b30d4f198c13c45f58a3a33622c7c10f0066030a001c003139113be08888228007000c4df40eb849a0c4c5bd879d08ce17d408480e301d60b8c139884710bd04262c787df1159000e277807d00060b7462989ad02120adc16082c50c3904264d684e10a76093418986ad02122434483884710b62a1413982e30f7e00c42e280c310362024355805c82131ab4126831316f61e742b685870bea1a9c3df891b1232247c409884710ba22f45da827305c60b840b7804b0062145428e8a130fe61fdc4118897101220ec00f8021021e042402e81bd0d3e1e02353c6a70d5b093418986ac8f0317dc04e800f09711ab6191890d120e211c42d8cf280ab0c8c56380548d57170c2e2824d06261a9c4868907108e216c542827305c60b843de804d15591a9e2e185c5049a0c4c5bd879d0b0e17d450987f713f6236c35387bd12362464423885d10460b8a353c24d06261bdc10686f305c21aec42f8847120517d61268838895f161c596400389de0b7403e8c53000626b41b18359058a12bc4928531197112be1ac813d195910de3f2879c847319b413c403585a21df2001c0350a3a0d641b2836306ce14ec12683130006211c5da889104e605bc025823900aa026402689ad09c214542b68b7b121e) (ReplayFast.packedGroup 6 0x5dc0b88a0e8ce319c46d24d2780b2349a6d6c5331ae134866908a6e9aaf1c446ab4dab8e1a1f2a6d4c79d0eae189a6d3c1210111349e3b8865b07c22a3c6934da58a661de2693c1791a4e1d7c5354d798b0635e43b08cd09b47158c086c4a30d21042e085810d0f7d368601380889b3f1db411b831b17ed36761cd879d1b372a744364d998f161e726cbc25709b6224a6cac3d7141d364e19a82909b231dac2bc87890f3d363e26b857909f1363611b84b50e51362e0e583029b1321b454e8b909b0f08941ca4d8583960e141814d8386360d7412582b51236248442388530fd609c414c81a38346360618d839a9aff07441804d7d8dd62e8a6bdc11b011d35e618d876d00b2160c29082731096211c450890d09f21d645c84d77843e0c0a6bac2db0ef909d602c877304e935ce0bc8ba69ae319c43c14d2782f2196c6934d6f8eda346c3ce4d6d8dd62fc26b5c1a10c991ade0d0865286d31dd41b4829b022a1efa190c3210d6d35a627085189acb16fc3c787bf0a920d4c05c82fc9ac7162c3cd436789ae0d9a431c2d914d10c963ef886306491a9e32c86a686cf01641b34d5f873e039c1cd4d5d8b9e1f326abc1cb0d2535461ae8298970f1e445c34d4f8f0a2e426a3c12b024a0bfa51dc5d3147534e632585ef8c9e1c1c0d0427582f217bc13a4d2787c21dcc53582750eba3532479c23711e534660bc8659046e172c437839a9a2702dc059811b02a5342644d85f299cb0f840bc8bb285470a8c3294cd98c9a194c664c66b081d331e1b987cc99731d940a981191516159260fc49b0ad12e0e091838c953705540a785fd023a1f32545c11f02a529fe36486c7003929b616b88a580de0a3244bc019002e1b92441c345068e007243dc7ab0f520d141a38a6c90bf1eac3d4863b02062bc242cc3370672217a3b1c8590ec5217e5ee801d08f21ea2424cbbb0b361eb43d48337067211e400e482385fa07bc181481d96ee0c0410e8c1e90131da418d82c102f2172a3fcc6590c261bac312871f97de1ab646388e68d4f1dc430987f9170519fe18f81350741172e46488470c4e1d7c13844ef8b4a1ea43d681fd09de007423a86070c220ebc293c11f029d13be07d80ff153512de1c182fa89631fe4312448981fe00720bdc46d003905ce0b9817a88c31da419086b90f390f9e16682a88413284c10443678ee60c4c2bc836584e62a2c27c42098912045c4fd41a98a2a145c0818aa6834f31dc533415b8df61932089c529006903ae26b8548804705640ec81bc8043172c001815b138a069c01085350a5206ac1268313135a008c486884707cd008e189824d0226210c1f340219aa203ac1898791049a008410480eb022621ac4218d390045044e5bd85790cfd008e0758b7b0b1a162c1898579049a347c672879102260454171885f10a60a6c65c40218f22008401185c714fd03ae1898791049a178c0d480eb04132434483884710b62a14537889105c20b8c6a487bd02de044c35640eb8f22358c07541a98f22171c27f8ae701d5069e4e2815b062609342f187b90412147429a85290a660d94162892d125606a46af85850cba24344878907113a211c5c68a851a4e344c0d38d190d6a35921b2c24d062614744d681a906ca21344898d5e86cb0d941b38313049a33d45378273112205bc0298d5d1abe18bc10741a98a3a12242408b11125e19740078d1f1a8e10620d3c313108e227416287b906ca0d9c3c881a90906161469387fb112a229427784d708c212dc32e8bf71a26069c4578a1288c31184258852709e913be1b38365116508261b18d4f1991056e1898791049a082428e85350a5214cc4e2815b0f7e246c48c8847153a21745bd879d062a0b8417186b50d3e06ac18980e30fee20ec537816f037a007c41185791359056e0ad81ab858a24ba0adc363049a0c4c69e891702b6243442381ab07cf347c49741ab93662624353895e82b71e44189879d0d3e1ad418a8b7b122e056c1f38b7b0af206aa1f3c791125a266c3f980950cba003c43d86f109561eec44183e684130c4c3c8824d138a13bc3df891b1232247454e885d171a2dec3ce831505c20b8c35a86af0d3e082469e871e8413211c126831304e629bc0b780e3105e178c3ef87f71426202c41d8897037a007c01186f3045a082441185791aae1de432a8729035e003c25b44ef89de271238fc2c519b113be69e83631a9e262a0d5c31316f61e443ce83150d3e056c35a83651aba342437884ef198e1eea0adc36506ce1e44126881d01c6212442187e710b62a1417287bb0de21c8438f880902de056c0d54d6783ea09126b2c05b0129358e2e485c706261e441268b7b062a14fc2be857f05c6284c41e89fb12423522672c3130f22093453f882319ca352233fc3130f22093442d8a8505c6352427f81130cfd06a639181a90e4d358635787229abf1e445bd83151abb16342c580949ab7241c43085469ab320f44894d57817e02ec02e481f9142207a598c2c316612a6e2d2851b0c22182c24a84710ef2109c26645cb80062a6c2e5824d138a355c29a8529131626b44978307058234e455a8d1e9aaf27146a88d57108a21b44c58d3986b234e26a8c2c11aa1355e53e898b11ee27026a9c1fd0691172e2e589c691a710841e383fa8feb13842c885148b9709344e288d30a6a14a429985cb15fe)) (q (ReplayFast.packedGroup 6 0x265274fc76d1c91183e305860f08e6133274ec103069d3a6e0fe81fb05253a660cb8e979b3637e274ac583176110ae335842d085614dc0084e9394121a4a748c339066e0ba400e8a2b0892159a311c76b0c453a3e5f98722984f04ac6134e8d8c9e192c745c2230341168e2d185a700393a262cc856893ab3a244f9878913a93a263c2878f13a53a1e4f7878513e132862578e870d8a1e9c50486cd01ee0404650825b060207343d24ca1994225da743cca10f560cd44bb41cf8d2e1a4410f81ce9d03022c0964ca1895e3a046504e85843a073a741c259059a0a32740c59f0b42220c67444af895e1ea273fc499079a114a73ec449003a165c06485649cf7099c0064e798012022273bc7190fa1396e0908e5a9ceb1a7c4a84e738af22eba738c0cf060139be1c5838900592fc618e823507352dbe1be837b00592cf609380488faf1d0439d84a70d362dbc2f84099892202622f6c785175e1dd45b844d98f0a2ebc5738ae4862f04cc63c42038ea21d3c32b822c83b336a44a241bb970e2b9c6fc4159912624643e240ef8f0e2dc45d840518b062ec448788d917e220144838861171a243446489110d4a184c3c3822d167a189c391872507b605640ec84ad040631e44fd8837111e13643eb81bb087e02fc02888d1062e17b40774e6d8b9a00b2735cae71915238654288610f7e1eec2a38211090e2382734ccc90c99399e2278c1388a2103a442cc13110939964a08253127d398e23684549cc305e44be4e5f802e16e272ec9810d5e25f272dc03f01ad39664a1893f1246250472bc2bd06aa01f25c5c65707c2147c5c54097812e26c42bc89ca9cab124423484ce9ca70d342b585631ca303dc23b85b89a13148409d8d0919a110c607f8350885f10bc218847107fd393e0bc8a8c9c9b088c0164e4b812e1e6a2bbc7970aed37a63b78de89a671e2c6994d198ee2346213ac2c504e91fe634e87f89c931ecc7254d8384da39226bcc7751b0535563b98d788b6b1dc46aa45b18b6200642da457789ae15da6f4c6571bd134661608d1880431ecc0104bab8f0e2eaa116c769045936a632b8da884eb196c13a4e4b84da00820edc78b03b52a363b98a8c8f031e2c3c04e498f66000a1ecc76f07b131863c88c6098271dbc6094367849a0d9a2e5c7710b9518763b9861c99030b746404beb8f222faa6edc6131bb52d9e3b98b6699171e446454d518eea3542190c76d06410f8e3b683e2862b1e2c18a44f18ede13c2668c77319a123463cb88d09a3f1dcc68f4cc38f26330a634c4a318d138ae3c58e2a97631da45d84b338c262cca6c7c76b1b1d33d63b98cf498af1e4462b48f78ee223da5f6c79117d9391e3868652896f098425b409b8436026a6dac1611b692be657c802c9b4f00fc6d34e4585a6230a721c32f0f5939061b18c5a9c7f0c14025828c9c7b001c0c18bd69c770c6c5b6c2b516d938e613387669b071db46c14e378b7e15cc2f84e3582be193a719c7770161332e32e8cca9c632e143b34d6f8f160c4c6b74e2f80b20ae41394e2d861a23ca715c76d06261e72714c35d1b8d389e0b381a09c4b198c3bf4e23971a1caa710c1610311387e19a87ae8a5f14bc28a4e1d80960a4a70dc1cd0d25304e54488c718252d261aa8b489c330dcc3e54c13982613d26d4c76907c2160c11641dd863a07746d44e178016103a57bc70315ed385664a8ab300e5384e00480728c47160c5d741b18cb6003c163813b046e12d42fb88b9117620bc4438b8d036233bc3118b4296df2dbc5d74e11831a05aa6bcc2c31af10f9e12c83e69c1f1da4352861310d2189c182816d051538360af81889c171dc40014e098d661fba703c6eb18622fba57ac5bf15e92cfe1f88b3e8b171dac18f858d0f3d0f763b5858b07ba13d2702c2d30efd380e331877a9c030e540b283029bff139c3b34dfd80b209ba51ac4e914692b8632e800f058e2b826fdc76b1236246444e8a9d09ea1e6c579c3d515e537e63c5830d0f39123618e839a8903120424687229bef11442b14df5846e0e82390c69b0e421ebc182839a9be703541804df18d4a189a6f7c31b04e508b6357822d0c492eae34f876b175537b66cd839c96671dbc32b8b329bd703542b44de9896a0f8439186ad0c4908b6519890f0f3506be60181a08083010c0208766832308b40c881ae9bcf02dc05a8037011d379603785149bc70db46f180f3140d378e164828c9bc3096c12c895b1bbf0c344ac4b298cb605e459488f69bbb0cd412d82fa9bb71a743404d2b93f234aa6ecc00900e9375e0e686969bab0cc4199801c9ba709746e8c28f051618ec31e80ff08f207f400e4dcf85ae0042599c69d1665137e23d81030039137626e84de922f1da448b4dcd866e1eaa451c54d0a8e044407188a29b971eb43d48339141512be50483470f5912a63a487470d4210e434040e7895e17c42f984a901ce078a6e4c37d0f99081e38c837b0f95042e3de84ff0216081c4fd48dd8c9a192c204819d0019005600a88dd0d75307e2708c1f1645371e12582b5053137163b282a9055a049c0444dc381fe01ca6e0c28f007a2f5a6dfc10301ee0bfa6dec47907f536ee23584529b7303d406b4db7868a2f726dac1ed039d36ce19f80fd0f5936c607c83b89b5f03f40a84a0f81ee03623d2c18905210f8e18d87a482e70f8c1ed817282e3) (q (ReplayFast.packedGroup 6 0x27144e1858317553c7631a826700160fe423584710ace129417a864702d53c6e500879b1312160c4c74f198672007278bc47b0d213c5600e844918d53c4e12d86930d82308c738cdd51ce13c46093812106053c3e090803f011d3c3634e8613096137de2738df69e170d1436b87aa9b27096c6c947d58ede1f52784c4e1183e2ee42b44f079a920a42782c59b09c233f43d486c5154603d407f8c1f0ad22ee428c4ca789ea2bce26b89bc90cf1c343e8441584be00321b5cb8d11121c8c5798414804b0094433836a862f0c5c1cf40bb8176329a781c22103412d563a9874516a93c063a8874502f2189a38fc5b50d3a1c7a77fc12504c20c0c61381ef03a13bf66cd8cac98ab24ec4f78c5513b93bee1898e2b1df335641714ef78f521eb41a18aa29deb15bc6684ef38e161f2a778c38b005901ce28b8c4100e53bbe2e987c89ddb0e2c04282ae9dd70f5c2bb487f86360e723f9c87f0fe53ba61b682fc9a0713343084a49894604ac5244135826a340a1bbc37706ea00b2773c7111dcb1c3c0164ee38e821ce40fb82429dc311440e74bf7846e2fda040c02f01013b7e186807d10da2a745414edd803a0fdc2894edb97ae01d476cc01703113b5e0f982449dab124c2074ed38a56168c28a4ed183060a3a767c19f07120aa2766c3830fa139f62e88e7c9a93097c12e800c94cf08541224a1b88f6286c1dc83b501fa0b6400e81f105fe0bec5fd811904d2165406c4a1b88f607dc00e80f71b7e0bf41098267048a1afc0e842cf859e2aa2407c33d14cd042e085856483c31384591810b8ac6033c50d40e986361e14437890d123636041ce8a511722078408580e9101d308634c88bf01352c861cd8ab504e129b619b8c208a4f1844293860692f31e543c989788c632a8c31880ff0a351e062968aae8a131eac6db87a8862b16d45438902834f07bc0e9415796862fcc6fc40bf89ca138c0068765017e0d4c1ac836313162584168819d055102fe27089bd0f2e1394271800d0eca13540d3898b0f02271c1868b2102ae1ef437485091572271437580bf1386094c126867912c225240ce82cd1b8a23ec536806f1b7a07f426f851a817f1a6c4de87970f7e17243de86e909fe352437589fb138619e44e087690f3a0c5448682e3100602fc67c46798d8e198c657864d1cfe059434c450989c226f43cb81570f02271c0d3898b061a2c8427284e3001a3b34284876d0ed225244e081831a6114263cb87bd09fe142455c89c48a131ba43cb86eb062a270c2fa82e082af13542708781138e069c4c5830d137a1e5c59084e509c600340ab876512322a74767869b0a1219e43cf4ecf9232217454e891b10a60c343ce8e2b0e9a1da44a482e1138206cc0c1816b031e389415982cd1aa2258233cc6791d9b094c1268961156e252233cc9bd0afe15f448c885d153a246c3cb82e105c6200c0ed81b3017e19e43f989c30fb61a5c3498615093a27046dd8d0f8cc618e2284c9210fd60c3427284e3001a1d943b68769129227040c1863f0c761424336828f138a0acc3544b218f6613844de851d0a5204f44df8c7f027615cc55f87be8f03069c4c587b309c226f43cb87650f022c8428e85010a0a14a4296813d137e31fc4ce813b0f7e247c49088bd0fd617dc59684b512922714687828c96431e043be483d846e34ba3c0c1a7131613844de878112920b5c166892f12c220f459089bf0b4a0b5c2778d3b8f5a343e3d486d511052c8657a89210fd634bc55c8d0e907b0acc27089bd0a0214a43d689bf060a013465d8af48f030acc0d3898b0f6613844de8797060e1e04294813d137e31fc69d804c8f031de43338e490ee229f44e041a7834e26fc2948c9519f61de455989490f02271c59084ee8f03199c74f41a789c226f43cb87650b7e1efc48c8a9d107a271c3c0894905aa069c14685050ef9069e16a8765034d20f627089bd0f2e16fc3df891d171a246c42988c9107a138c590887d138a270c3758ecd05aa0b444a489610b6a316c4e0818f14fa198c2968cb18c9a32c43274ecd964227143bd877d0caa14042968ecc907b1ecc27089bd0f2e0acc67d89bf18fe1efc54288e5107a271c590877b10fa1df44e286551386140429686eb1d9b1ea44ce869b168920f6159883d1d9e25820d3c3051d9a069a767cc95057e24ba766c4e1137a1e5c16e84e509c600342b98a830f421da434d89c107ee060c31f483d89c226f42728113137e1e044a4883d192a371241ec76518ee1394271800d02be0a3c2828e14862b1e5c42e883d1232244c6a487bf062a1e7c2e4857d0afe078a0e4c1c900593b2e329864d0cca103a639c7190f95141e2838345068e31ca283c76505223b1c2838aa30f5d3b26180812301b13b1e3b2807105213b16196832b00393b0e3328af89d831eb43d4833915453afe21c81e298e700745518c729d7b29643498a2903fa11bc3734ebb866e2f725bfc61310d21a945bf4eb98e2e1f4424f86529d6f0db41544193857609540c98d509d6b070417d4eb38ed21db44a74eb1894600b2757c6ff0e0200b2541c53b187a2a0a297c0630a5d0c960f38324941f0c0417d8123141d3ab617d82fd038a3aae067801c9d5316742cc801c9d4f01bc07d80fd114a1d9428a4df18c2637c247ac7550e8a23d2752c8830f5607ec1484ea38b761f32750c9f106ba) (ReplayFast.packedGroup 6 0xb2730c78b121639845bd407789ce01da20ac7670bbe105203bc00908a201da7bec98513763df44ab4fb78b2e00727dac975137639244a34fb3935a1dac4e34fb192a62e044a84faf85220a2c16580749f5b040408182908843198c2104f5780523d5a7d5c16b00193ea61658f8e9f4f23b43b34fa5987e0032730cd5905c1242e189830d128514be4be883113211086034852f0b22142c2108e610256242a7cfc80f05253e560bf800c9eaf00ac1cb44219cc204ac3e385d708422af43294f378ed22702730c52f09c201a46958009079201da695c06908ee19ac1fd407780ee15aa619c02902462ee42b5490b8bc200ac79b452f80d211dc213c66b080101de07b812301ad01a603b8e6100d2109c7a6852f07e23d5c79d8f9f001914be213866f1f4a39847cb8d2a88533754148442792163d5c0348fa5084e3e7c73080771f2a34b469544279f4a242c7ab84e100d2398403b802b044a0dbc1c28c330d2234b421484270a5e145403385270bc135e64b589951af2254a7d2c0691cc201dc7d1cdf71e7728d40064d2b94921a42619c22513f20032034cd2b1eae39840348f4d00ee0fc479d8f4d18660032695ce611e9a01dc695812b1e7731a40164d2b9cc201a403b8df70cde34aa619c4e9186600b2695cf971f4a0fe2034c06900ee39847d38f5709c20e9c0168c1f09463ca479d8d2a9f2b0fa40064d2b9a561a421d3c4e10ac615946968f291e7501a603b8e611f4e3d5c270802b044a087410b8fa313f234ac224800d0852109c29785151e5201a40338b23003a3e542f0818b03fe0e9c2934f9580d2085c10e837b0f52062c7ca4fa7869a3d147d1802d145e31a42b14fa58036073a7d1c2250d213e8651a8f270ac53e7e016849b1bd713a46f54f9d9f3a26e43b989549f3b1db43b589469df7093477d4f9b89a612927ccc98313e639244aa4d059a0a255a7cbc46b07920fe27cac06900ce0d2c0ff801c9cc3198c7304f9393923e464bb8e9f12913e164e28f838d3e270a62acc5513513e06126830705c53df63b980029ef300ac1c64e619216398478482f31e393c9e1e4800c9cc31ea44858f5709c23c9c7c186671cc20e5c7bc8f811eae39847ad83969cc3044c7c285bb06a60f5432a8f7d0852143c16885311e923d8456b89c90f7e246c48e88c9171a3e2c0b68e611f1f09641474f7d9eae3df2730ce611f1b000c7c3ceb31f0d398673089409f1718a4624c9a313c2275c66589e295af1d144ce89c1138e27144e189bf125e003c6248c59096a2b5a558cab119dd3e16270866b1f093df62708f7c9f130b144814f8793ca1dc44aa4f859a5a158a7c1cf2712163d5c27083931ef23d6c7c0c5291ef93dfe034800c884310847bb4f7d8a2a3ca47844f7b92fa26444f389d7126a3d4e7a98c8a9ef3242c270802b1772158a7bbc3c7081d3c9e48584e100ee3c240918f270bae1f1c55e8f77078e194a7bbc00d008a1d9a7bac31b1a313c9e4858f0902463ca4270856308d60f247934f73831607fa7b8c78d13853dbe28f89be9edb28bc2b48f6b81aa0032485c90b069a01dc51785691ed30bcc3b3490b80ee0d347a2890b069a28c27b3c9e7137627b44d589f313e2277c3098da8874f0e9c3084f659eca1e443c6897e9ecb26143ca89ec9e5300e47944f638ad2009c485c66b12153d8663389830f2a27aa7afcc490f393d760138f5b8056178262ecc5d13e5242e1fe84010012242a691c01900360d3a03bc0771a46138471c4f5993220c6c4a74f359d66279c4ab89f1133231743f28a0280ef01dc6918f57005a08940058f3507ea3d427abc12b02462c8a7aac23713213d4e65d8d349ea3103c6374f4998923d244f24ad78a4a2b5a6f8c7691be13cd67a680271a46138400580071e12035c79480191e4f3cec1fd4d2380ee002c79a8f270c6a3d4401680d30256159c5dc84491a453d4613382211e97071c0b54f4993d61a744f74f319e623d2a79ac0771e6a19bc7a44f4f98a61e444c14f4d844a08743494f4980ee3cd4210834d1e8a3d227a5cf2b13e53d26016822518dd3c8679089e50ede26e27a3c7eb10793cd600583fd07f218d400c846b1e6a3d1609581230acd3cd6003802d157a035c10e85690eca05aa705c98313ca382c4aa4f2981e6035a03bc0771e523cd4270802900560e5c7a1c2630ecd3d060bc89c09e533cd427085d71e513cee214851495bb093456e4f398ca6059c3b34f3580163ce431a8f350886349279acf3900ee00ac0148f351e760e5a79fc00312ed3cf6164828a9e77098c31a802b001630b4332819d07f205ac00d81d29e6b3ce431a80770052002c0038f3501ae00646924f3980ee00ac014800b000e0ffc1a683fd003210a406b8f351e6f0e5c01a83929e5b3cb44d94f358bae159a03bc66700ed3cae3c2878d13d501de13380771e3b13843b340779e56002c1ea8f270cde18d41fc8f1d003211ac2e68dd71c7213543d480769e6732ec41e40778cde004c0038c4f00ee3c8e28e8bab9756271a627cf23138d01de015802919520e5462781d705b201dc0594f318f0a1e1c4f64f2f8ea62eaa78ec63504ce002c1fc8f1d08d6159c17a864502d53cb62c189d69e57198c2eb8f2709c23ca62b1849d0f913c9e0058f258cd60ff2791cf1f17553c863b4876b13653c7e4df89ad0a4224ba5d5c9bf135a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac2f08129023e02c41dc8203156e2f9c4e48ff512322a746dc89c70ed23dea6dccf4f138e3dec3cd8e5d0d5e39ac4ca4203a04e27044e289c70406267211dc20b0aa601a411d4a238cc6082c23b8591084d08ee80c823b1446208a51fc337147d2026404890c8477099c0e083028417082c00484e7079236e411d85629ec719547c88aa50d6d3d6e169901e8c1714a43054db98f5e15a4440876705da36e211dc06904763cbe2eb85d91eb50e9e4c58bef138908ee11d866704160f246d18069074d38567a4905b13dd0e9e70a83a70792139c3318f629c2b0e9c013802b0bc20fc42739062874f16ec7369029074e1954331800b001238543358f2107aa271c7a48f6108023d9c7b78f910032006c7978259059a06247d78f8b060a1e7448688c913862d4c62c89e2874f39b41e484e700120fc41f483a69f233e1c7a4906f1f22408a837c75113821894519890f12ee41b67158948a053128c38d43a787aa19542b488811cca0e9c62f8db90a621ddc00b82b12052313456b8f871ffd41a62e8802c8477082c1e484e7110201a411d85d71eb731cc016423b8476082c1e484e711023d6c834506b92ca160c4af505b93d626a44dc89e520b62772834c4e7005a128c79acfc31c2b0f1c00586b68427096c19482d5042508ee10584e7079222042e6802d1b4601a46ae8569019e199c11d8e1509ce35741ea86550cc63c8479885bb1f862f9c3b3825b20ca414c79a89f2a0cb3d2448d891911922a7483389e520ca278a833cceb18b22542832c9e1129e303c4c84e15878e0fc41f6801d11ab06fc3b382ed1f7e07fc31ac219042a194a11dc9c91c2a08ea109c2fb04260ed211dcfc317ce08ec7908f490b7619541ea89c11386316446288d5138908ee31a83ef1d8a08ec00e4e15801214a470a8514a0c714a41d35061933a148c497505f934626cc2918934a02b184c80a8868a0bb1a7482dc6130dd637a282cc179128d415e6ea82faa0ab0cac11d50538f7e3fa45a98ea0847706fc11d503b93222b944b34fe993262b944b44da389ce22046d18fe89d5700341958bfc841740ec80c8eab041629043b3504d8d3a2712105d0191d5640ec1058ce7209715a417687669d6b1a944e14eab841640ec80c806920963e8475582671d69412e6738e391ed9082e81d9019209a412c51a85630aca042c52080d303f2113c105800ca09701a480c904b207641465118766a09b40640348bfd1e7601a480c8bfd209a3db2827c69705ee1d9a826c55f14460bf2825cdd70abe40da5fec26717f941261778696a06f099c81b4eab8ac615942358eaaa08f25a41ae8992a08b034c1814c0196a61bac6005043893e128c3294f4b84ce3d2c0cd802ca08307040b5503f849616d44b5503d8496252281dc4e11e4940e612586a69d433a844b55011a02226da607c31b181d37d64f48df5132540de0e68302a06b096c3b350338eee14d45eb5031937e160c4da502f8aba0c0a816c0d30ba2159a800c6eb12d53d2e7a5802c9fff000c7ff900112fa25044b886eb0e3d3e2e48d8919123a232454e8b8d1f1605b414583050f3a1da4624502b99962782814cf4913ce27cc4f889df135624f44f68769096a14945588c58a04f3e1c79f5025833e0aa2792c6631e49408e4f9898512ae40863b68002a03f3fe4044452785a6149a80ec36312c1406e29a8ab2a033198c3358d2d07f60ff400c847709c2405e5d08766a02b1f943124f6f933a3dbc4d65013999a271a808c9ef0b06276a807c29105160b5c03a4ba18eca15a44408ba09cd739ac418500d98a61e7a805c83115ce2e1a804c79f121625045c889708fe3242c3f88940a00f021401650058f3e1e6c5e9869f130220c44ca4ff798c23fdc4bf500380960a420ccc4e9033140064c08e4912a53ffe4bf8e4912a100fe01f800c9ceb39d44a94ffd911623ba538ca7113093fee4c1897b0b0625d27fcc1290242159a7f9c5d11fe6159a7fbcb5313013fd64c58b8712ed3fce08c860c9fe303c45d04fef8626281449f4da3889e368a11dc23b03fd082e0e4820a821b113c0864fed81ea2e827d5c44f0b9a158a105c6931c9a3eaa0ccc02d033200320dec2e505c6082c0de47f1863625c2158c0f50fe106663b2819905613fae3b28c71145d36c607f8db0999b33344df4fe99fc600b27f3c02d18de00327f2c03700193f5e2e88fd69fc71a4410f86969fc326045bd89529fbf1abc7154fd78ace182408c80d6874f0e9c7848fd70a2939b62e88e6c9fbb25c41ae89588387070c34b4fdb80ce0032732c5631fae15a25e1cbc31cc93f661b1895e9faf04947944d7b816e23fc6bd80b298bb279c4f689f318ba1f945d84fd59a5a0fec23b85629f9305e44aa43a78ac60e9c0148bb89d6314bc3cf8bb117a5396672c894c88432d944c34069884201a475884e718660f1c1e4800b1fa600b47e186b70ece128c7e44fd3844a3f4611086529f9f0b541464d2b87020dfc016406980d211dc2108d2b0c6a34947e6c4e11f9728943b34fc985e615aa7dfc25b1f7d3f1e10e821703fd35fe1bf82611afd3ac61e484e70d2e3d344fc82f50ad604ac7584fc58c4a28cc463890f11ce1c944f78bb113d13f0e13087669f83071434b4c33825630ca66eccdd13813efe133818a8853096c2144fbd92d21a7c4b54fbb92921db44e34fb98256) (ReplayFast.packedGroup 6 0x43545eb5113807203cc03a4d558c5e3552888c47b08e61d0a887cc05015d18764a48977135a26fc4c5861d125d44364e0894913161c7c4e1510b929e1a744a85109929e2fbc4a151078efa02bc29c51058b3e28ac44181fb0f55440e07a80fb177a159c248860c821b04344a4510199fa070c4414ff3969616546418a91148611d47f98b50a1ff255c4d58275127943f64c8897d129e279c4d989d7126a43ee1ac861ca17716545a587a9110611bc23a8ff3217543e6599899ca1ef3d145a850f383f63a6c879828aa1eb3c2c5158d3a964308dc59050f3807601d2878c2b7058a2492427c84f1b8d43be0108512a1db1ba43e450eb930240444a9899502f20b0469050e987c212c2873c47b0dcd42de85b87cca1cb13842c885290a25438e27484e7218d438657386229c7b097471e50df8ed626b27f2cfe511f943761f089aaa1b707cc0fa8290a1b337240164a179d1e1e6a1bdc7cd0f920dec1be8a169f1f05b40258f8e9af701bc16b85311af5435e42188f6995314d46544e1d87c22b241248801118a22645358e1d09f52b261f0828d0516012c0b68ac8a1ab057c0064fd99fb225d20e1c6d90b3e1ea20b9ca2b0aaa1b340e1405b80b605ca869ca4b11c93be6129878b061a37e41aa8ef8a1a326045ab8970a19f127422a4f7993b204ec49b444b80523de206bc0290012112c06b856aa19b25944af893f19a22492865c4490d2143267e3838c9f8b128424e8fc48b2f29fc34485970192159a0f6c1ed1421431e0c1800ca18b113c45f50c38f9a43061128ef0a17f113c48250bd92fa0c344c84e5d823a049c05a452f8a5e1e6c3cf8e5d0d5e0c344ca4f1788923c5a77dc78b1df542ee00c847b16a141e62749078a17311b42b5500d8f16403285bcb231ad2048c794509d889e42722fac30d0f162a7442e8df905c21a6c2fa508b8f2a422a818d03113d542d612982e2a1670e243e550b1932237e44be50af9ec23ac47fd8f2d20621a946fc89891d2a263a856c3851b331b7c006490b921636626d1c4511b453cd600b8f3491bf139c46f50ab938e404c4c5883112ed01f64df89c712ee01f44c5417380a605ca854c59b09c21eb43d48335110611e423790a79cca35a2852ca090b42428e51487aca14307146f9509f80da1fd284ec8bf03c1426e74d8ea8a13307340b55097924e24a4418893aa12b1b0472d50938312058483d504184ce4102848c2670601423e3158a8716d9423610e82fca11709344004b518ac62d442b350899d8a0dbc1dc5087800e01d2842c2690ecd420e2708512a10325dc1268948a0ff25ec126894c9d5b3b147564e1d82da3872770c00b1dc141f622888be9cb711246eb4b3d84d2396c59e802ca0f739c422486969ce3096c738801c8dbf099c36f507984d2396a0f0cea903c13c6612d8dd51d5929b67568a6d1e31225644187ae8973225425c431f8f0a170c2e289fb1426162418f879ea0ef164c23e50719456042a246c44908f908c6118848c9c4307b47104e0f9c1e1d948384e0f918e2a747075075823203c40a7507382f237c2838c7fd153a2ec472f8804a0df0ddc1555063a0c606145158820a0c707e43628183110611240e7505b93d227640f48722a0af2604502896aa09f00a42e88bbca057236448e4bf7861a2fda041c0830019408e035829293ef13844fb501989d22e2279ac4e100e23cd2806c313049a0b827ffcec51dd309847744ffd9d522c8a7e2c3d300193ede179844b0ad53d8e19b8a2a9be709a46f94f4f9c3e06145154ae995d21ef279acea90a313cbe27385650ac6033c222801c9cbf15b421a85629cb7035451a882305fa15ac75488d3020611b42dc4407880e0032705c32b1806410256bc765060523566df85b891a7164c7db43fb889600b2105c01b1cbd07be5bb8301043a0742034c1f906a1008601080690f9a07ba101cffd19dd07be3358013041611dc213859d09c2198c69680210ad6235472d85110a160fec00480d7023202c401380290ece092405c800b11a616442cd8ea90cce15b403483d515ae27e450886e9036607bc0f583b91c162f9c5cf82029c1727144e38f3718a63cd47978919153a1e6c357852e95af199c33586630caa1c6c56b86b71ec62e7c70548d5841611dc21384e10cc619ac3b38d2d004215ac1fd800b0b22166c754851111a6199c2b6806907aa19548278fc311aa3d3c7df82ed05ee3d2435b8ff51f0e07fc374871704523cc462e8c490f3627ac4f286131f893126486890f11922e348338c489feb139c01680d30ad53ebe3b2855710453e464d884b513353e2e6ea825b201d3dee4f689511a9e264a71dc8471c753d3e214825b03da415a797cff51e5e262a79acc53201a241c542885b1fea0b944c24f2f861a26126dcc1ef0d2d2f064d1902b13ad2e3e76282fe944726d44d989890e3e251a2a7c9c5135a26fc4ce898b16ca12d411b8b8f1175008601080691e5d008610584770042166c213c663084d0a967be8fff04772f044a3876f129d04363b989ac8043082c23b8663084e288c7ae820b08ee198c46986670a9e15b41ea86550a161444754823b00160fa43b38013021a40a435b86531e6a2e7c152829d1f0e3e440598c5d1306255456b8020821b288c1058ea904760fa400985110a16198c33385bb0ada01a41ea89f91422043437481c503de)) (q (ReplayFast.packedGroup 6 0x159c5de846b226944be3629147225e18e28e7c627138147364748b5694d30b5c53451cb8036164c0854f6393e627944f789971c0e27aa73dc5d1023a3d8a6f9d08d1be639ea648c24b192147268b89180a2fb45f42034ad384d22b4a8e3ce2106010ec612088d30c1a0ec43bd51c59baa0ba426f846f0acd2dde12d8b7705f6033c06a8e21201d470e3a085fb8bf61de28e0c7850f7e46fe573883ea37b18043bc51bb967a00328dcc24303d607d417d51b791a63cba527c9c3131625244e08a4f138d2b5e8d98ad70ac9413e2638601209d46d60058824a36728d40e381bf1e5e00328aac5350ef1066683c8fc3011206620a6c2d9029a455287cc8c9138643e44e248318eb61e344da883112a146ae48c8a9d2355287e8168a1f0c7146c63c28ae89c5f092c71751af86e20dbc01651aba356262a8d6c8d3021546ae5288948a05b18f40fd86389ec7034c7b1902ca353092c15a8d1a96db469c069907916d9469e013802922bd3d8e3048469209d053e2ca8b4b1ec6390c19c8a2708ea290c3068607205a14d40a74fe18052455a532ca651fc12d9e00c80170dcd1b8e23d86e285730ae45b351a588f618e28d1c029004e034c0068ff503a211b45c74e958b063a52846d08d060146863a187390432090a6aac583127e35544924f7b9e421e7c41f90310d4a3cb274acf7b1d2a46844c84d559aaa353a8d0cbaf1a9e3dec352894ea33f467c4cd85211255467e28f8525125946762c18996a33725b45c8893ea33325ec4d8898f126625341838b30a32f0134491519593ae276c4d08b3313b1464e5398abd1549398e2b58e630ac9080e4f58955132e1c7c4f741e993d2269449b81e907c2080c6c644d38ac612942cf84d29447288c4db519193b227a44d281b1126d463e34e8beea31b24fc4b4895b0e3e25aa8c5c7af08fa289a8a0c99522822642885d10b12a52cee15a8b3aa313259c4b4869d12d545ae4b4895b22d625aa8c3c6390f5e0fbc513518583f206328c1c1fb031946060fe8350a2ff07f452350a5a14a3d8a8b3d1671f8145f61f5800c96c32d843de4d1b9a361e7a40fc81f19a145ee1b987a78f4e390a518c44f1461425616c853891870b644614f798e4e00b26fac9931ef237d2789c0070b4228ac0bf900e8e0326244d989b71376381c4da46ff84b607343808f130dfe00b40698301212a37528bcc7bb22ef1e144e347018e02072c7894a478dce439c52351758da22b428b8c01922e145ce31d863d08f23e2c8b8c0170dc545be00b818514c545b6030800ca2d708dc6004f4f8d8a3d3c8b4c63f004218ea8b3c55905fd45967b78e451e3d458e41181d0a2c30c6c33b50ad84c20aa2612c66d18491c9e2ec83870f990e8618d83a110da21c454e8b8d07c6179c3934f638f523d8c3d54d85a15a09a406a8d84a2bf11447fa50ad8e2a072c856915d88a21a625b6d0370019016e02d8b6ca2b7082c87344319b96167c2d08a2714161eaa024c269184e208c2188048a2b31efc3dd83530dd21b7a8abc02701a615942b5846d186e082c2dc830102022cf48ab8455001607428abc451039a00328aac5351bcd454e3c5879113e5324e3c88253192509961328088a2a30e24779514f8b2a1b143d4514d93222cc449a4bd18e822f4439d514b85b235c629b8d70a11f2ad447b473f83ea1cfa832c009001609aa717c7731c5d3c16160827283bb1da40ee4edf85ba3b7a703c69d1c0d39861368e608a4f1ddc29341b18a4a06c250dc12b14351e9e3d38c089bc70ccc6f140939e0a024a785cf0b17b634ea829c70d0f92173c2e987cb02562af4329802d043a1a647a6846f1cfd23863c788e098932bfc62446b99f0e4192028c76b00a1077635c81dca00b1ecc8294b3d81aa2cf27ebd02d1fad381e3c68e06909f0ad44274f678ee2423a5fbc78b17ed39861268e608a4f0b442934f1b9e623d9a633cc6720093ac66338eb09dff1db478d44ef8a5213ba5bcc79116f1303e3c38c0e83df096c0f74e0b84ce382a75ec1cd1d79286e0138efe8f4f1e9c50d4ea580363a92594c7711651207612d881c94cb3acc5324b318ee62cc22cbc5d10b2d084e1b78212880f28bc203419989ce0662693c5231a4d18c63d3863096ff1e1c5bf4e738ed639ca84fc00b1d1935be1268d6e915f1dcc457452b8a56427a856c715215901de03b8df695bb1e2c56e4ef589ae3bd2744c4e11d1108363ba820c9bc709646f142bd87320af2841c59b2105452624f840e9da309747684fed85da3fb27f8c1191fe136ee1e48dba89bf07f426f51478d8a18ea0dec031037944a63628639225218ea831c6c520c618ea8a2c4e714c1450e23786e0a283263c4c9913b130d440e4c583590c393fce2ca90bb16961ea40fe8ff317b2440c1a4513f9896262a89ec9e312a624e413a89a6a1ff43fc4f3513b8d3a37a289cc5370ef144de3a18c2f0995319663289c8906327845af89a4832f20c46cd8196a26b11bc31c4dd38306374a899c4770c7144c61298960a24b14d48924e058a6a3812897cf9718190af688b82bd124544b60b68292a257060c53051299f2e449e7f18db50d2d449616b877ea2472fb44b0512185ae230a88fc44b0fa1447607e812ca23714d40d65119859a1dea693c2c51a4d445e15a82b9125144566d4875d175934a669480e89b8b096427484e71b8a) (ReplayFast.packedGroup 6 0xffc83c840700162c3c2154407945e394c20343ff8476089c01583fb0cd6461c852423b844e00ac01483fb0cd62be424b870f0dd242940c791d50816066451a8c050ac6289400684d51eb6300c182842b07aa0ffc23c823b1c3e3c8c3bc423b97ce08ec51184b113e244f44cc44b19382463431086130f1a12c412589530ff2250a258c4b1112631ec42882bb1aa11886310895094472f9c8858a2313e23c3c4cc4a23a21646244e0904d0c43264c4f4904709a708dc42743fb9ede089c0cc86210ada191c2698f211e623d2478d8e15175e270448788d907f61034512876709aa155c18181b3138a26745d68d6d13690fee0cc84d31e42191c78d8e151e9215b45d7890f171a41e401580291446139c1fd8e5307a5288e512800d0ece155c57f82fd06060c140d981650ca61ba45bf905a89a700ac014859f145610047d7876704ce09a45128fc5081a0fec2694647985a41248ad4621844e066456b8c05144a0ff4323876709aa188478d8e150dba3d247988aff16ee0c146ea8f7b088611f448784a7171a271466d87228c430664790822715ae3c6c70a89c10dba3d247988c0507fa28d40068a250c423b5424c847d0ace033c00e81c105f60c140348f7b2082241c0ce8a8518922f9c8028a23133a1ee41f087008c433c8478d8e1513823d247988f5b15fe2f9c4b08a231a0a092c77f890d1892232440186130c4226d467fcd011349288e57f896113822674511914107c20d7435c87bc980b00ac01484e707f6158a323c22715ae28d40cc8a25001a0ff46028ed50932462c2b391db19fe191c8ee4d99929a254c4a389451a0a44ea68cc94f0496259a67fd0a5031e300c0ce8aff060a1dec1598cff137626644d5895712de27b44f383e10c2605e47b34cff97ce2f8c34d8d991a0a33fc4e289c1234a411c68c4c05833230148edc33516ed30161138a35144a0034602819923b6191424e856723bb1eb419b82ef1c21476e1138a35001a194c6018a270886129423a87a8a3b326ec4d58957127a349c4f351a58dd6270434e8d989eb706745a78be5055212747ad4c05946a089c006801303320ff456b8029214a47543258b4d031e300c2b386e9092e2f9c0478305066a0ce45119141231630140a9869b220e0acc6cc89f1227b255c787c9ed0e3e279a6ccca23228227048c6835d10622d843de824b123a25344a9894512a22e3466548318eae20c256bca350e1e37dc6cc4227844e41e40cc8ad722b63c3c3358b0119721024512800d1aef1d9c82285571aee1c6a787c199044e2b5c8ad856d1ede2c047988f1b1c2a27044e2899d0cae26b45d683e10eba08b2719c99d18920f844d64b0196da355c0164ad7844e41e489e8b010cd61dec65c8409144a00343b390450e363fac56b91b3019e0bec14180689973193c32582230e352c06580840f079a139c2b14b0189a2089c0cc913d0dba41e48b384e71e5e3f0c3b38565002e092412d8cb91e1e3014009909f160238cc8835167944a00341fe876720e21c6c56b91b31fd6033c2b082fb08fa2bc289ed07916da37dc00690ff910a1b7a536c40f147f3f9c442c7110059089e5368a2b1f5e3f0c3b38a25044e19ac2acc409213d089e5368a2b1f5e1d9c51282670b3e06645138fc3080222142ac86470c860f347fa81bf044e07dc3d5455994563ebc82483d30ab228fc5f0c71b0d6d2216536904914563ebc3b38a2503323efc7e1859f144e2ddc8d2909f1fea100c442864d0dd23b0a442c1bf1ede15b410a81ff0d363b0c5f08885136e26ec37589b497c32f844ef488595fe271444286eb139122164d289e107c222145c54ec3a21a2712536c199146a29b487f866b1d861d94273800d208a1c6c8d98feb05f60cdc6ee818ca08b19340cd8165208a00b287fca6d146a066426883910eca139c20783fd001a41c438d8ad723663fac2b0918b1bba460a838c6531fce05948224da1833a2d3c5f282a90e360b4c6d04b01a0e2270c58089b70dd626ea580d0ff1602277a87fd0ff0dd644f2838ca23137e443489e50498b3e289c51585a1141207148b3503da07a2524546892e9d871d9c2b185651d862892536d0710eca29b436584490f5e41242b350718ece41c452091d78d9a1eba8d2ca2b079a15643258a3f0e3545064c889930c2645028bec95f12ca25744b489670c2637a28b9cb8b13493c665048b7c9d870f34069848d8c9e393432541998cc63b0c83c877b033200a401590a523aa1234584917d15f206740af870f22e60b6a246c6630ef629f429c912f05ae327461b81ae8333198c761877b20f20fbc584819905b6096c3b384e7218e3c6424683f32349431e33190c722e5123678c83f30d8e2c7c2464199a0f2198c0cc88dd004e2db438d51d388120fac46f51d1879a00321f7c6630ef629f429c82d7193a3d3c005882507de474a7a7c40f23a22982761c6631e9e00a401590a523aa475c2058ec3092e461c2158a3507e645f45138c02a3af00ac8c3912ea3ab127424c864aa30f167c5158a271f5e3f0c0d7512f946a158c27390d52289429632684a10c9d3d3e7a790a50cc644bc515902d1f5e0fac7e5512fa26a033c55186390f5e0fcc5134f4f8cc647548c38f4f225d4756331859f14563ebc7e1902d23a70fe47bb909ea30f28d489a80cf154618ec31c91871eee474686a864ea26b))) (q (q (ReplayFast.packedGroup 6 0xac014810b072a067458590a50cc619ac7908b3d09aa3dbc5eb8f311e923c6c4d68e151382404c3cd890d113a0eba5ebc70f14b12cf613390350ac615ac10582f51c210ba632382670ece0ba4721855714d90ba6085864704ce1d9c0b9802b00520e545858b3d05d2155c3d64b3d94da159a585c49d09322d3a536c2670b3e28ac513887583820c02323c10b02e628bc11387671f6e00320ecd0b910e905ce08591af02e60764331866b0216191c69582670016001c1a98a6d1e622c3c78d8e1517ce103c4e087011fce194c069816506020c147bd90f9121929b60ec866b0cc6191c133800b000e042c0e68a6d01a60c0475e864502d607e40c691c520f5134e133903514be00b47a591831aad076608586471a56099c005817306a627f41b880d314be1de43bd8be7056607647988b0f19721934207841f02be059429b863d06023c847a48f63060a1e744e2890712262a143f58df51a3a0d36354899883b327f406983711a56099c1a981cd060207647a284df0d2d076618281cd0ef60acc3bc8be709aa099c0058e550892375455e8ebd069a1ba40ec840f0c9214dc0b5898b02da26b44e389bf1392160c81e8d5483b3193c0c7842b1616134c3de891b1232214c54e8b3d05321d7c68c824b129a254c4a381d912a92cf64ad896d20d6466a269c7851d0e25b44cb84d312a92af63bd800b000e3d3c58482da94bf40d48ab4647821646bc517810b1ed240d4085864714be2c3c0b9856b0aca11b41058c3708aa35fc1e68fd117c1297e517866b0cc605cc0858a5f01a6035417a8a6d1bee456c5084a5f8cc605cc085856b0aca11b4228915b0b723d3408091ba8c8f05cc08589fd0c8e32e451780d3206a3f842b583cd1449191e06991a7001a13a432349fd891a2af452f864c8c8f40d42b2856b186e11b422885b9001a0404134908d167905ce08582270c8e002c133876702e62c3c4fe866b081e3f9c32980d302ca0c04513859f1486159a4fec10b0c8e099c3b38173161e193455e837101a627f2587c2250e3527f6085864704ce1d9c0b98d2b17ce0d4c0c7816506020c1419a8a270b3e44d42b3843513fa2c2e4f8899912ae134c4b749fd93fa270251bc6eb13891b4e3c686d2943b40048c646218c4225a24fecbe7138a270c375878d0d3a184c369c68120562e8a0b9c2671d2205cc0e687af143a0c02323c227145a089c3b38fc305e615942b585a10c8e00341e68fd317c1191e78c800c844f13a4842410b821610c483c8667044e00a40158705214a2be4325840d0926003413386df02ca300c18180cf0c8e1d041d6877a8c8f0c1433391b917be1b4c790876709aa191c4dd89df135627cc4f3858307c22c2c62e46479e423cc47b789c71ef6243444e89c1135a26fc2c183af89ea0f844ce4227886241e433382270c8e099c58e802d01a60bf413c877b05b20ebc7404647886241e43338647001a139c449820b234612340168409047e1c1c5e84227886241e433382270016099c58e9045005a1bec069882305fa0c0c0b081650c9e103c4fe801902062ef24fec35107ce27f416b808b146d27f66b88bd6844f10c483c86670c8e00342738893044e0f347fa856b0e0e033c32685b9042a11ec239873c9127158c2b280d323a21232323d0791602308c00680cf145e2a4a113c4310416199c327864b001a1c1c72684e703a2034c81a8c3705fd06664ec89e922e62782085c1990f4e41e408582271126191c4fe8267161e42943358a2305fa155c3b34b0f80162c3c3d38c031d8a11cc5118ad7881610aa511cf3109623c6a4feca2f001a394c46ac40d13f9224e015820b0cc6429444986e30c7618e40af847703a22352449c70f0dbe32bc206800c844f042c0cc87a7041641e41138f310dc60ffc449800b04ce288c3358f1b081e12c483882fb043e1c6a511c2671aed224e11381990f4e41e4085820b0dc60ffc7a48f210ada00342739035144619ac4494a239e923c8465c840911273c6c4e18e1513822ec44ce890d11922bfc6248df107c241621ffc6630c7618e465c83c708ee28940068ec51829089e08581990f4e089c8ad8b00844f1e9c58086c714fe3ab40678dbf0eca1a342b5410b833228d4721810b15ae3014798800d144a089c36e83ff0ac6159c26a80cf112619ac20590a5080e3d6c86a8c0307aa2f9c0eb830513923d2479089c3144627047bd8613121a200c464903f20ce19644a94a2393ca27bc4b6903912a9224e72186dd144a3cc478d83fd0962300c17d81c1003a134623e84970926194a258cf211c2a27047a48305065238cc7bd4407a14a300c762847d092e124c32543ff805612742218499169e3b140d78652844f301451a8663214a475486a8c03225e18f41f98ec48217066451a810b0eca139c113800d07fe101c33590450e363fac10f82fb06520cac0c644078332390c11383ff0dba042c2738a3509a2103c8b343ff8216139c51a8227001a0664721876509aa198c7a790c7208a230c38d821f05f60c144e289c3135a3e744e38c11121a22744df9013125e33444a443fb9c5e24ca11dd06b2199089e08581991c8628d45b690ff1459042e0cc85630aca034c085802d1f9646cc7218f2f079a0cac65c82fb0cc63efc36e90548217066451a8df71d56042a0ccc227005600a40cc83fb0cd6102c57c84970476) (ReplayFast.packedGroup 6 0xb4069877b0ef214cc29a904f081e193c5a6816506020c0c1d1811d05b618342c98dd48217016c03481bf0cce28bc085800d112646dc2c982131d8a090411e802d06e22bf45fc421380b601a433381bf145e042c00691b7112608f47fa83cd042508f6333823d237a2c32109c0690cce28bc02d81bf021600348db814f206a192c37487071fea10d45dc902d149d06fe33386fb19c605cc8db843282e70714361869280d3016c0b981bf001601a426186630cd6103c268802d1e96084c8c2834c89a3099c0058007004e0dc438d9070898732e4219c7790a66103a034c1bf04ce002c0b980690cd6103c219834d1e96009c069871b06020594329434d84ce057c0b0834d0ca510ce0df800b00d219ac207817300b6053c3318f491e42195413380071e620c142198f4b004e1c6c8388653169e0d4c0c78be7135a0ba43ce890d1192214c20e8dd52066164c73d441d89a234141d5841d21ba419a219c305037e002c034866b081e016c0a781730cc61b747a48f210caa099c0038f3102da057c0fc865311a61ba458791671b42129c5f382e90f3a2434487890711922e34542872313e23a842cb4069837e099c0b9806908663d2c01380d30e360c040b2864c8867099c0af81610c9a0d3658782fa80d3016c0df800b02e632e420785330efe001c0a780691e420d346ea83330506373c2c984c31e963f5c5dc8432869b3d2418282b3001632e42078267000e3cc48c28f4b004e1c6c822864d11ba0d4c0c78be70aaa13443ce8d050756243448988530fd610741a689f0883b18843758a1d1b8e2652034c05b0a66002c003814f218e472431d8639030201a420e88d301f618222cbc7010f7a0eac269cdf119fd06fe517805b029e05cc2dc86630dba40d4085818b001a134c8db801b20aa0cac01680d31ffe06fa269c05b029e05cc085800d0b72198c81a818b0dba3d24790866b0caa3cc42cb876704c22f9c17481bf01a60bdc01686350ada234c3cd81ff122608a43f584d31d42254c4ca896b05763602269c79b121e2e3448688c90e4a0eac83389ad07c2134c4d546359e5e158c0ff83cd0c6906fe085800d0cc640d40c5814f0dba15ac2b283cd11a62f840df8fc705fd165e02d814f206a05cc3318f491e4219ac32a8f31060a1d9c13082ed14822f9c2b5856d086a0ba43cf890d121e23245c688d90c8e165c1d5464789a23a843928f55100a411c4f642e993e60ba44b64597a0ce165c4d645b982e6016c0a78a2f1972042c0068893078e0f344698ff50ad6191c816805b029e1b74326821911a606fc51790351ee6009c2dc4647837e009c81a8215104a1b740c581ff0b733fb43b3459787c226ac4d384d38dd626921d7cbe713921ee480243ab980e279a174c99706ba3d8a0ecc4d1221a3a820b9c173000e002c0ec866b081e28fc02d817303b2198c0a782e91a56073413380d306e20c041828ebd0dd21914269816b238a0cc484941d980b6053c0b982e9039a099c0ec89fd07020dc40698301060a0eac37483af09a6471472d8dd48aab27bc4b6895513ca265c7e4824b1641134e1a98f2117ce271c268c9c90f0a1ef448c8d79153a20fc262c6af13810ebe0a782e913fa047400580071e9e165c2998dd70c7618e42aa815f0c12107432743ab839a099c0a782e913fa034c180811d00162964325864d1d7a1554207815f0c7a14cc1d2c41d0c110ba65b690fe83b338e40b9ca2f03b2198c02d814f239646b40b982e9146a428401684df1aad0ba6442800d08a224120ecc05b029e28bc8e591ad03b227f483c8b01001a1b24228802d0e2224120ecca2f02e7469c828410b81aa076451a405b82e6199c08582e9000e002c1338b1d00b600a438290a515f2192c0ce815f02ca3b540098395011e075c3a083ab07520e943c18301221e14e202dc05b02e6199c1748b1d001610c4085835313fa34ac1b880d3075e134c20785b90c8e375419891c5098a090c26886490e791346182864d0dd21342323c267000e0c040b0900f00323eb45de45b9a2ea44d40c185b9020210a2269c2670cce192c32786e902be059418083050666298c268c9c917ce3cc43de8919153a3dec4e343af85d2042c69581730862099c33389fd06e22f9c069805b1e620d4c1d7830102ca193437484d1139226fc3de8919153a27247ce89c71d2a26b2268c66715790ebe61b8bbd073b006461a405b85d2099c0b984310cce042c1a986ff0df607346368bd70c9a1a4c06789fd1a56063c34d86bd06020dc4269830509aa27245f38f9d202626b402d851d1a6e0acc4e387850f364704486891310a61fac1d785eb073a262a02dc9c70f0a1e6c48689c1113a211c27c84f512c2252402d898a875f263c4b28dc712990ba60b98667145e0ba438291d50c9615ac2068f6a85d305cc218810b0cce27f41b8838101a6297c2b58269001a0f3484f417382e6042c1a986470016099c17483af06da301426a8bd7182a198c3358f250dba288c59e81d702fe057c0b083011ce215842ab84d0982b2f5c26a802b005242940af81d7182a2cf42058af9092e10ac1ea8c4f18930b6447c4b3d9f3a3cc45f38f1b167a3854808903120d6270430986eb174632446cc4c1589aa451431e88c307aa313a5ebc44f17ad301671c8646967b3d247988f9d1e3638544e08e330f350ebe174864702e6)) (q (ReplayFast.packedGroup 6 0x198c81a818b0dba19ac024805b0b9a00b41b7905503320034207814f15a50666469804900b61734016836f015a198c36e80211e9219542dd8199079a15a4067801d08fa17fc3b382611fda2f9c1dc89c50452272460089c283330dbc0a783d30abe11145c740ad80b603b401689fd021202b43b2902e815b38e402d80ed13fa00b40848ad3029a1234024800d0bc20f3405683b90bfa1de2056c0491d8a164c825404980b616ec0568667086203b4024800b04ce2c7401685d101a604ac0948c27060640dc8228be5060a06cc0b081650dd2193c20782271baa45d47908199138227b45bf89f2844f3e744e4819997ce3cc48bc8919153a271c7bd879d0d3633b2024c05b015a199c07684310b7628bc81a81990df605cc3268f15031e033c17785d10092003422888810d2215b461b869b184e09844e48be722ee3e741a6891b1232214c54e89610f36089a1a6c96115ca262a177c9fd034a00b20ccc0ad145e40d4218805b0332009c2e880d30092003417783cd1102082c61b81d11a8d0bbe02d80ad0332009c50d86670342193a113c9551c52265a0ccc66701da00b42f0810b8e0e05348e140ed893e128c32540ad80b602b411380ed0016099c3b3855d038e009c09590370e364114664907081db089c51680ed044e02b402d85bb1f86042c01385d101a604ac0068be7069a1c6c17786b70cc619ac20183cd033222021a6d04915550bbe0768fc3015a042c013871b1ad506662cf8a271a8e06cc4e48f71200a270448d8919110e1ff44e281990dd6295a0ccc19913690ba64f889e70cae26aa085c05b044e1d9c006810b0bc1087e23c8426821716545a58a271fda11142b440ed815a016c076876509ce157408581c7004e04ac181903702ca1c6c66c41c7805a071c18189fd044a19ac7a8410b945e03b671c9035015a016c0768663043e042c109802d01a6012400684511102456c34880210c86237a10fc0ed0cc602b402d810b20d2084e6ab871103961a642af845122fe37ca085c05b01da19ac3318655206a16ec7e18f311f3a2f9c174810b1ebe3d64109895312ae254449f894306ba381a109c2e91e623e740858f5f1eb23d245008989133210bc802414f8436087c32940ed815a03b40a7876704d200341f7840907d6237c65c414f81da02b402d85e1029e03b481a805b01a604ac024800d08a222048ad8c370d220bf4374826108a222042b685bb213e102457f854e809304a4095804883bf1e7c3578f5883b32f9c4838a8522f227220a7c0ed015a016c65c8f5d1e6240d47ce80ad00b616ec01680d3143604ac4e48be7200a246454e814f03af28940e0d1630605053e7a48409079a3854440856d175d03b681a80ad00b6174424689fd20d206940848f31029e2b4c7e1800d078e18e434d89c70b762f9c07641a58e22072c34c8ad31159053e056805b0ba227f424690351f3a00b40848ad3001a0f1c20483cd029a062c7e186dd1e923cc402d85bb17ce042c174879b1ebe15b4182856903fe033c00e85fb08f9053610c82150c99042e486890711922a1480289bb13e227b44f38b331355042610d821f0c9903b64e491ab200902b602d802b208602b43b38fc31c4d02b601580290eca28bc2ae819d1c0101a614f877a80b7016c03480ad0cce1c1426091d50e821ce40fb88d30c1a181c2b38535076241d2056c05b00d2042c014814f0a76084c00584c309aa02b40d286630cd63c9436e801305de0d4c1b6814d069a076407681d702c205fc73840ed97ce1b747a48f211e62271c4e291d919b63b1432a85e315d21ef448d8919123a232454e8b8d1ebe1c8c39280ed094e118c11481df0c1a052c00e81c103fe05b44e084d302110d36133859311a6155c762887485df0bbc0ec8ec5075d0bbe7d788d2834b099c00590a50ef61de40af81650a6645141fe86dd034a0e8c1d481ff0602234c06781d900390696852815f23aa382c4698406815b130c10982670016016c034810b005600a40a780ad0cc63c9436e834d034a07646ea8b77072a2c2c166856705160a340bf89f483b3110c56f41a580b601a4014802b0426130c1a680ad0cd6198c32a82670216053c0ec819d1616159c06782ef06a60bd40b5816d138e3b0c1d58d051e9206944f88f751331069679089ad1d860eac6828f491e6210bc0d28a01121a232420e85968407080c4f2442f9e92246435c8a9d07c229444c342ef833a099c00390ad1eb6124c29341d980b601a4014802b0426130c1a6814f021602b433186dd00163c943358267072a07641d7918502d60bbc2b38499093a194a1d7c26705f60bf40e080cf0ac22b7c00e41d9831e0764601434d84ce234c2ab81c11f5e0c041ca81f9033a4102056c4c30426099c005800700b601a4085802b0052053c85291d5031e06740af8165072a0c0c6018557015a431c8e4863a815b1b7405683fd03b22b7c6ea41d9860a3c847a48f3117ce0ba43ce890d10a623241a6879d120e2a141d781d8869b2bfc1a641d997ce0762056c533081612f43bf842f0c1202b400844c39c72084a219c9e31272349c4d3441d8ea2473a1a6c41d1359084e0348a2f00b6042c0a782130cc61b7401088d51f9508f667b89c8842701a4517802b214a06fe7e181a082172f5c227870f218a28bc469856280d3016c0348667037e042c0058267163a) (q (ReplayFast.packedGroup 6 0x1cc41c80091cc523fe270827f0ecd04e627085530a2615b484183af21ca288c2ae85bb138a3d2457f81388aa70ebc87281331446157428e85310eee157c5dd8f49138a17fc37487190aa615b401685d9216d17fe2af87c90f9617644fe45539ec217fc4e3413389c204cc2a986631c4a0fc43b3850b1e1201140068167214a3ddc32745538266285447f877b1776154a47fc4e102661df42858e3913ea3e82099ce03026517fe2ff890f1222244c5c688bd0fd623fc4c78991130e195c5a248ff937e23fc25a87230bf2195c09d893491ff25744958e5712e508061e6864a8267285409983af216e0ebc50a813304022bfc2ae84e10ada166c7b08f49138a262c3e687c902461ba42b584350dfe27ac4f28b5721a6376a37fcaff0bfe243c5c68b568c6b103c32542018aba288c0c581d58e2e447a0c5c02d02a71c643e4413382661df209ccf610272262c2ff89bf121e244c5c687eb046e2d0c4ae8e2d12e504ce0a985d70bb2101c2dd83af19f6062c79a88ff18be283400690a90e32080428e855d09c231cc1108653079a15a42b68ea903aa262c7a489c51ec204cc09cc41d13c904ce2ff89bf122222f42f985f1026604e463c418b8bae176420385bb14461574270818b005a2eec639834b1e921b7486489c71d52146402586ff12e2256c494863512851bfe4e28f491f0e312c4e0841d23221bfc4858c0f12810ebe1d789f587fe28320a9ccfb14461574270853102a631042ec80131516379a1d7c3af0abe3de20a9ccfb1446157427085310f0634dc3bf90830a26145c7a480131f0e15b402581531cba1f443748203145a27d44ca4a2d87c633544c389931286184c3c38d7287c72bfc8e688c9145a239c54e83e31f61054e0a98de69447288c2ec85d7005a28d61c48c72945b2bfc82d8725221216d47aa4a238abe287686187c893ef184c59449f592d627a44a9878711bf0c6c8d44893878e3f52442c5d70e2642720a9c15301f203f428a48758cb208b23e3c009001609ac62847b980c6145a3c1c53109c2379403782d7213614c416b89f700421dfa39eca9d1e6e37e2393c6af13891bfe5e1890d1226211c3f58def1cb11ae63898a3c8c8f1dec29882da8c6b0afc6b746219a5a1a621c6c38d0f8e048c5df8e628bff3ac43d08769217916e642490828b2f13842cd90a90f5a21246e185188abb15742afc5d71581157610384d10059155e3378a788aab1db468d45538dba00822a7c3f11049149e25a85b50d5a1c8a268c5d91b91130e207848c897b2984412818700360fe2258d1d5079a123210fc21f0041118e76d88fc88631a6c31c8f48885f1c4434c43ef815a1c9c1f74427a322264a20ec997135227740d8893a880f002c016840f0e3231ba200c2d711f10fbe05683ef0bae00b41ffc71917910ff6309913a87df02b41d783b1958200b21d7c3851ced0e8e7aa839a869b2b0451e42ef83421942113cda912cd075e4298b3a81df290c6f540ad80b616ec02480ad0cce10c40768a771f3a03bc2e880d30256075c3b28a2f157209e43bd8c27060640dc8228be705b20c1476281b30dd214e44e489c722ea270c1098b7f1e59075e02d80ef015a199c09580d3004e3f0c0eb86fb206e35aa0ebc049015a03bc013805b0ba2034c0958fc3044e38e401381d6844f199c00581a10c9e102455c81a5a12a1dea077c05b015a199c07680490bc203b48348707047e2c3460585ff211102b602d80ad01a604ac0779037145e016c056812b01a603bc81b80490f4e17440d286630cd61d9c134800d08a20bbc44086430416439c34841a580b601240568fc30256034c0779037140e06943b38269001a427c0dfc3c71049069602d80ad00923f0c5f380ef02561e9c0698a070ba200a42dd81bf044e103c1e688810ada082c87386910dd20692113c05b015a06fc0248fc317ce04ac06980ef206e1e9c5038f9d0b76192c37482ef001a09a45698c270d1e0c14440856d044d0bbe22883d3038e22020dfc05b015a01247e18be70256034c07790370f4e281c7ce85bb037e00341348c271d5a208c1828449148e2204348856d0dd2089e4e389c904271e145b987ba838f11dc20041bf81de114402d80ad0ba2012409587a71102082c87386910dd215b40698a070b7610241e984771ffe2f9c0d2c9c5139245e47ce8919153a271c0ccc9c10d5e2eba077c05b015a04ac0698027009206640e0876501dd066601380290e36002c13384d119924112077c04900b602b409587a7023e174401380ef0cc619ac5118d47077207ac0e840ef80b602b450d8be7004e04ac06981c1144a09a402487a7005217442dd8cb908120f34440856d04161b8c1ff89c91c2a03564e189c1146e03ba056c05b015a035427384e9033200345eb85e08333157427387650b9a071c51740d5809202b4652805b01aa06643318213034a2f5c01641a580b601240568ca501aa06643318213005a32943318213037e410a0ccc0ed0bc1035665285cd01aa198c109802c81ab17344fe90ff0b9a069483440ad8092016c05687a71c860db41b78553005a40a4536849f0d6d02b6024805b015a198c33580d50eca139c274855d001a071c82185cd02ca288c18040d59c7202b433186dd004219ac024805b0332089c00680d51e363cc42f08f5d0962410c77481a0844f23542f04199815a) (ReplayFast.packedGroup 6 0x4cc1f781c30b9e2e6c3e486e912ea414c4bf89810d3e101c4be87790a661c544b988c70cae239c868440793021954331866b21a21ab438a43f98386173c09983ef20a63fcc4e343e394fa101c89a85330ad6164c46984e707f240b21ebc6c318761cea1d7c1850c750e361c187cc86971ad46b1420b830645a2101caef053107a621186508387175c5d48133038607a433185d71736101c526834b075e45945ce88dd0e2e0e34101838b09aa28bc5f28ff904161b8c31c83d517550ebe1a5813303d2198c1f781c30bae2e6c526855f071a13441d7856d206244d405c83d7131246744c743d7a0223fec4e3906b0d3e437c77c43af8266070c2eb8b9b03d2198c1a58a4d0abe0e341018a2f09a20fbc1d7869b0c7605b40c1898b1f3a3d844e38fbd201239d471d890c875f29340f4834b0abe0e34268898b0266070c2eb8b9b07de3d841d789c70ed61e6c48987eb148e25da1d7c9b912ea257c4db830d1c5a366c3d0438d8cc62be452e848c8697175c5cd855f026607a43318a4d005a080c27384e91e9d080e09981c303d2198c20385d70ac615ac10586e3019244cc00e41e991fe13442eb87cd0f920d4c0f4870319462a1a0f4c13307de070c47f84d10bae1f343e487031e92262c3748f2103d215b48088f45086a0d2c4738aff16ad07a609985d70f921c0c0e18f4911fe1f343748f6f07de13444c581071e423d8429d854f12ee26fc0f484d50eca13a457f83af086a3d141058e9d04061a140b6838d215e243448788c9113a2e3446c84d309ea416c4f189a307ae11921c6cf4913ca22b44f78de91351080e79083e3040643ac4f141e982660fbc47f85d70f9a048c2b281c309a2082c74e856b086a00a4731800b0f921c0c7a4838b0dd2154c4bb8253149a0e340c481e88d0b3eb480743e39e920f8a321c3cd081d0f8e1f182028aa745f44b5454f9e4226e44db89b3145a153c4cd43afa2823d247b0834b11ce0ebc37f89c48a9f195c50b41c38bae1f243e68ac10e1a23fc091854f0cc633f40e1913509be217a2a7c8ff0266175c3e4870d0f9a2e6c2a7876509ce13a400686850aa628ac1a28f128aa7175c3e4870d11fe2e6c37484d11d85153e2eb87cd11fe048c1c584d10c8604cc3e4870d0dd22b045cd83ef149a0e44619838d1cc615ac2b68a2b0b42441400484351caa0d1480787ab04921a6c21581e99ede154c2a79141137e240429c87790caa27043b789b503d21e54309868111ae22744018b551339240616b8aeb0526195402589010e8e1d243b789e313c2268c34090d31b1924064e08f6f136a13e444c889f14962e34480905a936b1d744e28de91339154e4da8975136e26cc516899b0f2a195c2a98dda91ff175c5608a4d0059190e2eb87c90e1a2b043e68a5d0c86048c3bc88d509ce103c20f8aab11fe28ac89a4aab8bae2c5c3e687c90e1a297409188d51582139c2078ca306a62e6c543ca87137d1a163d487ad0d0a3d12543c92f1382262c4e286e9190e1a745f78b9510791986330864a911b082c8738ee08a9f25ec4bf898112fa0ff44b944ad82ca0682232c69f0f0e285c23284ad096a0f9444688790a9e06dc3fd47d38c7240b4371430f8fa61f6c3f7881b036a0c3c06182e4862f357c18b42338d4608cc3924a4f8e2a25fa4ffc9b113fe275a526c5d702a51c564b98b3312f917661848a128baf175c2ec871500591236331848c948f258471689c48e2b291c6d587150bb2175c110821d13fa391c34c866b1825291e10385d7148e1c2c77986670442085c55c865117a2108c5864a47938a293452386591381291e52689c51386175c2ec8a4f150e19ac5234a87937e262c4e0899d14db1a74599823714bf1ab45a14a4f826626b2526c5d90bae198c523c9fd18e5290616682591d9d28fe4ec89d70b6a2532516cf91136d1d5e3d687570f51288e8ca89b0941b009c01589fd10cd27d600480d10059235646a856a9203184c3ca868091ff199481648d589320f3473146878f0e1a045268f5e8a9f153c34348ad93d6184c4f2489388120f4a442c95112a630444aa485989c2159441c8d689093004c0574181830218ea402caa3003a1ebc0fc863a8eaf2f8c6a9468583fa450a2ffc8590f59154e869872281a30344731454f8eae1a12203d1d5177218e48b88a1e875f27bc5ab899686973d247b08a9d0ffa0d2c7af8bd3100a42c21a5c9ef13d6376c4f24247930e23cc4ae41ff92ca2f3c4c741d591aa00b20b4c3f11f9504ce099814f8a5a325a09cc8f7150e16d2099c55d09c2288c099870d027207542eb85d902d200b47bb814f195e18820eac70d10ce075403b840f1c8e3ce411086b682d304cc09c84e10ece1c342eb85d91202101c28c8e65007622b209cc4e10ece38e46c28269110a0034506915e8267288c2ae84e1026604e4331876702d207fc1f8824703aa3ddc261864f004e389a123c5d70bb2130a0ffc4e1205a18f4754827d02c6146401d826a82d313843b386631c7240d4134854f001904e60b481391446138412381ff1126427c7ea41ff8272091c2eb85d903fd091e01088490db907fe7bb848c827304e40b4c6670e0617fa09cc3af1446157427085532106144c28b86dd1d5204e43c1806306962e643b3816902c607fc123802b004e101a09cc4e10aa6145c1d781331446157409c81d511fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c4bb90f5138e26fc03f82bf135a160c0cb898a80ff25844d689c712ee06243b0874b09b6160c4c590ab201639ac15d890d0b861714429807e8443199c57580490cce05c629c877880933c2c33391190092002c69c83cd02e21bec32681a102121a620b8c66722320124005822102e22722110c6670e0619340d0822115be17ec3e74189939204cc2634171809a199c3bc85290a66446453b817107de062458b82f88313199c3bc852914ee4464024800b1a7205c41f79125009a271c3d9838f1e4210341e6800901161dec15981890dd21c1c01686030172298c1a741898f6619340c781a115a625dc0a6890d0e0a1cec34d883e82e3013466e804d0cce44643bc851d0a6614a4024800b098e271c3d98be71e563c840c483bf00121dec1598a770b1a05c4374864d031e06840a68c0b0e761b9444b81fd1f16403c53882490ec62bca2c6c95f12ce257458082f90cb60f843ea83051bc2400a0b8c51d098e271c3d98be71e4226b44e08f2b02e2261c4cf89a506ba15e43528ae882e33cac0b889191316270c1ae8ba282e30f844638a891b2e0f74653858d0af21b440b8862c831301243339119001634e420683cd224a0024045877b0ef214a4299804d14ee05b4141827d050e062486d81fb0e761d0c37487030e0e1bec2fd86010c0a00b43d885ef1fea33744e384c70a3a26b44e089bd0af226741f0865b176517be1c7812d017217ba531c70512ed17be53185ee962f256c6ef896c8e0b0c344c545ef8e0a0be2024c6670ef214cc53b85ef009238d4333911914ee1de429985ef1a712b4618082fb0246361a2f7c40f1daa00ac2f740498cce44640248d3894c725dc4c5830d138d1c164e4834f9eca2f9c1a7891915550d3e54e885d17da2c5a17ccf2112be259c4b4895d12da2c0432d83e1202901263338ce30ef60acc3bc8529223244940268a77000e0974045864b0c9e1ba438187051c9a063c024834f1e420be42e8805b071e2b4414883051a461b8c30180b914c629c65388c651fb9298e5f38a631642256c4b7896d03762562590cf3115e6214454e885d216a2c5e4be898310d225fa531cf3117ce298c5808af310a6246c55546038ba2159c301812c960331d44b64af398b625da568d11300ea03e409642f98cce1de4294800704ba0be2531cc6313e51b464e689d30d4a273a330c579137913ae6c784fb13520f844f244c795e626b2214c3e10fa90d3e1a78291068a220c26391a0869f0a1403a81010f61012638186670ef214a40268a771e1609740038897201e07f41a7804905f313ac3b340c5933a0f84653404d8cce031400581830ef20134299852914c101363338a771602198438180c5030633b436787790d7a3cc43278165031e1ba456886d10d3618f46e982d7059a0acc531825d137e013417c89c8809b2f9c798825d0306143c4e4829108522aac18289210fd624bc4c5804d12ed2c0633380c5030618f458e800b14ee1de420f8ed5081e17be3828ee285f33c7c5f385ef0092031c4da8c7f05f20d4c57e87be8bdf2f9c4d6897718ca17bc62d8fb312b625b474c89248bdf214454e8623138d0316062866722321dec2f783c7079e18f413e876695fb247c57bc8bd15df24bc4df8b6913152b4e5f3885312ee201e6328c5a818b199c88c87790bde2b4c2968533083e201c0624ad39daa103c56f81a121490316333800d223217bc3bd87790a3a2bac8b78a770a7245d400e841f0816108c612863d05062b7c01681a1018a2bdc5c48f3109aa13a40f78c7f136a2b4a56fc14d161917be2f7866095a726b44e48be7138e37ec5f44ad18cc21c1424647a1861a1e8217cc33305f117fe2d285fe864b1e145d7879f08be038419241d795ca0d740eb891a957b2f0c55e891b1242214c3f58a870eea354414c836312e12af68028fe90eea25ac4ad89590dd62c9a543ca8712c92aae5f58fdd0f792a1e49f892512b62cb44ac4a5d8f1a1e3c4e747b98a6213943dc46b18d623822526c7ad0d9a2f6a523c15f1961172e0bc86590d5e172a4dac09713a627742b789b89203467c4d0852312650cde3d587a9066e2f6a47fc31b1a51235e02588fc8fbb1dbc70e47159f1e13ea380cb57122a2faa37fc9bb1fb21c02371d1d508a91ad609485dc885b10241f5842c8ccb00745518ad087a71d941e945dd8bba04cc2f045b388f616ca2ebcaf309f2025c2b789d28b9f199431c45938f5211d4308455f830615762718c848a9f0b5463b40b780e20b5c2988ea7016d08662a98639005608642a787388aa718e461787430a9f10943ee44d1867e1eaa232c7ab0f52101e2d4888287f3198c8528eca87371d9468841a3863608dc6c4839a81d30c6c3b6835d1a9e03a4489884710a61fac13881a31aa10f8e4ac8e2b127d07b60b38765214a19343888689110200b20bdca7f0c7e06140c1817b039d070e0f68ee082a726ec86e89e6826715740e185cf0f92157c86181330386157c2e7815317360fbc8298ff31aba2e0c23283e308ca070c6ae813307de173c0a98b8307f2101c3e486e920a63fcc5cd8f211e921de42998aff13162fdc4e244658386173c5cd89c50266070c82983ef0b9e3fcc5cd87c90dd235740a98b8307f2101c32a86631e423d245fb898a880f070c2e787c90dd204cc2af8b9b07de414c7f9897512fe260434f840707c6) (ReplayFast.packedGroup 6 0x10b420484cf092e32ba602c0f918070edc1de82170489300608082d51899132e3628a7b0f52040c00e81f9099634923e7cd8d122a2e1a23bc6cb0f52290c23b87ce839f002c1e881ce8ccb19bc33245d58baa00b2369c7450e921b4a561c40f1daa2b0a5fcce3917e305a4412405f813a027c017805e8e6342943278cb11eee46d2303c7310c22047c30341a58cc6069453e48dd800e2d3446e84a10e351f966ad879a8b1721bc4868bf10b161f9240ec02910392fbe12d83008ec7094c3b18c5a97c31a4c24e869697bf1a4c34c846f08a52f5e6488ae497a71f243e58bcb1f712cf618d8dfc963b0dfc6c540b38a620b5c03780b295370b346e28b9e93a300a401583928ebb2cf44d845a988ca14d457d87c90f9a4304389849717c62a6c30684df0b522c723acc7590eba135c4e589d113a6267c6d489cc979322e445b889d153a13ac71f8d90977b269c5e389e2976734244974bab84ce38c25d1cbe30f552e6647585f0912f12d444b4b958b7e17b25b9c52916e614546888fda8573092c15c4b899ce618be3178d8e87bb1dac26b85231b1e13d41ee8057009e3652549c4e715252e0e0e6909096ff15cc6ad8bfe96ef066c638864c96e7168c76e4aa78c7618e40c28aa696db01c42d3851496d300b40d0904296bb1d946e04b4b8e1a2b447234b3d945a17c259dc37105f52c8632690a50e352c765f190f30dc12c5e064856896033b141b883b895ef14d455c4ae38f221e5c4e4813313792b4e497899d135a349c4e048a3938e26f4238892f12921e245c88d9b22c110f6898897681cf16fc60d821101cd095e12a82570fb610f44514ad181361a6255fcea9214d2ac62d287ac84231eec10887be94c7199c7244889896a15cc50b45ab866e2a8c2d583390f59105e32e87e711122d6460e841690bf1b143d4863908ee217a526c44b0f96128c3e6481d80560e520b0c3350f5a20740b08133141f166c056481d866a1eac3d6847b03de096c00387a519d2007440e80391d491e9600b81010f49058619a87ab0f5a11ec0f7825b141e07c45ee801d0d0a04040b087a48f87096c19a8a4c8f831f0c3a787c09137226c5b24a4d9d9237720f7c25b066a1eac3d68a7b15461b6c07b8fad030607ba47fccb1079e193a319caa30c66408a45ac7690d5e2ffa44bc13b0a4a17e23fac5bf19151f961a58a128f9f1b1460b46a58d4a0cda382c6cb219517ee3b285fa8da32f6c3d846a594522932320c379055d18d626b8b5d15e91816320877b05061eaa301c76d06ba0ad412588fe8bf70dcc17e409193ba26d4048428197a20a0477145ef97c616ca2f3c25905aa0f9c54b819d006d01fe50a82cd00fd17661f0865b0a4212d45588b3289cb3a5c63e44db995e3a2c32744cb89be040c31f8477079236e400e434f89c60fc428c84df0c7d0c7e5d787e519d501f629487f480ab01244df80550b762e6c03e42818996006c121407d80fa272202ac07d139204cc4de866714ee01340248055142a0b5c18f870317fe1a6c39d82810dfa36ac076814d1f710a063cc8280863f1de428e830b95ee244216fcc511f4901f650a82cd0f6601fc3c0866714ee015450a82cd0f6601fc03e82df00920c7c1858b1d0016096c3d990351a2e2f9c6588165069e00a4207864b0dd22b44231c30504250d3e0b2825b072a300c181833301b10c7e27290348617285416687b300fe0034271903500f90a0614089c285bf138481a407d942a0b343d9807f0f0a0b5c15980490cce29dc16f84e100fa0154026866714ee1e6c758869b19c61bec20a83cd0d2101f648987eb125e1ecc538879900f90b7e50a82cd0cce29dc16b82b300aa01243d98a710f0a1e6463f8be717d224644908a9d0fd601f484b428586161762140c9c11762271a13dc20123aa18d203dc07b137d015602a822b859a2852101c4e7145e0674658403791fa00dc231407b8ada271c2b989bd1e5e3cea02ac56d009234ec03d89c7137e04cc02a407b9572199c53b80490ada080c69d804d04f60a044e389bf17ce27244c58531189625842c3852d0a3a0d744e0813d133a1da432d800f050a179c2e1807b10de24341188d2f04560c7a03dc00f0276204c4298887013a064c20c8cef083601ec1e082de850b04ec3c287bf1ea6246c4bb881304b6400c04f4281840614b4333856d009a0a1400584e31a720f1c28c82810ecd0a166588e0d02be07cc0fd8bdf1a7109ee101852d009201343338a770ef60a1413d84db069e36f4005858d878e34e21a7c34f0036436c89b44db840601242b68d3b1ad211c64df8055138d0d3e8d08471226e08860a682428407012403f856d026634ec4da40919276265c4b689b913e6274c09d85210b7e2afc57a407f812201fc1f7804d0406275402489b50cce29dc79084c718fe262c4e089ad125e27244b0840115ca3dbc4ce8cdf1235024603f83ef009a080c4ea8049136a199c53b8c7f069e262c0488f1f17ce04ec2f988b5150a272457189608407096c6e583350f56282c7d680f7238d01fe024804d0cce29dc03f822121ea28541598a7112ee080c17cc9c10ede26b2101c98b193631fc5f389c912c2094c6498ae519ba246c37d8853040508863338a77009a01241108401069e0be4497434f809226fa17ccf21138e33344e4898b12ee312c0cb407f94e22f9c3a5818912c2)) (q (ReplayFast.packedGroup 6 0x86219ac99f09ae266a142c9cd09ae26ca111c51f0445021e3338086849324fc4af89251a4e2572121cbe70005088e2b7863482b323dc55a8b2c82172b4c4a441039dea24ba043c1031416021c6e58d3b0f5a0d0c3bc8425021619c429b8159135a25244bb89bf125e43ec4c54159810e34ec3bd810314161eb41a18779021614dc16d86d7139245441218472821710943bc877b0206282c04387ad068634ec6e586bf0d360a1408582230a6a0b4c0ac895713ce27b44c2899913ee26aa0acca4d02b21c0c0f44223850a0b6c0c4853923b228ec11191511de1042e3bd82b3010e1eb41828d3b02061afc142842510621ecc04a8779141603d41a18dcb0daa1a6c085853505a627045e18be704920cd422a8801128a25cc86b8986866b135419a84c6849309243098d8312fd11563d98be7012a26b432d90e882171dec04387ad060a34ec08186bf050a109450583431b961a6c4e1810b13820acc4ce84c721021152085c4250ef2042c29c44558c2611544a48b5f165225d222ac9291286349c4c4410b8206021c6e586bf1fe6042c73644258ef2040c50580870f5a0d0c69d8dcb0d7e1a6c142852d129227044bb8cdd13162ca44ce4423929a25048cb8942866b15a42b2849b177e1152150c9c10ee22522111cef30443174c3e6408782061b5c043872f04421f2c3bd83a9042e090a110c28502061afc36b8b1514562f74043856d142a01fc11084c705a20ea416c8be70f4e2f0c21282228493341c4a74223812a25244d689bf125e337440f41e98f9604ac3e44159805a177438587c8810f115c3aa824902061afc36b8a2b09be282c07b877b02b2088c2128c9d04f20cd4142818d0ef203f45ee8b150ada14e42398c7f0bb612fc0f482a10812108c3a08b0d14aa19240e98087025907a629c851d06a60a7c0f486e915fa1f1225fc985049a255a22bc1030d7e1b5c3bd8159193a0cd45ee8a2b050a2c542b6845688e745443818b9b097e00b409587ca88af131c15982751381021e0b5808700190a863348a55025a0a843274275937e26b44a48e4f125d07a60f487408447098417e8381053e29543264159866a1dec3bc8103141603f407b86d717ba28ac14286bf162a137c11182db02b20ee2134c93f12ce2594686895d04ea257a0acc53902b21d04211866882b3131c1a986e90e06295463f8be706e22f0c21289c9012a33740ac42238ef21dec04a8ca3014a131c22b87650492088c71c82691d1a00342068bd10dd21c0c52a8c7f17ce176c09683531392337452e815888af115c0058767079e3a3222bcac30ece2e147464223a0ca2b0c658864b0446389a19ac7790ef6040c36b8bdd14560a1435f8b1509be282c36a8a77059a0584575807f149a14e419a84570eca097412f800d0b1a224a212c97912fe1e5c4e743359c621e92171c36312ed07d6424853882071ea43d581030ef61de417182b3003a220c5488a2703ea1d0c39d8c2f0c021ba489b85370a5a108c10c8ce30e0e193c19a84250ece28bc5a682da884b0a740b3826a866b063c0998f65173a13a44fa8a7117ce16ec4e487c51236248442987eb15e62a1a171c77b0036444423983ad23410a1633686cf050a1dec3d487ab020607d41d6801d08e64682142c6cf0cda1d0c3bc87a90f5618048888103226e007421281f91789085611182150e7507ce2a981f30c7506ce34e865916ae381c3a2878d11ce1ff46ed87f908ba1d544728a850f82121452b885d153a14ec2e4853d0a8a2ec40d981b705c60a144fd41b38d3a19645ab88e91192184c70387450c4e05b43c688e70ffa295c0d988d1138e25dc12d83351b260c0401c80f30f85234638f894890f7251459989468feb302c3e547e984c20ecc3f481eb05f51fa61308a6705511dce3758b788e9b0d643fa8cbb1a5d16ce3f488968b531eb42d987aa89970d1c5d142f9867e32642688ce90d9a300204ac09505f1101e2e985a8821b12bc2038d44812b0254086447788ee132a3a4c1671c6102564d6876b012a271a319c65d0f9d12a6005912a822b15bc4de409590f6025205ec33f14ee18cc3d54095812a198c5754095822a1ecc0f78161017a26b43b587730e961d143a389bf12ee25843a68399160e05ec69f8c7f138615bc5a986eb1232217443b87fd11a2151c3a484a9087602523a6c115017a07bc4df892f131605844bb83630cc61d344e186c5228e418c31c912723aa36ea3a6c7451e6635f208ac1ef02c202f44d6874d0e8a27244df8977026626f40bd856f138621ec4b0866315d629dc3bd8779125e3c7c29c898b056604ec1aa8237073e21bc436887310a61ff445e8b49179a2bbc2fc8115031e06541d78b930cca1ba406d874918f121ee331911890cb2e142ef460582561772193c2d5191902f64e282f91f6602f408642198f5233043d541f3843207cc12140bd8d9e19b443d8604812b284c2c287f710ca1d343a3832705c602f404a47498e921d1c35181b50d0502563a687470fde1fdc04a87fb10ca06dc19382e083df17541a28347154607ba368c1850da107be5ed87a880c30184165828c82f707bc36284af14f621ec081817a8bab1eac3d686db17b50196032800c875f1b6c1d745d38ba6175260bc8250ef60b6c65184db097a10347bb4c158cba3632609c2d70a6a3892605c4a30bb9301e1e384da899f) (ReplayFast.packedGroup 6 0x16540438133015a035c3358b9f0301035e3d28075145601140b5834502fe054c2ca8087026602b406b8766838f00ac177418182662f9c37f81a70401035e099825d1a92096474684090559011603a859f0b2a168451580870f4a04cc05686630db618e40c08a2f0ece071c5178133008a0f1c06b8cb8808b28bc371800d008a15aa0e3cf5d01da40a465c864d078e23b40d0416b82a601d42ca80610266021c3d280ad21fa15b436782a50ea61d5413a415380c201d42cf859514561e9409980ad16062a440fb80a905a20b5404a847881530ef41da811d1b5d018603a859f0b2a28ac04387a5026602b4258834300c22c1c581877d1522071c0f881fb03ee0ef41da80a9028a3a6c0a987651fe205ac1cb8f5720ca3d74731416b8eca0dd45ce826303aa00320a9c1330ece139c274800d08ca05ac0ce8f5680c3021c3d280751456054c101834500c2165409984b1015a0ab62cb8be705d2069c37f42038cc60eba0d3c99d138226fc1c889c282ff1d9427384e91f2a1a12030c259168e01840bf81a682a701d42ca84b10b4228ac2b680870f4a04cc0568597055a054c33186db0c72080c58983c7197203b406b4153935a270c7b78153138226744df8391a0ba27120a9c9bb13da27c40c489ab097e279c599815311962d52156c0750b2a12c404387a5026602b4156434380ea165425881330f4a02b404382d905a60b5c156ca7117ce025400183ab1ef901d604387a5026602b403a82ad0a6a29f43be8aed05b21d5a156c3430f4a01d4258839105a6021c09980ad0eca139c274800d033a0ab4154808508ca2c2c4e89043190643da232c40f161e3f9a1a1c3910ece09641c8807505a61dec04387a50ece04cc05686630f5a1d5c548834314862e82174cbe713da26140c4896f04a6054e4f8809505d2054a1c8c13317ce1e94056809507222b3c79f439182662f9c03a84b1010e1e94056809514e217641c883ab2202000a1d5c97f12f626044b889730dd635f448a8c14872329c45f3839112fe26044be8e0712e10e4657f8be70722278c4c889d707561f3c4d1439197ce1bfc53889c515fe11d41c88465123a24844c989d912d22e343f582bb046e1f3c3908b428bb304cc5f3807509621e940568095010e165c4f689f1130a06244b789ab0cba094c2ec815393ce054c78645d9826602b45f391011ef912c63d28133015a025420088f905a611e65f38f3e88eb35f44e1446f9c0e270a232c6eb1c0e45021c8c987134626944ae87751c0d08064dd89ed08de27c203ac46500ea080433191010ef62e7416d42018f521eb40fe807509d20e44043813322861b84440847908ea080404387a5026601d423280ad0eae13a43d487ad03fa450c2b480b9173e0e442dd869b060a2f9c4e289c90dfe2bfc7fb916b12362464464885d17da293a237c9df127a26ac2ec89e688cb01d427480870f4a04cc0568b0716062f8c3d68a911486405a0e9c7530eea074a100cad71a8217820e9c24912cd01d604387a5026602b41008075160e2c0c5f18acf17421d9c26a81d3068319ac08541d3810e1e941008133015a01d45838b0317c62e843b384e7001a13543d68341159e461404a859704f21dec5bb8be717860acc0e9816b031e25dc232901d08dd11964f6895713e21a9c4f340758f4a080409980ad00ea198c2328aa3174220143d7863b0ece438c5ec44658f4a01d43318201026602b404a8465001612c407690a51fe6159c0b3819d21aa03cc07a8be705223cfa258c2010f4a01d4232800b0962198c7a78087040201d42328663026644043d6877b01ea0b6c2b38f5d11b912c63318d411e9d1196517856901ea33f203ac0870f4a04cc0568757010e01d400c8be3112901d610087a5026602b45d08075034f37fc00640758f5a1e9403a8201026602b45d08767203e002c04a85970e36195433581a708ca42ec34d85bb0b9a17442079193005a3f9c5f38a7113923fac37489c102da1f1466e8acc834f1e9409980ad17421d9c38d866b09aa004404a859702aa2a6c3b18be714e2069c88382b3050612c23b1c133004e3d745a8471b8f4a04cc0568ba10ece135404a859722321dec5f38a7105660a0c5bb81a7096305ac0c7846f92c233743b1897684031ea4043813308de080433186e103fa1eb2100c4b104021b8a258c49d0e36433c01384b08f4b03bc5dd472f810e27120ebc77503ad16e609989c88b2f1cbc0998f71139103be0998a0f07de16e43d68531144e03bc2cb434d869a1f323c9c65d046e1a7452f85b48e5f1e4c39789ce8f271e4c4e147439d822f7436d8dcc8e5f1e4c4de42278ea21dd44ae896b044e25b218fc65d07c20c7a074c24b05821dd407445cb8582280c18d85cb12190c7e357831e8d5b1ab4313462f812e18bc5c8470b84962a32383c9511286254c4a581b3129d183e08e860e8daf15e40d146d590da32d209ac1350af61f8c40846cf8d9e24a416089228d9f0b1416389428bdf17bc3ab46bf987a4022338c9ef132e24ec4ee8897135119b63c488888cd31d5c2f784248c6b254c43d894e8c031b1431c914722523e5c0b08c0c857b0af488b89428b1b10ec75f4553938a24bc0d889be8a6f08744208643085d13be6d5870d175204ac2ee8a4d18d2127c5a74473810e14a4277877c88af13b408544558ade26fa212c7ab17b2))) (q (q (ReplayFast.packedGroup 6 0xafc49f41bf8e62091401580270336130c0df848c848b32fc398414982920edc1dd833b04890f762bc83dc9083195c214483189523a32110cc7304411e8e1ff8977138614a44d68133137a14cc4ce8597012a14742bc83670ec627041f08ca7113e2274519890d16661e8c4e28313009225221b3c3ff12ee14d44978529135a04cc4de8533133a1474701866305660d9c4a4804905aa0b344e2898b12c2105c4388e2c87ff0d341ff85d2903f3e1c4e28977138e27044a486af1c9238ac48688c90cb23c02404c2611f86355c2ae8dd7039a2c2c695802d1e222f92403c9a3130e1a144a247f986c23062165c2cb11491f8e6f6879e8f9f14c455c47c385b628523dcc34d092a2f4a3d2c0d3140d126624f84990ac51e863338a350e062e6c5508739071612540164795826601fc1f790268edf096483747639d6a2702090c7031c3100fe01f8121000d00fe01f812100111d6e0ad83d701351d3e2e483610f7d1c8618d8d908e3736ac1bc84ee8dff016c7d381c30c751b8e28f91148dc314a455c42178c762a9c0c28183042d1b5e37491b0824f0d6c098839e81130b3412c819d055229cc09380888d9314c470946b38cba1caa358c6632251105e163800f0fce105c6628ae0835b14c40d644af999e36dc2574689a24e45a2343c5310efd1a164048a008abf195c35981771a01141e2af850686bf1bcc1af87bc862f196411b8b391abe0c5c3fd86b10e5518a653f8aa68c4738ac6ac900c8c0b33ec2ee4603833a17ce2ae876684af1d6c12b430f8f2a0c3a2f0c073157917663b78ac88baf19cc343413580ae04d22d3c4ed0bad16867958f7a83031db40c0459f8eea180a2cac77516c1054e3b7815283671bac0d9456589c22afa0d1c2c1034514ae14a88068a4341fc8cc44e98eda237a273cd491fc912fe04a8e4a842f157410b425f8e1a097a161c2c3167912c63c587a088cb1dbc5e3434b8ed60d2a21bca2f1f410fe62708dc487c71db460743cb96fa28921d5c26116390e96386869081b3453c02240cb994a0112006c0cb0019018e031800c807700ec0064047808e003201ec03d001900e601c800c8087010c006400980120362045c0090115001e00380d88113001c0444397927224a46568926872327244de892f171201644a440cd819a24f21bac76d129103ee281877881e303ec0788b82819b24ac49980cd19ad0d0e45e85f3137d0bbe16086d685d3467c48089b084f72eac13d42a595b2257213dc4bd07962092135c237048f2fcc5a1423b968a2d5c4c340418082022a058c06d0a6202c210bc5a716e507b611b84e48213091c4b940cf92c20d744c540cd926616fc49840af877a085c1db405b8192198c53b805a80cf0404057405b8d92016c06480cd012a406433181330d8a019c0a1869b03e21de488c89c70a722f9c53889c923a600340c1863d083e32bc374901315d1033627080cf187e09ea064c10909c21b2402d80cf1f4e3aa4033813314fe198c61c876705d207b413580cd1ffa03242f041098d8a271c34d86bd0d8a04cc02d8067054a198c1a18109012a050c11d8ffb12ea2504493879b0a420164486889d19a213dc26a837484771a6c099805b0d8a019c15282ef06860e4411d890c872338ac311894684770a94497823b12910dd67a18b1884772274099809500ce1b1400187530d36016c1528343135a160c6684109812a0dd4177810912b20f8c001890d113a08ea177c985137624f41778956821302543ba80031f6a04247fd89410c46148402c890d113a211c27b8cc505710dd64f98f990eea25b211dc7530eea08ea1a1c97b129a277449989b105df01641628d6e854b019c65189bf0d8a1af4033805b0d360a92174c44f0e1e2b4485242a5938a04cc4e48095138e3dbc0a1901312ee25247c9899d0cba12d450b87b519e5032653f80c9162e15943449149195d09ee2ef800c8287454c62989828213248c74f8926819f138422883f1157d019e36488d314fe019c00484e9019a15947d585d10cc6350426140678d92234c033800d1bee11447368663021210ba033c0670d92234c02d8a7f0192198c0f687670ac20a943878c212149019e36488d314fe033c33182bd0ace113c344827b172632bc033853302be00b431e814307490af62e885cd0ab60a9601681c9085d033e36488d30ad23eac73e8689005a019e005819b07f1016e3648a7f019e0a941f784e11d52016c295807d16e6019c6e18b82855b40dc5248a5880b7016c53f80cf0d9213847548569183e11443468a250c0a0c0a02dca7f019e04cc3648ffd00b50a9653f80cf0d8e37545c1825b174909d6016870f15f1097e45f8b4a842f085c76b40b38b2e328423b408f80de0b5c2988013016e2dd4059811b04ea023c6bd825f07ee2294578828e84eb02cc16b853116ea046c3dc808e84e301bc7d442039a5a080a131c5731729080e59f8dbd0d2108063c78bd683f71c346d59053175213bc0f4838516d2177424d8a5883e3198c64e81d594fa198c584853115d6305c65e873083032b2c138417f825627f20b5c74f06362e4456388f482a715bc1f0865b165d035e0378d1281a33cdc4e340ad8c521da421b407594aa1942039c2bd124a24fc161895a80c31384030856b1e4e01ca030c4e9001200a406840458f4a01d4515804502d60d140bf815300c2) (ReplayFast.packedGroup 6 0x1a1a152c63d02be2092151c49f0f910a1653b8948848f1a7c123426b80b210a2123ce2d1b3612c2104c82b16b107a6294877d0b4a17fc558838b08e504e64638a890e2a18aa02fc9c519b6017a054c56f1779017e4e2865500be272437487cb03d21f242dd81390cc619ac0f685dd005611fc00981ed008a26744e189bd19ba27044df89610d3a054c4d68247125e154c15f898b22f625dc1048949159e14245cb82d517ba07dc05442098a4a12d43b885b5119a233c445884d19de106c4488208848f07b44df89c11af632544a48793131504e637489c900be07a43e587c903da011432a90b306f20e0c0168977093e091c64f89c505a632ac7b781890cc62d3c151813904d626744e18cdd138226b434e815284d7273c4cf89cd131a29b44d7413993b2275c4c789b113fe1a7430981390faa235c4a642479a2a017c374866b0c3e1f240f490b3005a127c3e5838312ee0de42dd81ed0caa2d3c123855d173e1d5c2b6842704d6269c4c38139128909ae213904d0c2609ac4ca8b2912a509ae4c58139124608dc2d981391299091e0f680450a722adc334405f80be33dc2dc405f9386017c4e342098d560f7c3f9405f8cc6017c30989c080bf19ac4ce805f041207b43318f490cd6165c12389c50dda1bbc13589d712661da464a82d9136a26c44ff8a230eb2233445084f50a3a1df2135c26b073212d42b982a5126a325404a84bf13660a1448689110a3e227445e85f10bf213ac2e0865e854b15cc0a98ba702f226b464a813d1566248a135c1ed139627344988da9192a26ba123c6e9138a1bb437789bd0cc638644bb826b1e6e091a135c1ed0a3a149455989d7054a2532123c655048e09aa152c2c5062909ae0f689be848f003c25a8573170224344888887117a10646778cd307820a942024209946e272206bc5291565017e4e2805f13861bac05bc1ed1391017e3318f490cd6195402f89e913d627844d289cf1326276413588b480bf198c7a4866b0caa165c4e2805f016e27744eb898f0b96253205bc0b703ba035c4038573139a1e4c4a541dd931a15cc4cb40b7816e26444cb89871286184c6b940b79f0e08dc05b80d793ca26a43c98954816f201c1238b8080bf198c7a4866b002619542cb86ed0dde035c4ee89a113ae263c309805f126602dc4da89ff10e9017e11b866313ae184c3b489cb04da1954163800f0412025c2bc857f0afa077427d886912ee0c7412d87df1426202c4fd8131066a21bc438805f1c450cd609882c7024e0e7c4b283530c060f9a02fc8c910261894209805e83bb003c16386130ed2243448788c910262e346f8862503ba1caa104c00f058e08dc309887517620f7c1f0890d121e244c4648813171a1fac6f8872b0cfe07760bb84130fbe284c40589fb0262017a06bcf490026165c06b89d313ca22b44d4899702a612d435989b911d223bc47880b7105e221c45e87eb083a24ec5708671107a17940bb85750ae2082462a40d784da004c06b80970ae616242c38583016e26344cf89cd126212d435982c70276003c29288e911ce23c44648813153a1fac0ee8c8f00bd035e00980d7132226344c3861302a622d425a8989121a244405b8887117a24a4669841b054b170453a40d7846e035c19a82c70b66267c4d188b5121a243c48988c9171a1fac6f8872b107a22c433f816d02ee0c1463c8b4706b60a9219ac935126224ac45a84b517e61aca06bc23700260b5c05b8095097e243448788c9113a2e343958b431f22267c4d183351be205b47b784eb00963ea414782a504b60aec2728976816f0b5c29880b701ad14ce34f8cca851b012c146434f896a38da146c3051d0506f637d869283531e343758dda830b1d94289405d80ba06140d48517051a0fc46a4405d851e0d3c149400180ba00040de45119e3a0fba1a7c34f1a910ffe5ee834507fd0a2631f82890f610ffe2d78bdd154606141ff82911a920fc431f43ff97ba06142d78aa30a2218fa1d8c51d082d0d9e079803e844303fc17f41ed83da0d9c53e41ed8a6607b41b387030e321c5c11085d3005a00a430743859b3e262a0f6c36707fe2adc4b083ff06ce2acc4c589c1070a0d9c1ff8a69156e14cc829804912ee07b44ce892f138e11cc04a89ad0a460ec20f6c367070a0ffc4e0877d0566012482989770ed21d8c0f689c48a670d9c64b44fb8ed21abc6fc43858f961f241c285d287ff27044a483ff12ee414c1b38ab91386271477781e9027200b4103898a88970acc3be44079dfa0f8a1c5ca270a36029c2c9436787160d9c22589c086cf15041c58367009208842948389059a101a225c52907fe25dc82983670a8226b402480950a6614741d8c133133a270c4b089c507c22ccc46688cf11421fac653856d0f5a2b3c18288f3131500f63b388fd16ba00f476c8dd887170d9c024905307fe088429985291c06198c0f782cd05aa20c422589fd02fe13ec7bb811d0fa618321b3c22106ce0e241c585d307610d9e1b380870a83414c3d189c686cf0d9c82987b30a520624299851d138a15044ce89ad138625244e08cdd00b21a7442045418a6a24ba1b3c54106ce271a2a0ce030a6a2c6c16d44fb963e133223bcae31292420402c83071662210c425885b10c222847c082e109f213ec29f8541036a06e4775417b82f611da424c9c30af22e02246d0f11246)) (q (ReplayFast.packedGroup 6 0x1a6c3b6878b06261e7c071801f05ba0c844c7899513220774608803b13250c8607183af1382271407183130eda211454e8e2b0d36198c31d816d176a093413b878b0f3e162423384ed10ba30441908d330fbe20d44058001858a00021d7ca9d1c561a6c42283130eda275c331863b035a05b449982c51769038e4228a9d06261db4126826d05ba038c1ed83af135a0fcc20289d707f6276c6088e2b13b21a6c687916902da449c13b8f97118628e2202c58316f50fee4eb82391c06259416c83fa87e72a741d78fdf07e61e648088b7a87e7211450a82b312050fae189879905ba38ac2d0869b0df61d6c34943af87b609b41d783eb136635043318279037d0fae1d783db108a2a747ef89b70cce446c1f1cf8912590ebe1ed8a9d07c63f7c42283af0ef6199c4e243e387b621141d78e0313810ebe189876d049a0acc16c82d114de09cc481816d00b20ebc49a40e381c60f6e00f898a81c72a743cc80c3108a038c15982d114de05b448189c1075f198c31e8d4114c2002c60340e3953a218c1368e0313823f7c26389c51b5a042a061c9b516f5007e00f884511ed007e00f871d153a353c42e835915ba038c52884670d361db412681db108a0b0453787f702da236c35d867319da1d8a00fca9d1a9e21741ac8add01c62944233900d0eda09340ed884506260ebc01887f70fde20ec40b801f05822ed200fcd4f01c60d644e283e3195a008c435801f0de62a14061853f164d0ebe3b68f0487573dac18043a3945e10dc67385688593096416483f90ecd0e3e12c8f3c86ef22042ee856285fb0bbc75d8cce85df428c3d442aba04a401c15542758b22034c2e88b2283372e1c5228ae082c7002c1de409183f2122201dd169038613847d3809109c21d9c0b1803b0a2e00843bc40918a6213848b481c31c06105416d4047808e19ac88c40478cd627145f3819b1a8231fc4da83270286019404a89c90802024413a80d5080202445f38c7f136a050c04a89c9206a219402386e922f227044848918808f1014325864d0812011c0d0908d03960ccc51042758a5e2b9c5f4419b864e350403289c907de19ac2008405223227141c782ef0dd233dc5d2864d0ece01040b2819b18421a4c13a84490ac2156c373812d002e055217cc0cf0f790bbe4e489c7227e2f9c0a183ef12ee29c4555891912422a743f5898b09f60c341d142c38d5e2ebc4838a85121a22743dd87bf04221bc408889fb111e0b0c22e83db08810b0e43a84fd006233e2143c2f9099616a20f7c3770bcd050e4ea83ef0285019600682870cde02540f783ef12ee019413c8be683df00340f782878cde29da0f7c00d0cde09e4337809517ce01944bb8bab104a136c20f877880cb3504001400d99460194059866f001a07bc1f789c71292131c04a89ad131626f4497831b1b22243442383af198a0b0a0f7c9c912ee271c4e2898b06b2252420389c2801b0a1c032866f001a0fbc06486ff0b9e28bc5a6841f192d003603280b3139227540068977138e27144c58359135a252417789bc801b02cc4ea8287194601943378fc304c22e140f788250d3629fc1ea83eb001a0eac13a838105fa0c144d68949098e02544e3879d121a24bc1d7c89d00b2198427e428780ca328c141c2db1c05019665180b30cde272488c913f00ca33dc14183ef12ee29c45f38beb12421fac4e2898b138e0c3435442838166271c3379119138a2f9c4e4806519ee165c04a89ad019e1ef448c8a9d109226f2032c66f0166446465189c9080a342c3bc877b041616c41438977206a2eac26d8409083e019402386390c7a29fc141908d05fa041408e8274850f3c7c4e382871359082e02d820b17490a1e3c28be7136a31fc2638dfb19010196143806514fe18ea0f7c63b0c7222a41f983eb077902ce0f783af1a1602cc5848419022b26fc08a89ac883331fc26389bf131626b41b7cbb3129102ce20c8d0b075e19bc4e48c090f4e0cbc721885f016609e436d8aa306a60dbc1b8856d01fa33dc63f8be70f8a00b4601891b123e0b6444e88bd1e3e26fc2f884a7135a025465383d515ad106668581ef0cde02544bb841904f2090a20cc09503de25dc20c8d0b0837440c4e444198cde10646d28002883339145f343af83de02544e48b0701b20fbc4bb898b00060d645f38e450c3907be337816103de418c02241ef8cde0ebc332834703de18f41f58d490522219403241ef8cde0ebc33280192242004420c81ef099d10660b0866f075e104c0c18665068e44846a480651f9e3a0c6d28a711392271478f8be708ea26fc48f88bd135a045463f8aee8827451c36291270c7236ec1f983eb005636d41de440584b215646a443df8cc6180202ec06f00b90a364bb8143062615520bdcd91051a363a04ec13b058e0272031c0630a29024e049817a807b0b3412c808900790f06091800685bf096c16f81cd14422e0a1dec6930d2e1274229438b816e44321c4c94912c203a44c5415185aa0cfc1da83bd023a36cc0a8435b863a21ca047c401011d09ae291826a816f33dc05b805e82ff1f240bf87ca847b26744e389ad01db2eb44e0405f8dd2017c11e87c90f9604ac07685dc866b14745db893115b6263214fc7c90f960e24095877b005a0a7c24f8650863b0b1c007865d0276149425a8815111622f404f8cef112e012c5a0431585a6) (q (ReplayFast.packedGroup 6 0x1c602d916880c3018433182a100c20254038825d0cc614a403980d10a1205460a88acf03ee2f72039c0610cc60974333866b01a201cc04a425d80e214c404a405d80de0174768855c80e301c43be40d3973e02242ae407180c2199c3358663012a0b5416b807100e742a4284869b012a11cc49789c5133a034c4e089bf137a262c0d8853d03fd01c6030866301a1018603080d100e602543bc80710ece35241f8863d04fa380a038c0950a0601c211ac9dd0eda2532117c70f0d3108260158027098501ce7dd806180c20a8404a807305ae1a1a039c09514f201ca048c9c108de262a039c0730ece3524048825d1d1a0f1c04a82090a3209fc3bd4209812a2a0453b80950a121a6c043856d01a6262c4df89c5125e26740ffc2370b65059e25a8b991689042601587671c4e4292052c92f13162b6c4ce409180e62e7c03082a080e7018404a855d00e60c5404482a080e701840398a77054101ce03082a1012a1de429685310aba23fc0af818f0a0a14043b28a81010e034c3a28161052225dc18284af0f521a6c039913f13b626840ff8933131e003c1044073810e02dc4bb80950a6214b44b089c5227e034c3a2898b179e21544298b8d10de2d140844061812a024407d8061012a14c43bc4061812a0244030850b0ef1018604a809107ee2014582843500c2025404883f507e202941fb880501b605a43b38335150232c40c781671fb614543d4869b0d8a021c05b89771292271403980d30e8a1d1c1a387ad149a062c1828107065612144c5896106aa2f3c4278855045e08d45c687fb0e46116c3f7432b937e01cc195898a868f272463f85e08123025431c902d0c7a1b645ee83470a3202443d64371937e27145a2899c868f1574271815f029e32c2052c1d11f4d018604a83ff00c2029219ac09509c2166c02288810ad21d9c7f68820831717740c5432b92c202543a28bcf12920d5442b884f117a08d411789c30b1a0cd2144c97706b22cb41cb40d381a6021c4e2865d012a09d60a7899c81a7034c06841d18aba067447f40d381a6271c0e8876d009a25220f5c9870cba26520e8c0950a5a060e4ce865d1389047e4d0865d13b5034e32a877880e302542ae81830c79018604a83ff15460d1c55180950a0e01c403040ab80da0412052c095112a0fdc04a850707fe0a2428c406180c218dc28c40a19ed60e8a030cec700e20eba02fc4e1206a029402280a500c23f34005847f01a6009c270813300be16ec50d80a10156246454e811f0746144a08fcf311f0e15b424e89c6815704cc5f389c91e6202aa050cfcd00160294013805f0266286c5f385bb13923cc4030847f1f0e138429889c7014222042b6849d120e2a14055d00522f206843338a94814302947e6802909c215445dc851903a2005c709405f81a6029409989c900c209d423f8f871f9a00a42708b230ad623542b6859d17723f0c5f380a1138e1d8c055853102aa04b41a991b10dd2017c333864a815704cc4e484e108aa145a050c08b0a6202843be40a59f9a13848d3845111023aa40e28fc103fa351a030cfcd0016034c01384e106e21e9426081c1015609845918ffd11aa16641958b8f03d602940a28061076a1ddc74640a586e2034c0558b230b322e3c7fe81eb098200a4270856b17720cac7e6800b004e0704130812d07660104050c0a50142145a055c4c106e21e947e6800b01a6138408f84c911020e8c22285190a2607447628b8f002e07ac70980ab0765132608f837101a63aa42cc8b8f03d62c02260c3711f9a034c270845111023a2475481c5171d12763b1879a88ab012c4b0835188aa262a0e8c00b004e138475481d1110214646a38445144e03fc762835088ff034c01384e11c7211fc7548ffd1102122428c8fcb088a114400e81d101fe351a244c4e102d111fe27081690cc640b223ac55700c9119e0b0894888c316b45ee8a910db61eaa192c8ab121a246c2a4854718ae0c9222ac9c70b3e2522225c6e908c503a64a4898b138e03a44b044299bae11b40b14427824a302a0a9c96312ce25940a9895c883b1a6424d8bde85c30b8417380e10b1d0b0e2bc84d70f0a1abc3f2879b120e2a144308b530586152220cc7890ae62ffc3cf85470a92079c22f80e100290e4e22a89ac844b27441c982250a6d10562bc823c880f192c85f864312090fee11e89c483bf077c5d743f38c7a0f1c53043db916a268a0bfc70d02fd0a8e45a89c082ff192c151817e875f0ffc28c83f707e2220c783432184c23ada158c4d717910796158803e83bb1af40de41db9dce194a0a6c3d50a35030e39c873b0c9a192c26084c9029a385c0d04001800227240ed8a9d0f3207b406141db826600044e440e3800216e44de8001139207b46228a9d16f5007e1f885031f4d000607180010a5229f40ed800107b6038c089801f108a09b462387751d3d076e00080e30a52112a00fc0010dc2038a000c9bf03ba00043b6801f13161ecc11c8be71b05000654e876d0f160c4c3cf856d1c56119c34d832305ba2a0c0ee871d01c6007c42e8845049a1d8c33980011322273400a81e503b609dc1b1804b12ce35a4010827880032a7471587630ce61db43c583130f3e119c19180e308c21fdc3ef883b101605e4276885d108a1e2c189876d049a2ed4000827683bb2a740ee8fdf1389077654e87991c56) (ReplayFast.packedGroup 6 0xfbc4bb80950ada456c78b8c2d224e1a5c3748b5d03921fb45ea8960832f0fbc0de8a931bee016c3318e510c71046e4e0811b12ee1ecc63f876900361e642dd84e10ece065c4e286af0452352412c84511bee25845f3856d0b320d8c36b89048453270400d87690f6631fc08d84e1032e083e3cc881e832f01543c0866719c609e43e38109081d046e3d98c7f0b760fbc0f084e1038a3f2c228822f085e3fd2028c9c50d5e1ecc63f87690b76270c028897707de138481a89490b6a23145198a4b121e06a472f8bae80a327143d98c7f0cb2270c30980b70d5e1da400d87990b760b740288f8d05aa065c707822911ce24642408d611a9635f42c28353111e0f9c552819d09ce046c02381a7145901464e287b318fe196405b89c30d5e006c3cc85bb17ce26fc168881f0b8a383c02888e7135a332c47d899c82370efc4e2848100360b543d98c7f0a761e0c47d8e79133a046c55683b3087e0c142eb415f93821da400d82d50f3216ec1f7820f037a057c6a486550cd63f3c1458767133a3dbc025816d09aa26b41f08a8f1a01083e09989c91382271400d82d50b76270c05b832715fe267470788e703e7332c4df415f826601fc1f782d5037a35241458767174a057c19388fe837b22346fb40779a9201dc5498ff1076d065e4e2801b05aa16ec4e180b70e4a383c473416b8cc61c344338a0d195e2e4c6158e7f0d2222fc34c86791d0a3b340d040e59d060e0c56283671549017612d897680a740844a4401b8b76017400d805313861bf463f80e512ee0fbc3bc852d0755039602989c3003601744c5816b0df603920b5c5bb0dfa27241ac8c7f223225243b680e310da000c160887f1b0226fc11485e902d60fdc06489c081cb006c2dd805313861bf45f389611316272402e82bb05ba056c1eb818f013639040de81dd10a21a6c39e40538b76006c0298b9b18fd014e00d8053129202060268f3700a9014e040801b00ba09b4029877b0f9e0b6a040c7870ce6006c02e898b22320394655877b0ef21b3c29689490eda020409989c9133a065c4df813d03e61cc434d829d1d3214444bb419793821d8c32d86848103017488c85bb18fe0e344bb89bd01ca1de465586cf052a262c3b680e3102226fc296851d0b8216f40cb813d133a0d5c007808081cb017488c87870b7602540298c7f137a025c1c69009121a22744238c9d0a42252408189ac80a702543c3898b0f3204cc1f789c912ee1fc41ac80030eaa26b44df8949199a10142e285c301c60b0414687e31cc22434436823101ca014c2f581b70372227410741979dbe24ba00dc247063a19cc05b898b003625dc186819700ba27241e583590ef60acc2038df90376244c5f387eb137e07c488c82890845101e03086d2879727144e4831d0ce602dc00d8977032e01744c589c10ed206ec5f3911922190e864e288a3137d091e099831d0ce6006c4bb87990b761f345608e6f048e271218ec5bb13860c745d48c7e863b270c4e2801b12ee01744c5813313920c744e08359061a1e2c3bd82b307e90c7602d8d0f08fe45a201dc05b0075006e0cb805d13161e642dd83cb02660fbc4e489c509c21de4296899d063a270c0f08e3900363e8c2b6850b205a270432b8769175e243c2038b8d0dd22d144df431d879604cc4e483ef0ef214b44ce877b056613844e286eb137e04f409d831d12c244644a4823707410c763bc813d0dd61e143ba835d0f7a0c7448f43cb8b760d3463f419780ba16ec34d819713b61a7c35789d913ae18ec31c83cb08ff11fc099803b224e00347cb447f8b7612120cbc69b00ba262c2dd89c50d3e1abc4e189c108fe1dec31d86390566065c242cc7f0f92449c3898dba832f25dc099803b1392449c04a8ccd1f2e328c0cb892e88ff16ec4e183cb82ae0e1663f87cd0f920e1c389818a82af055c1f7405d937e121433389c500ba1abc68a415789c20f2c3b3405d938a19544c5879900ba25dc3358663133a034411b815680bb272463f87990b760fbc270805d1c723e8c2b683ef09c211fc7e180e880bb31fc1f789c5139233dc02e847f2219017663f84e1138a27243c286551316155c4ce823b070a23bc4a4831d00ba24ba242c667090902064068080890b262c4df848512ee04cc4de85730caa16ec4e2866b133a12d487684950d3e1abc4e183491381125674784b0890b16ec1a643ab80be13840f08e391d5e1b0c0e2907d07961a541d580990e7d11fe12d851088df1f343e4870916dd116e3358af888ab307c2ee44459956034a213c7ab17c616a204fc37b05aa0ffc6d5837d013e18121ffc1ed1532331c2138e1887ef199c37d873a83cb0b44554836d03ca3ba21fac7690d5e08dc6ce43b584c2058440485f30d9a06740e68e10875f1dd43fc8cbb16710e8e28f8ce48693198c0bf42458cc609e453b8a7d040e0d241228e27054a140c3b343978cba1a7429343498cc61cc212fc3d3144900ae01580270bb9027e24d849f04bd0276523863a810304ec163809d0102027a1a3c1b7036a163219ac69f02cd091e4b0898b138e270c238824684bb09744a442818f920a0424a8ee28657096c0e685f280bb14c416b805c852314c4576427f91d62d1213ec087012a169429481e915621ea423981fd17c62bb464a834882a332540a8425d996a262a039c5a50a522a042ea86310f51))))) (q (q (q (ReplayFast.packedGroup 6 0x552039c9c71a8207740f980ef00e608a423980bb128a043402281ed137a26944e4897706b2178c0d989a3162229f206cc2bd145d02ee4a4897701760b34701810d008a07b44de89c906b227040d989c2817707b40868045010e02dc04a89c912ee1e441cc80bb098e2f9c17c891b12c2094c4018e0319b902ee0f6810d008a26f404380b7012a27244bb83590732077415980bb12d2257c49284d70a46197411b81b3001e04d406c8b870e02247449086a30d422e343f587f714261ca41cf882703361f9c255813102fa06444fd40d983da2f9a05dc1ed021a27244bb835907321dd404881ed13921dd41598977010e043405b8a05123624745c6891910ee21741ac82530f22165402289bd012a0e640ee80d91006057411c8937125a330c32e870104662ab405d423983da27244bb8087021a02dc502891d0cc60ec43bc40d9808a131a039c0ef03e6271c6a0823903da272406c89bd12ee09b40ee8073098e198c89487790a3a02541ac89ad1386267423b892e847303bc4e38d4103ba11cc04a81ed139225dc0ee80871c921d4c56942298e5e271a077c9c70b561a940b081f31a8208a411c80ef129108e60f489ac8453021c05b89a7134a23444d140ef938e16ac0ee89c101de26f426b8d27125d07ce4e38d4103ba021c11481610d4a0cdc07785ab03d21a6c4de823903ca261c4ca89291286264c4c8865703e626220f2c0ef065e079211cc0ef137a0cdc34d86a50b5609f40f4816103ba021c12182390ec2092c68c8943124625144a889470c6a0f847218523119a15b45ad424392d625a449f8967124a25744af865703e7184c0f9423981de07a426381ed13921dd407789bd066e1a6c35281e90b56058404389ad0472254c4a28951129e195c45342398b5607a43528597135a07b44e4877501de26f419b869b010e090c11c89a70d4e269211cc1dd010e2bfc11c42438b56270211cc8a71a4e24da114c9c71a82262c0db8b1b1381083e3318a81037d06de0658cb7036e035c5598a7705aa0cfc263820f01ae032c2638a770caa2acc28e833f05aa32dc12c821b8c3e267466e85d91359083e32a851d0c3e07b44e489770f222f9c4ce8cdd0fba26b20dbc1dd08e606da105c771138627140bc8ce10b6906de4d680cb137a077430f84d7021502ee34d81ed139225dc3c880bb041619ec0db85770a9617242e3857b03c5082e0f689c912ee1e4417282e7060a29c43688b4683e7135c13541dd810e27140ee89c10a6a1df416c8ca922aa29a40f986a5071507ce0f689c917ce25dc4a4877114c5077629a8a7c8353292c4008543035107261f78047103d07063a7821113f5065637981950b2906f624187fb097106e65578474836b04cc386864d0c96102c2048bdf032f086c256402b83da1c0c5cd802b0501046e6b383b6822f1a6c687409780561f4202ac027070e0702028c05b0d11009600d80250cc60a1404b89c900a231fc1f7897701c6239c0128071138601544e2869f00ca07cc4ce4097804a01544e28051012a01c44e1801b0b7604cc6638097135a25dc5c0890d108e045c4a48313049a347c70182d9125d045e00d802501930b54701402580e2270c02a89c50d3e02dc02880950b2e006c3cc86dd0236272409989bd012e16c44d689c11702184c486890f1192227446c8681086a009416a8ab314ee147432a8ca71b1e285c31383d50096129c0b6847d1f3d009600d85bb00aa046c4e48cc712ee01c44e189c50d3e165c05b81331382184c0288095012e2e0448788d90d0606d40db89bd0d02151421c843b120e216c4868847135a06241cc894921162b7408b8025052e1fec67a87ee80ab014404a80711386165c00d879901921ecc63f853b07de01544bb8949062609340af85a10ec61e544e0890d121e241c3a887b70f6a26b40bc88c9108e236442d89bf1df6188c34088af0c5a09dc2e28031037211741e1830e82bf08e412140c99392006c2dd846e80a3006c02882d5142a0144038801b0b76032463f89c91a2e046c331903502be35241f88f35205a287c2b2415fa06a0b54331877f1ba61e0c2a78aa702be14342878a1f0ace369c7948029004e1dbc0d08b2082bf0b547e7828f09be18dc6b4411b80e2046a064c0711386271434f80b700a2006c0998ab314ee26f429686550cc627043b489bf0cda2672028c01b0b76014463f87cd0f920df438b818a80a304cc4e484e112921db403889c30b2e006c2dd80c912ee38e40ab89c100a21e0464a899d0cb641cc519890f093a15b421b885882af38e43318bf0823701444e040c9939225243b680711386006c071800311ce2f9c4df82d111f628544ce8533138901c600d85bb06f631fc4e480c909c2046c02d807102ae070c3b389771f4e35245f38052819316ec00d837b18fe27243cc83ef12ee032403f86670df6338c0ad894907ae026c0ee8a5313820fac228844f121a103c423914b1f1a0f8c592892e819316ec00d837b18fe0fbc0af81970192198c31d8639224e01947cb4197803616ec1bd89c918fe0fbc107815f938a16ec00d837b18fe0fbc4bb809513921e143cc82d5032e352410589c10d5e057c182833d101e1e74224890710b606f45a8856700523fe405c876f224506f62dd801b06f631fc3cc81971a92082c4e289c913821abc0af880f08920c145d2876705aa) (ReplayFast.packedGroup 6 0x1a601b876b09da0fbc03f8f3e80cb16fc26b85830ed613b43cc8d4f063624344838213113a2a1443087bf04221d3c2a385491aca0d4c24380b9073a1fec4fd882310f22064447801d0062036c31784fd0182147c1e1845d04a20f946a18440808f196c1d14037806e005427680470106019433180690e61020e02384ed137e160c4e48015004a00dc3cc81430ed6207c1b689c5013232746448082808f011c04cc9bf139219ac33184ed0f32160c01b881f07de131c7b7814307f5011e27689bf0b06272400a8025006e1e640a1876b008e1de464e8c890a7201944e280838616077a023c0150f3213b44e4803705a21dfc28e804700ca31240e489c5098a0e42023c0150f3213b44df89c9006e160c01282d1008e06743bf851d0ed614e44e28099000625dc13082cf0556020c051840d0fd2112c3254047939242b440f80650e6100de00a89bf13921e6427681430b061dac0238f6f006e246c48c889d153a2ebc3cf869b060a3a0c5a3804b09f2169c26a8f8507de070c7d3403789da1e640238f6f002a0b3412c8025137e27240a185830ed6271401b80990f7e1eec1a986e919ee2a941f382ab033a2e9404189bd0bb6113420684a5195e129c1588e36813327243cc84ed0286160c3b58753047a26745b288b9116e227454e84f5175e0f5408b40379ede0b3412c80890a72389401b8aa506a61efc3a9823c80bb251402c892a80b727244de89c5019a16fc77a8b65128900565f384ed00ba26f41f789770ed6005403f8002802b0094276805b002a26fc02e89bd00a20fbc4bb8099139101461f780508133160c3b58c6112322a747c28bae80bb005402d89bf0f3213b40a1858309ae01743318f6f1bf501764df805b002a017426b861f09da160c3b58be701321a6c68783d51ede13d204cc9c90b7e1e64276814304221eec3df84d70b061dac5ff8b7f120e121c430854902221fec4fd88791032258462b803109fa13e41e1845d0a3e0f92018c03101be030202ec9c90b7e135c30f879909da050c2c1876b11322a2444e8861116e24342a38549175e1e7c05c869b060a01743ba895d0cc62d9431d896b083201fc33a8fef0f8225dc1a988a905fd01760f3854901c2151c22f87bf0f760844088848703c500564df89c902aa26f42df84d7002a016c3cc84ed0286160c3b5805d01521c7404c890d120e227454288610a8e10d406e876301ce1dd460d8c5704c61efc10888e1090e19f43ff82571005039e4ae846512cd037633389c90df6338c0ad86910d361b0406e8adf034229644bb8c5700061d440a940998cce2ebc24e869b0df6056c39c8215013206840b28694815301744e485bf09ae1e6427681430b061dac113817d02be1eec108867301ce0644054896b1132306c47041918b061dac3cf8baf03ce1bc445a834b12ce253c60d832303c5039e4e485bf0f3213b40a182270ed6160c4868911113a22f40548b650586268a02ec9c90b7e135c1cc879909da050c2c1826d05aa01fc113817d0f7e0d4c073805d120e244443088bd0a922d9405c895d140e0b8a02ec8b500b9039e2df84d70b061dac054896b113a0c9202ec9c90b061dac3cc84ed02861e7c5d781e70b7e1efc4d189670a3e039c1b1805d056105f62c1876b1236246448f889d153a22f40548b6507b5057e05b8b7109390556276815f00fe0fbc4bb89bf139200940aa415f802a13b41f7897702fa064402d89bf0f32050c2c1876b0336057c4ae86e312d5057e0af89c883370fbc5e1897713922854001877504d106460be84ed07de25dc4df89c90b061dac48c8a9d00022ebc3578191127e1dd4001419180fe27120bec4ed07de25dc02d89bf0b06268c0be8919123e000445e894f00fe278c0128b6482fb27244b384ed07de25dc0afc02518ad005602d899d138226fc2c1805b02be26f40be890d113a147c5aa89bf139213b402d815f137a0fbc53887990286005400d87be82bf00544e4879909da050c2c185bf20760644232889d121a057a0c8c95d15ea261a0afc9c90f3213b40a18583116a2ec40c8815f12d506462df84d70eea306c57a88e1130e226423240158b06246454e817d002a26f20afc07f02bd05f63b5879909da050c3cf83ef0fe201fc29740158f3213b40a1858313921dac48c8a9d093a19cc3cf8baf03ce247c45e887709ae16fc2a3854908be03840be89a316ca00520bec58312362274232899c82bf24fc5c8895a81ab0afc0bc870a80b7057c0be866b137e27243cc84ed0286160c3b5802517ce064406a8047103e0fbc0cd840b0812016c3dd91590dd219345ef81cb0341016e27689bf1392057c0c88799008e207c1f7805b1379066e746864b0c9e099c0b286e90e1e39342318b3a83232f9c0af817d0cd613b43b5807f2296000c78f897707de0644671876307210646205840907221a6c3b18d5702b61bec0d0816517bd057e0be866b137e27243cc84ed0286160c3b58065118606e403f8f1f004a2f9c0af897707de131c6fd87bb0dd2192c326841f054905f64df89c90f3213b42c1817d008e03a20bec9c90f3213b42c1807f01d103564df858301a905564e289611382315c35790e080b7246454e82a31389014602d80511f2e343a09acdd9002e3012098c71d016e15bc44b88bb171a3052086cb8d016e3052077c92f133a19740ff40bb81f2)) (q (ReplayFast.packedGroup 6 0x2e940ce83e6805f003c3cc84ed002207b40a1804900a200bc1f7897714e2262c4e08961061a0aec1fa402f802214d400082d70efe19540f68be700fe1e64276814313921dac4de84c70af2262c4e08961133a0d7435783e11ce646c426c822d0576243437986f10b921d7c30b8615012e214c3ff87db09fa00bc14d4051809200440f6800f00fe1e64276814320c201444de84c708290146024801103da2f9c00784ed13920fbc538809112c2262c27683ef12ee094c00881ed14e20124007876b00a21ba42fa886d1c59014600881ed17ce27243b584c50375012601b89c4801f00dc4e2807f0092198c00084ed0f3200dc25484db07e605b40088c13227e07b40a189c90bc641845f3898b12c22674497835d15c2105c0c18237001e20cc44f885510e224744458193024e08c417c8ae506be122c1ee88b2809300440008c1300020b3412c84ed006e00442f186631c4a374428e816d00a226f4024882d138a262c5888ae1125d01461668e3d04b22e92024c00115122a740bd4037800201240084035828e021405a4001806a26f426b80650002026a01ac035006e0194000807f0ed613b41f78667142a25dc13c82b300a21fc43b189c312162434464884700ba253c4a283e10cb6316202ec24d1206453201ac001002207b44e484ed0f3200d41f7881e806b000403f8aff00ca00dc3cc84ed002207b40a189c9137a020c4d3805d13461abc4038b890a3a00d2041c9bd0af20194000807f002207b44e4876b09da020c82f852312460c7c4e24083937a15e426b8065000201fc3cc84ed002207b40a1808301da10ca041c57909ae253c5d6895280cb00dc6548010806f004401b886301060044000807f09da07b44e481d312923a7c4bb83ef00c9026e03f84568107020c4de857909ae01fc00084ed002207b44e481d30f32050c3b5809b121a232444e88470186028c066893520be2cd2066c4d709da09240bc82b9125d028e2bc894f128a248c30b852301460f62061c76b09ae227446484ed10063464124824b04aa2514491865b14d6028e0bb83dc813700040088083137a15e43cc84ed03da050c4e4876b093a39cc34d86670df6030a041c07f000213b400881ed13921e640a185e30a760fbc3338a1512ee2f0c15980511386026c48689070106211c4298a850dea1bdc6238c5706d222ca04dc76320d9020e4868907108e2a145028c4680a31bec0ad8ce307ae026c7338a52806f00dc3e1801115ee00de276801103da272402883ef006e26f2028c01100021e640f68082800313b403f80a90cc6004413c8e05000225244de807f131615e426b876b0e42243444e892f00b213e4291899c800301fc276801103da27241f7866312ee014404c80cd0e62067415284bd078e32bc37489490002028a066c07f09da02a633181be8133198c13c820e80a300440f68be700221d543a984ed0cc60fbc03f876b1c0a09e43f88051091e14743988949125e0a9402c8d1f07aa3532028c4ed00fe01441f7801103da27244e289770fe20264436825c814724645c3898a81331dac2768799153a000444240978ed6226444e8a850b1613fc1af874f13f5020e40f89c880ff35040084065802207b44de857913921dac4e28065121a0662032c847138224bc4b08179057101364a489c10b96262a01bc5790711005621a8dd68023020c008807f006e00540da8763009a01942768133137a1e244df84bf121a227404c408380fe0194276817080ff0134008806509da005409989bd09ae0d02026c06509da013453b8ab30cd614e2026c01100ca13b478f8015026626f43c484d7137e160c3cc804d0cce19ac1fd404d802201942768f1f004a00dc00a8133137a1e244df85830ed6020c099870d00fe01a43264011802a0d2400a8663002229dc026806509da3c7c0128133137a1e2426b89bf0b061dac04b83d509ea2a2445b8aee812f1e642768f1f0b061dac218830b0f35004604b84ed002a0694331806500223c7c0128133137a1e2426b89bf0b06252404c88991512227443088b7121a15242f88d9116f602e4253830512ee10b42fd8fca8133040c4a4409780ca00dc00a81330f320b6c4c58a150741020e185849c80ff04cc04b864d0342389c71840698e923c0a032cca3002a01943338a1505b200aa032c015194604cc4de878909ae26fc2c184ed0f32271403481a500c901a64df89c5194600dc00a8133137a1e2426b858309da1e640ea8065991208f201bc015026626f43c489bf0ed60194169806907060de44bb8e0311f21c6c3b18a15138a2bfc05b803680d3005403280690f960b4c6058c9d0c8a3bb2034c01500d21c5c50e4069802a01a45608e6e806f2fdc01b40698fa20052032c015026626f43c489bf0b061dac276806500d236443cd83050d3601fc0418a41168e03946da8c670e1a1a4a041c76b137e160c00a84ed00ca01a403f8133137a1e243cd869b1b220c144e286bf116a12dc7ac88a91a6101fe09989bd0f121e6c34d87a080d3244445e84ed00ca3c7c01289bf0b062bba032c2d1006a323429c40378b0626544c886e3130d005601b866700d226fc2c1801500ca08143a98025131625246848c9d125d01a600a822b006d019601b8015040a00dc00a822b002a26fc2c189c90ed6262c03489bd0b7e39ac4bb82610f3213b40a180651291) (ReplayFast.packedGroup 6 0x26f403f80c3039a2e0c068800b02c6375c70d8f4d17c211ac23486e9149200b48d78a3d023a0e744e48be700de021c3c78c7f138a1f14687891b123a214c5c689bf009a063c324842b01be092c15b829881bf250c60a89448017030c5c181cd001646bc196870f1441002e0618b8314521a6c18281cd001601fc02189bd06a6460406f80e5147a1c4c20e86fd01cf05ac5b340e5938e01c43c4801b13922f9c8ac91c11232012411a40df81862e0c514807f230203c41ce804301a20734005801b03da20742298bdf055a1bec0378b670aae1332068c1cd09be10a2061c2fd0186314417880d10aba01fc02189bd06a6006c4e3878901ca1a6434b86e900c21a6c37d8029023a04ac1c389c917ce037c17c8919153a039c2b6851307360fa41f68f87099a01bc05640e786ea46c2072c9c701863144068855d00fe010c4de8353003625841e4844d147a037c0c285170ada012c070c9bd12921e2406d40df80362f9c4e489c70f121474294853100e21efc48f88bd137e15cc57740db89d2262a069c50f1ae9034606191af18a21134178822e818715747e5407f84b6314403f83291f9e2e0c7bf407f808626f40b089c70f120d4c00d903509aa15741958b83060a375419982df0dd22924030811d070e27245f387bd12322a7443b80630852375c21a846900de01c4622854680df14a43044063938e1a6c36380d1107d018650c8d868087006c09984e100be38e40308395008608745f78dd508923a22030c4e1235e28c42278ea90ad62924862404389c238e402f8133003620746c38043164615a4228806300c214a46ba406180be1772021c4e11d5241f47e5401b8086006c1308f1c806f460401b401b808609842f9801b03da0e0c5f2819d1d721ad41c6401b8086006c4e3808702c2079403083b50199018e2ae853100c5018600d89c70e86010a02ac99d182a2712026c07f230a475c0c64049953a21dc2b98bff0e9601842a3401b8036098402185570cc607443b3401b8086006c1688321033a15747e1403f937e2bfc75989c917fe243448789c511922e34336905b178216d44a2401b937a27243c7805500de00fc75980ad120e010c0268667062a006c4df8861150a1b3c4c58eb3129215cc7a08048815b2ffc3ce894d0636263a026c03f139226f43c7804d138900fe02a8043059a08ac47d803f1956006c49789bf131627044ce81b11389015602a89c1008614a42ab866315aa07445fc4093938a060c4c58f830f1e367c4a440558086015437089c480df010c34d88090ec501564e486af0c3e010c0898529137a1e3c130805515aa034c32a82cb04e201bc182833102da02b42d1814c80ab26f43c7804c808703644d680430f3201cc1f78261010a024c1c187cb071a0154605409381862722042c3ef1755010e021809307de131c3cc807303ca05844de817f139231fc0428c9f01b502163cc807307de021c4de87b318fe019e4e289bf138226b41c9899d11361192021c09307de131c3cc807302c2021c13087670cd62e1400982ef01be0b4c070838106fe0e0c01685db0e1e010c04285a901fa019a070c2ef04c20aa406e86450109037e049866b07de131c0b0810a81bb30a42d44085944e28a452186908087098402183cf07a2042c04281db1dce0a9c34882ab0d963e6a06dc9bf131626b41c9836e80b727244de85bf05d2016c3ae40d98022271a061c001138e07940b08073137a135c27680c3193e31fc49789bf131625241c98d08819b02dc76140c593b6263c4eb894d0e3e2762061c4ed0002271c0618001138e021c03981a6818709840b080870cc61d9c059827a816b144c3648518815f0c6413940a3840e2b0486c409b88c23bda04bc119077102465fe9037024a03d40034055824a0152028c3790c8204a4028403f86da2a5c6f1803f140d020e27a84f7009644b4278407f84ce426203bc05f1b4628947b58303183e072c01640658a722aca007c66702b6065c6718781001e294a024c78f17222b1c18d81811a4209bc3b08755049e15242a3821301be121c024405d88a213846fb8c6906ed01463fa8afa8093353c48388610f0a1efc1b08211063607043ff881909ba1524018855504a2030201bc1cd17fa0e740b1403581c61b52017c48921c9004600089ac801f475432140018002003c16a8e0313820044000800f00fe406c830803703da272401789bd0af21dac01a87271ce500d6486889d018900be0078037000200440f689c909da00d467b802e806b0fbc559901b05aa00d402480af029617f403b8fcf210e2e9201ac33b101e0cf4469844917421d9c06c8b51004e3d140a4402f89da0fbc4bb8001002229dc10f865520360b5401b807f03da27243b587990ec61b7401788c909a605b40248305101e20fc4838a85006a07bc22184bb20ed0126149828b026a352201aca0520ae25a4599895c805f13b41f789770002004453b865500fe406c83080370f3207b40a189c90ed6243448d8f5f140a0c144b082d504b2179c1a987bd0ea6086a007c00f006e000403f801103da27243b584ed005e0b344e2898b1382267401a86af0cae0f844de84c71ce615e448688c9113a34047c784fc806b00bc0078037000201fc00881ed13921dac27683ef12ee00d457f876319ee2fda01ac013059a07b4024803d0a6a00d2024c259044a))) (q (q (ReplayFast.packedGroup 6 0x267e580190016314417b80090d2e0f2400b8dbf1051005e00c8c5105ee002434b83c9088e38e4021825b002e02d417e85b6802f006462882f700121a5c1e4825b0a52145c025804d1c25002600c8c5105da0bdc12d80130dd2002c00d89610d36005c6df847b141229fc00e8f8703ee0104030803900fa025c0044061938e15b44b0803903da27245f380cf23610106005801918a20bdc00b8dbf14fe096c5048f8708f61a6c00986e9003625840258e13192a018401cc9c70ada01c42db85ed0b71005e628825b0032005c28c851301e61b2200bc69b00320fb41f483f1002e2824611801d03ee010401c851480c307b4061403998a2096c7098f87138e004c374800b00361df464a80a70e1e1c44266802d0c22017c03880388083314412d8f87138e00641768e3900261ba4005801b0a5214c40388bfb077200e402f8c0b1f4500e64e389bd00121e2409280ad0f9a076200bc0130032005c0638eaf05fa1b9a00cc0130016006c7e58c5104b6006434582ff03fa137c514803907da0fc400e8b8f0dce03fc39686470a2900e628c851301fe1b2200ccfcb18a238e400c80610072145c28c82fd0a5214c4020403987da00e400e40418a3a010c4de89c70f1201c400d804100261ba4005856d0b6e111c7f1870d13922f9c037812f0f760d0c48f40619c723f2c021801918a2096c0258e13009a0182021c04314210186628825b12920bf44e3801b12c226f42388789192a036a026cc5104b6006c4b081ed03d2325406140198016004c7e58e390036006402680ff020201b407c82ff00ee01040e5868f00c20fa4287807b00fe00b46818607150101fe25184970c11018600580131f96314412f8c41094214a4016870d00c1013600580131f9601341e4868f1b7e1462026c3a50036002c0098fcb009a14c402085290a3a38e434b8043137a31441758fe30dd227245f385db18fe01fc3d78105138e04bc8bc80e5123d01fe28580fd04be04b452d404d9c72002c0098fcb0d2e010c7f180170a2a15b45ee85a301fa013403dc3a500df176c0968ee4809b314412d801b01160e943be89c905b203a201cca2507923f02009c03900de0bdc512800b0dbe010c0e581c50aba006c009869113f2111c226801d005a3104294853100821f2c2ed812d01fa03e428c401385fa01bc5128013078e00e40e5807f005a01ec17b800b0dbe010c2ae801b0156146428985290a62010405d804c815701bc5128013078e00e40e5807f005a0bdc00586df008607142ae801b0b4611ec070801d0a6203f4020804d809a04b2009c039039601fc016868d0d3601ec03782f705d6289412d800b0dbe010c0e2801b0fb20f4c1f483ed003a034c17e89c7015615b42d1850b01fa01c46ba8961002602c409487d101ce2722055c0ed027e02aa076c9bd1aea1e2428e85290a1e01c4082812f015a2444072c8bd157626fa069c06f04b60a8203fc0390d1a01bc512825b00161b7c021807f081a1f641e98eb307d20fb4069407f80fe1a6c03d806f144a00e40e2800b0dbe157400d896101ca0f1c24f85190fa215b45ee85a31392271c03880e789b2262a072c07f00721a3403d806f144a096c00586df008607142ae801b0fb20f4c1f483ed01a61e6410180e70f960392073c5291da635d2072c9c9137a1e2434d85db094a02b4253873312221de445e851d1c6e26fa069c9c700e6021c3e585db1f3501fe17e80390d1a01ec0378a2504b6002c00d807f167e039203fc04b12c231ac036807f093e1f44061c351139101fe06983d280f700e403782f705d6289412d800b0dbe010c0e581c50aba006c70c807f0bb6030c298804100f6143c70980f9025a00b422680e5881a097a03dc01b00de002c36f855d007207140218a2505d6096c03f80c30a62010470c85db05ee072c03d851901ca1a44223844d003a447401640e580161b7c2ae807b0a32006c0378039038a010c51282eb04b601fc0618531008238642ed82f703961a3423d825f003a03f4096840d005901ee00586df0aba00e40e2804300de2894175825b00fe030c28e8e190bb621f44e3807113920bdc0e583ed0a162cfc1f883c9078e27e400e8f87020a050401684a50e6e1ccc03d87d7137d030e43e80e107da2cfc4fc80c3003a145407e87790e6a0ee2070c513188611ec2368690818721f41f68b3f13f200746d887350ef101fe43e85290b462a0464a85130a2a384c59f89f90e6a36c2037c00b0dbe17ca030c5db025901363e585da8087072c0e2805f03c23aa4016849b183e3db417b8dfe8073002c36f803900864574512404398a23dac181403980161b7c021804d18a200e4181404d809a010c00586df0aba096c51286990792144c2988e1310720882026c0430096002c00d89610ada36fc030801d0d2607f450482fb05fe271c12d8839192a0382021c04d0086018623d846d0d29010e005804d1b7e010a026c00b0dbe157428a85190a5a05a4310404380161b7c2ae801d1f963a4c0b98b3f0a32145c29485b68017002c17985f3008646bc3878e390036010c1b98be709c221f44ea89c900160f0417991af01ee03c44de84d518a20bd405c8a59083a10d4248806f18fe153443b891922b1010e00582f51c7213841798c51078200641de8123003601845ef841d103a1bf417e80e680170d4c00d89610086) (ReplayFast.packedGroup 6 0x7b44e489610eea02fc5b6801500e6262c18688f310d62a143318b870c5202da00ac98b138a0054003897700e61e2c0f689c906b20c341fa89c0802b262c15d82c712c232ac497400b810e0362003c01b0016007400a869b000e155c3318d0f07e2027439882090341001e00b80150d36001c3b187ab138d005e0038015002e1d8c4e3869b00162a7c5134017802a1a6c00e800b0aae198c687863b07e207e404e8186802b0054331800b0aae00740ab88ff01f60a9200ac01b12c2008400b89c90eea00a44de801b001600740108015005a1f3c3e1402d8016017c52a84e11c72199c00d8781005a1d045e88493038d00b60058a1500be1384333801b047e09041d483ad035e00b4754849900e900a60038597003a00840438f87138e00a43cd890d1192005c4e48015001600bc01840178242005a018c087138e27644a689d720e61e0432d89a0805f001c2cb801d0042021c7c389c700521e6c48888bd120e2a1448688c90cce1c7400d89610b7e098c60d82110dd200bc55c851d138238dc27987d7094e1f84120873911c61b9437c8459037a196c8398948805f006c00e8021010e03a4014c53b002a008404384708043007400380b7004200a48bd8ec28053001c0108045016e00540058597003627245f38c7f0f7624745c6814f15fe0dc2010c00b029e00747c389c7000e02dc00a8aff004204cc4de80291339008600a89c7004a001c36e801d1f0e02dc2cb801b13922f9c0af87bb0ada246c48e88c9171a00bc010803f1379008600e800b0036138402f80310042146442c883908a90086696802102120dda018c4e10a6243bc0d6402f818a2bfc11d905b12a641cc4f14029938a19b44df4015805226f40f689c9000e002c37080b700e6007400a85570132024a00ac029000e002c37080b703da27240398529003a165c00d8961005e1954018848d002900c6003801d00161b8405b8c951d8500564a48eb3137a1dd412580310f76270466e89c3138a00542da403184963acc48d89191192211c54e879b0ada270483383d5166e146a017ca81001500a600586e103d207b400384e10b2243940178e39086e028436e85cd078e008465c401d8016001c0b0825b138e00740188029006500c634d87630cc6085a014c01d03da272400580d70dc2006c0038029123a2e3401885571316270406789c303662712018c00b003a035c3708007016e262c4e2818316ad00a600d8961003a07b44e487750016035c3708007016e165c17c401d82c2271c00d800b04b6001c2cb8961003a153c1ff82d5139228543ba80b70a2226f401489bf0b7e012465940298d361d8c3318aa6803b05844e3801b0016096c003859712c200744e48081016e053c0188029006714444de40318eea27644ed898f023e1a7c1ae8c3116ad00a60058161138e006c040814f011e00a200ec01b0016023c0b089c7026626f400b89bf003a00a62b98007016e009401489c51f0627142b980ee805307ac4c38993132a24a42928334803b26fc0b08017000e02dc09989bd138e002c2cb85570ec6009402488e7074e2702006c9c3138a27044ce80a50d3a195c13f400b801626b400089c7069a01cc8bd8007010e05841f789bd09ae006c00c842706720034651899d137e004e2b7894913823374023400d95160b6c04680790ef61df433581f4801726b400089c7010e01cc1f7800700160cbc21380b30349002e00d896113921dd44d68001138e0584043807307de26f426b80070b2e00344a18993131e2654005824b0b7e1a9c8028991123e02cc45e8420801b26b400089c7010e006c4b089c90eea001c05b816107de26f426b80950b2e0b741ae87bd123624745c689c5003a15bc2df801301be0034383401d935a00044e3808702c201cc4e288c9000e006c51f80b3015100660f88282802f199c3818bcb0f723b8a00ac1a9118900260088072800f00240038072801300244e380078002001c4d64009800e0fbc08a8008801726242b7898e8013002400383ef00160e9452182188017119c005800707de131c4de80950036258416e89c917ce004c0048c091315004e3c7824b056a2b940eb820116c6246c48c815d108e21dc2a485470066043c1e287db103600c405780c08017001c1f785bb0709002600d8007010e0584177856d001228a450480150d8a1b3407e80f700260fbc06e908d06021a2c0058e1903f5002e1f7801b002e002c73486b6802f26f44e4878f18fe2f9c1a98029103a300c16c89bf0f7e246c48f889d117a116c02d4015800e0fbc4de801514120bbc07b8a290d160bfc35c89c90f1e0d4c374856d0d8a021c00d8c7f17ce1f143878c89123e46bc45e8aef1946019a00aca2500360024514800705de282407b80130d8a021c1f78653079a1a640e582f10f96002a009c1971e060bfa005c9bd18fe1adc204806680130214003c2fd000e002c004855d206e13845fe80f501720c1404889bd09aa004c00d89c70f1201c400a801706f627245f3801d0032375a00ec69b14fe3acc8df91588033272403887890dd210d42a688771965005600389c700e2002427089bd0f12002c2ae903717fa02e4182809109aa004c374801b1baa1f344e48be722f2246454e887700c600542a64007801600242ae903709c22ff407a800702320344048860a802f40dc5fe80f5006d)) (q (ReplayFast.packedGroup 6 0x127c723800d0006104400a81330152131c4de89bf002626b200cc0010f96008c0a28c0a802b00041688018801f002c006c949002a021c4e3800d0002199c13c800f0ec62854159800712ee38ac48688471e8229ba00ac9c5002a0acc67d89bf002a0acc006800308222bfc00084b50036032c43e8c950efa007c246801918fe00842fb812f003a0d4c0118027033e409413282ae803b000c0008c9510fa272400680b70f8224745c6801d1689008e08d83ba804302dc006800311762e345a2910b058a04f200ec1ab2215006600c80008037003400184110002001c4bb89c7103e00944e48133137a32542b9801f19e2299200cc27906f2028c3e5864500a1005e3568b44802b000c2088001000e005400b887d036e02dc4df8949072e270a00bc015000e25dc4e38917129100564e0800d8002198c001841104f200341228be6801b25240068003082200043318e03056609e44b080070e62063c4bb8e41048a2722006c001000e25dc42880e30136271a001c99d000600344b04003802a000c13a866b2272005c003897704a600444e380870ef60acc00c89ad138224bc02c820a803300040f687b3031200444e38017193226b42b689bf138203544974017850a000200ac001000604cc13a88c30cde29dc00889c70042005c00a8948802f00042dd80a2802b00043bd82b304f2001c53b8bc303da3c7c04a89ad0f66062400889c71dee15b409989bd000a25dc4df892f1386016477a8a8d06ca22640b78175062221842a38b2b01d5000e001800d826e0002001cbe704ea0254000800712ee35041938002800b001c57189768003001400a80230542262c0028949002a008c000801d0eda271c00b89bd001a271200bc00700760112006c00712ee003400a89c917ce006c2df8d3c802b00340028019003a001400681fb0199000600089c7001a001400c8014800302540118133000226f200ac095004604cc006801d000a0054003801703f617ba011c00d000a00540038478800300044c4800d12c2001c4bb83550f2e0074002801b000215cc4db81a3128d003600689ad0052007400089c70056271401189c9003a001400d800712ee262c12e899d005a21c4331885f0219008e00e80050036005400384ef03e2008a015c029001a005429c801d000a006c003802b09de29f4011402b800a0054003841b12ed00a6006866b193e00ac4de8133135a00044e3804510be00a2015c00d002a0e4c00689ad193e003400a8f1f0a76131c00389770056025400286cf049a24bc4c58059060e0d92015c0051291003600e80050036001c00689c9005600bc331831503a22524497899d131627141ad8288805f001c4bb800d1392007400289c5005b25244c589c1211e32d2014c007000a272400d802912ed00ae00689c9000a006c0038977193e155c014c949125e262c0ac89c0801b053c0068663002a001c38d801b003a0014011c949133a262c4e189c50f26270200fc023125d0036002831503a2007400d817f0ef202dc28e829f1e861c5c7378ea3001a007c412401d8052002c3c0801c8053021c4e3800712ee001400a8053010e271c00089ad13921dd44b08667010e271c002801b000e25dc18a898b129224bc071886d1a69008e292899c8043001c3378412800b0084043801b002a001c4bb898b138a008c4e484ef016e0014148814f088a24bc02a896111e20d547a340058042021c01189c9002a001c27780b71386006c4e289ad000a10040f8899d07fa2702002c023139204cc4de8015072606240108c89135a0254043800709de02dc4e1898b003627144bb8ae3125e04ec0148961149a0d54098818b107a041c437886d10e221cc44e87fd171a22f465384f90bf20f5402b804f0966463c4e08d0f0d3600ac30c800480571a0c1a3868080530b34701803c8047262c00d8021010e271400a800712ee1ecc1ac8023059a0964015892f011200a441e89bd18fe21cc45e85f3135a0e4c5b5402b80461ecc01080871316006c00a800712ee1004148802d11ca2a1401586632252011405b8c7f164d00ae00d80211316008c01688e9110e239c2008015000e0a447b789ad012a021c0c1899d059a27144bb89c1034e0f845c58403173e13540158139169e1d443748632805b021c2008183133a001c14889c5046e01545a186e9016e1a6c3588693173e38840158b4710ca1c144414023800e25dc4c583590f66008404389c5046e006c571801512c210f45f382bb075e0654011892f05ae1004148899d030602544d68f6f0c661ba405b86f10d6227ec4e083e1044626f43828883005a21bc47488f306120c5a016c3e1119222742af85810105008e4c5801b010e2714003897715c6258415d8359087a065411b83af0f662f9c41e874d10de21b4435882f10a62174542852b041a28146be84ff031e1ba44fd864d103220dc33582e1133a008c5704021803600540038977138e0004016899d135a262c012829100420c3449789c50a4a029446087eb0ced00b64e38001029e26b2002c61b000900ae12c840105ae001c1ef88fd00d645b450483d1039e449c1a28b4680530fe45cf4021810e02044e3401d8cce00aa00dc015137d005e00a80070849005600486e1002a2714003897700e6262c0f689c9006a252200ac0150a52005c3318ad4802f2714294800712ee) (q (ReplayFast.packedGroup 4 0x2c05b8011137a003c57f8017138e3d242b981671389005e00680090002035c0a884d0802b0034064800080270034004800101ae26fa008c00d0012000406b89bf0016271400484e1001a2e7c0088003096a003400480070522104400f800b000204cc4e4800f05aa25dc4b08c57123a247c5c688bd0be215b400980b7002a198c6e98e8d080619741b540158002032c4e3800d0012035c0998003082227243b18bc080270024270800d000e000406b87670bbe01746a44011800612d400080cb138e002c006800901ae04cc4e484e1000e25dc30f86570d5e004400987670bbe25846a48b7900ba114437485991209004600889c280270034004829105920002008c0010196271c3b486af0006195c25a800d02662724002800712ee1bac309877317ea005c4b0830502da0e3a007c5bb0002028c000800d0012035c00780cb18fd003e000800d0012035c01289c68017000400682d5142900260058001001a036419f80cb001e0024143400f801e0364000800d05aa02f2007c009000610440008065001b003c039800d0021003e0008015001a000c20881a50196004c63f89bd001e019a00ac00d01b1004e00a8001026600340018411098e02a400982d90215004e00080a3040e0054099800f001a000c208877d0a7200641be80690316) (ReplayFast.packedGroup 2 0x2003400480130006027c4e44003800a00544b0877500160004004801310fa003406b800f000e25dc1b187bf123e22f44e38011137a0a440018411137e271400f834e802b0024222800c8027005400680090522000c2088013003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h60 h64 h84 h107 h113 h115 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,(R Z1745 u66 66),Z2472⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3651,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1303,(R u7 Z1967 7),Z2721⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),Z2144,Z2836⟩,⟨⟨Z878,Z4086,Z878,Z878⟩,Z1572,Z2340,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),Z1828,Z2551⟩,⟨⟨Z556,Z3713,Z556,Z556⟩,Z1356,(R u71 Z2003 71),Z2756⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2236,Z2863⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4105,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,(R Z1613 u64 64),Z2365,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3550,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1204,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3764,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u20 Z1386 20),Z2045,Z2782⟩,⟨⟨Z768,Z4049,Z768,Z768⟩,Z1522,Z2285,(R Z2910 u128 128)⟩,⟨⟨Z1035,(R (R Z4125 u43 43) u107 107),Z1035,Z1035⟩,(R u1 Z1644 1),Z2386,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z450,Z3596,Z450,Z450⟩,(R u121 Z1255 121),(R u6 Z1918 6),(R u115 Z2674 115)⟩,⟨⟨(R u6 Z641 6),Z3824,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1450,(R u121 Z2096 121),Z2802⟩,⟨⟨(R u65 Z824 65),(R (R Z4067 u43 43) u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2320,(R u57 Z2928 57)⟩,⟨⟨(R u6 Z1073 6),Z4148,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,(R Z2433 u107 107),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1122 7),(R u115 Z1775 115),Z2483⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3656,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1312,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u7 Z688 7),Z3874,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1483,Z2152,Z2840⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4091,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,Z1578,Z2345,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3505,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z1839,Z2564⟩,⟨⟨Z566,Z3735,Z566,Z566⟩,(R Z1370 u123 123),Z2016,Z2760⟩,⟨⟨(R u71 Z730 71),Z4019,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1508,(R u124 Z2261 124),(R Z2884 u64 64)⟩,⟨⟨(R u20 Z969 20),Z4111,(R u20 Z969 20),(R u20 Z969 20)⟩,Z1618,Z2369,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z417,Z3568,Z417,Z417⟩,Z1216,Z1886,(R u115 Z2639 115)⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,Z1402,Z2054,Z2786⟩,⟨⟨Z775,(R (R Z4053 u43 43) u107 107),Z775,Z775⟩,Z1528,Z2299,(R u57 Z2916 57)⟩,⟨⟨Z1043,(R (R Z4131 u43 43) u107 107),Z1043,Z1043⟩,(R u65 Z1673 65),Z2398,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z457,Z3613,Z457,Z457⟩,(R u121 Z1261 121),(R u70 Z1935 70),(R u115 Z2679 115)⟩,⟨⟨(R u6 Z648 6),Z3828,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R u121 Z2109 121),Z2806⟩,⟨⟨(R u65 Z835 65),Z4072,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1553,(R Z2327 u125 125),(R u57 Z2951 57)⟩,⟨⟨Z1079,Z4158,Z1079,Z1079⟩,Z1721,Z2439,Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3433,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u7 Z1130 7),Z1799,(R Z2487 u128 128)⟩,⟨⟨Z527,Z3666,Z527,Z527⟩,(R Z1320 u122 122),(R u71 Z1988 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2161,(R u115 Z2845 115)⟩,⟨⟨(R u20 Z899 20),Z4095,(R u20 Z899 20),(R u20 Z899 20)⟩,Z1583,Z2356,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u20 Z1174 20),Z1850,Z2579⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,(R Z1374 u123 123),Z2023,Z2765⟩,⟨⟨Z745,Z4023,Z745,Z745⟩,Z1512,(R u124 Z2265 124),Z2891⟩,⟨⟨(R u20 Z977 20),Z4115,(R u20 Z977 20),(R u20 Z977 20)⟩,Z1630,Z2376,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z428,Z3574,Z428,Z428⟩,(R u57 Z1226 57),Z1895,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z619,Z3799,Z619,Z619⟩,(R u124 Z1408 124),(R Z2062 u72 72),Z2791⟩,⟨⟨(R Z787 u72 72),Z4058,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1533,Z2304,(R u57 Z2920 57)⟩,⟨⟨(R Z1053 u69 69),Z4136,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1684 65),Z2412,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z466,Z3617,Z466,Z466⟩,Z1291,(R u70 Z1944 70),(R u124 Z2690 124)⟩,⟨⟨(R u70 Z661 70),Z3832,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2126,Z2814⟩,⟨⟨(R u20 Z849 20),Z4077,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1563,Z2331,(R u57 Z2955 57)⟩,⟨⟨(R u70 Z1093 70),Z4164,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,(R Z2456 u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3443,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1824,(R u57 Z2505 57)⟩,⟨⟨Z540,Z3707,Z540,Z540⟩,Z1344,(R u71 Z1997 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,(R Z2168 u122 122),(R u115 Z2850 115)⟩,⟨⟨Z935,Z4101,Z935,Z935⟩,Z1587,Z2360,Z3158⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3522,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1187 u8 8),Z1860,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z580,Z3760,Z580,Z580⟩,Z1378,(R Z2034 u8 8),Z2771⟩,⟨⟨Z755,Z4028,Z755,Z755⟩,Z1517,(R Z2271 u107 107),(R Z2906 u128 128)⟩,⟨⟨Z1022,Z4121,Z1022,Z1022⟩,(R Z1637 u128 128),Z2381,Z3231⟩⟩,⟨⟨⟨Z437,Z3579,Z437,Z437⟩,(R u121 Z1246 121),Z1905,(R u20 Z2660 20)⟩,⟨⟨(R Z628 u69 69),Z3806,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1420 124),(R u57 Z2072 57),Z2796⟩,⟨⟨(R u1 Z798 1),Z4063,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1538,Z2311,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z1063 6),Z4142,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,Z2424,Z3320⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3632,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1295,(R u70 Z1950 70),Z2707⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1475,Z2140,(R Z2829 u51 51)⟩,⟨⟨(R u20 Z860 20),Z4081,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1567,Z2335,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1100 70),(R Z1741 u66 66),(R Z2461 u64 64),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1113 7),Z1746,Z2474⟩,⟨⟨Z503,Z3652,Z503,Z503⟩,Z1306,(R u7 Z1968 7),Z2722⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2145,(R u115 Z2837 115)⟩,⟨⟨Z880,Z4088,Z880,Z880⟩,Z1573,Z2341,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),Z1830,Z2560⟩,⟨⟨Z560,Z3715,Z560,Z560⟩,Z1359,(R u71 Z2004 71),Z2757⟩,⟨⟨(R u71 Z726 71),Z4016,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2238,(R Z2880 u64 64)⟩,⟨⟨(R u20 Z952 20),Z4106,(R u20 Z952 20),(R u20 Z952 20)⟩,Z1614,Z2366,Z3183⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3563,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1210 u72 72) u84 84),Z1880,(R u115 Z2626 115)⟩,⟨⟨(R Z602 u5 5),Z3767,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1387,Z2048,Z2783⟩,⟨⟨Z769,Z4050,Z769,Z769⟩,Z1523,Z2287,(R Z2911 u128 128)⟩,⟨⟨Z1037,(R (R Z4127 u43 43) u107 107),Z1037,Z1037⟩,(R u1 Z1647 1),Z2390,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z451,Z3602,Z451,Z451⟩,(R u121 Z1257 121),(R u6 Z1920 6),(R u124 (R u115 Z2675 115) 124)⟩,⟨⟨(R u6 Z642 6),Z3825,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1451,(R u121 Z2098 121),Z2803⟩,⟨⟨(R u65 Z826 65),Z4068,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1547,(R Z2323 u125 125),(R u57 Z2929 57)⟩,⟨⟨(R u6 Z1074 6),Z4149,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2435,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1124 7),(R u115 Z1778 115),(R Z2484 u128 128)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3658,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1317 u122 122),(R u7 Z1977 7),Z2730⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1484,Z2154,Z2841⟩,⟨⟨(R (R Z895 u66 66) u84 84),(R (R Z4092 u43 43) u107 107),(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1579,Z2346,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3508,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u20 Z1168 20),Z1846,Z2565⟩,⟨⟨Z569,Z3737,Z569,Z569⟩,(R Z1371 u123 123),Z2017,Z2761⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2262,(R Z2885 u64 64)⟩,⟨⟨(R u20 Z973 20),Z4112,(R u20 Z973 20),(R u20 Z973 20)⟩,Z1621,Z2371,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z421,Z3569,Z421,Z421⟩,(R u57 Z1220 57),Z1889,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,Z1404,(R Z2059 u72 72),Z2787⟩,⟨⟨Z781,Z4054,Z781,Z781⟩,Z1529,Z2301,(R u57 Z2917 57)⟩,⟨⟨Z1045,Z4132,Z1045,Z1045⟩,(R u65 Z1675 65),(R Z2404 u43 43),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z459,Z3614,Z459,Z459⟩,Z1263,(R u70 Z1938 70),(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨(R u6 Z651 6),Z3829,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,(R Z2112 u107 107),Z2808⟩,⟨⟨(R Z840 u113 113),Z4073,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1559,(R Z2328 u125 125),(R u57 Z2952 57)⟩,⟨⟨(R u70 Z1086 70),Z4160,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,Z2442,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3434,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1139 71),Z1810,(R u57 Z2493 57)⟩,⟨⟨Z528,Z3684,Z528,Z528⟩,(R Z1321 u122 122),(R u71 Z1991 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,(R Z2164 u122 122),Z2846⟩,⟨⟨(R u20 Z900 20),Z4097,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1584,Z2357,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3514,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u20 Z1176 20),Z1851,Z2580⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,Z1375,Z2025,Z2766⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1513,(R u124 Z2266 124),Z2897⟩,⟨⟨Z1004,Z4116,Z1004,Z1004⟩,Z1634,Z2377,Z3211⟩⟩,⟨⟨⟨Z431,Z3575,Z431,Z431⟩,(R u57 Z1229 57),(R Z1900 u69 69),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z622,Z3801,Z622,Z622⟩,(R u124 Z1411 124),(R Z2063 u72 72),Z2792⟩,⟨⟨(R Z789 u72 72),Z4059,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1534,Z2306,(R u57 Z2921 57)⟩,⟨⟨(R Z1054 u69 69),Z4138,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1687 u113 113),Z2416,Z3317⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3618,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1292,(R u70 Z1946 70),Z2700⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2132,Z2815⟩,⟨⟨Z854,Z4078,Z854,Z854⟩,Z1564,Z2332,(R u57 Z2956 57)⟩,⟨⟨(R u70 Z1095 70),Z4167,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R Z2458 u64 64),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3445,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1825,(R u57 Z2506 57)⟩,⟨⟨Z550,Z3708,Z550,Z550⟩,Z1345,(R u71 Z1999 71),Z2753⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,(R Z2169 u122 122),Z2856⟩,⟨⟨(R u115 Z937 115),Z4102,(R u115 Z937 115),(R u115 Z937 115)⟩,(R Z1609 u64 64),Z2361,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3524,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1191,Z1866,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z590,Z3761,Z590,Z590⟩,(R u20 Z1380 20),Z2039,Z2776⟩,⟨⟨Z758,Z4030,Z758,Z758⟩,Z1518,Z2276,(R Z2907 u128 128)⟩,⟨⟨(R Z1025 u5 5),Z4122,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1638 u128 128),Z2382,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z440,Z3589,Z440,Z440⟩,(R u121 Z1249 121),(R u6 Z1909 6),(R u20 Z2663 20)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,(R Z1422 u84 84),(R u57 Z2074 57),Z2797⟩,⟨⟨(R u1 Z804 1),Z4064,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1540,Z2313,(R u57 Z2925 57)⟩,⟨⟨(R u6 Z1067 6),Z4143,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,(R Z2429 u107 107),Z3321⟩⟩,⟨⟨⟨Z477,Z3635,Z477,Z477⟩,Z1296,(R u70 Z1951 70),Z2710⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2141,(R u115 Z2833 115)⟩,⟨⟨Z863,Z4082,Z863,Z863⟩,Z1569,Z2336,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1102 70),(R Z1742 u66 66),Z2466,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3390,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),(R (R (R Z1772 u3 3) u43 43) u51 51),Z2479⟩,⟨⟨Z506,Z3653,Z506,Z506⟩,Z1307,(R u7 Z1973 7),Z2723⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,Z1481,Z2147,(R u115 Z2838 115)⟩,⟨⟨Z889,Z4089,Z889,Z889⟩,Z1575,Z2342,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3472,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1156 71),Z1836,Z2562⟩,⟨⟨Z563,Z3725,Z563,Z563⟩,Z1362,Z2005,Z2758⟩,⟨⟨(R u71 Z727 71),Z4017,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1502,Z2241,(R Z2881 u64 64)⟩,⟨⟨(R u20 Z955 20),Z4108,(R u20 Z955 20),(R u20 Z955 20)⟩,Z1615,Z2367,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3564,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1212 u72 72) u84 84),Z1883,(R u115 Z2627 115)⟩,⟨⟨Z607,Z3775,Z607,Z607⟩,(R u20 Z1389 20),Z2049,Z2784⟩,⟨⟨Z771,Z4051,Z771,Z771⟩,Z1525,Z2291,(R u57 Z2914 57)⟩,⟨⟨Z1039,(R (R Z4128 u43 43) u107 107),Z1039,Z1039⟩,(R u1 Z1659 1),Z2392,Z3237⟩⟩,⟨⟨⟨Z453,Z3603,Z453,Z453⟩,(R u121 Z1258 121),(R u6 Z1924 6),(R u115 Z2676 115)⟩,⟨⟨(R u6 Z644 6),Z3826,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1453,(R u121 Z2100 121),Z2804⟩,⟨⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,(R Z2325 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z1076 6),Z4151,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1716 u2 2),Z2436,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3425,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1126 7),(R u115 Z1784 115),(R Z2485 u128 128)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3661,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1318 u122 122),(R u7 Z1978 7),Z2736⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,Z2156,(R u115 Z2843 115)⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4093,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1581,Z2348,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3509,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u20 Z1170 20),Z1848,Z2566⟩,⟨⟨Z570,Z3746,Z570,Z570⟩,(R Z1372 u123 123),Z2019,Z2762⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1510,(R u124 Z2263 124),Z2886⟩,⟨⟨(R u20 Z975 20),(R (R Z4113 u43 43) u107 107),(R u20 Z975 20),(R u20 Z975 20)⟩,Z1624,Z2372,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z424,Z3570,Z424,Z424⟩,(R u57 Z1223 57),Z1890,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z613,Z3782,Z613,Z613⟩,(R u124 Z1405 124),(R Z2060 u72 72),Z2788⟩,⟨⟨Z784,Z4055,Z784,Z784⟩,Z1530,Z2302,(R u57 Z2918 57)⟩,⟨⟨Z1048,Z4133,Z1048,Z1048⟩,(R u65 Z1679 65),Z2410,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z460,Z3615,Z460,Z460⟩,Z1269,(R u70 Z1940 70),(R u124 Z2684 124)⟩,⟨⟨(R u6 Z653 6),Z3830,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,Z2117,Z2809⟩,⟨⟨Z845,Z4075,Z845,Z845⟩,Z1561,Z2329,(R u57 Z2953 57)⟩,⟨⟨(R u70 Z1089 70),Z4161,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2444,Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3437,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),Z1820,(R u57 Z2496 57)⟩,⟨⟨Z531,Z3689,Z531,Z531⟩,Z1322,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3880,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,(R Z2166 u122 122),Z2847⟩,⟨⟨(R u20 Z903 20),Z4098,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1585,Z2358,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3517,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1178,Z1852,Z2583⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,Z1376,Z2028,Z2767⟩,⟨⟨Z751,Z4025,Z751,Z751⟩,Z1514,(R u124 Z2268 124),Z2898⟩,⟨⟨Z1013,Z4118,Z1013,Z1013⟩,(R Z1635 u128 128),Z2378,Z3228⟩⟩,⟨⟨⟨Z433,Z3577,Z433,Z433⟩,(R u57 Z1231 57),(R Z1901 u69 69),Z2647⟩,⟨⟨Z625,Z3803,Z625,Z625⟩,(R u124 Z1414 124),Z2064,Z2793⟩,⟨⟨(R Z791 u72 72),Z4061,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1535,Z2307,(R u57 Z2922 57)⟩,⟨⟨Z1057,Z4139,Z1057,Z1057⟩,Z1693,Z2418,Z3318⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3619,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1293,(R u70 Z1947 70),Z2703⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2138,Z2820⟩,⟨⟨(R u20 Z856 20),Z4079,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1565,Z2333,(R u57 Z3012 57)⟩,⟨(R u70 Z1097 70),Z1733,(R Z2459 u64 64),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3446,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),Z1826,(R Z2511 u51 51)⟩,⟨⟨Z552,Z3710,Z552,Z552⟩,Z1350,(R u71 Z2000 71),Z2754⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2223,Z2859⟩,⟨⟨(R u115 Z939 115),(R (R Z4103 u43 43) u107 107),(R u115 Z939 115),(R u115 Z939 115)⟩,(R Z1610 u64 64),Z2362,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3531,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1193,Z1869,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,Z1381,Z2042,Z2780⟩,⟨⟨(R Z760 u8 8),Z4031,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1519,Z2278,Z2908⟩,⟨⟨(R Z1027 u5 5),(R (R Z4123 u43 43) u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1639 u128 128),Z2384,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3591,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1251 121),(R u6 Z1912 6),(R u20 Z2666 20)⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1428,(R u57 Z2081 57),Z2800⟩,⟨⟨(R u1 Z808 1),Z4065,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1541,Z2315,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z1069 6),Z4145,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1704,(R Z2430 u107 107),Z3323⟩⟩,⟨⟨⟨Z480,Z3641,Z480,Z480⟩,Z1297,Z1952,Z2712⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2142,Z2834⟩,⟨⟨(R Z870 u2 2),Z4083,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1570,Z2337,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1103 70),(R Z1743 u66 66),Z2468,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1120 7),Z1773,(R Z2482 u128 128)⟩,⟨⟨Z512,Z3654,Z512,Z512⟩,Z1309,(R u7 Z1974 7),Z2724⟩,⟨⟨Z686,Z3873,Z686,Z686⟩,Z1482,Z2150,(R u115 Z2839 115)⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4090,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,Z1576,Z2343,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3495,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,Z1837,Z2563⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,Z1365,Z2011,Z2759⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1507,(R (R Z2248 u43 43) u60 60),(R Z2883 u64 64)⟩,⟨⟨(R u20 Z962 20),Z4109,(R u20 Z962 20),(R u20 Z962 20)⟩,Z1616,Z2368,Z3204⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3566,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1214 u72 72) u84 84),Z1884,(R u115 Z2630 115)⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,(R u20 Z1392 20),Z2051,Z2785⟩,⟨⟨Z772,Z4052,Z772,Z772⟩,Z1526,Z2297,(R u57 Z2915 57)⟩,⟨⟨Z1041,(R (R Z4130 u43 43) u107 107),Z1041,Z1041⟩,(R u65 Z1670 65),Z2396,Z3257⟩⟩,⟨⟨⟨Z454,Z3611,Z454,Z454⟩,(R u121 Z1260 121),(R u6 Z1925 6),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨(R u6 Z647 6),Z3827,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1454,(R u121 Z2107 121),Z2805⟩,⟨⟨(R u65 Z832 65),Z4070,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,(R Z2326 u125 125),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z1077 6),Z4152,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1718 u2 2),Z2437,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3427,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u7 Z1129 7),(R (R Z1794 u67 67) u107 107),(R Z2486 u128 128)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3663,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1319 u122 122),Z1979,Z2742⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2158,(R u115 Z2844 115)⟩,⟨⟨Z898,Z4094,Z898,Z898⟩,Z1582,Z2351,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1172,Z1849,Z2567⟩,⟨⟨Z574,Z3754,Z574,Z574⟩,(R Z1373 u123 123),Z2022,Z2764⟩,⟨⟨Z739,(R (R Z4022 u43 43) u107 107),Z739,Z739⟩,Z1511,Z2264,Z2889⟩,⟨⟨(R u20 Z976 20),Z4114,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1625,Z2374,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z425,Z3572,Z425,Z425⟩,(R u57 Z1225 57),Z1892,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z616,Z3783,Z616,Z616⟩,Z1407,(R Z2061 u72 72),Z2790⟩,⟨⟨(R Z786 u72 72),Z4056,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1531,Z2303,(R u57 Z2919 57)⟩,⟨⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1681 65),Z2411,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z463,Z3616,Z463,Z463⟩,Z1290,(R u70 Z1941 70),(R u124 Z2687 124)⟩,⟨⟨Z656,Z3831,Z656,Z656⟩,Z1462,Z2121,Z2810⟩,⟨⟨(R u20 Z847 20),Z4076,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1562,Z2330,(R u57 Z2954 57)⟩,⟨⟨(R u70 Z1091 70),Z4163,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2450,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),Z1823,(R u57 Z2497 57)⟩,⟨⟨Z538,Z3690,Z538,Z538⟩,Z1329,(R u71 Z1994 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3881,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1491,(R Z2167 u122 122),(R u115 Z2849 115)⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4100,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1586,Z2359,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u20 Z1181 20),Z1858,Z2586⟩,⟨⟨Z579,Z3759,Z579,Z579⟩,(R u20 Z1377 20),(R Z2033 u8 8),Z2768⟩,⟨⟨Z752,Z4027,Z752,Z752⟩,Z1516,(R u124 Z2269 124),Z2901⟩,⟨⟨Z1019,Z4119,Z1019,Z1019⟩,(R Z1636 u128 128),Z2379,Z3230⟩⟩,⟨⟨⟨Z434,Z3578,Z434,Z434⟩,(R u57 Z1232 57),(R Z1902 u69 69),Z2659⟩,⟨⟨(R Z627 u69 69),Z3805,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u124 Z1417 124),(R u57 Z2070 57),Z2794⟩,⟨⟨Z792,Z4062,Z792,Z792⟩,Z1536,Z2309,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z1060 6),Z4140,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1695,Z2422,Z3319⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3620,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1294,(R u70 Z1949 70),Z2706⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2139,Z2821⟩,⟨⟨(R u20 Z858 20),(R (R Z4080 u43 43) u107 107),(R u20 Z858 20),(R u20 Z858 20)⟩,Z1566,Z2334,(R u124 Z3098 124)⟩,⟨(R u70 Z1099 70),Z1736,(R Z2460 u64 64),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3456,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z1827,Z2541⟩,⟨⟨Z553,Z3712,Z553,Z553⟩,Z1353,(R u71 Z2002 71),Z2755⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1497,Z2234,Z2860⟩,⟨⟨(R u115 Z942 115),Z4104,(R u115 Z942 115),(R u115 Z942 115)⟩,(R Z1612 u64 64),Z2363,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1198,(R Z1874 u5 5),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,(R u20 Z1383 20),Z2043,Z2781⟩,⟨⟨Z766,Z4048,Z766,Z766⟩,Z1520,Z2280,(R Z2909 u128 128)⟩,⟨⟨Z1032,(R (R Z4124 u43 43) u107 107),Z1032,Z1032⟩,Z1640,Z2385,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3593,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u121 Z1252 121),(R u6 Z1915 6),(R (R Z2668 u51 51) u60 60)⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R u57 Z2083 57),Z2801⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2317,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z1071 6),Z4146,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,(R Z2431 u107 107),Z3327⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3645,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1298,Z1958,Z2713⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2143,Z2835⟩,⟨⟨Z876,Z4085,Z876,Z876⟩,Z1571,Z2339,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z1105,(R Z1744 u66 66),Z2470,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
