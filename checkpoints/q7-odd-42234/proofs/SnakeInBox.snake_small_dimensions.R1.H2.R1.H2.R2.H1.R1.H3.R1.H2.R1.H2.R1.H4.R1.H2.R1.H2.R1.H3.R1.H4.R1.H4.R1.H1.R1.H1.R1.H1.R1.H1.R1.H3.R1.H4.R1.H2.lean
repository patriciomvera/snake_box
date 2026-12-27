import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 59930564976683) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 3162407) (lf 12013854883) (lf 12013854883)) (node (lf 16711622825) (lf 128653061865496) (lf 16711622825) (lf 16711622825)) (lf 46734814781461)) (node (node (lf 1433735) (lf 1957999) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678582308) (lf 3342667) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705567) (lf 131955757547606) (lf 69823216705567) (lf 69823216705567)) (lf 1794139)) (node (node (lf 47832447000599) (lf 1126035161941164210) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 3539321) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 120409073868947) (lf 8389599345) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 12080701492) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 1062977070778040516))) (node (node (node (lf 1089541) (lf 131407411962027) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 3440943) (lf 99517145063587) (lf 99517145063587)) (node (lf 94905178124558541550600218) (lf 138549740404776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 972894631594852500)) (node (node (lf 1543675923) (lf 132507192090855) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 3473755) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819308721) (lf 15301853284) (lf 12819308721) (lf 12819308721)) (lf 121510733439179)) (node (node (lf 118209782210711) (lf 136905708339384) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040583343) (lf 3211649) (lf 16040583343) (lf 16040583343)) (lf 14564253893) (lf 14966988961)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 31339772698647) (lf 15704580202) (lf 31339772698647) (lf 31339772698647)) (lf 7449862223) (lf 13208364209366475784230))) (node (node (node (lf 1368199) (lf 59930565189677) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 3473719) (lf 56627600613411) (lf 56627600613411)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (lf 122609976533143)) (node (node (lf 14161240211) (lf 7584194609) (lf 14161240211) (lf 14161240211)) (node (lf 129205167055019) (lf 3424615) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 84628054144109948558278664) (lf 16980599019) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3959857203) (lf 12214255621) (lf 3959857203) (lf 3959857203)) (lf 1044953874094915720) (lf 6913024067)) (node (node (lf 6375858207) (lf 3260687) (lf 6375858207) (lf 6375858207)) (node (lf 9076626847213796245654) (lf 12215001142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16174948559) (lf 66527500754985))) (node (node (node (lf 1679505) (lf 130307900350669) (lf 1679505) (lf 1679505)) (node (lf 100617059360931) (lf 3350935) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100906021045) (lf 136351925076026) (lf 139100906021045) (lf 139100906021045)) (lf 1777879)) (node (node (lf 117108525670547) (lf 1007699) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 3408241) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 7969822190145161560200) (lf 139105067049149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 16107044869) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 10805829785) (lf 3522841) (lf 10805829785) (lf 10805829785)) (node (lf 101717107974313) (lf 16107315312) (lf 101717107974313) (lf 101717107974313)) (lf 14430150867) (lf 15638257833)))) (node (node (node (node (lf 548899) (lf 109412288176133265261609034) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3309863) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531963) (lf 10201579544) (lf 1531963) (lf 1531963)) (lf 51132995510293)) (node (node (lf 1695919) (lf 62129856929839) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678565896) (lf 3473749) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11732696719070832476190) (lf 125358956118106) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 52232909905995)) (node (node (lf 84022336846697872777953286) (lf 16577781975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 3391869) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 14967070927)) (node (node (lf 981886983952621714) (lf 3195139) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517816152213) (lf 12483354682) (lf 99517816152213) (lf 99517816152213)) (lf 14027432133) (lf 1062977070777794724))) (node (node (node (lf 565253) (lf 9224444023324234498218) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 3260721) (lf 125906229436579) (lf 125906229436579)) (node (lf 105016045559963) (lf 116560312827956) (lf 105016045559963) (lf 105016045559963)) (lf 52232775721031)) (node (node (lf 1812127763) (lf 132507192058031) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 3342685) (lf 58827831877675) (lf 58827831877675)) (node (lf 12685090977) (lf 138553901154406) (lf 12685090977) (lf 12685090977)) (lf 122610245001371)) (node (node (lf 7896026205551489900678) (lf 136904768684216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702701) (lf 1089543) (lf 11879702701) (lf 11879702701)) (lf 14027382921) (lf 122060556402896)) (node (node (lf 12684861589) (lf 3211529) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666835947558) (lf 16644104312) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040730831) (lf 9076870068535266394310))) (node (node (node (lf 9740061023700435124228) (lf 62129722662989) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239724199971) (lf 3211577) (lf 30239724199971) (lf 30239724199971)) (node (lf 68723570860077) (lf 128655075131446) (lf 68723570860077) (lf 68723570860077)) (lf 9076770979996205891734)) (node (node (lf 46730922074131) (lf 132507192107185) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064430763) (lf 3178857) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 84628054252200188107194376) (lf 16846250171) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405347) (lf 14227767301) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 15504023779)) (node (node (lf 14966595743) (lf 3391763) (lf 14966595743) (lf 14966595743)) (node (lf 31339772813353) (lf 14228267092) (lf 31339772813353) (lf 31339772813353)) (lf 16174948557) (lf 66528037642281))) (node (node (node (lf 1679533) (lf 139104396091621) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3178821) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058205) (lf 119860995244116) (lf 12685058205) (lf 12685058205)) (lf 14564384921)) (node (node (lf 117110136316053) (lf 679987) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 3391859) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 16980353229)) (node (node (lf 50031738740763) (lf 139104999932092) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286643) (lf 16912449541) (lf 33538930286643) (lf 33538930286643)) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 1319069) (lf 3277083) (lf 1319069) (lf 1319069)) (node (lf 12416639129) (lf 16912621692) (lf 12416639129) (lf 12416639129)) (lf 14698602707) (lf 16712016101)))) (node (node (node (node (lf 1597573) (lf 109412288167125515646877738) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3457321) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064422427) (lf 116559507521576) (lf 33539064422427) (lf 33539064422427)) (lf 12544200348022960848916)) (node (node (lf 270353) (lf 69826438324327) (lf 270353) (lf 270353)) (node (lf 128104984289447) (lf 3408215) (lf 128104984289447) (lf 128104984289447)) (node (lf 12819292335) (lf 136354072559706) (lf 12819292335) (lf 12819292335)) (lf 104576584825608357357961290)) (node (node (lf 100615582834835) (lf 2039929) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 3506557) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 122610245099727)) (node (node (lf 4093911069) (lf 3260675) (lf 4093911069) (lf 4093911069)) (node (lf 103915996881045) (lf 14362402902) (lf 103915996881045) (lf 103915996881045)) (lf 15906480325) (lf 61029942616103))) (node (node (node (lf 1613957) (lf 9224444022773874507946) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 3391797) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911211163) (lf 126455917625396) (lf 105015911211163) (lf 105015911211163)) (lf 47834326425623)) (node (node (lf 10134659219) (lf 1080995317913796782) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 3375461) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 104466222612656) (lf 138554169589866) (lf 104466222612656) (lf 104466222612656)) (lf 8191345281055680184474)) (node (node (lf 48929945346069) (lf 8389615707) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174686383) (lf 1089553) (lf 16174686383) (lf 16174686383)) (lf 15638077637) (lf 122060287901856)) (node (node (lf 1302559) (lf 3195149) (lf 1302559) (lf 1302559)) (node (lf 11437260579116744491030) (lf 1106046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972615) (lf 9076870068535266164902))) (node (node (node (lf 368657) (lf 110016382146554406048989228) (lf 368657) (lf 368657)) (node (lf 88859811120682653817520134) (lf 3473723) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11658617006051033448476) (lf 12214845494) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 66526426882133)) (node (node (lf 46731190542357) (lf 132506789224625) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 3391851) (lf 3020251173) (lf 3020251173)) (lf 15235326147) (lf 14832853205)) (node (node (lf 101715094462601) (lf 8389615725) (lf 101715094462601) (lf 101715094462601)) (node (lf 92484965266054652776169490) (lf 14630469637) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175328513094859710530) (lf 15772475619)) (node (node (lf 12819095703) (lf 3211543) (lf 12819095703) (lf 12819095703)) (node (lf 66524279136297) (lf 14630920282) (lf 66524279136297) (lf 66524279136297)) (lf 6107603027) (lf 136904835916005))) (node (node (node (lf 647185) (lf 139104396091565) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 3162439) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139100905971885) (lf 131955623329876) (lf 139100905971885) (lf 139100905971885)) (lf 14564368537)) (node (node (lf 7822230218758660702340) (lf 2023635) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906218149) (lf 3539315) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 87421711769747) (lf 8523735135) (lf 87421711769747) (lf 87421711769747)) (node (lf 29140480991253) (lf 1187847) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398212802) (lf 13134568224772871192612)) (node (node (lf 2886000675) (lf 3244321) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297241) (lf 98966247473176) (lf 136901614297241) (lf 136901614297241)) (lf 14698569875) (lf 136905372803241)))) (node (node (node (node (lf 1335443) (lf 131407546245291) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3195179) (lf 55528894341157) (lf 55528894341157)) (node (lf 32439015923739) (lf 126455112319016) (lf 32439015923739) (lf 32439015923739)) (lf 119311307415701)) (node (node (lf 1319057) (lf 69826438324271) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 3539287) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 860289795624386718) (lf 128658162139236) (lf 860289795624386718) (lf 860289795624386718)) (lf 122610379350227)) (node (node (lf 118209782161559) (lf 136905775456441) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226795) (lf 3441023) (lf 12819226795) (lf 12819226795)) (lf 127008023044291) (lf 14967087313)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846776247694688404) (lf 15301927012) (lf 846776247694688404) (lf 846776247694688404)) (lf 5302214727) (lf 13208364209916567371814))) (node (node (node (lf 319495) (lf 62129722712141) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 3522869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9224227824150620029082) (lf 138550545711156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 12617996333166656798742)) (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 3506533) (lf 129204227498147) (lf 129204227498147)) (node (lf 103366442483872) (lf 16107159664) (lf 103366442483872) (lf 103366442483872)) (lf 9224371956382669815962)) (node (node (lf 48932092846103) (lf 8523833403) (lf 48932092846103) (lf 48932092846103)) (node (lf 16174686377) (lf 11274616837) (lf 16174686377) (lf 16174686377)) (lf 15638077577) (lf 7181475939)) (node (node (lf 4228112411) (lf 3326221) (lf 4228112411) (lf 4228112411)) (node (lf 135802505322647) (lf 11275477032) (lf 135802505322647) (lf 135802505322647)) (lf 14027448525) (lf 66527500755045))) (node (node (node (lf 630789) (lf 139104396091627) (lf 630789) (lf 630789)) (node (lf 127004935774371) (lf 3195197) (lf 127004935774371) (lf 127004935774371)) (node (lf 12685107357) (lf 125356808634426) (lf 12685107357) (lf 12685107357)) (lf 14564384981)) (node (node (lf 86321931657363) (lf 1085498367919390896) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 3309933) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 121510733455565)) (node (node (lf 7969714099905612644488) (lf 8389369917) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 15435874309) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 15772442787)) (node (node (lf 1318945) (lf 3408153) (lf 1318945) (lf 1318945)) (node (lf 66524279119897) (lf 15436226662) (lf 66524279119897) (lf 66524279119897)) (lf 5839151171) (lf 16175145191))) (node (node (node (lf 1302673) (lf 9298240007368016167084) (lf 1302673) (lf 1302673)) (node (lf 57727649128487) (lf 3162443) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148527) (lf 119861129461846) (lf 34638576148527) (lf 34638576148527)) (lf 2040025)) (node (node (lf 30238247673875) (lf 2056371) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719403) (lf 3424633) (lf 3288719403) (lf 3288719403)) (lf 15369674949) (lf 52232909938719)) (node (node (lf 120409073885339) (lf 14093884496544365527102) (lf 120409073885339) (lf 120409073885339)) (node (lf 93089501971846011145191444) (lf 10201653272) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497035) (lf 130307766132933)) (node (node (lf 11476967587) (lf 3522851) (lf 11476967587) (lf 11476967587)) (node (lf 101716973658265) (lf 117657945423896) (lf 101716973658265) (lf 101716973658265)) (lf 48933972369477) (lf 1925227))))) (node (node (node (node (node (lf 286725) (lf 61030076801099) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 3211559) (lf 15235080355) (lf 15235080355)) (node (lf 16711622809) (lf 131951596797976) (lf 16711622809) (lf 16711622809)) (lf 51133264076869)) (node (node (lf 1695879) (lf 62129856929895) (lf 1695879) (lf 1695879)) (node (lf 89464347790445215167578120) (lf 3375445) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 69823216672815) (lf 136353804124246) (lf 69823216672815) (lf 69823216672815)) (lf 52233044189259)) (node (node (lf 47830836371475) (lf 16712130791) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 3187075) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 12913148743045081579550)) (node (node (lf 837756402579759250) (lf 211114555015280) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 12214255623) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 1062977070778040484))) (node (node (node (lf 73733) (lf 131407411765419) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 3178801) (lf 125905424130211) (lf 125905424130211)) (node (lf 94905178115550791936065562) (lf 11275321384) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 990909030104334484)) (node (node (lf 1812111379) (lf 132507192090831) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 3490139) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12819308705) (lf 128658296356966) (lf 12819308705) (lf 12819308705)) (lf 121510733373595)) (node (node (lf 6715326495144419672198) (lf 136905708208312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781505959783715651750) (lf 3309953) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637995717) (lf 14832836817)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 34638307680279) (lf 16107044871) (lf 34638307680279) (lf 34638307680279)) (lf 14027448523) (lf 131407277777063))) (node (node (node (lf 1630343) (lf 68726792478797) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 3506487) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064504365) (lf 119858981978166) (lf 33539064504365) (lf 33539064504365)) (lf 9076798002144061571270)) (node (node (lf 7748434236364146507923) (lf 111225344864161882050265136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129205167022243) (lf 3457383) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 84628054252200188107210772) (lf 16980599003) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3557187619) (lf 12214902838) (lf 3557187619) (lf 3557187619)) (lf 1044953874766020744) (lf 6913024035)) (node (node (lf 10805829787) (lf 3293455) (lf 10805829787) (lf 10805829787)) (node (lf 9076653869361651826838) (lf 12482723857) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16174948559) (lf 66528037642341))) (node (node (node (lf 1679493) (lf 130307900350637) (lf 1679493) (lf 1679493)) (node (lf 127005338427555) (lf 3547567) (lf 127005338427555) (lf 127005338427555)) (node (lf 139100906021037) (lf 138550948364346) (lf 139100906021037) (lf 139100906021037)) (lf 16711885015)) (node (node (lf 117110136283283) (lf 1007667) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 3441009) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 14832804045)) (node (node (lf 1269787) (lf 139104127525053) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 16107217008) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 1319071) (lf 3162395) (lf 1319071) (lf 1319071)) (node (lf 101717107974297) (lf 16643981329) (lf 101717107974297) (lf 101717107974297)) (lf 14698586323) (lf 136905372803301)))) (node (node (node (node (lf 9518817198302440767492) (lf 109412288176133265261609002) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3375401) (lf 1351717) (lf 1351717)) (node (lf 34638710399019) (lf 98967321215016) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429731908)) (node (node (lf 927837191354318982) (lf 69826572574823) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 3490133) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325111) (lf 126458467762266) (lf 12819325111) (lf 12819325111)) (lf 52232909905947)) (node (node (lf 84023517438318590189256710) (lf 16577781943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 3416479) (lf 7449600047) (lf 7449600047)) (lf 14430036163) (lf 14967070879)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 14227767303) (lf 103916265447589) (lf 103916265447589)) (lf 14832771277) (lf 1892455))) (node (node (node (lf 1122437) (lf 8781713157805590528170) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 3309873) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399648923) (lf 117659824472116) (lf 103916399648923) (lf 103916399648923)) (lf 48934106488855)) (node (node (lf 3422740499) (lf 131407411994831) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 3318163) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685025441) (lf 15436071014) (lf 12685025441) (lf 12685025441)) (lf 138003676356763)) (node (node (lf 7896026205551422750854) (lf 2056315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 1106053) (lf 132503030849709) (lf 132503030849709)) (lf 15638143175) (lf 999920078052524192)) (node (node (lf 14832345237) (lf 3227913) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835947542) (lf 16912449543) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13893198023) (lf 9076870068535266394278))) (node (node (node (lf 11342651529) (lf 62129722662957) (lf 11342651529) (lf 11342651529)) (node (lf 56628540137507) (lf 3359035) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (lf 9076798002144061472918)) (node (node (lf 46731190509587) (lf 132507192074417) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944579064422562) (lf 3228009) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97322144410151951708749891) (lf 12839352759550854397980)) (node (node (lf 88520954929301) (lf 16846119099) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405331) (lf 14228168788) (lf 3691405331) (lf 3691405331)) (lf 58829979639883) (lf 15772459235)) (node (node (lf 10671579287) (lf 3490067) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813337) (lf 14362001425) (lf 31339772813337) (lf 31339772813337)) (lf 1974481) (lf 13282196226605860044900))) (node (node (node (lf 918828892453732484) (lf 132507057823949) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3195205) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091061) (lf 125358553464916) (lf 16980091061) (lf 16980091061)) (lf 136903762043033)) (node (node (lf 117110136348821) (lf 1666398938913718322) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 3424627) (lf 12685025453) (lf 12685025453)) (lf 14295802051) (lf 16980353181)) (node (node (lf 50031738707987) (lf 1139548160517701820) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 16912523388) (lf 31339638579237) (lf 31339638579237)) (lf 1053955576194228418) (lf 13134568226422340206660)) (node (node (lf 1319065) (lf 3440925) (lf 1319065) (lf 1319065)) (node (lf 16711622839) (lf 1032209) (lf 16711622839) (lf 16711622839)) (lf 14430134467) (lf 136904835899561)))) (node (node (node (node (lf 1204359) (lf 109412288176132714901618730) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3506473) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 117659019165736) (lf 34638576115755) (lf 34638576115755)) (lf 12544200349672429617172)) (node (node (lf 401425) (lf 61030076833871) (lf 401425) (lf 401425)) (node (lf 101716168335497) (lf 3424599) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819292319) (lf 138553095848026) (lf 12819292319) (lf 12819292319)) (lf 104576584825608357357961242)) (node (node (lf 118207768879251) (lf 8121032793) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 3359103) (lf 12819243183) (lf 12819243183)) (lf 15503909063) (lf 122610245099679)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571364) (lf 14630469639) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906611405) (lf 57731273252903))) (node (node (node (lf 1105927) (lf 1941613) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 3424565) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 102816351084699) (lf 128654940913716) (lf 102816351084699) (lf 102816351084699)) (lf 12617996333166656897094)) (node (node (lf 10403094675) (lf 1080995317913600174) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 3391845) (lf 102816082665643) (lf 102816082665643)) (node (lf 104466222612640) (lf 15704506474) (lf 104466222612640) (lf 104466222612640)) (lf 9224371956933029675162)) (node (node (lf 31338296188951) (lf 8389615675) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879686313) (lf 1187973) (lf 11879686313) (lf 11879686313)) (lf 14027366537) (lf 120960776274080)) (node (node (lf 2214846487) (lf 3244301) (lf 2214846487) (lf 2214846487)) (node (lf 101717107859607) (lf 10200743953) (lf 101717107859607) (lf 101717107859607)) (lf 16040714439) (lf 9076870067985174806694))) (node (node (node (lf 630801) (lf 110016824881924623630434348) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 3506491) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11658900734477227884572) (lf 116560715481146) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 48934106603545)) (node (node (lf 46732801155093) (lf 1085498367919587536) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 3441003) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 14832853197)) (node (node (lf 101715631349909) (lf 8389615709) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 14630821978) (lf 12282405043) (lf 12282405043)) (lf 12175328519692063703115) (lf 15504007363)) (node (node (lf 14966579351) (lf 3227927) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136281) (lf 15301640209) (lf 66524279136281) (lf 66524279136281)) (lf 5704933443) (lf 15638257893))) (node (node (node (lf 385055) (lf 139104127590605) (lf 385055) (lf 385055)) (node (lf 1384489) (lf 3211591) (lf 1384489) (lf 1384489)) (node (lf 139100905971869) (lf 136353669906516) (lf 139100905971869) (lf 139100905971869)) (lf 16711885013)) (node (node (lf 7822230220957683957892) (lf 2023603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 3252619) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 1826911)) (node (node (lf 102815008792731) (lf 8523735103) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286613) (lf 1105937) (lf 33538930286613) (lf 33538930286613)) (lf 1679437) (lf 13134568226422339960868)) (node (node (lf 6644129827) (lf 3277089) (lf 6644129827) (lf 6644129827)) (node (lf 12416622761) (lf 100065759117336) (lf 12416622761) (lf 12416622761)) (lf 8043744303020015894674) (lf 16175145129)))) (node (node (node (node (lf 1597587) (lf 130307900334251) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3244331) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 67623924883483) (lf 128654135607336) (lf 67623924883483) (lf 67623924883483)) (lf 121510330671253)) (node (node (lf 1450129) (lf 69826438291535) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 3359067) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819341497) (lf 131956697071716) (lf 12819341497) (lf 12819341497)) (lf 122610379350219)) (node (node (lf 100615985488019) (lf 136905775325369) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 3473791) (lf 16040452267) (lf 16040452267)) (lf 127008023109831) (lf 14967087265)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 15435874311) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 108202919607636519910162470))) (node (node (node (lf 581639) (lf 62129722712109) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 3359031) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9224227824150619963546) (lf 12080627764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12617996332616565440534)) (node (node (lf 12013723795) (lf 7584211053) (lf 12013723795) (lf 12013723795)) (node (lf 129205167038635) (lf 3539301) (lf 129205167038635) (lf 129205167038635)) (node (lf 1597507) (lf 138555109113976) (lf 1597507) (lf 1597507)) (lf 1810525)) (node (node (lf 48929945329673) (lf 8255266907) (lf 48929945329673) (lf 48929945329673)) (node (lf 8855234388183685070992) (lf 11275378728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1044953874766020804) (lf 6778806339)) (node (node (lf 6375596059) (lf 3162383) (lf 6375596059) (lf 6375596059)) (node (lf 7010591510958326464662) (lf 12080021521) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14027448525) (lf 57731273498665))) (node (node (node (lf 368669) (lf 132507057873101) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 3277117) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091067) (lf 126456320278586) (lf 16980091067) (lf 16980091067)) (lf 14564384981)) (node (node (lf 99516071190675) (lf 1085498367650955440) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 3342701) (lf 4094009381) (lf 4094009381)) (lf 8338874188302428700867) (lf 139103053766869)) (node (node (lf 7969822190145161576596) (lf 14020088513050138345532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550856883) (lf 15436128358) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 8634112179769926238370)) (node (node (lf 1297054836638056464) (lf 3424537) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 66524279021593) (lf 15704342545) (lf 66524279021593) (lf 66524279021593)) (lf 5839151123) (lf 132506789404841))) (node (node (node (lf 1433745) (lf 8855504637150434525356) (lf 1433745) (lf 1433745)) (node (lf 57727112241161) (lf 3195211) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148511) (lf 125358687682646) (lf 34638576148511) (lf 34638576148511)) (lf 1777817)) (node (node (lf 47830433718291) (lf 1859795) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719399) (lf 3449251) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 102815008776339) (lf 8523849849) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 11274616839) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 130307766132901)) (node (node (lf 12013838499) (lf 3178789) (lf 12013838499) (lf 12013838499)) (node (lf 136901614280873) (lf 119856968712216) (lf 136901614280873) (lf 136901614280873)) (lf 48933972369429) (lf 61030211084331))))) (node (node (node (node (node (lf 548869) (lf 61030076801067) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 3227943) (lf 12013887651) (lf 12013887651)) (node (lf 136901614182553) (lf 136349643374616) (lf 136901614182553) (lf 136901614182553)) (lf 51133264076821)) (node (node (lf 1433759) (lf 69826572574827) (lf 1433759) (lf 1433759)) (node (lf 89464347826474012186542088) (lf 3391829) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 69823216672799) (lf 138552827412566) (lf 69823216672799) (lf 69823216672799)) (lf 51133398278171)) (node (node (lf 47832446984211) (lf 16712130775) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468971) (lf 3219847) (lf 7449468971) (lf 7449468971)) (lf 12027664488512300269574) (lf 12913288357382577569822)) (node (node (lf 981871590655615122) (lf 3162371) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447603) (lf 12214919222) (lf 103916265447603) (lf 103916265447603)) (lf 14832738507) (lf 1044961022799544484))) (node (node (node (lf 172037) (lf 129207851638955) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 3211569) (lf 99517413499043) (lf 99517413499043)) (node (lf 94905178124557991190806554) (lf 100067638165556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573102740)) (node (node (lf 3422724115) (lf 132507192090799) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 3195229) (lf 1400875) (lf 1400875)) (node (lf 12819243169) (lf 131956831289446) (lf 12819243169) (lf 12819243169)) (lf 122610245066955)) (node (node (lf 7895918115861830975622) (lf 1121531562716496056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 57349) (lf 1450033) (lf 1450033)) (lf 13356277897) (lf 14832836769)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (node (lf 30239992635415) (lf 16107233392) (lf 30239992635415) (lf 30239992635415)) (lf 14027448519) (lf 131407143526599))) (node (node (node (lf 1122313) (lf 68726792478765) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 3522871) (lf 56628003282983) (lf 56628003282983)) (node (lf 33539064504349) (lf 125356540198966) (lf 33539064504349) (lf 33539064504349)) (lf 8191327264458147414166)) (node (node (lf 1220629) (lf 132507192107241) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 3506535) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 84628054252196339615170568) (lf 16980598971) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187603) (lf 12482723845) (lf 3557187603) (lf 3557187603)) (lf 1044953874766004360) (lf 7181459523)) (node (node (lf 10805829783) (lf 3326223) (lf 10805829783) (lf 10805829783)) (node (lf 9076653868811560468630) (lf 12483436602) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1712333) (lf 62129454227497))) (node (node (node (lf 1417373) (lf 139104127639757) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3391811) (lf 127005875298467) (lf 127005875298467)) (node (lf 139100906021021) (lf 12483280954) (lf 139100906021021) (lf 139100906021021)) (lf 14564384921)) (node (node (lf 99516339658901) (lf 811091) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 3482023) (lf 12684992683) (lf 12684992683)) (lf 11953868503918561476612) (lf 16980353237)) (node (node (lf 32437673631771) (lf 139105000063196) (lf 32437673631771) (lf 32437673631771)) (node (lf 6863008549520194945170) (lf 16643981317) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314800843) (lf 55531981545509)) (node (node (lf 10805813401) (lf 3195163) (lf 10805813401) (lf 10805813401)) (node (lf 136901614297269) (lf 16644186232) (lf 136901614297269) (lf 136901614297269)) (lf 14295916739) (lf 16175145189)))) (node (node (node (node (lf 1204357) (lf 109411845445267746617638954) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3408169) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638710399003) (lf 100066832859176) (lf 34638710399003) (lf 34638710399003)) (lf 12544200349672429731860)) (node (node (lf 1187857) (lf 62129856897103) (lf 1187857) (lf 1187857)) (node (lf 92919941079177) (lf 3539285) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819325103) (lf 128657491050586) (lf 12819325103) (lf 12819325103)) (lf 52232909840411)) (node (node (lf 84023517546408279781031942) (lf 16577650871) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91277957943850287122169894) (lf 3441021) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15503777987) (lf 14967038159)) (node (node (lf 1946378261) (lf 3227907) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447573) (lf 14228185172) (lf 103916265447573) (lf 103916265447573)) (lf 15906513101) (lf 57731273482311))) (node (node (node (lf 1220741) (lf 9224444023324234301610) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 3195187) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911276715) (lf 119858847760436) (lf 105015911276715) (lf 105015911276715)) (lf 52232641470535)) (node (node (lf 3422773267) (lf 131407411994799) (lf 3422773267) (lf 3422773267)) (node (lf 58827831861283) (lf 3342687) (lf 58827831861283) (lf 58827831861283)) (node (lf 12416589985) (lf 131957099724906) (lf 12416589985) (lf 12416589985)) (lf 120410684874907)) (node (node (lf 1253401) (lf 8523849851) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 139269) (lf 11879702697) (lf 11879702697)) (lf 14564253833) (lf 122060556402848)) (node (node (lf 14832607389) (lf 3326217) (lf 14832607389) (lf 14832607389)) (node (lf 11437233557518980268054) (lf 16912539772) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972619) (lf 8781695141208057757862))) (node (node (node (lf 6198790635083801870468) (lf 68726792429645) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 3391803) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723570810925) (lf 136351656640566) (lf 68723570810925) (lf 68723570810925)) (lf 9076798001593970114710)) (node (node (lf 46732801122323) (lf 132507057856689) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 3309929) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 12839492372788972978204)) (node (node (lf 84122774184073) (lf 1135045110511911098) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 14362001413) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 15369789635)) (node (node (lf 12819095707) (lf 3277077) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136309) (lf 14362484822) (lf 66524279136309) (lf 66524279136309)) (lf 1728595) (lf 13282196226605860044840))) (node (node (node (lf 253969) (lf 132507057823917) (lf 253969) (lf 253969)) (node (lf 8486322021408760414342) (lf 3227973) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091053) (lf 126458065109076) (lf 16980091053) (lf 16980091053)) (lf 1777877)) (node (node (lf 6641530511650192507012) (lf 2056439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 3473779) (lf 15906250925) (lf 15906250925)) (lf 15369543875) (lf 139103053717709)) (node (node (lf 10404224882845128286226) (lf 1139548160517701820) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579221) (lf 1032197) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173398221003) (lf 13134568226422340206628)) (node (node (lf 2885984291) (lf 3178785) (lf 2885984291) (lf 2885984291)) (node (lf 101717107875993) (lf 1187966) (lf 101717107875993) (lf 101717107875993)) (lf 14430134419) (lf 15638241449)))) (node (node (node (node (lf 1335431) (lf 138004750246123) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3522857) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576115739) (lf 119858042454056) (lf 34638576115739) (lf 34638576115739)) (lf 119311307530389)) (node (node (lf 663569) (lf 61030076833839) (lf 663569) (lf 663569)) (node (lf 128104984289445) (lf 3473751) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911309487) (lf 14630764634) (lf 105015911309487) (lf 105015911309487)) (lf 104576584816600607743361050)) (node (node (lf 100615985504407) (lf 8120901689) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040468655) (lf 3383707) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 1004422578034032798)) (node (node (lf 4093878293) (lf 3293443) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571348) (lf 14630838362) (lf 846777897163571348) (lf 846777897163571348)) (lf 8707854109071898132676) (lf 56631493189671))) (node (node (node (lf 73735) (lf 62129722712165) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 3473717) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7010609527555859234970) (lf 131953475846196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12617996333166656897046)) (node (node (lf 12013707411) (lf 1080995317645164718) (lf 12013707411) (lf 12013707411)) (node (lf 129204361732267) (lf 3424613) (lf 129204361732267) (lf 129204361732267)) (node (lf 104466222547104) (lf 136355548954736) (lf 104466222547104) (lf 104466222547104)) (lf 9224371956933029609626)) (node (node (lf 48930482233367) (lf 8523833451) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 10200743941) (lf 132503030833321) (lf 132503030833321)) (lf 15638143173) (lf 1859683)) (node (node (lf 6375612447) (lf 3260685) (lf 6375612447) (lf 6375612447)) (node (lf 105015642742935) (lf 10201735192) (lf 105015642742935) (lf 105015642742935)) (lf 16040845519) (lf 1908841))) (node (node (node (lf 237573) (lf 110016824881924623227781164) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 3522875) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685107381) (lf 117660227125306) (lf 12685107381) (lf 12685107381)) (lf 66526426882073)) (node (node (lf 46732801187861) (lf 1085498367919587504) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 3457387) (lf 7315234859) (lf 7315234859)) (lf 14161600707) (lf 16980353243)) (node (node (lf 119309428007061) (lf 8389501021) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550840499) (lf 15301640197) (lf 12550840499) (lf 12550840499)) (lf 113813212455107) (lf 15504007331)) (node (node (lf 14966841503) (lf 3277079) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 15302008932) (lf 31339638497305) (lf 31339638497305)) (lf 5704933395) (lf 128108608659625))) (node (node (node (lf 647199) (lf 139104127590573) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 3227975) (lf 22542605918217) (lf 22542605918217)) (node (lf 9298010295745849426076) (lf 138552693194836) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14564368537)) (node (node (lf 7822230220957885309060) (lf 2056419) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8707709976289488486564) (lf 3375481) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295867589) (lf 52232909938767)) (node (node (lf 120407194837147) (lf 8523604031) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638464533) (lf 1187975) (lf 31339638464533) (lf 31339638464533)) (lf 5167996997) (lf 128108474425541)) (node (node (lf 87650737709102135901454371) (lf 3359011) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12416622745) (lf 102264782405656) (lf 12416622745) (lf 12416622745)) (lf 1744981) (lf 16712016041)))) (node (node (node (node (lf 1597603) (lf 130307900137643) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3260715) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665770) (lf 131952670539816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 990910679573217476)) (node (node (lf 1712273) (lf 69826438291503) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 3391835) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819341489) (lf 136354743648356) (lf 12819341489) (lf 12819341489)) (lf 138003676373211)) (node (node (lf 118208171532435) (lf 136904835801273) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 3506559) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 14967054545)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (node (lf 1499191) (lf 15436144742) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 13208337187768711561254))) (node (node (node (lf 1122439) (lf 68726792478821) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3408183) (lf 1368103) (lf 1368103)) (node (lf 9224218816401005428890) (lf 102266795671606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 119311441748119)) (node (node (lf 14161207443) (lf 7584210993) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649251) (lf 3359079) (lf 102816082649251) (lf 102816082649251)) (node (lf 4765294659) (lf 16644030584) (lf 4765294659) (lf 4765294659)) (lf 51133398294605)) (node (node (lf 48930482233353) (lf 8255266875) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466419) (lf 12080021509) (lf 1466419) (lf 1466419)) (lf 972891882010476680) (lf 6778806307)) (node (node (lf 4228112407) (lf 3211535) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651925158) (lf 12080783412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132505178595533) (lf 66528037642343))) (node (node (node (lf 9887797121271134814212) (lf 132507057873069) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 3244351) (lf 127005338443943) (lf 127005338443943)) (node (lf 103916399665325) (lf 128655343566906) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043093)) (node (node (lf 117108257235091) (lf 1085497268139327664) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 3285391) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 121510733455517)) (node (node (lf 7969822186296669536392) (lf 139105067180253) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12282388643) (lf 15704342533) (lf 12282388643) (lf 12282388643)) (lf 129206375243971) (lf 1876069)) (node (node (lf 10805829789) (lf 3473689) (lf 10805829789) (lf 10805829789)) (node (lf 11511308765289750265880) (lf 15704662122) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6107586627) (lf 16712016103))) (node (node (node (lf 1695889) (lf 9298226494919463764140) (lf 1695889) (lf 1695889)) (node (lf 57727112224777) (lf 3244363) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705591) (lf 126458199326806) (lf 69823216705591) (lf 69823216705591)) (lf 16711884953)) (node (node (lf 30238650343447) (lf 1859763) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 3473785) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 69825364451359)) (node (node (lf 120407194820755) (lf 8523849841) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 11275395112) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 128108474179749)) (node (node (lf 15235063971) (lf 3195173) (lf 15235063971) (lf 15235063971)) (node (lf 136901614280857) (lf 125354526933016) (lf 136901614280857) (lf 136901614280857)) (lf 51132995625029) (lf 59930565173323))))) (node (node (node (node (node (lf 548883) (lf 58830516477995) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3260711) (lf 15235113123) (lf 15235113123)) (node (lf 9150418326558640242840) (lf 138548666662936) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 48933972254741)) (node (node (lf 1695903) (lf 62129856929871) (lf 1695903) (lf 1695903)) (node (lf 89464347826477860678582280) (lf 3424597) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11732412989545260630046) (lf 14362329174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 67626206978075)) (node (node (lf 47832447049751) (lf 16712130743) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 3375485) (lf 4228243495) (lf 4228243495)) (lf 12027736546106338197510) (lf 14967070935)) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996995733) (lf 12482723847) (lf 103915996995733) (lf 103915996995733)) (lf 15906480331) (lf 1062975421309026468))) (node (node (node (lf 303109) (lf 9224444023324234498250) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 3244337) (lf 125905692565667) (lf 125905692565667)) (node (lf 105016045559979) (lf 102266661453876) (lf 105016045559979) (lf 105016045559979)) (lf 1761367)) (node (node (lf 5570207763) (lf 132507192058063) (lf 5570207763) (lf 5570207763)) (node (lf 58827026571307) (lf 3277149) (lf 58827026571307) (lf 58827026571307)) (node (lf 12685090993) (lf 136354877866086) (lf 12685090993) (lf 12685090993)) (lf 122610245066907)) (node (node (lf 7896026202252887867526) (lf 1121531562716496056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11216124826914795126800) (lf 1105925) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15638077639) (lf 14832771233)) (node (node (lf 14832378013) (lf 3178761) (lf 14832378013) (lf 14832378013)) (node (lf 34638307581975) (lf 16643981319) (lf 34638307581975) (lf 34638307581975)) (lf 14966989007) (lf 131407143297191))) (node (node (node (lf 9739988966106397196292) (lf 68727060930661) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540153895) (lf 3178809) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570860085) (lf 126456051843126) (lf 68723570860085) (lf 68723570860085)) (lf 9076798002144061571222)) (node (node (lf 29138736029715) (lf 132507192107217) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 3539303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644359235) (lf 68725718556749)) (node (node (lf 84628054252200188107210760) (lf 16846250203) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3959873587) (lf 12483338298) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 7181459491)) (node (node (lf 12819112095) (lf 3358995) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 14227767313) (lf 1515577) (lf 1515577)) (lf 16174948557) (lf 66527500738601))) (node (node (node (lf 1679517) (lf 139104127639725) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3490115) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (lf 16711885015)) (node (node (lf 117108525703317) (lf 811059) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 3359091) (lf 15906218155) (lf 15906218155)) (lf 11953940561512599404548) (lf 14832803997)) (node (node (lf 50031738724379) (lf 139105000063164) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 16644087928) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 57731139018789)) (node (node (lf 10805813401) (lf 3244315) (lf 10805813401) (lf 10805813401)) (node (lf 12416639145) (lf 16912449553) (lf 12416639145) (lf 12416639145)) (lf 14295916691) (lf 132506789388457)))) (node (node (node (node (lf 1335429) (lf 109412288176133265261412394) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3424553) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064487963) (lf 102265856147496) (lf 33539064487963) (lf 33539064487963)) (lf 12544182333624451366932)) (node (node (lf 139273) (lf 62129856897071) (lf 139273) (lf 139273)) (node (lf 128104447402149) (lf 3359063) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819325087) (lf 131956025983066) (lf 12819325087) (lf 12819325087)) (lf 67626341195803)) (node (node (lf 87421443301523) (lf 1117028512710705334) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 3473789) (lf 11879702699) (lf 11879702699)) (lf 14430101703) (lf 14967038111)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (node (lf 101716973625493) (lf 14362001415) (lf 101716973625493) (lf 101716973625493)) (lf 14832738501) (lf 57731273482279))) (node (node (node (lf 1351813) (lf 9224435015574619766954) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 3375413) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911276699) (lf 125356405981236) (lf 105015911276699) (lf 105015911276699)) (lf 52232641470487)) (node (node (lf 82814444134824463330082835) (lf 1080995317913796814) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994520702001000833058) (lf 3514795) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 855787295642878112) (lf 136355146301546) (lf 855787295642878112) (lf 855787295642878112)) (lf 9224371956933029675210)) (node (node (lf 13745439023113) (lf 8389615723) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 1187845) (lf 132503030849705) (lf 132503030849705)) (lf 14564335813) (lf 122060556337312)) (node (node (lf 8117414157133615939732) (lf 3178765) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11437260579666835849238) (lf 1032199) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 9076843046387410583718))) (node (node (node (lf 237585) (lf 68726792429613) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 3440955) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570810909) (lf 138550679928886) (lf 68723570810909) (lf 68723570810909)) (lf 1777753)) (node (node (lf 29139004497941) (lf 132507057660081) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 3359083) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 12839492372788570325020)) (node (node (lf 101715094462613) (lf 2072701) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 14362386518) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 15369789603)) (node (node (lf 14966579355) (lf 3162391) (lf 14966579355) (lf 14966579355)) (node (lf 31339772715033) (lf 14630469649) (lf 31339772715033) (lf 31339772715033)) (lf 5839167571) (lf 132506789404901))) (node (node (node (lf 385041) (lf 139104396091597) (lf 385041) (lf 385041)) (node (lf 8486322024707362447494) (lf 3342661) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16980091037) (lf 128657088397396) (lf 16980091037) (lf 16980091037)) (lf 16711885013)) (node (node (lf 7822122132367603810436) (lf 2023651) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 3506547) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 10404368998033204142098) (lf 139104060407996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 1089662) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 13134550210374361710628)) (node (node (lf 3422855203) (lf 3211553) (lf 3422855203) (lf 3422855203)) (node (lf 136901614297257) (lf 92369177608216) (lf 136901614297257) (lf 136901614297257)) (lf 14698569923) (lf 16712081641)))) (node (node (node (node (lf 1597575) (lf 131407546245323) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3162411) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638576050203) (lf 125355600674856) (lf 34638576050203) (lf 34638576050203)) (lf 121510330785941)) (node (node (lf 1187977) (lf 69826438324303) (lf 1187977) (lf 1187977)) (node (lf 101716168319113) (lf 3490135) (lf 101716168319113) (lf 101716168319113)) (node (lf 105015911309471) (lf 126459138850916) (lf 105015911309471) (lf 105015911309471)) (lf 104576584825607806998102042)) (node (node (lf 118208171548823) (lf 1693419987324829752) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 3408255) (lf 11745452199) (lf 11745452199)) (lf 127007486173379) (lf 14967087321)) (node (node (lf 6241624093) (lf 3326211) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 15301640199) (lf 828761849185206420) (lf 828761849185206420)) (lf 1695823) (lf 13208364209916567371846))) (node (node (node (lf 188423) (lf 68727060930667) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 3506485) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9224227824150620029098) (lf 136351522422836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12617969311018801217558)) (node (node (lf 14161191059) (lf 1076488969238724782) (lf 14161191059) (lf 14161191059)) (node (lf 102815948431523) (lf 3457381) (lf 102815948431523) (lf 102815948431523)) (node (lf 104465954111648) (lf 138554572243056) (lf 104465954111648) (lf 104465954111648)) (lf 9224362949183415074970)) (node (node (lf 48929945346057) (lf 8523833435) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686381) (lf 10201636888) (lf 16174686381) (lf 16174686381)) (lf 15638143185) (lf 6913040483)) (node (node (lf 2080595991) (lf 3293453) (lf 2080595991) (lf 2080595991)) (node (lf 135802505322663) (lf 11274616849) (lf 135802505322663) (lf 135802505322663)) (lf 8781650092566125297862) (lf 62129454243941))) (node (node (node (lf 368645) (lf 132507057873125) (lf 368645) (lf 368645)) (node (lf 100616656707747) (lf 3178813) (lf 100616656707747) (lf 100616656707747)) (node (lf 12685107373) (lf 119859250413626) (lf 12685107373) (lf 12685107373)) (lf 66526426865689)) (node (node (lf 83417800140907063963435012) (lf 8892402629997261095088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 3539307) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 14832853149)) (node (node (lf 6789122479188201341064) (lf 8389500989) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 15301910628) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 15772442819)) (node (node (lf 8191210140627843104918) (lf 3375385) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119913) (lf 15435874321) (lf 66524279119913) (lf 66524279119913)) (lf 6107619411) (lf 136905372803303))) (node (node (node (lf 9961593105864873607174) (lf 9298240007368016167116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727112241189) (lf 3342663) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564735) (lf 14228111444) (lf 1564735) (lf 1564735)) (lf 136903762026649)) (node (node (lf 1237015) (lf 2056403) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 3408249) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 69825364451415)) (node (node (lf 102814874558611) (lf 69826438225983) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661720085) (lf 10200743943) (lf 33538661720085) (lf 33538661720085)) (lf 6241755211) (lf 125909316706469)) (node (node (lf 11208532131) (lf 3391779) (lf 11208532131) (lf 11208532131)) (node (lf 16711622837) (lf 116558433779736) (lf 16711622837) (lf 16711622837)) (lf 51133264076883) (lf 9150666052579048063144)))) (node (node (node (node (lf 873787397950718084) (lf 131407411962059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3309867) (lf 95119098552483) (lf 95119098552483)) (node (lf 94905178124558541550665754) (lf 136350717116456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 990910679573217428)) (node (node (lf 1204243) (lf 110621361578709332567638062) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 3440987) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12819341473) (lf 138553766936676) (lf 12819341473) (lf 12819341473)) (lf 122610379350171)) (node (node (lf 118209782145171) (lf 136905708339416) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452263) (lf 3178881) (lf 16040452263) (lf 16040452263)) (lf 14027382981) (lf 14967054497)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (node (lf 34638441930775) (lf 15704342535) (lf 34638441930775) (lf 34638441930775)) (lf 7449731143) (lf 13208364209916567142438))) (node (node (node (lf 1237127) (lf 59930565189709) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 3424567) (lf 30239321546787) (lf 30239321546787)) (node (lf 9224227823600260169882) (lf 116560447045686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 122610110881943)) (node (node (lf 12013756563) (lf 7584194665) (lf 12013756563) (lf 12013756563)) (node (lf 129204361715875) (lf 3408231) (lf 129204361715875) (lf 129204361715875)) (node (lf 5033730115) (lf 16912466044) (lf 5033730115) (lf 5033730115)) (lf 68725718605909)) (node (node (lf 84626873552489231146975240) (lf 8255135803) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691421747) (lf 12080685108) (lf 3691421747) (lf 3691421747)) (lf 1044949476048404616) (lf 7181492323)) (node (node (lf 6375596055) (lf 3244303) (lf 6375596055) (lf 6375596055)) (node (lf 9076653869361651925142) (lf 12214255633) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1712335) (lf 62129454243881))) (node (node (node (lf 1286289) (lf 139104127639781) (lf 1286289) (lf 1286289)) (node (lf 127005875314855) (lf 3277119) (lf 127005875314855) (lf 127005875314855)) (node (lf 103916399665309) (lf 131953878499386) (lf 103916399665309) (lf 103916399665309)) (lf 119311441764505)) (node (node (lf 99516339626131) (lf 1007715) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 3342703) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 7969822190145161576584) (lf 139105067180221) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388627) (lf 15704563818) (lf 12282388627) (lf 12282388627)) (lf 129207314784459) (lf 57731139264549)) (node (node (lf 10805829785) (lf 3490073) (lf 10805829785) (lf 10805829785)) (node (lf 12416639157) (lf 16107044881) (lf 12416639157) (lf 12416639157)) (lf 6107586579) (lf 136904835915945))) (node (node (node (lf 1302663) (lf 9298240007367613317292) (lf 1302663) (lf 1302663)) (node (lf 89462576903014139050622984) (lf 3293515) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216705583) (lf 128657222615126) (lf 69823216705583) (lf 69823216705583)) (lf 16711884953)) (node (node (lf 47830836387863) (lf 1728691) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449485359) (lf 3506553) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 69825364418639)) (node (node (lf 120409073901723) (lf 8523817073) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 12080021511) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 130307497435301)) (node (node (lf 11476983971) (lf 3227941) (lf 11476983971) (lf 11476983971)) (node (lf 12416524441) (lf 126454038577176) (lf 12416524441) (lf 12416524441)) (lf 51132995624981) (lf 59930565173291))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd641ab878509da007a6d7cb391b5b08f46d54411969a01545968b250602104403b8d97137535c601480270ede28766908916882335c41808055165a28746cb84109b5709e45ac8029004e245c57b899b15661fb45aa8da98e6e1dba208c05700aa000c00089e3142e05bc20882b09b432b9457e441191261cfc55e8ae70f2e13fc6b98d431691094e07b82530f6a10440808b411b42369e6d18b649b4b2db44968b689a4f25a421e89670dd6164c6934da3920e35b26d0cb410f6a08f45978b270f921f043e38b6116b22d5448587490f5e1eac28685111152022c6c18d9f89260f126c1cb2700420d7c1ae801e9afb2bcc502441184a610445a64d6d87d62482208c23d08222d944828d5b8f6a36226a9c41b124110463e08d7d16b1094e129823d026a04cc0db80f7004e008c20881011682354c5b289071ab60a24506899b146235b45a2835b07d60f026b6cd591b2a2cf26b5c34106fd356e5a0823d00aa2cb40008b2505f635ac6ad8077137a262c4f2816d127e05ba6b5c23d168235b417d8d59167a01545968001164a356c03b89bd131627940b683411ad6360c20e8d9b934a292a6b6c9071ad9356e2cb8907165e2c9c1f583c3092612440454d53826a04cc01380231aa6356a6bbc93916d9354e17d8411020204d409981b7165a2c946bb81b71aa635c46cd4d9d87be0f026cdc1b700aa2cb40008a8f1b0a05bc6ccc9e31b2f261c4f681da9aa70bec6a94411836e000459284111ac936561a08d93804e00941bf4d9187d6248a6b6c47707d60f0a6b5c32503b211041f584b89ad3144c6b94d5b851235466b58a10943b08f413c8b5888370fdc1bf8b3c882f1f4448f441181ee04cc09a823d048e2d6413c8b4c86f3217c4a0896684f324240148027004a35442898af71ae6266c5a48a851566183c472876f1ad9094e11e8133036e03dc01380250602287420b84190822106c13c8253048e2d046ad87b50f1e1e443e08b65120e356459e8379145e26945738b131b122d34317cd690c5e23aa6c7c673123d356e5a081b7143a104420c8135026603dc6ad4d7b8a0618cc2d0879684a709e40db8301143a106c2088419082e08f409a813301ee01545968027004a000c0008b2516b2353c5a082531216280c5028a071316263c4c989e5137e27540b78077021a1bd42eb8d5b0f6a363c5b28d59167a0de451789a5151e2b9c6bd4d8f8f6a1f1c5aa87490f561ebc44084ff16da18cc4bc8d8d9526360657d8b189ab7009c012802305122834508899b133e28c457e8d809a9f2d6411e8135026603dc0808b4d1ab635f46a74d8b87ee24826c4c663123d35f63da89090f8e2d546bcc7491ac3144c3d74d5b969a2d640138023051228444cf8afd1aa129d65798a7484f306dc1808a1d0836104420c823d026a04cc07b805700aa2cb40018001164a09e46ad816f1ac22d046bc8b4d0bae35f46c189a5151e2b9c6c28077137a262c50c82b11b0f1cfc4754d858bae1bd428186329b07009c0128a2f15ea36061bc8b3d1ab2245c5b24d7f87be35726bec3011aa7000c59282531aa628026bdc63309fe1ebc39a88ea9af3000459286271acb04346a989ce9ac306dc1808a1d0836105c11e80f7165a2c9408082471ac22d946b28d7780ee354c4dd4d758ba2183a6b9c5e10cb619226b2c30100ae000c6b282b11aa6285a6b2c101048e09e411e8135026603dc6b24d6b933e359e57e89169acb2d345ac89090a2635946b38d6b1ae326946b7caf5122d35b65aa87490fa61eba6b5cb131ad325e45b64d679102221c3d887d916c1359637986610c95358e48b8d1f9a3e28c26b0cb4d1a9a2d626afc5d11691357623584b89ab7278c6a9c9871aa535661a9890707ca0f026abc7d7123d35562358b689aa727b402a8b2d03b5354648b8d4f96ca353648485130fba199c3d788fb0c91287602b8055000600040b682af13d22b7450e4d4b8682111c1bd4d49867e0f24123837f0f3a28bc6a3cb151579351639b876c9a8724ec2e888ea9a4716146914d418bc2197432342f985f20aba69fc7850f061644436806a9a5716cc6954d3d858620c269dc739106a202a69cc3211a6f229c0454d35914220c2699ca851566183c3b780c504160e62698c903120134be39c883d101134b658a8ace9a570c840454d298e72204a693c2e700d5349615e843e9a47161c4b24d219566347e5858af69a3b0ea43cc8d1b94822b0e5728ac29a33092c1268cd999b2002a68bc0c50c193456062837e9a2710e40ea86b29a2306043594d0f89c21daa686c99f156d342e08083aa9a13091c1d44d078c6a1834681cd03151d34164cd8a3106f9340e4d28a8299cf002c10c8ce69a031b7c0354cff88ca338267ec36106c6007a67dc82910620bcc2c3806a99f319a43244cf7960a27ba67ac9bd19e701744c589b099e3220c3cc4cef930a002a676c7570ace20ba675c0d519d3002c673c05d130a2c0c4d74ce5962a28ea671c7c30ed93386433886500d5337e1aa84550871337647e88f3198d336e289864299b301dc4c48b051379335e4de807699ab26745864cd395ce2c5457a4cd189a2133c4134ccf89fe1e72666c5eb0bda007a665c2590f5d332608c8648998f097c3d74cc581d21882661cc6d0f7a31c2660ccc1193a329c3db8cb49983330464b87bd193533063dc87c31949) (ReplayFast.packedGroup 6 0x9c0128001164a356c482862f168204341f5868f13a20efc59e898b067a23fc6c1837f13ca28dc0b789a1151635d45a4865d0a161922317c1b70c5d374e3ef8dbc8c5f0154596800116da11f43174db983f20b1a6adc279169a000c09a8133036e01545968001164a356c5ac89cf12122d9423b81d902c603dc5978b271b722ce450187b50f921f1c5b08b550e92144c3d488a9114e022c38781d69b732d9423b81d916da11f44bf897b168a2d845b4845b067212d26adcb6508ee000c09a813303b203dc3c78b391ab62d0448683e70d1e0efc59e833d1ba61ef46dbcb611b4f0ce425b4d5b826604d40018b650f1e2ce41d18b6503b2356c59e8dd30f6a376a6b2c6ed12c9356e23b81d907e62db423e8b4508aa12ca584cb0b161109e65a6827916ca000c09a8133036e03dc0008b251ab635926ccc3e5124535d601480251ae9356e4828d79167a36fc59c8d5b16b236641d488e711d20fdc6d387b51241369e4828029004e00940118285141a266c5428ab30c1e1dbc5a48b550cba1f444924da18a2619226ccc905004e008c51d89a514160a143da8d8a9ab724146ad89050052009c0128023050a282c50689a5133628ec55e8a850752239c474879d0c1e13fc5a4865d1b2f17843244d79804e009419f837f075233945174d778fea36e26b8c9430d6535464cd8abe940b1fd46db4279969a000c09a8133036e03dc0008b2504f23592347c35307be0efa13cc27916721a3c4848b590f1f1f04501468f84f22ce402a8b2d00021e3c4d28a3b0d1e0ea2501c027004628066a882848f273684508478f965e2c9c0148027004a008c5058a83050a1ed43e487c10f8e2d845ac8b550e92144c6b987a9169222a4453860f0ba2022c2e68b510e26193213cc055165a000413c868f868e18be6cc816c84f307641d48a3b134a28bc013802506fe2cf41f98b6d12f625fc5b48b6108d6094e19c84b8800704d409981b701ee08f41298b3904f204045a08d710f1e18bc0018b6507de241c1e0835b04a335dc5a2400392561ed45a08b39165e008400188ef12162d645b687bd0f723782001c8e311c21ed45a08b39047a01540148027004a000c0008b251b9a2cf41bf8a2f146e26944d08a8f1516183c5a4868f0c6613fc3c9825116b2280c3d7898b0ea227945ae893d02d91a3e49581630de61a3c5a887918bc635e23c7cb41167208f43c7847711e60f9c1dd478f88ee0f9c1e1462f81ee04cc09a825304f204046b887b516822ce43178b6507de241c490462f81ee04cc09a825304f204046b887b516822ce411e862f067a1e3c4858b590f7a1ee45b08da716a91e3e19e823d07ce0f02317c0f7036e04cc09a825304f204046b887b516822ce411e81d90c5e23cc4858b590f7a1ee45b08b5507ce0ce41dd8dad09162cf45a28a05088212e2317cb41167208f40db80f700aa2cb4013802500062c946e68b3d06fe28bc4d28ae7162618bc1288d97140118be3c787910c5d35c65a08b391ae22d941f78907149537762b386b89ba3143466e4a4b8fea2482502c055165a009c012800300022c941c18a2f134a292c547841d0602093c5018a051316263c4f289bf02de361403b4d7196822ce411e8a07940e239c6b88b55067a2db44bf8b610fce369e1f38339077636b42458b3d06822d126bcc6d10d65281e0138025140e2d644858dcd1ba22cf251cc9a31471281e59780211ba636cc59e8b5506a60f846e6822f072e23bc1c98b6d035225fc5b087e71a7d09e61298b39036e000c0008b25169a09e43da8d79168204344ea8993140e09446ee8da69af309e45a68253167203dc1d283a71af22d944828de38f6a36f26bccb391af224246ee8b589bc324e4496893716c22d545a28b6916a221a43c18781045a13dc03586e108ca25b26bccb39047a35e46ee8b591bc61d446f04de38f6a35826f0cb5d126a2db26bcc7b5167208f45978b271bba2d646bc8b550f862d8428987af1ae61ec439a88fb0ea22d2444088a7115219345ae808b16da1bcc389897916a22c646a1899d15d535e63da8d789bbf21a446e4ddd8f6a07646edc7bd0f7237665b08dd596aa0ce46ea4dd788da01aa6eacb2f164e008433085cb11b61cc439988dd0e1a1c3c435886d011601ac19081ad096909e60db8055165a00045928279139f04346cb89ce9ba7009c0128dd1922e2bdc6e7cb0b14620dfa6e6c35307c20f0213ccb4d04a62ce409a8133036e03dc1d283a704f22d946dfc7f51b7d372e4d08a8a9b931dbc6e3c60f1b8b2adc5728a889b872a2c6e0caaf146d36fe4828dbd880224826ddcb0b150936e648289209b6f0fec4924db19a1a28d26d7c6631b57241448f4279969a2ce411e8029004e009413c88df11c2245c6b88af716aa266c5188a8506fe183c59e8b491b5608bc6d788ef0f062db4496893516d2217c5ae4daf8bc21964323870716da24dc5a84279969a2ce411e8027004a09e44848b5916da36cc5aa897f16c20ce43f3891715ee266c518837f167a36b61f9822f0535104658a8b1284f32d3459c823d004e00942088b451b5a09e45ac89171b662bdc5aa899b14620dfc59e83f308aa36c2208cb4d167208f40138025082236bc13c8b59122e2bd457b89a51336292c518841d06fe110459e83f31b6636d66d88b549b671cdc6b84db1964e0084117839311fa)) (q (ReplayFast.packedGroup 6 0x35641f2823d1bf6248220ac1011682193c32a8b650747241c6c8439f9c3a2832086c003036e03dc02a8001164a2d341cf839d021a27444c589e502da0e8c20a890d165e2c9c0108d83078e0f6c1ec8b39167a373412b825b06a61a3c666849316da022c4bd897f16d22d84235870d0b860ce41c9864d051e16cc46d4d83804a008c0a489d9133628c46ca8b3d16da25ec5b4890d165e2c9c01083530d1e0f7c23583c10922124c1c9808b03ee1c34666850f0c9935ae28987a8931f1ed43dc8db4882b0e8c0008055036e2c941cf839d021a27444c589e502da274c4c789bf169a243407b8b2f164e2cb401380230c9e04e432b8b4916da17846b985130c8e16c42858b590e1e360c04582f700ee226c6b58477082a10341df83c507be0f9c11e8b3d16720dec3e08dea9ad72cbc593864f121a195c5a485e10c8e35cc2d8870f01161bcc5b68027004a25e458989a5145e12443478d6b1679373e1ea8a4b167133f60138025004605241c188bb13b1249e1f58cfc87472d9402a81b700022c941cf839d021a27444c589e502da2d3400183a3124e0f1c3318cfd921a248a4dec31d0115249e4868025004605244ec899b1462365459e86631b310e8e5b2839f169a24343278d9087431bec44b8978873f2d3400181b702c603dc012802316820e841cf83a70746249c5b289bd029227644cd8a3116da11dc23e8b45004e00941bf897b167a356c5b449bd88ee058c5978055165a00840008b250c9e195c5a48b6d0bc2120c23e8b4502da27944c589bd00ee33f447688f30872116422b8e0a99fb165c2f0864f165e2c9c01380251ae6191c27f85130a161c3c5ac808b113633f459e837f145e269455e89130f3d33f6593802119fa115421a82bd003e038c0614927804a008c4828dcf029227644ee899b133e28c45088dfb124d373e4828027004a193c70c8b3d1c46373c50649e380ae0154000816d13c6261c712ca5708a5388e3278e21920a247c6fdc02700461ed43fa8dfa9c330fdc49148bb961628c21d0c00301ee00940118e1907420e9409a814913b2277c4cd89a114622a1457f88bb16d9354e3308646924f009c0128d52917709e45b2892712122d641238b39047a009c012897f122e0dfc5b087b50f722cf419c88ba924f19840148025124e2d2470fc60f1aea17345a88e1b8e0e191a6d6c9050837009c012841b124509e6482866704f2247a09acb6d0c9e2cbc010813516ca195c5a485e1124e23b44bd897f16d22d8437285cb0e6618744b481e909ea375a6a0c5cb0fe60ce446d49278bc22cbc59380211ae6191c2d885130e1e2d64045824716720cb44bd897f16d22d8437285cb0fe61ccc30e88dd03d213d470b48bb9b5a2d5209ac64f047a241413c8d4d124e2d6420081348f1b24140148027004a35043798923123e0fdc20087b50f1a2cf459c8b61048e2d643e88b5506fe28bc51a89a5133e2c4c55b897911761dca70cc00302c6386470d83c7079e0f4c59c8d7716c938765858ab29c3700a401280230292275c4ec89a5133628ec54283a911d20cfc1a3860f167a2d145a484551c362d945b68023004a05244eb89a514760ea41a38b45067a25ec6938b689c37197470a4e198c9e04e470a8b650cae2d245b685e10c9e38545b28b2f004225ec4bf8b6916c235e437285cb167a1ccc30e846b03d213d44b78e1790e201aa70ac02700462414491891f07ee10043da8b3d16720cfc14283a919ca282a709caaf13bd38464828d409c1f1fbc48f4e0d91221e82705c06b1c131b8c700c4f50c3909e611e8d4d04f1369658189e28f1b1f5c3f8813516b109e65ac87f5026b091c59c413396a2250c4b44003836e058c07b8133026a000c13c810116821e34128cda5091609426d2cda5125609446fec35b08b610e26dbcdf9124619cc5a44a07908e1edc6a2478d9682076402a8b2d0002076c4f689ef130e262c4dd89e3154a05b40b785d71b6e2db437b878d16ca281c5b480271bfa37dc6a58b3c940f241c01380251c0e2cf41a08e008f1b2db43c6897b16d11e365b68b2f164e1244249808b03b21e3448583b716b21e3c59c897f140e2d843da87b90672170c6ef8b548f1b2db423b8027004a1e34703cb2f164e1244249808b004211ac1a983df09720e4c1e082e903ee0a2c11a833b04d621a42e187cf1a72234a6dbcb41004e00946db8b6507d637b42598b3d088237f41c14db79b6e2da4702c97b16d936de2eb8b4100b201545968027004a2c944a78e03167a0d046db837f145e28dc4d289a1151e2a6c5458df90d9e2db437b847f0d2218cc2cc80769c0711ac1ef84b29b6f175c5b686f71c06242c5ac878f167225fc1f38db69c07009c012868f0f1b2cf41a0837f145e28c44d2899b151e2b9c5898af70c6623ac4bc891709fe1cd43c688810f6a1ea45ac4e019bfa0dfa6ffc35b077d37f64838027004628c451b899b134228345458df9169219bc491891f07de1ed46fdc285167137e601480251bdd349e4a28b2f0042349a6fbc90707ca37d633c89229be718746f8c8f712c937be2e7860e9bdb241c1a983e5077d37ae51a82851bd3267c5084de791d628bc58a8ae69bcb1c442b286b89bc32db4495892d126e2da45a885e90daa1c1c3594ddb89de18726adc94519bd18be43a806a84f309e423b8b4d026a04cc0db80f700aa) (ReplayFast.packedGroup 6 0x4d40018027004a01544798b6d0f1e2cf44bf897b16c22da402c8b491bf22a24545899f13422adc51b837f070636544738441124d273e03b8487131f270456e8a5e8f1f09e402a8b6d11da2d94367c97f12f62d843c78b6880af23bc11787e70f0501560998101168209e45b280ff026a000c07b8b6d00ae01545968027004a008c4bf897b16c22da44c78b3d00b22d246fc8a851516266c4d089d9146e05241c18d9503b6114c4f78415960a296202ccb6900b201545968025004617d420a8943128a2d445a285d70dee36545178a31134a266c54d89d90d26052436781db19ee2a924c7c02500461a3c3c784930916381c4a181d903d205240c389dd131e267c59c8a111a7110563c78b3d0052009c01286e512d22594220883310d221641c18b5516ba28d439c84148f1f2cbc010878f0dd21bac035899390e225ae23889668f1f2cbc010896912ca11cc2388db6851f2db44958939125a24dc49a897f168a2da45a88b5d16c2116c42c86d512d504ce07b813504f22d945a68133051e2d041ec8055165a00940118001164a1e3c4cd89d9029206cc4e7478f921a00a4013802514622a146ca837f168a0cf44748d910916183c1f383c516922ce411e8a2914050a3e13c8b6507b204d4013802500460cfc1bf8a31146e266c4d089d915ee2a2c0a4891703b21ed4147890916b21e3c3dc87bd1bb22ce2147c13504f22d9407e80f716da076402c8055165a00a4012897f12f62d840ed89ef13162a941478b591ad2349c5a4428f8f6a1e3c3dc8dd5167104ce13c8b6513262d0407b8b3d169a24343478b6d165e2c9c249849101160d4c1ef83c1004204cc1ed8b3904ae33344bf897b16c22da42e1833908d61c341c9864d051e34ac46d413384f22d944c98b4101ee2cf45a6890d0d1e2db409a8025004625ec0998b69029207647034a298f8236d24c9c99316d927ce1f98da6932704d413c8b65167a03f41e98b4d025a2cbc593805700aa2cb40128023004204cc0a481d912fe25ec5b08b6903b611ac4f98993145235d459c804d0f1e2d646fd8a0304860c9c6a74dfb8f6a19842e585130a8535d61f98252826700a401289d913362a144bf897b16c22da42358dfb1692184c6ba86bb026537ee59780210bc21964372861f12de03ac6aa4db790de01aa6dacd6916b136b61aa845507251e3e123878e9a4f184c6ba86cc938b2ab44ccc0771332271213cc0f704f204045a08db51a4d3566223841e9a4f04d407b827902022d046938b3d07d6241c6c88b450682009c012837f146e26845458db69a4f09e40808b4101ee0fac0968d58924f2d144a28b2f0052009c0108d2712ce25a40d088330b2601ac3b8887516a91e3651c8382874f23f4414427981ee2d341d3878d04f1106e2f48e1a84f3199c4718905083628d44cf8278874f2d341d3878d8cce0f1c4828922874f2d3433383a6882b267c55b8770874f2d34482813501ee009c0128e19124e2cf45a0833f16da10541d3837f1462266c5068e20882b241470c8b3d124e2d0419f8e150f1a36b45a48a3713422a2c20a4279920a247c50883a31bf609e45a04de1867e0dfa20ac029004a387a09ac415026935e6230896c8273060421f4135969a193c6f08b650cae2d245b68135027223b44868b4108fa2d144bd8b690dca116c4b44a1590d601aa09ccb4d0bc203dc50a413581ee2db432b8b490272193c71188ed121a2d0409a8d79167a25ec5b486e51c5f11ac4b4413581ee04d2711c5e1142b2cbc59380211ae6191c2d8870f011625fc4bd8b6116d2172c19886e50e6618740f484f50a4601ac43888dc9347268c50a4de1969a04e432789051c322cf44938b41067e37841d38e23141a266c518841a9bc3193c07b8139026a3852507cafb141d103e2088ab084a328bc1bf400382c6000c207810104a22d024f1c6671c31103e5a6800302c63782086c64f123d000e00181b701ee04340808b41082a103c4f18b649c5b00a40138da89c5713e43c049e3965e00844f183c707b60f6459c8b3d06a638144768b6d12fe25ec5b08b69067211ac4b38395097221bc43881a300d538161a98b2f164e00843478dcd0922124c5b6808b12fe25ec5b08b69067211ac70385c3072607a4147822b00d636ce43788dc99fb21ac46e49e382c60094011814913b227744cd899f146228444c78b391a722cf46ca8cfd1c0a278a69ccd3911da242c5ac8b6d0f8225fc6d9897b16c22d545b48e2988d621a44b34d3987be0d4c5978b27004e008c34783c10922124c11e808b050a09fc3da87c10f920c945ac8b610b8634e446d498f804600940a489df13422bfc4ec899b1462009c1f3898f167a365467e837f168a110419e848b1b2223b421c498f87ce2cbc010898f11da2db44bf897b16c22da419c846b1c4f12e470bc96703d235564378e16931f0f9c6e6891704be2db45ac897b1aaa263a705ccd5146537fe66a8a86881f03dc001810d02022d0420a8db5081d37b64458deb8e6e1e5a6e7c7370f3936d61e38907025a35646e78b3c9ab3241c1a98d591bda366424889210fea36d43ee8b589b6b2c9c010878b04d600640fb8393072e11a433980ee93cb1cdc44587b70f31103e0118025029227744cf8a1113ca2cf467e89d9133628c4483802707d636445a2840f06fd36462458dfe9b07097c3d549e5920e))) (q (q (ReplayFast.packedGroup 6 0x194431a8a8f134a2a0c57a860b09ba39ac0948ebf02c139ae26e8bcd0ca23aec00d8111176a027404b807d16ea151429e87b50a3a39ac48b4ebf878e3af648b87b50a893aee04c809700f22dd4092812b07c6058275cc0f7179a01e45ba80c5016204ac6cc8be50ca23ada6ccc9071b313ade2e78d069d6b09e457a4eb3818a034c1ca8bbc9d63040431a4eaf950604044d28a8f0c693a96752837c9d5b11041bd4eab8fde2f82754c5cf0c153a9e44087969d4b09e45174e678be2060a4cec5cf013a025c5898b19134a26745418a931ccd103e207876c9d47240c4904ea18b9e183274fcd210ed9334e4758cd3122d3a7613287b29d3709943d74e9992863a5e36a89689d1b15ac35c4e8791221e5a6e3cdc70ee137fe6ff895a82ab055473ec67917c939864ad8cd599aa2ad272dc3e506a60e4a4d7c7c7177105563278155133628f455f8af704162f7473089af17721ce404d8099012e396c1e383f307ce245c5de8bc10f6a0cfc14e823d07522fb423b847d096a116c5e24e5b8136026404b8299054608f43da8917097211ac5de83cd17822fb412f8bd9136322443cc49af8136026410b87c7177a11ac72d498b87be12e20aac66d02a9261e2ec8cee8f3711ac5de41558cf22f9474a879b17721f1c10b8bbd041e08545748ab3150a082c5ee87391792173c73e8155072619ec5da83db136105565ee8a8515d21e6c5dc8215041e085c5de86791d2a2acc5f287c717923a3c39c85cf1cfa082c3278b71165e023403e806100be2ccc1e3898b17d205545da8e8d0d763a1c1cc8d3301de138400d809f016e02cc005856b130a261c4d7805d0d822f444a186b69d1b3a3c746860d09c23a22743cbdd150a2acc3cd8bb9042a083c10b8bbd0cf22f943e38e95078e26c64c5846b17d1262e327891715fe26844ef8af5134a2a3c5e48e8f0b9e1ce45b88b2f011a20f43b584e10cf62ed4744860d0d9201744d789b1130e262c4c289ef001603ec31a8143036a076a0aac15507c60e647438bc09d2b19845e64e9391f225a2748c2470f393a3e39c883f09c61daa746c7390ed6184c305883f0ba63a22745c14714762c544eb4e8996e22cbc04680c901a233a2743c461178a3a0649e834711d539f619e835511d624f45e24e7b928625923cdc20b0136025c3cd8bd91cf62f943ef829d054608f412f83c707f610145e08bbd176a0cfc73e84dd0cce2f3474085cf0ce62f22740cbb50c9e027404b8101075a290c4d08a970c6e13fc29f4e7d950a193c3398667179237bc5e64e7b8f362f645748ab304162f7439c809b012e39f4740829d04be2f041518bed126a0fcc5de833f11d619843368e7a9d0b251421b4e838e7220d43e1876a9d031ce43da87db0ed620d45f04e7d8f362f6410584dd1cf92626582898899eb33d403b4e7f820218da73ec09d0136025c73e8be10fb6236c14e87a70a7d39d608083ac8f372acc1058bdd0e721e2c3cd8be1106a1edc3b58e7517ca39f64bf8bec9ceb137404e809b012e01f403d8b750cce1fd414e82a30a7e0fbc73a4e77867e0eaa72fc813101615e42a7479b8f162a1404e809b00fa01ec73b879b1066397a73dcbc90b9e2f3273cc0cf06f939de105864f0136025c3da87b90ece0a8c5f283fb0ce6199c33f8bbd17922f345da8def81a637ba3cdcab304162f7439c876b09ba1e6a55ec46b1cc11e6e3c5864f013a026c04b807d00f62dd43f988db053a14fc1518881047a13fc1e3879b157a269457a891717ca0fbc3338e7584e2007428e4e73935e0172738c6f30e5d39be37989789cdb173c069860c9cd71f841ed8bb89cd3371c3b54e678c66183c27f84dd0a7d33be4c38cee9ccb399457f4e619cc22fa2732cdcb0c19398e5f28e6192f62fb272fc8b711b13976069837c9cb7245c72cc3c7097137964a385e91bc9395e15482ad0d261a440b3816b0a9a15246744e5591ee23b408c8cf89ca736c43b64a79960629e2728c4cf0b0613f2727c5e30d6535967268dd710de3592726c96912ce1bbc6aa4e4b8e6e1ce465388a1195d33f62e48cfc9c9302ec0914e4787ce097c1504dd788de375a722c58d0b121e02721c8a904c61eaa720c3e7077938f671e8e3f8dd221cc4b24e3d8c5e38e271dc1e90dd61cb271cc96512ce1bac6eb4b4d8a362d3271bc59300d61bac43e4e35803a14643d487af115209a2719c58f09f938c645488da9c43386c43988751c4138b63a487849c47386c438886f1c4334040358e1f88de25a270dc96512ce11b46804e15838a074425a4d018dc23402703c5af0b46236a567c95b160e26945678ae710121a244754e0587fe37ee0f5815e9bb319ec3984dd588d60e526dbc5110f51365e32f8d969b6b1c343944d95915234da129c1eb04a5353e074867102b534e627687849a4f237418a88d299ef095414f4ccd84ae0f025a8c70d0a1e192a5a6c8a70f512d06177806a965b25a44b3839503563382592c3fd12452a96558888b14b32694589897894530f1c4914a118f6a1fa43ee80549407100c33f892293bb22844694927962a2ac23c7cafb15251b3e33f8928851f340c3194279962a2a3a09ac3fd026719ac49140599a8e2ac202ac05516b1000e07b827916ca04cc0808b4100060f6c1ec8b39167a2db41e386cf11da381202ace2d16a9000e13c8b65051e04cc07f827916ca) (ReplayFast.packedGroup 6 0x1abc179819f1a4601aa78fc749078714443d743bb878623cc1dd4d839216360a74dc75512163a6a78ec439086a252418d82c69e371bbc376806a9e331ba4375806a9e2f0e5c1c981a901dd3c562498115077d3c4e4a58c649e2300c43c24f0f95d223aa786c2471a3b1cfc68e4f0b84461e0a784c2471a393c1e1238eed0f2d26f602089bc9e0b00b401886209e071f8c3c44f0186820cfc61e4eff842e3bfc6d44e818e6e1ce46514abd9d022af475849bb960626ea77fcdb106f53bf6267856a9df71e5c02c876a9df300b40d48d549def23ac55e86329deb00b4018862293ab01dc08489c115ba2752779c34106f53bc63058eef9b8a1dba776cd1b0751018636a80609dd3017c04e80991dd13bae35089009dd319e43984a8795f62a1a773c903123d3b961ad8900956b2bec55a4ee39d622f024edcafb13b53b1632d8ec49dc31cfc448875e948b298c5224edf817e060a76ec35312013b164848ec49db718cc3cb8ed995862a5276bc3651201355e4818d569dab1fbc46e4d819b022baa030c06100be3b4e04e80990e613b463a5894912013b3e3e887aa9d9b13fc31944179206105a765c5e10c8501860308e949b831d2411787d50f092a2e5458dc106f9268643489a0950b2a145858e7d95ee245a030c0611cf9354641a89be956f2f341d545f3803200742f94a9399ca2a0a030cbd100c21bdc5f64a8f8fca23724dfc7390ed926764df807680c32f442eb8bed126e2adc32786bb12fe25ec5f08be90dca2f2433d8bb500c21ed4547891680c3027404d809911ba35444b18881096a11dc4bc8b19133a2bec0698a93177a3ac40308bc09d931f3c3c04ab797da2adc763cec70cf62ed2763c3d307b22f040308bbc9d8b178466d4ec391fe159c67684330d713ae62eb8eb080bf3ae402f807d00f21b4438a4eb980be2fb475c8be912f625f45f28be10cde24147074ec1910220cc46c4e918e6e3a4275fc8b5104d3af61aa84389d77268c1444eb98dca017a759c8830e7e1e5a755c35b086d3a9e27f8ea69bbf03146ef4e8981c60e62732c1191b2d377e26e86209b53085c6a24927924e28ea6bfc821087d357648287ef1b11354604e809b11b52f76419876a933f034c1bf475f848e1e6202fcbed133e2f2438b870717a2174449b805f17ca2414491891f0ebe38645de87e917ba10045dc4bdd9d562f645ea87370f6a222c1f58bc116270cfc560c24711d61e646a88ae895672c644d7cafb147d269658c899b95f62b023afc90500f71f7448f405f97da267c3838bd1126e2f242e8871700be1bcc35d809d0136266c5de8ab317820cfc03d8af5134a2a6c5738b130d2223ac2a387350ebe2f646ae8bdd0e722f544bf89af1bbe2f826aec05f1282357442c89a09abb209c4bf88a117c126be3e789a192fe2f823afc7350e6e1cfc5ea8bdd1282217c4b3882708b622045e2847d12f101ee35d8bc900be2fb44cf870717a2174449b899b177a1bcc38b8ab317820f3419f875f176a26844d7897f17c201ec3ec87f30fca2f645dc8bd50e6e085c6a1c8eb15ce26945178ab106fe181c3b7407b813a026c04b807d00f6150c46e88db0a26216445b49af813a025c3da85430a2619045ec8e050f822ee24d0c09d0136026448b87b512fe2f8446e896310d212e45ea83ff135d1d7e04e809b0cae034c683860d0f6a2a0c54589a513422b9c51b88eb06fe25fc3af8be11bbe2f52559c6bb013a026c04c8ab31a862ed432b80d31a0e18343da8a83134a2c4c4bf8be111ba236c4b18881096a11dc4bc4d438132025c699c11907d2057a683c65701a6399448b4ab38132025c1e383d91a0d266e4cf870717a22f2402f86bb133625844a2809b013201ec03c8061093212d24cdcbed126e1744379809b013201ec03c8061178235744bf8be108d635d44b384b509722ee4419886910b212641fa8bd517ba0d545da87390f8e195c48b8af515ee26944cd8a9b15ce2a145598d330d22350c3068e8f0eda12fc1a482151d11357604d8099078e3572683cbb50232057a030c09b013235fa02fc99f00c2017c38386f0933f01f403c8bed0e2a1c5c36a899f17d225ec5f24bcd952e2abc5214abd95222c2c5744a8f8ca2173c04d809915ea2bdc4d2899b151e2a147588ea11782034c5de83df157a12e255bc97b17d1267e5e480971a0e02644cf815f176a248c5e686530b9e1bcc35d809b013201ec03c88f3120e2f047588a8f134a2a0c75080d31d662ef425b84550931267e6838bcd17921bcc35d809d0132025c03e8b7500be2ccc1fb899f176a0564079801b156e247c481851d0a852ade04e809700fa2dd40308b330fd213f43ee851d0a790a3e1478ea0933f0fdc5de85cf0ca6034c7508a83151226944cf8a8f156e3ac45e0890707de2ee448f8da90c653ade10b83829b5336a43ee8bd89b531ed427f809d012e1fa429e8bd509ba085c6d44e6b89fe14f2683c0f717922f342e786f30d76027404c80971cd62ef46838be50ca218d475b8a8f018a034c4d28bb515062bd40b0860b078e137475e4d0797921aec3798e6b177a03dc5e685cf1d722ed432980d31a0d3ae604c809700be2ccc75c811107e203cc0b04eb98132025c03c8b75025602c420181609cd7026404b807916ea3ae47358be51b3204a41fe81609cd703dc5e685cf013a026404b807916ea)) (q (ReplayFast.packedGroup 6 0x24f472b4d95928a3652446c88b111928564a48a149df71cdc77d4e35802e38d268cc0391a31385e04c8e169a0f0f6468343a792920e9a4c2c02713093e2e3a58f8a9d87251c7614e0d8e7e38327d1c94512d13dd62028f749e3f1f4c78f4dbd8fd636f2793c35d1e4d28fe4858a3e9e57242c7954f1587d23c526d4c7bb1b51390e3aa8e429ba7240c6e94dfd928a37f2085c03702150c9e04983269a6b1d4469a41db8122076a10dc02704350876013821c821300dc084424f8072093a282c03b0a09141e01d850689cf00a427344e580521392023c023008d0126011804881af009406b4d2f925e34ba7b8c2e31ee13d561fb8dac9c930fcc7aa4e33806238ca6b4c03f1c9114764848d688677010c28e40ed805a03b2078c02d01e103be01680ee81e700b407942f981360cea026c03d00990b3e16782f89a57010c6954123807e048a092c03f024904a601f8128824f00fc093426f808209ba134c04104d104ae01f812a81eb00b407a423b805e08ea136c04104d909c6020827084d701041354ced928e33b227ec03109f908e60178238846b00bc11a4237805e08da119c02f04653dce0168f729dfb160c77e4e51806239424c2c7370e821d0c005821d130a2c0c4fd4b2d8caa3ac251fc35b1e550a465e48b4b18ee28fc4768291165a31d422d896912ce1bac6aa4b2d92f631cc57cc4010fe23d1a148ca3f11da0a442458c3f18ee11dc5e48b4b18e225fc4be8c7318ea1004481890508b63ccc57c8969165a3c646368c6718521b54433888b067e31a463785d71b0f1bdc6c0cd871b0225e27cdc04b02bd3d162b286ae9c4f16e429e4d9588b6389a596c92d126e31d4634845b1d2d28fe1488b8d17921234247808b147e3e6c19c8d950fb6170c46d4af988b625147aa8af912ce25a46d68f250b2608ac0354af9928a0d545964a3f8522122c61f8c77171a2f24246848f011611dc6368f9b06723d141e3840107fe128c1f98c7317ee30a44bd833f18ea170c7d18afb147e2be41d5810118ce1c3439787310dd6193c7d289169f4725ec63a8fa317922d2c58c8fa91aaa21643758c6f0e5e24d47374fa98fe62372574cb0b15d2361a7d1c8811122236442c8c6e9e8b3e6c19c8c7717922d2c7a28fa318e625ec63a894508b635544b34fa78e1a1cc27d2cbc916961ed43dc8f9d10f231aa7d1c45903d212e27a2c4011e893e8642c89669f3f16d42d388da9f3b23542d488dc9f3731dc5e48b4b18e225fc4be8c7318ea10044a2845b1e66248c4b48f190e4a0bb425c4f33928a3dda6f1c5650ea222ac4134d378096150a661c5650b6d28ee02282a094630f2c685429194760ce46388cc3146231cc4818de30521330e51d83390522330c7ce8c7294772f245a58f331a6e23b44818c7718e625fc4bd8a3b18e134de14887b51b7a31cc7998b8d179231dc4bf897b1a6e31c2799c2910f6a2f245a58f9b1f3a31cc66185cb1e66237425a845910f13e7614887b515c93e6e63682910f6a31ac3dc8c7315cb10047a34ad595ca2b527ccc5130cc214ea7cbc04b02c13e5611e84ff0f5d2d364848b4c9f2723b46de4d6b921235aa519cafb14653e4648489009f1f1bdc6344ad196162b427c6c19b09653e2e43088270b061e027c4c1cf08713e1e2eb8c669f0b17243974f8390b621740354f81857610da4ddc9bb00ed3dfe2ac88269efb0b9c1634f7b86160c241d44f79819e113c1be49b780ba2aac4db4f658dee3d362eb86329e9723542c688da9e7f31c44be8c769a6f31d422d84b50b963cdc0f18e311a6d28ee63a845b1e7e259a148c291080231cc63b8bc9169628ec63883390fe625ec63a8f531e7f116c6aa8f3583d212d2536c73718d528ee148840118e628c64bf8c769313262400543a7874e10da4efcaf314d90a461488c3f1e962f245a58f3511da3cfc5fb81011ef231cc32a83d3122e2bdc57a8aff16162c545578a311476277c7a68339066631c44c08c7508b63c644b44a6b960a29aa7a6c291187e12c425b844108aa07646148f65067e0dec7a683ac9ef31fd47a3c67912513cfe5a5804b1e7e3d1a7bbc45b12cd3dd63fa86ce9e6b292c79a4f4d84163d3279fc67b03d6058479f84b29ee702cc0ce80f29ee307e411c4f6f8096055a7b6c20103fe10da7b5c8f511fa1d2c3a782c7086d3da60808bf69ecf082c11e829a9ecb01140258bf702020f4c0a34f3f81623cfa7b1c2e3086d3d8612587430f313d7e47b88ed0c8d263e20d86470bda0612446c88d111e01dc4c784889ebb0b0c21b4f5b91e219127acc58d0a793d5e27687809eab08bc6d64f4b9e963cd27a9c5cb11b93d4637986429e9f142c3214f4d847a0a627a5cd7718cd0a461f38291120e3cd679a8c729e67172c0f48f329e93078c0bf81d69e8f012c0f5867b02bd3cf60258e0485230f9c79e8c73052231c47a2c7f112413d0e3f5892085230f9c79e8c7312420f9c1ad83bd18ee0a44258845b1e8325f463a4f3f88aa11640794f3d87ce3cd679a8c769e77158c26d4f398bae31a279bc5cb11b53cd64bf897b18e231d419c845b09613cce43c88dc9e6313dc3c04f2f847a03dc1dd4a15887e10dc0cf8cfa90f321b450a487790ee01a443c4a71960629c2796c94710513cae12f83bc9e530d1c23e841e9e4f09941e24f2580ce019443d4f238bc61b6c4b48e4f1e43) (ReplayFast.packedGroup 6 0x41d46708e1aa11b19fc83b508b8b9e321a844ca8b1d41421e4f58ab10ed94216686876ca107242c08c8da18cd23682840c2650a36419283fc08f01260a2283ec2ff06120a0283dc4c314c9137e2e984df0c15410648690409c37250c70d50798cce01ea83bc7e9123d41d64a186e11c3d41ce5a78b370267100c4828132a0e319fc03d506f8ba61d144fa506d8eb20ae4796506b8b9e18d2834c5cf13e9419e1a0844501aa0df20e4c1c90969419600b80130081418e40585791025417e3a4885720bd41863a4905f8f9e1e0a82ec2170ee541662378dd71a46164435b90590c453c864a1896912ca3c84359505b99c2259a82bc5ad1df93c8e4a186db12d2259417985e31dea3c8c82b81a900d6348c35b905981663f0282bc5e30db64156339861ea0a722843d4505187ae40c61a09030a09f0dfc300c8e50c021dba826c5d30baa33ba825c11902b541262ef898c90a7214c02e8ada83eb0ab40fa4cc9921a33226d5c65d1b552f5e5eb8b9b19e9411e10b8ddf9c3a22ec3b78ddf06fd41160628620a087178432f90418232191a81fc90d1d9540f63a2903b8bba299281cc2450482336281bc7850f020bc4119503590d2234a819c119077d40c6221821306f540be5278a9f1cae1072816c60f06fe13741058e2ca0571f8c3c1502988fa3422813c4031251409623e83aaa0471d243e889030f514086240847f19e9407e47e83bea03b2d9c5f29013195d406e39c8a6480f7240c03d5019920e19dc1f88922a02f05ac674500b8cee402a80acb6f17da32cc809c941200a1bbc3768ce11c71401e5318693200e1a425e8cbd1002e004c00a8a9ca023139c0058a6ea01f29141d4500d86822992805c4031245402652a8d2d1cae202a803c6330c6a401c0db8a6502da0d0c4c689e6a00f1cdc39e8ffea00b25044b2896908de3382801c35d04d5400669184db0b22163c4b24fff80761664283800b14ed3ff6271860a9ff71cdc5324ff98c1a2a1c54f4ff78bae18d27facff507a20f5c6124ff598160f346064ff3927224dc62b4ff1868e0ea27f7c2b510593fb62d385b10a853fae7e584d70c913fa61618a149fcf03ac23483949fcb040431c4fe39fc630341ed8bf29fc70f4c1e88bee9fc3312441e8c449fbf32843e38c229fbb21e40358fdb89f61e1a7ecc31b063e08227ebc2630f653f561618f8310513f4e7c188269fa302242d68fcf90622df41624fcd8fb21ea27e5c043007e19227e4c5ad0ae13f1e2d8833a93631cfc4d84fbf9f7e3f16659883d19413f0e44188089f83073c0c14fbf99663ee46504fbd9d023eee41e876a9f731ce43b54f0f9e1e32b441e8c9a9e2300bc7884e919942308c6558e9118a13ede3ac835712013ed6499892d18c93ece2f2875712013ec60e981249f5f13d429e4fad89d614f27d5c7530f513dc63e287c919393c9e1ca839b06ae08d2787c837108e326277fcc451722309271acbfb0202310a711c621035618726fec3590bce24026f6c11f077d2ec617c82ed175b0b844144ba9899e13bc5ca4ba580ce060a5d0c02f005a0e6a5cec04300821eca5ccca650f3a18c631883ac972b209c5be887e96f307e45bc4b91842e352a5c6c397072a0bbc11a4b898fba24925c2c56709b52e0633987e912492df641382e710612de6171823296eb08546a24b738f763bfa5b5c7531c692cae4a18e22964f1edc6f6401f96c6007a581cb4f16052bee5a58afa95e72d0c5794af196d62bc2577cb6715dd2bb65b78aec95d72d7c5754ae7967e2b9a56ecb3715b92b2e5ad8aca955f2d5c5574aab96762aaa551cb4715452a765a98a9c962b242c7934b0b891637f2045cb3301152a6e5998a9a952f2cc454b403d805600f2019cb29006529860108a60960b00bc7b8404d80560132023c08f008d01260478048808f00d40234049806a0122045cb2b0115005e00b808a802b005404540138026022a00fcba5003d2c0e5c8801e95f72e3400f4af3970a007a578cbad003d2bbe5d4801e95db2ec400f4aeb9742007a573cb81003d2b765bc801e95972e7400f4aaf9732007a555cb7d003d2a8e5c4801e953b2e5400f4a9b96ea007a54bcb73003d0206040801e80ff01fc00f40438086007a020c041003d00f601e801e806700cc00f4a61964e007a041c083003d00fe01f801e80bb298402e400b94c2002a4d6ca61135901de5558076932b2aac4ca4a7f955629fa4dacadd1369265e56e899693232b744c8498d95e6263253dcaf3159527fe57989fe93a72bcc4e949ab95e626aa1a8cb0506a1299e5828a7a94332c1450c49fd960a27f250bcb03142d27d657d89f494cb2c2c78744cb9616132a0facb0b03e902be58580ae94c72c2c54e4a4d961629324f5cb1513d5270e58a89c293732c544dc4a55962a2a6a4e3ca63138d28b65318a5493c3298c4f049c9955e27224e0caaf138128865578aa293f32abc54b48eb95e223aa4fbcaef11d527d657588ea93d72b9c47549cb95da23aa265ca650995272653384ca86a328b41a8430d94420c320fac9f703e9271e4fc81f4938727d40fa419993d60662057c9c9015d27064e580ae9373271c0574077938601da4dac9c100ed01764dc805c936726cc02e4997936a0172005c997001526564ca800a93232644005498d931a002a7d2c59300d534f63ac89491a792b3e4978ace9caf)))) (q (q (q (ReplayFast.packedGroup 6 0x34235845b06c93c1647f865d1e0947ae5998011001e003408083ab148627e4758906b0bae2bec7918a9ca3d311c44b4896f11f20bc41c94fa591e623b41ca839312ce25a407282f11f4944f632c913c937f08644df51e790c6218403551e5848e1d041d681051319478e0748394a3c3019c032887ca3bf18dc76c879ca3bb1fbc2a244d589aa169419d51db8a02140c66c51d988e211cc0354b4192ce25943c181ad1681475e52288eaa2333c8c36d896912ca118c232859100d53dee2e786532231246e7bd8ca1123613744838c51067e240c6558905190e0f1c27c8c770b9e100c2008c091846040432980d3048e0eb4549860ea3ab215c46951d38b9e194c0698a8b0c1d3dee48d84dd120e240c4828c87078e10047bd51d18b96150a8e7c4cd067547362e58732a25f175c4fa4f7b99561cdc3ae8c51067e2fac5d78c23048e085c3dd90c915622aec6a38ce513463a443cc83ad050a140c7bd8107020244ba48dc4031235472e55f8798a393068421e51c78ca639b28e0c3ab1a0b341451e491b91e2246c60491c1120a321c4838c5102020cfc4818cab078e471c5178ce5075a091c2008c22a38f241c628833f123223bc1e3837f04161e1465091c58802085c61151c388720b9421f51c1818a034c3108c76911b0cfc3db87371b52091c5588d4719ca1e641d683a9037a22328dfc30103e20aba8decebd087a0c647be51bb845e1e0a8dcce1d15c1354639c914b1aa146de55a8a330eda46d6473837aa2b71b944b2896905e6456c035858d09521cca8adc1a50352456a8d9c57509c93dde47c8f76a363452c3b54ce78422339a829c75120a546be39e834314c946b61f283bca357111c35f91a986fa370c30651a787ea36b28d2c1cb02450c1e1d583070759468e063834506f946863f6804b0a8133c639f8cf0a33f1dec3be85949f9f23e447e8fcea33b13d4884518b90d2375c4b7918b11b9466e00a8017007d46660f58160a32f06b423a519591421eaa8c9c02d006218926dac5c31b69464633783a2a31f0dfc6d890c8a31b13ec764518b866e3c62885c4dd2215462637b8c7a84a327ac12851878b921cca8c2cdd7005600b45a18b37230707ac1f48160a3030cdc25a517f8ba21a4a8bec0b101d945ee19b88d8a2771c1c89d51798dca1b4464951779a3e0df28bac65120d545ce0f682d1056145c63e18c16a2df034c0a2516d93c22a628b5c1f1050145a625991678622459617582f8a197432c835504b83d6412a084c5cf019a181408451638d921b1c810504b87d2412a8b0c60f22bf372c4fb515d83d61cb28adc6e50c4a187c39988f10a62247a8acc5e30da2187a8abc19303b54556558840b1a5a34ea4e2c7c51aa11c0e4e28702a2a71bac4b44d51842e3542774c9411da6217c7748964a2a319e402f87e9123e23bc4768f111c7a1bac70f514f8cde248a89bd0050dd644da8a6c70f0e1a41928a5cd0d1395452601a8039172e451e10b82848c5f21cc3175145a0fe085c5e951439da632345af8e20a24f2ad43b64ed3a24e1d2c42f802f00621e1a02fc05f1da54506016803116961b94312405f8132027402f8732a27f1b9489ec5e10c3d34ce0f586651a6544ee36a85e91e4144e639c89eaa26f401482d846d1e3144d62e88341019a05ac4e04b539c7600345a986d50bd244ac6b8913383c6060a82dc94120b5448e3729122a26300ec01b8636a25f26ec896c9a7008d38864a18e2085f70a2414282fb064d44ae36a87070e5944a634b869102d6059c35e8ce8a1530d0422290a89093138c424905ca24f25041bc846f1c79449641a876aa24725a4890c8f70c3d43763a490dca23f078c25a511d8d7a182a88dc6610dca1784859511981a6183a66dc66119b5445e3cb88e50c6543961ae90e485ff0bfc18482868213042431a5115848e3fc2889c74304821e62888c9ab1365443e2e8860aa21b1d144c6510b818a188a884c5e1220f196c30e42fd85fa0a1a4efc9df09c943664a090d89d9b173c76651058b061ada881c7e90f0539761ea8e5ca203176431950ff9206241c6234b898b9e18ca283c67f1711131e2638506a1fb29942e68ddea1f73f0435b50f98ce642ca87bc5ab0ad543a687486aea1eb215c3c04e65921a3992879c7cf0e9221a43c150f1995e1ce464e50ef86ba43b63ac8900a1d71a4c2bb8696a1d3073c35b50e784ce1eca872c2610779438e0ce80b301d943860ce8622a1bf310c8148c8aa1bb1f4c6b550db888a0df286cc85f12d9435e106837e9cf30d042228e78a1ab120423f8cd6a1a7213c5ba5025868e40925decbbd0026005c00a8ae6a1a313e471650cf87d2433608c890d077d432e0db80a902dd432639b87bb0edd1b2e3658997154d431e00a8aaaa18b005457750bb8cbe42ea861c0a10bb618d2860c7e31b4542fe19b88dca17b224465350bb921a04641df8d9707760d741af861d099a010285cc0250046000c0a250b789f21e22821c90d208542d608c815ca16713e430e50b19de640c4857c20d19d142b62ed80a90c6942ae279861ca15303541c050a78baa033430650a593ca428e56189caa143167c319505992861b6c4b289690bc64164790509f9866221461a509d928625a44b388751a01426e3ec8d6aa133299c66b50978ba617544c4509589ba1e12849c74b0f0542460ff82c4a11f) (ReplayFast.packedGroup 6 0xb4015800d03d6466425981570cca123c0954b2d96862d1c8e08b5316593c465228b01122d3bd6018802d00560044007800d0c9e19440ac8f1116052cb65968b3716de0044007800d15de2bc49148ae7079a2d3c0f58939068e00b40158ef5147a2914580901b160619940ac922f006200ac788c5cb1e2214f280dc031005e19442e7891714ca25fc3da873516c61e145ab87c716760ffc9074ef5801e0034008922915ce0f3423e8347075603dc90d4b4f801a00440078afb0ce24502596c011001e00345778af116de11f41a383d320362bec8a086e50cb23bd45a785cd0bc6040454e83ab0dee290c4fc8b2ca0372dbc006800f00222bc457783d324522b9c49c847d068e00c4017865701a6406c1d4922323d62d5c43490610f122b2c3f39202a4470044007800d24462bba917c97f003d406e008800f001a28f46dd88bb06fa11044bf8b63243e3a644b4896f153a250443485d116be406c5ab51eb805600bc11e91eb06fe22ec57b89170f6a1f1c91751eb847a00ac017821716760ce43f9829c96a70034007801123822bc45b78b43001e0034008922915ce2d1c49c847d068e48e49128b5323e6198c33e91eb169e2b7454e810101a63a641d584411a0947ce007800d002248a45739239247e2b747748a65147a0eac1d480f7020208f45818905124610045558d4d048e2b2a774c00f001a00449208aeb1dd22d5c39b91f2a4831ce439f8b57082e2d6a8f5cb4708fa0d1c008800f001a193c331867d169e2b7437b91eaa47f100c8cc4b53a44a0044007800d0b9e17445818a9d0cc61c1c5a952258022003c0068afb0cde45028e0cb471686470459f923d244a2d9a91ec97b16dd47065b78011001e00348e0923b92f62bba8e0d239088e2dbc23e83470022003c006923b0cc619bc33e8b4f16962b7408080d3238148ee5b7847d0022003c006923b24220044007800d0802100c56e87ef0022003c0068aab24720d9c1a380311b5e247c5a788ef020240dc1d58b57147a22ec5c8523b92521fbc5b78011001e00349085199805a00ac8cc5239805a00ac1e383cb079a2cdc5b392378cfa466291ac4bf0a9d48ce52283aca45b17449165231932e296c228522f96760ce414e4d518f8a3542916c0d323554896031802d005e4892915c9eb15e948a6031802d005e489e2358398a44b0fdc1cb43f188aa10da031c011001e00341f88aef00c6488e7bb801ea443220c39f8ac0a43f0044007800d0d761b5454e921d8ba2183290dc02d005607ac33d8158a433194475051ed832e0654750518584b612441dd4f7792fe2dba1c2c2c11051018e5b78011001e00341f88aef1b1223fc1c28ef516963ddc008800f001a0fc4577806311f20cf4717896512d22b9c419886910b247b45ab8b5f07ce2aac599c7c724310e167bb8011001e00341f88aef230a018c1e3833d006200ac01786bb12f62bc437286d516962a742e88b3316be0e144348b570e7227ac57a89170f6a1ee43e385cb0a7e2d6c59d8339053a1e9c79b43858022003c00683f115de23e447e8031005e1e1c1c24b3380c60044007800d07e22bbc47c8b3310b23b4c1c2c96716ae0e148f68ae707d20f9c56e8aab0f8e341a7bbc011001e003449a892d12722bac5788aa310b23dda8c2c011001e00341f88aef11fe00c4016802b0c9e18845a586570ca22cdc58185cb0a7a07ac0ac8f118c821cc25d0c8a12135018e008800f001a0fc45778b6f1b12003c008800d00c62bec018802d11fe1b94311406396de3c44008800f001a0fc45778ba115ce23e419e88fd166600c4031802f12f62bc49098aab07ae486c3c3896712ca2d5c22091ed0d761b5410b837b073a2a7445d85d115ee341c48b864f2309486e008800f001a0fc4577833d106621645af8935243221a45ab521987ae085c39c876d15622aec68689eb14722bf41bf85fb122d484e3f9920f805600bc9074f118022003c00683f115de23f4015802f0f6a3c445ab87c72425485e2e58544a42b07540e7843a97432e845b752139676483e19c82a297430044007800d07e22bbc5d0846b1b1325ec57843f19b122cfc1f888f313c5480639d873d19dd41ce10b918e9e0b27840a44d8991e63c146c483f09e0b0034007801124022bc41f888f911e6199c3f487f50fba248c5ab8aab1596085c7828abb1b5220cc4b383eb23d93c161e383f11e0a2d2c313833d14720dfc0699072a4030044007800d241e1fbc90050b5805a00ac85a521192fa007a907c3f111e636221f8c8f307e22d8c906c7ef23fd482e8b68144a3ff19e448f43f1801a004400783f123fe2bc2904c8f31245481e33c8e1887e323cc1f88df4a3e701ec5ad4ea58b9e194c0698ea51d610fc61f588f923e62d3c4798011001e003435d86e50daa2d2c54e920b241a2d5c33c891f00f61fbc3fa8acb003e2aac1f8865308062cda852cfc70a790fc639b85cf0022003c0069209214a0d6c1f88b4715ba24fc90350a58e6e0cf45a1824716de24dc852520d91fa00c401787e90f09482e4798df4a4131bdc5b752078b9e0cf4008800f001a29944fb8a911b963ac47368af306a62cfa902c2171de1480e1238aaaa403007c8ffc97d16dd47f63ce80ff207147ee3fa8924a3f3429c10c821123ef03548fac4e309c233a28f9d1ed12d147c633f83a2a3df16b435b51ed801e)) (q (ReplayFast.packedGroup 6 0x172c29f84f715da25ec8c58af0805b003433c8aef008600f4031802d155e1a1c2e284f70a7d1a1e010801f0b961d943438af08ecb0034010801f1536462a343c97b15d9022e2e5802e805b018c33d8add0cda2bec069867915de0f643308b030b9e00cc54b8a610c9e022c3438af715ea36ec45d860f1cda00ac1bf837d09c613840cb82190eca265c4d98a65154e26344a9802c8d0f00343ae80630cf22bbc33d8add07b219b4021803d0c9e245c3e1801f0b9614fc27e859108a70ce446e408b84e60f6419f834115e62a8c0458af7122e1ee456581b387ce122c51f408b801a0d0c1a280d307b2173c021803d006629846dd860f1cda1374270853f19de172c4d389ed003e01243e1891715fe384c0a48145032606cc0ed40638cf22bbc3f9802f8042007a016c6cd01f61a1c4dc402b84220d0c1bf402192fe2bb2008c3e70775003e0808142801b0034007801108a6018c5778f7716c6295c007800d002246645b7806315de48a45738f7716c6172c0178b5700562b2c3dc8737005a189c59b8aab07ae245c57e8af5158609e4010924b09fe3f1c3cb872912e21b9436a86331696174454e4021801e0034008919900c62bbc9148ae7005e2d5c0158acb0f722cdc1eb891715ee38746d48217219215f445d8dbb005a2cc4010866d0cf62d2c56e80d309c20dfc1c18b2923da0b7c739406388a600c633c83a28057114c0158b670fba368a015c453121600b45b79199166e00bc5ab8063006200ac008800f001a3ddc5b185cb0fb248a429f854515ce1444336867b16962b742e783d901a6487c45488a10f4e022c5af84930e7224d41e291c103960d045858aa2a43f003c0068011233248a4573802b00623ddc5b185cb0a8a19ec56e83d9005e2d5c59b8f3711a60ce4419885915562d7c3e382170e723a7c48b52138cf201ea8ccc00d001e0044578845316de25ec4be8b6716c6464e1f58b538cf22cfa016c00d0022003c581800f001a0044229802d003e3ddc5b38b3b8cc60e8a016c453005a2cec52bc3e7242500b6008800d001e295c5778b6f0cc20044006800f0056114c6998add07b600bc5ab87c7166e00b44bd8af1122e48a489f8af715ce2d2c70e8dbb1176085c069837f0706239c47483410eda0b7c5a950b58fe224a259bc4530022003c006864f23262cdc8cc8b0307d242d28ccc011001e003490f8aef0ca2466457d521fa3262cdc327923ea327193c22991931696195c1d18b66a327114c8c9919116cd464e006800f0022464c90f519988a60044007800d23222bbc32a8b3707d246628c9c64f0dca464a1c2c9490ea222b41c2525383960492928c8c70e5d493e10c8382a49b03fc37c906aa49700bc018802b0a7a15042e587f6a4930d045b95247889e033c1c1524583c612da921c311096d46663389198a483175c9204b29965200841a2834319dd490637b8634a47b170c469523981ee11dc1df52259302007a911c6af0b6a209a5a3c3e902323642017c011001e00345a38aef005e487e91e8af0805f0044007800d168e2bbc018802f1eee2d8c43487e50f11486e18e826aa42f07ac257520f8c7e3ec2901c1e30e5547ce1a585d514c939c60ec8e70a397138430551778d761ca2891c92f15d142be3298eb0a01f174435f860c9f430b0421f49d1936627fc10e410b93a2042a774c8eb048e403a74bc01f12fe2bba5a7c213215d2d0e8bb8916965b0c6c21f4a8b81a6194c5458e6c94af1fbc74b44539686018c008800f001a00bc5b78b2d08a62d9c7aa8ae7067e295c578894508b625a435d92251d322d3c54e8add126e174477a8b030cc63ba48f989f508ee2a7c21c816312ea45fa77ac5d10ca639b437b8eae9ca7394c1bf4a57801e0034008845316ce2dbc52b8afb006200b4337862111e2247c008800f001a36263f7921094af114c5b38a57168e2d5a5adc24723952d1e018802f0fd219e43c288ef123d295e2298b6716de295c5a38b36969f19f491f4b4788060044007800d0cfe484459fc7ef1251295e5a1800f001a00440178b2d08a62d9c7aa8ae716de295c5ad87dd006200ac4be8b630cf2485a52bc97d16c6295c59d84010fe2483a52bc73701a60f2c19f8217048e1eec1bf8a35145e2b0c672879912e60ea2229cb6f0022003c0068453167e48a46c44453965a2d0c5b78011001e00345a384531b11130e44b89ba88a70044007800d1556114c5ab845b128a0044007800d12ce21a49174453879a0cfc2048011001e00343e3821712f62bc44a2845b0986295c4bf8b63169e245c57b8e1d11760dfc1bd819508a60b7c4df8fa115d5130e1e6833f001a003c0088af10f8e25fc5b18b4f122e2bdc90184c2969f00b432791231696195c59b81eb1de9130e10b8b290042387445d905d0eda0dfc261873d19de031c0668b4f166d480e006800f00222bc44198966a3d7028c0b64b4796de25ec5a35139890a03f41d54e97806200ac2e586610a892d1e5a1833f165a2dbc008800f001a2bc44a2845b168e2b744bf8b6322823a5c5a580d30cae0044007800d153a24dc89c51c193ee23ac5328dcb14722bdc307837f0ece245a89ccb4b001a00440078a9d0ba225a44b3921f10b221a45418b5f22722d5a8a0c6e512d1406e2f1862296a7034c32b8b310042341c30781970af6296e229899714b52d1e1ff8b2d08b6) (ReplayFast.packedGroup 6 0x9a46e087db10fd1dce01480270ee544de59a8bb3136d446648587ab0f5214341328042a22b017456d8850a203038c0758184a177178c8f78e4e95bb2ed400a801700262b7226ac54509aa150284ec0b701e1423e0d480eca103220c619507da0ca0ea41d5824702022ffa832cc7d222a315282dc93f14c941661cb80b71ac9404e25e9100801b003488c5005801a47627f5c00d22993fa6006919a8c5f00343174fdd801a479a7eac00d20b53f4e00690129f97003489d4b41801a2d027d2c00d22b53c860068f209f27003484e4f83801a42ea7bbc00d211d386e0068e1a9e3700348404f19801a419278bc00d20b13a5e0068fdc9d2700348024e71801a3f52726c00d1fd1020600680809c7b00347e9407f801a01fa01fc00d007d020e0068082808300340204e39801a3f2a021c00d00852e760068b9c9c6f00347f54e17801a385a710c00d1e3521e600688789baf003478c4a15801a28526cec00d1c4136560068f829acb003478b4d5b801a39326aac00d1c6d34fe0068d549a0300346b24cff801a38f267dc00d1bad2cae0068b2a99cf00346804ce1801a34fa035c00d00d52dbe0068cfa96cf00346704b63801a33fa5afc44107012a9e0d681a1087522361e4888c953747e4750402f8cda003401786e5154e23e454d8b631aaa33845af896896c723fc3728b630c3d00be37288ff005e43e45774b6391f206a44b4402f954e21a40174b5f85e623fc43d8f2509ea18743118675070e03b2553caa70dda2a6c00688f91c712a9e47c8964814302846774a3f8b0615a20c4c19f030500b617182c4804300b400f818907ee00845774189801a0624016846b01022a6c5538b5f11f2259c51f82ed0b260be4035887b035608bc1cd4b5f801a2a6c1c982e91e312a9e0068189005a11ac040896923d223e417c839315da0a547c98e9683130034235807f008200fc0408189154e25a447c88ed1b3a2d2a553c00d16be11ac020803f15362a9c5b3835307820e547d28b6296cf00342358aa709722a6c5af905b031200b403f80811696259c317859310f60bc41cd81eb16c71b940774aa7801a11ac0c4807f01020fdc1ef8aef16962a9a5afc00d031211ac03f808116ae12e41fb83df15de2d2c7178aa7954e259a5abc46b0946069c0d18969166323e41ca418988d612c41fb8aef005e00b6006846b00fe020454d8b2b1662062454e83f707ea0f7c5778add16be0194438905b030a25bc5ab8aeb1ab61aec25a82cb05ea1c9c372820b0462237457d8aaf0f6a174432b802d0e723bc25afc00d16620f7c1f9818908d601fc0408a9b16be25bc4b48d5510d223e44a2823509320e640d184b496bf003454d8f1896af259c5a5c945093106260068b3107ee2bbc54d8b2b08d601fc2508337095a06244a28d5b1c5e2cde0d081848313003403f8043007a2a6c0c48b371aaa21a443788cd119e2a9c0d780eb09fa14fa553caa715d92cde0068a9b16952cc60068a9b08d601fc020803f01022cc419c8337166e2d2e78c896e966f00346aa8869046a3c9c1c981ab1d252cc6006846b1b2a12c425c8b311c2e355447c81a307292cc64b388f911da0f0424c4aa7801a2a6c3758d55245d29861ca839907f608d251fca9b0ae1277648487b28ae3003489b42d989c61384673402d801a010c01e84dd0b9614f429f802d0fe62aaa016caaf005a2b9c3308b030cda2bec2e7867915de19ec56e8a9714c2193c1ed87c7122e2bdc57e8af515fe38746dd8ac304f20b6426e85351c6613f42c8860f1d5215cc06480d113ba1cec3b5876f05ba39cc53c857115e22726235896e8ae3003439d85cf0082010c42386bf107a007c575855315961d4445087ac85b300343308b030cf22bbc327867b15ba0f6c3368afb155e1f1c48b8af504f22bf45618af71b76387457f802d15ce173c021803d152e298416c860f1d5203240688a3f13ba1cec3b5876f05ba39cc4cb8a79154e15c442386bf107a007c5948acb0aa735ec2808553139115c600688330d76020c54d8af10d9a1a044b2896f128247642b885c50b2928fe0068a9b0ae61b1c35e8af1153a476474c49dd80662a5c530808b0ede1dcc864873d159626344ee89b285b300343308b030cf22bbc327867b15ba0f6c3368afb155e1f1c48b8aff1c262bd413c8afd158637a457b8dbb1c3a173c021803d153600cc54b8a6109c6138451f8ea112a61aec010801f0b962ca43b28acb0e6e35ec07d82d903161b043648a9d15e2250c6aa896485b31cdc045806313720b6251fc00d07b61f1c48b8af504f22bf45618de915ee3874021803d147e2b2c594802e947f298454b803309c6138406480d10116173c39b8d7b00c626e451f4b298b961f6429f4a578c6e167431a49dd9066212c420801f15d6172c3ec89dc80c735145ba8062947f034406484e109c6173c0198a9714c21da416c80ff0c6a1c0457642d9a072335c14082d919e526e6122907d0f31254e07f8635036a050a3b2c6351ce2050a045c21500c7083c674402d8cc22c0c3368afb0cf22bbc33d8add0c9e00b4555800d01a60f642e78043007a00cc54b8a6100c6341c48b8af71c3a36ec45d860f09ba15ec045853f0d0e2abc3f2802e8d0f173c3078217005613841bf838311ce0d148f6876d131a0b7c4d94063801a010c01e8a9b0f6a1f243e3801f155e))) (q (q (ReplayFast.packedGroup 6 0x15aa96dcc5f18b2303c62d8bc3187a2e1c44652d998b2085c6074eff9dfe303296bc0b903053fa602f80131fd14b5639b92d4a10330d48408c30a5ab1e5c3dd87b718394b4e08b8646a5a324ec967d0a31d654b3620184b2a5970cfc2e7810101a6194c1e58d0b147a290c6dd8e1313f2183435d87649a0b341468552c980be005400b801315e14b1e19d92c58a82150c2c484fca587074469552c180960a8a95fc04b054149a618f8f18a44304843234f1980be3c62894c93f22512236423888ca3571efc9104fbd8ba246aa2aac7570aa93a9619f8ea49c6f1fe47de49bf908226fa6f6c8ef1c6d22c61af8dec8f63017c0ce806a8f5b1ec43d648af915e022445850078bae401a894c5d12251042606981088117009c04542d9804e0b628edc03b23b546ae1a091aaa07300e481c45558aaa49a2916c34124593a961e58ea4965f13445974bd796b22f5a930c73924c14936329924ca31b21ac8c648498f8a21227c1c5e11f052dd63dd8b749fff13147ff503d927640f27e8c5b51fa13a1e39f8e869c6f23ec71b4b6b92122daa869c7bb21a5456e454915a9b4324246d045079206141a7ebc7551fad37b64868dec9e5324e4794525d8eb249726f1c9471bc546161f39184a27f196489f51b3897e46ca848c317212100b60fc802ca34b02e48d252bd89ba14ea95dc05f002a004c00b8aca9b6f36dc95c52538172494a95cc05f0026005c00a8b9c937b017c4de4f19802a3c6295bc9e115194ad622d8fa2a5671fa46d152b1841613743c452af95ee22ec77952ad868e0eb2955c47d1fe14aa61f28920a54f00641148d64a54b0d4c486811907c60f02951c90d02320fa43cd52a1803203b209ac90502694a7e1a98d652516006490d529d8cd2151294dc0d307960df294cc0e907f20e5a94bc22f07e60e4a16dc2db05ae0a0294ac6311d6148ce9198ac6a5271f444818924a5230f2410b905d1b623bca946c1f9046946b61618828a143095c1de5003803203ca772c3f90cea03a47cb4ee3803207dc6b24ec7803a13f274ac33f075928c619f8a309cdb402c70c80ec9cc7006c0764bed874604cc091407b8ce601ea5f4c12524352f968ee91cf0a852f8611a839297b31cdc3cc4bd586a646b25d4c5e917512f261058392978b07dc11a4415882a335a5dcc2a3054207dc11c4bb590b225925d4c90d1dc92dc61848cd6965f13cc5d44aad837a18d24d0c9491d791e6e1df90030775017e02f8be92522398a382c7d1124105562f78900813b26645568704813703fc380863481330f9c79540978b424282046c5f10302252c359407d84520e6203cc4dd0f0101862b386ae80bf017c9488be51d8e017c03c80611d2901e69488be517da26849464061813a0264030872f00fa01e43138715128625a43cd929117ca2f5404e809900c21cbc03e80790c4e1c544a18969251a017c04b808d0cda2f2204bc4410c9e28bc57a89170f862f8422d8859178a0554779408d8b9e4a445f2809d0132018439786f300be193c04d809704f2023448b87b50f721f1c5ec8bb90cf6391c7718bb4811b173c04e809900c21cbc379805f0c9e09e431a807d00f2189c38a894312d2110457f8e1315ee22ec6dd85cf0c9e2dc40468b2f0cf62ed407d80d31cda183c1c1802b09c20b6410b8989032626a40248148998f1f5466352918cf2017a947c3d523a54a3603089651286027404c80610e5e017c03c807d0cc21c52945c3970162359226bc4d706754a260c0843ca50f20f43b6528589a213f2941c1810d6d4a061e48b72a4ff3874548527d86820f545b9527b868e49e65328a3d1a1549de5488eb0a4eb3db413450d78686435a939c16102be02c409547b191de1ec2938c90b120149be074861ea4db1dbc473837ea4d7150c8e78544a4d3218427888270b66136a6dcc48b07be0194933819d0346337c21a84af12920c3c6dc8392a4cf0f7c1ca526586722352931c46f16cd498641a88088c6323a4318521b8782486c1df525f803603ba92ec949058620ba92ac397072606a492a525b86aa0e4c92cc45d08be01aa92bc3570e9e0e5c1c987830f0a06a42c8925585e601aa925c36106c62bca91fc8ed11e610e421f81ad05ca01aa8fecd4704f2445c3198639113623942ec85db23f9445e6a38279222d48a61fd83fd0099487e22c8179035d47e6026853ea3df0c8424c8087116547a62f0865d0c39479e2c981ad00d541262ee9048a3b31abc358894b0386066c0c14bc18b961f645e089090a2619847cc91e723d247648f784fd1ca216448fc921f22761c3c39581c50c95487e453870d0b6d47e645487b10622235a8f7cbc10fb2144c33085cb1f3247648f489090bc2147476281d30e1a44ec7218af30162187a8f4d1e717821f6428986610b963e648ec858f1c661b9c28e8ec500d6074c386913b065638c28f3cbc10fb2144c33085cb1f3247642a189090e9243745a687af115244ec387864b022e0474026825900794766484801d0bd613447d586430f5e22a47f551b5a36a25143758dd71a7e118c4b351b5928a25a44b284651a7d466e4a08b6708e625a28cccab5146646d43b7518b8b9619b4394515b8fb6453612e87aaa01324ec804513b97820054009801715e5278e48289e295af28b456b4fcf86b21d444798357173a0d4c1aa8fcf0b0e133c26987a90f66) (ReplayFast.packedGroup 6 0x4fde3eb8ea2a52b2a4451e9294a177178c85d8efd0d6d4fd64c08d9d197d4fce45188a51fd14fc6754860b0ba231e29f7c06b272a40ca9f6c22125e94fae2c793949bb3172c6ec53e98cda4f729f3c34f13d54f96480835706b2010a9f1c8fd072d4f3e3a48259279d197e9b7865f24dd4f86115839aa6c703a49b153df8e921f543d5501782ce405a9bcc74926f14f763a487d3265d4f6e08c93d987d20eea9ebc65b263537463f08dd0a7ab0cb414c5095a12a183a9e9c51900854f0e9df93c2a7a349a43d74cc78e92331a9e7c7d50f5d367e0908d9e8f6714643d953cd87ce3d6a9e5c48b08714f2667d896ea78f4b0c04c53c5930232e29e1c1d50b6a0c849e0c013002e2bb29dfc5b503aa0c8400a53bd892626f41a983df09223fa41e053bb915a22ac7f453b9914e22a47f44b03802e004c00a8b02a76f269c02453b583560bc42c9806aa76706ac07753b1809a150a9d7c06b09f618729d6c7550ea600fa6b2cd6501de019411a47938f260a029d5c7ab04ce36da9d4c2e905f14e9e338933d0c3d467e1cb8395171a467c9ca53a58a1e192a9d1c23507354c9e3859326a7431ee49cfc3cd122d4e762e78ef6a7370c4417c53998b2625749cc84b5034e01ac173843b086e070c1b186d503094e662c9895d05da01ac0d08aa708720c3c1b082f910b20b1a103c82d104e081c16244c39132130a229c7db08a540ce07283949eb7097c48583c08c973d6c3254b518cf60d4c48692a5023240cc78a8b5113794e5e35f8694a72b11a4233806aa727039c03553918d661abc0bc855f00d54e3e47b88fb10622df48484acb8bde17c45654b258cfe2c929bfcd5b26fe259c4b286ed20094e364e2938b9b622e42164c2e505914e2623588f311da0e4c4b38e2f05e2164c43d538784461e129c2c6e71b294e0e1108392a70325a44b2937f90de40129bec04d0a793f6e15f80148c2f185c23884731fb5185e47f88f707324df430b862f12d94dbe2f0936f190d4df647f80eb07314dee22c845700d54de63e98db6a6ef25b49bac46508c601aa9b9c54919e93f6e47d806b0c5e3f6a9b8c48b07794dbe2f088f712f625fc6428d0119014db645188a500254dae9b58c170f82325a9b5c7b90f8e3062931cc9f0f8e308202fc05f24c5479e02f91e6a453017c914523f80be48fa92ac05f24a9496e02f925aa3f3017c8fc519b80be466a8dac05f2369495e02f92568ae3017c2b8400d80be0032802c05f20093fae02f8fea8c5f017c317514380be450a7eec05f1fb93f5602f8fd49fa7017c7e94ed380be3b4a7e5c05f1f952d0602f8b409f4b017c7d24f2180be3c827c9c05f1f253c8e02f8f229eef017c7bb4e1b80be386a78dc05f1e353c5e02f8f169d2f017c74b4e9380be3a4a738c05f1ce1393602f8e4c9c7b017c71e401580be0052009c05f0025005e02f80169c43017c710487980be21e26ebc05f1bad285602f8a149b3b017c6ce4d9580be365277cc05f1df1356e02f8d5a9aab017c6aa4d3f80be34fa680c05f1a0133fe02f8cfe99f7017c67d4b2b80be2caa673c05f19cd338602f8ce0809b017c0264d2b80be34aa035c05f00d52dbe02f8b6e96cf017c5b34b6380be2d8a59bc43d086e073459b53698fb2229c28887aca6cf1cdc3dc876aa6cb017c36e86d900d54d8e2f0865f0c414d8647f85e50bce0e5c110803ea6bf250c64a52878e724a1a9aec2ef04714d6e1f69032a6b3017c802896726af0bc41cc50c580be005c8625355928e209a9a9c5910b26188a9a8c05f045e46ec3c2859124a94d3e47788f1265d4d367598d1b0755496602f9258a6970bcc178839aa69303941fa8f26a68f190c32686690245431e02f8017218d4b0e02f890b07821ebc96187aaa68b068496b4f898162048a712c1d51f110b5e1e482470f761cdc10b876f15622aec6a38ce5134628e45ec879d07520eb44dc828106f60dfc2cf81bd05ae06544dd8e24a68723cc47e87af1f564d0618f8268a67f19b430f533d80be1b8c373806aa6774cec65f893119294cee496893719254ce6417882706360b1299bc827105a1d6418c82c4a66b017c4bd857118714cce02f88691e622d02998c7f512514cbe02f84f921661e043c28e230b260bc403550b5880242d2996c7810f1215143a7804b04654cae2d584d30ad14ca600e8563058d4c9e02f855f00d61b5c0ba86b2a64b240c3ef87aa9ac31f846b05323823e0f12990c2231fb14b5e0e592d6a63f1f4c3d5531d82f210f298dc50f0c854afe3f992bea63317e43b7531787a6309298ac3391f3d4c4e0f58730a623285c73951eb8d2a1a440dd91eaa61f1ce4669530d866e12e2985c34719a548ae1a3922aa613017c46a88d3066e17246eb8cfb12dd4c1e08e807ea60b2a1c754530383a2030a55bc47d068e2ada980c47d068e0ec297fc8a525cd4bf64be8c34a5f7017c39081e91b2a236297cc25b1c8102b6056816ca5ef0a9440552f584b20a7a979c6630c854bc613387aaa5df11f4976ca6525d72c5c4bc4be580be19e44be8c350fde172c59f8403080201345f252e980be19e44be8c350fde2cfc79b840308020cc40268fed17793eee39c8fbaa5cf30d44be8c3aa5cb38746dd876b12aa182a971c05f0fde172c33c8b3f0e52100c200804d23ba150c2668e32a5c3128c39852df984e0d1c61252dd8b0a)) (q (ReplayFast.packedGroup 6 0x4f0400b92c90c3e39b45758aaf120638dc95d8ab111222962a53c709294e4f02a61c89112f1530677e84cf010551b673d86ab28f6178ca3694210cde187ca2e90bb11da248c2989488a97f0d4c1cb54bda5b2309aa54c97f18bd51b6355947b295251b2a5dccb1189e30e46428ca9180e22445188ab312f152e662883cd187552a6355947b09224644a54918b0d5552de1ef8b8ca8db51b424c54b1921a191c7658fe9023e1454021547b810e51eaa56d45d0a6a187aa43c0b9024950e64bd94388eb732c44488ca88d571aaca43875aa95708dc17a5487929625923add4870d563944a349081295652b4a58875b2966102426e87b509fa01a43ee87f5046a3d54a0e94330e1225f4a5ac013003d1d6ea5594b11ca251a43ad94b38e12005a3adc7dd0eb652cc2f894aea967241c1ad894b120152c64a58e511a221abc2f794af95e2484457654ada1021aaca4387ef29573944a3494a3a94652a638493c10026529e96494a592f64312a51c94b1ca2344435785ef24772bc491d8aeca93f091c6785487891a1aae84094870d56527aa50c3531ba9527e72894690932527c5d2949d2875527e2988e510d6e23c447f85ef0be200fc020853529120f02355c9430d5552762f785f101051aae298949d0a6a1aac3944ba5802e004c5d284fca93b521c72890810d62075424c949d0a6a0e8aa4ec1d529371c2400b801329334f0491d92c8a92b127c3995487a90e2594a4a5497a92e24e449a8c5ca92f319449e8cb29d0732846598cb91d0632f2a4ac0851ca2521c840948d0d6e517429a86af064214c426e87b528da51bc24894210fba1fd4a3e87330e0e127c0f48183003602fc27e806914c24ba46318c9f196231d465b8c4f1842321461c83472927173c6a852e992fa516c974545d81665172a48c347291f173c8d5548d8bde17c404054878a6223b4a4385352917248ca44c4a30e65449664f8cb1224a32daa43c943290b51b4a10d42129074f1465e948192fa32d2a36c321062614c446c54679f7e32faa15c58911b14206a33942b210251eca365467a8564204a3d801509f2519aa3fd47f278b25ec9e2547f997e25fc65b547b83aa073472786b1128e3bf2a33d4670eb2251ca32546786320c7404290810bc6006429a946728f61fd430f945d217623b4491838f04760194736547d89225072a3dd081010a0c7418c853528ce13d4298947b06260c8446c87f7043e1ccca3cc1e900d5519e2f1801928f223d4a33547b8642021484085e3003214d42918fd711da51e630f945d217551d67879475193d51c6189832111b14206a159081129651c43a7877d28f200540bf81d50d623bf416188290fa61f9445a547986c20c74a3bc2bd041151c6840942b1ca251c40ea946ca8eb32c441a8cb6a8e7252c47d896d08521adaa38c6b102fe51b62468014a83f2694770541d984632fc6558cb3197231447df82471562351c67850fba85a51b2840c01d0032420447a88fb0eea13f4728806721f61aba840d42b0a6214d4840877d283e3bf44a39465283a0052a35cfb51272318aa32c321063220a2a0fd465283e075400a89bd0632082447f88f90d6e066c399541f8d6205d400a89bd0632082447f88f90d5d4206a1585310a4614d400e84dd09fa3944a34806728ca01a400c801503060c843589355283e1adc47885e91fae51ac4b28e8106260c8410584770f6a51bc46c8491210151be7da946da88632faa0fc01506260c8423b892b11da250c248941f28d71fd470c823aa83f00547eb8e8104161ed438388d921031fdca0f82212102327c650897b19394206379876f15621044a35897921023c044f594530b9e25fc641546b997e4f1465e540da81a31daa32d46528d307540e686b18d6223dc35a5465802a26f4a32831928cf23e41045465803200544de818306321adc47f8208a8c73194a30c97d18bd517e1ae944d01d60894035545d833a060a6acc3411ab1516e6568c5f193632dc60e8c4b107a4a462239290a8b317a44868642a8af05740af81a301e5515639f8798a8a731c42e78c80a8a331bc39f8c6ca89f250c67d896ca89b4e54a25c3df0725512662a85cf18a5511e29a85310e55511629a85230c85510e4968935196151061fa91e2a87f45ec03550bda17a32baa1ecc991122325aa1dc7090d5d50e66578e37193950de1cc9435a34e03baa19cc9f17562f9c6548c21189e30e416bc33f05ad50c65f58baf184632846558c3b111a3142698c7551a6150be13782089d033a0464c873f192d50b6496892f196550ae38494298a6a509e2988728a84b22bc2db542387260e641fc80eea84332dc65f897f1975507e63b8c7112fe31caa0ec70b038e1caaa0dc9090c91506668c83a8a82f164c9aa531da4b24c72a0ac1d1039610faa09c1cb017204aa416cca90d7e322a415c82d11ea20aaa08c06700d211d2738c9491ce1503e3f28e2aa81b19443838c86a8170f1c48b865707ea3022030c9470bde0182688c5f11a21502623c847b19ad501e11783f3073550161ab83611876111c6324cffa2a633faa01c245112a1e629e1c1eb07ea4f0c25c83311bb25006387870d27814f0e1fa866503d64e5423385c9230e1cc48f3870f0e1a4f0419884b7278623629e0c01527814ffe2c4858f0e654b3e39f92cea7fb0cb49fdc491096d4fe619c87db0541) (ReplayFast.packedGroup 6 0x1abca8b86b69e033c0496f551b877e0ef401f82611fd1546623e8c3eaa2f073ca2e54f9a9f2542ea408e7aa9f31ed4a8585350a621f643f99516a8cf32746578c1f1976313465394f91c6d430e31894970e6607640f590c28c633a04a4b8ca118ca32f46438cbf28ce3f146558c2318a20d1c558824707a246c46a38ce50c621e72a8bce810e0e53f4379949709ba545c39981d903d6430c5b28ba717c6318464e8caf183e32ec6538c83287220f44488ab11df610446a38d2d0a02140c4bc91131016435420989890bb646c2861ce8112f6318c64f8b6917562f9c6548cb118423214603889107b6195448b8af715fa2bd457f8e1d1586104413c91fd1c261dbc5ec89790a02140c13a84812072430c0a45517997a321ca338c231a1a2bf439981eb18120f6c32a8916aa2b26944bc55139152544619888d8aa1f2434324550d98c611f4627550ba9fa50a2a84d50712f63eec6308c1f190631346028ab1068e11f41e78ce51a15541e6318cbb189e3214603834708fa3f8c7888d0a9f7725ec64e8fbb195d541665e8c5128ce302468683d31acd540e10b8c38a9031b6c7194fd1803208d2778cef1111622146514ef1994a22446564aa587ee0e52355caa512961aac7e885ef1de2133426794810a621fbc3ee88af091a005ca80c7090b6d1aaea4086ab29ff1dd43be91028d571aaca7ec58f0da213f2a77c35529dd3f4626884cf0bde252c417946519a210c435c81d51fa1520670d9481284153ee4848642a9e30d6c93854e5857620baa40d481154a1aac67384631296259aa40c7d9154a539426784cd0a6214d426885ef12965204a7886b8a9f3016477054f59fc653dc4bd8c7529ea3212a7bcc77190e53d6a3d9472a9e310bc4a5890109164c4ca78890ea903539429881d50e12520400b54e58d561b44a724ef183aa3bc2a79c90912020d8c1b08e38a9e3469432554ef86c208daa76cc851872313c5188c069b130d546c454e58d5638cc3f294e4a9d7252ca3282bb1e5a20bc2b288b4a9d307447f454e799ce118c7c954e58daa5082a71c69b26aa16d445a4f458bde251c00d85671e8953866118c3b1cba3022a6fc6d700d5537663a85cf1909536e479835706b238e2a6cc39907260f8c07754d787ea0e4aa69cc7318c232bc6418ca7186e173c754873f0682457aa68c97b190e30ec6118c7707ae51caa65c1ab035a0e62840c087210152ce1f094bea94b31540808bf4a80f4e54a034aa5954a52163be8775220651f63f28d9d284151361a9944ca8f7195c3288bf8a8e72a14754546998724b2c603544f868e46aa892cc731906313461b92cb180944161f194be9fa316d400b4aa5954a251c35591050d3653440ea86d10b1e38cc942801d1fa2005a882caa5128e1aac3688e511c66006c2f78f44a1b34e541ca4aa58d561b445525081811212627a2c96d0d713bc604381cd1dfa1ae2552ce1b15492fa62e78ef0954b1aac719853109ba2fa40ea94b30de651bc23b87b529021fbc3fa87dd28fa3a047a28cb7224a2a946544a5994b22ac27a2ce8128ea51bc4be84910e0e317c64d945318960d1c8d84be98d56394429185311c6614d47a28be90fde1f74457908097d317bc00d896d0d7223b4321942111da23e400e801b0fb21fcc84088b7010e1264398931309462fa2840c5b7002e071c3984f458d5638cc2f785351ca2006c4b686b911da14c4a428ba58e62128c491496d834207340c146ab8d56251c5d2896d0eea3d1486c846308ca109c0358583105d3d164b687750efa440ca624d89a4b20e624b6cba50d56251c7a285e31b1225b42318465085244140354d899e8a51ec5d2944f28d2532c84084eb15da2bc46c4949aa8d312345d25431a86232e2a27cf4528f62e943558947210201846888e4f0102020c214896d25922bb44be801f0fde52927a2cba50d56251c8408e5128d24a0c7a2944f29a616d400b94d728e620bc213896ca9af020ca4d94d58fde1f7445a54d3928e4d5441588fb08621adaa27c32119a202027a2c9470d5e1ac447d8431105d2e963558947174a1dd4a3290811e8a07547e88017002613dc3f487e5003e534ca2792c8a9a70754009898121893d163558947174a1dd4a32908100c21fa43f294d31e8a25949124f45928e17c47a28012a9a7073403f85f10d654896578922515dd2e96355894712ca42043558ba528f6251ca5694d321021aac5d2947b09324644a4d54ad8bc652b435954d3a1021aac5d285e3128e0c8418c831329a233442af80810a6a14c430f80e301c201aca6987f5046e525417a54d392ca5206189832111b2508299bccbd290232ea5d2c9471ca251a4a688ba5293a1abc7e885b5250a01a499b4ba59ca2251c5d280170d6e13f447d8069267153461908fef266d533ea4d94cd92963444a6086aea997004c2d69283929617c49414ba992962ea2355ce7b0d55532647690ba9d130d6474454a79962313c6548ee11841523e6328cb318ee32e46118c3b1956321c6288341291d524661a8c27184a30cc6148c0b292230c2355c6ab0fd2529aa63c8b3257153163f29420a13f427c61d54a7a8421f94355506598824194609546da72a0e6285ccc61186e0d0420f4e6da1722cd2355d08108ee13743da86ab0bc651eca36894b21760604214817912da530435786f3091a43eca5387090cde))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c035858911b249a43f9801909ba1ed411d8535239a13d410484a903d623bca8d947b28665414a1c897b156232bc60f8ca7189a351c7704efd84aa0c8a3baca970eea1df469282d701da252c019836112021aac77e90570d6e43a497482b7086e0baca1b890f298253362d385b511b150de1b08711286d4ba60bc836100d616249744efd92960d8435794cd1dfa53e415b85a3086e0bac46c54378a6250daa66c94b0d5e1acc2c1817900d5349601980ed1296533482b8ae7a50643a4040896529352b2e01f8041078e0f341dd8af2952f1f6416bc0ed12960b5a446c26300291a9e15b820885af2594a10403381da252c2048d790d56137447d88f111fe178c2f88d250fba54cc72887ef0fea1a9c92e953115ce010401f8aaf00662a5c041807f1596007c55583c52276223416b46a781da252c4b286a6a8b70cfc62589c518191a9e2f895330bc634943ee87ef295e22bc2918e510a6223fc076894b0d56516ca809211057a10fc3539428aa671fa4692550b92fa32caa81ccb918463144a51c33f2355509e652897d19553496076894b12ca03b469294210bc613f40348d790fe608ec29a8e510a62509ca2d94a2a99f540c61054a391fe23ecaa69436a84f178c2f8808100fe528a9bbc7d928414896886899c9a4b14d4076894b09ee4ddc3f285f1244a23fc076894b0d56509c384870b0d4e349400a5469856e01aa96dc2c3087d35e6076894b0d560d5496d8d790b1e186c9b292591ec73d8c6c44d798a6a4b6c2f1861f01da252ca678d790d56038c075835509ea1fbca3454cf8a6a533aa7ec4fb1b11533e35580ed25b6252c6bc9434a8ef0204a4d54358bc6187c0758355129613d4a1a5469a4b201ac21b82b7295d50d692c806b086e3af415d82b3056e05fca6752db81da0d544a586ab25b6163c71992590efa3af4a65818128694b6e29a92daa5d31c24a1b52db81da1aac96d9283129635e497484fd00ce51a43f794af08aa0d5421b81f92aad51a6a3b80ed12961f64a345437802a50dc7ec831111b1530600a8261286d51de97484fd00d203b435594770fe653041aa894b046a07e41f854c181da1aac96d894b1af24a0c97484fd28ee14c4a60806706aa473422a81eb285210dc0778709073612b446c831b116d530692e923aa8ef03b44a594699af25082a2dc17f0e161ac2a1bd477002950d61aa8455286d4ba607686ab25b64a0c974536d9296497404188b5a6aa54c445a52e98efa252c27b92591b123af40bc9434a5b70d544a585831ca249643be84371d7a36240c087b105760adca6040edaaba542c0764edf91f23b7a901c8f31232558c177839481db4db43ee80eca267516c61a42b584ce0ef2076d36d0fde4db4899866f22b25574a7e85e30d5613743da85310fea13d4a3495472322480ca1487330de61c240f481eb242201ac0768329003209b4948946b25d23c0415a832311024bfc96d8ca9193e3084627950d0e6e085c1e489791bbe2c5a96dc97d25b6326c6528c1d1902312c6018737042e0f2423e8d0b1bbe28f2948cca118ca32fc65c8c2318764a446285469a26613d49b6866f22b21aac075806b07ee4e5470c84b111e60ba41c95133aad24db4aae87dd0fea1fbc29a84fd00d2019c72885311c6613743da9547240650a4399870903d60e8cab39533226623bc49183c72ad631d4627950d28d23212ab5cf0117ca25f496d8c711902300c22391d2aa6751ac37992e9915e4ba4a8694baa267251c75f8827267220bc2f891332a6555a69b6955d09fa019c72885311c66467e3fa853507ee3864a1488f111e623b496f86b7233e00647e055679942319465f8cab197250746288737108e3ed44a383472aaa422c8d8556591161e7aab1c8f312320e5aab0cc0b0ebe3092aafc5e325be42ec77e808728b93afe4a3953124463afaaaec7e926d94a464239290aaaf0e641c983fd01dd3b7e47f86b721d23b7a9b6d5570daa4db2aadcdbb1d51556608a8fe8aaaf39ec9b655558bd21c1c357555382024092aa8c91715fa2b0caa7c97b294d428e6308caf183e329c6398c4d19060d1c770873f0b9e428aaa6c7090e51053e1de814f0789552e338926eaa933c647f483baaa8f17a429885230a6a1c1ca22872b0c96551647681e925ae1aca05cc0b9007d422e8458c76aa871c2caa186b0a6db53149b6554383861cba911c9470aca488aaa0c2b52a7f0ca417a553d807e010400843e186a60f841c9543b928e1594a1d52038e16480aa9dd1ab17dd51eea3d8c8318e6194c602547ba8f6319c32a8bf68563108c20f8303056151e649994789f1b067c7c6548d91fe3f64a4652b9868e31325ced2b91fae2e72a9cc0b1007d4db6a85936caa6f034c34351338e1644caa9ac3f3072d54ce4a381831fb616d435a5531904e0c6c417552f879a0f645f9521180264b2400a921127814bfe97f8c38aa5b312c61a83cd06f954ae6428c75187237bc6035529878e12da899c6b522661caaa93c22b072554964be8c4aa6db4db4a1054f98b5e3bf29b6d4f9128e4db4a408bb4a6db53f49b685352a3f078c8e6549992f63192a3cc44708454db6a7c9479114a4db44518015293151e6a7c85310a6a547c27a91cd22f651e2a91c649016238e2a90c7591fb63cb2a8fc94709fa3944034882710561d64a8882c4aa3b1d6415c882ea5bf) (ReplayFast.packedGroup 6 0x1e5a662c5e3198953fe326852b0c8d06fe9898c08836b06fc0da54f783b60522a7acc4f2a1a3422a73c447068210728f2c99d0e864792a6fc3d707b62fc217ec24505f906d60da8146a9b330846318ca92a9e313ca868ac707a2091c5228ff0a9a71c044bc54d198c2307c6578ca728de31341a38ee1048e11f45638a4507520ec41e383cf01ee30140f58d4f02be19948514f2f88ee3cba3bcc779006553169bd93caa96f115c1738436a7970d6c9e55485802a0b1a2dec5bd11b1520636a8964a5130d8c94453558bde4d52a3bd25908714d562b384db26aa16cc45a54678bde1acc35781790ab601aaa23c1811a22470c9ec5445a7b214da353c4571eda1a9a29bc72f0a6e1cb2a15c3f527dd431600990c4a4970d6c925541d914a0b0479653d98da6537a9c5c66526254dde2b288a326a94a1624593d8a3b31234a0e51338da21872511c9bb14460c9a861c8911db5270e10683430482270a5f4c561002d2ea675e843d06320b1a355c97b187118c66538e87195d03b601987dd01d914d62f7801702fe1ae2076ce1b26ee00ce70d80ed218600cc2c7948509fa17bc3188ba90fea1fbc29a84dd0f6a1aac5f488ed128e0e8c70c913297d31aac86180330b1e521427e85ef003614d42988e5101da1ae436b91d897532414a2246aba18600cc2c794850c621fd43f784fd0bde14c49428e510a4603b4355894b0d721b5c0bf806b29ca22bc2db942b002d18c6a108ba90066163c861948509fa17bc07688ed288a252c4a388f91256007400d85350a621aec35584dd0f6a1fcc39886d72626078ca3d80ef024a2fa4a5b95090c612fa65f494d3078e0efc7fa4ba98066163c861948509fa17bc07686d71ca21ae400d85350a622ea48ecc18303861cc25d4d421175200cc2c790c3290a4a1472880ed0dae01aca7285350a621aec35584dd0f6a1fcc9bd9313066e51ec25883c703122fa41ef94f528cd2fa674091d918e6307c64e8c83186e085c5f451d9a9a247625d4c0330b1e430ca4292851ca213f407685350a62148c5d4864b0bde1ae498991a4a3031b5c392918100d54b6e6098c7d18fe31041239454a55f0b8425852918e4e12d28eccc7528e632127ddcc11048e30fa76bc043007e192a73dc2370d330cdc9bd82f481db03b43ee80330b1e03b486187ef0d5639ec94284fd0fea1a6273dd4ff01d91a6600e869b0d3a1c5c36b87090e3654cc03588b5115e1a62354d37b08751a6619483a3096a09b4172832281db386c076432b86a65362076d4210e0e00cc2c786d700d61c6c38c80ed2a661c2c8618e7b09a2007400d869d0d321aec35584dd0f6a0cac46c88a923b21fcc35492db096e4e5422083c71dae0fa4a3d8fbb03113b5e4878ed68d5300cc07686d70e161aa28ecc4ed01d9430e36880329cf703b426880330d36430ca994189a9ee32f2076c03301da0624a7394808313163c36894c509f900ce019801b0bde133c73d818923b2511a8cfc66f0e590626a8292af0066133c268938b031213ac26784dd0f6a1c1c27685310a6a1fd439981e9233e0e8c899d46f252244cc7809476aa7f0fdc1c94bd5920e2f52a99c7090e16005aa82c033099e17bc4a586b702f243a40c486ab0e12005c3fa942aa98307ac604542ba92650aaa4dcc711902312c7528c02a9270d5422a83f7286d50aea15801d046e13a4698547792fa50e66588c751842321464f94931871417682e8fb9186541767dc905d183550de21b830f096150ae3be84f11a634dec698806aa83b0cc425a4fc19f1a3f029c5c94705ad4abe3f78188a187251ca984189831250a27ddcefd18c232ec64e8c1f186e4e2c7dd4efd92f6245c6318c39193e533c95741898066133c2f7801b1dfa430c4a186b721d206244b750c39dfa1bcc019801b0d5613743da9421283a24ac47c88ed128e1c24383870b002e0cc427685350a6213ac3ec87f3239a23640f592691f620f1431890c321455076a108efd0066133c2f7801b0d561adc8748fc10312066c96d539191da23e497c4e75987e39d45fb52e987be0e6a873c90b21cd4b6e38484b50662005a77ecefd2477116c4b752239852085c6084efd8066133c4a585ef0d6e05e487486a9a4760074274942129360cc4354894b0d5601ac9bd92230fe63bf291dc01d0efa13c40359223a9364dec698505782023a527aecd311dfb53bc21b4d7988ae34c6159953e95cf085c60f46a985660c6ca15806a85af17bc87492232a62005a019d42901da252c01982d712ca1aa482b90e9250610246bc86ab09ba1ed487d923b06c234c457388af0e121c1c00a82bd086e4dec3f494751d023bf429a84f527fe12ac1918261286650745f2897d1936514c625833f23613bf61968efc95cf1fbc16b46a98d5603b47ae82d70fde2b9c35492daa4771fbca574ae78d5603b47ae92db25d203b2354c94b0d5210e41b194ae85af0b5c01980ed12961aac91d8ae708ae4e42573c6ab01da00cc16b923b12963d7457392e98b064dea91dc94b1a4a25bc9748d1124754ba64a58d2525d24a0c8749476a5d3252c69286a9087210ec1b182c100fe526a96dd283295d3d764a5925d0d522a5a692c3611eb92a5e1b092da8eeb1d64a5742d781da252c4b280ed129600cca1490570d6e05e487482d7152e34941b08775081235e435587090e0e005415e8331086e)) (q (ReplayFast.packedGroup 6 0x320c93d81eb180a47f4ad580ef1ec630dc8e393199b8a36a27b1c94b06aa3d8a8fec477091631341e791fca4f712e425a8dd9078e11dc2458c05189a47f6770824702022b1c52283ae9df34f6436b87f3183e172c6578ca70f6a1984398931303c63be461b8da91562351c3188ee109fe51646264ef98fe601344a583551df20b9ca5b82f12512128cae04ef9929603b48bd853d0a1e34ac86282b3086d3ba61a88c73197624b4a3e8c9d194e1cdcac48ef90e0e1c243858c83218a173c19888a525f61fcc25c84b5266a307c1e384770922318462683471dd13bf651e83a89df30d446398cbb125a51f464e8ca70e6e5624aca88c51196228c4528cc3218a320c0f185cf097212d46ec83c708ee569c2498c0518c249ec626435186a23bf44a186db1ab62ed44b28d3f1df2067c85d901a9dfb0d444bd947d1dfa327a8aec67122b93bf665487370da22f9c5d58b690f6a1fccab785cb0cda308437987070e6632140f58c0707b6195448b8af715ea38748fe958309fe1a726b1c21707ae0dec8278a35145e2bdc68689eb2632245a1a8cb2b06a133ae6b18ef28d3b1c7c0f5937c86a30d44379947d12f61ed46548c9f18ea1c1c384870b0e6e321496486510b9e0cc434e90fb19621d6c76d87f30b9613fc2808c21282a46042208ceb29b2541c61c83d71df9541e1ef9395096e1c7c0f5804d2af614f2675c5cf0ca22f9c5d58b6926f611542b98c3907ae245c57b8e1d1b7622ec53291af137e33ac343541592f6124424694d8a3031ed425a84b10e3e07ac1e3804d122e569429e469d86a21c244bd870b25920cc463a8707190a1944a3e869d2b12229497d8331266a25ec3da87f3239a308433d8c072a0e0f6c24884b508824e5477e4fef9a5a2ac21a8cb2b06a139ae438846d12dd0d464bd8e6b06a139ee2e480ed0b2a2364a388557116d39ae4bd869d2b1239ea1a8ccb10fe625ec1a88c6328d651f464f8ca90e6e31d45f38b690d3a1ed461085371cd607ac3278661180e32141ed85cf122e2bdc57e8af514ca2b0c13c834d069e0914743809b23b539ee29b959503c6228c45292c886a31fcc204897b28fa327c654873718ea2f9c5d5869d0f6a1a0461085cb0a6e1ca40f581e903c6193c3308c07190a0f6c2e7891715ee2bf457a8ac304f20914ad4809b19ae0d44ac48e7b2b210d4665487372b522b4445d8dbb1c3a173c5f38bab16d243ec658875b14ca26c47708e8f222654dc1a84e7b80d2308464f87371b2a0aeca9095991cf51a7659591810d3a1a6ca3e897b0f6a31d438386d70e121c2c36993d90e360cdc64292c90ca21fcc99a8fef29b2124425a84b708824e541e38efc9fdf36544528feea66b4dec24684b4a3032cac8c0504f9c3a22ec8278a64a3031fcca0a86bb28fa25ec3da8ca9193e31d436993d9066e1cdc8c08cb129b239ac330867b0e4a321460385cf1a0e30e49ca898aa3031b4c2e587f30d7625ec3da95951146229496481e31bb21cc4603864f0cc2541c64284930b9e460468393952669573e00c80eeaaa30fcc1158298a82b1b543f9947d12f6505474087b51842327c63a8cb10da64dec735864f0cf64604603848b07b65542735c5cb19521fcc61087b52626013460383db0cae245c57b8afd1c3a2b0cac18e6b1d0d5056a3e86d50fe6252c2e595890dae4f64ace8d950576228c4528699259253bc0bf848f03c650540eb55cd8c9e1872ae5c5e30c3954f648683e711634284458953cab9331541a08c2aa1430d74850558da6f65632ae3c3710c1d570e19a95c2ab8b0ce41f99395096156262e49588ab870fcc23384b0ab672174ad955c181de0e6a22ec45d04560d541c955218eb24ddc00a88a52a4156fe1ff95bd83d612e2addc7570ace2df2adcc55f24b9511e0d5806aa6070d8ca239303002556de4a3931d0abe20baa0ec9470eae159c9bb941d0a6956d60d5839aa63b0d5498e806aab67117419a82bb04560bd2ad8d00512d156be61b844724f956b64a395acaadb251c0c08363288e379421f87130582004a726c75906c23932661c5cb0e0e1984ab68cc30e6222940f190c499d70d1467555ada4ba34942af937aab570d8ca2355a99136140c3cb55a7891a123c8624cc3914617042878cc2ab4b3484ac155a3921a2d1a863c013218d56862e38594ab3f083c144558d928e5632acecd95287d566e4528331091a4bec25a558d887210dc0bc958cab13216c0769588aa370f7c1a9890d0a1e142c9de88b12a352e163ab8b84ab331ed49ca95951102232c45188a50ebe4b2462781e313150916122889d17b1565e2bf876aab2b172cac8959390ba45eaac8c06b03d25112ac7d39506a6122c6dc84372b1b0aec035558b90661db2ac4c85b0abe1b4c2ca5587807600e43ce55858abe1652899c5e30cda44caac1c7b509ba2f7401954358bc619b436894350c394a36171928cab03138c426876aaaff250c36a9380aafb166c91a435194ce28641a8557b8b2200caabcc1eb1bb155de2e595758cc21ca2ab9c33f14c90d461a880070a9e20244098841237d55c653784e4aadf1b448c5556d8b961984383917b27b21ca2ab5c217250d55a660b875f1889559e3048382aabb0d148ed554f994a26c4656554da77a0efaa40c8692901551e3799174930b261453246458bd21c1c3308644aa13044401f55058e82) (ReplayFast.packedGroup 6 0x2bf45618e9083132cacab78cc30066087c6328cbf1f6a51f434087f3031106fe035822b2899062663b8ca119561cdc65e8baf16da2fac3da8c230a6e172c0f58729037e302433083db190e422c48b8af715fa2bd457f8e1d1b76299456182792b02434c1a685530312486427080d11a2239ca2a9c73714ca0d341a78e1d2b021b247398a791dbe33bc71b8552998700cc63b821f18ca32fc7da947d194232ac39b8cbd0f6a330c61d84470682358c3f98c229a2341349f38cee99871fcc9ec83370da64e5435d803318ee087c6328cbf1f6a51f46508cab0e6e32f43da8c230b9606fc66181eb03c61c94604804d07b6245c57b8afd1c3a36ec56195830a7a13fc748879707be546c4408c8711b24864062934a998731dc398898b09721984628940b211648aa10fd56f006632fca3e821f19863f1463b8f63006632fca3e821f19863f14a16894b1a22102422a87f3006631dca3e8ca119561cdc65e87b5184614dc2e581d903d607a439481bf181203bc33083db190e422c48b8af715fe38749728e130eda434c1058e7b073618241ef800f18a1087e0198cbf28fa1b4c9ec86d1043e31dc7e28ef91ec730ec3f98ca1197a32ac3da8c230b9636a41eb81bf14393be60198cbf28fa1b4c9ec821f1f8a50b43688c77066e0b349bd86bb08121fcca3e8033194232f461185cb037e39ec1e383db298212e273dc5cb18460d9c655873716da2fac3da891715ee2bf457f8e1d1b762c245618e132b0656043b6895b246206440ca91ed190e4f0c3308c09009a052429e827509fe373a661c94b1a22330c030937b15da216cadc421f88ae252c42e82bb283a4a2434c8e7b15da087ca77843c837f193c32b81be9dbf13842fe8a65069e0d346774e7b928e1a8c0c0951d15d9330e4a58d1100c22bb416183611a4a10f40e681791b2a5482318c361087900ce5958032839307540e4452b867e24d439b821707923b848278abe86a30d049764319863210e2019d47d06a2327465d80330c621c2c38490c50e0e320c3798441125a329c39b87b50fe6172c60f8cc3195e20f476f8c611df214ac0f58c051cf63d8c93e8c369ec74e5427a91329cf73014448883d190624b439b8be3174e2d94639947b0b9e39ec76d8ad3161a2c64281880b12b625e415491628a57329c384870b218a172c3f98c1f198632bc76f8c6106621c1c22087b5239a19b429590a3092212dca8383c7249230da77cc4410d761b44369895b18e64e5458385cf186e3ba61a089ea9dbf224419887370f6a115c9bd84552b4e4f6461b8da91562351c69689b11012202c11e8547054a0c8c46280ed0b29330e3f98c1f0b961c2c38490c506621104ac488a51cce4dec9ca959d11b2318461b86d710660d048e68b730cf60f54602463180660d44a3e863119391e3669688088c63110465d892d194e1cdc5f18b650f6a1fccab78c1f18e618c4657883d11221e346308f631906428c66181eb03d2078c254849f180a51ec73d8ad3161a34bc4ad85470d761ac476f86b5290e23b41df4e7b8b9e1cdc55a878f133627d47dc8d7b013626c41a784e12071330eab78c730fe6307c2208537288a376435d8467180a30dc1ea834115151e36220845708aa511461b81eb042e36a46028abb01a60f543c64631aade31ccac4937b272a56546308c37118a228c45283411986431464181e30b9e14dc6ec89eb0d76301454191c6806751f41a88c9d006618c43858709218a0cc43838c830da232ec65387b50fe6172c3368c1f0e6607ac0268c051cce32bc41e8e7b18c256bca6883df092212c273dcca7112232ec41e8c05183e24b439b87b5129647f4a1a84b1186e101c6d4835b156210dc69692f69ccf0cc445292fa8c6355bc019c351197624b4a3e8c9d194e1ed47748caf107a224431887070e121c2c86287f30b960cc460f803318c2428c24884b1078e0f7c93d403398e61c1c64185cf0e121bcc65387370f6a252cad384b503d607a4a3d8edb09fe1a7426e80332362164419e94b700d518c6a3e8351193a32ec7748caf107a24b465387b50fe6307c77c8c611ec6428c318853703d63014ad783510b9651f465d8ee9193a3be463087b50fe63d8c49690a30c6214dc0f481e30e5214ac73d83df1cce12c273dc8cb06620cdc862806b0aae16da733c5cb28fa0d4465d8ee9193a3be463087b50fe63d8c49690a30c621ca4295853703c607a40f584a509224314733806b1cf6155ca0a4e6787be0d4c0348e6711da0e54a2680ef25d302c4112921a9ccf01a435a85af11b20bc492a46b58d5e399c35a463199061fcc60f8c9d195e20f465386bb27b20cdc974872503d6078c0268c0528f656bc19b85cb18e61ed41ef84b109224314318853d00663944a0ac8c50b6d18c619b84ff0b6618c446c8abf269636ec0628ea0a5d312e44c583c724f730dc22392489ec7318460f85cb197632bc41e8ca70cc21cc498981e3009a3014ad7866129a2546ca2c4ef98fe6307c2e58ca7195e224465d883d18e624b439b8be316ca1ed44a58ef90a6e344439481eb03d203bc3278661180a320c8fe85cf1ec630dc6d48ab11a8e09e44f58631048a444c04d955c9ec7224441e892d0e6e0d5421b82a510162b4c55a899b250e3b8410592e918993be64a587f3183e32ec657883d18e6329c3da86bb0dae1b4c9ec83371df2))) (q (q (ReplayFast.packedGroup 6 0x25b64b68be5993e31d465f8c07190a4b7c39b946b0b9e457a4b6d4630d4230eca028b948d4325f45f284470d41060e4b6911f03052ec6780951d20da1594a6a80852a824bfc091844108361a845ca897d18ea301c5458c84972b31dc6438a8b18111a866408c711516300a15cc8ff0bde1a84a57948d057250ba137c03307d605f63bc80331bea4f640be8237160a0bc417481fd05de20a4a8e84b10b5e0c84a6a417d8dae4f6401994c10cf2248c47788f111e62414137817d1e8a4d5417682f3096105f601986d327b2530433c94af02fa159419d8bb1172a0bb417984b8972b2e541949465096d2ec60f5872726f92e56a6a8bb124223cb40f182e5097105f635c8b9502fa37dc17682f309623a2619084989bef22d4417908105ca4aba137c2b9041209bc188831f063a2dbc2584df58066241c6fa47799d1237dc3bc95289d1337dc01994c11d125482a9bcef1110632ca744d4c10bc600cc4a3952901da13d4275887f05e60bc474494af06ae3edc48c9254aa53536c019552190ee546607694db8bc61b44337861ca96b0054a5a545d92fa317c656873f16b54a9e1ab92a69d1b54e45c64df7a9b600cc6fb867907ee386466188f111e623b4ac8939500ca480c1c982e9096212e484081eb03c603bca2e801b1d1937de6fb8032aa0f326ca73c97d1941536e01994c10cf2251c1fb8e19198623bc4799591272a0e4c11282e305e20ba46768f2d105e12c425c94af064215940f1801296b73074625937716b53f2e0098fcaa9b3082c06294bea9a327e44fb54c18fde00ca783ce811942311462c8c17287a11f478354b398a631bc61f8c6b182230a441e9280a95b006c0915487aa32314aa1ed43d194151f6637889118ed516617482ef096951163288c70950b19445429218a86b21cc36f8964a85b0f2461b53458d5e4d1435c541d82020f3c1d6536386824b3a84cc0d521311a8647d86a126c62e52834d0691905505e43a82270f0d50562d7856aa81708bca5953eb833e01aa9f3c57b2b2d0f8611583e09f871cfc7e14b7d8aca2df29eac1c703a2057a9e1c3f304420e6a86cc3f321b14ddea29928918954d8e2af9416a5f70ccc2574e4fa95a393a97bcc6318ea321462785cf068e27aa96fcc75190a471c61c4fbb8e964dda73acc6d1f7639d280dc93329cd393e727945d20354a061a3844725013ba649e8ee8a5130d1c5324b9995ea339457e8ac315ee0f441238347173149f61eb8b90a4f731d43288c849f97005400b8aae96eb21045ba43a58f3a0e944f54f4183d21cba77cc3ff096d0b5e3ab856705ad38164798394970b17bc5c247f7822600fa019c7b50d0251f401987f704e63be44a7894310ca2fac5b68baf195632f465087370daa38147178c091f9630ec1ec8c870caa245c57b8aff1c3a36ec45d8e132b0644cc63b80d31bde471c01584e309c23d0465989bf0d9a065c0c991a3029233bc9db51fd8882116c1be834118c93d064a787b50d023d044198b670eda062c10c86cca133033416c4865806651f44328c9b12fe3272432cef928fa00cc3fb8865194e32d436a8f171c0a3f2c64187371116250c36a8e2f186e15c46578835126a30145f18ba70f6a1a0463980d328f6173c73484e3168631841a0900d13ea4b3c5488abf15a6140c04d89e524c234ec91a830121312d0e36a92b490cb250c3da897f194a381436a8737180638bc61a8865168620cc8fe8f17a56a3c5a8feccad126a3bc41ec8ca50e6e2e8c5ef868118e2195c48b8af715fa2bd470e8ad1158609e49b38e8f10162024aa78e8709c20c042a385990a9e55545408c8128a6026c4cc4b4392861b547178c3507b21ed4076896f2266110422d8c7118be034c32b8341168521964a186d51c5e30d41ec8f411fa6219443391fd18e2564462f80d30cae1c1c49c834128a64702918c6db0bc6250c4b4896508c240142c8858725be406a7a0c6d501da3d049e4522b8e6e18345418a8913d634341a291818e6e46028fecb670dc2250c5b18968a303351416c876a935b26b45375163a1c642ea895c44112dd428e61383d917e9403649c900c9c0b0ffc02586d503d619ec702853722561c24385927327fa3fa27b1c0e722b13d3e2ab855b06753d062e295849df300cca104edfa6964d92554c66926c62aa427594da95534d8caa593eb2881095612a93d48d9b017455486cc9cef0f3473b4e7b858608226b3c1a3034a0e52322c6610bd214dc39485270c8a55143214d6391e63d3ca6d4cc38da6171439445539e8231c210fcc8112fa3212019cb2b006506261f3848b077500ce3f98033197e0624a3e8cbd1846087c7da8c65194232ac39b87b50e0e1c2438585cb190e4f041988cc31ac6154c33686d10e6607ac6048655122e2bdc70e95832265154e6438cab175e2db45f5868118ee50348458553122d358e1ed83d1181231440f584912a51154e39b8af715fa2bd457f8e1d16122994561827921a656049b3834f0aa613844ad844b00c5087e0198c2328fa32fc0c48ca1197a32ac3da87070e121c2c2e58c8727820cc42468cc3043e19b43689435239a30ec0f583d71b52302468686551acd087e6118ca119561ed4a06821f18760f5c50e8da899870cc44198fc5114a236210fd40d18ee1c2438593c1091a252c6508cab0e6e1ed41aa8455286e4604a0583df09fe) (ReplayFast.packedGroup 6 0x4c7e2f093d6a5ff1d2498f52fd87ce4ff297bc7b9122d197e313865ea097199482552f392fe4fd26cfc90d1b3d4b7e3a79320a58324349ad52bd921a4c8a6b0c9091ac1435e1eb90d69b730d4c6dc4f1b84ce3c6a738c7591ce14abe3a79416a5531b6cae5525789224e4291ac9432901479e2ba957c9a4b25246924a9792922a5a8c6c3df2941331e4858cc6a2ef0224994514b8aea48d2899c749231928fe2678a3ea23f0bcc8f34b719af62f8c5d38b650416084410b8219183e33cc739833919de424c2808c050f3a1e5c31b80ff16e1424e1ff92c0a0fb217c8495075912a0934a2a506d8b0e21ea335c9050cd624920c1c537030541961be8ee9145d3da67b48c668307060c48280bb123e199c0c150319a0a08bc7ddc2a3053e0cb413841838176060c79fc3f71e8d261e2ed89869a0b08a492b4af989fe4af2572c58f0f01060e05d8da3030602ec3408f011c9e2b946318b6917ce31d46428c39189e301c32983cb020232fca8690251a0a28f422184451b76471ca95857b0d992b9657c8ae51beb32044be8c8695cb2be4572946325ce02ec7278f3f1e02111c7dd84470e96393c6288df51812137432980d307961e048448fdd0d7607a433c872ca04f25f46384ae595f2518c7da8af90176393c6f78ae525fa02ec7278f01088e3eee4be8c4b20da300a572cae5291d37be8188c7695f302ec7278f011f2637bc6338c55188230ac6438bf908fa111c06983cb06fa28bc6728af920c93e4e727874b10ae3eec3c086790b96473c7c993b09bdf02ec7278f01204e37bc5e18c5b18a62e1ca248c27187a31745fa91230ca6034c1e5810113b228f4548814522720c1c74a8a571376091c9db4def8176393c8138f01206237bc6188c4717fe111c836c47d1a0937be05d8e4f204e40c42e78fb51e0237bc6128c3317e211f48918101147a0eac1e38f469bdf173c05d8e4f088e41b45f98c490ca6034c39f88eb13d628e45418e5d070237bc606820b09ba36f44778784a0db111c2e780bb1c9e11f46828c01224628f433c8929216a0f1c83e8bee9a0b034c1e58d04a0633ed47808c6d16922f1c5c58c29187e521c637947d17ee111c51883cb147a26bc45d8a4d22462c648d18d4b203617644bc81ed05561bfc3808cd8a04f3c046328c771876314460484470cf2172c1e5917715153e4e85a83391e8b14bc46e4df598ee30ec6288df518113bae33e8eea9e0f19f41fe89289dd710144944e5185d22372350d531005a20ba0c1c183120a198c05d891e8307060c65480bb197e51ac64f873718c64b8c33c8cb712521edc1e383eb07ee100497b8c390d4230845179030830702ec6d792e32a0e4b8ca31818325c6509a727c67d204d37d61a384470796474a0c1c0bb1b461cdc49992e3017619e449483c707ee10047808df525ce23ac0c18a391c372e4460e4df7920e4aa26fad45312fa422a5f6c21f190d2f962a98c7697630bbc0354b9591ba0c5445b4a9381660674077496d8f764a1a48ec33d11d2345c1ca40bf8e6e1eec05f481f8f7614aa3c8c5930b1623723bcc469035638123bac2f112cd1ad64a18f93286a401205dc0bb0a6f250c36a89651d321b544a1907519f6348c2c695430d69106e8af860a864755fc4a18e1b07ee41d42358e2f2712339c59280b585e24d2c1c980b501dd02ee05d8ca92982509a15cc3c907aa2fca05dc0330fd202eca6086d1226603b429888770e5e251c3c881c31c9d02ee01987f5017509b64be8c9a8307518c4be8ca118460d9462840bb857200cc0c18905298219e420d87790bd24bcc293873103c607ac091801904da330cac8850f0a16484419484ff1e021ed405d89231256251c1e384a31d0251d44578f07064625b415295370f2e2afc70e88bb15a2351469d94cf297a30cc5c88c1a83070ae43bc94c10f6a207c4a380bb817650a429b40bb806619e4661959100ca02ec7198e5101da006c2f786b905da060a350cc6316d22eac5f38cb7193e31d46108cbf190a533c0fe83410e6e173ca35900d11d627ac55f8b1714722ac412295a9215221248108e7312f21c044dd4645960e256a2b5c34129ce1cdc4be88471846422c8a58da88a6f1de4a6080330f6a0ae4322853703d615ac6318c9f18ea308465f8c85189e30e40fe87370b9e091c8068abf17b115aea31856b12fa1dd22b5d4630cf2307464d8c4b186a1cdc1e4928112aa1a8205dc03301761b4c15c87f50ef2530401987b50cf2207c48285e925e6106c287850b0ad64d1240fcf0128de523c778945d287232da15cc031006509be18e827083fb32dc4458cbe83070bcc0c140bb80661fd405d417da5be301a08ec59310fd02ee35d8779006605f41e38919123a09bc20193d901760ae411b82f103fa07ec775951c817700cca6087790806247448c83c70f6a00642f8826d0176240439a86a125e6106c2878527023a4d1400992e1103e209419483228d433c043508c21197e301c96f8a9329e91a860268f0128c61a842df853d09fe25b44be8c3b088e2e524b6cc71183a326c6258c03186a02fe10b80d31a9102ee2f88f01017e02ec35c841b0aca2f94350cf0128c61a8465c87759942308c6288c3b06cb211c94042b9a9820ae43ab8774857353043bc86bb0dae4f647808033057224041b28bb105da0bcc0c186b90aca25b420d8e1517d9)) (q (ReplayFast.packedGroup 6 0x274a8efc03b006e00e48ef5229a5ce30e28a1c6c91d4114d62b385349f271d5c0aa4f778cf21fa449442bf83061c2c3848f7706461bcc7c99399057e43d6a138ca896b712e418984b2857f0bdc19183f7057e087c576847d068e2f9452585cf21ea19e499889290f6a2d6a87acc9f03fa2e1639b92ec96b7173c1a3897d17462d845ef8c9b183a1cdc1238a6513d62d6c5068a3d15222afc558889b260242bc3ce90d3020e04144dd8a2323b6269c107804705052bb6a928c4e857f0c8c5f28a4b07ee321c8458cbf1942314465c8737068e211c3db8679266229944f591b11c3224a46118a91157e2ac426e88ef11e623b48d590af1d221d7c5038cb3181213fc440820b170a4d24ab1839316de036c15f8aec9f27060c3848ab29eef0fdc48383a306a64ef41de871f248655226fbc67d24e52c9e0c18c3b127230ac384946b186a25f461c8f770cf24cc41d1949095671fbc33c85cb125248a49354a4b926624e465f4a098fde37da4e9c74b21e90c8e6ce8f77064521961fd8a4a82130d1ca688eb081771a0405d853718e6329c630870b0e12431465e886502121cdc39f8c9d195e450ca1082778662215c45288d4821332f449c88650682320c2e78ca7174e2f8c3798681201a41a44f58abf162e2b4c5868ab10212250c6fc8c9d165632d4660888b164e56a44bc850121aa299c13b8571195d09de9308e8f0a9d042665e870b0e1243143798cbb2842111c2e7900d15220d0449c89eb145e2c5c55f82f7174e2f8c5b283310b963cdc46e8881114a20cc4bc8caf12b6202c23e84810d8e1b2415482ad136e26cc8108a0913a6140cad481090f420e0413b824e8a6f02ec29b8ab318b6319439b873f18b23174a1a8c6328c21f8c7c95435928e1b54a1a4ab38e121c2c3799443156632a42239427257631f463686f328720cc45ff8ea5188e0fac86084911d02399c25b4ab3a886239c46f873728ba19e4a35933104da1fa41d18e4f12520f1ca33950d03fa30844bc8ab329e9519e223897d293509b61368c9ea6631004998545d8e6e432e6508fc18cf21fa4508453781761c2429b90cb1f8232a2865d46b284d14de05d87090a6e31947e08c6328d6518229bc0bb0a6e3f064a186d512ca25a41798d9d1eee2cac67d906d0b22163438486790e665254254892912461fd4478869d0d6e0cec00d8fc09423517448f456b8cf2473229bc34101761c2438586f306ce14dc2b58c85197e173c49c8a65162e19e4a3581fd12f20e8ca86456b86ce1c2c38486f30a6e1a04a358933068237d42e789cb158623ac51689eb145e2ac44fb89f9088e19e4a3387b50fd21fd450895870ad62f7c65c8c1d193656a410b90d32b021dbc1c090a91ce640843038da52196107aa33ce4f12520d9c20083eb293625f4a33546ba8721fbca325467a116379ca7054658cf2172c85a8def809a49aa29bcc6718ee31d429b897d18e237bc63b897d18e21d74a324def98d643043f18f931c9e37baa32c3310fde19e479b8929216a22941f594b2a8bb246c49454558fde349e2e58d26a88736747bb8e80a873100c33f8b3ea86f471c60449d198123ac462845378026005c00a8afa8a6717642808ef681771a0405d8183194e14dc39b873f193a450ca108737193a1cfc657873518e6215c2998a371b9655e46418c0500f23dea299ccaf193a215c6308681228632ec223834118e655e460280d31cba0df41c08c1f078e082c19c8789054614cc46e4537830614dc64e8d9d030632ec4e8942093af0ccc116909293a3060c6398c610682320c2e7893313d628bc54184470a6e327405d89d110ae275c958c0d31ef64ac41c049d1830631cc63083411906173c49989f515a627ac5178a830a6e329c5f18b65195e32f444889d7088e24cc1a080d3238e39741c089550d8e1b2440582d1055a27424ebd579180914de0c18c61017614dc4eb4b7195aa272a4ebc341194e32ec4998447266e31cc64185cf14ca2a444e58ac313d6275c5178a832af2172c602947b01a639747bd91c706fa0e0460f84e30d761b241e3820b0ece2dc419c872f01f60a8c0ec8045028150d642f896483c319ec0f0872ca85f13dc0354d378cf6172c69b4db38b8e36caa0cc0d50c19212e42582191a8915ae499856a80c71eec0315417a88652ea54dc65115354c0e4a5930292c7258c79953338fca4cca9a4c469269150164a59466a807252cad5535b8f7e527a9a2c5d126b54af645c93449d3b242c74e4db986be4af222fc45f1b7138fe4c98dd7270137e667f8e3f19f51dce1d58107020a5062343cdf90d0d018e3b98062a05f24ec8174a9b80522a6a5ccc7c117314c0e0c09302a5a31cfc96848b5928e22d27d2c66f1f491a76390869c9447024c51153fd891a50da5d4c35517511a9e1b086a6a7eb1944a3953d78bc252c29ccc0172421258e4b19398a6b301a49ac534980ca4d228dec35523794ede2469492848b1eec122469980d21a6229ac94b0a694e5e30d955ea7231cfca014b5187c62d429adc931272d4c9e4a39326a68700749a1400d928600326b1c8ff1ac53d8e3388f62955317845544b7d928e2df29aac3332aa14d163c59536a63b2524a7242b592160ad24e1c94b26391d0e3a189c2a6532524ac7532390e245ea990c34128f135664998d58976b25045da4cdb9212336a74ec7551d39) (ReplayFast.packedGroup 6 0x2032954d1a50c9949be65b87c3193d3b7e6578c9d107a32ea662c25d0f5924963a5932e87fb19dc2f1926f01d20ff476f867707fa33140768924801b003495452318bc61b6c9188969001a423c31154038ce61fd448f53f38fd2363a8a6c8ad22994f1e12f83ef278d4f4619184d30a6935966b28b8ca68731546299449187a42bc5fa5319915a20c2020c043008202045a187ad0ea222ca981cc5f1fe2312a96ec3fd0a0d05463a488fb1206144c33394810c9224940a8804ca507348c9415211810a01fc1b192109c87390c00a522b85c20b1a90fc5b10b6a1ea2908d435087d45b618a83110f551c7638e891ea2070c5c18d87aaa14b321c61d8c511462302229bc53718e13e4e72786790a864cc40264f5d98ee50dc6434ec38fae3b0a7a7c2bb10ba20a27a4d21303053b0e48191fe9d5f147c3954def8f4e235a6bcc5af0b563a72698c2b7087933b629a89bd1a561eaa661c32111652fa625389209687010402187ae967f374c4b14b27802e0054a504b05985e0cfc6224ab38f5e1ea418f88b28d4f4f445ce45558a1a4d0a29bc88518dd14d63d792690f510c8e2d785ab0f510afe9bd84b2843f012c20294568307023448287070cc6060c4a5813307464c0c96e4155a7e63654415408d9222023429b8183164e1c241fb832315663ddc15f951c811b19e40468b3f28721fbc2e583f728ca1c2497192e12205023633c9331129602341aa8f5508aa0fdc9db93a91eee12e41ca928d03d604e6549843c811b2d0c33c83a326621024046848f091a04e49cc87090b7e1ca439892e10d764f640f58923125223bc3da8155106653aca3a4155a98248a419f922b26320f2ca7194308273123424786791b3a3ddc09c87092a66484209cc48d091e4b842df9398811b19e4998894b12c6155409c8877011a1c24385939902aa23cc10f82bd01da24649fe937b0da616543998f4f0d390af633c93311c9e37ba10fc94b0b8a1c849bd9507292201aa0aac555011a1c2c33c933112c61c249cc813910ee51d41d194c124520cfc204891f12461ed407683c7080648ac02686bb02aa0d841b194ef01e252bca808d3103d2487a0aac7091296087c7e384d702a9087e34e853d0b8a4dec99a830f086d023633c933112c6155409c8877115e252ca018cc326f6023447788f32a4210dc0bf8179160a01ac3538d79295e2fa49cc408d8cf2330c9bd933112c6500c2aa813910ee51d41d194c124520cfc4a58409123e248c3da9591078e100c91581270d763d2439485bf273202347ae41398cf24cc44b1922917ca0e8ca60894b0a6a3b0c379870927320b0409c8ced025623cc21b843f08823dcca7382bd043e3a946a4d4e3180d33b633c933112c6155429a8ec30e124e641608ced106604e437994850f6a0e8ca609229067e2f944a5840912460f1c201804d24561aec7c988fd11fe0d84a5785670d6e20c42158315096a07646a484ff0d3a1374a19943129c6087c32985cf1d5e3dea6a4d22929823524a1894e3043e040432980d30b9e18ec8b6800e9a9332a464f94331842533c39b86091a913e4e4a5958d1f2617142c890a499db04e4ad68ced295d04e64a581389d8752143da867907464cc44b18555298248a419f84092806330c9bd958d1a4a23cca57892300c23b0c1e384030d7620cc915cbe5263250c4a71892d1bea509c4be86531516034c2e78bdf1746326c227922aa63332a464f8c21263205f2a42c6792662393c48f804d11e223ccac686d30b8a50ec93545558cf24cc44a587e91c9e247c02688f30aaa440c384870b24d61714390937b096a10dc18782e12909440e33c87e9123e23cc47793311296330c9bd9521086e05e45bc806b296e440a2aac5552b1954c639f880aaa0317142ad859497d316fc2848be92a0154a62e790ae8a6b1c2c29a51fb920e47ea09cc363027154961788238a80b4f64a02552191e2252c91f86b29237246c61d42bd98ee321c6288c3b1d4a3022046c08d057a0acca028080aa3b319462f897d18c52c9e5938c26aa0f0ca499a4df7880607ac6fb5505834612e2a81c74b05763f7441754f583d619f439654e7880607ac33e815aa9cb32cca818c3aa5370cfc94d54e392fa300aa6ac78505e21e02a60caed18a114d629a817f28062a5c03f4535810a021c29a54bb842e413aa59ccb9108e3282a3ec06700ca21fa5edd47d18d92d765ae8b9f17b633d2a58cb55172e2f4c67a54a1808600fc32653038cce252c48285e90c86191c287850b21da17a476b95392ada1234981549f9872313c19f8c39189e301ca4dc3cb133d258e4b192b4a92b0cbca49c25b054152460bc8319863210f2a47c83d186551be0908fe8a1db0d8487652dd8bd2190c323946f0a1e4b72a46c7eb07f640c28fdc3ef23f53d0e1f78f42a5bb469435c92dd0d6552062a084d1258951e66228c49106a312aa39c22d0f0551be2f486430c8e134c8d286b8a8d70bbc11d4ccd8232333245ac565293a1ada2aad46b0e9621842af8555293a22d2a35c8612b71519e1a5898c851f173c147536d90d63cc275fc065046233822aac74b129621842af9531116a3afca7185550d7206049b654618fd60fec9a8545d86aa496492d83950462039403546cf8fd21b3a4e1c8611385510e3c380ed0f0550d68e182c6a5cf1404a8249ad809226b427352438fc6)))) (q (q (q (ReplayFast.packedGroup 6 0x524e0e98642a7db24d449b8c8c9a630d8469853c7aa4e01aa9d2c905280544be64a933b225d4d864b488671bad4d566288cab048e3a529a3c23100d53eee12f8d609e7b082c1c14f318fba1fa46558ca1042e281a772c33f15622aec67289a314723a54142812f06fd389e25e85049bdf1c349d24cf7a4021d144284aa98e8e29922b6d049133913463a887df278d0caea6c860e85331d246c18cc7092634aa14ac50d09da14fa11cc06b0c5e3cc20abc04b07fe576c19c93f921263c640ef815705de12e20abc04b04aa0ce41ff93f92126096411c81df00d6562425c81d10352055a11cc06700d2171c11c84f710f237bc29f42558cf6043a0a5c3ff009655b4150410f821e3cf2088c97d191d043e1ff804b0cf6043c67b87f50066044455481130232045c772832b08d63eec01f850b0bd60a646b193471baa0e4c477814b04560a5403584af09d209542b6853c853319ec087811115523b9419581131f7600fc285846b022e046402582991fd20cb4adf42998112169c138853d26aa13a403542558222045c089810f19ee1fd4019867b1dca061408c83ff00960954713832d063a0a649aa822100d600fc274855d0a16134426d4e279fd21264287845506aa252421e82bb058601ac01f84e91c4d095608b811902260ffc2f5803f044209548d384989dcb0ffc07281e51f2d15b629884db0b02168c2b644d1822217ac2858117023219ec02588ef11fa1344aa4853d0b4e26f49aa85c52855149e65a8ca719e232ba195d36119ed044602583ff0cf633dc293811106a63b9496380e502960cac9b0c7f50fe65082195c46b1f760caca9c822b052a01ac25784e907724ef42848e26a5f7142429e52c78cf60ffc9f64ee58cf60ffc07493610c4243642c7954a8a4f19ec1ff85271dca03a49b081df0c42552c095858f2bb1149e33d83ff0096149c0f592728a4f33dc3fa87f30cf60ffc02581d103be3e5c07292fb00d24b1c29394931bae5082a49c1d30e554b1e0e892fb258e54e427485c50a794b1e0e892fb03a61fb400e92c6a84717442e78c78a58f171429e8e330e553eee110835708d6508a67bc10f0cf60ffc0258cf7010e045c08a81df20623b947dd801d258d3eee67b867b07fe077c7cb804b021e04547dd81d1072212ca67bc67b07fe33dc9f6c1eb1f2d33de087867b07fe012c07480db01ca052c67b953927da1504284850b1fd204ac196949299ef00741108d0519ee0054ae8850f25894fb6a9c84e9272a01ac19995d6821f19ec1ff804b0fc24fb4aed810f1fd21444ae985430a8203a406d95390b5213b4a408d831ad604aa087c7e107fe012c9f6867b021e07440ef807f1f2e143407285430a82162497dd39525f601aaaedc25d065a0a822dcc5110b7214faaecc35921b1575eaea82a1095e0ed413855d58112021419682a1137a12baae9c3ff00963e5c2a1854103ca16249f0d39527c201aaae8c03f0256572e1108257053d570600d812aab73074424c55af91f223d4ad6cf2b04be4b0aad5c3d9068a031c1bf55a78cde2842ad2c7490fa61e02350c20b0d421cd43b7559d8b5216d4398540d814a0654674534f8fd219cc9a74f459e8a1e0292dc5d1192943a62358966a15f259437490049f230d541ca925b01d63dbe178806a9df3240c97f4201840223e447988ff11fa0f0c3d588ad102e43a400a4d9d8e923e42050c6f32842250c0508caf197a313465a8935110a1c1c384870b1b3a1b5478b8c83218a32747178c730b9e1ce461b833f14ca35445488b17183e42bc4bc832d180a11dc0f58ef8814350844a186f31b3a1c1c36a8f171c5e028465c8cad1896326ca298c8118e230d449a87390ca20f3419f91c113d6299406280d315ea2a4460189170c6a07ac3e380f7183a0ffc7b740a1a842367478b89430daa38bc38386f30d0225fc5b68baf17d631446598ca118ee50348458c87297230ec39c88350f86245c19f8af715ea38746dd88bb04f23a0c3b68e8f137e18d42709099042202848f6d1ed06f9566611e87ac9e2f1b5478b5597855e20425d6c85d175a2352acac2ed05e612d2ac8c2310f0552d600b94b481431b3473980a12431563e3ea91ba9dfb448c77e5537906e3a3ca9b8fb8ab1b210c42289b295d7005c009801515d54f963a493e4ab13077c77c55858f6a1eb2aabd4cb2aad560e4fc8636aaab1d243e787a8964f004c593488f911e5552abec1ff04d155ee1238286aadb424c0fb8270aac7312c1e68c34a9d726cc739898d29d60414183555f99de263473989e70552110c0b78422aabb1d545c642e385c60b1aaaac24d17b1554612f93dea9d726ec677810514ad45c67b88cb529d6326a7b8cf7122e2307aaa4c01b0a164d1aaa2cce1045a01aaaa1c93d0e723bda4eac03713a9550625884b726f64e5417981a508e954de27087c501164a1a662c7e11989054e25a81530961548651e8e94aa3b0fb40259494aa032eec8a28bb6a9df012c93554eb8f8e3072a71cc9f219230829abd11f26ad535664f8deb19514e1e3f69386a62f54bc98b8bf0a94308b414d54918fa61d24a6a4f9b87fe3e6a46fccb7186a111c62f480f91be316a406c80d101d52166588739193d519628684daa8af1f8414d5449861e00b2a1bc98714c914ce3a08532a86b1d3c1138782a8670fe49a848df9862111c654480d91be) (ReplayFast.packedGroup 6 0x25fca5a8acb0c5a4aec00a80170026010c3a888a117391a9e31692bb0e92005400b801300861a9c3e794c695471f1cab54a5b86fe0dec0ca82df14b518b63168015002e004c56e857115e118b600b8013002a18b4551801f218a2a7486387c102b22b745788021177a0f5c48b8afd15864f047f48f1915d63b845798acb1f5d18b600f90c5153a431c3e081590026005c00a8add15e200845de83d7122e2bd4672841115fa2b0c57b93c11fd23c6449c905706822bcc8968aeb0e7e3a1c806862d08ee2b2c4bf83c5296a00bc5958afb0ba22f42316c5cd2782224400f90c512f218b43798b0315962c9a896cfd31da62bec557873729752b7656e93c0a0af0f4412392aa9f97239c1a18345131a40e44ce889d0f313ebe245924b07893b9e33691d095d324ec5744b9987a22bd467282471fe211e423d834704f236148f28b989c8f2bd4672824707a22bf456187c10f32239c1d683a9037a1d043cf91131bd2040408291db19de44b417e4e399dce3cca54eca9d1606007c8628015002e004c021803d1fd219843259401245e35362e587f30a852a769e0801f218a005c00a801315ba2bc42b88a9d116e35049174a9d802a005c0098a9c95bb007c4bd90c4953b2b746a68a9c95bb007c8628159002a005c0098043007a3c642eb86f7159625fc4bd94b515e21f6c19c93f920a646d43d78e4707fe2bac551873522762af456e4d4d803e431400b8015002625fc4bd94b516562bc200fd5db002a005c00990c7003e00c4579401f802a004c00b8d4d003e010495d87bf278225f4578857115d600845de8e39160600f41ce8ee1048e0f246fb8ac715ba291482b48bd941a2afc14088bd17b13b9e5b193609daf27e431a4041802a005c0098d4d12061f740204e398cc6005c4828013002a38e42f48bd111ee17346a6801f278224dc4f183a312462ef489d8401067e431c4be8af11bf215c45578d5115d537ee5e68e949ae719cc7074d4d802a005c0098043007a14ae33c852a843f1b945da4159843e52d40098015002e193c0ac8043007a14aa10fc8b9002e005400994af0c9e087c0ac800d117235346fd8017002a004c48f8fe9008635cc38a86e52852187447b8fa49bf7087c0ac88ed1f4a4e626a6c8b902b2087c3278017002a004c5c08aaf1a9a1fd486393c12732248c010800d1fa60e8c4828bbd17a22bac89d8b03067e24dc6f6c5d71aa135360ac864f12512e069a78b80843f193c00a8017002600f47f48afb043e2c0c3298add1a9a37ea6cbc60706fd35360ac8015002e004c57d821f1606194c2018adc8a571fbc8e8421f82b2241400b864f00260054491891f1dae087c7f48f1928021fbc6a687e90fea4aec5579399218e38641f58571177a44ec2958aea95df17147d74159802a004c00b8159003e43144bf93c08e3b1b9430f4159a18a193c00a80170026010c01e871d02b22bec3288b031dae1f94555940109fa38cc2c88aef159638e2577c017002a004c47b897b12ca2bc20acc64f2bf61c7486280330c9e005400b8013008600f40ac8aab8b9614f20acc64f002a005c009815915ba1954581936f1dae2bbc71c41599556193c00a8017002600f47f4861b03d60562555caab0e2a50a2555c64f002a005c00980431fd22aac76b4aef95965002555d4011596365a38ec64f002a005c00980431bd9087e3278015002e004c021803d0f6a2bbc95d821f218a1ef4afe421f95de4aec3da864f002a005c0098043007a3fa4773801f0f6e1efc7e58aab0a82150c8fd84f9291a2bec10f8add0ca62c0c482871d1dad3b9e3278015002e004c02187b51bdb00f48e84aef8f6a193c00a8017002637b47738aee9bdb004c78c80151fd2005c021864f0f6a37b4581803d2bf619442a0801f15f61f0c27c8fca9bdb37b448487aeabfb4744a5a55fb802a005c0098043007a172c3ec8542abef0fdc494539f8cda1b948594acb91da004c00b801500863c644bf897b296a2bc4afb91b51c7e15c45958df915f62a8c7f98bbd15d62f4455785d106821ce45328af71596220444892bb1212242c3d68b0322761ed4328939e959723b44bf94b5002a005c009897b15e238fcafb8b2b17a22bec2e88bbd236a2a8c1a08ff30ae22bac6fc8aaf0e72299457b89f5163257ec579890d12162c0c95d86510dee4bdc4bc8477159557ee0098017002a010c7f4847d12f21bcc37b8b032bf3198432555f7802e0054009897f12f652d46808af0abeb17643a28a64abe71984289864aabe306b4378443b8b12163c3974435887623e421a55ef9a7e03ac89f55ed86a64d42af5c9090c82074c29a55e981a21832a49c35306ae35a49e99492a6834d043d755e7809a151296fcda12136045c9dc4db991d20f641be4cc7998e146412f87d512121d241e195511b722d0c1ae8b1525be51baa3bc8ed11e651daaf2c3f71eed578e2d98542abc30314074860d18ed577e9b7861eabbb152c4498808abb719e499855d98f8e245c690928688bb0fcc22e55d79262001c051934522fe166c2a855d38c3a25944b4859119f557463379158aadb0aac20e4d65971a02c46b254239206362a79ccf392846319aaa4cfe1189d3f167e28cbeaa4f3224649883d191938d671a8c78a7e32ae46e593f09e73508c79c516d92061f5c6c54e31a2da38c295bd2b70291536638485bf0e51)) (q (ReplayFast.packedGroup 6 0x23ecb03c8290b5e20bab02c8291062161c2b445ed8bda17ac03f560383aa0082b00c3e71b213e864a484951f413d1e3fa8f472c0230ea7a3c7f507f63d1ab00c6791421337666e8f5aa75f10e4a5b81a100d542ae33793af0c3e42acaffc0e100fd526e30e861f09ea438c9bd84389d0b116c742520b867e526a835c653241641aa6eec5ef1bb918c64a482c30c6157f6796932b105540ee3a0903aa70f179c2f2807f11f613e49c355fb8a1a54d6275853aa9a7300c32a8c80a98f1d4c28c93cfa9f61c34a0d95eb29f54d4e3e99352a75f4cf49d75353851a193c14b93dca1a303ac661c6e70c3d0a5e2f385e500fe08a4868428d8c9e51eca638909051a23ec47b88ff0bd617b403f8cc30fa608a49e790dd0f06013414b8543118e5082661c64f28f6531c661828ca1cf30244428c00a15f300c32b8c70998717b42f5807f11f6242466192c50f5e09640264cc38bda23fc47b87d919853d662c6887a9987508414bc46b1c5e259c9d993571bad0a36a3d8909298e193c32494fb03a61c341468021275a048c9a9949321ce1f644568cc307be0ad2146c2970fc2013432794c728f62424a7d864903a6006c058828d1eb24eeca10846b12de38cc38c853c852f193ca63947b121253ec32481d3003602c41468f5906b24eeca4992c511ea0134a698297072a42bca1054d38036531ca3d89090c9e53ec32481d327764b1402680b106b254d2149cdd70e650a369dd87d9245e524c96287ad009a0a4c14693e2a7771d243e994929eb3006c00c947b1212193ca63864929f6074c9dd804d29a61f4caab95fb0b223d62afdc0b106b251b2aabc2f10469534ea4987492589524e90f8534a7770d641f9919b277621dc040c7d501014eeea3d89090c9e531c32494fb03a61d449dd87e10f514d4ea499352a0b323fc82c54c78a2651ea9e9d3d30a36008422a848f02f63af27e7c7510b0e4cac7e74dffa01e1afc6ff54bb83a649caa5ac8f3072552be2478436a80f123c01051ef866656fa8cdc25508d60fcc8cd83591baa0e4c06f80b105e208bc5b38d3f00d64f349c485931c5e4ad447a87e123de501c258832d051652363d583c31165501e0e3908119d947be25c84b3051647bc3d5519b88d60fcc8cd934b1662375c717519b88d600bc07793b30346466ca038d750faa3c92a03c46b07e6466c71788f511f22cc49a880ef1e4a359c6ba53d192fe326a9e3cc0907a631429a9c90911fe0d5c9e98648968717c42f7807e81070f4c60140818e924d42017c3f3005e017c2c885870b262d0c040846b07260884041532592fe32028a6c97f191d43664428cb4810300bc02f85910b262d0c6e083f30102096411087550412436443b8819264a508286cc7db06720a6a5a1c0e30bce188a041c07f0ea61794a324081810601fe03f8080810700bc2f2805f0b22161c3a9946480bf0fcc7f39395278d00be47e88f306ae0d643f08b4309d61f84479835906ae23f45a188ff00be020c3f0802f1b8221dc19c88f306b20d5c47e8b4311fe0fcc9ca946521b24f42041c7e1005e23cc1ac835711fa2d0c47c88ff07e634042758dc1229a21ec1788082a29b164c8a6408390f60ccc14d825d0a1a51943d483231165020604180810041453647c8e2ea1b312e40e39540805f00bc1ab88f311fe038c3a88b4309d61434a328fcf902e1ea202fc58728c900be3a887e11f9e4364479914d005e4d4c02f50d987e60e5486c911f278716443114fcf91e223fc2f385e52a6a08845a1405f87e64d2ca0390d910fe22847e7402f87e64d2c02f8e211baa4f0c47f8359005e13ac311543390b6172446953f98ae250849f9c8a11a814f069bd848f09694e660f5867b1f354d86485825f0fb613229acc46b14c119ae201866aa5a7422c6438f5d1a06274295dcc770d7e3252925cc730d7e3242917c8a9114e0082901c5cb0e5d3fae7f5864ca3f71bdc64951e5a1aa534c66b51d199f612ca8cac5111f9913263a8919483e724c45278a9f161a107c20e869112b607cc264857905aa405a8c7c751129238f289dcc9f0f8a3082170c2e105f13ae632a8eb8a25b31541a38c40a18f23b447b92d2a18b0f8c86650c391ee187430f84f51fd303ac0354f438cda42ca6a6c67b0096353278cc1011a162f349204f0783ee09a26d3c39112dd2f469b2954a977b3b8468d905697530fe402587ed045e50cc68290311c5a23cc1ac84ed16852e763fe8690966f241c7a14b27806e00e474a8b8296070ffc6d34afb842e1b9438e861d018a13748c74af3928a3ccc31786eb08ca25a2578c6f721852bae4788f072a9603a4901933c95bb4d3c9f94acb8e96217c4a089650f02163c5a04aaf98063dd460e4a61928225a43758fd48db723b470c46a78b2218721f2c3e518a104e61ca928d02710de630e861f0b221ec20acc461128a25a41bc81590c5b1b6c7a4437988c225144b389690b26010c1aa801906f23f5403591bd01664d621bcc065035629820acc461128a259c4b4859300860d5459b82e71c4201acaab81ab03f22982021c35508c225144b3896906f218bc43a81a1299608a45d4403d928243a2010d3c1002718b495d8a9d218e007c8628159002a005c0098043007a2b2c4bf897b296a2bc40108bbd07ae2b7457586a7155e1f1c10b8739122e2bdc70e876f09ba2ca256ec01f218a) (ReplayFast.packedGroup 6 0x1a440c684bf19d1118e4a293ad08c62d8c7108964a75b25a43778fd4a10f175c39c8f31867e085c843470592061c12089c113275933b60ea8cec9b87370c8e344058fea32e49148f3118450feeb1b87f12c6619bc49496330cde58dc3f8840507f65744a6d86d121c6532448f56398ce642d2b1bd6332c6221dc33794db080203b44945163a45e1eb2775d4db0da2458a3efc7df1dd558d61f78d76ac67374c0c15631a5063d22b17ccb3187632e46508d5118453eae28c8faaa5073c8c4a1862ca46324ac9f690fb292e18b63168f49001a25a433b9375250648c2b16c441086958ae21e8319058d4fb69f68cb312763252b14cc0b235630ca3bac8f7047651ac3ba4d499a923022a9dcc012a762ffab13cc71182231bc63691ab187d096612c8d60a6e7152c9b94fa58cde3e944915625868227daab4cc150dee308aa1ed43d2ad13f467e880ee9f630efc1de8fb1003209aab11c6e919f55886010811509261e6a0fac24103e9587e64585d118d9587664485d118d5586e60a85d11821586662085d71885585e64385d71929521ea438c76ac2b229446c452f8a5e23b49064f039892317460d8ab7180114be7818d3f0a5e387ab09c087010a22daacccc0f0682302a9d9ca2f1de5030e061807ea6db13fcacc420583422a9c21c8205058d046e6328341187500fe08d803ea4b7496c63b452f9e0621c429788591aa94ba621c8319280d46264818c31067e43fa7a2c47d29853c0e4b286e919f6259a5f4cc7d0dee322a53fd1891911166e25387908a5f1f8c434852f0b3623bc47a8921094e259a2cdc52f0fc621a43c182e91bae25944b788ed17d114be43487e311ba14bc7228b4111da3d1448f452f90d21f8c46e88ef11ea247c4b289670f2206b4035852f05de3c0a03bc59b055e287c53f80770dfa479a893d12715c5296623e8a58a41f1f949b64b578b260bc46ca887910f9037eb0995831fc60d4c1e38c2312f625fc6108c1d08d638fc6ea839311da2d5c19b8dd7139234fc43488cf1ace3d0406f8bc50e66483c1e04b579c7e23b41a9846b072637544c584b116ae078c9de8d3f0b8627249a088d91bae4ecc91792e8ac27560c1e381eb184625ec4bf8c21183a4c34a828869139138a671493491a7d584660d883d182d4ebe2c9911f275d4c369868dd6ab07302c1ec8bef03d63fd41e38c2312f625fc6108c1d27f6560c01085c3261a375cb08872ea61b11b498656118b8616d49918dd72891583e4b7849d299958363749448ab0707ac24991d10dd221bc4b288f911da3c529fdc33127f554160f583f508d635d425c9349066e34fc6eb89c8a89307ac33d8732a6831b944b752718ea249c2749d3410f51294e1ab944890cf1094529869490cb1f4c559403d88d63a4c01e8fd510ce219255bc101079e2adc75853e58a324f92793c46b1a7e21c446695051e4d3b263a48ec886b30d5c1ac807eaac303941f18394a92b037c03f546190ea5642a2bc8ef11e65182a24c8f906aa0d6499c84cf00fd4ee63a5885720554b660d19251896612e418982f890cb06ac1fb877910ca3c9a529ca2114a50d8e1b1807ea23316c40e980209e57560c4fb452984be1f6c7958f5b03a24b0c9dc875504be1f6c3d6936900420cbca4a94570a52549446b49258ce62492784ca3f0b5e20a273bc8d311aa170c51f94491055229645188a5004122ce00c8e9b223216cc45949278bda3672462cca11956314461188158792249a407c8571b2a21644198881102a229440c88a31142231446488c7004207340e3960d0926203c64f8ca91e1230e46278ca9193e071c0ea847709720f1c4938c211cee100465d4e7788ee327c6548c4f18720f1c4938c2107fe301c3dc92511cee53b407c92d91a1a2bf448b864f25c14b663dc8bab17ce062c9b3918109ba31d42f0865b1c4549466548c9f0f7228f45208a451c3a2b0c580936729aa245c26e84ff0c9e14ea493c33f1b52249c6844f098e6e313c65f892d18c635d461087bb0ebe2b0c25c83f71482415c65d492d86aa10f2407c8a11b2a217442b88a511460084b068493038e075446388c9110220cc23b880f194232ac628873709720f1c4968c65068e49446ba8c230f763c22928cc65078e31446558ca118764a0461183ff18123d04970933d27b2193c63b922d192924b645288a3280d203e45088591b2a217442b8815102e229445180212c1a124c407892d038e07540e688c9110220cc23b848f09720f1cb078f0125b249445868b07146626bc2088d9b12f225ecab0873713ea173435c9613080230dcb088c90ac273bfc6848c0b182a58463458d58aac30f1c6228c9d1a12100460b5251925a20ccab09251185d55861e3892d118e20cc4bd9561080230dc223895b0d763d02ab0c881106658443dd9560ac2324b44198c0b24a3111c92855618e6e5844ab0844716e5584655f8ac7117629146848efea5b30f1c62c8c3d184e25ec630840108064b646078bf50f7636a41238ee4ac1f23240e384b9078e123c49681d5118e11dc6ba83f712f6307c6268f41048e4cf49ec8c731922327472585d118c2475e1a391d71fe1203e0e381d51192325c24784b918b6583c40783f712f6329a407c92d1066203c928c95b0d764942b07c3c7161a28cc4bd8ca707ee10046188b91183158360e381d52c17447c928560991ee))) (q (q (ReplayFast.packedGroup 6 0x17446328ff318ca316439b8403287219fc62f94630f6e222c6318923007a47c47ba8c3d1e022b0460750318fda40c2855c2111f6a46ba847c1eb07d212da846c0410ae2525a811c8e301aa47b27f5c359073124c62e889310d261a44aeb816d00ea15427eec3e709612a7619c85cb0fe6350446e885910d221c469f8d551e8207a42da81c9096a0c8454e46178c2e08a407942998e1e045caf940998faa0a6404c4fdb868a03341bf4fb591c22394474904e9f5f25fc6324fa18ea61d54a9c4f77a67a1872443c80d1022222444392249ec723dc47a84ed28c93d161a3898d13122674a04956c9df323dc47a85130cc24f3a772c6e3267a1c6ca834ed78cca4102767c0f312013abe95b860c9d4b24f4aaf4b63804a2d8a01ec52f007933de49e9362800b001467b48bd8f6e22f2746c3cf1dc937f6012940c95e31cfc5784de5926a3d126e8c5ed1fd5359e1ac8e8c977b1f045de4ccd8e7e57725e8c39d1f5d2e661ae8ccc970305ec908484b8f6e212a525c5ed2a45270e1a99560927f22848c745eb8bd6531a492c6e52315223e3db888e8bcf0d6c7d0435f86a643120c2cdd101c503ce2f2818481c70d74079407f81c601fa0bbc17700fd05c60b8807e82f705ec03f411f823e01fa06cc0d900fd037606e807e81b7036c03f4181830201fa060c0c100fd02de05b807e830b179c03f40b3816601fa079c35f00fd02f605e807e813f027c03f401b803603ca093c01b030903c600d812680330064078491b80320612091c0190245049600c81248257006409548df982a1afc60848b195d232b2430c5bf0a1e14ea42fc93f173120b607386e709f2189240bc6f9020e45d23f5d5db04011dee6478c9312fa32520d2d49f18e9066e0d2819b0c611de60878c0284034acc42f80150402215c3bc87e91eee19e47278daf123e4d3c48d877b1bea25f461a8c03189631c43d88c8e8ef73ce46498c4f18ea53b46038c851486040432986f71dad1de63f48e4f0cf21fa43bc84770402217c42b9077120a1deca438929123654344be8df512ea30d46018c4b11be3a923d8c6bf1de91dee47688f31fba21843a5937b1a4a10e481b817717a11de63f4934f0ce613e4492908d0bc2013426a46ad98fa1efc60946a582421e6a2f8cdfd1f6601fa100c861272a0fdc10088631fba215c6c587eb0ef64b641cd4263905a31b2100c8f31fba218442b83f724aa23cc6b39457272a077625c8b810965038648688b080c33414a4a83948083292c7da8c62802b217c42b942110c64f6400a80190be242ac7a4401590c64f644a3874b002a01fc2f780610ace54cc855818312061f448819318802b2184020801506ae08a41fb92548083218c9ec80e1128e3f74430874b0f6205d4ae8818312061f4410089010d5a0104455938f0785005643193d91fba1d2c3bc88f10bc6060c3e886a50d62159440b8ecf2046098c33c81f7002a38b40ee8eae8d4b251c38587090d4a01060208fdb26311de643193d9128e3f7435b943b264e205c010826303063d8c3bc95d084c7098c77c477990c64f6487c80f081c3218c7ee81790ef2270c7a485e326ca3d8cae890ab01c2423c31849c390be215ca10481d952e4efc69e47799fba05e44a3886310c249644e18631103a1de435c8ddd0be201fa3bcc863138620647ee817910c24964318894706aa0c647128021293a379445a85b11da23924994877929963c1c1fb877b0f5a243a4e1c74b138656da1b1c36106c558ce0f5867b0e5536de01088ab1b6d4ed63308dee80b34ed402c8c34a76b0d0419f8c5f189602c6245894508b64ad49d6896680b350849da8c4b196a0cf48c6846b072603145b388f711da250465c963312de0bc4058887b00b21644077c66d0c3902c623588730c5e08bc0f491d1097212449d44059867a0e4c1788cad1e4a21ec2c68059289203ba02ccc9b1066082c19e80190162555c7ad8dcd194a330411e89b100b23512b19c46b07261aec3728dd718e20ba41158231044a12e460e8c9b03d61c9438d87c7180635941ed8f5f150a32025b3c46b1c5e259c0d5862f05e22d9c6aa53b5867a0d1c19f8c5f186a116c4a28dd51c5e259c9da8392a9cf3ad448b54c980ca37e4317822d0fda23d43c153ad8b2612cc25881a705da01aa9bbc7c7261d46ee235919b12cd44161bf860f20262d3a101c8ef11fa0f04101921aa03303948c64bd189da01fa5c0c31327512abe3a487d5233646ea1fec0e92209043e838810f191e060c1fe901918950ff60878c8f20e2060c2018b8119360ff461a8ca50bc619fc0968bd1155e33d619f873707921eec8234bd1821e323c838818307fa30d419f84031702326c65c8ca5025a28f455f8aaf048e0f243dd8cf487fb178c2018bd107fa03a42338e04a28f091c1e487bb228d043e8388ca508061b3c64d8737021e19fc49487b523e2312c0968aaf0792091c19f81331972320449b85d714ca28f455f8cf5875225cc5ec410f880630d450186cf021e00f601e9388821f41c465284030d9e326c39b867f12521ed465c8a03120a320437b85d711da47c46258c35021e3074123893717be2d8465b81eb15d631c435f915f18be0d1c23e937725da28f455f889d260233d46e7515f88aa36b49db93a9097133d607b8107020a18aca7391db018a0d248af8ea099d305a467a4b638d26) (ReplayFast.packedGroup 6 0x1ee49fc8caa9a27344c18c86b30d6e16b40104d1382fe344a73ec935110a4982710c8ff0c39369e3e08ae91cf91bbe23581dd0725185e4a58f491206178c480447388e611c671084710ddd11ce30b8da70c5e03ac23986230efe13cc7f54da7a55e40147ba8da70f0d3dd63a78f74a55f185c311900589f640144b746ef8dde38843178231255e0e6447e835909e61e1a957ce2104621bbc317861b0f0e4abc7ba4da1921236843348117277653eaaa6c62f12dd346e68d8d088f0b1e143c488f50e9e1d3443c886d08b205dcb1552a19cc64a845255549835210d22c4c06b267a1ca42c4861caa6b13fc967545b956a27d4a2d833f189153a619094e8aa67175c93c552791f608240795233848e48cc3af552383c60082a76c2b917e20f3c612549f97f6034c634549d8ea6047a8eed43904c2311462493630cde311c85a804d181a1eec62888910b9614ac8ee84ff09ba3beaa49d5e3116d34de2eb86f901fe18d2266c04b2b96172c33d8d370a8a133406d950902b94c7e2859534a4431c3498f4fe1921a1c3c9104fa98b6622da184c79d06121e5a504c33914113c3e99e918a9413172c7d4492fa2f64cf2130c94f04c228222e3d33d22b909864ab85c71d023c3c4a78261232219bc4979549216a20f4b0881df19463f14a47918f1fc1523e3dd833f042e0dec51a8a2f158633944a8c75f12e63422130cf0f28723c3ca7687ef04c23cfc7f042618b8e09844a781832a4e17444ab89511d023c3ca3a91932a9151d619f8de72535171e787894f0b8e3b0c76f53bd921252729a4c6bf051d4b26386870f004148f6453949ea3c71c4c38880209cb723547ce88b6925f484c64c892f1e1e253c7408e5b29da48f413081832a4e587435f92c91fc2034c8f18b0513d62a0c80786110c9e137485a85cb009a4772964d18f1e1d48f672d8f0f0cde42d402688331aba1fbc2e5852b057a16cc46951e3a3263c3a72dd4391e1d353e19b933c999748bc91e8cca9a2f1c343878ccba45e008419888d48b8f253c2e34aa986922aa25eac909171a1922089c909171a506c32181170226524a5c6c90911f6332c2f645bda45e235a1dcd395093a16f20efc1df0772282676f85c792f63f121fec67b23990ee6504943928e90986637883d18d5077e50494751842077c61c83d704c1077e6108a0928ea077caa483d104c350e476f41dfa8ea0f1c50494391dbe32c44198fc50772077c08a92c903d64fea0efc91506be321493183530842242c65483bb047a26c455f8dbb04c202140ef826b096607dc9ca839707fa171c0628c7524f6345c7504261922a0eec1a99269259209841888b8d02a623642e39394922b1244249802088430d4caa6435f921a4ef41af43b9a8ea2824a1c8edf24c60ee45a89475291e24521dcd4750b823f1487d8a0928723b7c9318353106603dc08c948f1cb63214a4f917b11a623b41dc8ca900664d24a1595270396337c631842124f61b8ca2444218bae1bdc76f9263193e32c4420883f290a2da45f38bab24822bc4548850114ca2f542208420922b3214a3a85c11f8a43ec1e394391dbe0d4ca428cb11066527c46988d919521d6c01995270dee175c48a823d077611dc24e92ed12f2478c58c8c7524f62a1c48e8d178d76512248ac3c713622afc48a8dbb03d6512433d8d4f0d76056c68b8c749cb73214a3a85c11f8a43ec1e394391dbe0d4c419948f293e234c46c8e5b0eb600cc11e9527077a1bdc23b849d12f2478c58c8c750f1e45d2a47c5b52af1396ea3a85c11dbe32c4419949f11a600cc654952713622b144fc89152481282672d9549141253b4b0883db1dbe464ca3a4fe1a91e30ba504ce5b2a92308460383db1dbe0f5461c8a0928e9396e72d8c21079e301a72dd611079e53b25eac3c7096607ac72d961129da0f3c1ed8fe117aa3b7aa76cc01107a2ff272dcc21180e0f6c1e78edf2a922f565ea8bc51cb5531e9ca84b3096207a4a5ec33700d510861a7834d14c6293447488e3202e262434b88010a96435421054a5868e0f449bb549f8fb248f20e5d49f0396246aa4fc0b90396049a80fc8ef203d527632c851b0c854b0e96183bca8cb1994664546387d256f2a2bc7db24c950360f58b02a71f0cdcaca88dca3ef486430590a723ed4e261f58928a6c719bc6ab532983a20492993cfb700fd316e9098c5aa63319dc73152d983ee08ca75dcebb157513460c284d0a567144c2f4870729f5484668488e70ebd316e9088c5b22a24aca908cc5f28722fd4908818318ae314c2978c630d7e316c6ae920d18aa241c6328c3d1dea579461352b398c625f463252558fd238aa912c7e3123d484656e8c5a9eeb1d3403f4c5b9eea316462d9211244a495461e866f216a303ca1c92b3184e4ade3f795f6a5670f24123866f294a3a5451e920d11e233d292ad1911ee948966ae921198b6518c6318f750cde31641d1857121f2309c78091ed12463e941e3840111ee2bec60751ed8dca19bc47888ed2ba543e670c83f727113dd67ba803118793dd67ba818318ca3fcc62d8c5717ea31946298c5921f2518c631857118ba47b4613881f2bb6303a8f6c57107ee4e2490350f9873a174462c87370a5e318c35f918f184e3c0487c89eb0c9e28bc85a94bd2415463e1fb8b52a1f3309c78080d313d64316541860c9eeb060c6298c5b18ae)) (q (ReplayFast.packedGroup 6 0x48a96ac35328954a0635d8624a38b14142cc859d0d21457e39e912f869a27aa880c997136627a44c684bf23d5065648582b52ab20efa0c8c191032a0522865c0dd0c41427e00e87591cfd2e1653f8bfd188a54a463d403d840202fc1fb867913c6484c1d18e19030623b401e8f391e8e294c5f28bed18b62e147d2c6f70222324a5c2d4c1068e02fc23e8bed1f4a25f464f8ca903fa2e127d2c10f0ef2194c6c54a539e924cea100d5e51e92080236dc77918e2323c62587b119010806100923122a21fa405f877b1b462f249098f3921ea1b6c4be8a528db7308465b8c391962528c62742018fd21b6c7a486792426247c10088ed1f49294e3bc8c71189632043d88c348db71d2c3f483f71a0a427c10087830f0208c427b84ed14a64e5436d806aa13f1fa4a114fa58e961e0c7d287809f83171427b85449f1f3e3c6334fa596f213dc2768e7e9e133c244174d8b983a300c6258ab719012f263f48dae95d725241b18900940f240c3ee8d8a8aab0d4c2aa83588db75254552440599ea2afa1b2c83312b504ce0f193c0817f484c6558c23080a32843dd87370cf202fc3f78cb902660d9461d8d9918a2091c9ac8cbf108e1b6c70c83f713c623cc6438f4718b601041a38aeb030631dc92d8c95225e1afc4f58b0d12b62ac42208bc9140d2bae5758c0902a228f470e8a650ed6585c26e94da9e8f19e470c88f307ee3d549db845522be4a34552892d295e07ac549910100421b44a6c41cd839a246a36dc365187619e436d4365817e1fbc09986790ae20e8c6288cb9080a32849098cab184632fc1b2909e817f484c65586792bee393c9c48c3b181201346288c230f163d1c2048fa5213e1fbcad3852b1f8231dc27f80bf1941427e65f83671f8250c27d2c52f1c7204ca7a3cf47197e14bc2b881329e8f316c6288c231e8e3f04650928106ca20cc65c94550fde569ca0092e285d7393c20181eb096e12cca0882eb00d606b40d487330a7248da7a3cc510792091c1b3811b18b6054451e88bb1f822e446504e7f905220bc2d78568801b00340c14497886e125c24a80209ad719e47f686ad8cf2484c48f890524d50f9604480850e290c4e35692da826732cc1f28c3b02662c3455a90cb1972271418943e587ca481a508c4ff1cfd0f960998b0d133632cc65c8903120e32ac628935b06273d1c6114133996632e40869231062631dc3378d6b19421ce41f28cbf10ee04cc5088903120e24146558c510f6e576c611875f2bee2afca8c8e1d2c2e4a1ca278dab84163d5462d4a1182660c4cab08c76826735ac1f28cbf1966328465c831318ee19bc61d919118a204cc60483cb1422248c2008c23271a484ca184a119ad60f9443b831318ee19bc61d8a112a3246449188903120a32acb0b87f529c904ce6b583e510ee0c4c63b866f18762844a8c919118a20cfc91881332c2e1fd4b1743e5996632e46b58ca1106a0c4c63b8dab187647b43378a110f6a1b9449195d71f4a0f1c1f288f70e3a187406284dd1f722aec51c91c506fd36ae1898c770cde43e46b5c31315ba31da194c0ff01f63362189c3131ad632fc2fa925b06510f9662d834707ca046a194ccb3197248c46d59151194220d41944dab8f6a45443fa8cb319421ce465c88352462308c0188c511e6219e487c8c3a862732cc65c9231106e36ac4ad8313080b1fa433c8fc12bee30ea189c5f51e92496c6598cb9106e48c4650831306531ce4aed8679184657dc49487c518760fac7988c50862717d47a4925b24621f7465587f506260fac1fb94e4862711042fa8f4924b61fd46118679197232cc3ee8cab129e48c490493dd1812013418983290962101470c8d99154a0e4c4768c5115264a348d58347125a316a202d23118765394223848b18b50ca633c92090fea308c65c8cb31b5617d492d87dd19561ed46508c95129e2fac5d7810d24621294194909f120a278c61d94e5080a085c1ea83bd1c3a08f445e509f929e2fb4329909f09ba14f427f92d5157e38746dd9536a13f4fc471b432983d2078c2e285bf00d60ca40104313897212cc928831300d20194378872d213e1cca9eec1eb097212cc928831300d2019437894f52892427ea008f0383aa16fc38a4dab8bea1afc7a48c94821b484c0864d6bac6232fa59fcb892ab62a42446c67327ba13e407981f71c590546643941d18a104360a8810d257914de47d85ed0f521eac28d888c82a332e4086d55f1de2240c78187790a6e32dcb1895cb2a16312c08681511902040437b85d70c6a2a6452289211b160f1c84f90251462317c23b8b3e82a336fc6d58ef12abe22040a88d6a9b57557c6d5410d9de2240caaf810caa17557c6d145379e06557caee85372a16427c6d1894f2c223d243bd561198961de435f8ef51b5e37d2af1ca8304f24902a85cef11206557c6c54f03910a3c0ca8550e789fe3d92781d6312b96221477889032abe24846c58da3123e374c201909f0c9e439caee85371e0641e463f4f038ba2312437b8ef51e061aec95a55ddaabe3bc44818d8eabaf25147d255cb991e2214646432b9c3a36ec195876eab6f175c1e5833f24f155b65e68d0aaa17542c6585537a01e03240689536aac319bc70c52bda57a32aaaafc7dd1de232e495e87dd195507f60fe8ca89c73250471c52af888e4a6a802c4e10edd3fae3ae89111fbe) (ReplayFast.packedGroup 6 0x24cc5d38b6519223134653903d02d205ac80b8f45108633323b1c5cb11a51d0e08888bb1922305493e8c888d1704445b28ba707f6293480d8d590556059c6744423994e175c8914305949a40f43ff90170845044608894f48603487c676411182222b741828111060219bc45d868b124610044be8e1b19351a2e088866f1176111c1a0830506fa03148ac9191060229345848933129e23bc47888ed0c3e1884a6086bb08fa256c80d883304c20a94784430582224644180894f29820f2c4be8778860304449b1866f07f6293445d8933088e0d041b39191216a50e42688d4b06fa082c06291590e862e443458c89060a2e5c77f8f2908fa0c0480d468b8cde1f8c91288ef11e2330c6704305a07640f464b93b919450c0645d91910cde42d4a1c84d106fa028c0c6820d018a082c6c98b09169e26343618a1b12b620cc421917306020c141d489af163225e43458a650e6a40ac33791591aba29fa3a1c8bb088e0d04268837d1a96364c1fd8a4d161224cc6068bef16f6306460a8f2908fa031c81d901b05a207b480b8cef0d8627ec4ad884d043913461b394ed181a0f2c5f741119e92484c45d8447068213443a18c69191204445fd92af1cba310c59b8c148223393c3f181108e87134445d83410e8631ac63690270fc6430461f8e4f1b5e2fdc79c83cb15d2352c637820b27711d0e45d8dbb0d7e17444be900d0e6a1d0c3bc92af238e312c59d8df48e87111c2e886bf0e8622ec3b1919318891d8e94d943917f91d0e58484471266256c41988bb1b761f8c3c0878309ba082c3058ef30c9e0f1c49444d1961224cc223894f09a22d646368b9b1916098cb0f895b0c0320f4426884f07f6293445d8933088e0d0480691af0e761d8c80b82b121524c42268c933088e0d044be873714ca3ce42688c69191e1804b0d86632169180645d8e1d042e1eec300838089a33ce445d844706820d9c2e88c710cc642d49118c111de60e041e483d5018a30fc8258bf687f70fec5e3841517c622ec31584d11a9658e45db821715ba2f4a315cbdf0b1725f45f544d1a3222efca1c83cb17650fee1fd8417882a2f8a1fdc3fb179e17445848417088e24cc4ad807100de01b4029804f00a20d045f5897d17be13445eb8ae914ca1cdc5e988510fc6430456c8daf1c9e2efc89b8ef51795134620b8beb12fa2f7c45d8dbb088e0d043eb8e4f1766397495791c7176e2efcb1a8bca87f717d445d818317d625f45ef83fb0fae034c7278bb2882f17d445d86bf179e10545f1818307f6034c5d9867d09a2105c5e944d18cfa22ec3ef8bb717220f245df87dd27110fee2fa818300e201bc0368053009e0144223834106fa0e041e383fb176619f494994b1042e1f7c5db43fb8bea060c48183d5255e2edc5df8dbd09a20fea20ac97b17d50dde27c866d0c42189447d86bb06ca1e1a17fc4c120f5069e2be857b12b505561568742829b0cc40f595bd096e447ca38412f80d2019437840bf82aa4cec05f8cab267a496c09795f1284207ac22a8c65068e053439a8737241e32820a6cc23048e02fc65e87c114ca28f455f8af7075a1e7448b80f70c56193c643814d02b504be99e8c7702aa04bc6558c950d76069c6438665029a0e6c1ca823506b223f42768d630f021c6c3f29250829b17b40d580db00d6163c2c2858b0a1614f426d814d11de19220d3c0bf197a308c3e08beb16da2ebc3288a85122e031442f8c6506aa0e520aac3c7184602fc65e83d718760f441ed81a7272a162c2c2858f035a04bc35d86e318ee02fc65e8c5118120bfc64a85d126760554a5f8235181207ac62880bf28424fec0f587e52af219ec29d911902b505560f5845508820d4c05f8cbf072257845438b0d12b650849fd826b058a055448a849d299a37620aac3bd077623bc08a81550f0e3f120d3cc23017e32f41e88c5107ae30ec1a983c7034e06ac03594210726308c05f8cbd07ae30ec1ed8c0901b608d43a6920e85ff19445a88c86834f308c05f81a7197904be05f8cbd1846447c2c9806b035604bc0d3c3c707ae30ec9f893a2825f10542c9806b034e06ac0c5911f10664cec05f8cbf195632f461187c10d7650843738c7724b60bfc19288cf066204bc4628c51048e0ddc32786510e6250046434377922e2bdc57e8dbb161237a4306895b0502082c1bb8c3b07ea0e6a462c0bf197a412c1f48c8709661944245891718ca2bdc584895b088e270c61d412f817e32f461187c11812013432b8d07122e30ec57b8afd15ea36ec6f48ac319ca182c30684dd025e3144228c35324cd04be1238287025e0eb429f88e7199d10562c9806b034e062ca8592f3267a0bfe88f80bf197a32fc35d8cab18461f0499d88331cb212d423b8beb175e31dc92d88c51812195c683891718762bdc57e8af5131636ec5848de915863394628860d12b6342412382db11ce0d1c1d787990f3a114407e812f05fe167c20a48c5906632fc6118cab2b7a0fd41f48c3b18a2231419f824710ae3bf4659550b817e2334a1054f5abb602faa72c4eb1cc61882745ce8b1d29528e7d9807ea8ab195c60452f3817e50827a9c7c11845374e6e987cf1ea5374e65c92f3197a374c05f4f53a7b20cdc4368f52a86302fc61183d719794fc61e3839507360d4c11793dd98a20f4461153b78f9e00ca9c6c7db00654b6e762851d03a6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c419800518ee456432c8783190e1cd4a1b4005804e26dc56c8e73041a41340668a65000a2d3a00ac1a7004e22ec0888013197a084c611905107f6265c4f489b7143e39cc93e8ca114fe32e464a93b7088e0d04a18837d041a2ebc52689330d9641340668a65169e17fc3a08cb3056232ac00a816f0362332a109ca7f002632e419c8111197a0d9c10983c707b252e46618c08842729fc0098cb9022232f40d3820b11762c2470e8933088e0d041be80c5067228243f98d411066424c4ad8c090d76034c63b83770cda3284312951f09ba48bc9b38caa83db282488f80bb8cda4732009c0bb12f6004c0888a7f196a07ac60f8b03081207b418e9399076a56e20f6c111183e0ffc53f8cb506724afa009c11114fe25ec05d81a7004e082c1fd8a63149a22ec58484470682085c10981ed078e0fa41be8c4d018a3ca423e818d203632740f58cb5174e24cc2e595790cf61f941b291cd06ee1bcc35d895b10662374198833700264f643878c911e721a4472b8579222907b608881a7017629fc4bd8cb5042e32740f588bb161224cc223834103da31341e4837d018a36bc2e595790cf61f941b291cd029a074c00941ed8222069c53f897b196a085c64e87e5088e24cc58480bb022229fc4bd8cb506ce10240f5894f0cf60d948e68915211e12cc19b9196817704444a79421022225ec60281ed01750b4642b89fa83db044422389331612069c1058217193a22ec1a08e5d18e60f541be80c506ed02ee088897b180a02ec4a783670812307c1688c4d079607b2168c3e71b2507b64bd8111180a22ec223834106fa034c8d18f79174e069c01383fb149a2c244998c4d1e5211f480d81ed05a20edc4ad842313661b2c4ff898d0d0a087439d8a6488472c242238933068204444bd88bb180a0df40698c73076e256c35d80c50d8632442f1933e876f307c16ec833141102ee0d38111161224cc2238597017625ec16e895b076e32449db938d15ce32721dbc111174e069c01383fb149a24cc22383410d8a1b0c1db841f26420b4481043b78d861b140888ba7034e0fec49983410d0a05ac1db8c1f0fce1f6c64e8ca7043226121dbcba7004e085c5a78c9d0f9e40ec65342dd8b8602ec4bd8111174e165c0438955076e3244211816705ba21343f28c9c8847069c01383fb14c6293449984470682107c9908975090211fc0f6856d0d250b760d382dd106604445d3802714fe0fec810868b195e4454452821711b20ce460f43b790664edc0198de304c102ee4bd85c3034e082c08888bb161224cc223894f06820d9c2048c05076e31cc0698e5d255e0df460f8c4d078e0ce414d88dd04be20cc462895b076a492c9da80ba876f044460285c3010e069c10583fb149a22ec5848933088e0d0420483b7189a3ca423e83cb02c6406c0f682d10c02108c64e8b91183e0ce470388dd11b620cc451922f12b632bc35d86b10fbd18062d88f9f0672013477343b78b86082c1b383b7183e085c64e84230e1216d43868c9111a6320c2eb8a6510be1cd4485921e8847170c4e18f9d0f120cdc27d933d1e8201aa1dbc5c3129e0ce41f388dd1f3e0a6c46d88c504be0edc45192212ade108c65741a7822222ec4998447129e0d041b384091de60e041e380c5166e33a40d38601180a0f2c06983d5189a31cc60f83390fce364c7ce8f9f0b86270e4368879267a3d02300c1a702220d04499844711763bcc1c080c5166e33a465e83c703d6180460f8daf079231349fd811500261f944998b0906cb170cabc94490b6a1aec1b288d28c0304440f581a7068224cc22388bb1de60e040628b3719d232f45d383c707f6293458483390fce2c0c6768477203635640c680a30c02004c4de832104ee528414d88d5195e088c41982a9055a256c2ff8c7301e64e9a2ffc0250d8e17fc4e189b28c0307ac6b18b02834f04441a08933088e22ec7798381018a2cdc67483c70812069c62683c90796307c602833903d612dc84086011ac70754abc4601980a07ac19c84b7137a4afa0d3c3411266044422388bb1de60e040628b3719d2327465e8ba7004a0f1c5848e1d034e307c1ea8c0503d6412c9fd8daf022a004c2e18d6328921ed435d928712b632bc41988a522f64f6499e86009b5f19ec0ad4d63822222ec1a08447070203144998ef3166e33a464e81a7183e0f54602904b197a2e9c01283c71612170c676833728921aec9ec933d12b618066488c731e721802676c1eb19b256f20d3c111068224cc22388bb1de60e040628b3719d2253c01283c707f629345848e1d06ce102419c8ced180a034c0678c731ac6364c2e18f9d11b620cc46288a31c96256c3b88477195e29940d3901b1ab20aa434286ca9b270ce448a88c51411358e70e87b5271a1f6c6488ca70e6e29943b785cd0bae137464186590c4133b659b8339088e22ec77983c71987330c0f595bd122a1fcc66c4ce9878e0d9c1eb83d912f6560ca5c8c090672412c66181eb2b7a245466c938d0fce1f6cb0b8ca11ff632aa66cc5c31f3a236c7cf960a999f0d9c1eb9583281a54ba661c339211d2d6608f80c2966f0444a414a7f8222253c45c942093f71d2ca2149c3a21a2992182c9330e8e211418248c589625044aa0485f994e108c6578a6510ae1cdc64e48518cca431a211cc910846320a3f1cba716ca33623efcad1149a) (ReplayFast.packedGroup 6 0x105c96e8be2882f044404a88f904e610545f3846b12ce217c47c8e28822304445ef8a070d090f0e275861c8223281c5f1801f012a0d54a4b811111f20cf4028807100a601bc027806d16ba09cc20b8be726fe264c9c08bc7051a339c5e785d126ee15543e78bd2822302541e18bbb06a62efc08883cf1765044604a811117c60f1c28343c3812a04445f183c711e60144038805300de013c036801f16ba248438293f729622f7c0868835078504461eb83d117760d4c5df409580a201c4029806f009e01b400f8b5d01260254088820b0a4252c439c861717c61f1c2388bdf106a338c70e8ae10c0111c63618be700a2014c036806f00e2013c29094b10c2e2f8c3e381110416007c13987c5177608dc11d946b07ae45143aa82f1141a282c6f48afd0eea25bc1fd864f0fa22ecc4238bc71ab6251423848478ca24b7c5e547d18cae1b945e347c58d862f9c028805300da01bc038804f0a4252c430b8be30f8e007c5ae87390222082c23587c520fe28346f48e1d15fa1db41fd883312de5414372828c8f8b0f6ca828bb28d87105c30bc01f00a2014c036806f00e2013c29094b10222082c30b868b0f8a3b0c5ef468b80a201c4029806f009e01b45ae8093012a41fc5068a0f1c3a2b8c9438be70a5e2f7c08688351185185e028807100a601bc027806d003e2d7429094b10e7204441058093012a185c3da87d717be043441a91271185185e1e38ea28a431d24290868b1d862f8c36188ed0c2d1b0e290827302221a2c76187490fa61ebc7e6922f115207dc7838be3082a2f9c0f184931c061ad6a2c82328d171f4c3a4827310be2f8c48187af111a0802290c2730a422f7c34582010d091a2e345807b17c51a2e290885e8c2f2fac4bd933317cd14862908ec317c514863a48111241e1f4c20a8be710d21e0428f85210c2e3944035461780ca07a46eb91cc873f0f5c10b87c715460e7c83f4111a4262f8c08887408c03230c4428bea8223484c5f18111177618045ef858b87ae0144038805300de013c036801f16ba43cca5882170f8e1ce483f8a0d141637a470e8afd0eda0fec419864f1e6611c6028807100a601bc027806d16ba1ce470e876f09ba22ec5e1949706823ba4827837f0b9a41145e343c380a201c4029806f009e01b400f8b5d012602543da87d1118652c48dc89c4822304445f1916d17be162c5f3846b2a7d0446088874085cb023c04883db0291044608880c505ca023c04883c308d60e4c1fa8bb3029227647098dbb15fe0fec5e987490d6a2f3c2388bc7122e17443da909488e303ac238954c87f71f1c48b43c3878e11ac1c942e582221d043458bcb1212193c488846b07260fd41ef828d0dca442428992db09d6292a088c415244e2f9a00fc6c30ae2007c5f39423082d007e00f899717bd007e00f811120be2f4a088c2e507862eec2b88be702221b0c3a882730992440c0ff82690ae22f9c36184c9047a22b450683fb17860d6c4a4875109164f2c5f5897b17c6185c1f58d9103973e340e542e587860b942b88be70d86044426490910d862284a19937a878722845dd857117ce1b0c3a8807100de01b4029804f00a224cca588985108e270c456823d0785270e50683fb1786252422c8b6e930b0144029806d00de01c402786c3126652c42b88be711e623e482984c91a6a134c11e8363115a2f0c0028a0c908f0144029806d00de01c402786c3126652c44508bbb0ae22f9c3a88847047a22b45068a6307f62f0c4a4843d1a6a058c2a388291b2a26140bc8909179e4cec5f58bcb0bae1bdc34b49859b2a05e47e748ad842e024c047827f07ae0f545f194391765211e361857117ce0f0e26481119206105a00fcbbb0d861d44139807100de01b4029804f00a22de44c294b1046e08eca3581fb03ee01a4178801f17be2284afe87ac803f15c45f386c30ea2024c04a88470f8a26045f189030f560f0c44088ad1186007c570811117862524a57493390ae24cc4e9498584e62de43618985132e274c5ef49978ae2162c5f349858ae22f9c361877f0c5624ce3a888a110523cb441588ed0b064cac82948c592fa53d2361c6c30fba2f8a42fc60117bd1f7e27586208e832fac365c97b17cd1a2e32a86510d151b0e5f587d90d4325fc5ef468b978e03a45d9468597c618064bf8bea8bff32fc3ad94d48af3188c26e86a08adb1d2cac8442386b2017a1dbd1130482373c2cf8504876b1d445d0437783c61c9cb0a436587ea56f218ec2bb08790c161f98dac85a30ccc03542b18cda23c4704421380d64cf470041a788c63c8a0b7c6612565004e2e587e509f2237419b932c800b24cc2238341161222ec08881a70416004c65e8213184650c493e837d19420314002906702dd001645d84470682004c109943106fa03140888cbd184649f465081a7041a414453f8cb9175e009c10583fb14c62c244998005056226cc8248a6505a2256c35f816e85a30c1488a42b18d0250c41be80c506ce1b0c4ad857906ee31dc92d94e10d2200563799578800b22ec22383410026084ca18837d018a044465e8c2324fa328453f8cb9034e082c5848933192a001400a895b0d8e05be1bb8c76802b210c1688cb2800b004c45d8111197a084c611927d194229fc65c8c95276e111c1a0943106fa03140d3820d20a22ebc013820b07f62c244998e73002a)) (q (ReplayFast.packedGroup 6 0x2ddc1ed87c1007200d401b803b1282245c5008afd15fe085c5618e13172e015c7069587028a2e8c5cf873501a6215ca078b8a92832ddc1ed8033171e193c32b8b8b26de25fc4bd8ba31756446c8da8b97170e0d0457d492192fe25ec5d18415175522b61f9858b0f2b1f9c117939510d613dc3c44057807200ec3de956480672ebc45689411726175c01c803700761bdc31d8a95158638345cf8033174e1ef43dc8ba3172e25ec3ca8baa806700ec01c89411726175c01b86f70c762a545618e0d173e00cc49087a10e6e015c4ff8b96924300ec01c89411726175c01b86f70c762a545618e0d173e22b4019878b1102222c5d18921172e1eecaed8b7a92431d2c3f592432772234c73b85c3129228fc4134057807600e44a08b930bae00dc37b863b152a2b0c7068b9f15322914019878b11ce1cdc5cb87eb12fa2e8c72790c116ee2e0c1d683c707960f3c4908b7f00ae2dea456c9411726175c019878b007200dc01d88ad174e261431d8a951586373c3ce879f172e1cfc4408b9f0fd62ebc4458763174522b64a08b930bae00cc4fd8b8b0ca2477c39f8737173e2e5c45689ff95962eaa4fdc9411726175c01c803700762ebc37b897b12fe18ec5d58ba3152a1b945da8ac31c1a2e7a4e1c97b175525064a08ba7175e270c5d5897f16562e8a4ebc97f1745270e4a08997915a2e9a4a0cbaf00661e2c4cb8ba3128200360c1866f0019265e313899383061b4433785cb29b20af24a0c97d175500ce0198ba712821fbc5d149858dee53d24a0c03b00721ed44c28b971b9e2b144fc8033174e00dc5d7897d175658c44a0498580661fa45d349419726175c37b863a90bf2e5c3da803516f645241ea914716ee47c45c140338f6a1e2c01c8037007624440198b930bae217c5cb8dcf158a27e4461c63b0dee2eba42fc7e510bd22b64bd8bae911b1d3c3a690ca910b245c75a913090bf2e8c4bf8bae908f0d24a3347d1986a58a461847c5802618cc1478a910d7a38746dd88bb0d0d157616182bb02f605cc2ae806a8f2b25043a593328eeb1fcc9324741a14e0414af14705991e14bc64846db92fa1b6a365d1fb19091b0e6208bf3187e310c06986530d431bdc9a4468b8d8e3ff220bc101075a0ebc47481c11d61008e009802322220122009c41717c6004caed8bb68d0b144c6d0462b91f617b40fb878288a7172422946178b863e7c39446018dc6461a2e3d38721650b9619c82e48b171fb4117839311fa148669c8358882f105c5f5447180960ffc0f5939924e6074c0e885c70666562220bc013176e25ec4bf8be717be10565048a9d073f21bc67d42e587fe4afa15cc17700d507ee47688f308b63ccc9d78968827f07ac1f3867b0fda4e640258f9713ae04547e0806b035206acaea80210b7e3fb4b1941118b62245204ac50f2516190c11085ec812308bc049408f90e62722038c7e719f901be6eb81e91a7e2722036d3592841014e94c822101e5014607184eb1c41004e04a8be300260f6c5d983c717d607ac33d897f12f62f7c5f3801fa61a4732009cbeb012a2f8c00f80130d95013e1ad9370803f2fac04a86a117c5004e5f5805100e2014c037804f00da004c5dd8e3f12822d7404a8be3003e2f5c8da8bc3177a2efc448957f179e23b447c88f712561f040478091231a0f7c04980c5041641fc5058a130822351c70989b1047a0ef41e0847701ee25e409f86f30dee2ecc76b8bca81270d4c235944a802701b4037805100e2013c029801f17ae02545f187c104e6024c047836702222bdc57e8af515fe37a413c8e13050e41fca8081fb04162efc04a8be306ce2fac036806f00a201c40278053003e2f5c91a91b5179e2f0c00982b917960e7c5d982e5018a034c89f8bc6873f007c332839e8573175c7b287952019004e434809517c6193c15c8bb3082a2f2c3288013178d105604a8be305722ecc327801f073f046443485cb0fca37bc81a907d17290ae632a86571796446c5e34111812a2f8c1b38beb00da01bc0288071009e014c00f8bd70f8209cc48b864f165615c48da8bcf16ba2f0c1a08bbd177e044483f9501041637e443488f5046f1f943c1411197d601b4037805100e2013c029801f17ae02545f187c1011e02445068a0b14262ba46a38e130b9a175c2e88e8717962f1c27f890d227e519432480c5176603dc09f4095812a2f9c8a8867902222f2c48282371c322eea11bc679012a2f9c8a881111796241449183c7003e0144029806d00de01c402794b117ae14bc5ef87bf042e15c4345411197d602545f3801f001a2f3c49b806d00de0144038804f00a62f5ca5887370a5e2f7c3df85d7074615c45df8b5d21f220d47988bba812b18ac8c78bbb012a04420fdc06d00de0144038804f00a6007c5eb8093011e0f24abd411180da01bc0288071009e014c00f8bd7011e02443f794391aba368c5d982b917962efc08082471d1502565dd806d00de0144038804f00a6007c5eb864f07462efc1e48247287235747078bb3179623c43298101178e3a5456e8a3d19ea52c200fc11117760254028807100a601bc027806d003e2d74139921317c6105c5ef841529620e7c5f3858b03f608da20ac41717be484c5f1841510d21d0220ac41717be1f3c088921317c6025447c88fd04e641840fd823300d210545a08be6882f484c34241118222) (ReplayFast.packedGroup 6 0x114c2e280a103c21f7ca2485850b2619ec0f593ff0e6201a409588d30a76567488c871502b6082445084d71f8e007499c4209870e0e4416496130a1a1e943d3820901b504ae1fa801f08a61714a2486e303d619ec39886bb01be09543da87e5118603140ad81d32b8204ac6b349c3914a232c0ea84b681430fd43ef801f08a617140f5867b0e6251242c986e30d76037c12a84550966123c01085b511a61ed43f280a1132f0314461c8c3150a248663a897b18ed230e643897b1909028659880a088a719ec9ca80e900da07ac1fa947f0b9647340f0812f06aa50aa036c67b03d6244403684532af24e5474c942081430d541cd815b251a504c21e406d87ea2444384870b00421f7c461806d0141230e1fa87090e1600849e287df8cf607ac2e5814d23990ff600f87de81d303a4a20401f88d609541fa81eb0cf6007c47c83fc88a71714369872a81bf037c1e884530cf6007c3efcc4f12f63142229c0df07a223e4628897b12fe313c71f8c4a87fb38fc1fe40df84aa037a1fec96703db12e4176925083c319ec0f591cd262612cc09a908103aa1c52074c35911fe03a43ef414583d60fd439681e128921c342e28021272a2d6a09ac5cb26260534964401f83d609541fa801f0ddd018635d89c8807707ac1fe40398b96350491781e303da00de0e48730806b0d64030403380662eac09a8996806700d40a28135174e1b945d7803312de21a44eb4033806a05140198b9b175e04d45d38cfb2266275a01ac135174e2ebc4eb81450dca00e401b896f19f600d45bd803308a62e6a01cc03516f62e5c09a8ba70f8610545d140379066051437292b5170e24845bf83411e2e2e4c7e98b9f172e270c5488af7140200e40a28135174e00dc01d861d0b9a230c9b74039806a2dec0a28b970dca3f4c5cf8f17172624ec4908b7f256a2e1c1a0883300722e0c0198b9b04be1ce426e8591236233ec2eb8969171e23d46b04a01828a04d45d3864f0ce2245c1ec8b7693871ce449d81451c3a29947dc85cd0bae13748838b8e80731ce409a8ba7028a00e401b83cd075a28f45228e1d14ca2c047dc85cd122e1374ae64921806a2dec0a286e500662e6c01789c8806b051437292b5170e2e5c7e98b9f0e7204d45d38039006a1f1c4e18b7707b624845bf89c908d638bc4198baf11f22804142820b244e03ac69f89d6940300e401b8a0d14163874672876d2602082c96a8b82924304d45d383db172e1f1c0a28039006a0d0410b892114022834327865526de377a4e1cb97026a2e9c3e381450dca4ad45c38fd3173e1ce478b8b93127619c44e18b7f07ae0d0410b892121fa28324e1c1450dca19c40f587331fa62724074950507ea4d2c7ac4921972e04d45d387c72291221628987e107ce3eec66e8e9b2939051609a8ba7028a2dec4908bae90bf144c3308542828b05143da8135174e1f1c5cb87c9174600cc5cd8749175e483c4bd8bab10d233ec2e5896f11ba1e7e19b8dd68cd7242c78a922f27550d7e3a48555241e3afca154145975e2e2c09a8ba7028a2e3c32885cf110a25fc4bd83c707a20f6c1eb8ba317562e0c5bb8b7f203211ac0f59505261a55320a2c135174e00cc5cd8909028a0f441ed83d717062ddc5bf811906be4a94044851b04ca37420a2c033173624245d78b8b026a2e9c0a2897f122e2e8c32786570a261f645bb81eb0b963e64abc82990bd647349dd8e32828b2e2c01c803515ee2bf457f8de91c260a141058145170619ac5bf91490f3e2ddc0198b9b12122ebc09a8ba7168e2e1c002897f175643cc5d1479f826a2e9c01a80370cae45ba335c145170600d401c8afd1bd20a141058baf026a2e9c04989c2828b00d401c8afd1bd20a14143832515fe384c57a8ce5175e04d40198b9b006e4c0474a83ad075e2e1c5bf833d08ee11540a2828d07ea485a0a2c20b170e115401a80370732469c062814516ed0fbe28987e1171a336a089c7e10a2619a408941358066484c5cd40578cc6355a019c05700662e3c09a879f172e1eec6df8b7a826b00cc5c78057026a1cdc5e48b96826b015c0198b8f2b0e2b1c4d1879f026a0fbc5bd885f22920f543358b7687df04d4ac38ac7148a015c0198b8f1aee0f1c1f78b26826b00cc5c780571b7e015c5bf9587158e00cc5c78b7b026a2e0c3338d98826b00cc5c78057026a2ddc52289a3007200d401b83cf075a0a141a38daa8f3f015c0198bc9171d015e5d38baf13ae015c5c1879f16ee0f4c5098b970fca284c5cb80390076283c5254a13807200ec3dc8dcf141f2b1c5228a0e8f3f015c5c1878b007200dc01d85cb0f3e1ed43e087b916f62e5c0258a13147e0ebc5208ac3149738345cf8acb138528fe23b940c94272e0c1e383cd20622dfa3cfc039006e1e7c5209301170e283c1e383cd07a22dfc5bd845504a5283e01b803926022e1c4bd8e9517562dfc503c9451c7d1e7e01c8035007637a45618e0d1b9e1e7c5cf8b971102215c46c88d3064a1f9c5bd83d1050d27fe3868ed693f724341f68b989283172c3f291d483c31c3c0f0405780ae25ec4bf8bab1746172c0f583e9261a512202bc033171e2ddc4908b7b07b625045bf80570cae2e2c4bf897b17462eac37295ef1391015e3e08039006a00ec48b8afd1bd22b0c14380571c1a373c3cf832517462e7c5cb888110ae26163f288d49283))) (q (q (ReplayFast.packedGroup 6 0x53d46368c7d04c63bd45ff840316a643d248cc1a70d59211e6a38ce524211ab61fb95db16a600f2316cacb149509464dd8a4a834f4d3c0d382510cde4ada128c1a72872094499e81a70cde42d419b804d0ad71fbc2e5852b1e6e16cc3564251834e19bc2328905120623c430e84dd04a231f463d8c2b287242d45fc8c13048e085c3dd8e8d219109460d3943911e219bc30f90e31206241c23281a7018a15ac2eb826d11da23cc85a804d04a230c45f88c0b02020f3c1238847148a0eb41d78f0108ee526a128c04d0bae1194483890309a209445ff81010c59094648384d108ca0cfc026808d0a5e4cec316810117de2ff410b873704a118b63168847953218ec27f852a8c5b119419f94f511da23cc51c8a4506fa0eac812844108ee10e462d456b834e19bc0468465120a241c48188f11912322c6169439216a134471a8c15048e211a136c6f32315069e9a781a7080247b41fb92290cde0f1c232890517da100c6a4810108ca0cfca7a890311e243d451f824712320eb20d3c66f1252069c9a787b523da53d413691ed011a1dec481890517da175ca7a80ed08ca43d4123827326761cdc3168a7f11161de41e7856a94ff54545ec462d88ca47b448190f5048e09cc33794f511da23c44b9847d17b2316c55f8f4719ea48a22b5c90517da023499d846511da49e48eb833f18b63d1c91441a7a3da53d451f866f266103b67d28bec811b53d44828903011a03b40d3866f0ad618b49988a3f983a25f4610462d920624140468a3f01da15ac0d38ba721ea1194123866f29ea23c47a18bed1a9204041e7862d1e7e48a474a8919947a33d4136462d88ca240c482808d147e03b42b581a7174e23c47a18d49079e2fb408082b121ea091ca1d94db11da23cca8c8919285220cc43f870b00ca0bcc17680210c5a12c49fe922908ee316c74a8815147a327c53f8c9a974f19bca6d8e4f03d614c4399484799ea5482076c905120628fc07647e382020f3c1d740338066211a3e2c0330f89004e00987e2974700cc0099100865300cc00983289743004c01991f6973f00cc0098f44910f004c01988869737004c0199372939f00cc00989ce96c700cc0098b62973300cc009910480ef00cc0098076972f004c01991e4969f004c0198b4e83e700cc00981f2972b00cc0098e46972700cc0098dfc971f004c0198fca971b00cc00991f494b7004c52d4b8b802600cc7524b878066004ca75409d8066004c04e4b83802656323b9c0130ee5275600989d4930f00cc4c34b7f80664042429c01310a52dee0198d1096ef004c01990988d9b004c3664b6b802600cc8c04a238066288a381c01300661c0a5aec013006650225adc0330026405a5a3c0332401130e019801309852d06019801320112cde01990488d0f00cc0098686811700cc009808a85b300cc00982d89537004c0198a9a80c7004c0198062965700cc0099128964f004c8ed4b038066425a57dc03320992b9e009803321612b8e019801321a92b860098033204126560198994801700cc0054991806626424c4c03313112b660098033205d2636019898c959700cc6774ab78066004c66b499d8066004c4ce49bb802600cc4dd49998066004c4cc49b58066004c4da49b7802626da02ec01300b926ce00989b2953b004c6794a4b802639ca4c9c033200d1fc600990388d8700cc0098e5686f3004c68c40ed920a240c04688ed11e21fc430e861f21760de4076892907ee100c871437991da2414481808d11e21fc430e861f272e42ec361963110ee0de41788f552872438a3f8c905120619cc04646c3920a240c9a7808c8c5b164403582f305e20fdca5a456b920a240c2b587f1132515aea1c890512060234a6d8a3f11e250ec8e7804d0a5511964828907120615ac627846525060232232d4f508ca316c49c89070ad6313c2978c4b120a23b4b0c85711bf2312462286792bb643e46068c251e023542232c9070ad6313c316846511da454a316c9070ad6313c0ac8c2521fe53d42978c4b11162414620890311da07ec316845b08ee310cb0c8fd519fe24dc37b8c451d0225e458c95db28b515ae361934f1496241c4628c4b0d8619bc47891dd1b2a1b9c30f81a30ad5292e48388c518961b0c482890311de292c92a85cb23ba234c45182bc9497241c46287ef18951b0ea7a8907120a240c0c1897d0d86312c8c78c248d871b6ca1c87ef0b961b0c27f8f92947f1b440464a1388aa52ba507cc1f193a329c4b68cae9403252492e8585213d275e3ec8ef8938719ec8fc49a187824ca41de4997a67a3fa499f496ba67a19b486148c3a67a44f23efc5d70f4f1bdc55b46efa5723182229c7f30a750ff641885ad2c090e1eae7830fa4be54e20a2c455134101b6036801f9222007a09ac1eb0cd204d48e6401f803e19a41fa8145026a5082170cec704690b26819806a841319a496f851316d6506c3aa87f6825711ac377925103da23e44b540e9861e0b8206fd445190102fe48889171ee230741fd8c9a814319d4074406d803e2444a10801f08a61714a2485850b261b8c35d867b03d64ffc398806900da0ff406f825507ea028409588f511f2253490780bf0f6a270c415928d132e0e5a05fc3f50fbe1aec00f867b03d60954469853b114244647e3936b02b6007406280bf12f607866428a8518e904ae1fa806d003e) (ReplayFast.packedGroup 6 0x16c41e081d51379060e046900a82df05bc0c14bd78fd22f5a5efc08d20ed2f5e04691fe96a7502c90d4317862e55f20fbc1f704d50d5e8b284b280fb0d5c03e4ae590d62b92530c06b272a06ac5984a1994322ada488c0cd01aa18b2466d075164d23163e08b95122d2236108837a8ef7145479d41a387ce0614ad641538ef61b943278a6112de054c79281a32399054e372896f0c9e25a447b861d0b223a6469f806b05da054ca69897f190e19546044153a892457478181528ef71b943bd89690faf23dc9cf477b8dca193c0d4862f09f237ca3a1c8e706860d143b7800b2ae11c1627c940f11f62232356d1211a0119f647d861e899b22046f542bd81e6187a150c5110b82150a14fc4f500d5072e14f82e9054105664bd8c9482731fcc26640ed8272056407686ad185903b609c8c8f17ae03b462d891102721c1464984472bb6305415e8c89191e53d43b191931885056648887051926323c0768c5b29ea576c60a82bd191202349b195612322322c6168c43088e1d8a09cc08d11721dec903813914c232340768c5b17a6576c60a82bd191230b41a089c51aa22aec2e68a3902b219bc3318f3882b3576c60a82bd1912085c0468923078e100c1bf80c50e3a527a09cc08d240e04e464980ed18b6576c60a82bd185a1d0c1a08a3d118a323ca1c8bfb009a0f540ac87ef0b9635ac971415981da316ca7a95db182a46449b190de827311040768c5b2bb6305415e8c89011a2444382846b0ae230b46468217138a2aec51c8ef3078e0f54491867d17f503b6076877b02724dec0ac81cb094e2d4a3b1c73707930f24a4741cb90b6172476a4139827230b4aed8c15057a32245f181cb18861d8c41987d708ee20545eb47d783962f8c0ac87631b2a07a48ec885d1292576c0469275096a0c944668bdf0992322a3b1c13917c60564aed82bd17ce1f5c3b1848d05820e9a3ebcbe302b22294450848f03c6322c25a832517bd1d8e15e95db02b204e45f18be702660c945ef8c8b0fae1d8a5efc139185a576c60a81cb18860f2419f8be317be0af4644821717a61cdc1238281141a38748278a65219231a42e684dd0cde3dda099c8d90b861724099802097cf252403483370576427ca5541cb82b2252404683eb1b22122c0e593ca97c703b43bd4b2583d64b3209cc15912920af4aed8355011a0fdc22a8f55164a558409c4159811a05649038c2c82b3323415e8c8901da324caed8c1502b2323c5ef956b1562351ca7a808d1d86322c77089b1188608f41f5804e97bf576c60a82bd19121eec5ebcec31915056607688c5192503b6aed8c15057a322404689110e0a14bc0ac95d71e6638e46168c69191a085c4e28abb14724ad422d89631bae122c1768c4301da482c5fd4bd3a9ea48c499d8e391fe52f3e27f8f5084071d3c3a48202857b023415e920d191d0af60468dbd11720af21f8c35507e1093e4ce8d7d049d0c4e47488e31a8e09e418949338f9e24ca5e5c3cf1a112f1e84d8ec50a3a1f6445395ea978757bc9a04bbfa83e37925ddc2ab05522e6a5dbca6f236512be0e284ae976b090c13149a188fa2eba2d2ca751339150602e8a6e86bb0d744d044d781c6047c90d44d589f215042a285a509ae13549974bb3a51a20c25d7cd1b26b52eae54e89b314e6263428280f92699080e3a6950904052e9e1ab875512012e1603f861e94db1d44455883094871bb443784f52b41014e47f8052925311ac8cd91bb12de23e4376805e9233242c3d54907a68e5132482cb5b0849240e5a6922f25e2008246fc7e5216d1f463ac882e8f6f19646424465821a1192367c74d0e9e036a2b5c90b2aa1154e11083048a73496418c452ba87a325a232d0d9195d04be1e083bf047a04ba213c94b1686060435b43e58dde27aa1d2c8451086292a1c6cff5183e50b46264313874a18da175c1b102d90af656e820084c726344ce41a787220e34151411d932227a2074ca6d18d90236046846529ea2414483890311da069c79c80e90a5e15c46fc9231021a3a04aed803d04c6272cb13811d15861de4a9d83131c9e1ed415e92ed17d21d7cab442bd81d21194a7a847708fa07ec62d426381d214bc0d395db007a15c4086923111da37e4046846529ea2414483833f23122c147808c2b185a302c61a87b703f61bdc123812f88ee29fa08ec12d1d0227dc47587d113f228e45c2920b042e304cab4952881db100c0f595bf03d903a6131846511be091c1398919011a4cec48281a71e7253d447688ef0cf20af409684031c9e07aca1c86cf0ef21ed4076922911160cfc8d580e90a725124398812f07ca494417c811d2be212dca08858508ee109c53f882f193103a615e943903d6100c33c88df04e624640d38905120e23b44798df7246e4f547b982eb096e03a421f42bd8aa6098c23288df048e09cc48c808d29ea24144838903009a53b415e80ed24522fb46a481011bf654a215ec6790fde172c5a9852b0ad60af42d884ad0e61154e46f827304c62464046933b120a069c79c846529ea241c4818c671f1e30a419f83c90aa63da40268e75147a290c53289f90e6e18ec63584ff0a5608022a9d4390aa5237e0d388df2bb6304246fc08d11be576c60a48df9232069c046846529ea241448395db1816304c61088df1dea2fbca1c86da84c7246404681a708ca24144818c311916)) (q (ReplayFast.packedGroup 6 0x4c5c628833f01a632545e98749197e2f9c95d900f1f7a46a45418a8d18ca110413c89e10b96122448485131f322d344eb85350f5e13b42478f6d076a2e02244cc3b18ee302406994f5197a195c98b8c51190e4294969810112a61bd43568489136a297a5f3d4f528412f4e672865286c30d8473d4297886a10e447682968c2b48bc9bc40e781ce4fa214bd103058d039e07384f9292219b499e862481cf1f4c3a48e2b270e23c427c94911c5a0a5c96c92ff0c2a2f4c27c8879118e039caf34bd391ee37e430a8bdf284114861f985208447088c3ea92f4975703cc30e861f09ea57fc0354b8581e62e120e3c339096235d493281c7245d222649d8a65069e199a04bc09711122ada59dc7371b9e0c241274aed98a2141c046894f241a2bb2592c6930d22028c2a68549169d1c1633a8704960b24ec4fa8ad88a8321e48bd400798e617445744001800e00042a04a7f9abe2cda521c6611485294e0f583e308aa122c2594a43921a144c3ec8e9b0bd617b408f86488a4308bc290935094531b3c9f14925866e4f02356c33f060d087e2e5866d0dca1ccc492821f1cd61ab40f48e6300d63f245214a0b8fca13e433685cb0b8e1514116804c8b8f1f9427c866d0b964cf42e395e6940b152435e869093c727ec2f649cd87be17242e18915298d2686778888103d619ec4b1c5cb239a248e9918dd6923f0ce4adf48bd83d61b9433886011cd64e4c35648499292540a40ac98d14f91d863aa875301b6557200dc01b0fed19e61bf8a2f146e27ac6e587610c21043e33c8bdf021d1b6e3f785cb2872576c971804d1ad5043e33c94f50bea253c7a4810f03fa205491480310db5211e10b920a902b0234502803c821f3574aed92131676253c2fa881524523d2407685d114a653d4a60897d067e32940878c031936307410b87371bce482a40ac679011a28146ae803c81af059c06b899113991fd652a917e8a83150427347dd814606340b647c59b1a54a22c5c58b1b8213dc9ca46cb8bae1bdc97644d1985631fc6408c41182631f426889a08d0f08c46eb468392722024405854b0a9a152415582ad055219fc4f58a830d062a7436095e88d0724e45718ab70dfa4bb233fc939069e104c4c489790dfa2ada333cd2d13d62024405834d0a9a1524154862c8ca72a0c517902c8a5f262457189788a0f023433c8923080605bc33c83a3001909364c68a1a801b023433c8923078e247c3fa87e9242600345e994f50a5e38642b8810d0a0e093423b896318b63c0423e8c4b189251e46128c45181a36a48aa8b72849b14bc9098679001a2f4c046891f0fd21fd449183c71c3215c428387b529ea09346568c1d189630d47708247067e3bb2126c52f242619e40068bd3011a247c3f487f512460f1c70c85710a0e04343da824d1836312464c8c33108e091c10b881514162304140424d8a5e484c33c800d17a6023448f87e90fea248c1e38e190ae2141c0868e810f6a03b4a7a8653167230346058c1717de0cfc41a866712f24bb453f8b19162e17742ef824d049626bc56889892272333455b4667811a19e448f87e90fea305c41a8c0d18160cfc59c852f242600345e98923078e141c0868e810f6a03b4a7a86f70df6304c3338ab1145e26fc82e8d4509ba084433f92232c363a3c270945b14ca2eac5698abf20ce39f469d907500ed19fe37291e88ccf34b44f586891cf9194e29792130cf200345e9808d123e1fa43fa8923078e38642b885070ca62c145d78c448ca714bc9098679001a2f4c046891f0fd21fd449183c71c3215c4283810d1d021ed407694f5106a194c61289c5042e2ac455d84111a8e34b452a89a312f237ac4dc8e7d199a1bdc37e89990d121a0c2a68a772389194e29792130cf200345e9808d123e1fa43fa8923078e38642b88507021a1ed4a7a8baf048e3c0453f89630de6123424792e10b7e0082283cc47192e30646528c3119460cfc10b89c51aa22aec2e6961f06a328e468a871c82df05bc0fec08d241905be5f38c7503fa05bc07685d10cce32dc5298bd7193e41e499889e319523084a678c3906a20e8c62743518e6e02341238a29067e299445e41fd97ce3d24aed8cbf0d9603b46428cb717ce294c63a8bd7193e0234610803d227630e41a88c070ca6034c1ea8507195207f433c867f189e0fac904812f01ee49045488e1d1b7622ec42486868cff0f54080833f17d1141e5f3803d187231d41a88c0701a630845eb8c9f01da3214a6e8cb72276194c65f86cb07aa1f1427f804d011a1f7433c9389258a520400e8e9286a332fc365840306a219fc2838403196e2f5c89d8cbf17ce294c64f8ca903fa29fc23b81eb164a459c25b467f86a219fc2018be7007a30e465b8bd7227632fc36594dd14a6327c0469071195207f439b89e514fe2afc23b920914ca0ef419f8c4e86a308f433f840317ce00f461c8c21197e1b2ca6e8a5317ae327c0468507241232a40fe8737048e313c1de804f08ee0d4462d417b82f610e266bcb1714c62c6454386c10c1a06343494cc3811a248a5f3cbe717d702346b94be78306301c5eb8c9f011a19bc8c895611b1e248c6278c390f6a0f1c200833f18422f9c642810124262fa665481fd0e6e48ca5f3c08d0cde248c2008c211b1e1ed4ab08c392322313c5eb8c9f0bc2484c65481fd080b1cdc202875e97c7) (ReplayFast.packedGroup 6 0x1cba061c2c3223e280205bc08d018602dc24d914e818733744a4808d1f661d5c2b1842d1062087c2d4866f174902de0188aed116a3f4c2478cdd01e602dc4a4808d06c62bac21e87350576206c4128beb0186060c461812897d74cec02184772bfe54e406e806b17d6169c99e808d0b2a1864a454beb9c222fac9148d492b6e2fb205bc949011a0d547d98455154a18c405b932696fb19bc39548b5929202342f190ed0bc6252466e88b50aca1b649b286b926f60aec10f843d11fa2df21b0c75906c132f692c8f9099470d6c4a49270992b3dfc0354c9382de043c5f24c91804a009c1c14c8f98b63182646d4f51979322e2a685490c59322619a82f498f30d4c1e08ee3243531a63ac91ac8eef3dd43bb94fc96a71d3c3a488ef0d9e54241f18b5298af0d144c64c4386aa3b42616c45506aa0e641ca83f3046930560e184b497f70f7c1a983bc9757349454b81cf033e246a5c2c1bd038245d24f1c9e31dad08764fe821c918f4a8489e43c381e60f0c5d5419581e60f0c5c241598b961f9446d4043992a010c651406f87d20d6c0ca404380de010c0ac8859918e23244378d3f19f61bac0f484b50e5e087e19080ed83aa16d4010404382b203b46488043185a282460a83d70b962164735896f2892110422d846f17f6087c62b8c690682195c72e88bb15ee245c1fd87b5191208e4620c8f51bf121660768c91008630b45048c1507ae172c03786bb0dca375c634846d066e23743da87e50fb232246458c41122e195c3288bfb18f207acabc88590969310639b8043185a085c0768c9107ae01bc4408af715fa3ed45618d070ebe2feca318c4293a3075424c48cf9f0a4f22038c33900e1216619092c88e43409489c80f906f115662e587e511a501be037815993a2324a037c06f191e056464488690fca4c220acc15900de323c2ae8c4110b2156439088cf09692166620806f191e05640768c91008630b4491896f1066216469f8c8d03d21ce425984b50e660f1c19c864f182a31f61fd87c7042e3a7a620c06f191e03b46488043185a110422d8cfb18ae1ba42e4886f11a623643da83390956305439983d7042e193c675455d8aba33ec37485c910de1cbc25588d88abb0e7c2ac8d3f119e3cd22acc5c926124f244689290873f248c4b78f411a7d0ae616082bb0aba00842ac917705710b4667d91d1096207a4168415981da32440218c2d02b227441e683d707b2324c6218c1517f6245464a914d0672170c46c839f123d05660768c91192a056464a8c7d08ee03b46488ce700de323c46c88db12462164434886f1a7e1ed464693ed191233ec0f48f410e661bcc3278c41122e305457a87db0822530c645406f80de3252673cc9500de172c6474cdd891a501a63ecc9518fa03b46488ca311a2233c984815898fb31f464a8ca380de323a63ec4a5093a03b46488339182a32546208c8902b2248c434896e988303b46488043185a085c3e3897b1926248c4b78733106621643278c8d07f61ce474f415992f6324a021c0ed192205640214be98926531a5e1c33907e612c23d1c84d1539162e54993ca85d30fcc2c54043992a010c037c0ed12fe3242021cc9300de024c6219359191a010c64480ed192211ac6478e3f2a0a46d447c935f17f6315c913839307e630545de8c8b05d20a345e1815285d3323c71f935f236a315c0768c91177a322c1e983fb18822bd2037cc93008611ac0768c91192a311c47c88ed00de25bc8bc8dd705d208ac112897f191e54145f48c4307be27346b2932311ba0f043d1921a80df32540768c91229a0bc40218c4712ba23b4a82806f17d234fcaab8bc5188607a41ef89cd27f60d749648f40988f4d648748e2f05e235525f4c20b26b232340218c890e7211ac0768c911c7e54148da935f17f6315c1e9806f182a2ef46458be918833394aa989d718f12fa63e38ab115ea0fec3b6883326820a32037c46b1aea08ac0374043a6b232340768c911bf223e49af80430462375c4e488692299010e0218c5708d603b464880930726310c1f98c15177a322c879914c811f01ac6eb808e97cf3b1428e913d0e1e3e225e9c5c528912e061a9805f0dc6273405091870e52078c5c0849f1752428412b890d024a0eea5d4c0f31bb62e1215ec22107220af25c0c35300be0ce42588393122a0884a6680f30d4d02860f586710c024e540504a2984f2551a117c7ed045e28a4af68ba894bf12ac256839a93a303b40ac8c90936b0a64917448981ce1f4ca7a8cbd18ee30ec98b848913a2422c4da49d19ba6314419f87d30e92242486e85130bd21ebc11e831f23c6193407b91a5075a1acc6b88a3d1e26001465f49b58d02302461d8c51190e26d465f8b8113a2297c51e49d198a23024643810129ea32f498b8c3b214a1ab44e84b819522297e6dd88bb238e256494d49d198a23024a7a8cbd0202195c4e88a57038202724dacc511812321c0808dd31876034ca7a8cbd0cae0cfc98b87490ca6339413c83ad13a218dc11e86f309fe1ebc4788f20891330ec0738c771812034ca7a8cbd0cae314419f93170fa61d2492d8bd30912194c13c89b5190e04041d68637047a13fc3d789e191da37e24dac7d301ce31dca7a8cbd0cae0cfc0698bd30e92242486e85130f5e08f418f83ad01ee5004af944898fa6039c63b8c3b24b653d465e8c090cae)))) (q (q (q (ReplayFast.packedGroup 6 0x97c7ad83bb11fa038c28c87b3043e193235cc6b900851a9e3ed825f12164f7c6c1852991fa14a234fc74d0e9e047a34bc7bd0f3119de20283a308621efc29346738fee33e2006c00d2179001e0068006871b00341c6466f801a45c21f2c00d07c9198e00686ee80270034009465d801a283a2f7c00d21e1016600680588b5300349fc428d801a0a322d1c00d26a5149e00685268ac7003476f4507801a41a2279c00d266d135600690b889a3003474144cf801a51ea231c00d224910ce006901c8863003460f442f801a2d92215c00d195d101e0068406884f00346264405801a32d2201c00d197510060068c8287fb003463943f7801a30da1f5c00d18090e9e006890e874700346534389801a32721abc00d19810b8e26e9366815b1a4434a81bb015902ae7fb85d7015642b44fb8a210d250b5e32a8c0685731fcca7742018fe6012c33d926a821300346268c8318c2042460241fd8b8a14fa0bdc3451915005e00b90fa82df0d8c0bd40ed90520ae44134041913e266456f4017a67624ac020801701da0d8c0c082c30eb205bc4188a150aca33720b7c00d008205bc00b40ed8082005c0bf892b01da00343ab9421280a22947a740ed801a010400b817912561a7c16b8d952841005e020892b01da07f46ee8567002d07f6076892b0bde159c9ec86b681db0104495836301da10f431882bb16864f6468940ed808203b49bd855f1a7a1b4c21340ed80820d8c49580ed0aca208c66e843e81db010449580ed0d721ac45a182c30fa2447c31840ed925601041b180ed103a4f6421340ed8576470c21e832105e620bc47d80ed0d71005eadd85b50eae0aec98e82f3086a4854190801682df05fc452942082530034a10410d926e1a5a046c6570c1618340688b8c80f700345b28c61195e05ac0b38c8a80630d5c25b400d97ae00c4006808d1ada1fbc0868c92801b00c404686db1926280c006403182de00c483c867317be04a2018c07b29ea19cc0468d7317da386401895c918b602347e9900b07464cc4268416f80f619cc3138cc30802100c026816f025302346b9867319860fac01883f715da100c2008c5b29ea141c0069229284e28fc4be84470ec6326a087c47d191902de1c494a280af202c5dd8808807b23f43b04031811a141c087803128060a42018c20103fa0d9c05b803d0cde00c44a58eeb22b100c6046850703fa00f46c787b529ea00c4576836700ae02dc91882e31ae60984021894f02510b8e56e803d8a0e043c01e81fd00622bb419f8057016e48c47a48f392c4e2f5c36d420183fa141c087803d00622bb419f8057016e48c4046900b1c9e3d241488f3928a22f6c6368c110f6a2b020fed4f50a0e02344be81fd241a30d20fec08d240d07360fc82e283872864157416f8ce61fa426a40579aba198c02b810d929e141a02bc16f021e2f945e480b702de043402b803d00622bb404685e11b1e5584a7a92290f6a43d451f897d080a326a02bd3a500ae0a420cecc8b0d2100f603d803c830730d46568c811936421c60e412992fa37d451f8cad186a421c64d40c38422322a01ec03d00af043c283403d807a015ca7a8c7112fa141a01ecec300622bb4148803d18520cfc7a48f39182202dc637923118e235441008c6a807b45b401e40b7816e141c08794f503fa409a05bc0b7025203cc54b85e31a4a067c48d81c301862eac8cf4129839a02dc4a4808d03060d8c5758821086e04a422b933c8253252404690ed03060e9c059812915d5060e1d380b7129202347d987570866067441784cf03062a9c8704183874e25240468fb308661d5c0ce882f099e0d5433781830c4106761d38949011a3ecc2158433016e0674553859300d60bb41fe95d1182a049a1fec0b7074e25240468fb3086606745538562833b25240468fb306aa0e9c1fe86230c3a067498c43fd89de13cc1fe866f0c3e252404685a287fb07341d3806502e62294231887e874f252404681cd016e10bc7d98355074e206421a911f07fa13bc35443fd8c4618740d49318874f252404680b7039a10bc7d984310b520e9c27783fd00d516a60468949016e073421784310b473ecc2b1c3550307060c7314431811a02dc0e6842f09d610c224dc5b50b521caa218c66f1c4510be4a483631afe2baa1fec8fd06c6133c98e43c38b261a9a0e6c0b71c9a073415d83fd0cde0f0a216c5d729a218d21fec1cd05764cf21d3c6730c41073605b8e4d129202340e683a71f6602cc21f43a7874e073405b8e4d01e6252447e835506c620c4267861d0cee398c8719548874f073405b8949011a2a9c214806b074e0bcc21b843506aa402c87143a7a6f60e9a0e6c1cd07fa10a62c9858510550ff605b8949039a2a9c72680f31fa64dec21b83a70cde0d8c6ca8b2f0c41073605b8e4d01e64152094c6730cf902de4a4808d016e10bc0948ecf0e6a3ecc0c08043017202cc214847700622bb47e98cdd154a4cec1fe8d7329ea05bc91481cd17d90ff632e8dee839b0cfc2eb88eb12fa291451887788253252404680b7085e3ecc21890ed0eb2178c0e680671cfe3f4c66e8129101e22ac3f5947c8253252404690ed0bc602dc0e6842f19ba06840cd87591f6610c469e83fd0b462df205bc949011a02dc87682c30252582466e4129916a02dc31880c305861d644a4845926f6127c5b7858d277e) (ReplayFast.packedGroup 6 0x323ca4b84f907fa109c215842f10660f8c20c8405080620ec41c8df911ea23dc47c88ed12863234232847d0492272423586bb1bae1ba4375886704625184a368b19072625e41fa86f30dee573c92f84012a7253fa124cc8f084e0f8c20c8403191a11f423284f907fa37e44a185d111ea10ac20288391076198ca4b842f10660fdc1868a2f04920e341e583eb0dc21a341b98be313ea41bc460c74712211b86647842707c610642018c8d08fa13e41fe8df91286174447688f7080a198ca4b842b0746268437986f70802199445f95350c851a3637087d51bae1e0c4b7820b16bd0c366cd8ee90e8a1d1c3ff8904849311f441c883b1066419c56d8beb088225bc35d8867149e2b4c58c897911821bf437d89bb05561094186868d0492204c3a28b5a90cf174483789f50e8e1ffc3fe8b5b10cd2fae2e8837d019a2f8c5f2d06f17b627d25f1ca4f1632107c20e816902ce1fec1558a4b12f21bec4dd4bdf93ae36725edc74715952f5e26e8ec8979311dc25a84b103d6101a5e0c1e90dce12d439684771cdd2eee19b88d1267a3a5c0f4873289f320cc33684f90ac61b946f984f5279113e633688330b8e13e420c84030dca37ca5d5d20f1d7e4fba5d2c4dd0835235e57686ae865f242c12f948c84bb1f543a488a904ba0cbc3d688d70a3e1e025d1c7e71296237472d88d506420c6c21a843702f223f47228a04973f0fd41c78a930f0623d466f46cf884e10c41e383cf071a0fac22a835528ba0e54367920e973311f478641f9a0c21f3ca1a81f91c8601ac0b984348e9f091ca0e43038e9e3c2a0e1c30303851b863a487d528e51b7e37086de97032a4c5c04adb907620e4525485580ba2b6c42a4b9792861d4a389c7b50f9e1c4a5c6d5cf00f913ee1ef8fe7120e13ec3118f75281d1fd63fa8a829717122c21b804f27fa12c47b6922a8dbf1b7c0354b81925a0c640e647139dc20e8a104c7d904111c46389871100412dfe1e383d5219a0faa5bec94312ce259436f8cfa96df0ab412589c696cb0f541f54b578cc64bba3a9c6af2a2e010a06ec7550ea603725a9c75529e52d3e59b89b2941705a4128c16704a1238e49d8a63105a153434848df8a02138459f482d94c629948bf834d16b520465cd88128e0b032450143e38856101441a8388807b1d543a9835307c654247ad803c883310ac41b8404866b1b0450142cb95a2298c47488e711c6204420c8694845b1f9c19a943511aa0b2c1168c8885970c6c16545c78b8e20b443c87048b8f282c2e3886d11bd02b6531893b15522ba41a58c8b0159222657b888915e9028e3a387451b76298c7508ea9121e45fc0518a0096870f9c19c92572a4612da597d317281a0e324d0c42b074626846c04b2591da23e447b811919922f8c8204af191da23dc327870d0c852bbe1a09064807b1d2401e4ae792161d5413292c2812b198496480950041209641289e3a592278a4e1c5cf1731253649d8ae683e7239c0f940098f760022056c8e90159071e3ed81c68627239c1894209a1060822117c7d3045d08160328204816b019405a40ed87f203b2487c93b1385230e3a6890e90931c34461471580ca2122340c6810e29246e340894c8de31a0437846b78d02246a093c681024d17ce34085f28adf1a042b745698d0215a20c3c681030d010e35b80428d5f1abc02146b38d66010a0c0c18100851a6e34d80428ac3158402146d98db2010a36ec6dd00851b8637080428d471a8c021417582ea010a0bcc179008505fe0bf80428ab7156c02146df8dbe010a389c71300851c2e38580428e131c2402147078e0e010a36bc6d700851b5636a80428da71b4c02146d18da2010a2b2c56500851c4638880428aaf155c02145678ace010a2afc55f00852bb65a180428bd317a402145e38bc6010a4a1c9430085252e4a58042928f251c0214aeb804a2e8a498c6bf12612b9e0128b24927b0d045c548c5927a2e7a1dbcc9115cd015e49d8056801300241db40ad91c602b20e3c3f3038d19d61e888c488e319d4238478593a61e12459c75511652b7ea96840495bb174466b435f87e62e02104c113041107860f08402845f08bc1af466b8fb219aa2f2c5e529c92a9e49e944e954b24f4a524a3f87d25882102c1ad040924e649c8b969463175c57840b585e602d250cc72b1d2103b64a480ec842719b41094a1592124f92502c7e72a89270e2e88a0489af243426b4911804a2442481c90b12050ca64e1853a8007000c194413987c604e2509c7511b6d283e0138b4e82af1f840ab4a0380522e32500c02916fd27ee24892f8921f0d645a9406f922a01ba3bdc7570ef50a863ec82a083471f840d148fb86aa284a24bc35b092d196e32d931e918717849de442187be108229bc8f10a6d22d688f93ac905b19d441648618cc2218244fc90b25e121fe453919490c724ec666485187e64f8214ac7d3052920c63368aee904b1fcca8e482380d2541a410c9491e9d0fb65218bc0843f0fb410f43f9929231a2117c3f9045d1bb6376919c8adb218c2b6481d8e1e214240dcfeb191909663aa8258903324247d5480fa15e10123f7cd3f16ad1fae3a4958e8fd349bc20147d1a146323a3d9d27b08051de6a5c8c8c8ec3498c201472b9fbe3232377d58308611b6e27691a08d4f48bc353421f823227ec2f6821e8d631ac4021421f921a)) (q (ReplayFast.packedGroup 6 0x158c36a923a82630bdc15740ad821602b4201813115e60f8a098c10b015a46d4201410fa3b20082056c4f907fa17440858409084e10ac217883304c2106442286bf191a04c42188249074a36941b9810f03d2078c66583a3048e02b455f8e0d09fe172c46e8329066e50ba087c42b084e13e4085840907fa17441308419108a1afc64681310862092421783a51b4a0dcc49d88330762332c0d8810f14c608b41f5820508021bdc349869102da1ff48f942059996253c68b8204821f28340874205891e02149c58665103a172439682050de1043e20c842b084e13e4085840907fa174413088450d7e32340988431049210bc1d28da506e620cc1d88ccb03621e2c5c18a7b135620f441b893b0b961b3c3e588dd064a08b41f58047045e55e414383f70de6090c19f8b9b021e1a42116c5cb11ba0cdc665812d009a0a541b1822d091e1d249bd806b096605cc2038b9f00fa0a5a1d8c42b084e10242e886bf191a10c41b9842f0746107c12380ad26f62afc8ec8e0d0d9e156445b85b52b3a55e4327866107d6100437b929486e710bc3e78713074602b455f4249883204c41308833031609241b9806b07621f9420fc5c911ba234c1989613004216d42d9843b06510ec62e481e303d601343f284f70ab223740fe83310b6600821b9c337061b172c547424983161064130810b10661f3c66581e304922494035424988320984116c749241d067e20c8261085610bc4198881001a1f3c66588d511a606c419b85c9098601ac0c583a482eb1f9c19c81e319fa4f02098c2dd0831043e1fe86bf108621142e8893b10662a7c543906f13ea1d1c488830c821710ac0878403108621143318c8f292e13e41fe8427085e323423e810b0d7e219c4ab8be28217323408784030ac609243318c8f292e13e4213842b1066042c0cf87cf199604c43a287470ffe1d2441987cf19961c2c0f18843108a0ff41168a4f12aa2a1c18680c512220fdc75f878108764e5403586d702ea06ba186c3fd17ae1842098c47d11d628b411687fb02624bb2116c47d12ae1072098c9f5163223ac51689eb15061c2c42188450ff60aac4ab89551e5204c40ddc5e919b5067e0858c8f084e323423e842b021e100c42188450492198ca4b84f910660e8c006873f22464bb44f588eb12ae255455f8b17150628b4794841d03760aac09886270e0616743d08247141210c2098c6f307fa10bc20086ff12722a740c6860d2af2133a085cc8d021e100c2b182490cc6323c27c83fd084e10ac41985cd0b9e10040cf88f511f223b41168bdf0746003408587e50ab253e4098410b8b9e1754472847d085e20cc3c3878104161ed43f38431048e1c4c5cc8bbf157e2b1c1e78957149a29145b78f2907622c0c0dd810a85df4e542e4938a82630e8c3838c8f191a11f41fe842b0f060c340f583eb05de1b4c67e86b1095612b45498131072a0fda177c47d00d6281421882ef17950c3621d806b066e516446a83211cb508b627c83fd0b9e100438382490dae172c7a0419f89f20ff42e784010e0e23942e68c8f084e323423e810f0806158c1248663292e10ac2178833033e08b447789090746003418686af0d66151c0b1841f06e6062c1d28afb055a109456b881286e7323c96b8372883f17242c1938b0f020fac3da87e708620f3c5cc437388fa10ac035818f140a192c218866505de2f2c1f5430d88fa1b4c36b806b140a0cdc21882ef1a122f2c1e395bd07d50bbe51e8a41000a2b0c1fb87131d7d08b62e784010e0e173411686b90d661b4c36b806b031e0cdc32686431c2a199439194ad282a45ea116c5cf08021c1c2e6822d00ce07a436b872d0d5e19940c792a8845b4b5c6a9419f87fa173c20087070b9a323c23e8403292e10ac220822d02c6067c96b841f149e26bc4cd82ef0c9a04c432383f70cca28543ca83eb07462f2c21842ef91de483c0358a0505de0c32116c707191e11f4201842b0d721acc36981ad272a063c23a83f705de001451e8abf045a23bc502830d99c20b7e3898430845b1934116864285ab0f2c1f5422d8cca03dc1f583cb0755063e26990f68263323c0b192d71ab2191c527866514664abc1f5410f8492198c647949709f20ff4213842b106604c41c485ef16fa043c2e888eb145a210441f894f117210bc1168425083a063c54e8b21130508b64a788b9191a1fec16f4131929e092445c8663191e525c27c83fd084e10ac21788330eba2df464685d108fa1a5409883eb03d608b418685730afe15f49e4930d07ea0fdc16a87ff05bf4bb437e86fb06e50b5623e85d105aa10940b5842f0d1a260c5698be5163d0b565278a51150e2b5430880cd0d1908b641982cd05be0b546eb841d119e293437992ea8263323c2138c8d08fa20cc124894f16fa1d7445c8663292e13e41fe842b085e04c418682cd05be0b546eb841d1392293c1fb8a33253504c641982490d2a323c2138c8d08fa13e41fe894f16fa174445c8663292e10ac2b9857f0afa4f2467d8dd7045a10c41e786e116322a1c4d786110c1604c41d546e1879e11f42e8842f12f21bf437d8983163e2c8c4dd82431fe2475c51e87450e8e36ec4ca80c90c211a566468881001a1f3c984468d885e418c4c187450e8e2b2c58f4373855626ec58f8982861b174442a86c102ce219c5278a9f084a200434a42498cc6) (ReplayFast.packedGroup 6 0x16cc935425d8fca172c46e8331141255e402685590cc2524a0d6c0b3106606b412e96230ac6172c3f2866111ba12ac398425d815a06b452184f9015a20cc2548a0904b912a6248849d1cb5097627c80ad035a2434419825d11a623542e18331094e1a94010425d906613e4b098d2704ba06b405980ad106600849518019095113e63f2825c8953323c1f5842b07461cfc218890d088202242e18f410e5e1ca424f84a909561e6c46c92d70d3e18f42d786b10ba20dcc1fb846b12363b721b9c0d307aa2bba12ec1ad0166158c67d85c92ae906b6059883304ba170c0d683730e5e158c24f84ab19f636cc2ae94290b5e16520d6c83304ba06b426987e52c46158a269c5c31f3a234c19c83370b6601ac2c78328883f170c41988a71246234c3e7856284bb02cc215883304ba1cd42f7873f0746107c0d687cf20c22b945d8441f8f9e107c665425d88020b1c2e7825c858f0ff426986e5058d134e1fe80b3231510fe0f1922e858f171c2b1425d816602b4419825d07ee11ac4e693950ac60b1c1b9c72f09562a3a163c58f1d921f9467e88d3066222da12ec401088202cc419825d191e4dec22d856300e210c4abc83eb0032034c1ea86bb0b1e471c54687e514723cf43c4425d86ce100422080ad122a02cc215883308120d047748a83145e09742b182c707d607ac1f4908f27f60cdc0108475022a3e340eb42c7a56239743f3843084bb110467d85c90dd21cbc0f58a0907d6397421840b3815a10ac41980b30ac617bc12e82c712de375c38d871912460cdc2da8315922a12d2163ccfb0dd2259212ec8f911da0b1c9648491066209749e4896f0b9208dc1de866109524732163cc8d126a0b1c1f58945191e250c47688f9071210042eb8315122a2d0c340843103c6074c70183bf07ee0f1c1a08ee9042e28bc1bd899f08824d041fe431587d6251464785c3299a16d419c8923086227244b783f708823ba410b83d527650b1e4a28c8f128623b447c86f32a0a07ac1f48f1507ee4c349fd834127924b2401091870802583c32783bf01ee10b212ec71b12c212d20ffcdf911ea172c3f2920f11ba1e7c9e440b38fca02b44198205016607fc6938020840b170c2da88d283ff584c2ac40b38e92332c485830103c6074c3478b1501661ad43c140b384be004200cc0ad10660d6c245923b0ac600644a580b304ba4f2c21b817903fe01ac19b82b3056e04cc0108aed0b6a16bc35741ff89160d6c4a580b3086e4f2c12e80690b92067c1638021062a3db43848557078a1ca4357863d24a502ce4a5848b06b64dec2e48315016610fc0bf81ff24a61c1c2f482330d5e08dc2ab802083ff17241df83c5094e12a411b81ff0e5d0066419923b015a158c00c937b040a0c56477920e840b0d6c10280990fce0ce44fd8e5a840b4dec2e48205046608dc9649574846f0cc418f88d884674dec2e4848b06b6013c1e284a9230e18fc3974205a6f6081419887e519f908169bd85c904661cbc0f184ab040908ce9bd848b06b607fc2538d911f62074c116c7cf199507fe2e48cfd11b253343e788b681674dec2e4845709160d6c0cf82c7016607fc1ae83c5095204940e9872e833f0cc418d88d88167115c16392c903fe1cbc254804e803302b4419923b0ac602cc245835b00324f2c21b819f06720cdc1988b791ed608da0cfc48b096a12c40f481e307ce1adc5bc822d11de08da00cc0ad106648ec2b1848b11da006425a81e903c608b435b8435056e067a116c48b096a078c0f48205130a02241ad926906360f1421a81270171081601087e51f39006647688f5015a20cc91d85630166122c1ad8339066e0cc4102801904660b1c3c19061086a23441358f41078a4b249294019840a07a419888f50166122c116802102e610d40d781cd00321e0c3c38619177508b62e18f410b6a1562102c337033f23d4085d20f00d502ce245835b07be115422f8dad096612c41ca82310452078c19882c707e210d44a58127016502b6419810b015a252c1028df9080610640cf84550fca08b416fc6d30dae52f416f422d8fca252c21d85cb0ab2237418a80210e120ec42d784ad0d5e3414576419f821602b44a582051bf2100c20c8c8d033e109c215883307ee0cfc1b9822d0da61b5c9bd806b066e0b7c3da87cf0fce0e8c21882471792347216fcf9d11ba3374948422d884e0fdc0568c8d0216252c1028df90806067c2158845083224d420484f907fa10bc419822d00760fac94d8a3515862b5421d82df19960e8c39f94750b9a173c20087070d6607c48d28e0d09fe57e216fc7e705bd10ee385841f83c6480a1d8c5c30e121cba12ec94b076108b60568c8d084e08b4242848308ee0fdc085894b040a37e42018419085610bc4198441089e0e944dd859704ba07ac8ec8021076305fc385843911fe1aca12ec25d004205d40f184070965097619884b1080e09745d1422d9066042c10280ad129637e4201841906e6109c1fb8c8d033e10ac27c83fd12ae08b21b9c3f7084e0e341e587e706720fac7ce8cdd281908b619f894b1bf2100c4228833045a4a6c126c03b07d509263a288c0845b252c6468935081210bc51a8a2f15aa1044672897907520eac37980f703e227ac39f83a30f9e332c0bf81e3091e075a0f8c5cd11ca17542e986af0a8e204c8df81f104990816056810b1066))) (q (q (ReplayFast.packedGroup 6 0x7460f581d110ed088e40a914a83cb29d4263863a83a3160c43d858d052505860258f971f36088ca9c850d0db5045e1f181d1079a30ec0f2857e803719a402585bd022e0584010801b035257520f2cc3b10d21aaa0e8c3e3071a0fdc1e583eb03a2247c88f803a83a304a41f183f707960fac2b1838d0c5e11bc0f295bf065a00840e8939883cb0f8c1fb83cb07d618bc0f2846f078e12ca08bc1170b7b19a47cd459d80961fb494e458386660bccadf457f92fe558a2b1c5630afe18bc094457f8ac60e341e38067025202240438df916960b422b1c3e3071a0f1c19c87e70ac60fdc1e58ced07d5158e1c68339078e33b498b455d8aca209a27cc749169913c62698aed094b159420fc7090d5d0f8e21382e5084e4c5c1e383e304a60e321f1c427184a4c5c1eb8c4b199e07ac3bc83e3083333ec237845b1a7e588c2e4908128e2580c46743e392f6313a1ebc427063f25fc62842e5aac625fc3bc415f82be52ec396423988de08e200dd0030035052e17287f306720c7c0a588a702ad0ef63f98339011217042de814a87671efc3de8430858f1b442f18f4284bb0d9c1eb86ee844f25fc61a41cd82524e1c9cf41ad88020f645fc4167a57a32e2056c01907c6106420180ad07fa03d63eb8df8815b10ac00c8405107220ec1f18419080602b4217883301ea10040d683a3191a07344a28943191e22fc0b383f713921a1c04941678dee24d4441873f0b9e0d0467b89f525da140c54f8ae10d82059c8bf41cd80320f8c20c8df9080506b600c80f5106602b41f18419080606b43a4890b0fa65694559878309ba13dc27684ff01c60734113894315da2402113cc8d080217d437b891527921aec6eb8b3f28b207ac26741cd844e375c9e441ad81ea00641f18419080602b42158833010e02242cb8c8d08ca06b448587490a223c7c3e995a52776097413287830646137427b84ed062207349d480e3058e323c4a294f126ea030421e42c7991a100437b89350b9e17d42028839107610bc163897908ee2b8484784cf06290b1e64686f7126a173c2028839107610bc4198b1714c64f2435d8b9d11c506b600c83e30832100c16389e103590b1e4198f33191d06b621583a30032323423280f50b7e165c200841908060f8c1d98df90e7e101441c883b1066250c1638c8d0dee24d42e7842f06823ba49768a8315c2512436081ac876710ac1d1873f00323234232893501ea165c20085cf080a20e441d841908060f8c056842f0d761b546eb86e90dd61bdc4718abf162e37e4a64890712f223e4218867707ee22fc23b848108fe2b8411e824106824b9c1e2801302ce03544fb80f713810c5636081670fea182a188c6d51286235a12ec7490faa0cba07ac01907c602b441980f50a1e0c44330825c862302b400c83e301ea143c386890d0b7e19849da8643023217b42f4804d003a14f42a184f70fa615bca12430387aa0b1e4e483f6856b1aec90e86d481eb00641f18419080602b441982c701ea0c420c3c90d056a0c0a07ac5f50856142c0c38c4101e9061e28983a30e7e198427f8c8d0f6a3a1c55f8df916fa2bcc47b85d1191e3f84806951b07ed03d6330878109ee038c6fc8b7d219e4f2457988f71bae1bac7f09461286a061c07a8b58862302b400c890d07c60c443a48864862320cc056801907c61064330825d08620b1c2018c8d08ca10ac49a890d080a20ec21783a30e7e37e45be8af311ee39542e88c8f0c860fac37992c905ee0c445fd83f706820dcc97689cb088a102c2408ad510210c4648686611bf223dc32192c90c9223e41d98311062a1a7425b4315921a43941de84d7062213c467d84b0860751bc1df42c7922a02b212ec90d0fda0c0c2f686490d3e3d5c08f422d800218420fdcbc506ba08d20fbd1b5191d06b68e383ea82db1f6446940b9a25e2dea032c06900ca1bc2059c7490f9e240a00cc2c7016602e490181ad106602e44b78563016602b40f181eb0032323c116816d092212943f28e5a82db07ac0f485f502da0fdc1ef83530726241c114845124be54e480f920e82db10ac1d1873f03d60fac4b78403088e2824218825d0802173c1b940b9835a02cc056842b10661aec0b686d51bae1ba4375893b0ba20cdc18a841f03c607ac39383eb073e48bc0fb84b1078e0f9c1ef843107ee034c3f28389042e19e419e8341191e2c2c74281fb0d6e049c159826b01722f420fbc1e3245e0e8c39f888103d60fac64685f508ee122c2488915094634ac64784f907ee0d4c8c680931c7e08ac48395cf03ee23b46b283c089f3174449d834101a63ba49768a830dee18342008af11c2d107e0b68dd7066e1b542e880ad0d7606b4059842b096a262c25c848b122a0fdc1f48c8f0b86107c1f587310746034c327873f1dd2431218ac8dd1f3a1c9c18a416d8d7606b42fa80ad1066005c2b1840302da107c3a487cf1996245464681e3096a12cc19b83c707d20f7c26983eb07ee034c5218401099e1bdc8e3922d051e2a0c64784ff14aa0d6c74d917f02c60a5a269c6d30dae01aa0b6c3a30ac617d4059842b1066172c3f285592af22374198825d0802133c45b957907d622044198a090b961cfc2018843108a005c35d842f0b2e16cc646832909a613740c586d71d520e9454e86f715063694208827914aa25e469b80ab22fe2b8c0b644a98a86) (ReplayFast.packedGroup 6 0x2bea40cc501164e2634155889514fa397a189caf714ca2bf45618af5062647cc55488cc80531ce442080288fbb298c30687dd22fd00a610a876c804f3a3c40c402580520094013926d167911864a2846112cd215670e8dbb14ca571c3b84845a00a2e3a421c7072aed20ee74789bf20ce2bec5254839818a0ad241bc8331a7e1dac0c58a028a5f085c49d85d10e72245c9bb8af706860d1470e8dbb137e1dbc40a8a02825f1ee444889370dee28c4281850104c64bdc1e3812f01ee4904216878f069a0d3c58c852e84c724dc57b8af515a22994208915f12f211fc2408262903b22443dc85d1126e245c57b8afd1c3a36ec5688a6521562b0c4df8815103a0d144d88c8b142e46fc694481d902a1efc40cc9bf149520562e886c1283119a636a85e90e0e19a2409c7392ae51ebe637873918d518ae0bf870b0d65057e6eb815e893719843e985eb01c61f4c77c881283cf198486e87d30a261d2448487af279e2acc2f6862b010e4ed409188750c5e375c0f3849a892b0d6c960849513c5204e3e985131d36249a2ccc9370df61664348480190020e4a408c5e90e0e190a400c22b1bad1ffe3a8890b0fc2097c0c292c28ef30ff420085cf099e1de23fdc513198a4b241f747f78e7624423fac73919c515863668a9a824f1bcc76640db88c20d544a28dd70daa4d5c2b0812701b61dd22f3c5e700411f5e38580208f7f1744271911c8ad70b0c0b7432f8e921f542b58cc706420cba3cfcad1000e1e6e7e187959286151c3c0478792861e0638386d50bd21aba054c0a9036e221a3bcc09b07d51dd6ae78a9323791d5e1a18c568e4710bc056842b1106015a266c4ff099915a62d585688e3313fc59d4519921253ec323851916a61fda209c55f00860e361c6817f1149098e1a784131a5215342a582628e27553c65c4703a92e326c62f8cad1806312c64083470e7254ca370cd7914d91b6e3dc8ca08ac3251415b8d31295e1ada093c01d237a049c0428f7d295d107e2b0841e8d9f2cdc4ce46a5975201aa079cfb3264e0e62029c8f10bc203cc029825706b91a8e4bd891718720f64603469583d619c4300468d8bc624ec0798c8d26de173439c883d0cf219fc4f5833f18a2122c3468c23042e576432a868718111a3647f88f104ae3902343c03b1a9e423a33fc83d0e7232345588af50eda2a8c48b820b1846195419c8c090fe6424a33cc93b0e720d9c632811b088e3ba457791b1160e031426e895b0cda4a020e0c1c1155919ce132835c898b0ff42e8893b0ff202b421789cb13ea4bb456a8a9f0902202c02b86c10d85118e2138b57191d0c0e2898661121222a43ec85cb103233147eb85370a8619cc02642cb85960e8c3ec85cb1bae21c485f42cb8f1607ee1d1867907d6253c45c893511221fe4056873f082a172c21882cb060621a469f8859071207a47a089630f7602ec379864f0cc20ff420085cf1db6140c0fd8a6513062a4455f8b1f013609144dd41fb8ff202b433c83eb060634fc0f480bb07fa21644b186610802173c32785cb1e821bcc237886910de39ac20a89350e7e3e8c647810906820fdcad883df289a23b40fd4303882a10c44e4896f247607fc18183f70882323c924838885970e8c33c8415009a10c42e5893511221fe4056873f085e1aec36a86e51bae588c49186eb07fa0b3419b88712c26174446e81ff0f6a0e24165872508c622dc17b832106360bd41058d45156210446a38d2d13d63a1c88988092a62218c19e84c50cfe3a14647446387120ff42e8893511221fe4056873f085e165c2d9853d09ba38cc7dc91b10976049c55884111a8e34b41228ee1222654c4213867f1616323a165c3fd0ba2172c49a87f9015a10bc25a847728e20084ace864f0cc2100423186f7191e25e4976834f069a2c5c56e8c8b059519e649a88910e7e19e467d891f086200ec2e58dd70d0e0cdc43887b511b91a1e45e83fd03d61b5498685d107d20fd42138b1307ed19e62e4960c8cef1ba45e94111a0863e0c0888e648cd3250c4b2896905e61abc3598d2327d519262b286ae88c710041f585cb08ee122c66e8463084e323422a8d75020210c492083cf153229141d7823d048e4da41d1456f8b0a15ba0cdc5c3003a0d8c4a48e711a7a0b0c0cd84590b5a4724397463f803a39c469e80670ad118f61f88455086a1adc4a5463b8e961d645f046198da6134c9ca833710ba0ddc25c45c18fe60a6a2dec359270601fa2c6d44111fe552a2bfc8ff270603ca1e5c9470abe20ba076c0ed02890e164a5845507960e1466e802102fe3af21c6c179052639c40c042d591023502149c9470ace1d5c413414b909e08643b64117871a0a4c08b814b05a90a4e1498c8d052615fc201897d0809160e47e8757030210f22bfc2d5071a045c2b1c3332c4651242e28cfa8abb0aec98e8cdd0d461aa2279c56519b913c633893ff1be510664a485650e2a497427843e3a6f605ba1e5c751115615720b0c1eb0cf605821dec157010e0ef2199d5bf12de0ccc6eb432d928e209c410855f00d5052e0a5877485270f8c1e68c3b052615fa172c6d512dd0a4e1c682d5078e0ce4ade83e3079a30ec16a8b2f03d610643554117878e0e3416a811705260ce4151c04b0fe62ee417882a285ab0f8c98b82d507ed041e083810500250a4e1c682e5022e19ec0e8857109e5)) (q (ReplayFast.packedGroup 6 0x46ec8cd83f3166220e44e440db8f6a3be2041c0db256901562b8808306ae01444a78e8100aa31dc643908b194232ac0b38cb301ba30ec19a856125ee50c41ec88491811158665c8af715ea387477489c518ca308c1f380b0866b30ec6508cb9196620d45b68c51022e0cfc9d08af71c3a36ec45d8ae914ca134474787f51096158206ec05118ee32e441a846b0a6224ec06e918d01260f7c062820b016239a46a28c6515622ae48af8d2d13d6372c69d891d069e0aa419a40dd92762db4628806d278e245c57a831304f2205a02ac05100aa03744bf8c9b28a630d405f825d07b2300c424c67b0e4b07442b140dd80aa020c028853101260f7c1a98727188e02c4476897f1d022d8464d8c81194a32b40978c5e80ab020c1ab805100aa045c48b8af712fe037461a40558106014402a897f1896072e1e9806d180501561ab891715ee387402a897f039514c64a186d51c5d072e57a827918e2312ca298c81194a32b403689351806026c189408380a2020c3928531190e422c2b88cb919421f0c61d805118ee32cc39c88351092245c1e3943107b202c412f8c0918ca046ca4b8ee923622ac454187f503961aec54d48498e722bdc57a8e1d1dd2271463281b3184514c62b887250a62020c4bf8c35109209741ec96231bae47bc60145318ae24f4429880510e4e1c94041897f017f31c461a8cad017e1aec230805907d20f9c601866f1a0d14c62b887250a621b54041897f10930f1c61a825d07b2097c60181cb8fc22f4c0258563039621ea298d3d10e4a020c028897f0daa31c4a298c350a6202fe39c846100b20d041f38c5f0cde02fc60e845b15ee085c4b78e1d2b151c962b88724902720cc3b48ead12dd1c9e2e88f868e4b1c94041811700a2253c4bf8b6d18ee32cc6288c872116328461d8739106a1f0c19f891715ee38746dd88bb14ca13443fa8e8f137e24ec2b0d0230ac11c96041811700a232e46388c9b1896514c61a833f08c214c62b88cac88c324d49bb8739183a470406280d3258e300a1ebc1052481037665c8c9b195a312ca2989351025020e028846b0106242c8c6809307be0d4c62388f5034607740f481eb2b9e497c02695571aca272421087250e4e38cc288853c81074d64028806d01ba1b5406d8083292e3ebc1eb8cb318a2422c65093c7068e1f0c98743d792fe020a06dc6eb26b2036c23040dda6b2014495a89c9233603746598c6518a2422c6508aa5184503764bf8c9b195a312c62f9453154a3072028c0f501ba3f4c37292b507ae178432c890d1fc2187426e867d00a21bb49108cfb279221ec48a802105da433c4fd84b10a620f1c47180be8cfb196489f85e10dca272404980eb07863dba133c6590bc23f84486913f0dca3f4c42489150042099c5fd93db0dda14749e48f2522f914c63378c9b195a317c61a8c030e720d041ec8c1d017e411c57b43d781ba22fc7e986e5256a525c1eb853106ae3a0433e866d00a225fc80a811b190e328465581670bae20d44e591b10fba343456184dd054a1fd4678861d041608f4a93467d9fa614c474080dd117e1b9495a8cb916c2326c6568c5f190232942eb866d00a204bc47682b119f64502298c3d701ba22fc7e986e5256a525c298866d0cfa25fc61190150236321c6508ded187519f602881a3279a3e8433e453187ae037445f8fd30dca4ad4a4b8cb9193632b462f8c81186a1ce41a086f70bae10b44f580f715ea19b402893cd04ba02fa1ebc0dd063f1b9471789c901260bc44b540dd81ea1b9418f85e10cb2187426e913f1fa60f5c08b853101ba0d5c46640dd8cb2178406e88ce91c72bdc70e897f09a114c637292b51e02045c2f086590c3a137489f80c5193614c41ab8ca5122e2bdc70e88bb26ce235e56f88d1906644aa298c6e50bc2196430e913f0e0603760f580dd0e66147c29893ce919f3b143878f890a390f5e372831f0bc2196430e84dd1fa6197c71789c911f220cc1e1805f0cde3f8c1eb88cd92fe287426847038dca2f9a1ebc66f193632b460e87390ed634841fd431f81ea0f5c45f8fd30dca4ad4a4b83571d020c7c08b8f01122e2bdc53285d7264a321a18fcfd307ae3a041ab88bf0dca4ad4717846b11f251040418faf063e1c0c4bf93c68e07020ca4b897f190e175c669431f868e0c7a041cc4b01061c0a1ebc0f507ad2306ab68eb087af22fc37292b51fa60f5c46688c11f5e045c4bf8c87194230ec2eb87390f863ba46b748cd9e02045ca4b8cb9193632b46258c5f190230d439c847d0dee175caa18ee923ae4bb427f8af5047a2204ac2891687af22fc7e986e5256a38bc235892911f251047f187031f5e0f5c460c97f19650f5ea4b83d712fe0d1c6438ca11846175c9bb47039972312c62f847d0e0522fe37292b51fa6250c2f18b7d1bf24504179906d19f62e5c9e147dd96e2202a26fc5d11b76183430590a714c624ec3ee84df15d51f7649d85d11b76298c853860d131a322c4f391ea823b36ec3ee90a7023922c64588ca481d303a482d8c52915713fc19448a99d761db2189c73f06251c16068870491131ce457b8af51b76298c532827922be1efc30686930d220d3c7a688e3031a05a47ff88411112225459345a1995a312c39c928880831684020487791d2472c01947dd8ba236ec3ee48678fb2144c3d6486595fa2b0c5258a710012) (ReplayFast.packedGroup 6 0x40e0e8833280b3193c39284ce80ab1b94ae9405180a2037c089880e80a3326c65687391896014408b864f0dca4ad462f805511ea23dc30e871d09ba031402c80db012e28f4955823d1ac1025e6258c35067e387445d88d70ed5016632794d302a607ac9ff8cfa80ab1b94327914112ca33ec0e883c30bc2534a028c46b12522124146402780a2009c6fc8ed315e624ac47c8943012e015463b8cb91966319465585d10f7a1cfc02c808f18763ba457a891704ba0f6409f8c0880b31cfc3de8c51068e2a9c5328c2315ee03e408b891680ab009c76980971bf2250c579805100aa023c02c897f18e232b46528c5f186a30742e8834104ba369a02cc08f1da637e44a188ed11f224ac57994a912fe27ec1f38ef116c231c46568ca5186a01642e8873f139627dc5328ad51b9627e458b80af1902278c3cd8c0301a61a0c57782b511a102be37b9241247225e2047cdf911f203e40474055804e3b4c04b8df9128623b447c88f712562bcc02880550ba202bc05f80f9022e3c04a54897f1de2312c6568ca5116211f439f8a3d07564bb407b86f31aa503e62359296817f52a44bf8c4b195a32945de8c1c815f009c6fc894300a23b4c579892b012e01542e88ef112fe312c6408cad194a317c1a3847d1b0d025e01380970936009c113809681330d1c2e8816b01f203240574097804e37e44a18051017e31dc2e88af318ca3b4c6598cb916da23e447a892b190e025c04c8c23011e1f2461d811b2862245c57b8af51b7622ec5318ad12bea299413c881520a21d1c0818161173605420b0c7d305ee0aac4598161206e13b404f41038df2243c7fb82490206270a0a8cb2b0dea05420b0cacb19162b6c4434151933a2adc4c68a9d0d7a429a04bc0bf190e009c5798c651da632cc65c805118ee2db46fc8943125631440a881171876025c48b87c918461224054c3ff02c1025e1a385d115ee2bd457f8dbb149a298c56895f51552339413c8815102e0c8c565898915b6025c05486f50a9620341548b2a81532b2c56d8989131a0d1c462899d16ba110c35682ab084a322c0544323820a44d20a8c02715e602fc6328c51068e321c6fc894300a231dc2e88cb911da23d45578c230f920f4448b8af519ca09e43e9806d181204040a88f950c6d02fe01380bf093602fc01382279da6079a05fc0271bf2250c47c8af31da601443938055017e0264047822712fe09741ce878b11da23d44958b61190232b462f8c1d0dee0d0406e8a9115ee2c5c7b29241122e13fc3da8ab30f523a6c2cb832311023d8c4bc809f038211fc4ea899d01a629d432984c71dd103761a086f71b7622ec5268a63201a57d440a9051121e1d1c5958a9d16b6152c4038ae30849023e235809307be08c40ee81e9011d02fe02880271da637e44a180550e4e23b447a892b15e625fc5b08c4b190232b462f80bf08fa1bdc1e680dd122e1ed410f8b1912f222043d487ab09fe08f47b28bcd2605087e4d7878f25563e547b241cb900620145958443083903761e686f708fa0cfc57b8af51b7629345318aa92bea10446728279102a243c4bc881707ae2e1c44b8443118902fe6fc894311f22bcc6408c3518be1bdc23580bf13921fac6eb8d8b0462535a05fc87510e6466ca158d8a804f15c4013405592fe31c2013c05500a203740138c77197232846598739017e32ac0b381cb187607c497b8af70ac22b4447085d10f2a49820f8d43107b2168460441cb906a1ce463b8b6d08d614c4041809307be24ec2e88c6504161fd45588ab913d6372c1a7891d0d82199a05fc027194232e465988350e721f0c0288c7701ba015405f8c3b0396245c2308560839750c41ec821f181102fe6508531231a024c1ef85d1018a311c73488f709ba144c4428cdb0d3a04aa013d3d112fe037402a805116c231c465689350e720cd41ab8ef1194a072c61a879b25ee02fc57b8afd11d217442e98e1d11762b448558ac312861b543838e8f137e2bec3898911004e436c0f8479b87b2097460185a183d64bf44f141cb8a62463404983df0ba203141058059139627dc6868dcb03950cd66568739126a31c419a8c350b42118405f45a187b2097410f8c02866b14c48c6809307be1744062820b188e01644f580db15622a0c0e5c76d056a20cc4e440dd80aa01444a780dd16da31dc65c8ca1196631443e18835039632ac19a811718764bdc19f8af71c3a22ec56884d11d1e1fd44df8b7706fa168447085d10f3516866dd8ae90c1a065c366433598a231dc29880830ba231941a38ae915ee007c9e392f6839703746508cb9196620d43e18c5100a231dc02a81cb022e30ec48b8af71c3a36ec45d84d1138a1fd45bb8c230fc247f415a8ef912d1072e63b8531010617446328aa5184646ec3f08ef881bb25fc06e8ef11d020d5c02a805116c231c464d8c4b194a32b449a81cb022e30d497b833f15ee2bf482783351c3a22ec56891f321562b0c10c85d10ba63a3c56587131222292c4a186d50e0e07c42228ade8397312c0288c710a62020c2e88c5f0b422bdc0e592f681bb25fc06e4849a3360cca41ccdbb1c3a11ac532833d123a0e4c35d820b2b16272206ec05500a231c464d8c4b195a24d406e8117186a0cfc19a84618b9a17443838cda866b118464d40dd8e720144638846b0a6217440418c5f068e2a944f58c1d1506))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2402a8401004e24d400d840511061cdc0b04027803615c41c4840500ee0e8c21588830e6e016421580ad084e015420083eb099e04040b383f30a62009c331815282cf109c1fb811702bd054e49b815280ef015400d840100ee0fdc646816707ce242c058825f191e42341a087e103461ffc0c287350eaa11947208477122a14443d685af0b6a1b2c188416782ce016633d805882cf006c2138077022e32341fb838900aa10042b880ad085617bc232893502be058645f86e50bae1bdc95a846282bf24d420083eb02020cfc1fe84cf01a6173c53288eb24f21f745488a39038211f452b802b06fa0b4c0e141538dee10b209fc20b047a170208cc1fb0855044601085c311b103860f18493096d036e4a18b7d10e234fc36f8e1e80ab105402a409799ba12d202ac05508d6036c04b8df911f24a5a06dc6590bc2089a04bc05500ee0d5c00d93590bde0e241d18c8d0a6224dc232842b015a101431383fd0106174464786610222198c23191b10fba4b4437d86fd1c4e0aac2d2407787e611ac8cd91bb139223e440040558036101413983f7191a01543ae8df91da62bcc4958943015a10ac2328c8f068203d41fe85d100ee0e8c39f89f511d613143ee8ad314721bec37e82ad05560aa43918ab7043a42a203bc0551da60cbc0f340558ae2006c1c48c8d015a10ac232893500ee025c1fe86e50cb21784133861d256a3b1402a842709ba323c37980db14b23ee204bc077110a01dc00d8c8d085624d42f784650cc2044c289866907de1fec3f08bd50ba21bcc964870d0e1e3be48d28d6929d22cb4231407780ee198407040778036025c1fe83570746323421589350bde1194056838907ee10142178117084e0cfc3cf8a3d157e223c4f28f610cc201641f591390cd217443ee89f5236251d456984e105a6218c7e1872100ee070c976409786ae006c1d18c8d08ca02b41c486e50cb244fc2f0809700aa187447684dd1df61bb427f93c91e4a4a82081cc3f011a2fca07cc915030d037e3a5855d0aca1c5205fc48b1d0901461b194b6806317a438886490d6605fc010402788d625141aa8dad1702375200dc0270c9e00c465c80511bf23b4c57980f511ee23b44a18cb318ee174432b86511812321c0f5801f0d0a046c65581670f7a1cfc9688ae909fe2afc72a86430d2e3144386824718460ffc00d4051806232e40138ca100a231dc32b86511812321c00f8c3b017e568c699811b009615c46118cb3292e20d459940bf8ae200c4013864f00a231dc32b8c0900b2308c3288c87003e30ec628833f194232e46598835166624ec0a9949680b3158c2b881d080a300c46508cb9004e193c37288bf202a4ad449d80511846016418f8c3b023650c405f40598062014461186e5256a319480a88bf1276328465c80270c9e31441a383d100b207ac14e8c3b017f35444e282170b9a0d4455d4059806231440288c23202a1b947e98cb9004e193c6048655190e4dbcaef861d0dda13749e484d11e4a2ac46a3935b195605848be851c80a300c480a86e51fa632e465087c3004e193c04b8c090caa321c9b795df00aa187411386ed11da13749e484d11e4a2ac48be92a11a8e147427f8eb3195500c6013864f006237e447c80f500a205ac08183e9164a433a028c027006203d45798ed300a2037c0f380be80a3009c327803101ea37e447c80f900a207ac1ff805902321ccc39685a700371fb400d4119ac462574199405987fe07ac32794c90096057a028c031004e03d408140318ae20144018805902d604fc0f583e902324ed448a908f22d24f6a09fc0270062040a02cc0270c9e0164070c0e1121a04fc1f38885115e054439486e905a2245428785b70c8613642b740e1921a0f9c964849113f6495c8c280e105a223f447f8641200105461f385bf0b8a0ad209fc943027d0446486846b06a60f844fd8dd7259227247ac872880630144013864f0dca22fc172815103d60fa4088915d0e66169c48a8681010a00c20a8c66f063e1b9432781510bc244fc48682670c3a3bc426e84f5279220cc79292a109fe25fc64d8efb19490cd6a6f86ee85cb009c028864f05ca17844868fe100aa488492b802085cb009c327809702a10ad648a82d082a325fca6940978dca07ac0e884f1279101462b88051012e054415a897f1936312c6568ca5183a31c440f8c34856b054404b8051010602fa14ec3f502550546013809712fe193c392880e820725fc407409780a21b9495a80bf004e193c0a885e100aa23b4372861d09ba44fc06280511d020d5c11386ed19f64f240818f2510f64a8417882ed0a4a148c14e823d12fe1c4c64d8097157d089e02a88f90dca27241e1805e82a3009c0a88fd301bd0546013815100b225fc23894d280a315c4028416b81be009a028c051004e05440b5818f12fe045c484866f0c9e326c6258cad183a31c461a89350e72085c19f8513102217446a1418f851a060e1fa81eb025505ae0288151004e193c37285e1227e187406284dd02c225fc08b866f1936312c6568c1d186a1ce410b876f1b6237820b0c6e50cbe1c0a0a8c02702a2037e4bf80de82a7116c0f586d505ca2f4ca24887b0b7e3374aca41518dca22fc49b897f0cde009c3278c4b29a607ac39985c500da4f24419818280a315c4013897f00a104fe36a87810e0e20443948581031d) (ReplayFast.packedGroup 6 0x4ad4a4b818508620fdc1c484330bde323c10b834101b6101445f89c51aa22ac455d85d7082234b451c8401191a44f42328e7d018a34ec3448381081625e206dc6e5256a323c1a080270862085c7e980ad0866525c68088bd01b623d447b83eb07aa07442eb8401227a059c0628e5283a30d044758ee914722ac41bf910b0ee107263da8ef926d50616000801b0dca061468088f70dca39ac4b7846f0425061669f81e9017500062b8800082d7370c4cf40bf804e512433d85bf1c761a0404282f903910006000801b07120ff41fb80270cde17bc646801b080a009c218842b138a2ac469680ad126a119473e8d3b0a8e0a9405f85cf0ba21e1c20040bf804e10c44e28ab11aa23cc4774833d084e02fc64740018ae200020a8c3770969000600083890bde036c21583fd07ee009c2188c8d059605441ea824c82a310ac2e8802708620b2c0fb8091842e0d047748a2f133e0932000c00101b5009639c891715ee387445d90ab10764032000c027000202440128c22812300046504025800230ec0128cb3067e009c12e893b012231da012c0271876097463b8cb312761f1c61d852f0cae30248da816a8003009c49b8025073a045c0008c171836302c6088739067e17442e580e917de07ac01d867b02a2588c3758dd7124634fc19b959d116e51c425a40e98cae034c8e04001804a0e7408b80e9185e32646358001236a31620aaccdd0042078c259400188fa2ef464b800102a319ec0c24001804e01345fe80010f6a172c965885f18f503a68da802501d207ac1ce8117126e3c040a88c6f186631742e8847d02aa193cabc8963030a1bcc4408e8125d9055610b85d10f8e24dc1fd8af71b7622ec855900d0f7e41443fb837e82a30e7478080e9022e24dc01381510122314c5de8c6d02aa193c0c2c1eb0076172c3ec89631bae216485f4155926e4ddc2e682090e4d054639c839d022e24dc6148c2702a2174423e8aa523ae194411e8c2b136a219a074c155236a03a20aac39d022e31bc6198c01108e195c45d8af707f503a61ce8f01004e013408b89370e7203a40488c53290e2fdc5de953318da319c2e587d910bd03a66148bf1184e174432b8aa4804b009c01281eb01d2055460640e9804a07ac0748155188903a68da802503d603a40aa8c4881d300940f5893702d60f1c074416b83d606140b581d102aa30fa0e8c0910ca23c04ae481cd87d204d20c2c7390f8e07ac1fd8af71c3a22ec0b582170a5e1dbc3b68c3f18a60fa41a0930d102505ae0f58c2502ab0fa4074d30d0075009649b8027066a009460b8c1b181630445f787390ba2195c06991c1236a5662012c027066a46d40128c9918de30cc62e8c010f8e195c10b8341122e347c4cf4025a36a009c19a8937004a2fdc5f88bfd17ea0d040484025a36a009c19a804d126e00945aa8c2f18d631642e8865701a60d0405783ed18f61bdc06e8a911eca3fdc27f80fb16521374307831515062a3452a8ee91472243c3a28a0f06fd00061a080d30cae174468389170d821af457b8dbb117640f4307905106fe00045074025804e0cd402688b90f8e009432784cf0cae0fb45a48c2918a6488c636834101d2177c2ee816b15622aec0aa89a3147229fc828837f144e04ec17d416b86821ce43b7876d09ba20fc55584e509fe29a47438acb158e0ab412089c681d3314c1a08c6d0e7224dc07489eb157e2ac4743876f09fe137455540258e721f1c49b802707f62bdc57a8e1d1b7622ec014802502d630a461385d11d1e4ddc8af833d069e20dc04686bb0d8239ac4d98a4b1406322c11d898d0976132c27f896511ea061c61281851855061e57a82790e721bdc69b84c304c506166f885cb0cc255dca8792c9023e3f64a88416b8f8e0fec57b8e1d005222ec39c82170a5e1dbc3b68c53107e0d0473c903d13be26ca0b3c7bb178e0e8a0b0c47d12762bdc57e8af51c3a37a42088ce500520e8407ec5dd0bbe0d1c0b083a90756090c11f80fd0d9d058623d847916ba288cacf898880b301642154151987630cc6128c0b184e2ef461840b19d0214aa057d36b1d02334a048c5d1042e1f1c39c8d430a5d01de1ef809308d6009c5fd84b1066e2f1202cc3a3001a1cfc2624027882a009a02acc4900b23002013c01b191a009c02a801b080201dc1fe85cf015e10ac23289350122109c05883a3155e1f543a481171bf22bcc4768943191e1bdc23e89791632087c05484ce816324d402a801b08021cfc6fc8af312861bdc23140918036009c1f3809107461f54ad78df88123006c013809107ee02bc232842b00ee0154200873f01621bdc5798c8f06821312058c027128637e2057ced3004d01de0e6802680b311f446040278036323400d815100b2009c1f3839d071201dc1d1873706ae01542008273117e175c37b80b1191e02bc1fb846b00a60d4c1f08fe7042502be2158935015a10141d1888b0682403496787dd25da2afc28182ad0556120405741519fa6016600d805508020ff41c4840500ee0e8c4458571015a10ac49a85cf004e0f9c1ce873706ae09cc0a880b1191e016436a853128920fdc1a0900d19ee1f745488abf0a060ab41558779015f093c2934059926a015420083fd0b9e0f9c1c486f7098a0cf41a083f704aa024c2678c47107223b45488b17015d009e00d8c8d003601dc1d185710856)) (q (ReplayFast.packedGroup 6 0x98491e951311ba327c3b08c2100420cdc297870b03c6134c9014055803630ea013c7d90672097c0d183e71a8203843d29162803700043554017802e0006013806100aa060c000806108e6009c02a801b1da610ac21884051bf224ac579808f0cc6250c1fe85d1084e46ac1d1818f191e32341f587a700f5018600080f5000237e44a188f712562bcc769802700aa006c202843107ee10ac6468c8f07fa11941a085d100c21aec6eb82cd00ee045c21391ab0746020c04986850801024e23e83fd0ba20d0421786f7098a25e43a38b19162e2c745198a630646419c0ce408380360004769842b004e10c42028df912562bcc647834112860ff42e88077084e46ac1d186bb191a0fac77a807b83ce100203bc0011bf22574b11894300362bcc64783411da63234232840511ee23d4013807703d60fa425981dd122a1e0c4ff84010dee1f4c02c40779bae0b3435d80011bf2250c1fe85d115e6323c1a08c8d1da610ac013843111da23dc49583eb00ee1004330849b074601641d98bcf19ed01de1ea8c8f06820ff4215842f0dee05ac8e384c5041a2a0c3a28a55165601ec8bf4061800237e44a1805500360ff42e883f715e6323c1a08ed30856009c218840511ee24ac041842723560e8c03b8685000201843178df912be21d405f894280c3006c0008ed30856009c21884051bf224ac5798c8f0682250c1fe85d10106109c8d58061074501de02a801b07ee020c0008027080e01dc31781e90125020e04181eb07d2024c33b93c8812700046fc802712be07b2030c06112dd020e0008df91286006c1fe85d115e6323c1a08c8d1da610ac202892b00ee18bc0c580830746016439f86fd13ea2b4c39140838002006c03b862f03d221d46fc895f00360ff41f580d3004e10c41ea80011bf2250c2e88af3191e0d047698c8d08ca23b447c892b0fa6126c20084cf0dee194c208827912f2490423b80f7078a4e6c25a407787fa0fac0138431000237e44a185d115e6323c769842b12de11041b9873f0746018623680011bf223d43e9823880ab000443481fe8003009c000846b26b214c402a8431085617bc49d8061080a323403b86e50b1a4ad41f58c8f0106109c331847d079e2ebc1d187032a661002041c46b228223b437289c90b1a009c33e809307be0bc406d407780aa01840009359191a1194013866f080a14c4215893b0bde02b41c48431085e020c1fe8c8f0ba201dc213866308c62a9c4f589f523621f7437e86fb07462a0c56984e1055a0aac02b818f00261b04065860c80ef0004298805507fa17440308083191e4d646468465004e19bc2f7842b015a0e242178353231a024c1ef820b16ce04ac3b6840f11da07a40f58ab12b9e0fac6968d650d060a3463c4061800214c49ac8055004e10c450395051c7e01846478c8d07d601dc1fe8119084e174414687a713ae100202ac0010a624d64013801b140e541471f949700c2015464c8c6b194231645fe8099188a01de0c280768133195c60b83db0ba22d541a3847d0f4e31ec0e4891715ee2bd45548099207a1044672898d07424aac89c8243133901de4e488591cd638fc4769505004e024c1ef807701b7555c5e2835c80c338fc47b846b0dca4d04735886f132d015600093590036281ca4b8e3f2a0a14c401380550392036c7f18061183630446078bef181a1ce42e886572615036e0c2807710b22722030c0270002006c71f805503924d6450394972a0a14c406d8c5d18a62d145fa87390ba2195c1fd8af71c3a36ec41c802907be30f455491f3011a20dc03040db8002006c71f805526b2281ca4b95050a62036c35d8dd7030a0b340b081030ba231bc4eb812e82c30a340b08c6f0cae30020b0c12f0cae30245f98bbd17fd04be63b8c3f177a31b2081c3fb15ee2bd457f8dbb22be384c736810318de300462480990119040e1fd8aff1c2639b457b8dbb26ee2a941a7810281b7009c000801b1c7e01540e49505117214c49ac89c91066216469f81e900ee04bc1fd80db15ee2bd447285d11c3a33943b68b4918de31dc5fb8c3f02c209d4955412f8c9e473206dc0010036015469f818b1066009c71f81c926b2281ca4b83fb15ee2bd470e915f01b6275c05740779c7e23b42358077139a1244964839e80ab000400d8e3f11da23e4a828a070a624d642358027099e1c9c0b38055078e3f8c1ed8393030a30046048bf5166a2fe44e48739025e555c7938ae717fd059e00085310e4e006ca8284cf1c7e23b447c88f526b2281c0138c2318362ce46078bef18261ce437b8abd181a01dc097891510fe306202ac001003654142678a070a624d641fd8af504f2059c35d818500aa30f46328bf518aa04049204055899e0fec57f8e131cda1c9ca4b81d126ee32cc63f86f700a907463939497068e44b461f8c5118921bdc44441858dd638fc47688f92a0a009c03b918d07be273448a95cf24be359c49188a72435059e000801b2a0a133c1fd8af504f22bdc3e385310e4e4d645039497139234fc0f492030de6059c62e8c5326861ce41ef883882cf006c0009505139234fc0f492030de6062c41984cf07f62bdc70e8af50f8e14c43938e3f11da23d49ac8a07292e009c8af80db015e4ddc6598c7f00aa01dc1ef8f270601036e4738347069e1db43b5820b042a280c0498c3e8003009c00086e51fa6) (ReplayFast.packedGroup 6 0x301c65483d90cae1ee401281190d76040c68341198cc2172cabb87331cce4b22012c001002e32a497b8afd15861cdc3dc8b690bfe32c427f8025103a2042089c001002e133c0898cbf1956302484587b90e6e0f640698d0701d24bdc364834515ee256497288bb05b20e0a089c97b0002005c2678b69180e53746548c8507b2034c3dc873725ee03a45428af715fa2bd457f8343068a36ec56182791c2654acad4809b09c22e3c3ab898913e226a402491570291044619c83e701c21704452825b0221040e2e685d1102205ac4a3850b21de047a030c0610126040c1fe83f70712018420085cf0226046408b842702be22846a083fd0802173c64680010862085c4508751084e0cfc2e587d907fa100c217803b2af2036c79b943311a61aec37983310de220cc88f81a1025e059c647863104d24da43d58cdd247d059e2238b9108fa28cc0f9412f802e27ac5588a2f025d057e0008017067e0e2420180ad0bde27ac5588b07145e00ec35d895b0882247c2188217025f365c3b8411982060ff420087d90b9e018448581190ea22284097411982060fdc03080ad085617bc08c41138226040c1fb838900c2057c9f98117086200042138401191a0ff4201842f0002085c19f85cb0cf61f6445087f9025a00ecabc80db1e6e50cc35d86f30e820c94378818b02ae1cf439d8b47001626444d38a8113d2011c0b38a0d152209fc9b68f6482cf173c6dd8a63000a1a2c4988ea082af005c2e7939d15f2106a097c89f1f9a284c28680e31e29044e08183fd0802173c1fb8061015a10ac2f78113022e04660008017080600ec08c86bb191e111c77486448227040c2f7842b015a0ff41fb838900c219ec089804b0542055a089c0170b961f6420085cf0862085c0898427067e272c68695790ee21bcc26e88ab1ded044e00084030802173c2188113191e046601d83e900de122c45a923c82273ba45178b908207000449080610126000408980610126046402a810300c216a405f80170b961f6409788a112f6234c01d957901b62db440d8c87184620cc6ca86bb0de6245c5428c7d03162bdc57a80cd0e76001413c899282bf22843a8890b1f9a1434071866a8233000464294dd0002040c02a812f197e057c62788a100c204b43ec85cb0232000400b833f193e2da43b08c21299e245c57b8afd117629946f48fdb168e269c0238289064a236a0afc00126c21d8448b8af504f2242c450875102be439c7e6415f9216251c45087510fb23f34264850d04ca038c57692708207018408180930002044e32887b312f6321a081c06100aa04bc08181670226057a0b3c001197e32c4089816682d71c1c2f4864682cf005c0008c9f16d219943b08c21004a14bc63187070bd2252c28c410382060154030811902bf25ec03b4103800201540308c8519625214a6e8103025f045c048825c8207040c08ccd4d0a22055a081c001002e327c5b487611842533c48b852f18fa4ddc57b883f10820d0c70e8dbb11762e843b786cd0c12065c75b409385321f64104922f0a6d018603083b500c2024c32787d90a26172c2f58f990a8613f402685911411024e000810307fa0fdc2018093084e0cfc2f7811900c104ae00b91608233005c48487d90a2619842e588111f32174435f8ba4820700044908061076a000406580550126018400b8117023232cc6048c510e72040a08cc11712f6005c0008c4f290a301c081c33f08c203a207ac7070375024e521806180c2045c049838907ee0ff41f58c8d0802109c07a88a102063504218409788b2025a081c001067e100c10b816b0d7e036a07ac017067e0ff420085cf07d60e2426780ad085617bc0af8a6524f225dc93b40938002248400080930197327c05fc97b1941024e02a80610126045c26780cb181216a46118c51017e0fea065c05500c2024c450897b0195036e4a388a10ea21f642e58f3728662eb4198806b09a607a47a083b10fad032e00084cf189e35040008c070ec2308435180bf9a3e211a049c00100aa024c490409992f631d2049c017022e02644bd8ca11966422c6048c510e72024a04cc001002e313c64f9485180e5374049c33f01d1023e3648a0280c3000448584cf00c2100c1fb83fd07d6323420080d30122023c3a888a110fe3f343ec85cb122a13fc28684c9113e234c1328a131b2a00fc0b881e303ae1bcc9a4870a81230ce41f380e10d4d023e00085ef08560ff420085cf07d6034c1c48403085e133c026843107aa1f642e5808f11b6234c19b83311aaa21f4048859103fa323c2dc84ff06b6122c01086a10105023e267878b110248bc24981e3011e1c2c901938f09a5023e06983d5042e1bdc80786bf150605ac1478d2d06860d147ff8d2e8107252c0bf843b2386134a030c4cf00c24d8419a804d11421d4448587d90b9621fc7e684c92866227c46d88d3122a143411e826514260c946ca80e309fa05c401f81e30a8a075c1df87170e16129c0d780c5213a328c02a808f012631ac0418c1081273ef4a4c408f8002327c61080838f8e085c3c983fa80f725ec61d40618002133c013833500aa01dc0308c6b182231bc3d78c75107a31f203bc001197e32846118cb3042e5762030c001004e0cd4030897b19610186000802700c201dc4bd8c9e80ef0004267873918fa25ec61040618002172c3ec84cf1066))) (q (q (ReplayFast.packedGroup 6 0x45c01580750b9a173c2e884010cc224347f0881102d6142c287811f0042124487240758002005c08b83c70e6e0ff41fb840313d62ac4089814b00e9044e00080170e6e27ac51784030f7610c4089812b0ece0e042208447067212c42458c8e8227005c06280d307d619ec0258d4d104a057427f840101ee3caa03ac001002e100c1fe873713d62a0c3458ab114ca2afc5068117073a0fdc45c80750c1a1aec1e3873700760fac1ea84310fe628246a08339106622043b68f6717b101d639b842f01aa034c0668375153a1dbc4d48a251492280c02383dd048a090419382828057000464683a30e6e0ff4201842f11d20d041a1834506d60db41b4802b0f76044c4278dc709c21d5c5658a5d14fa269c52381410092000416684d30862323c1ce83c70806122c5048d41067210ec1ee9541096e22942c381d900ea10aa0a0c0171bfd01d6440839d129601d44ed814101ee58040c488f124d216d43574075802e213c5698b191a5e54c48a591e7054e01d42438978822700041d187bb08621cdc20182dd002e044c586895b0d92280c6e34113956a2a1c3b8808f0c1900ae000836d06d60d141a188e9191a1cdc1fe8403085e372427084e30eae29f40158a03109e2dac5588ab91a8e34b413c8dcb0c1a403c35d803b0876063c0d683eb0ef256a41ea81710a9e10c444e8d2f1a822294215402b8002005c217873711d20dac1b68dc909c21d5c53e84e30682323c19e8c8d08061b243068a831512351c52a8d0d1a8a4a1c4198a09091610c45bf83d508020facad495790076423c2a886f3066e1a4426940238002005c030802507120e8c39b83fd07ee100c0b38023109e113410c837b146a28bc5198d0d13d62c343b885fd12b5008e0008167004a01841d1838907fa044c3dd8431191a172c39b83f7080610bc5048d411102060c1f580d3032e19840c2819d0ba21c1cabb87310d76134c0ec885d085600ac51a8a3715aa372c7098d2f0c2605242ba80228057034c4cf802b0ece2bec30989a7151a0124782419d802e034c4f5812b145e1d9c4cf41978002005c1fe83eb01a6100c21784010b9e29944f5819113b22a44541868b153a008c4f7877929ed060e19c83ff0545059e000802500c20e8c1c483fd02261eec21887b50e6e0fdc20188e906820cfc647842714120ce424583e70546550425884b707d601a422081d901a62ee40228eaf02921b244ec81671176493a0b3c001002e0d0c1a28a03067e109c1a08c8f11d210c4504833909160f9c419908f2a8212dc42a83eb0ae607644ec80d300460522089c00107460fdc1c4840302ce044c0c28183109e113410c837b1b6235120c2c001002e19842e58403089e1b2406a819106fa17445198707161a55dc398895b09a620cc056833706ed060e00080170cc2189c2e58737080610bc0c185d10e0e55e4abb873107d61aec0ec80d3030a42ac01589d9157e28d40a48d0d2b022a740118a73001106162ea8afb1406292c3098dc52b01044e000838907ee059c1d18737080623a419f8343068a109c0e683eb01a6044c0c28a0305b2213c22683831b622daa0c2c017089e1b240c2860c831f1aec35f88428227044c30741678002005c1d18737080610042e7816713d62ac45418a2f031e06445b5884f0305064622786c901aa46a20c1c0170e6e27ac5418a2f031e2ac45b5818312ae22320c7c0cd214e25641be4183802e1cdc4f58ab116d6280c4aa841a82cf000400b8737080610bc1a0833f06860d1464784270916059c27087570306016c427844d04322dac8db8abb161a28e4ab3895a8307005c27184e1136624440c1844f0d9206165468a8714722c341c1876912b5060e4d98911228505c62e78737085e0cfc1a18345164e004c31b8b3b09c2275410b8eef1ef5059e2e7816707d600eca0686bb240a10c20b3c5cf01a63dec089ce69151220cc6868a090ede085c2184025804a040e63b809980020262012c001004a032a074c1791b2a0e32012c061004a03a408187b90f8e059a081c01700c2015401280e90226172c4bd8cab0e6e55e409a81cd0e0e4b241ff8c510ba20cc40818c2282cf19ec2e58c190fe6012c6a685450a1638cc01d41138002005c2e58ca90f721cdcabc8135039a1c1c96483ff189e17441988c2102070cfc7988ec1158103a602a8025020601840748167002e25ec5b68cab190e422c39b865125ee2bdc70e8dbb000a42ac5328c65067e314401d848b0d7650345d090d3184503a6012805501d2040e1e3825d04a600ec88f8a0881d3005c000806119521cdc3dc8c8529ba1ecc65f802500aa4bdc57b8afd15ea38748558a65158609e419f95a9189e03a4380917503d600ec1f480f71b5e1aec06281e081d30cfc07482730e323532074c0010e6e2da461094cf1089009602a80610226009408b80e90206059e3dc815f92f632aa081c01701d225ec5b68cab1812314439b865701a60cfc97b91c115ee17542e98fb51c3a22ec855898d043256047bc89b281d3000400b8b69180e32a4627865701a61ee439b93a1067e2bdc57f80e9209e38746dd88bb215647cc70985d31b722bec10b8219131a269c024819113660b649f38612804b000433085cb121a009465f8cab18120f6432b80d325ee2bdc57f8dbb1c26403c383816b0e6203dc0ec8142804b25ec000890d0cc2) (ReplayFast.packedGroup 6 0x1a1c99e891510ba0cdca66418980022da470e88bb1b5243248288ef30afa111442940a78002005c65f897f0252533c01c8ca918724dac011875b014e318c0c48659031e2afc58b85ff294e2f6427f890d2b4608f476592c91dca0cc41198bc1118d063e0008017014e062432c85e118c632c465f875b184232a45b4936b0bea387445d8ad11b5243245ba8833107e137452d833d067e0d0c627848b121a568c7f0804d0e86172c9108aab097612fc0108d2905ee08dc0cf82af078a287c320811f136e462c787818b0da2115c35b8434831300046318cb1197e1d6c6108ca926d632140c48abf15ee529c97b848b031d06260008c6316d217d470e88bb1b5220fc52d833f189e122c0c48ac315fa4bdc0c7c6550d0e301a0c4d2e70e85029e0008cb1197e1d6c654873718422da49b58341177a313c0c4890d0cb2029c5068abf15ee26e42ff911325ee13fc7328811009a301c55584dd29c641cc5588abb02763ba451c8289166e41440c2ca27064d029e1a087371c3a22ec8068da921922dd4779837f098220fc22280a7030906260008017196232fc6548bbd189e1d6c5b48c8503122afc57b8b170bfe4bdc32a8629180e25e423b86868313005c1a087371c3a22ecafa900d1b522dd477985db107e11140c2c9b303ea2632097c001190a0cfc62784dd16d217d433686870e86013460384bb097a2aac32a8f6506763f1c2f186d10c9100e600080cb000200e409488a11a8200040948061804600de3368036807300040118129025e25ec61d8061067219b401c406180c201da097c0010252008c61c8cbf290a04bc0128c4f067e0614489812b024600ac64286d1180e04040a94185800204a40128023030a245c0008023025600ac16b8c84830b000400b8c39189e0cfc57b8a65000204ac0918c850bae1b42097c001187204a40118c21030a31f4030c64f006f1f642e58061025e4cf417982ed11b648bc0f18036830b20cc0974183a5923b2a0b8c6f71d7105be4a5862a82db1f6c4198261114249920b5c16f004104ae3ed866d0b9657ec12c812b0ff5052eacd92c8825f1f6403085cb217e4cf2095c51d260e48ba091c0bb087e350206ac5c300eb07a404b40618fb219b401d951f009a48bc1508f37009f0cc4010404b8b9605b2011c001004604a2015c02503060ef2012c3e70a52068a011c04b0056008c01283fd07ee0e240308075009e10c203ac02b022e0f1c011864f0fe6044c5048d410672133c09e80e1121a549417888a52142355430b8914809f000400b83c707461cdc20182170f760f541f581350802173c4f58ab1145e1dbc3b6860712ae0e02025c02507ee0d04647833d0056045c011864f07fa018402587f3022601d2025c001002e0d04647848b06d20db41b588e90b960f1c1c483a30e6e100c21887bb07aa0faca24957903d61aec0a688b5096603549bd84dd0b0a012c92e80ad1cc21972025c26b009e4a1447788f12232136ca84402b80c2008c012838907461cdc1fe83f70056012c3dd84311412048c41985f90ece04ba091c001004a01841d183890f7610c42e580230c9e1cdc1fe83f70806282419c81131066133c1f580d30256082c09e8427029617442fb87070e521cc42c9911f09a61b5c0f182e702ba111c647894b02ce4b8466e848d0b824ed4091827082cf10dc35488f31ad2263a0aec01706fa382c4ad414b8002005c1fe83f701a61cdc20189eb28ea2a0c4ac8610827b0ce46a083e701c204442e0412b86fe36c43b84111921a096c12b9269259217b498d404b802e00ac2e5802500c2008c327838907461cdc1fe83f7009613742fc860714ca27ac55f8a2f06fe085c2188d41099a114a025c02b00c2008c012838907460ff41fb804b022210c4089c1831411044600b8737042e43248398ab10bf627aa025c02b004a0184011864f07120e8c1fe83f7099e0fac06990730862005c2e5873714123504419888123623bec2e884ff0e0e114c32588110e521cc471981c5121a52b2015c02500c20e8c1c4802300561eec21887b507ee0cfc2138341191e0cf42e5864f0222125402584a91a8104463278075899e2434022c48b1412350419c83e71c8222d4070861724d100ae1fb8345068632341d1873707fa10bc01584e11596269c0228075025a011c19f84270682323c245940d211e10c41928217115101d600083a3191a01141fe86070806133c1f58075068a0d0c6a28abb14720e0c923844d140501d619f8427121a13741a2833d042e0b64218818b0fe628246a089fb10c2365445b404580020d0c1a2842f07fa138456589a70eae289c301860709ba0cfc2138341191e0cf42e5864f080622e441980ad109e1da4501844f070628d45198de915862824218824505f60c9c0228047050214f4096813d047a133c0cc8d9f0a1e058c2f3402b80020fdc47483a30e6e0ff4201807500561dac55c8dcb0c221aec01d818f099d00ae1fb83fd07461cdc03a88e9106600ac06ac03b14121aec2188611042e3bba015c001067e109c47483fd0806133c0c7861115123434015876e80eb005c000833f084e193c201842f1172031406a80d30c0a0dc41b783eb0ede466455d8b0d1346256c419884f109a2a745049183144a10c402282fa805702b4419820b042e0444218402380c200941d183fd07ee0e246468023078e)) (q (ReplayFast.packedGroup 6 0x5c560436d802e199a1b5c01707c90da600087b686bb005c8af42ff802e0bfa0f0c00103c10d4600b927883bf00040ef433d802e2d8a19dc0171e610cd600b96248667005c9bb41a580020692197c01720750c9600b91d68647005c976431f802e3caa18ac00129b90c46000954086030004a4242f98002538a17bc0170a650bce00b953085db00043f442e5802e106a0bec00102f90b8e00b8b7a85b700043d942d9802e141a16bc0171cbd0b4e000875a8253000409442d1802e1352165c001294d0ad6000950c85670004a0b42af800254aa153c01727390a8e00087608543005c8f9429f802e45fa14ec01723610a6600091e0851f005c8374289802e272a141c01713ed0a0600b89f484ff005c4754275802e27aa138c01714c909ae0008b6884cf005c3494263802e1a4212fc0011961096e00b897884b30004627424f8002100a121c001187109060008c06847f000463a423b800232da11cc0011951089e0008cbe843f0004642421d800211d2106c00110f908260008c9e83ff005c40541fb802e20220fbc01712b507d60008c2083e7000463140cb909e1e8a01cc0010072032a0f3ca09270a029a0b3c167086a46947af41bd9296178c07481bd09e6010a0dec949037603a49bd86a908720aec1b1806b0ace1b7402141bb92961b6442d8412835f03a421c831919ba1c442b286b880ef1aec01d4039800204a403b8023037600e436880a6807306f461d8039037601dc0d7802303e62bdc97b81e703e907ce0028c65039230240f981f5835a321a0f9c65525ee005c57a87370672175c4f5833f18a20f9c07081ed914a35020dec97b035d00e60d7803902bd06ee01181bd0312008c0de8039035e25ec65587b9196630ec1308e8100ee07b455f8001004619643138cb318762db41308d411412044c0ee88811812137427a87971f7e21f45588abb059a0bc46968a39027a218c6978c510376152419f8a731ef22a720f6c6590f722db470e8ad1000a35144df8c65041608440e48c091a8204f44408c511a5e0cfc2a488bb22463de45a741838cb224341ad89fb030507762e58d411d4e114a0dec039035e25ec6558cb31876098474080770046321c0de81dd15ee4bdc0f3c655022630220eec0230da232ac1308e1d26ce13740e241c9923e1a549bd41c58002008c33685cb1a82282408984530c4a16cc8f08e63067506f600b87b90cfe09e46968d4704e6175c43189eb0cf20cfc1a18c510916503460486551a6e4bdc59d8af709fe387433681d0835f000403b8023197e04a40de81ad000200e465487370f722da40118c85035e072497b8afd15ea2b0c672827929aa56a46e78f6512e225cc11e85e30da2251c31c863301ee23a42ec8773189e00442528914837b00040948039195201dc01181c5157e2b0c70e8afd16364bdc32781c9190a06240de82f71a823ea40e841bd95a238742fa8001002e32c465f875b19521cdc6a08a0903a2584c2d99269106606f49b38863101226645db41c9800219540898c06838b00046588039197e1d6c0948ca90f7201dc01185ff09fe06bc32c81890392071458c8ab503a3172c504845310660b8a0e4c0010cb20bdc83a92c9207e313a0e2c7b917b208f40de84ff0cb207142e58a0908a620cc26e93671fde218a0e2c6270f721cdc4cc8a770377005c50481bb0a0a20cc558854d0f1906f600b80010dfa25e423b8481090a318c627835b121a39020ddca091c4e2f720d7c00109fe00e465487370f72008c642866d0b96282408984531066301c26e86550ed6348497b41ad823204be9c28a08814f19b46a0951f114901de000803900464dac0538077025e04a44bd8cab18461cdc0d68abf15ee4bdc32781af190e4dbc0ce8881114a1d7c7f08c50835f195460485cb2af200ec99e885d22f62204452875f03aa1a1c62841ad8002005c4bd8c23042e32ac0948e1d1176298c0028da921a64324632895512ae213408f837b1d6e23a41a1834515d62d8c92381a38de655e46044199914a234c46a85c3009d04be03d80a6823f178c368816f231602ec3848e67004101de00080a700724dac0118e8104c201ec094897b130232cc611807715461a3410b8ab11576351c67289a3147249f4632812f190e047c65589b918a24d5419f82471a121d7c0de837b05020b6c4498a22823f005c6328cab1a8e26e452a8d2d0c9e2db40e68c09248e56ac08f837b06fe27ac09d82850482062422682fb166e289a0c4c6d11085047e00b8fe1121a48840108331039a0d6c24588e9068606242b9937b266a07a403582b3086a10dc0b1894b21d6179435b86f3023e354a0c4c1990da24cf416681888333462c8e6870703d20624166844d0706031414f86248313005c5258c8b142e565a097c0170caa30240f5803b0d2a1b4499e937b0bae0cdc25c8f3107d23142053c00100724dac0118c391952533c65f812912fe029c0c48c63025e065e08c933d0dc6217419b819906ee4f04452412f800232a439b8c21190a04bc51e8abf15ee4bdc0cb8c4f067e2542097c001190a32a44bf818918c625246108b691c3a22ec6d490c90afa296c19f8c4f0916065c97b8af504f204ba0c4c0010ff230840c48a3d15ee415c97b8c4f0c9e065c642936f033f3f84452819d82324e140ccc5cb125e04620cbc0010caa301c0c7d5790076) (ReplayFast.packedGroup 6 0x10ac00c85cf0e7e0b645778b0d01a607dc03b83ea825f048c06a802512f609ac1218239047e0c540f982db068204ac169825f0e7e3ba41448a83145e2bd456a9067122e1f040fa8a09106621e40ff81fb0dae0aa401d817d0aee1b32095c7e50b96215c063830d03c61c2c19b84d30e5d048e01281138e0e55dc08986d710f1044e3839577061a0cdc26940d58b8e009204bc33900e24dec5d1887903d20ec404b40cf8762245425b40c790ae0662061c93316f2417a053c0e9152e25244148827065a0a4c160856508b205aa028c94b01d21ae42b3856506c64ba201cc6dd00d500ae58381f6804b029c01c8c8d07ee0e241278023117201443c5803704e600940158427191e0cfc06a812b039210ac2f7812308020fac2eb8375051225cc242848315aa34bc3e6854b13762b22015c039004a109c015812b0801014605387b5007232341fb8389049e10bc01183a30e6e1eec21885cb1a822824089888110660fac0978427067e04ec64781e708560144b09829902a21aec99e82cd0186113c06384010dee175c1ba8281090a120c54f8b9b04c5031e99e82e7223e1b8c336865b02ce0d8c66e9221276a23b48d2843c818707dc0ae8b0d161e031c0678a3315aa0dec0618d2e82a30ce42e5866d04fe1ca430b868082770fdc19f8a0910663504440824f000a111c23e8a3d162e096c68586f30802462c0c481ad0d762b3c215412f941220cc6a08881067200e41c4873707ee093c01183e7008a038464788a506820014223842b162e04bc35d86d1116a2b3c23b825a825f00e412783f7004601146478005162e35041f3833901c22294215866d02a2185c092d269024901161ad866d14120ce41f3848b008a0ac418840af9292208464a40a7807232341fb80230252029c057812f0802059409d8427006e0cfc64785d70712093c0b680d5039210ac2f783eb06ea0f341448973090a08641088ad503fe070c2a58d2e827704a409d80ae8307122c0f5869507d20afa0b2c039025e1004011813b084e00dc015c039049e0fdc0028a3d2aa600ac1f5413b8046024401b412f804600dc095c12b004502be01c8c8d0252029c1fb8389049e10bc01183a30e6e04bc056842b001a02bc21882172ad62ac455d84111a8e34b413c8a55147226c47438ee12722444c43182f303f6352c11e84ff084e0a942a68c8f0916059420086f70bae096c1e689cf0eae1a1c0e081b914360fac13382cf12b222a409d838282cb122c2f0865928ca243476592c91dca08cc0e240af80723234097800d085602b41c483a30252029c1fb8023067202bc20086f70bae0594647819f084e122c1ad83e709624dec33687f3056201120b2c0390802175c37b800d085602b41c483a30e6e0fdc217834105a20cd41d986bb14421b0a057c039191a04bc006842b015a0e8c09483f7004619640b28c8f039202bc213833f03064cf437186e70672172c6a08a090fe6584c3f7816708ee337468e870d047a4b8414d416785ce115caca871b02cd060e13f8022815f060c24580af0a2a54f213fc1c90cb2178419c8d4114121fccabb86172592337418d81c507864dea0e2c43521c644f20cfc33f0e6e0f3419183b305120864108848503862b5443141658046196401c83890e6e0fdc1278005088e2afc58b81dd02a2137435d8fb919aa07da0a8d5770b9635043f986f32592196c6f28321076904be01c838907461cdc6468129014e093c1fb8023025e10c40b284010bae067c6478949038a109c245835b01764ebc0a841c58e6e1d8c4ab833a817719b42e580bb2a3e00ec8c581e9009a1a042d88d951f5a0ef20cfc341172228e413f416582ca065c64741658cb21784218838907461cdc12784470792067c213412f8252008c09783dc826702244518132814f008c05380370247008c3688122814f00e4053842b015a008c36883f70712093c1d1800d02ca10c410b8da915622aec6a38d2d14723a1c77082f31a9613fc21382a5191e02ec8c5869d129613d49bd83d682cb029c01c816500461b441688c8f00a3252c0b280230da202ec8c58a09038a07a438484eb09ea01ac66e805085a30ce401c83a3080210ac1fb824f0046001451e8abf136208f4336803b0fe6185c1f581252aa6109a0b2c1890045029e01186d10072062408f80a701b60e8a053c039049e0fdc647844706820e24011816516e6029c218416580720e2439b824f07ee323c0028abf080256a4506834112fa10bc01185f5109a0f742188217172226e451a8a2f1a1a366c13a90c90bb20c9c0b28a6b09c9059612783f7191e111c5718ab702ca0b42193cb91145e366c10b884d109e001450680cb15c2292c512901b130e0c9c8b543dd814e008a092c33907ce245484785c1077612c4070812526b90f5e2458eaa879b421414443bf928e129206ac8a106721f6ca2b88db01aa36520a8d33d066e115c0a843bd8cda462c2e580bb2a3e00ec7e381e9114a0134418943e876b54f421340af86b62434b0089fb28dd005e00b80ae8743005c1d040dd802e03720e5c01703950ece00b87dc823b005c08e43a9802e2062189c017062502e600b80b880cb005c2314001800201921cfc01710590e3600086a28703000448d40a3802e028a1bfc0010de102ae00b80aa8213005c0844377802e2b721bac0172a650dce00b8aa886e3)))) (q (q (q (ReplayFast.packedGroup 6 0x1f942e380c718ee32cc35f873f025e30247ae8d0715061f0413a8c23067e01c419c8c5126f6122c7ee412f844e171c63b86bf0fca172c643957901f61a042d88c2306521f0426e93f4814f01e403b807b0049006e053801a823b1c3c0f186590c021cb46a793c0814f01e42048077004a172c3f285c712f609ac11c823f00f6087c16d86f7014e215c0638a090ab206c40fa88810f82245c57b8afd15ea36ec561911722264b9c27f811d06521aec26e803b055d029e012807b043e1bdc2e382db047e174411c826b05a6097c05381f50f82369c48b8a3115fa2bd428185011586104413c8b8f170a096a053c071141203ec19c937b10f207a425c84b507ce11dc159407b81321f94053807b025e013409a811b0b364dea097c0a70cc2171c3f285cb0a863f04287837f00420cc403a411baaf207ac8ec92c880f7029c33085c700e20ce46a0837f03d2567403a407980f2323403d807703c6323c12783f7000a28f422383410746021c01285c701320ff420086bf15160fac01d9579025e00040e981d5086240a421383e91b5e12cc0d5821c80f301ec03b802500f2089c61d8c65023600142238af7044e32ac04385cb0b8e026463b8c870d7e1944545891718121f0433d82b9184501e603c801a8133078c2e5809880f301ec03b802502ba171c4bd823f0ba208e413581e30b961f9404c821f05b61bdc03c86bb02da215c504855903ea22043e08675150a341c12c80c5048204541f48dae80f30d0403c8443088a078c2e58099043e08e416d82f7047e09ac01d816504821fe442b80d3141207d43e08a85122e1af457b8af5149622ec531827914f2435c5958d850aa101e60f185cb01320b6c10f87e5047e08e413580790d7605b48448a8b10ae03141208a090ab219ecabc81f51102074c33a815b07d2096203cc1e30b96026410f87e5047e00ec0b282410e96215c03c91d281331c3c330873080f701ec647802500ee0fdc127844706820e8c64687e50b8e0ff435f80c7085602b400680590e7e2b3a03dc1510d7601dc01285cb0fca171c04c807b0486031c0b6c1f30682089c10f86f705b608fc11c816504be19ec39f815680f701ec04c80250b8e1f940a886bb00ee25ec6558c650236321c63b8005088e2a2c3288af71812245cabc87c10d024c546114099804a171c0a886bb00ee05b46558c3b18ca31dc2e88227088e171c63b87e5018e32cc39f8aef1dd2034c5838c0903ee55e44198099259105b601281510d7601dc4bd824303e6171c11f85d1068208e43f285cb018e097c39f8ae91dd22afc541816d12261f04172860d03ea1374069859d048105b612f82391a0e3a1c12084ff039a3534165415182a200942e387e500ee031c01d805502cb133c0b2822702d73194604922d18ed0596267872702ba0d044bd826b0472087c120823f05a6097c37b80d30e7e0a9c57782810646140c2228443153e243c570415d92f607ca0a8c025014f19842e591cd0e5207a4964887901330cc41864077804a01dc078809907ee009403b8151049e323c223834101ea039c20083fd08761aec54580a682a302641fb802500ee48bc1278c8f000a28f464687cf0e9243742008123084e554c053c0a707d5048e48593aa8133009403b809901e303d406f812303c61c2c247817f0106075c1b1835b01e1048e3e7922f02a207a409141518f9e48bc087812390f2234c46a85c92979043e36b84590762043a07dc07126f6247a04cc0990246321c61d8c650236009403b8097196605446048655190e089c0028a9113b2111c5b685cb01ce31dc84580d323a62a2c0c8837d12a62bbc2bd86bb145e1d143a387651b3603ec49e4151804a029c03b4099803601dc01280f512f6087c04c823f0f9e1d242e580a704820544485887f1c6200840f1870b0e5e1b5c2698879217d054612c82b52595029e2e5957900761c2c36b84d3245e150204cc0e70049025e3e7893310ae09dc016906080ef035404c83a3191a0fdc03b8025014e003404b83fd0862044c20085cf014e10ac39f8019049e1d742e587e501be0fac267804d01a605444ec8a3d15222afc0ae842702d614fc27f86330de60594743416b929613dc276937b298a0f5c0bc946903010596245835b01be133c3f2894b0c6e1e8407b823d04f60f140a488ef03b2483c901937b275e0b7a0aec33f0e9d05462e7873f1b762b448918f7b238e07ec1a183450af604ee25f8a00813301dc06a8025013230ec1138c7719561d740538cb3012e1cfc61187c10226321c8458651122e2bdc57e8af515fe36ec8918ac304f2384c1a18345272235ec8458c87044e31dc06f8c091eba034c7bd86c712a6280404e90128133026400d412f8b96080204cc09912f608e204cc0d500ee009405380970132048c3ae80df099e25ec120821f062a07d4169825f01a61f0439f81e1122e2bdc57e8dbb117609c456182af21ae0d14973857b1401037eabc81eb00761c2438584d310460082053c94b0e96215c074841919ba029c54b88a515da05bc36980df09a5025e03887e7012e4dec36b887905bd01de06a802500ee32ac61d8c65023631dc6468227000a2bdc3f28447022604ac643908b1966194439f891704ea2bbc3e08a2f01a6308c6a58c090672082c849407781aa009409783f707fa323c127844706820e8c089812b0802) (ReplayFast.packedGroup 6 0x172437183c3057a078c6da88d924d21702022c6db195500ae00286590bc23f84486835313f6017c96480210dc616ec3944025831204a2011c3670009006e22b8f80802b0adc21a4005800a04a2003c16f077e0082002c005002a045c04886ef000e537c5b283f6800f005408b8005012201bc0304005802a045c1e3802507ee00141f583d508620ce400380710fce282443c831103d2245466c84b8800f0094002801b074632341c4873700460fdc00a83eb07aa10c419c8401085e093c08b83c703ce3504504866d0fe6011421587d10682111c00386170d761b4445a85d70dee11dc5824007802a0f1c08b833901c20492002c015022e0f1c02380050406006c012840107460fdc12785c700760ff435d85cf000e323c2238055085602b439f8ee9005501563f2867b0076171c0f580c702560454000815b241e511a003c0050b8e009400d800701bd00160128c8d07ee093c00a81170046060c6478005162e1a1cabc818f08ee1bcc006825a804b015400a83d904ba011c604801507b2097401280478672005408b940d123e07ac48a8cd90b861f9c01186712b3a1ccc88f88d88037011c1fb8015022e0f1c09a83eb07aa10c400d83f7002a0f1c08b813507d60f54218805d0045011e023805480bb19642e581ad1412006409e84530b220bc41064047802a0f1c08b813507b207c4012c97b0481006e2e586611412006409e877f08a50066285850f122a54f200ac0bd0036009400c8489003230ec03b807901aa1c9c05e8c5118ee321c0548409004a006c3e7878b01f6030c6598015044e0cfc646865103221afc5b6804715223fdc7a6810509fe172c19484dd1d520b94541874714aa3ffc13140478d7e0cfc53182710182017200cc0bd01aa01e403b80250eba0064023824f07ee0fac1fe84010f62109a023c4cf025e25ec4ba8243043e08fc1208259067e04040698ef52a5241ac35e8a9113f236ec45d8aff055e06941c682ff04fa26b200cc0a9017a01dc03c80d50e4e006c3c580250eba03ec06180cd07ee0ff421380190862011c215405d8d7e2c241b984df089a07da023c24f067e100437b86bf085e04b445c957901ba283451e8a91162e011c3a2874700ba096c1d583a11132041a02ec7470e8a100437b824f08ee25cc242848300ba165c2a5868104c6073c5508a2115aa2c4440681f7054a58b202ec10703ca2672023c24f0d7e10bc1408283153e2c346e5890f04c607dc2a6844f089a26dc02e89b314562b3453789ab0f96139c0238611129a0bea06ec6bf067e36ec5848a6306e609c40fb890f04c6113c2268249045a322a066c727004a1f3c3c5875d12f609ac121821f05b608fc12c825f0dee0cfc2e5867b00761aec0ab87410e8a1d1c051800b152229dc7b284c709fe16641948a9f09ba4c12060c7fd04c502a605e80d500f201dc05484cf01ba033406040dd82ba093a066c4cf1e0225ec0a840a9804a006c04b80bd1e0201dc03c80d50e4e1f3c05480dd044e323461d8c8718ee308c6328cb3088e194435f80052112064454880cd0b9655e43798f4d09fe0ca426e8ea905ca2a0c546874514aa28e448783b681bb3c0439385cb2af219ec01d86f30d760374127842f07ee323c1fe8427003210ac223800508fa07dc56c8b17160a2c1c147825b0e8e366c52a81ca81bb3c04393897b04d6090c0f9821f05b608fc0fa82b504b2097c06e874102ae28f45488b170e8a1d1c955881707422ed2054c0250152006a05ec025003601bc09181e3012201342e5829501c602f40618493010e242c3e78749241e4f049bd833700d605cc14b826503f2232497f40bd8b96009400d809100de013414a80e300f20354091849303c6133c4858077012e0e04085818b017a0306113816b187502f62e58025009a0a543e78749099e24042f980bd0182027c81b81d709ba1bcc0b2897b02bb05746474165899e1c9c135824303e6087c11f825f03ea09041578341251e2a0c13a844314aa1d143a38c8b1655042e012801b0e9221e41868337021505761fb83eb245a0ff2091c7cf0e920366917812280df07ac1f493fb01b2021c249811501c212cc6d78337035201bc10e40d992161f3c3a4922f00422464aaa85c304ca145c469950910f203646d7412f825e25ec121833f04b1054611382b5025f25ec10f82411e320962053c5cb0cc2144c1f793b080f3009400d80990f9e13e44848749004214d47218e3122b6147c81b401b803601e403b8025014e0354003c24f07fa1afc64684010dee0fdc3f2800707d6133c06991c7025e2a0c42b80c714aa28240f1829f02c60572003c7e50b9610042eb83a3191a0fdc01d957903d603ec003848f039e057421580ad001a584c39f88d3223e05420aec48f0fca215c4a48a970d6a1e2427b84ed07c5001eabc803b0cf61f942e584010bae323437b83a3018e1a0421580ad001a08142d8873f10f2447c29d81a109ba001c58b825b08ee054645a843507d20a94213833f0765001e12783fd0d7e36ec58480070c220dbc0fb412f849e403c5418d2d0ba20e8c217842b015a003439f814104ea07ec226844f068605ea093c4bd1c19006e03c8077004a006c6558c3b014e321c097817518461f042eb82270b961f942e38c770d7e19449fa8d07122e13746048af5065255e413c8126825f32ac64385d7044e)) (q (ReplayFast.packedGroup 6 0x3346288347058e31dc0898c872116194448b8af7224604ac65940cd81360062063c005139a0f7c45687e500de0134063806708d200d4a6384ed122a142429f40c7800a22b4037804d0fca273443c89070ab20c3427b83310a7e274c7d4409b813602a600283df00ce07a436b94c70762245204dc005115a01bc026809b0fca273443c8907061a156436984f7066207f42ca85ab116d026e00283df0fca3414576874b128e15b44e9920f1dba01ac2769395292a3812037c00507be1f941a988c3175500ae00283df06a6178c015405b96a20012027c7e50132031a024c005115a0d4c48683df139a04d49538c79253e17b426b81210d3e24041c08857018e22943be88d90ef6013a015cfe710f2241c36c84fa8033001400c802b047207cc1138209043e1ee40248259019a1954788955280930014015820904721ee439b8019043e089c0f9826b07be012411f831505b6245c57b8afd15ea36ec5318ad104e22b0c208827906ba0d3cad48129139a016c005898d13122a04571806f0dee1efc12d889d112226742a88169021901be0028239043e1cdcad4826b13122b8c0058a81131a0b6c18a809b0c3201ba04dc2d304be24e415582d680df1cdcad4826b0076090404d899d113a0914184825b03ea0ea43798a0904be3d046ca405b8a024b9c4b88b8880930014015820904721ee439b8019043e089c0f981290142090432a891715fa2bd456182792b5201042eb8f65248219b41ae850100060d7c12281f4808300141a983df1fce178c368866d0426030c30f806928bd00ae002801912f626046558b6d190e319465087370f7200ac62880a9068e1954080891715ee2bf457a82711586339413c85db0bb2342c956830708f6092c1bc8b270f2e3f944498040805700144bd8ca119561ee439b8c650032321c09483df139a00ac8458c770ca2245c57b8af51c3a36ec58492e504e20d74ac084e100921aec90c805b00de213c039c44903ed01be138834f1b762db404681a3073d016e00286bb09a618641668261172607da024c7b90ca2245c57a873706ba2db427082e313da269c57b8271069e262413c8afd158635ec70e958115fe384c5848dbb00763024037807301aa016c869884f0892076c02481f70c12052206aca4b0d920232037c4e10ca2000c55b91750eca06d4068804921a6280a015c005025227341ef835312f6328465587b90e6e319400c8c8716da02846048655122e2bdc57a8aff1c3a2c2413c8e130056175c0378d8504e20d741308cb31f7e0d3c6a2820b25aa51341cb84410dc603140fb87650d8a0db444a800304da404a015c00512f6328465587b90032321c09480a11812195448b8af71c3a178c368802b1f7e137407740c3800a19b40ca40bf8cda0d7a037c00507be0d4c7f389cd1b2a01bc070961480df0ce419b933d017500ae00285e30da20efc48a83df06a63f9c6ca94c7000a251c2f186d90abe1d4c2bc8396803300ac00c812900de08e40f98209047e096439b834701a62bdc05f80c281a7001497b8657019b01b412040c384b208e41138af519ca415c0fa800507e61c1c03695771412030605a84d280df0064015897b195631dc6328ca118a21cdc1a380bd15ee01bc05fc5d104e102f600292f70cae02a60368c0880df25ec632801918a20d1c6508cab0f7200ac63b812915ea33940548d091846328439b8c6518a20d1c57b8271013201bc7448d4081533284655873718ee2bdc1a382710f7211dc037c00519421cdc57b8e1d2b022c243838b6d0c4e01bcabb86bb09a607dc16695c3089621946114091800a1c1c0f583f50cca1864396406f800a1c1c13086610b96026408c873100de12b430c4019800a00ac00c8239041208fc3dc812907be04d44e682410cae245c57b8e1d01224d9c6a284dd0416198404c813d2a364df2048c209047201840028af70ba220cc1ef8135139a1cdc33080991412546c026853d09ba0caa00cc0bf02be0014015801907be04a44bd813518ee2db46328c090cae245c57b8afd15ea38746dd8ac30152308c869809100c102a639b833900ee4d9c26e866103b9006600283df121a0d4c1ab936b026a27ec330801901320254964864a8123195c2e886bf201e0d7403cc0c9011901de00289cd07be0384037c8332c2a0982030c0050bd224343308fe12a362042015c02b26d6018411c81f3044e08240fa873700de096482b8bbd12fe290412f823b15861d7c038c881033901be02e812880c30014015936b0bc219648688627025225ec4c08025014232ac5b68c651942308c604873700ba31441a3824700c24bdc10982cd00e228643af806f0b3e2ac455d8ce504ea268c1d6813701f901c61238737157e2b1c13889a3148a0eb409b8287050a083c59b8d0905fa0612037c00518a232ac650873701420134611865914321d7c27f88811556067426e8fbe80c331441a38cab19421cdc6118b6d15ee2bf457a832f04e22b0c67285df14321d7c684830b0b3e11ec55b899d1312002653a800880bb00142f0865921a23f8402e891509221c346da93d70b121b8c112944c80bb00144e683df121a178432c90d117f6531c03483c30b1208dc964402b800a19642f090d100aa00ac09483f30672011c84085c1013226f202ac0050456088499e86a4808f001419c83f30cb21784ae28bc313e6) (ReplayFast.packedGroup 6 0x2db46328c23190e328463b87370ca2237c0ae815f0ae605042258449073e292c54880b901562ac403141418ca21cdc0fb8141161a2c1c55a878f14aa0d74869936701560cf20afc00503d64e541bf80e51b5e0e6c07b820b1fee49fc3b6415d800a00641e3815b0ca2028401d80010d7607ac6ec86f30cf603749fd89cd06a620cc0ef884f109a05641cf93ff0b0a2a448ba8b8901ee13fc19488cb1056081c84888ed0781056e01d81eb1bb24fec07095bd0042447ca664159800a02840008353272a531c1bf8a610c7624540729607251a0e6a0a8c053003205240298019078e045c0a14137800a045c054835306620cdc04f84d300d6480c21d84ab0042155c3588a930729045e00289cd03d64fec04f872f0da6134c9ca833706c9027e38487d6810b0ce42e58d410fe619b40f380d50f22185c3948085116d014e0298019013e04da06ac005272a57146ba90810642548a067c6d10bc600143368a0901860f0c00e8422813f00140368053800a22b419c805b00320f1c03b80e100a603044bd8cab16da31946438ca118121cdc2eb87b90caa02fc63b8d41141222044528cb30532027c428857301aa2a4455f8d370f2e1e6411e85c104160f343b6834f069a2ac45938d2d055607fa04fc0c524be573c8078141013e2a0c225836c817f02fc00240c184aa0012029c00500320f1c08b805314120304002805b12f60ce400c83c701c235044528cb31102282445680771956321c650805318ee422c08b810b181219543dc873718ca2db406781230ae616442c380d5157e07743cc871f047a1abc35888ed24a6373206acdbb15a24b9413881ff09c20d3c1a682a915960352029c019078e014a09fc73715ee2bf470e8ac31a8a04fc3ce4125824a23b435741238152048a08bc005067207ac12980cf0da64e5202dc019022e016c0a4c97b27b9016e08b801900b6050e4bd812e827b001402d804d00ba198404c951b155604f4000858f272a0dfc17095b4827b001433080992a36016c0268aab121a55dc6da92c9122a4394a6384e909ad04be61183db1811045e00c83c7022e04bc09b4047800a0ce42f0865921a2015402385c1210209bc4de801d03c61804211412f800a19940f5940d04a604bc0ea8499272a17240a69186826f25ec9e3412f800a0bbc1294117800a0ce400c83c706a60174040c05b121a03844fd81170101049600280a90672033c09185570d622a4c96b8451093e1a3a091c1bf0009045e00280952769038e0028915147e1084872950880a700141a9805f0db2014c19c87f309ea188c30e80e30722069c2e0852d04ae01fc2ad84db11ea1d4a071c00500a60d4c02f86d909ea188c2de855b0ea623d4476925709b614242108915095e0082049c7e51ead0206002890d28de1082039c00507e6020200cc00500e6024c10f8227025207cc00c802f05b6038c091822f01fa07d412081070fbe0962071c00500e6024c0948019005e0c5416d821f044e07cc0718259056a01b41a3824102a20d4406d830081c70824017831505b608fc10f826b004e00f406c81f50546090412f83fb06662bdc57f834f069a38746dd8e1300523a3c04680e3030e1b0452540e3800a1aec01e8241004e242c01782db047e1f6413586cd087603440c9922f02863cdc07b811701c5024e0948019006f024c01b4123800a1f3c3a48520819b1b140664121800a0f7c1a9890907821a3c32684931e35045e24e868e80e701cc094410d971a0012085c00515da088482c408f921619ca044c0050e923afa042c089010a1a02039c005003200bc2e587d9011e01b4146803712f62db46328c872116302463b8c51068e01cc650874905d2025c75f920f009a32cc03582950316042c08386bf022e2a0c543810d161a07da08bc6bf02020d1c807860b0192137459484ff0c6e0c7c5488a990e8a1d1c0518a4513121bd45ae8d0a821b1124080834719ca09e452a8d0b060e34dc2068b9b2689041e00287d90e923afc907806b0dae041a085c005106625541d28ec920c2137411482e5013e1d145ed4073800a0d1c0398cb3154a1ce4611835107e6350419c8477248a48ba039c02f18ee228406d881b00961afc48b8a8510664fd457b8af501a20324584835d00e6280a083c0050fb21d2475f920f00d607a421d83b1245e00841988158820b1f649178ccb1e6e0a64198833700d600842c885b8814f00146a0843f1ae900de3ec8099014e0c0c964402f800a00dc0178a08811f006401380d9148600f401b84cf01fa25ec5b68c651966308c8458c0918ee328439595d907f61ce41998215041e2bdc1a78dbb25ca023c04640fd800a0f7c3a48123241e2fa2071c0050fb20d4c1ef8ae7007a242c6b283930842555c91e40d9800a1f641a983df15ce242c3a8905310fe0364286803f084100f60028353007a19aa06ec00500de01b2066c44b03ed00660948005019a089c0f98239003222b40fa87c101ba038c12c9057177a291412f8b01122e013c16d40cd819a04a207dc0050d7e1144062900f2432195c643805b1811033600280cd12f631945b68cab003222b461180dd18ee17440718c51068e03ec64386510cea369c4408941196503ee611800518a20d1c63b85d1003e013c65981611b4d038e063801881bb171c00c40cd825200144bd8c65195600644568c230f82))) (q (q (ReplayFast.packedGroup 6 0x137427080cb2116321c6bd800322ea02743828952819719840308aab09fe2862064c97b007301b401c40b18192178c00c894b00123a04130805500da02f47f1891715ee2bf470e8ac301621dac26e86d101dd032632785e30032252c36881bf2316084c0ca809f056e12340f24009801204a2045c5e3129205740a880bd074e08a4079928d04490026099800901ae25ec03684cf00aa31dc6118ca116da32ac604812f190e1afc9fa8a8507f61cdc27184e101a2032457b8afd15ea022c70e8de9158609e43b689b9249a36140658ab681af0064059c0d715da054410b809f00a100e6a2a8c768013189c099805500da0064059897b18ee308c6508b6d1956302409785d10e6e195c48b8af715fa38746dd92e504e22b0c8699581201e03440528a03001226ca018c5e1129205740dd80e926f60c640da8031057600e2099c01900aa006e0cb801a823f05444a481d3091e15aa00dc0191292057408f80bb267a0cdc42e801b0266337205ec15107ae4a340eb405580aa01b400c815102220a4409f84cf045a25ec094816f0406422c6508b6d195630246438cb3067207642458c51278e040405e8af515fe0c4c67282791c26105c3f98147047a28ea09fc01900aa0a44088815100da08b4130897b0252080c6508cab18120ce42458657278e245c57b813f1c3a13fc33081d0845b044400c8151042e04a4115c16f067205540f48d950265085e4a4848d0582079202ac2171d0200640f9822d018a076c105815100aa08ac036897b0252080c0b78ca11812321c24581d90eda195462893c71572384c0074217803205740a8811103e608b410b805512923ecc1d38011803204440ed815100da122c9e5925300220a2c25840558032057408881db02f60152115c22f12f608aca59422f92f6098402f94b2845b06bc10040558cb20152115c2610032067c4a4833903e6076c10080b700ee0e9a02fc5e10032067c0ae8151022207cc02f8201042e13bc3bd8cdd040506462f1801902ba06ec02f412d8db21b740c8812d00d508a60ae894b0bc62402112c7590b05001631e8004844718ec00242218eea001210ec57f0009086e1c280048433186400240f381e60012076c0ed0009085e2de8004842317c400240b7816e0012106c7770009081652f800484072f0c0024195832a0012100cc2d0009071e0e3800483fb273400241f994a60012050c0a1000907ce2a9800483e32e9c00241e794c200120f2c3f10009078e228800480fb01f400241e18592001201ac0350009077e456800483bb08bc00241db860a00120ebd2d50009074e47d8004828b051400241cf8ada00120e6cf750009072e2aa80048393531c00241c58772001209cc139000901fe03f800483830d6400241bfa1a200120dcd3d3000906de1468004836b24b400241b18b46001202fc05f000906be22e8004835b2cc400241a990a200120d3cd65000902d605a8004834b32f400241a39c0a00120cfd5b300090676a658004833352fc00241919b1200120c7d3950009062ea158004830f4a9c0024185a53e00120c1d28b000905fe22f800482fb46f4002417b9fce00120bccfb7000905d6724800482df35d4002416d87be0012075c0eb00090396072800482d70d4c002416587260012011c023043505861cc800482bf0e6c002415d86aa00120a8c45500090526233800482870e2c0024141871e0012096c23100090486114800482230fcc00240f987ea001206ec00501ae2bb462140d9800a49641aa8f1d28ee4bfa003c4d3000a252c1aa80e901ae2bb402180070abe14e206bc00501d20b0c318875924b2216c1e540b981660e9a036c0050032294c03640b3800a17a44a5845506aa06ba00cc0190251007e00281eb298e01aca7480e51b5d006605c801f0166006205cc01f003203049e3897b010d02ce9ee897b03ea0f4412c408784b20f4c120401f803e00640138087007a04ba043c01f0032009c05c80b2807f001448580d9020a021c2498421298e00fc274850d165102e601e801e816725ec02d4095800a0d4c09a805d110a025404388a70a361c340598e9d0bda35940904095800a0d4c07c405b83ea0f6c1204053914a365446c401f800a014c11c8019003e09041ed81f5115a082439b87b907a6096419c822703e609ac1e380e1141235044198881114a097c14c80bf047e195c02d821f062a02e451886f70a0202d4035857301ae2a4455f8b17012a490206bcad115d20bcc341834f069a0aa41bb862c81731cdc05586ff0e0201bc55f8deb17b208f42e0820b079a35141a7834d156234b41d4406f9c3a343c03740ab8e6e3b6c281850100de2a4455f8b170c6a02565ec8f2f04b501be70e8ad104e21dac0fd834f069a088a02dc00506a61984486811113f602546e6401f80a607cc00c83c7000a04b4113823904d601b412a806f073a07d41048737014207ac00f95790076045c11f821f05b60c5437986bb11be016c5488abf1b0a02ac920824501ee27546d781b7018a3fe4133405b804636ec531827124320a7c1a7834d01ad014e00c80530292014c00c805b0285018e00289cd0cda018c99e86e308ce531ca268451122a089430d92fb00fd018e002918b018600747e38831272a517c228405b800a054402d80a10e4e07ac0298019078e376406e803b0de64dac35d897b1956) (ReplayFast.packedGroup 6 0x15602280050f6a00240448749003205d4907806b02a201b402680e70052172c14a803503d24764830830d02423c1c250817701b100ae004802b008b00640048151001e001405382a2801f04a400287b500aa00240448749241e01ac00c937b00be016c03681b1008a01340ae8069006e172c0f4829523b200d44bd8c0918a231dc64386bf0202018c090807d033a003c7a08a291505018e03180050f6a015400480890e92483c035801926f6017c022815d02ee09a414b936919b901a602a802b0011018e02f80550012009400c405f80aa0024014805b8012039c02ac045000a25ec39540458252006406580098012001400c804504721f04028c17503e901160048005003205d44bd8f53195500e6041803910f2043400a82df15da0604052403983d2043a00ac74d0125003e00287b50032057406281410c2613743c24009801225ec02280048013001410487b904710016094806d001e090401c823f0cae0024043891715ea09e4002805100da09641208227002a00aa028c12900da003c1208039047e195c0048087122e2bd413c8afd158609641138005003205d4165805102e201ec10f405181720372004c039000a01b400c815102da05fc00481e3030e497c47695391b2100e600285c70251003e002806d003225ec0948c0902ea013409785c718ee00e448b8af715ea36ec13c800f195600a4628802b0d7e174430584dd006e2ca45088c86805703c400c400f92f601b4002801902ea04bc09485c70072245c57b8dbb18ee308c0a88c0900561afc2e880fb0c16314426e82470fca01ec4e9800f196500ae4bd806d000a00640ba812f0252171c01c8917184630244a580b3001232cc62882470226003e57a827919ca31dc5b68c872116003a014c01902a201b4485816d02fe078c0c3830f1b2100960ae807312921d2449987cf10ae228418b89d30436209c3d68f8b19a215a2007c4170625002600c815100da162c0f140078bc600ac1d38229041a07340968622800b04a40028007004a089c0368241001208fc32b82090032057400780d703ea016c1fd8af504f200a412c890b148605b46c8808f034d00a6002806d048200560b88037043d003e002830104be01b41208009047e195c1048019129600540648259010e07d448b8af715fe38741508e131d1e00a407a8dbb00da090411f865704d6087c18a8373011a1b340c980d1001d001e0038128802b00640a881b30139001e01287510032085c4a48151000a089c0368241001208fc32b82091142001c00b8015015e07d402d825904d20fec57a827902e2087c0dc89dc804b00640a8800900da04a4012816d091605fc00a81c9040623b40d680691fa20612012c005047204a4012822705a6002411f820900da021c0698af715fa38745618bd9059608f408883390b82082c16e8d44804b00644a4800504121cdc0a88227001208fc0368241000e005412c808701a62bf457a8ac319ca09e40b8821f0296005c0fa82470ebe373c4b984ff075e03dcafc4017842e0544088822a802b00640a8809d0916080a003c94902ba03a418e8006801304a4017801902a2005c002823900120824036824102ba089c012804d00a209641658abf158a38744fc8171043e4dbc1b481bf0426005419b84dd09d60be49b3820b1066058417a82b700fd01460368025009a0174018c16d00c5009600c815102ba04440d7817b003708741094017800a002411382d30032252c11c820900da09041358025043e195400881f500b602f41fd8b9504b100460a885e30da202944a581f30406060420f8cdc801301b40028241003205744a48227002e004402a800904b2021c10f865529ce05c2008c019003600644a4819f00be00440f981db04020e9c05b4017803200c40c885e3037a054404580510dba1a6c49f4005800a01b44bd812919422db46048017196602c401781b718ee1afc2e880d7184604bcaec83fb042a083c57b8dbb00f2403a06bc0190197054405340b1802e04a4002806d003205744a580b1019201340828083891e020a064c01902a201b40ae87db038e044419c829904424ff40aa81a9114e3d2a058c129005e001200bc01902a204a44bd800500da05743a888a10b5220840978007015e08d400b81b718ee245c57b8dbb201e03140b040179042005c10080eb1b2902be0cd863e814b252c0ae8319013e1aca04ec06d00324f2c1eb816d15264a340af4055803205744a480090ea201b448582110586099404786e106c2050c24b4017904203b41fc8cdd040203ac05740098ea224242f081f10421001609480b1000a0274004805500da040c35f85d112f6308c6508b6d181204bc65983fb002e576457b81ef042a36ec04680a5201d02c60648005800a00240368055009a00640a8897b184632840978cb307f6576457b8afd0416387456181d71f7e286426e84ff0cda2aaa002c64f013a0024740806d00aa013400c815d02a225ec6118cab181219549b78c87037e017408e85cb042631440348337002a13742758fbf1562351c3af888111b20b9c0d282f102c2186c03f9489000900560df8213023a054455586210a16143c03f8cdd0d6e005204ec0550012098405880c91d0201b4026810312f6308c6508cab181204bc65983fb2bb22bdc57e8af515fe08541078e1d158609e4709876b2722)) (q (ReplayFast.packedGroup 6 0x23b40d683871b21007e002843102a203e40f581f90966109c23b80311dc10076002800908021bdc1fe86bf0712174421887bb0e6e252400c842700360fac26795290202054c5488349069638746dd8a6325ca434cac0833d0c19006e10b89490b9605440ae80f9289255e40aa80010b6a16b41118e3d00ce078200cc15102da122c0fc83d7279612c4259928d1526081200bc0050016004c0018011191a0014004800f07fa17441d1838908621eec0a884090e6e172c04c811b0cc2013400b842b015a003401484271dc20dc455f83491c3a2b448698e3703fe1374270853d0066143c50d81310041005e33080990b96054410b814b0232008439880010a1e07a4035858f1555004e002800907460e240058003002210c43dd84090e6e323405083eb002610042eb8023084e0e9c1238017085602b40068ee106e22afc56383491c3a2b4452290d303fe218c3f184850385005e2e5815d129202ec7d9933d0dce047c19b80528027001400480a107460e2421887bb02a2057439b819700ba196408e85e1085602b40068427037e3b8455f8e1d15a225b471b81ff0416137415281650c3a4cf4371869902ce337425185c31f4d0046002815102ba323400b816f123e080c00681e907d611dc2458cdd084e00441fe801308021bdc3e2825a80271c340888a09276a55dc3f78182802304440a881af0035000e0028009001e002c1d183890e6e3234647801107fa1afc2e8801908621eec01584010dee007c001801d0cc60dac03282d91562226c44e8a9f21a65604505829e800700240028c8d08021bdc1d183890f760ff42e886bf0e6e0fac26788df005a3b6c281804100260a240a98ac32226000a020c47f048a00c64d2825a805b0014004800f0746100464686f707121afc46f85d10e6e226c44e801305b209d40a982e5153e2ac407f84e3053e434c12840138012001437b86bf069e0d340018013248205a45488a63053d00760b685cb2892056cabc80010039007e002800f00120e8c1c487bb07fa174435f8737191a10ac0568059001a2d041a7834d15622c1c8698e37019a280a00ec16d02d6007445288a311923c5408a8493003e23bc47683bb0b0a4244417401d82da05ac00e8d9510b622d488f80e503ce2454111815f0b5a2eca00ec16d03d64fec0b5815908521614162802d2122081c00e88ed01c606640b281c5029d00ae00280190862002c00883fd0ba2323c1d183890e6e3234014842708fa091c0158324805305b409e4019800a003c004800b00220ff42e886bf191e0e8c1c48737191a044419c801908021bdc014807701c204e46a084cf1102229446f842b00b22d041a7834d15062c1c4c6868b03ee033422489b2803300141fe8c8d003200a43798d41141255dc2c980d4805300142e883890e6e0b540324019867204440b5808080230014647800b07460e2439b8c8d01420fac00884010bae00642188023084e198c23e83cf06a1008e050804d006100660058011017e0212008c00501420fac64783a307121cdc646805d084e198c23e801108621eec5e58a4115863b843af80710855004602e8111008d002e0028009001e0e8c1c48737191a00441fe8019129602cc21580ad001a008c213802908621eec7708abf1586387456882a1163625b471b81fb03fe083c27082a500160794540847723ce096a014c0b3129605440ae8111067205bc48f820327fa07a40858cdd013e1fcc5048e0704421abc36981a8804702cc4a5815102ba05b49e5811717162a4c0d14019800a00441fe83a307121cdc6468c8f0032109c331847d004610c43dd8247005210042e78371064a00341e383cf04320932014c0050746091c1c487bb08fa00a4215800d1a3a00ae1e383cf026a0faa014c00507121eec23e873701220fac5e58a4115861d7c44085cb0232564c2694023800a32346478019084e11f4331801107fa0e8c1c4873704e600a421580ad001a00ac20082d90b9e2b4c58c836b07660c8c0fd8ab105520ab415586ff127227f4533802322961dc2015c0190e0e3504abb86d301a900a60888219087607b200cc00f000a0024647801107fa0e8c1c48737191a05b408b8019085602b4006802908621eec0308401099e173c05587010dfe01bc55f8b17048a26c497389390fe2299c1a782d9053a2b4c8f38d2e805305b408b810b00c2282401481230b0e00ac92b918524a6010a015c16d0672038408b810b013e04940104029941205b408b80b509a500660b681fd0152086421d813700a500460028389191a0e8c050818907d6100400c894b0166004421580ad001a10c405e87bb084e091c7708abf158e2b4452282f30fc60a9423b81e4803300140c4840101420fac3688c8d0746323c02084270cc60064215826d1bca2c644d7874f019e10c200cc18900820e9c36885e3128e05e4061400f800a10ba004c24f000b0064002800f001208ec17687c900a1002600480050f6a00640a880450e9205d404480e7241e00a403581e923b2015401588ed10fe185466e807502e610d4464831725fd00ae02a80050f6a002402280890e920064907806b01ce00a401281e902a200ac90181ab034201f40be402b808a00143da800901121d2400c8175241e01ac0a8806d009a00ac07380290b960a5401a81e923b200dc0ae8e250d024da47cf84a124e9) (q (ReplayFast.packedGroup 5 0xc0ee83eb2a522a446dd8a6301460dcc1508ea9121e04ec13140138002041c00140118002001c00181dd036d003e00180fd0001002e0008003004a025a000c005191a001400780090016003420086f700260044213800707fa1afc2e883890006005421585ef00020fac084952902022af40a88a9102a6029c6dd8a6305420134807887704ce04140c689e705d500060048005002a17bc2e580030fb2002c00684010dee004c008800707fa1afc07c803b0cf600040a681571aaa198c91e815102a90056004800500061f64005800d08021bdc0098011084e001c1fe86bf0ba222846a08f3708620cc400a83eb2a521f7c5488c8f14c602bc133826902c64da466e8144802b000c450804b10ba1f646a081cb2866062a009c0050022001c1fe800b0ba2000c32781b701f207ac8e687d92af200043798c8d002617bc6aa8ccb0096075444084b302a20192009c007000606dc07c85cb0c9e07ac8e6814d2af21f6406080110016228400d943313a20722008c16d02d6000c3ec803d15ce00fc013804c8017001400883eb000e0ff400684010b9e002c2138c8d00061f6406d85ef002610c402681cb079e04140418c8f0cc611f41a840138006036c0538d41141205249178d550875004607c85cb2af200ec0a6809e801b00dc001400b800605b404a8117004e023c026803e800f00bc001c009000a001c646801108021bdc00683a308561cfc00181df0862004c1fe86bf0ba2002c0ae875d018e109c123801510d621b40c583eb099e54a45488a951b76298c1b982a11586182c4878127140100560048005191a001c0068003018e109c2e587e50022100437b81df00260ff435f8559061a584c19880210b6a16ccabc832907d6133c26e95291a06443a008c007000601ec005400d8016000c3a5885712822294049811e801700140098c8f000e000c646800b08021bdc0068059018e198a006c0050006001c009800b10ae1d2c64684010dee0ff42e88c8f0fca031c9078015039e109c331818f00d6070423e803503160f1c1f584cf1181002e0028009001e001c00983fd0ba2323c0018c8d0746002c21580ad001a1cfc024866306d601941408b070dfa2b4c06680568017013c0014007800e0044001815102ba1f9406f8038800f00440058007000500460028c8f001610040018c8d0746077c21880110856003439f801307fa173c00b842700ca11f412383250de60f3cabc83ea802f026c00140138b8e000a008c12b0005002e0898003800a0e2464683a30016000c00884310f76004c1fe801708021bdc00e842b001a007c1f58019084e3b8476c9528803305440b6817f0032) (ReplayFast.packedGroup 1 0x948009000a3234006840100261bdc00383fd0d7e0044007800b0856109c2e780010eba))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  intro h58 h59 h64 h96 h100 h112 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3498,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u96 Z1419 96),Z4027,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2126⟩,⟨⟨(R u71 Z309 71),Z2806,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z973,Z3670,Z973,Z973⟩,⟨Z1550,Z4128,Z1550,Z1550⟩,Z2276⟩,⟨⟨Z484,(R (R u121 Z2945 121) u122 122),Z484,Z484⟩,⟨(R u7 Z1122 7),Z3864,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,Z2401⟩,⟨⟨Z625,(R u64 Z3275 64),Z625,Z625⟩,⟨(R Z1294 u58 58),Z3948,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z35,Z2739,Z35,Z35⟩,⟨Z873,Z3539,Z873,Z873⟩,⟨Z1452,Z4046,Z1452,Z1452⟩,(R Z2167 u122 122)⟩,⟨⟨(R u1 Z370 1),Z2833,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z3738,Z1002,Z1002⟩,⟨(R u96 Z1618 96),(R Z4152 u127 127),(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2307⟩,⟨⟨Z519,(R (R Z3100 u122 122) u128 128),Z519,Z519⟩,⟨(R u71 Z1156 71),Z3888,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1827 100),(R u112 Z2470 112)⟩,⟨⟨(R u70 Z668 70),Z3337,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1330,Z3970,Z1330,Z1330⟩,(R u7 Z1978 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2760,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3577,Z902,Z902⟩,⟨Z1481,Z4067,Z1481,Z1481⟩,Z2214⟩,⟨⟨(R u65 Z412 65),(R u64 Z2874 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1045,Z3787,Z1045,Z1045⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨Z549,(R u121 Z3136 121),Z549,Z549⟩,⟨(R u57 Z1223 57),Z3909,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1849 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z706 7),Z3386,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1372,Z3986,Z1372,Z1372⟩,(R u100 Z2043 100),Z2656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2785,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z935,Z3613,Z935,Z935⟩,⟨Z1514,Z4087,Z1514,Z1514⟩,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨Z454,(R u57 Z2924 57),Z454,Z454⟩,⟨(R u70 Z1086 70),Z3827,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2365⟩,⟨⟨Z579,Z3194,Z579,Z579⟩,⟨(R u121 Z1260 121),Z3931,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2547⟩,⟨⟨(R u112 Z772 112),Z3439,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1403,Z4008,Z1403,Z1403⟩,(R u121 Z2093 121),(R u100 Z2683 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2721,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3505,Z840,Z840⟩,⟨Z1428,(R Z4031 u127 127),Z1428,Z1428⟩,Z2135⟩,⟨⟨(R u71 Z313 71),Z2810,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z977,Z3712,Z977,Z977⟩,⟨(R Z1558 u32 32),Z4133,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2287⟩,⟨⟨Z495,(R u121 Z3039 121),Z495,Z495⟩,⟨(R u7 Z1129 7),Z3874,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1773 100),(R u112 Z2410 112)⟩,⟨⟨(R Z632 u69 69),Z3319,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1303,Z3952,Z1303,Z1303⟩,(R u70 Z1944 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2748,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3548,Z880,Z880⟩,⟨Z1457,Z4052,Z1457,Z1457⟩,Z2175⟩,⟨⟨(R u1 Z379 1),Z2839,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z3749,Z1013,Z1013⟩,⟨(R u96 Z1625 96),Z4156,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2317⟩,⟨⟨Z525,(R (R Z3104 u122 122) u128 128),Z525,Z525⟩,⟨(R u96 Z1191 96),Z3897,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1832 100),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u70 Z676 70),Z3352,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1344 u59 59),Z3974,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1994 71),Z2641⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2765,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z909,Z3582,Z909,Z909⟩,⟨Z1490,Z4072,Z1490,Z1490⟩,Z2220⟩,⟨⟨Z425,Z2889,Z425,Z425⟩,⟨(R Z1054 u69 69),Z3793,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨Z553,(R u121 Z3149 121),Z553,Z553⟩,⟨(R u57 Z1231 57),Z3917,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z721 71),Z3403,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1377,Z3994,Z1377,Z1377⟩,(R u112 Z2051 112),Z2665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2790,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3632,Z945,Z945⟩,⟨(R u96 Z1519 96),Z4114,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R u100 Z2258 100)⟩,⟨⟨Z463,(R u57 Z2928 57),Z463,Z463⟩,⟨(R u70 Z1095 70),Z3835,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1720 100),(R u112 Z2369 112)⟩,⟨⟨Z596,(R (R Z3207 u122 122) u128 128),Z596,Z596⟩,⟨Z1270,Z3935,Z1270,Z1270⟩,(R Z1900 u69 69),Z2560⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3446,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,⟨(R u96 Z1407 96),Z4012,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u121 Z2102 121),(R u100 Z2687 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3512,Z854,Z854⟩,⟨Z1436,Z4037,Z1436,Z1436⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z984,Z3718,Z984,Z984⟩,⟨(R u96 Z1565 96),Z4137,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2297⟩,⟨⟨Z503,Z3052,Z503,Z503⟩,⟨(R u71 Z1142 71),Z3878,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1778 100),Z2419⟩,⟨⟨(R u6 Z647 6),Z3323,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1312,Z3960,Z1312,Z1312⟩,(R u70 Z1950 70),Z2601⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2752,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3564,Z889,Z889⟩,⟨Z1468,Z4057,Z1468,Z1468⟩,Z2185⟩,⟨⟨(R u65 Z396 65),(R Z2854 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z3775,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R u96 Z1635 96) u128 128),Z4160,(R (R u96 Z1635 96) u128 128),(R (R u96 Z1635 96) u128 128)⟩,Z2324⟩,⟨⟨Z531,(R u57 Z3111 57),Z531,Z531⟩,⟨(R u96 Z1198 96),Z3901,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u100 Z1837 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z686,Z3373,Z686,Z686⟩,⟨(R Z1348 u59 59),(R Z3978 u127 127),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2002 71),Z2645⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2776,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z922,Z3594,Z922,Z922⟩,⟨(R Z1502 u32 32),(R Z4076 u127 127),(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2226⟩,⟨⟨Z434,Z2904,Z434,Z434⟩,⟨(R u6 Z1063 6),Z3803,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1676 65),(R u112 Z2356 112)⟩,⟨⟨Z561,(R u64 Z3160 64),Z561,Z561⟩,⟨Z1237,Z3921,Z1237,Z1237⟩,(R Z1875 u5 5),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z729 71),Z3424,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1384,Z3998,Z1384,Z1384⟩,(R u57 Z2070 57),Z2675⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2794,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z950,Z3642,Z950,Z950⟩,⟨Z1525,Z4119,Z1525,Z1525⟩,(R u112 Z2262 112)⟩,⟨⟨Z471,(R u121 Z2937 121),Z471,Z471⟩,⟨(R u70 Z1102 70),Z3841,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2380⟩,⟨⟨Z607,(R u64 Z3219 64),Z607,Z607⟩,⟨Z1277,Z3940,Z1277,Z1277⟩,(R Z1904 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3471,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1411,Z4016,Z1411,Z1411⟩,(R u121 Z2109 121),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3519,Z863,Z863⟩,⟨Z1445,Z4042,Z1445,Z1445⟩,Z2158⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2821,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z3724,Z998,Z998⟩,⟨(R Z1586 u127 127),Z4148,(R Z1586 u127 127),(R Z1586 u127 127)⟩,Z2303⟩,⟨⟨Z510,Z3087,Z510,Z510⟩,⟨(R u71 Z1150 71),Z3883,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1786,(R u112 Z2463 112)⟩,⟨⟨Z656,Z3328,Z656,Z656⟩,⟨(R Z1320 u122 122),Z3966,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1971 7),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3570,Z896,Z896⟩,⟨Z1477,Z4061,Z1477,Z1477⟩,(R Z2195 u59 59)⟩,⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1037,Z3782,Z1037,Z1037⟩,⟨(R (R u96 Z1639 96) u128 128),(R Z4164 u127 127),(R (R u96 Z1639 96) u128 128),(R (R u96 Z1639 96) u128 128)⟩,Z2328⟩,⟨⟨Z537,(R u57 Z3118 57),Z537,Z537⟩,⟨(R u96 Z1207 96),Z3905,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u100 Z1844 100),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z700 7),Z3380,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1367,Z3982,Z1367,Z1367⟩,(R u100 Z2038 100),Z2649⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2781,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z928,Z3599,Z928,Z928⟩,⟨(R u96 Z1510 96),Z4083,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R u112 Z2250 112)⟩,⟨⟨Z448,(R Z2909 u128 128),Z448,Z448⟩,⟨(R u6 Z1073 6),Z3816,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),Z2360⟩,⟨⟨Z575,(R u64 Z3174 64),Z575,Z575⟩,⟨(R u121 Z1252 121),Z3927,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,(R u121 Z2532 121)⟩,⟨⟨Z739,Z3433,Z739,Z739⟩,⟨Z1391,Z4004,Z1391,Z1391⟩,(R u57 Z2078 57),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2801,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z958,Z3661,Z958,Z958⟩,⟨Z1545,Z4123,Z1545,Z1545⟩,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z477,(R u121 Z2941 121),Z477,Z477⟩,⟨(R u7 Z1113 7),Z3860,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1733 100),Z2395⟩,⟨⟨Z616,(R Z3237 u59 59),Z616,Z616⟩,⟨Z1290,Z3944,Z1290,Z1290⟩,(R u6 Z1915 6),Z2579⟩,⟨⟨(R u65 Z824 65),Z3486,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1415,Z4022,Z1415,Z1415⟩,Z2119,Z2700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z3500,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u96 Z1420 96),Z4028,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2128⟩,⟨⟨(R u71 Z310 71),Z2807,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z974,Z3707,Z974,Z974⟩,⟨Z1552,Z4129,Z1552,Z1552⟩,Z2278⟩,⟨⟨Z487,(R u121 Z3027 121),Z487,Z487⟩,⟨(R u7 Z1124 7),Z3866,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,(R Z2404 u48 48)⟩,⟨⟨(R Z627 u69 69),(R u64 (R (R Z3290 u32 32) u48 48) 64),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z3949,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2742,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3545,Z875,Z875⟩,⟨Z1453,(R Z4047 u127 127),Z1453,Z1453⟩,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z373 1),Z2835,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z3739,Z1003,Z1003⟩,⟨(R u96 Z1619 96),Z4153,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2311⟩,⟨⟨Z521,(R (R Z3101 u122 122) u128 128),Z521,Z521⟩,⟨Z1158,Z3891,Z1158,Z1158⟩,(R u100 Z1828 100),(R u112 Z2472 112)⟩,⟨⟨(R u70 Z670 70),Z3339,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1334,Z3971,Z1334,Z1334⟩,(R u71 Z1988 71),Z2627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2761,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z3578,Z903,Z903⟩,⟨Z1486,Z4068,Z1486,Z1486⟩,Z2217⟩,⟨⟨Z417,Z2882,Z417,Z417⟩,⟨Z1048,Z3789,Z1048,Z1048⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z550,(R u121 Z3137 121),Z550,Z550⟩,⟨(R u57 Z1225 57),Z3910,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1850 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z714 71),Z3388,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1373,Z3987,Z1373,Z1373⟩,(R u112 Z2045 112),Z2658⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2786,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z937,Z3620,Z937,Z937⟩,⟨Z1516,Z4088,Z1516,Z1516⟩,(R u112 Z2255 112)⟩,⟨⟨Z457,(R u57 Z2925 57),Z457,Z457⟩,⟨(R u70 Z1089 70),Z3828,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u112 Z2366 112)⟩,⟨⟨Z580,Z3204,Z580,Z580⟩,⟨(R u121 Z1261 121),Z3932,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,Z2548⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3441,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,⟨Z1404,Z4009,Z1404,Z1404⟩,(R u121 Z2096 121),Z2684⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3508,Z845,Z845⟩,⟨Z1430,Z4032,Z1430,Z1430⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2811,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3713,Z978,Z978⟩,⟨(R u96 Z1561 96),Z4134,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2289⟩,⟨⟨Z496,(R u121 Z3040 121),Z496,Z496⟩,⟨(R u7 Z1130 7),Z3875,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1774 100),(R u112 Z2412 112)⟩,⟨⟨Z633,Z3320,Z633,Z633⟩,⟨Z1306,Z3957,Z1306,Z1306⟩,(R u70 Z1946 70),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2749,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3550,Z882,Z882⟩,⟨Z1460,Z4053,Z1460,Z1460⟩,Z2179⟩,⟨⟨(R u1 Z382 1),Z2844,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z3756,Z1019,Z1019⟩,⟨(R u96 Z1627 96),(R Z4157 u127 127),(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2318⟩,⟨⟨Z526,Z3105,Z526,Z526⟩,⟨Z1193,Z3898,Z1193,Z1193⟩,(R u100 Z1833 100),(R u112 Z2483 112)⟩,⟨⟨(R u70 Z677 70),Z3353,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1345 u59 59),Z3975,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1997 71),Z2642⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2766,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z913,Z3589,Z913,Z913⟩,⟨Z1491,Z4073,Z1491,Z1491⟩,Z2221⟩,⟨⟨Z428,Z2892,Z428,Z428⟩,⟨(R Z1056 u69 69),Z3795,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1661,(R Z2351 u48 48)⟩,⟨⟨Z554,(R u121 Z3150 121),Z554,Z554⟩,⟨(R u57 Z1232 57),Z3918,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1866,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z723 71),Z3408,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1378,Z3995,Z1378,Z1378⟩,(R u112 (R u100 Z2054 100) 112),(R Z2668 u36 36)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2791,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3633,Z947,Z947⟩,⟨(R u96 Z1520 96),Z4116,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2259⟩,⟨⟨Z466,(R (R (R u57 Z2929 57) u58 58) u59 59),Z466,Z466⟩,⟨(R u70 Z1097 70),Z3837,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1721 100),(R u112 Z2371 112)⟩,⟨⟨Z599,(R Z3208 u128 128),Z599,Z599⟩,⟨Z1271,Z3936,Z1271,Z1271⟩,(R Z1901 u69 69),(R Z2562 u58 58)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3454,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,⟨(R u96 Z1408 96),(R Z4013 u127 127),(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u121 Z2104 121),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3514,Z856,Z856⟩,⟨Z1439,Z4038,Z1439,Z1439⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2818,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z985,Z3719,Z985,Z985⟩,⟨(R u96 Z1566 96),Z4138,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2299⟩,⟨⟨Z504,(R u64 Z3069 64),Z504,Z504⟩,⟨(R u71 Z1144 71),Z3880,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1780 100),Z2421⟩,⟨⟨(R u6 Z648 6),Z3324,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1317 u122 122),Z3961,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1951 70),Z2604⟩⟩,⟨⟨⟨Z88,Z2753,Z88,Z88⟩,⟨Z892,Z3566,Z892,Z892⟩,⟨Z1471,Z4058,Z1471,Z1471⟩,(R Z2191 u59 59)⟩,⟨⟨(R u65 Z399 65),(R Z2856 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z3776,Z1032,Z1032⟩,⟨(R (R u96 Z1636 96) u128 128),(R Z4161 u127 127),(R (R u96 Z1636 96) u128 128),(R (R u96 Z1636 96) u128 128)⟩,Z2325⟩,⟨⟨Z533,(R u57 Z3112 57),Z533,Z533⟩,⟨(R u96 Z1200 96),Z3902,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u100 Z1838 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u7 Z691 7),Z3375,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1356,Z3979,Z1356,Z1356⟩,(R u71 Z2003 71),Z2646⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2777,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3595,Z924,Z924⟩,⟨(R Z1505 u32 32),Z4079,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2227⟩,⟨⟨Z437,(R Z2906 u128 128),Z437,Z437⟩,⟨(R u6 Z1065 6),Z3805,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),(R u112 Z2357 112)⟩,⟨⟨Z565,(R u64 Z3161 64),Z565,Z565⟩,⟨(R u121 Z1246 121),Z3922,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1876 u5 5),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z730 71),Z3425,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1385,Z4001,Z1385,Z1385⟩,(R u57 Z2072 57),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2796,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z951,Z3644,Z951,Z951⟩,⟨Z1526,Z4120,Z1526,Z1526⟩,(R u100 Z2263 100)⟩,⟨⟨Z472,(R u121 Z2938 121),Z472,Z472⟩,⟨(R u70 Z1103 70),Z3854,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2382⟩,⟨⟨Z609,(R u64 Z3220 64),Z609,Z609⟩,⟨Z1281,Z3941,Z1281,Z1281⟩,Z1905,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z811 1),Z3472,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1412 96),Z4017,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2112,(R u100 Z2692 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3521,Z866,Z866⟩,⟨Z1448,Z4043,Z1448,Z1448⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2823,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z3733,Z999,Z999⟩,⟨(R u96 Z1614 96),Z4149,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2304⟩,⟨⟨Z512,Z3088,Z512,Z512⟩,⟨(R u71 Z1152 71),Z3884,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1789,(R u112 Z2465 112)⟩,⟨⟨(R u70 Z661 70),Z3331,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z3967,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),Z2617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3572,Z897,Z897⟩,⟨Z1478,(R Z4062 u127 127),Z1478,Z1478⟩,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z408 65),(R u64 Z2861 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1039,Z3783,Z1039,Z1039⟩,⟨Z1640,Z4165,Z1640,Z1640⟩,Z2329⟩,⟨⟨Z542,(R u57 Z3122 57),Z542,Z542⟩,⟨Z1212,Z3906,Z1212,Z1212⟩,(R u100 Z1846 100),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z701 7),Z3382,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1369,Z3983,Z1369,Z1369⟩,(R u112 Z2039 112),Z2651⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2782,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z3602,Z929,Z929⟩,⟨(R u96 Z1511 96),Z4084,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R u100 Z2251 100)⟩,⟨⟨Z450,(R Z2910 u128 128),Z450,Z450⟩,⟨(R u6 Z1074 6),Z3817,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1687,Z2361⟩,⟨⟨Z576,(R Z3183 u58 58),Z576,Z576⟩,⟨(R u121 Z1255 121),Z3928,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,Z2537⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3434,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1395,Z4005,Z1395,Z1395⟩,(R u57 Z2080 57),Z2680⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2802,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z961,Z3663,Z961,Z961⟩,⟨Z1546,Z4125,Z1546,Z1546⟩,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨Z478,(R u121 Z2942 121),Z478,Z478⟩,⟨(R u7 Z1116 7),Z3861,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2396⟩,⟨⟨Z618,(R u64 Z3265 64),Z618,Z618⟩,⟨(R Z1291 u58 58),Z3945,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),Z2580⟩,⟨⟨(R u65 Z826 65),Z3488,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1416,Z4023,Z1416,Z1416⟩,Z2121,Z2704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z3501,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1421,Z4029,Z1421,Z1421⟩,Z2130⟩,⟨⟨(R u71 Z311 71),Z2808,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z975,Z3708,Z975,Z975⟩,⟨Z1553,Z4130,Z1553,Z1553⟩,Z2283⟩,⟨⟨Z490,(R u121 Z3028 121),Z490,Z490⟩,⟨(R u7 Z1126 7),Z3868,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u36 36),(R Z2406 u48 48)⟩,⟨⟨(R Z628 u69 69),Z3317,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1296,Z3950,Z1296,Z1296⟩,(R u70 Z1940 70),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2745,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3546,Z876,Z876⟩,⟨Z1454,Z4048,Z1454,Z1454⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z376 1),Z2836,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z3743,Z1004,Z1004⟩,⟨(R u96 Z1621 96),Z4154,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2313⟩,⟨⟨Z522,(R Z3102 u122 122),Z522,Z522⟩,⟨Z1163,Z3895,Z1163,Z1163⟩,(R u100 Z1829 100),(R u112 Z2474 112)⟩,⟨⟨(R u70 Z673 70),Z3341,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1336,Z3972,Z1336,Z1336⟩,(R u71 Z1991 71),Z2632⟩⟩,⟨⟨⟨Z141,Z2762,Z141,Z141⟩,⟨Z905,Z3579,Z905,Z905⟩,⟨Z1487,Z4070,Z1487,Z1487⟩,Z2218⟩,⟨⟨Z421,Z2886,Z421,Z421⟩,⟨(R Z1051 u69 69),Z3791,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z551,(R u121 Z3138 121),Z551,Z551⟩,⟨(R u57 Z1226 57),Z3911,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1851 100),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3390,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1374,Z3988,Z1374,Z1374⟩,(R u112 (R u100 Z2048 100) 112),Z2660⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2787,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3623,Z939,Z939⟩,⟨Z1517,(R Z4089 u127 127),Z1517,Z1517⟩,(R u112 Z2256 112)⟩,⟨⟨Z459,(R u57 Z2926 57),Z459,Z459⟩,⟨(R u70 Z1091 70),Z3830,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1715 u36 36),(R u112 Z2367 112)⟩,⟨⟨Z583,(R (R Z3205 u122 122) u128 128),Z583,Z583⟩,⟨Z1263,Z3933,Z1263,Z1263⟩,Z1892,Z2551⟩,⟨⟨(R u96 Z777 96),Z3443,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1405,Z4010,Z1405,Z1405⟩,(R u121 Z2098 121),(R u100 Z2685 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2723,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3509,Z847,Z847⟩,⟨Z1431,Z4033,Z1431,Z1431⟩,(R Z2140 u58 58)⟩,⟨⟨Z315,Z2812,Z315,Z315⟩,⟨Z980,Z3715,Z980,Z980⟩,⟨(R u96 Z1562 96),Z4135,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2291⟩,⟨⟨Z500,(R u121 Z3041 121),Z500,Z500⟩,⟨Z1132,Z3876,Z1132,Z1132⟩,(R u100 Z1775 100),(R u112 Z2413 112)⟩,⟨⟨(R u6 Z638 6),Z3321,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1307,Z3958,Z1307,Z1307⟩,(R u70 Z1947 70),Z2597⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2750,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3555,Z884,Z884⟩,⟨Z1465,Z4054,Z1465,Z1465⟩,Z2181⟩,⟨⟨(R u1 Z385 1),Z2845,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1022,Z3757,Z1022,Z1022⟩,⟨(R u96 Z1630 96),Z4158,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2320⟩,⟨⟨Z527,(R u57 Z3106 57),Z527,Z527⟩,⟨(R u96 Z1194 96),Z3899,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1834 100),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u70 Z679 70),Z3359,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1346 u59 59),Z3976,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1999 71),Z2643⟩⟩,⟨⟨⟨Z188,Z2770,Z188,Z188⟩,⟨Z916,Z3591,Z916,Z916⟩,⟨Z1499,Z4074,Z1499,Z1499⟩,Z2222⟩,⟨⟨Z431,Z2898,Z431,Z431⟩,⟨Z1057,Z3799,Z1057,Z1057⟩,(R u65 Z1670 65),(R Z2353 u48 48)⟩,⟨⟨Z555,(R Z3155 u127 127),Z555,Z555⟩,⟨(R u57 Z1234 57),Z3919,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z726 71),Z3417,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1379,Z3996,Z1379,Z1379⟩,Z2064,(R Z2672 u36 36)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2792,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z948,Z3635,Z948,Z948⟩,⟨(R u96 Z1522 96),Z4117,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨Z468,(R u121 Z2935 121),Z468,Z468⟩,⟨(R u70 Z1099 70),Z3839,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1722 100),Z2372⟩,⟨⟨(R Z601 u5 5),(R Z3209 u122 122),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1272,(R Z3937 u127 127),Z1272,Z1272⟩,(R Z1902 u69 69),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3469,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1409,(R Z4014 u127 127),Z1409,Z1409⟩,(R u121 Z2106 121),(R u100 Z2689 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2728,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3515,Z858,Z858⟩,⟨Z1440,Z4039,Z1440,Z1440⟩,Z2147⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2819,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z990,Z3721,Z990,Z990⟩,⟨Z1571,(R Z4139 u127 127),Z1571,Z1571⟩,Z2301⟩,⟨⟨Z506,(R u64 Z3071 64),Z506,Z506⟩,⟨(R u71 Z1146 71),Z3881,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3325,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1318 u122 122),Z3962,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1952,Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3568,Z894,Z894⟩,⟨Z1475,Z4059,Z1475,Z1475⟩,(R Z2193 u59 59)⟩,⟨⟨(R u65 Z402 65),(R Z2857 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1034,Z3778,Z1034,Z1034⟩,⟨(R (R u96 Z1637 96) u128 128),Z4162,(R (R u96 Z1637 96) u128 128),(R (R u96 Z1637 96) u128 128)⟩,Z2326⟩,⟨⟨Z534,(R u57 Z3116 57),Z534,Z534⟩,⟨Z1202,Z3903,Z1202,Z1202⟩,(R u100 Z1839 100),Z2488⟩,⟨⟨(R u7 Z695 7),Z3376,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1365,Z3980,Z1365,Z1365⟩,(R u71 Z2004 71),Z2647⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2779,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,Z3596,Z925,Z925⟩,⟨(R u96 Z1508 96),Z4080,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2233⟩,⟨⟨Z440,(R Z2907 u128 128),Z440,Z440⟩,⟨(R u6 Z1067 6),Z3806,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1681 65),(R u112 Z2358 112)⟩,⟨⟨Z569,(R u64 Z3172 64),Z569,Z569⟩,⟨(R u121 Z1249 121),Z3925,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1879,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z732 71),Z3427,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z4002,Z1389,Z1389⟩,(R u57 Z2074 57),Z2677⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2797,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z954,Z3645,Z954,Z954⟩,⟨Z1532,Z4121,Z1532,Z1532⟩,(R u100 Z2264 100)⟩,⟨⟨Z473,(R u121 Z2939 121),Z473,Z473⟩,⟨Z1105,Z3858,Z1105,Z1105⟩,(R u100 Z1730 100),Z2393⟩,⟨⟨Z610,(R u64 Z3221 64),Z610,Z610⟩,⟨Z1283,Z3942,Z1283,Z1283⟩,(R u6 Z1912 6),Z2570⟩,⟨⟨Z814,Z3477,Z814,Z814⟩,⟨(R u96 Z1413 96),Z4018,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2117,(R u100 Z2693 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2736,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3522,Z868,Z868⟩,⟨Z1450,Z4044,Z1450,Z1450⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2824,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z3735,Z1000,Z1000⟩,⟨(R u96 Z1615 96),Z4150,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2305⟩,⟨⟨Z513,Z3098,Z513,Z513⟩,⟨(R u71 Z1153 71),Z3885,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z664 70),Z3333,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1322,Z3968,Z1322,Z1322⟩,(R u7 Z1976 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3574,Z898,Z898⟩,⟨Z1479,Z4063,Z1479,Z1479⟩,Z2200⟩,⟨⟨(R u65 Z409 65),(R u64 Z2868 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1041,Z3784,Z1041,Z1041⟩,⟨(R u1 Z1644 1),(R Z4166 u127 127),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2334⟩,⟨⟨Z545,(R u57 Z3123 57),Z545,Z545⟩,⟨Z1216,Z3907,Z1216,Z1216⟩,(R u100 Z1847 100),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z703 7),Z3384,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1370,Z3984,Z1370,Z1370⟩,Z2040,Z2652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z3609,Z931,Z931⟩,⟨Z1512,Z4085,Z1512,Z1512⟩,Z2252⟩,⟨⟨Z451,(R Z2911 u128 128),Z451,Z451⟩,⟨(R u6 Z1076 6),Z3823,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2362⟩,⟨⟨Z577,Z3192,Z577,Z577⟩,⟨(R u121 Z1257 121),Z3929,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1884,Z2541⟩,⟨⟨(R u112 Z769 112),Z3436,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1400 u32 32),Z4006,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u57 Z2081 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2804,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z967,Z3665,Z967,Z967⟩,⟨Z1547,Z4126,Z1547,Z1547⟩,(R u112 Z2268 112)⟩,⟨⟨Z480,(R u121 Z2943 121),Z480,Z480⟩,⟨(R u7 Z1118 7),Z3862,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2398⟩,⟨⟨Z619,(R u64 Z3266 64),Z619,Z619⟩,⟨(R Z1292 u58 58),Z3946,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),Z2583⟩,⟨⟨(R u65 Z828 65),Z3489,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1417,Z4025,Z1417,Z1417⟩,Z2122,Z2706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3503,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1425,Z4030,Z1425,Z1425⟩,Z2132⟩,⟨⟨(R u71 Z312 71),Z2809,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z976,Z3710,Z976,Z976⟩,⟨(R Z1555 u32 32),(R Z4131 u127 127),(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2286⟩,⟨⟨Z493,(R u121 Z3029 121),Z493,Z493⟩,⟨(R u7 Z1127 7),Z3873,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1769 u36 36),(R u112 Z2409 112)⟩,⟨⟨(R Z630 u69 69),Z3318,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1301,Z3951,Z1301,Z1301⟩,(R u70 Z1941 70),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2747,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3547,Z878,Z878⟩,⟨Z1456,Z4049,Z1456,Z1456⟩,Z2170⟩,⟨⟨(R u1 Z377 1),Z2838,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1008,Z3746,Z1008,Z1008⟩,⟨(R u96 Z1624 96),Z4155,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2315⟩,⟨⟨Z524,(R Z3103 u128 128),Z524,Z524⟩,⟨(R Z1187 u32 32),Z3896,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u100 Z1831 100),(R u112 Z2476 112)⟩,⟨⟨(R u70 Z674 70),Z3351,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1339,Z3973,Z1339,Z1339⟩,(R u71 Z1993 71),Z2639⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2764,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z907,Z3581,Z907,Z907⟩,⟨Z1488,Z4071,Z1488,Z1488⟩,Z2219⟩,⟨⟨Z424,Z2888,Z424,Z424⟩,⟨(R Z1053 u69 69),Z3792,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1656 1),Z2346⟩,⟨⟨Z552,(R u121 Z3148 121),Z552,Z552⟩,⟨(R u57 Z1229 57),Z3912,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3401,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,Z3993,Z1375,Z1375⟩,(R u100 Z2049 100),Z2662⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2788,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3629,Z942,Z942⟩,⟨(R u96 Z1518 96),Z4113,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R u100 Z2257 100)⟩,⟨⟨Z460,(R u57 Z2927 57),Z460,Z460⟩,⟨(R u70 Z1093 70),Z3833,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1716 u36 36),(R u112 Z2368 112)⟩,⟨⟨Z590,(R (R Z3206 u122 122) u128 128),Z590,Z590⟩,⟨Z1269,Z3934,Z1269,Z1269⟩,Z1895,Z2557⟩,⟨⟨(R u112 Z778 112),Z3445,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R u96 Z1406 96),Z4011,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u121 Z2100 121),Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2724,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3510,Z849,Z849⟩,⟨Z1434,Z4034,Z1434,Z1434⟩,(R Z2141 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2813,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z981,Z3716,Z981,Z981⟩,⟨(R u96 Z1563 96),Z4136,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2292⟩,⟨⟨Z501,(R Z3050 u127 127),Z501,Z501⟩,⟨(R u71 Z1139 71),Z3877,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1777 100),(R u112 Z2415 112)⟩,⟨⟨(R u6 Z641 6),Z3322,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1309,Z3959,Z1309,Z1309⟩,(R u70 Z1949 70),Z2598⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2751,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3563,Z886,Z886⟩,⟨Z1466,Z4056,Z1466,Z1466⟩,Z2183⟩,⟨⟨Z391,(R Z2853 u127 127),Z391,Z391⟩,⟨(R Z1025 u5 5),Z3763,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨(R u96 Z1634 96),Z4159,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2323⟩,⟨⟨Z529,(R u57 Z3110 57),Z529,Z529⟩,⟨Z1196,Z3900,Z1196,Z1196⟩,(R u100 Z1836 100),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z682,Z3372,Z682,Z682⟩,⟨(R Z1347 u59 59),(R Z3977 u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2644⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2771,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3593,Z919,Z919⟩,⟨Z1500,Z4075,Z1500,Z1500⟩,Z2223⟩,⟨⟨Z433,Z2901,Z433,Z433⟩,⟨(R u6 Z1060 6),Z3801,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),(R Z2355 u48 48)⟩,⟨⟨Z556,Z3158,Z556,Z556⟩,⟨(R u57 Z1235 57),Z3920,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z727 71),Z3422,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1383,Z3997,Z1383,Z1383⟩,(R u57 Z2067 57),Z2674⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2793,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z949,Z3641,Z949,Z949⟩,⟨(R u96 Z1523 96),Z4118,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R u112 Z2261 112)⟩,⟨⟨Z469,(R u121 Z2936 121),Z469,Z469⟩,⟨(R u70 Z1100 70),Z3840,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2374⟩,⟨⟨(R Z602 u5 5),(R (R Z3210 u122 122) u128 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,(R Z3938 u127 127),Z1275,Z1275⟩,(R Z1903 u69 69),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z800 1),Z3470,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1410,Z4015,Z1410,Z1410⟩,(R u121 Z2107 121),(R u100 Z2690 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3517,Z860,Z860⟩,⟨Z1442,Z4041,Z1442,Z1442⟩,Z2150⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2820,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z991,Z3722,Z991,Z991⟩,⟨Z1572,Z4147,Z1572,Z1572⟩,Z2302⟩,⟨⟨Z507,(R (R Z3076 u58 58) u59 59),Z507,Z507⟩,⟨(R u71 Z1148 71),Z3882,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1784,(R u112 Z2462 112)⟩,⟨⟨(R u6 Z653 6),Z3327,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z3965,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1958,(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2755,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3569,Z895,Z895⟩,⟨Z1476,Z4060,Z1476,Z1476⟩,(R Z2194 u59 59)⟩,⟨⟨(R u65 Z403 65),(R Z2858 u127 127),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1035,Z3780,Z1035,Z1035⟩,⟨(R (R u96 Z1638 96) u128 128),Z4163,(R (R u96 Z1638 96) u128 128),(R (R u96 Z1638 96) u128 128)⟩,Z2327⟩,⟨⟨Z536,(R u57 Z3117 57),Z536,Z536⟩,⟨(R u96 Z1204 96),Z3904,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u100 Z1842 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z697 7),Z3378,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1366,Z3981,Z1366,Z1366⟩,Z2005,Z2648⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2780,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z926,Z3598,Z926,Z926⟩,⟨(R u96 Z1509 96),Z4081,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2239⟩,⟨⟨Z442,Z2908,Z442,Z442⟩,⟨(R u6 Z1071 6),Z3809,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),(R u112 Z2359 112)⟩,⟨⟨Z574,(R u64 Z3173 64),Z574,Z574⟩,⟨(R u121 Z1251 121),Z3926,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,(R u121 Z2531 121)⟩,⟨⟨Z735,Z3432,Z735,Z735⟩,⟨Z1390,Z4003,Z1390,Z1390⟩,(R u57 Z2076 57),Z2678⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2800,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z955,Z3651,Z955,Z955⟩,⟨Z1534,(R Z4122 u127 127),Z1534,Z1534⟩,Z2265⟩,⟨⟨Z474,(R u121 Z2940 121),Z474,Z474⟩,⟨Z1110,Z3859,Z1110,Z1110⟩,(R u100 Z1731 100),Z2394⟩,⟨⟨Z612,Z3231,Z612,Z612⟩,⟨Z1286,Z3943,Z1286,Z1286⟩,(R u6 Z1914 6),Z2577⟩,⟨⟨(R u65 Z821 65),Z3479,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1414 96),Z4021,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2118,Z2695⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2738,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3524,Z872,Z872⟩,⟨Z1451,Z4045,Z1451,Z1451⟩,(R Z2166 u122 122)⟩,⟨⟨Z368,Z2830,Z368,Z368⟩,⟨Z1001,Z3737,Z1001,Z1001⟩,⟨(R u96 Z1616 96),Z4151,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2306⟩,⟨⟨Z516,(R (R Z3099 u122 122) u128 128),Z516,Z516⟩,⟨(R u71 Z1155 71),Z3887,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1826 100),(R u112 Z2468 112)⟩,⟨⟨(R u70 Z667 70),Z3335,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1328,Z3969,Z1328,Z1328⟩,(R u7 Z1977 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z3575,Z900,Z900⟩,⟨Z1480,Z4066,Z1480,Z1480⟩,Z2203⟩,⟨⟨(R u65 Z411 65),(R u64 Z2870 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1043,Z3786,Z1043,Z1043⟩,⟨(R u1 Z1647 1),(R Z4167 u127 127),(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2335⟩,⟨⟨Z548,(R u57 Z3124 57),Z548,Z548⟩,⟨(R u57 Z1220 57),Z3908,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1848 100),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z704 7),Z3385,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1371,Z3985,Z1371,Z1371⟩,(R u112 (R u100 Z2042 100) 112),Z2654⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2784,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z933,Z3610,Z933,Z933⟩,⟨Z1513,Z4086,Z1513,Z1513⟩,Z2253⟩,⟨⟨Z453,(R u57 Z2923 57),Z453,Z453⟩,⟨(R u6 Z1077 6),Z3825,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2363⟩,⟨⟨Z578,Z3193,Z578,Z578⟩,⟨(R u121 Z1258 121),Z3930,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1886,Z2545⟩,⟨⟨(R u96 Z771 96),Z3437,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1402 96),Z4007,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2083 57),Z2682⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2805,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z972,Z3668,Z972,Z972⟩,⟨Z1549,Z4127,Z1549,Z1549⟩,(R u100 Z2269 100)⟩,⟨⟨Z481,(R u121 Z2944 121),Z481,Z481⟩,⟨(R u7 Z1120 7),Z3863,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2399⟩,⟨⟨Z622,(R u64 Z3269 64),Z622,Z622⟩,⟨(R Z1293 u58 58),Z3947,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),Z2586⟩,⟨⟨(R u65 Z830 65),Z3491,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1418 96),Z4026,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2124,Z2707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
