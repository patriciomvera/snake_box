import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2447209 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16712007864) (lf 286739) (lf 286739)) (node (lf 102816082649251) (lf 119859250413626) (lf 102816082649251) (lf 102816082649251)) (lf 1581121) (lf 104576584825608357357895706)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 131957099724906) (lf 3557187619) (lf 3557187619)) (lf 5839118407) (lf 876643)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 14027432133) (lf 132506789388457)) (node (node (lf 29140078370853) (lf 3408255) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 121510330785941) (lf 9298240007368016167084))) (node (node (node (lf 1417373) (lf 8389501021) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 869299194036617376) (lf 999919527894007962)) (node (node (lf 118209782210711) (lf 3522841) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 99135754527527676485861384) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3342685) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 14027448519) (lf 109412288176133265261609034)) (node (node (lf 810742502202319010) (lf 138548666662936) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100906021021) (lf 12617996333166656897094) (lf 132507192090831))) (node (node (node (lf 10403094675) (lf 17114579134) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (lf 15235375299) (lf 139103053717661)) (node (node (lf 88520954929289) (lf 3375413) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571364) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 3359083) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 114912791199944) (lf 1071985919098699946)) (node (node (lf 100067236446375) (lf 139649252048936) (lf 100067236446375) (lf 100067236446375)) (lf 35738356244511) (lf 1777753) (lf 111225344864161882050265136))) (node (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 128657491050586) (lf 106114751783085) (lf 106114751783085)) (lf 125908377182403) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3178813) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957911) (lf 129207314768067) (lf 7584161833)) (node (node (lf 6644097059) (lf 3408249) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 14698602707) (lf 139104396091627)) (node (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117047) (lf 136903762043033) (lf 1007699)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 837765199746654370) (lf 131953878499386) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 47830836387863) (lf 3162383) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 136355548954736) (lf 3691405331) (lf 3691405331)) (lf 118211393167559) (lf 7181459491)) (node (node (lf 10805813403) (lf 3490133) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 15906480325) (lf 136905372803273)) (node (node (lf 10773132750418941878306) (lf 98966247473176) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723839311925) (lf 121510330671253) (lf 9298240007367613317292))) (node (node (node (lf 647199) (lf 16980476092) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 963870386419859607) (lf 3227941) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363464596172608782372) (lf 119310502125705) (lf 128108474425541)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 106115288719513) (lf 14966972619) (lf 131407546245323)) (node (node (lf 1026919682631073957) (lf 102265856147496) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472877) (lf 122610110882003) (lf 140203773485263))) (node (node (node (lf 12013723795) (lf 8523849841) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 138552693194836) (lf 11745452199) (lf 11745452199)) (lf 55530236715075) (lf 1135028616763637916)) (node (node (lf 119307817394325) (lf 3506485) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 58829979639883) (lf 1612349146718289990)) (node (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433594024) (lf 6107603027) (lf 68726792478821)) (node (node (lf 89464347826477860678582308) (lf 109963242962996) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 34638576148527) (lf 66526426882121) (lf 132507192074417))) (node (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 139652607492186) (lf 132504104607919) (lf 132504104607919)) (lf 125908377247941) (lf 140202699579599)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 1053962173398212802) (lf 66528037642341)) (node (node (lf 12013838499) (lf 3539321) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 14698569875) (lf 130307900350669)) (node (node (lf 8560118009301034107016) (lf 119858981978166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 136903761928345) (lf 679987)))) (node (node (node (node (lf 40134926082057) (lf 8389615675) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (lf 106115691323553) (lf 121510733373595)) (node (node (lf 10256777031044749778962) (lf 3326223) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (lf 117661570236615) (lf 15772442819)) (node (node (lf 10805813397) (lf 3424599) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 5436465227) (lf 1117024664621449416)) (node (node (lf 125905424130211) (lf 109961363914776) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 990909030104334484) (lf 7584211023))) (node (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 128656283091016) (lf 1433647) (lf 1433647)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 84628054252200188107210772) (lf 3424553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464596172608667668) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (lf 136901614297241) (lf 16040845519) (lf 131407411962059)) (node (node (lf 3691323431) (lf 117659019165736) (lf 3691323431) (lf 3691323431)) (lf 7084401006900703232156) (lf 119311441649815) (lf 1080995317913600174))) (node (node (node (lf 7748434236364146507923) (lf 8523751489) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 55531042054213) (lf 69825364451415)) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307581975) (lf 120410416455883) (lf 1612349146315407398)) (node (node (lf 88521290514584) (lf 3359091) (lf 88521290514584) (lf 88521290514584)) (lf 94905178124558541550665770) (lf 5839151171) (lf 68727060930661)) (node (node (lf 97318121824421) (lf 1474612) (lf 97318121824421) (lf 97318121824421)) (lf 69823216672799) (lf 48933972287513) (lf 132506789224625))) (node (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607913) (lf 2031736) (lf 132504104607913) (lf 132504104607913)) (lf 1026937276964839618) (lf 1144036915530088606)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 5436448837) (lf 66527500738601)) (node (node (lf 15235080355) (lf 3391869) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 58827831861283) (lf 131953610063926) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833775) (lf 1117012018828214424) (lf 1728691)))) (node (node (node (node (lf 11275534473) (lf 8255266907) (lf 11275534473) (lf 11275534473)) (node (lf 7315365933) (lf 1572928) (lf 7315365933) (lf 7315365933)) (lf 7121298999747529801888) (lf 999920078253867210)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 14832345237) (lf 3359067) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 6375989319) (lf 1117024664621220008)) (node (node (lf 99517413531813) (lf 1245208) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 52232641470535) (lf 7449960495))) (node (node (node (lf 1812111379) (lf 14093884496544365527102) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 88520954929301) (lf 3309867) (lf 88520954929301) (lf 88520954929301)) (lf 99517816152213) (lf 8560262142083443769540) (lf 1062977070778040516)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 114912858317001) (lf 1071986469458690250)) (node (node (lf 100616656707747) (lf 128654135607336) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 999917878962176150) (lf 1974385))) (node (node (node (lf 46732801122323) (lf 8121098305) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 138552827412566) (lf 62126769446953) (lf 62126769446953)) (lf 117111478853827) (lf 69825364418639)) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835849238) (lf 129207314784459) (lf 7047258185)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 14430150867) (lf 68727060930605)) (node (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 136903762043093) (lf 1085498367919390896))) (node (node (node (lf 954848893111279762) (lf 3211529) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1080969475564880040) (lf 131956697071716) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 4899528771) (lf 827491)) (node (node (lf 981871590655615122) (lf 3244363) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 14027432139) (lf 62129453998121)) (node (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 12544200349672429731860) (lf 139104396091565)) (node (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548574) (lf 51133398278171) (lf 8121032761))))) (node (node (node (node (node (lf 548883) (lf 16711876792) (lf 548883) (lf 548883)) (node (lf 129204361715875) (lf 1523770) (lf 129204361715875) (lf 129204361715875)) (lf 35738356260913) (lf 104576584816600607743361050)) (node (node (lf 30238247673875) (lf 3260685) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 136355146301546) (lf 3557187603) (lf 3557187603)) (lf 12027664488512367419458) (lf 811075)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (lf 66524816023607) (lf 14832771277) (lf 136904835899593)) (node (node (lf 55528357437477) (lf 3441023) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 121510599237829) (lf 8855504637150434525356))) (node (node (node (lf 1679517) (lf 14020088513050138345532) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 869298094524989600) (lf 1810525)) (node (node (lf 819742003801809042) (lf 3244315) (lf 819742003801809042) (lf 819742003801809042)) (lf 1482805) (lf 128106595147973) (lf 13134568224772871192612)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (lf 101717107974297) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 1026915284316102818) (lf 139648178307096) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557138605) (lf 12617996333166656897046) (lf 132507192090799))) (node (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 1135028616763703500)) (node (node (lf 119307817394327) (lf 3391797) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 8560262142083443753096) (lf 7047241799)) (node (node (lf 14966841503) (lf 3391851) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 131955422773452) (lf 1941613)) (node (node (lf 100067236438178) (lf 100067638165556) (lf 100067236438178) (lf 100067236438178)) (lf 69823350956091) (lf 48934106603593) (lf 132507192107241))) (node (node (node (lf 10182981046451145187346) (lf 3227907) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091735) (lf 981897982156300482) (lf 8121032777)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276715) (lf 14430134467) (lf 132507057873101)) (node (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117039) (lf 136903762026697) (lf 1007667)))) (node (node (node (node (lf 1597603) (lf 8523849851) (lf 1597603) (lf 1597603)) (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 122610379350171)) (node (node (lf 47832447000599) (lf 3211535) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 138554572243056) (lf 3959840803) (lf 3959840803)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 10537361557) (lf 3539285) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 15906611405) (lf 136905372803241)) (node (node (lf 10773348923201055662114) (lf 100065759117336) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570810925) (lf 990910679573217476) (lf 1957999))) (node (node (node (lf 148439304618014) (lf 16980345020) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 963870386419851410) (lf 3326245) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608782356) (lf 128106595147913) (lf 128108474425509)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 136902151184567) (lf 16040714443) (lf 131407546245291)) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 119311441748119) (lf 140203773485231))) (node (node (node (lf 14161207443) (lf 8523849793) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 55531042021443) (lf 1135028616360984732)) (node (node (lf 119307280490633) (lf 3522869) (lf 119307280490633) (lf 119307280490633)) (lf 1499191) (lf 58829979607107) (lf 1612349146718289958)) (node (node (lf 106113677910173) (lf 3408241) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433594008) (lf 5704933443) (lf 59930565189709)) (node (node (lf 89464347826474012186542088) (lf 116560312827956) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148511) (lf 48934106505241) (lf 132507057856721))) (node (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766697) (lf 1867876) (lf 106114751766697) (lf 106114751766697)) (lf 954875284611965122) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3342661) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552530086) (lf 1679437) (lf 62129454227529)) (node (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 8043744303020015894674) (lf 130307900350637)) (node (node (lf 1400875) (lf 1490998) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 977398781112287384) (lf 1666398938913718322)))) (node (node (node (node (lf 145140366901257) (lf 8523833451) (lf 145140366901257) (lf 145140366901257)) (node (lf 3020251173) (lf 116561118134336) (lf 3020251173) (lf 3020251173)) (lf 106115557171377) (lf 122610245066955)) (node (node (lf 100615582834835) (lf 3178773) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (lf 117661570228418) (lf 15772442787)) (node (node (lf 12684894365) (lf 3473751) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 5436465223) (lf 1117024664621449384)) (node (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 990910679573102740) (lf 7584210991))) (node (node (node (lf 13825851550) (lf 8523735135) (lf 13825851550) (lf 13825851550)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 12839492372788972978204)) (node (node (lf 84628054252196339615170568) (lf 3457321) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916265447603) (lf 119310502109321) (lf 130307766132901)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 8781650092566125297862) (lf 131407411962027)) (node (node (lf 3691307043) (lf 119858042454056) (lf 3691307043) (lf 3691307043)) (lf 9298023808194401697964) (lf 122609976631447) (lf 9372026984762365821102))) (node (node (node (lf 1220629) (lf 8389599345) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 128657222615126) (lf 16040583343) (lf 16040583343)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 7969714099905612644488) (lf 3473719) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437260579666835947558) (lf 129206509478091) (lf 1908841)) (node (node (lf 105563922088092) (lf 3391859) (lf 105563922088092) (lf 105563922088092)) (lf 94905178124558541550665754) (lf 5839151123) (lf 62129722662989)) (node (node (lf 92919941079177) (lf 125356405981236) (lf 92919941079177) (lf 92919941079177)) (lf 96114251527134608856825886) (lf 66526426865689) (lf 1085498367919587536))) (node (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544936) (lf 2064508) (lf 864788446912544936) (lf 864788446912544936)) (lf 1026937276964864197) (lf 1144036915530023070)) (node (node (lf 120409073901723) (lf 3457353) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 6241787981) (lf 57731139051561)) (node (node (lf 12013887651) (lf 3416479) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 48933972254741) (lf 132507057823949)) (node (node (lf 10994520702001000833058) (lf 136351656640566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833759) (lf 1794139) (lf 15168323762)))) (node (node (node (node (lf 13423018121) (lf 8255266875) (lf 13423018121) (lf 13423018121)) (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 869299194305118384) (lf 999920078253867162)) (node (node (lf 118209782161559) (lf 3375385) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 99135754527527676485877828) (lf 57731139018789)) (node (node (lf 14832607389) (lf 3391835) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 7449731143) (lf 1925227)) (node (node (lf 125905692598437) (lf 125354526933016) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 52232641470487) (lf 8523735119))) (node (node (node (lf 1812127763) (lf 140203773386943) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (lf 14161600707) (lf 139103053766861)) (node (node (lf 84122774184073) (lf 3178801) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447589) (lf 7969930299079227113608) (lf 1062977070778040484)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 132505178595533) (lf 1071986469458690218)) (node (node (lf 100617059377319) (lf 131952670539816) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 972895731106496662) (lf 7584211053))) (node (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681343016) (lf 139652339056726) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 120410416439491) (lf 7047258153)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 14698586323) (lf 68726792429645)) (node (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117051) (lf 119311441764505) (lf 1085498367650955440))) (node (node (node (lf 954862087250813074) (lf 3260681) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (lf 5302198343) (lf 7181475939)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813337) (lf 13758980293) (lf 66527500509225)) (node (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311931) (lf 12544182333624451366932) (lf 139104127590605)) (node (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751483038) (lf 51133398212635) (lf 1693419987324829752))))) (node (node (node (node (node (lf 141841429446674) (lf 136904768684216) (lf 141841429446674) (lf 141841429446674)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 35738356162593) (lf 104576584825607806998102042)) (node (node (lf 47830433718291) (lf 3293453) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 138554169589866) (lf 3959873587) (lf 3959873587)) (lf 113812943986883) (lf 811043)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (lf 31339772715033) (lf 15906513101) (lf 136904835899561)) (node (node (lf 55528894308389) (lf 3473791) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 121510599237781) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 139104127525053) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 139650862661696) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 51133398294605)) (node (node (lf 963857191877664914) (lf 3277083) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538661834789) (lf 119311039013063) (lf 13134568226422339960868)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 136901614297269) (lf 16040730831) (lf 109412288167125515646877738)) (node (node (lf 1026919682362613922) (lf 98967321215016) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 106115557138589) (lf 12617969311018801217558) (lf 140203907735759))) (node (node (node (lf 14161191059) (lf 140203706269886) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 131955623329876) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 995415378645057692)) (node (node (lf 88520954912905) (lf 3424565) (lf 88520954912905) (lf 88520954912905)) (lf 828761849185206420) (lf 1663051) (lf 7047012391)) (node (node (lf 8191210140627843104918) (lf 3441003) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614182553) (lf 1728595) (lf 62129722712165)) (node (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 66526426882133) (lf 132507192107217))) (node (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 136354072559706) (lf 106114751783081) (lf 106114751783081)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3277119) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107859607) (lf 1053955576194228418) (lf 8121032745)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 14430134419) (lf 132507057873069)) (node (node (lf 8560118005452542083208) (lf 116560447045686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117023) (lf 119311307448473) (lf 811091)))) (node (node (node (node (lf 13020446866) (lf 8389615723) (lf 13020446866) (lf 13020446866)) (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 121510733439179)) (node (node (lf 47832446984211) (lf 3244303) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 113263121064130) (lf 15369789635)) (node (node (lf 12684861595) (lf 3359063) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 990910679573217428) (lf 7584211051))) (node (node (node (lf 1433759) (lf 139104060407996) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 1638472) (lf 15906349229) (lf 15906349229)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 119311039013061) (lf 130307497681093)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 14966972615) (lf 130307900334251)) (node (node (lf 2751782947) (lf 109962437656616) (lf 2751782947) (lf 2751782947)) (lf 139100905971885) (lf 122610110881991) (lf 1144046262788374734))) (node (node (node (lf 12013756563) (lf 8523817073) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 46734412161093) (lf 1826911)) (node (node (lf 119309428007061) (lf 3359031) (lf 119309428007061) (lf 119309428007061)) (lf 31339772698647) (lf 12175256455500821782594) (lf 1612345847780524070)) (node (node (lf 106113677910169) (lf 3457393) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433495704) (lf 5704933395) (lf 59930565189677)) (node (node (lf 89464347826477860678582280) (lf 117659824472116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705591) (lf 66526426882073) (lf 132507057856689))) (node (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 1917034) (lf 132503030833321) (lf 132503030833321)) (lf 1026932878649893058) (lf 1144036915530088654)) (node (node (lf 120409073885339) (lf 3211591) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 5436448843) (lf 62129454227497)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 1744981) (lf 139104127639757)) (node (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (lf 140200551866543) (lf 1117012018962530456) (lf 1859795)))) (node (node (node (node (lf 145140367032329) (lf 8523833435) (lf 145140367032329) (lf 145140367032329)) (node (lf 3288703013) (lf 117660629778496) (lf 3288703013) (lf 3288703013)) (lf 106115557171361) (lf 122610245066907)) (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 1646665) (lf 1053967672365564066)) (node (node (lf 14832378013) (lf 3490135) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 6375989323) (lf 1080992018976014504)) (node (node (lf 125905692565667) (lf 117657945423896) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 1761367) (lf 8523735147))) (node (node (node (lf 1204243) (lf 8523735103) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 121510733455565)) (node (node (lf 84628054252200188107210760) (lf 3522857) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973740197) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 1712209) (lf 131407411765419)) (node (node (lf 3691372583) (lf 1376296) (lf 3691372583) (lf 3691372583)) (lf 9298023808194401697948) (lf 122609976533143) (lf 1144046262788145326))) (node (node (node (lf 29138736029715) (lf 8389599297) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 131955757547606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 11953868503918762827842) (lf 69825364451407)) (node (node (lf 7969822186296669536392) (lf 3506487) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835947542) (lf 120410282221763) (lf 7584161893)) (node (node (lf 105563922088088) (lf 3424627) (lf 105563922088088) (lf 105563922088088)) (lf 94905178115550791936065562) (lf 6107586627) (lf 62129722662957)) (node (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405495) (lf 66526426767385) (lf 1085498367919587504))) (node (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328744) (lf 2080894) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1630279) (lf 1144036915261587614)) (node (node (lf 120409073868947) (lf 3490121) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 7315497029) (lf 66528037642313)) (node (node (lf 15235113123) (lf 3441021) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 10994736874783114616866) (lf 138550679928886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 52233044189267) (lf 2039929)))) (node (node (node (node (lf 13423149193) (lf 8255135803) (lf 13423149193) (lf 13423149193)) (node (lf 11611234469) (lf 128655746220096) (lf 11611234469) (lf 11611234469)) (lf 869299194305118368) (lf 999920078253801626)) (node (node (lf 100615985488019) (lf 3408153) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 99135754527523827993837576) (lf 13134568226422340206660)) (node (node (lf 8117414157133615939732) (lf 3440987) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 7449862223) (lf 59930565173291)) (node (node (lf 125906229469349) (lf 128653061865496) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 47834326425623) (lf 8523735087))) (node (node (node (lf 3422740499) (lf 17114710238) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 101715094462613) (lf 3244337) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 14966579355) (lf 3506535) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 100617059360931) (lf 136350717116456) (lf 100617059360931) (lf 100617059360931)) (lf 1564735) (lf 999917878962077846) (lf 7584210993))) (node (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678124) (lf 1785946) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 117111747289283) (lf 12913288357382577569822)) (node (node (lf 50031738724379) (lf 3440955) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091763) (lf 129206509461699) (lf 8121098345)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 14295916739) (lf 68726792429613)) (node (node (lf 101716705222793) (lf 139650057355316) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372719) (lf 136903762043081) (lf 1085497268139327664))) (node (node (node (lf 954862087519248530) (lf 3178765) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 5839069255) (lf 6778806339)) (node (node (lf 981886983818403986) (lf 3178833) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136309) (lf 14832738507) (lf 136905372803301)) (node (node (lf 55528088969251) (lf 3359103) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588483047582) (lf 104576584825608357357961290) (lf 136904835801273))))) (node (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 4362592289) (lf 122610379350227)) (node (node (lf 30238650343447) (lf 3326221) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 139653681234026) (lf 3691405347) (lf 3691405347)) (lf 118210990497987) (lf 7181459523)) (node (node (lf 6241624093) (lf 3473749) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 14832738501) (lf 128108474212521)) (node (node (lf 55528894341157) (lf 92369177608216) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 119311307415701) (lf 9298226494919463764140))) (node (node (node (lf 13691617436) (lf 16980476124) (lf 13691617436) (lf 13691617436)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 963870386017198226) (lf 3522851) (lf 963870386017198226) (lf 963870386017198226)) (lf 31339638464533) (lf 128107668906183) (lf 130307766132963)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 13893198023) (lf 131407546245347)) (node (node (lf 1026919682631049378) (lf 100066832859176) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472885) (lf 12617996333166656798742) (lf 140203907735727))) (node (node (node (lf 10403111059) (lf 8523849849) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (lf 46734143692867) (lf 1135028616763703452)) (node (node (lf 101715631349909) (lf 3473717) (lf 101715631349909) (lf 101715631349909)) (lf 846776247694688404) (lf 58829979623499) (lf 6644359207)) (node (node (lf 1318945) (lf 3457387) (lf 1318945) (lf 1318945)) (lf 7084382990303170461848) (lf 5839167571) (lf 68727060930667)) (node (node (lf 22542605918217) (lf 105565196386356) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956087) (lf 48934106603545) (lf 132507192107185))) (node (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849705) (lf 138553095848026) (lf 132503030849705) (lf 132503030849705)) (lf 125908377215173) (lf 140202699612319)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (lf 105015642841239) (lf 1053962173398221003) (lf 7047028777)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 14698569923) (lf 139104127639781)) (node (node (lf 8560118009301034123400) (lf 117659958689846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 136903762026649) (lf 811059)))) (node (node (node (node (lf 1122313) (lf 8389615707) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 139650460008506) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691389105) (lf 121510733439131)) (node (node (lf 47832447049751) (lf 3260687) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 138555109113976) (lf 12282405043) (lf 12282405043)) (lf 117661167575234) (lf 15369789603)) (node (node (lf 14832345243) (lf 3408215) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 1695823) (lf 136904835670185)) (node (node (lf 99517145063587) (lf 105563317338136) (lf 99517145063587) (lf 99517145063587)) (lf 95509714830349899919622172) (lf 972894631594852500) (lf 8523751535))) (node (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 68725718556749)) (node (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (lf 11363464594523139899412) (lf 128107132035269) (lf 130307497681061)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 136901614297257) (lf 16040714439) (lf 130307900137643)) (node (node (lf 3154452519) (lf 116559507521576) (lf 3154452519) (lf 3154452519)) (lf 139100905971869) (lf 122610110881943) (lf 1144046262788374702))) (node (node (node (lf 14161240211) (lf 8523817025) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1753174) (lf 12819226791) (lf 12819226791)) (lf 55530505183301) (lf 52232909938767)) (node (node (lf 119307817394313) (lf 3408183) (lf 119307817394313) (lf 119307817394313)) (lf 30239992635415) (lf 12175328513094859710530) (lf 1612349146718060582)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 6107619411) (lf 68726792478797)) (node (node (lf 89464347826477860678565896) (lf 119858847760436) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216672815) (lf 66526426865737) (lf 132507057660081))) (node (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 1966192) (lf 132504104607917) (lf 132504104607917)) (lf 1026937276696404162) (lf 1004422578034032798)) (node (node (lf 102815008776339) (lf 3375433) (lf 102815008776339) (lf 102815008776339)) (lf 828762948696850582) (lf 5167996997) (lf 66527500738633)) (node (node (lf 12013854883) (lf 3375485) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 48933972369477) (lf 139104127639725)) (node (node (lf 58827831894059) (lf 128655075131446) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866527) (lf 1117012018962432152) (lf 1859763)))) (node (node (node (node (lf 110512261243017) (lf 8523833403) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042157) (lf 119859653066816) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 122610245001371)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 44535120453701) (lf 1876069)) (node (node (lf 12684861589) (lf 3539287) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 7449731147) (lf 1117020815994978472)) (node (node (lf 125906229436579) (lf 119856968712216) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472891) (lf 48934106488855) (lf 7449960527))) (node (node (node (lf 1543675923) (lf 8523604031) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 139103053766869)) (node (node (lf 84628054252200188107194376) (lf 3195179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103915996995749) (lf 119311039013001) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (lf 136902151184565) (lf 1513271052884099148) (lf 129207851638955)) (node (node (lf 96218610196643) (lf 125355600674856) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 999917878962176198) (lf 1144045712696787118))) (node (node (node (lf 46730922074131) (lf 8389533761) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (lf 112713432342723) (lf 69825364451359)) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437233557518980268054) (lf 129206375243971) (lf 8121032805)) (node (node (lf 105563922071704) (lf 3473779) (lf 105563922071704) (lf 105563922071704)) (lf 105016045559987) (lf 6107586579) (lf 68727060930637)) (node (node (lf 101716705222821) (lf 131953475846196) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405487) (lf 119311441764553) (lf 8892402629997261095088))) (node (node (node (lf 810733705035423890) (lf 3178761) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1080969475564880044) (lf 128658162139236) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 47833655337027) (lf 1859683)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558581) (lf 7315628109) (lf 66528037642281)) (node (node (lf 8338730055520019054755) (lf 3473789) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026805) (lf 12544200349672429731908) (lf 139104396091597)) (node (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548590) (lf 51133398278219) (lf 8121032793)))) (node (node (node (node (lf 147339658756124) (lf 2072701) (lf 147339658756124) (lf 147339658756124)) (node (lf 12684992683) (lf 131954281152576) (lf 12684992683) (lf 12684992683)) (lf 869299194305052832) (lf 990912328639266970)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 99135754527527676485877768) (lf 13134568226422340206628)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 14027448523) (lf 59930564976683)) (node (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 52232641372183) (lf 140203907735787))) (node (node (node (lf 10134659219) (lf 17114710206) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 1736788) (lf 7449600047) (lf 7449600047)) (lf 14161633475) (lf 139103053717709)) (node (node (lf 119307280507029) (lf 3260721) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 8560262138234951729288) (lf 1062975421309026468)) (node (node (lf 12819095703) (lf 3539303) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 132505178579145) (lf 1062978719843958954)) (node (node (lf 95668787273890) (lf 138549740404776) (lf 95668787273890) (lf 95668787273890)) (lf 35738356244535) (lf 999917328870719638) (lf 7584194641))) (node (node (node (lf 46732801155093) (lf 3195139) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 125358956118106) (lf 97318524526761) (lf 97318524526761)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3522875) (lf 50031738740763) (lf 50031738740763)) (lf 101717107957927) (lf 129207314800843) (lf 7584161865)) (node (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 14295916691) (lf 132507057873125)) (node (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 119311441666201) (lf 1007715))) (node (node (node (lf 954862087519273109) (lf 3195149) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (lf 5839052867) (lf 6778806307)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 15906480331) (lf 132506789388489)) (node (node (lf 55528894275619) (lf 3383707) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 119311307530437) (lf 9298240007368016167116)) (node (node (lf 129205167038635) (lf 117660227125306) (lf 129205167038635) (lf 129205167038635)) (lf 9371806279240076607646) (lf 104576584825608357357961242) (lf 16712007896))))))
set_option maxRecDepth 524288 in
private def p2447209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c55f87670ec229ac5378b1906da0fbc1f583db006627ac50c8b27001a01142af8a3f02b228b422886eb0d3a24bc4378907160e2c820acc3bd101e29cc40a8a7502b22c1e311882a82b31d0c51f850f14d6293c3ef883d0c9a1b545838a71152e056418187fb0896259434e8b1f90de24ba583ca6b0fbe2c1c58f870f0d3e26d40d18185058e2742593c50f077a293c3f887df084a157451f882b107a188c08c864d02b21b545838b1f0d3a1a7c2288179145a0b1c38789d1164b06144da4b1f8fc624a4497887510de23344838b21145a1c3c58f89b513320bfc591c08b05a92c863f084510b8615da58fc7e30bd21c3c40189b505ea2c760d882d2960f1f8c3f087ff1002170417a8b07125221d4466890d05aa16840458b1b88fa26642f48a2c960f17043f087df0d3a1a7c2288179145a0b1c2f489d11332022c02f85a30af22ad6583890c82b3293c3f187df14e22a5c37483030ff6257c4b0887510d6233449582d505a61a7c046808f02b22ad258ccad9040e2bd45728a5d162e205453a8367107d2c5e56c820715ea2b9452e880f14e6216c5894af595b208140ff8af5162e29d4405881514e6297407980f501da00cc5688abf004e1ce431d85310c312c5e57a8ad9040a07fc58b8a73101e297407980f501da2c3c5718ad1004e18642858738962f216c4158af5021e2afc42d8828962311f45164af596222bd43108a5d102a20f453a4b15905229ca588cad910b62bd43108a5d101e2c4c5394aff8b8216dc54b4af590b62b64102820703fe2bd452e8815101e29d45398b1115fe2c4e395882896231cb44144aff907e0d8c3f94af58c3e2c3c53a880b14e62bd431e802690b72b64102820706c22bfc53a885b14e6203c52e8ae50c422c3e3338b0b8cca00ca42dcaff14ea2b641ac835d06ea081c0ff83a1072e0e7458080271432216c5854b0d90d6230c1554b0b8fe61ccc41f4b098f3e20fa42dc4eb13a21fb45558739149e1e2c571879f023e29bc41388410c4618fc283864d028228fc585885b16072164538488b90d6240c2bc485b960627443f087df160a29ac5848a2d11162304464887510e224d443089090d9611fc0d582f313d606cc0da81b110b626d4002870f00b21ffc2e0857896170bd417b82ed13d52c263f0847d08a2170c4308577160f21d44804b058d7e1ae438281a096071b4c36a86b914d5222e3f182a9055605e402f86bf133229ac2f4818510060d144da48618fc21f7c582485b8fc61f843ef885b10be2174430887d111600ac2408b030552230443a8b05921a24d42d086c90b821b4c3ff4b038fc61f7c0bc86bf14d61b540c386c9003e24d4030887511820aaa562c005030e2b1257fcad906c2081c0ff880b102a29cc52e83a1004e2bd631d8ae78c3e2b962b4856700192b6656c8ae50fda1fbc1b88ae715ea29d4405881514e629741d0839f0c3e2bf631d802695eb2b9c56c8ae50fde0dc41b987ed07de0fb457180330e7a2c04539880f14ba19943104ae795b22b943f7837106e62b9c53a83ef07da00cc26984df15f92b9656c8ae514ea2c0c571874115fe0dc41b7829d053e2bd40064aff95ca29d45818ae30e821cec56c8b0115fe29cc4078a5d09be00cc1f68af706e52c0e5728a7515b20fbc1b783730fe20a7414f800d15fe1cfc5808a73101e2974333862096030e8455f4aff89c2135c57eca5d101e29cc57dc3a1073e009a572cad9101620545398a5d15ca1384573837115ef0a74575c29f00192b9e4058a7307422baa572c73f157e0e8431e83710fe2187a56ccae5021a2b6407980f515a22bbc5718a7510162bac5398abf15cd2bbe39d8741045a13fc0134ad995ca043452e8aef101e2b62572cae501ea03ac52e880f14e62bce55f882895cb2b44579829d06ca00345728a5d15ee205409e8af9908229d2572c0f301da2b542708abf0e8229cc4058ae495e72b441b5813b15e61cec3a084ff15ea003457b80ed09be009c019822b049e05da57bca5d01f2203c087882b14e52bd627084dd14ba00cc40a83ed14e92bce09d825300661ea42958a7515ce202c40a8a7314ba03b455f4aef94ba203c5398ae7021a0e7c01384fd15dd2bc60bc817695df29744078aed904e29ca575c80b102a29cc52e839f15d313640134ae78e7e1cf43488693001a03d40778a5d102a2b9653a8ae38f562b863d4803295a7222c43fc01f10c221fa566c361021a03cc07a8acd15a629d4409880b14da2b6655f8a72959b2b340068ad515b12b3656d8177159a29b439d873f0a562b7e128803295bb1e343654adb8d262b665368acd901a2b345394ad790b6001256ac69109c21cfa569c0f501e60d8408686970f7208b4013850b09fe18643328033159a1e043d5874115a31a44567c69300192b361cb8acb90b22862564c061158f0014562c01f10b625ac43e4ac392fe233247bc8f712d623f2560c9350d912afe3b7876d004d2af6148839106d92aee2288a2c95730b044e84ab783662ad60da8ab3800a00ac42f896d11152ac6445802a90db21b44ba4aaf92a225fc4af4aad886e10cc39c4aab8ac615940064aa9813616ea553c4610b1d2a9618789e095472784550c319134d2a7e52785c914592a7654d89e1061e270a54dc2fd0606271a54cca9914f61b545444a998dae1b7453c4a9794e228fc54ac5c5149d) (ReplayFast.packedGroup 6 0x304e19e880096db2db43644c1183560bba607c79f107930364bf89289223258c4884c0b956a1682486c97f1219302619e8802980f0cf4602c5e1100523965a88928911f223c4a488e498071de4600c3ad10512fde1d783ad17ed2ffe23e86c897fb1a2c3f94bfb8a8a16fa5fcc333172d2e4e1998b9297ef1ddc013492392d6248a5fac29107220b02448c33304e21062434c02b10d222425f9c38106a52fc649a897f11dd2fbe3f7873a915b22b40e54bed85ea200a5f5c43109192fa607a837297cf1dcc01348b5874e20aa439c873116922c64b188b097cb24a43504be3970a2d325f0c7770fb92f7e1d38bdd8ee220a25edc3d506d92f663bb8bc297330f845cc4bd790da23125b6cb6d12792f56436890497a719e43644bd18cf21b325dbc3d5176d2f3e14b83eb06d92f3649588ae9797230c44e4b8d907e2e344204bc9849e00ca470c8e1071d2f1e19b8802918725cc4614bc591e224ae4b9892a97871de40134bc1958622b244fc927113d2efe38487fe96f31c3c5bc4bbb852e2eea5dec7510daa2d2a5ddc39706d92ee61ce836c976f0a5c1764bb592ca2c843654bb388d2009a5d8c5470af52ebe147832505d922ce46381cb10df21bc4594bad8fd62eae460897f12a12ea632f8ba789be18825d2c77d004d2e8e31f882692e325cc4b84ba18bb2200a5cfc32510052e7656188c097370f6c55e486b90d624da5ccc28f063e0bb25cbc27108412dbe5b781ca972b0e744144b9384e2108a5c8c32f1001232e43988ca971f0d0413881e6971b19ac5c5c7a700652e261d48026970f15ec438c87112112e162bd8b83925e253c4834b8192122dfe49388c896fb0d044004b7b92e6240a5bcc33b10092dde58f88c692fb25fc4be4b758cc216fa5b9c47b0d912366195880090eb21d446c4b718656200a5b7c8b310de25943fd4b6d893a23d643888f496d71d9c4144b698bc61ffa5b3c5dd0ffd2d9624085a10a3a1b225b1c33710012d8634087ea96bf153c32784810b412d762ac85d70b752d6e147832505dd2d661d3882896af09fc1c082a896ab09f417c81b1055a1b345a9c8c116a325fc49a4b4f8a0e009a5a6c4510d412d2e33c869e969311a42c38b47858e2d161d28b438746009a5a0c8190a921faa58bc4fd162d2cfe2ac85d90b712cf635e86bb0a121dd40134b3b8d7a1aec284846a965f14bc3074b19840e1d0256dc67b0e8a1c8a4a0c67b0e921c82430c97f1281183e129803282b30564536880d14e6183c4158adb10c2183c0ac8a6d102629d44068a73103229741d0839f004e2c6430e84d11572211258cc15914da2b6c430881314ea0d6c4214af984020dca56dc15914da204c53a881914ba21845878acd87da20fa430c60f02b229b44068a731032297441583a1073e009c41384ff10c21fc41af861e90c30564536881314ea206452e8af9161e1e9c537880d14e6183c41d824d10560e841cf8027104e1dec53586d50a121d0c1ce89d1072e28641ba8661149e0944333864d0f160dcc07a8615159a29c458c89eb05ee2ce44da8b2f10ea24344308adb16212cbe3f187df118224a4155869d00a6164451f8575165d2ce617b86d50fbe09640d881850d96072459bc935166725fc4564b1985e60bac19880a495b71f8438787ff100217042f4832f0b46266404589ea959b0564536881314ea2be440c8a5d10762c3c12683730c2a1fcc4068a730c1e20ac1d0839f004e209c3bd8a6b073a1e9c5378acd15b6069a57cc60f02b229b44098a75101a29cc40c8a5d15f22ae4295861d06b620aa58bc4ff104d2be60ac8a6d10262be2307c15914da204c53a880d14e6206452e863b0c7a009c1cf860f15722104587860b160f07dc1b74ab987de0fb4019460f8c1e0a7c14e800d0fe20564536881914ba204c53a866509b618841b288408c1f0564536880d14e6206452e863b0c7a009c1cf860f160e0daa307cb1702b229b44068a731032297431d863d004e0e7c4098a7507b60fbc1f583ed143200cc4f58b0f16320dc430780f5077a2ccc0068b3514d6204c53a8b0314de1b5455c4b358d1e1fca55cc81314ea2c0c537874515712c0e3d2883c9573143c4068a731032297431d863d004e18dc51f8623102629d43f187df107a1e2c29787a514de20a4581822b08962ae434e892910ea233449a82d50d92020423f85bf149d2cce28783bd101a29cc40c8a5d0c7618f40138637147e188c4098a75084a20f43c5852f0f4a2c0c5374b2b92e62582581c8290e861df41158a6b0daa2ae45958b0295730bd417b8ab896571f8c59581b1136a2cbc43a88cd05aa02042df8a4f1663023c0468ab6965f1f843ef890112521a742288a2d0e1e1ffc40085c10bd20cec2bc8b2d9332017c4e84b2b8fc61f7c594c2d30d962c9e4698b21929e24ea58cc1fb06ce2b943104b1782b229b44068a731032297431d863d004e0e7c3088371160f08844144af58a5620f256cc2a902f21afa0accaf514e62b640ac872f03fe2c1c1d0802709fa209a583cad902b21cbc58a8af582b22b64102820703fe202c4078a7514ba138426f84d915ca0034019802715ea03d414f83ef02360db257ac15915b20814103880b101e29d452e84e1161e003442dc0f50c35056656c8205040e07fc3ef885b15ea1fb43f88aab15ca293c52e8815101e29d45398b170e72)) (q (ReplayFast.packedGroup 6 0x1d0c33c83750f16349436c8d2713620cbc4f386a318e9349e0c28d271989348e52b80330ab2163469185909a4b0b7c5358cab104e346c3bb87c30e8619e41ba87a70f4a15143f4858d0b222f641d08d251a4600ca692c4450546295c40085e308da28a4004800b086e1b643f9869d054224bc197894f1362231c0c282f50551348e2eb866b17d6347e4208cf3827e16fa655c79f0cf20dd415187a70f4a1e2c51d8a47148600cc413811f0cd61d0c3e18bd9108220043ff83a107e604fc17a85e10bba27f44f28993144e09fc3518c750a8a31b667985be95e300240058cf08d471b644ab8951129e25fc497893b11821a7436486cb0556112423d8c6c85bf1e7c53586790f4e1e943c582df148e290c0198827023e1d0c3e1877717b21ffc07f83a1021a17044fe827f10362bc451e854f0d452bc6587843f8c36187421f84e485bf1e7c33c87a505be209c68d87770ab616446908bd91113043430f42df8f161e7c3d288271a4a346c3d382df0b22164c3f687f10aba157c4444a6598ea32ac6514a35979a072a444c5c11112178c116874317b20e841068a3514c2280468f881b04fe11f436c87eb10d61b2251aca3514da34a45014a3592ae253c497893b146a1b2c0d5800d15e22d2a51ac6d9145922263a18a8314ca00cc5ec8819023e03fc1d08a0b04fe1a8e3f5895712a6253c4b98947121e1c843918b5f098e07b444442df8f161e7c3d288271a4a1f1c3bb87c30e861e9c2228ba317b203fc1d08d2305be1ffc5418a65141600cc40c827f023e1fac4ab894f125e251c35187210e46061c26484c7111307bc569457f92d6222216fc4450546347c2bf8d2d12ae253c497869d0d461b6c0bc82df146a11b461588010012002c21b832f19e10b7e2bf85e30bca12cc22c89bd03d2078c1a581b905be322a696cd2b0bc62a0c6948a0a9a5728c44fd8d29903209fc3f54d2796ee0aa2692cd1b0eee1d0c2a2854f0b2211145ec8d210b1a043430f8d1f1a4711f436c8d1c9a4310cc2724d1f94ca178c5154d1d8d92239434e4d1b822e2f6268cc7eb1956168268acbf713a5344e413882b1a2634545ec8d178ab2045c1d7858d0bb2276268acbf71399344e5fb89ca9a2309fc1544d0f8aee2e0c3504d0d99ea1682685cb2705a5342636a869c920b258c4824d07852e1fca496c963125934160c28b549a071a043ca8cbc91af23a446b4d018e6e0dca67fc04d01ed33f614787f299f70cfc20c4cf988fa33de2d086c919eb2c844894cf3891a0024005843d19e30a843f9494d929e25325bfc5590b6d2cae4848b7f0555240e595890299df1d146744ced81160c0465183c719620b522b5c007001615aa675c375105133a633d869e85a30b443674ce785aa2cc4169488d911a00aa672c47d0b49338e3fe842099c31e2c3ec4cdf8a9e328a66ec7df0d99336e195842099b30fac41f4b338fd6072c599895099af19e463c4cd585220db2669c07301b1334619880d6999f1e34666c6810d91332e13e82a899930dd43a18828926b0ef441f48cd80a633221a6c8cd126a0b4c36583bd18d50d261a4807306993326222858e998f32b43f94cc5830a2d2a606cc0d1199330e399837299831ed439c4cbf80be0ab265ec1b10d9532ee0d887eb19731b2c435c86b12a532de4c188d192c6234249cc963127132d60c282a916ee2d32659c09b0652035a62fc5d300be317c3fd4cb1922a249c46a4caf85a6254c4b988ce995b001c00486949957243c4b989529953151c23e84510b422ad42bb4ca7887a10dc25e4c0b98163242652c2590399328e04585a29937326c1554ca186ea0aa264fc5470aed32760b587f2993724344604c998ad203da64bc64d0f1620f264ac743104d324e19d88009923151c2bc4c8f92c21fea646c6d7155f1fac55787fa99171a543f94c898f2a1b225eacbd51045321e14282d490db21b44964c8588fa1b32641c7950d95320618f842298ff113c34e4c7d8e92208a63dc08b077e0b5263cc1b10d9931de2a5854d158d1d2e33d874b08a61a7263ac81b050a1faa42fc96d10bd2b4e569802a98e7022c16b4ac192fe2b02638c27d05a931be02d82aa9763017c5d84c6d80aa2ada635c78b107d21f643e801e98d3151c02f857898cf1bbc632c4510d39318e5c2869c95af111425e485d90ba2b5a630c47d0b41317e4b388710af1317602f82aa98b7114434e8b830aed2ea62b08ba898b307b40f885ff0bfa315e06e80e10996131c5634c5596ee1a7a1dac43309f611c21d9c3b500420eca172c16505ca0b12629c55b0c352e8e6288b890eee2e8a628c82b1052313e3208bd8989b01240514b8987562e22625c5050a021ae2624c32705d5311e58b84e2988b20f442083e5165d310e283846a988328b461fc5dd149d30f62838470985b30b461e89ad0dda28ba61ec6f90dd626da61dcc3b13761b7c4d64c3b8dce1b845194c3994721bcc53f4c2d985a29e261acc310ef61df461a4c3798621de43bb8c3595fa009c619c3ab105530c6413882907522bf2617c311002202da616ca330de626ea615c6d90db626b257ec63d15f930a6295851f0fb5309e3d2853d0fb530961f0884098470e9c1614c218fda163a595cb2b0ff52f0e08a850b1785307e138841a983b116c35e4c1b831e30660db81e4982f06e417748f3929e23ca60ac229004d) (q (ReplayFast.packedGroup 6 0x4fc0a18b3e87ef0fe401683f6971b022c2e585a4968309341054b298c8218fc0134ad3804600941d8493b858a0b04435c11700f11f2e1ef809705d91a8e282854086f319e462d434d85fe0b7e14283bf05a50ace3858c92846324bc5c6892f1a520acc3d382451a861c2c15983f113d624bc55c8a031a5224bc16f86a3077a2ae415982310f4e09141f183f1107a19346a183790f961f643b086790fea0a1443581b1069a28744ea8a6117b20bfc40e83af05a631444678a4312e61524456c9530fd521ae3b0874319562f64628811b1a2d0d3615983e3069a0bd417f8305100617844c7434d83620acc12287a7125e34a46a187cb0fb219e43a186d3077a1a8c16f87f50b2a0b4c1a688cf12fe25cc494895310d6344c5ec811b18a228fa435cb410d3a114451543798da61bf43e58a5f143627b450289b70fb22f6414282ff036220743b08d1501fe0b4c53b882b18a2233c46986810c4629044b9894f0a92236c48d893b0bfe31642fe86cb01be0d4428b84c706f22b4a159c92f15720ef416f8d29006619ac1f283f3027e20f4607878b1a620acc2b1848d0b7a17844358bc5115a1b4c37e8a1b13da29dc502899b136e0c5c14281b10d022ca2456c2df178a07043f887ed125e00cc3358c0f1a52200417a834717561dc43bc89ed145e29dc502899b136e083455582850362004434086e702ee0d340bc897f11592f163f6870b10020cec4e98aab0ee22db60c886ba90d70b7c435870b10020cec4e8486b925e00cc3358679027e34a41598563091a16f42f085c1107a1e2c59f83f307ca2ae41de8c2b10d627f450989e5132626bc18b8285121306c4594486b9a521a8c49780330cd620f4607886b121230ac0e086790fe215143f68d310f162db43e18829023619140128aab041a05dc0bc8d0f08a228c44fd89ad13c606c465c8c7496db30ac400834716da2eae41487dd075a09ca5b6c6790e8620943bb864502320b1c0bc8d0f0d3e11444948a3113f6278c4bf895118e92426311886b904e20ac3e1880117ee0d1a159c66b107a1e2c09f8b3f181e0fcc1f2892f15720ef43518d2918da16e42df85c10bc211d45f5848d087a1fcc13d8bc510520adc1598d4510021b4c385886b1436266c4db8317175521ae33c8909136626e44d786c910d62d02484cd0b1a562db4509890913c934ae50889e312130c5c4844b6d88a200445b64d0b9316263c17f8908978b1e2c3a187710f86200417a833b175619e46158cab121227944f1898b08a2004434e8bc5093932ae6158d36975727b45178a77136e1a0437389098362342c36446a3925e19842b08841107a303c3d38033027604fc30d86210b7e18ec6a542df925e34a415182df0cc21584420883d15721e9c01983f3027e31b216fc92f171a2eac351892f1a522ae46a682df0b8217642f0882b1052188c3b88a5f14ee2814520899b0a921a0413f805f121215e25d5c92f0ec21e7c414883f157234f2351c92f0d4617645d58d4c8d4724bc69486a30e8620a45d582de921324245a0892712b11a8e49786a31757348c566c7a715991a8e4978d291a9a0b7c65585c10bc220ac414870b0c46142c400854105ea0d041978caf0d4524be3348b028d4734ec33c82a30066047c3358841107a04fc3c58c6d0a8a1a8c49786d917551a8e69d89fd142628f451389e513260ddc40e86a30fd524be33c8d3b125e11445d5c9fb145628444c8854906ee017c5d58d2a925f1a74497894f120e15dc2be854900be265a657c2670f4e1f6a655cd4d0bb234a416f88290ee21d843a18c2b195e353c4208b03195600cc61583e507e634e2657c7a7195e20fa6a7c66b0cd200ca6a6cd2905be20a43b887610e861ffc369870b0f8620f441f86610cd219ac6288033195f0ef41f183f11a7632bc69ccd3914060ddc50c4caf940a286c1bb827f195d34a62ee8bbe85bf34f43d387a50f3e0b7c69486610ac218ec4208033027604fc31085bf1a9710e42724d2985be046c69e87a50f4e34a401280330cd6210409f8b3f0c8934a616f811b1a7a1e9c3d282a3076234a433580329a9306146a3c4511a1d351637e86c09a531e943d3884107ca00ca16fcd3d0f4a1e9c6558595104e08b43b887770f8620043ff82f50bc234a416f4d4187e62102694c6610ac2186c0868026995709fc13e8d2885bf1fd416f879f06ea32ac52f899b14ee017c3408b4117572eac1554d318f8a34c269ec83d107e19a43358d2f1a7a20043ff85e10bba350419783f5048a350e3ea87db0eee15026a0c2a31a7e0d1a69ec83f107a19a43358d2f0cc21b4c37e87090e161f2c69e8d3f87e200ca69ec3bd06ea0fd412287d90e8620943b08d1b1a6a32bc69dc27f04fa277a657cd3914ee29044f68a1b14be26dc0d8868116820bdc6574d399a6e349c18582f913c134de33c89ad136626e469989ae9a6b15642ec858c9a6711445a0869d163e255a3e5c7cb1a63150428188269a5f0f8c0194d2d8a061f62694cd291a4700cc55c8d229a53277c692c03307e6348e33588409957209c3e1880105ea1ffc3e387430cf20dd462086d908a232d434e8929125e25fc4a788c705560aa402f8179130e006c19781e3131606ac1a642df8f4a1e9c16f8a6b1956209c68d8d230f861ffc2ec8bd9074227fc13f8033023e178c51485e7132a1e7c529880105ea) (ReplayFast.packedGroup 6 0x222631b882b104e08b42ad8c5b11121d9c3bd8027021a045c30f85911cdb14a469048898c6e20ac413822d0ab6316c4448117004e2c5c30f8e6b8082377a444c22d0ab618dc2c685910bc61424236802708662222734c6831ccf1a145594e65918219e44434e638626393e13f8e4e8ae30ab43f285710d4139865ce89629cbf2ddc156454b8a96153442e4e5d8aae218a72dc5d90ffd39660c288cd9256230c35088cd0559395e04d85b88d0f1a1c72ac5551159394e0d781ad1565394635e86b904560682625cc4b0a81393e1be8e4d83020aa2724c7671c92392e59488269c931df434588290452087c35f873b0e7e11842958c469c8f1a2c3b3882710521ae42838e4582361912721ca3f0b8628b2720c6fd0d7538fe1a188089c7b0f3416a4e3b8aba11842214e398d0229da71bc80306560cc44c74e358bce38ce19888029c6303845634e2f8bce388a716ce1b0c8218fc55f8b89105138ae46089629c530be458e4e2791ae0b4a712c27f1159388e1a188029c4323a44308c590e45387e19888009c3b205c40e8a689c37209c41583ab157d386614c81be9c2f22b44c04e15962e110c2848507104d32563118c949c27218c47c4e118a9e168a707ce0f06320c3c4d24e0f93560c4c4e3496386ee258a706c817102a2802705ca7514ba19445274e09850a0b4a0fcc1f90e79381e2c784310b753816291852d09811e0610387809c071e343914e0180ea0e941614dff8116169a6fecdfd134e0c744c54dfd86120c1c4c34dfb93de1d244f64df9826e05426fbc775004e37d623486be9be7093412881769be335ec39c4def806214a46f6c74112ae08226f5c811101a281a6f4c52d0a52110a6f3c5cb194513a629484e89bcb203c4068a6099071a0464143c387860f344f04ddd9bba378e543874914fd37863c687209bbf04f407b4ddd950e376453f4ddb8cf21d2434e4dd98cf61a726dbcdb715021d2453c4cd794fe270466b89f69baf14c43398dd5805a1ed26e9c02d0ce93746349867185261fca336c671005e19b26e7c8111016283a6e6c55d0d221fca6e5c141014937265388a2d0baa26626e3c463097536c66d88a709b8b05040554dc38f1a29b26e0c6ed0dee29ea6dfc2930fe605ac1604dbd85860b2414981a29b7736e44d38301130d36e618b82ff131536de3a3875114ed36d64f68973138536ce4cb808b13d136c652785cd133136be005817309c61d026d6cda91b5719242c54da98b1e04642c54da7852a157c3f94da5813e0bb2693c80f10222802654c43308ba25fa4b6c007052a25b25ddc02301ed167645686cd0b3a0b5a4bfc73912ae1e224aac16712a925ce0c28b5692db01b44b5c2c5058608a40d1496384fe0c2c4aec1850551256e270844292b31c0c40249578e7208843a04955843a06824a4c1831695249e36d8d269237170c65448e787aa2eea00fc8e7003d001647380049157239c45548679292219a432c94910c922fe4a488be90f7252443d486392ba218a454c95d115122564ae8894916f25b445b489992d62262453c963114d22b64b988ac923325cc48d48db92e6236a443c97f110d23a64bf891882c723a40b148df91d2237a450c8e91141247e493891e922b249c48a47eb92b61faa4a8c9590fd5229e4aa87ea910f25443f5488392ae1faa0b1c8a702c5007e443801e9103220400f48679106007a002c86700092196432800490c7218c0024b198d262c6262cc81b18b134ce33d8d3287a71e3c1e94cb58de632d268ec6791a390de636c8378995701346554c5f862a317a172c29905c9355e1a28d5696fb1c145be4d5b868a356a3e5c3290f952ee61488bb8998b1b6c6624941901a2502403c703100d368e19b8bf49a970ccc6a54d2189f634826d0c7051009367e0c78199041536762e68ca29b3700941dd4d99802e035a6cbc4df0c31365626f873e9b2714e425d4d91872e2d865e1842292a725cc4a98b609a6f0d0469b4d8f8ec220a26c6c14f0845362e29885230fb536263ea85250fb9361e26f8532929f0bec5914947929e251a6c2c01701b123164b188c4928725cc4a14d83821210726c0c10f06d935fe09e836c9afb153c51d4bc390522f0c4154d7b8ec61d94013457f83fe0daa015c57f005535e6110820a998f11f46634ccd88fa333211fc23f047a0b4a1c6c05b071a0aaa6a6cd4d0d81249608282aa910b007c49288849aef153c2d04d75826e10826b9c27d01160bec16b8cb10b4d35c64b8890e9adf106c20e82270a1635b608a80269ad719e4520485f90be00125f7cbef06d535a61ca814f0839359e02982aa9acb0e5c4144d638e1e20026abc70f1aad358600b80d09abf05bc0b6836a9abb1fbc345868f04160daa6adc0170bd2035a6acc08b1325355e2f488049aab08741b5488f83661a1436543d38f221e4c015888f07a5354e103836a9aa3121c2dd4d4d82f20aa26a5c19d17e9350e24385b69a7b15843f94d39826204240a84cc7998e1b2269bc70b100134c638288009a5721245244d178e1e201e2ee88069a2b19a44204d1389ba110a685c54f1479331e3f285a49973119435c4be781020bc23c0c37306d60434577459f8b3e0b5a3bac77517cd1dfe3bf80250f0132ae0278cc698eb0a141e6835298db008c010878298b7156c31b882b18a62f1630c822d021a2eae58b802687f3)))) (q (q (ReplayFast.packedGroup 6 0x1b2a7e7c18302fa2b1a058c08b01613f367d882ec970b017c5c24fcb8e1620227e4c13901492e163798451170a3bfa764c6db08fa11447644fbf80223efa7e3c37704fe249a7e2c0a105e53e8e0df82511f453f062a78fc09dff061477f87e716993f0e0408c109f8319442d14fbf88f212727dec7a910793eee2a388ac9f73186429887389f6f1ea47dac66510893ece194809b176d3ec612781be9f5f09440df4fad87c220fa75ec68b1d791536144854d1159144e28985369f57111c5634c6788a2319c3f2857a9f5320344a94fa78b8e328a726c5490c4e15e21c2c3851c9937160558dc5027e21027d2c20506e5389e3f581b11c4d3e8e124873a9f4308143a04eab84a60ff273bc20507da0dca0c0c1811d550e1e1c38e769f3f0ef44204f9d826602aa7cdc68112a131a638583469657017c2e38b2b18d13e6640187ff0e0a0d1a79fc1b11e7d35ce0d8847d1ae53e5e38488089dff06143798efe9f2b00e4071408787a2021c16a469b92a21fac4568871119625842bd82ad0d361fea471c55b0b210e3e1c7886711c513de27b86a4885f020c2174f93918625ca7c8c42909993e3e46b82d69e4315247904cef8cce2102376c6ed19dd3c8602f8f209f1b0f944204f858dc23e127c5c88712bd3e261cb836a9f0f0e441b54f858f1a1a0465d4f83848e09d27c0c5c5192113ce27884f3193d3dfe2ef85b898bf152462f4f7d867e37e27bdc35d04113de60dd83dd05e13dde1e382d28d332dec45686990aed33860a1813d06dd095e33c81b11c12233c469892b10de23cc590869d039a1284365874304ae14d46704f758cfa19fc42e4eff88a22d3415687e51dfd3dce2f08f71868a200a66ec1b119b93dbe23e8cce9937151c2e3805f1936328a676c5c719d93db606c80d50266054a76cc4bf1db2130a7b5c24d06dd3da61ed88409ca71b340448e529ecf04ec3104f658e1e20127b1c45308962b1a7b0c5290c3d3d7e09b815299d3061c6744f5d8ed61da40134f5b83621a0c16b808d10c53d6603982c29eaf16947aaccf50d992fc65f8849e880b06c4045847d0dce00445c68913122e21bc45088d7039a02d420282d891df11f42e58011171a23bc24f4f53887614842494f5188fe12045594f4f875a0ebc0134b4f9052209c1d683af169d3d3641488270d76046c60a4f49873e0e847a44f4b91ae1faa7a4cb29004e14244134f47911218dc4158827073e0e847a2c509004d3bd62a385c71de93d0e2a385c700be2cac2bd4f418862124a79fc9370d953cf608783709e77171c6344b0d961a233a79cc36d043e0dca1e9c27d0daa19e46628927036224a41c48b5115861b2c16b82d302560f4a6bcccd506e2092c6bc4efd833a1aea677c67b1dfa33ba79bc7e705513cd619283231b613cce1f5836a9e63056440e8a029e5f11442a48f2d9dfa1a72795c8111e5305645014ac582fe2b12793c67f050222b2792c32505d504be43f812e9e472b0c44382d505a61a0c0418087156d3c861c086271e3f0aac5c0cb810af13c7619a8bf49e3704e4051412f8a3204bc558423b85aa08ec16b44778aa211dc2d2405580aa0a0c1554bb38b1a163c08d8bb2968738045a14f19802e12fa56ec68115b937b63f78dec9e2f05e45ab4f158b7614b45f54f138a9217fa27ac69f09ea1a82788c26f0fb13c3e2e28e7a9e1b1ba44db4f0b90e2254262ec30d18b93c262a389ae9e0f08b41d84f05894610c42364f038dda33ba780c3751a213bce49c89110b963bca677c18519dd3bfe5c0857a9dfb2c7c4414ba58ef62e9243bc44d093508ce43b8012839f073c0e5823304b93bee1ba841c9df32e2441546258c4a15da77bc96314bd3bd602f857a9de711f4778c6c90fca1682762c2991d893bbe23386b89ddb06c470441ad8d0a06b43654eeb88663ba627d846c812315642eb858a806f00dc0484ee78bb6163211ac23503993b962f489589dc71aec35f870308d53b861888c5c9dbf119c2c748ef921a23ba76ec5470b413b6e476848299a3026c2f08cd09db314842a14ed79bbe187a763cec70c313b563af86b89da71afc768c9550e7d3b3e2b4829b0fe53b3614c8ecb8d261fca764c01109393b1e09e861e9d8b06f41754ec38216010403b4ec1821616421bfc27f06fd24963b3882c86ff0dfc4924ebf8872149c2464ebd8ece1afa637c27f06fe31ba4a4c75d129138f61428e3c9d7713e42a04eb9822a036228bc09b05d910be28b842f1565048e095812301693ade33c86db0d413ad637e88d89d6717642f389949d63119c3604eaf88ce162a756cd111c9e3aae0bd8ac68077154c01d85a29d5311842c54ea78ac2178472b4ea58a9a01642bc4ea39642220a750c67919693a7e4018e9d8e0617aa74dc51b0b41316e31b88271056156c62d8bc49d33017405b4e97905620a43be8afc9d2b1e545364e938d161aea748c16d04113a3e73f8abf18613a062f48e809d1b151c52d4e8b944a0efc4fb4e8996563242743c88712521a7a11ec5e11c6508de11b823d039110b621688ac9d0b19ec5294e8386860cac4c54e818e061ffa73fc63d186530161a18c049cfb1bf44004e7b8a8e168a73cc27f06fe39de03082aa9ceb04dc20f4e7380220732738c68b0ed61afa737c011094139ae0c286a498b70eac5c48b170a12187c7358590978b20ac4138bc50c35) (q (ReplayFast.packedGroup 6 0x72415482ad0a3604ac10b8403020600ac470513f90a2288a89ec6350c3d44ee89d8a93101e29a289dc80b102a299a898c1592262280a89cc73f0e72093410451358e7244d439e51378f3e37c439e883f226b1a4c899c24b041144c640e900514ba44be31d863d1e9e2bca802d005104d3fee7fd8a8ea25b1dc465c8f4ca257119c75786b90d7a36a4285822b004d44a61a08802a24f06c437386cc9f970d047e54cf588fa172c7b785a799ea169a892c5270872138a891c00b09ba082a890c09f05e5447e00480a4a1cb04e4872511d81da0dc288dc4890b6d36963868da49f2b0fcc69f4189836206cc0c441298c0617f40948f94a233098c3ec51178cf62aba88ac3e51a5d14d63a185350fa507760ee8018a227147c75d5111879a0a1416d510f9092275a886c74306f1442e2ee8ebea1f7114487d5109915a260441c51078f2a3472882c79513a9440e19582ea904311442e185470cf23184410890ea20311442e185470cf211f436c8821121e24dc63088330d9120864958b7b0d3a20842bb50ff88a243f623e90fb8db2347287cc5470b860de287bc9c5050a270a87ac4fd09c943ce5048a0513520f4c4ef50f1940a06144d44db59b6a269a877c2f70616269a876c13f07e943ae3108619021e03da874d0b70b71439e010864aa1cb011c07b50b7908242dc41e50e38db21b5451950df8cf2437a870c6791a113fc67f889d6a1bf1b2486ec6db0daa26ea86dca3f0c4e297286cc09500fa036286bc3b50c42186486ac10f0a0e192a869c44b19cd434640c90cf9d46333a866c1bb05d5432e08b83baa1930cbc1b9816d037d431e0a08adea18b0fc486050c38cd23ef2860c7ab107d42fe12987b0a17b26fc51b8d5713412c365868b22a177124c85cc4bf0982140423850b7827e2cba85ac30b124d411e00b81e89b4b005c0f344058b96101264dc27d193533a63a68ce88f5f0a6c6d247ad8216009a323c7ad00621eba321c6430046191a77fc6f31dfd101617f840499f31b8c67c502f8f1a411a764c5c71d913c8613f8f2099370bec64d4ca9886e32a26d7c7ef1b5d381e2ae8e069f8f0c2c7e3438586160e12343c8190d0d37be2988dee99131a0464449498db625227b7c6df1edd319633d8c6498eb205c63a501b8d26406a7bcc3271ef13cce14b8f329c771a3471d4e9184923a42356c6ad205d3dee0b98f7a9fbb059c7ee4f1b808e3c6a859c4bf0a42130a7e4c0471f9142c625e800b09252286450890aa15f0cc477250ad872e20aa855c31f07c20baa854c3cd1c11429e04f8fcca14b0c9440050a3800e065c49d4ccb85ee332a850c29d0fe5427e2ac87f2a13b0a5c1f582eaa1370a3c04d832305dd42660038076916700444598cbea08b0a3c49d9045000e3f3284bc56b0fe5425602f82fb0555424e37e8b62a11f1c14847509180e60ce4162508f8bce42361a28804a1173e3c49f50898dfa1ffa843c5e90e29421617c81851cd62ddc688508382ce068a840c39d105941fe2f2858ca0fb014c164507b840e1cea5bac56116e941e60dc82ea990f0efc6435077867217940398d8487a71d441e950758e161ffa839c79f20e30f6c41f506f800e059449d506d84fa0b5a624c3e1189141ae2c9858d0aba11b2834c2d71782072a4a7c27d129d419e7178bc700ed41960048076a0c72dc460280a2a0c319e4365505f835205da82ec28f1e49416e4c189111cf541663b088269de73bcc4c150578a9e19446304ca988c232a2317c62f089a15da82ac331100938661768e1905e1414e0b68372a0a3159c3f94e9b8112196c2d1451d8a3a3a6a42dc56910b5413e0cb82c6a09b01e4163504b89c21862824c4350fe5411e36f868120254116162803f1275410e21e8492a08303d41b8503f8e921a7a81ec0cd00fd40ee3f7832705d933e62e48cf8a073151c67c5037886e11c2632c6eb18c940d607a861ea06710dc236503185f2249a817c4371fc940b61428ea2a05722b44678b22a053012c02487f2a04f036406b803f01554096039858c9e8313047a084c2a04709c43ea4c558de6061462a8962a0431c2c5c8501f873a0a441b54ee9955a3ba27e6cfcd05dd40760048078a037081c39f4e53858a0b0408b8e52a0330a44160901787320e6c0134ef185261a3c16282c10d761af408b85091ca708b4013455196a2243477885a10b4e1e6c3f285510aa6394a778cb51121a3bc280ac5eb003212f2809c5cb19f113a622084e898cb1d14632500f8ab2403a808c68f0d7d403e2ec858aa01b142c08d80269cbb155472e500b873e20a2804c82b104e0e845ec50078a92173c5575005957e0ebc4154c7f8eb631fa801d001083a052c013500184de106a7ffc66b1f19388640c8e209ffb09c43ee4ffb9ff2288c4278a929ff3211c42a8a2498cf173c6334f618ab63d846294ff78096372a7fac7f105d60bbc09f80a49ea7130c7a984be80f7011403d4ff3822e01da7f8c78d13a93bb677689fe9fdf12c46214fed903a22b27f5c45118c53fa6162804512753f9e08d810f06dd0f4e17c83d29fcb14242364fe389fe13927f0c4fb09c53dee10f8f7a9fbf043407b420f841e08ba7eec21d04113f6e28588289fb30e9c08a882a9faf044420f4fd5822a05427e9c10f01f13f4616182c70676068a562c45308962b1228cc5a50a32168a11bc1af046e) (ReplayFast.packedGroup 6 0x1c247b0835b105a0d3c1de86d3245e0f546d1923d101a29d491c9241930648fe74a8838a47324b449c9215191148be3858031247d485671c9214991329dc5288a2f08fa322290ac6a11bb627540c289b8869333e47b0835b105a48841a4924c9017202c4098a84a2e3103c3ec5019908e29ca7fdc3351eb10d267b080ed0ab600bc0058665241e1344293846d096212d438685b707d6009c1ed81530b1a0d248138ec30326406267cd221001633e438486fd08dd33e6910800b24721a3c37f846b09f6406c90a8ffb0c9a197c413829d0fe6151453a9241151e28dc52c8cf915093fee9109239242a002c37f846b09f61c0435a868f053a00c48b8861d06ce05dc0e083d51ff33fe47fd52158dfe19943d2922f242948e6910829d0062002c2228471076a11bc01180250a021c3492387ed241e493c2988615247206a40b38371072248fa91cc531053a0d3c0188007249220b491c923f07aa4912924c29d06b249240bb524f801648841da920f22e24932907c6650f4a483a923c61f0c320d6c3328531248d493653a924ba48229ca924c1c107aa48fa923c29d069e00c4003882d247e0f549228c9d2471491691e924394ea49064238a70a47f09cc3ec5239806200bc16082c700f23c7419183fca20f29cc9198db7151a2a0453c8a552472441a91eca7d137e27d44ed821784fa085a91dc6cf146211f4529523988fa28ca91bc1c102ed4886910923515d938e633c8e38a46b29bc919c84914e948c6546884b143d2036405880d150d48be35a868f053a00c400585611a0e186430d84d106ce11ac0bb8707038148b64169210a457209c908522985820b1c19c8078a44f2a2c549884d151d48965258a45109a291a911caf50c314886332917107b6487e539921d94de486e42b8a18a433293c51f85c7133145c690b84d122e1485e30e835b10594856005846b09f61404909c48f0a65484651a8a72a41f18642ad847108de140425185329e4712b4280846a9cd345ec75743cf9e46221c1e78e689be3009c26c8df0a23b0a4439d87631af6405c88e520d827e04e41b9520b8272011c05552098cf63cb224dc47d0a8e126c47a8950a40f008c01283b8a40b061418581caa4071bfc777504b8ace412a900c3c907962ac28ffc19d06660b228fec1af0f321b2a867c681219d47ee13291f987ba10828fbcafd075218f447383d501e647d620d841f065205428f9c55b1ec2348430f51f18c6e156c74b88270ece2e9408681171ec2187c6908590a3df1f643e9824104361c041394ff99ff228844258a90a3db327c2bb8549149947ae22b84bd09f2110a8cfc027168a467a8f4c02d005e1ec28f3c507168947961468886a3c70a4c8f0c2950019477e3f782c4a3bb064459d51db83320b22718c07322c5037606e8e30880704f414b83730806087c10551d9936a1bdc53751d7904e20ac1d58ba4a3ab026c19482f0a3a71e9c41f511b8bae446a8e8c1510841473e00d81dea39b0fcc01951cb8b1e36a403b51c983760bc28e3c26503bd46b6019848b235902761f9809d05e53f161f98fc4a38b0cb400e80d2a38702841ef82f2a383214c54651bf848a1f6274cc5310286183a0a4c1491d3146f61ef83dd006546ee3ed87d3044e09ca8dcc4e12271144e1d281508943127428984a084ef079c0f2822304ed46de1478321219946d649d80790042068a8d9c22304e946c60cb82c4a35f067c72986bea35b353c2b185bea3570fac42251a98dae0bf43fd51a78a8e34628d2c24304e9468e28591a3083e106c08a8343004e088469c836ea347142c1138027021e3f9c1b68241053a09d43b0820a9adb0d0420d841d04d635b243bc73d0e7205d410444f389e621da67cc7950d0233e28d0cacd107e1e94019519d904a46728cfc06f05854676161806f17b1466e31386029e8b34d480781171e892ba62ad8c530c3203b4574519991a2229c3418ce69d231fb43a089571d21421e60990871811465e198832f003146562ec8b7e8aff0e7c2bf5193a322263c181898aa3230c6c18489e0a31f206c40c8a0097ef31445fb918aa31b178c5df518b9052209c8c4c63f1e9d461e0c886bca30b063c160518390562fdc41351819cca258a776c9e71dda26c28bfc1970d7d45f61018032a2f7156452751798cde21128bbc7f103260eb4163517583721c626fad175075a0ebc6fa51758fe20b1c8ba8581174a20b28bac7f100ea0b1a8b9c3950726009a8b8cafb105945be415882707422e926fac7ed004e2e946fa4dd5805e37528b6d00918a20e7c594507f80ce41fa8b5c6d70dca26da7e9c37106d604ec7e951698cf21b5c34e51678ec21cf28b2c6390c6a009a8b1c5590bb6163a8b0c7f10aba157c162915f831e00328aec073022604547ac87f10b1933962e48ce4a07f19ec81f515b8452069a8acc30d00a9455e7a7882904560b1a8aac6670065454e41f8adf05e545463f685090a16164277ec19d1dfa1af42848e52a29f2d4456191270fce0b5a8a6c1b113d5452e6678b2705a94526116822b0591451e03783351b79451655f873aa28716dc2df85df0145450629585610c422dd430c8d7f821e439251aca7110a629ba470c85310aa287a28dc03f0145100e0a18d7e846f28d475b421785f206c436d8679030a1a84494893316a22b0c43988cb20c21b3416982d7046e))) (q (ReplayFast.packedGroup 6 0x29644d08a370f2a3bcc41c4b25a42a2744494893316a2232c5928a7f141e268c4e0831112e54a2e2ec924ca5132dc492652878cbe00ca942c55b249a1c247758618a5072eec9358ff107f63fc49169281848a094c018906aa4fb1e54542506ba4f61f627f8cbbb069247cc09d8ff10c9a199441d866124f600cc09d9223048a0fc41f187d924fa116422e871120d6179c938d21d24e149fe51789ed14ee294467a899aa4fb32ac006527b895e14042a04ff1977647cc09d92230ab6186427d84331fe12eee4138bba9b6f06941174bbb9b6e0d2493d922d06922eec6db927d069e0ed46449217088a1b4c384870b08de11cc2b38033004a186432f8531034619343ec827307aa368c91e8821904228fa93ed24d24f70ed46449272a4f306c456e4db797760ed41a4825307da0914572861f06b620bc6db4aa5954a27cc17b8a20954b2a6c5524db7a42e1f649164bbb869236dc4138bbaa4ef30c41fd5275851e308a5ddc3b5191249d493b8bbb1bba493293bc3b515cd49d61da9273806649be3328ae50c3149b623e91a6904328b45358821149d36de4138db6a44b489440b8813140d4896507881b150d36de1da834915ca187c30c92251b6e48b292fc5470dd9488e02092229b6f496c0168bbb096a12c457283bd0da60fc41f18661242229cc01684451b6e497c65592271c72482c65588030fe603dc91182f504f60424069926ca4bf495492f8857142549b63f58f2d11ae27b45288b231335497e92a854710ae285292dcdeb141a206c5425251850a48c62a38f84a44f10dc00651c18ad20032548d22723822a444248a88a44b094c12292170fb12eee237847300122eea90bc4af0a0211ca406c023004a0eda268c4a3086211ba1a4c349101a49ac01984d1242e497c91252178d1e1ad490b522589a20d24406926b00660fb48f9835b105a0f5c12282530016494492d913fa44a44fc5495225a46248926f1ca7f13ba27dc4e08a251bc609f417c8389124d496e38487d90a0211b2928c4d1101a47cc1ad882d069249ac01983ed07ae3fe2268c349101a49ac01982450496094c5e4855b24b61a3c35a846708d21cec0bb92511a420a4c14c91f30c321704268810d02121934416926d0dfa1c142f387fd0bb2108c93889d1243649ba938ca37150a296454589a119ea27d2937c9bb146627c44cf8d7314a949b69368032a383211c8e04cf5811633d2936c24504a61504933526b828604ec62952518ab6001c92891f2a4d336dc9348a7ca4b7496c92fc69324c5496e016880d0ab6002c00391f301ee488c0118ff1a4ba11b2406c34900163fc4406868f0d6a2ae490b803301e6050c30e8d2109b2081c235873b0dfe1ed290bc29d049e08040bb505f87de00ca406cff1053a0d2400584450da611c41da846f004a406c90b814300662f2410083d707da0f9c92d870f0e122034840925f20bd20364069231227f44fc5455231909248c2934ca850e8a2a2a92dc14300660fb41eb8ff90cea158492d525f8fda496e416835b0c3d485e90b861d01e600cc1eb83ed1ff23776384922c901b27045498a87151a27dc6ee81b112522d4456e480b901a202a7f8c00b000e3fc43f686a908e20ed40118ed70c313fc61a4925f1fe21c0c92d526384a6092c39d4ff18692497c25784b10016111423883b51912008c2688025000e00cc07b82530c3a1ce4931861f0ac23fc438781a9178e2e7c1fb5225944a215c5464ff1904e38e4122825302f20ef436992251ff21f641ee8ff0a44b373c405c80b15253fc63899225031e3fc453e8a7f108e29ea7f8c64d0d4224a44be926910723fc469d888724aa151c4268a56a4d32a4c8e08a90a4cf1f649085263800e03dc019824504a63e541f1861f0fb215144139262a4cb1c3c90852639c721b4c90e8a0d14fa2a2c542881b0e8a4986796828513d5497e005846f08d61a3c35a802309f613462688c89828604ec30e44d1800e00cc5e480f70496187c3f8817686930d242688c89096200bc2ad80071ec249462c69223821603da644c02f069200c491183fb09a23224234925124bd0836010820ca4bf48b4920c6fd24993226017834909a2002c003846d004603dc7b04b25a4822c946444c8594b6321451c5215a42a29aa911c4d10ab61994911525d89621632842c27f17e533e63a48c9d87024212268c00b19f21a3c35a8c9d09a23b8c235925b8dfe48aa92cc0d501ae044403e52578d021b2a92aca450a8e2952929d14d136949162b085b6993b33e49228c9d104e491e37e922da46a29ca64ec34919f200bc018924507fe0fec35a868f193a48b42988739248e11949089251971220b2927cb45063e0b02924c9ff0a8e27f2923c299001611ac8ba9246a45b00bc003861d01ee0434916524782ee00941064c9d805e0d240188c9d248b33e435a868f069200bc0058007244203dc011810d105a3b8c235922f8dfe484267cc349006200bc005800708e20ed42378023096203dc91083ff07f62dc41a4800b19f248aa910c6650c3933e61da8031005e483c64ec3fb186e49321a4c29d19f2156c59a8cf90ab6488414e800b088a0d24384846d004a13ec280920f193a48ba920d2411c7224b449c86a1191148e651c89c1150e2a4c53f8a5b13ee268c23e8ddb0362022c182914f125148be2ad86190cbe14c4326901b0e16) (q (ReplayFast.packedGroup 6 0xb9c2ad86a924ee1fcc67f862115ea3482545ca85146e29647b78a8aa593094c41e510785ce1ad435483490da6310c7f784a30e0e1bfc883524f851e493a883c5071dc6188c9229107250730d4932ca97088a2d3c51f8a71149e383c930c903193d441e2838ee3242123861428f8489a313445478a8910ae2882268c8e11446216454544b586464a2a173c34905ce12d40a18609220e13449588aac89a30b9c1a484b50c12441c0a184d122ca18dc283846d095e4984916814316154986384924d028620ec3328f111f2a0fd2268c507187a40dc0059264896b0d2426892610c6e12d4941922c9b2b07f401986931b294a0e31b870924992eee1479282896b0d2417384d124c211642c484b509622eec96492b787ca0f8c95b52c98ab64af4963870f107a094c1fa90ed100604d409d80d3068e18846e887311b4e0032963c63724214b161c0837b138d4b0e028800ca57b0fcc1f892b795c220f2930c3b5187a00242b392949777303c17344d18a0e4adc23942e7869213442c18bbb2586050c95e926106922eec268863705ce48b2946cb4505850b9e961865f02860d242838f0509a2156c2c192bd0b7600cc129927b177645943848f1120664a3417383f6a37f094c8df52c397760d242688637257a37741a4850709a24ade2ad8eeb256e11b2960ca73257f212c50c52bd97760d2426892bb8c6e493295bc00925294ace01883fe97770d2426886371776050c41d866524f600cc12283e30fb2487a956c7f3255a369c02492a6a55b00340558293254f034c1a3507f88664a525ddc4d10ab649dc1a4863920fe4a9c41e852b17754aae14c829b00194a9e93b8032a52b184c3105277805e04ec6908620a0ff0d2426886390ab600c40168d211777188465580f689a30d2428383b509a230f481b84730012159c2588613177641fc31052618cea00c41fd8b7107fd41fe83f81430ace49dc0a180310cea489c61883f6a44f34f417385baa0ff159c00580090cca3e54825c8291dd33d3c6784d97850a3cb25ddc4450692141c1da9217187a11cc5dd8ddd249a2eee92d80090c26159c3698621028620ec330866500663e5412283e31c721f64934921d141a29f45248a590a8e4982309c10f027603da1a4c3491776365c83f86a924c63ba4309846124d64ae4953800c9dd324941cf83a106b2009c27d873e8c2741fc3098ee90e064932774d04b1b2e2eec83f86a924c6184c94e92ad0a623ba4926504b8c262eec83f86a90d6a365c825929509b24a7477192268c2741fc3548d9717764adc41d92ad0e76184c1b18bfca54b405c163507fa56649ac6cb92b720fe4a9c5dd8349254a3bac74c92aca0ff4adc959926b0ab6365c5dd83490062094c1f683e725564ab477584b1094641fc2c6851b16ba19d295cc85b00194ade1a48bbb1b2e4ad642d904b00194ace6cb8bbb06920ed46449035252a4aac95692b18a6200ca957c7090f694ab639c873d0fda0d9c30f52ab84a62ab400652958c3218743f683670e7d3ba637e87b49b2f2eec77486a924c60d246cb9267828649966f780329b2f2eec77486a924c60d24825925d001a15a46cb8032a4bb04ec00685690c353ba6932834917764a54935855b2532499c00480331ec214c4911925d1dd1499e1a48bbb252a49ac2ad9267254b116400652679dd6187c07b8023004240cc89c4ee99dd2499c23652998ab6186430d8eeb24464972932c34917764a54935855b0062094c8838aad1dd2136400684b1094612bc2c69223007e314c5ae867500da0914125825307c6209c3ec929924ca069294ac3b51912441c0198ae50c3237bc298903724cf009489a510784a607e489a4bbb904e2eec88386a924ce156c8f9927386ca1fca933c34917761ad48839267252a4a9437e8703253a49cc91652a58692441c952924ca553216c7f88618a4cf00c4125824515ca348481a861f001a0d6c076845f24cd4a9e0198529206b15a481a52a587da2c3c1f6929510b63fc49395107904e441a5a1c28f063e2d0c1605251a4a22732951ca072492277c4d48f85141149464eb89c5138627544e5925113494a862df85b70bc23c6a94fc2c92446187a913c6ff1521441e8838bbb248e489a94ec4fb086611aa913d24d220f489c5dd834907c61aa45729106a53729bc53689eb24f226d2883d2951616441a913c827244d4a66036806b0766499e1178026a44f489c5dd92670dfa44fa94bc74714a5499e7fc9227a52a2eec35a86a90692489c32686650cc2209c69092670dfa1c0c57287f30c3e01349118ddf021a3e5415082c924e30cf49385267a44e2eec354883b252a199493d8d21104e0d2457287f30c3e01349338d3f0541499e3548cfd07ea09149335295805e3484644529384fe0ddc1a9529180620fd2913cbbb0d520d2457291078fe6186c30c804d1fe13bce22286d30cea0034298852308b211740138f11220d2eee5dd8ef3069247cc07a8365244d4a3e3ca8838a51b156c3f952278ab6489c3f94ff188660032779c8271fe23bcc916528b851e0b12944d0f1138932de54289f513b629644d08795129e32dc41c528588fa3472941c31f12d53bce7f88bbb24d63bcc94083fe9de74a0c7f8925b177649ac1de84450da64a1432692890962161c94586750a62148c8b8924d0e16179c3ec826f081636f45928a851526) (ReplayFast.packedGroup 6 0x26620fac35506a608e40fa52f590224bd298bd3172647199c13c8840a6431e7c4214d83821a360a98fc7f3107e33fc3e4810d0212107a98ec47d224d4c6e63089e2a62f09e4420931724214c663f881bd05e54c5e33282dca62b0a1468c531395ba29b2988c7f11be62b927ebc1171fad4c3e0a780d2a61b4a7497fd30900653ed669092ff1f694ac677992b0a6170ccc16253098e72093439f418d831a077a983c0f100194c1642292ff0c314ac69589210a6070664160530184ca106a973c84914dd0d261a491f325ce163297fc52b1a414bf61a491f30b1a199c91152fb93f20f1c4ef52f98f3e493297bc41f08360cd47ea52f587020d52979c5bb25e300fc006517d8d2645f439d52ef8d2607f439f4acf8b761fcc04f8acea5db1864973861ea1ef34ec87b52eb85d600340de8032a5d30f344f252b19de64ac2973c13d24452a6e54d8aa513854b7e50683cd13e94b6e96d83cd25bd3e7606c896d1f3a0352958d2b124994b7e96f8a04a5b74b6c4f652df9bb6281a96dc9ef1bf6376296bceeb08da141c30c52b184f24a1e4209273a3a62c3a779c8271b0f18dc61e4b0b8f4e2bd613487d88693186494c802f1a410b768e9803284f30d2428382dd15ea09e42b38433086e4ac493b8b0b0d6a118437e8d071b0e49cc0108ef307fa359432552818f1e1e545404ef387ae4b9c1cf913e96170b7413c92b10ace49dc21b843306924a1c31b8b0b1b0e48b2585c2dd15ea09e42b3843706924a1c68391650b124ac493b84310866002c3858b0b25020ff41c98ef325aa0694956c33705853bce1a4928722ca0b7457a82790ace10dc68392b124ee10cc2188b0b25020ff41ab86370c72002c0048ef325bd2c2e1f692d7161620f42928032a50f0b7413c92b10ace49dc21b843315ea0d2428384730e12361c93980212016192a939cafd2459361e2b38b0b24e509e657a82dd0692141c93392871b0e1aa435a87051dc6156c8b282792559361e94383490a0e2bd493382dd1e0a11c42368637095e48b41f683ef1b0e00ca943c3490a0e2bd493382dd25b61aa435a87051dc6156c31b916504f248b21abd287232909e61f683db04f20d5c3f952db8692141c57a926705ba0d3c222847108da156c2c4863722ca1c3c96d922d07d60f6c90e923ca5b70a44952819319154b5614892daa4cf1bf4384846c95eb0b741a492d515ea499c90852e78496091411752df8ace18841b3835b045e1f4496f5267a5aa0d2428382dd24ce10cc2188567256249dc230924d0ace0fb496b80330a464b96310810f0c954ac621b84330ace1cfc9318aad06ce18840a192b0a5ab0d2416e92e125a94b76618907ea5ab0b7496a8a9107b61342585c3ed161549ce9398620a5ab0d2496e82dd0c6e4b5492652e383fe1cfa96ed2dd05ba0d24970d00b15f94b7e11791bf0f9214cc01952dd85ba499c2198431242e493496bc3ed07de00cc33287a50a65499e1a492670c6e4b5c9265277828649da742ce8514a14b6e14e81a4a5b31fbc34992c2a5af0d24933863705ba4b561ed92d3a5a629ca6c3c6650f52361a969ca71259b215450c52458cc24912952c29125494ab693181ff0e761cfc26f87b4a50727bc3a389f0a4cf0d2461e8c430dfe499c16e435786c60d5c1175267987a484457acafd0c1b0e7c74b42e78cc22bd216ec3490a0e0b9c35486b505ba498c306926725061bf49668ee2a4cf002c9338d2ea52b182439c85310f693fbe2c18feea507183417383492576310c37f91e1a49a41ae61a907e8c1b0b7417386a924c61ad41a48507244e34bc30687050e063b8c00e855b0c7216242c187f32556478494183e520d54a0e1fa90ed026a034c7cc52278c1220ec39c4d9585820b2414a80788c1b0d2416e8d2f05ce1834233863722ca36543809210a0d733fc9414d9585ba0b9c35487190f3e1ce439d84df043641aa697c5671a5d18366ca82dd05ce1aa41a486230da6310c38386ff252a183439c87a9222a489a94ad2630a0e188c91383e5186a192c08792838c4249c626f8032a44f499490851e18fe637448f04d9585ba0b9c3549263069215843f98d2f15ea160c8b285b9027e01246ca800c9a5f0024270929495eb310c7f784a324890b761738af505ba34bc91381430cea00c41fd8c35248d489e37e81430cbe00cc92392d307ba41fe53a8a6f10a22862697c2dd05ce2bd40a18d2f249a19d40188c3507f534be16e82e715ea050c32f803324f634bc96983dd237e29d4538884f109a287a697d24d05bb0b9c16e846108b6002c0048af502860d24303864d0d6a1aa428386610cca1fcc7ca803324f60a841f191bf169e192c08c811b059249c490842dd86920b9c83f863705ba491c16e8349257641fa16ec34920fe18dc2c185890c720b9c2338af50286181c35486610cca49ec91387051006007469787f305ba050c7af92aca44f48440a191bf006541fe57a83490c0e0b9c35a86a90a0e188c3698c431fde3b8c25187070dfe41fc54892d3244e4a0a969cc3507ed41fe31186612506484257ac34915ea00242b3907ea5a30b1c160832300f14b3e03c8335058149065238a0b1506295c4ec8547193e1a0413f8f0aa20f046408d82c695eb0d248838af524824b3631b922ca56700bc95952cb86424a2a920caf50692441c31b924105cd2bd61a491070c72))))) (q (q (q (ReplayFast.packedGroup 6 0x197c8e087d902e2104c71782eb247248f491588e52429335e1a7820102ea00cc683865f247a48544948b51245628e452d847d19ad48ae53692531905473e2368715004a0eec71782650682473a907c9ef14a6326c4ce51c19a0e48da8afce2f00ee34d433a4f4984f20b9c9078ef304f20b9c90786151a022bac3f9461786d21cfa257d22b04f20b9c30a84af0c2e457c7a4861f06c21cf441392f89e9313ec1da8f4922e64b4a8afc27905ce185425786170d52209c8af91c11ff213ec8b946179aa620bc95c8d531de6185c1b78735107e4932907d01b0c2e310a680c7ef0c2e34026a9c29d1aa5470630f83610e7d457e30a86a91f720b9c3cf873b24f607fc6f883952669310e14e8c42895f209c926915f2382185417382791a4203cc915920f0e2e4c14257866500662c2c80492d2a41f1c34775920f00661e9c10081b704ce0952985cac320d94c1630a82792609470635491c122bd4a1e29185310fb1470617386152141457e1738615255239b4779d0350019377607a800c8c2b0b9c2ad85691de60ed48af88270c292be653f89c113ba085c4fb46158ab6185457c8ef31bb92be630a855b1de611bc387870908e2009415e8279035215a43f887ed15f20032779c55b0c2a15a41738703253a3bcc8afd01b00193bce4138ef2a09b270451c8a5b13ee289420289a29de7185437e827923823bcc9164f1b84fa3e12779c6fd0d6a1fc43f68af9908220fc3328df30f611856413827905ce49342b487f11082003430a8af9161d355698d89e69887081c1b942bd85ce09e41488c43057a141c2c49165202e355495242bd9886156c1738291057a3bcc78d84b10b0e1ff477582c50fe640d40b5800c9e37310c2ad858d00da409417382bd1de60a4413c915f1dd611b496b913d1e364a1c0064f1b8cbe12348268f1b0b754a1e15e844505ce310c840855b1de6409413c858d22be4b5c7759287203648b4385806d0da632745d7923925d605ac6d192c0a5d70a443f952878ab63b1c2c6806d052219943f9800d210205ac16e92eaa4ff49fc53c515f80ea3bcc1488463202e009c1b587f303f607fc34a4ef3852232de35487f2857b0b9c8408c43057a12c42c38cb71dd640d47794f1d85220e447fd4ef385221c5c8af871726164b4a65bc6b508d24a9215ecc430ab61634036800d05ce310c2ad8279210240942c6807500da3bcc65b84fb08c6006c38b8ec724220af4907924c996f0a4480b8cb7004d3bce90882910d521ad42348df7202e32de779836a857b0a440c78033040206dc133836b057a077a621c2e704f232dc2838c3d1886405c66a80f5250d32de1738279196e40d48408f1d08e211bc01193230e12003499b8391243d4cde148836b02ce4782991c2e72102493478e827905ce32dc840903526920034148920f264600cc100836b07224b4a78ec2e721021ad478e86fd25d7368c90f504d975e0c9499b92ea9e3b0b9c13c8cb721024d2481a86b50dfe11ac01192d305220e4478e904ca6971ce498487b4a6930b9c8409210a50f1ad41488465202e4a941b58cd50f5a3bce0fd800c996f0a4427d83b5202e1ad41b58cd5254a03d43d681fb1fe10b9e7f78ef305cd327699b80a485cf0b9c943855b1fde32749a4870924ce3bac01180250a0e4d2c2ec86190c3e3b1c6ef8675000e32ac01887a126992c9665b8a03164a4d3e1e689ea9ba700c46e9534d84121cf29a5c55b25da16329a4cc9d24594c3659188cd119d4ac69788fcca50f3fbc64e82e71bbb37742374cb7a5be32da7f7cfef23e23fbc17387031886209a932c9a5197a270a660d3091f7233027f7c2e7248e327664e82e71112209c4148507187a2bf411486a91dc5327613c82e7088a1b4c9328fef250e4c34258870f2562200c19b832b14e63274879d0f3138932765378a6b136a27444f5875119394c362ad8eeb08da4b5c011913d0cce19946ef8033218232aa958c279250e487a917c28f064a4a2c3f9816b12d53fbe17392650ab609e435486fd0e061fcc9178e2f108220fc32686670cc219947f78b712562182497f8cf594de28b452789eb133233d45364fef9fde1ff49868cff1b06187a958c55b0b1a4bb49588fb4a68f2304561834ca61b210441f8fb50cce1994958c7ab0065499613c82e724ca11c42378023004a12c4384870f243e2f1c420883f240e199c7c1841b083e0d0c0a8526585ce09e435486b50dfa1c0c7718c43253a008c67f87f3108220fc333866526224c343d8522f85ce1bf490f4e439c86293a8f0c2c705820cf403c4cff8fe2187c7638cfe85cf4ac498b922f0c6e310c37f91e125624c5c917863718861c1c31186d3186a0b9c932534596f6327a917d24d262e4ac413c922f22ca484496993450f4e2c3c420434d83620d329a2cf111086148c93d534386524d066fc8c24a45f48bc6215317904e4c5a642ca0f150e27044fb8e8d050a06c43408c8511054cfe01881bea67b14b4246533b8ad24c9299cc04700193a2e7458a0e990b2c846425337828204e430e4e8d9d1a292a99ad1ef0e754c5e98b924ca66709ac20f4fb989be3ee2998c261045d4cbe147832105814cb60868cfea6572b7c1785317904e4c5a690c61b0c3e1994690532997fe28b2993ca5319462672992c03326320032565cacb14dd2ec63418eac847328fc52789d11762) (ReplayFast.packedGroup 6 0x2bf413c8fef155a2b543e4821f03ed3fbe90b87b71e22213a7bec10925c2381e0fd820f0212141c2388567034a435a107c1a504f2210408481fb041e11ae2838f7c84bf087c414420f84be11ac7f780090212381c31e84330ace069431080f7005a00bc57e845b00161ad43548507109e30dc5c48719269609ac107506387863a2a826c9b114a6279c0d892569c0f11ac7f784330ace069408481fb21aa1882235c1a504f221042358e06a0033a34826460d947e26d4536923113d511ae0fd81a50212141c37f929d08d6159c310810f004e18340fd81090a0e1bfc94e81a508d6159c9724ee9935e06c44f241fb834a09e44208e0703f6069408485070dfa499c00487091dd618dc8b286390ab609e43108ee9200203dc017802d24f61edc7888820a00340044104cd7a54a0a4410e8cd6a00309bc8b9841f08360d0c69c4ee983f61bf43848eeb0ab6069431081090a0e40cc933863722ca09e45568ad526121e843e4821f006604c420f88208c0f19e45ff44738f4a210a12fc27904bd07ee13c81fb04bf21040d2d0010cc20424283825f034a0b9c305860704f2111480086650cce471481b847308e212c43878009001600cc8318afd169e20a43f98803154628fc1ba8ee904f60bd41989118a38b4004332866704f2042412f883f15be1e2c28381a505ce182c303864d088a1b4c35486b50e0a1c0c65b8ee31c8609ec004800b00661eac8318afd0c7a30c45a7882915463d7c51f807d06ea3ba453691c50102293c2d38a2ca38b0bc417a87fd238a446652789d11e862662831c64b243e008408a811b20054006084850704be06947bec2e71c0f4b7491642e78dfa1c2423941a584be042428385830b1218dc0d286610cc6208491692670012418c70341a5821218dc8b286390b06097c305850704f23df44019273243e069471783411bf21c5422c82e710da45cc10d841e9efb042431b916504be18242838279104248b40d28dd304de1c24819928724f619d478881370f6e107c7a4c21f0e7d21b68b9836e8b4f333423e85a6834b0424305827908c245940d282e684c727ec4d689e3069a284212fc86d0212098c31e8afd0a0e09e4690871304be29c26efc26b1bbd097e4268a750cca199c019825f1596377e5c4841f1efa106a426c84d14dd348661a8b07959629c2436c26310da2bae61b884e95470e7c583486d8212098c57e86650cce49ec01987a7223110de14792d084c7098c92642bd90da40fa131c6671e9107ee95d810883ef107c42741a5834a2bac79c41a5853a07ec1b94109857a159c21988270c3207dc15e8433086e11bc98b8567001209e40d290011a42199c6ef8fdf0042042455182630e1e487c801c41f1f0620fa131cd211bbe008c23992fd0ffa098c90f4aa38cce159c69080091bbe008c219800b0d6a32dc5398aa3243a0cac1314aa385422a8c90e500183ee48b2551c337168a4a7a3d9c65f0cc600ca1abc5310f6506960fb82bd086610dc23793170ace09e422286d30c3e3b1c076922d243e20fc33286610f1600cc5518e6b24d238e40d2870f14d61a744948b512652293a0d2caa3001606941ab84570e293b5e5228a5513e2326c4cf4e6b85220e4419b8b249bc7378c6ec89d49bc7376473589b8964b0dac120841a95471ad422f8357a2e62a8c01341f7904e07dc98b87090dfa0af4219843708de159c004827906ae2c942394cf984d2107a592c0231dad0d5e9398821086e10cc2b3800b0012117438586fd164a0d5c6908667263d0d5e6f1870b0dfa11143698357141e2a1c5498a7f1382277467c89f69bc70cac131861e964b2d1419b90012006068c94f43578e161c2437e864d088a1b4c59285e70bb20d5a592c6fd06910d5e92d8b2484c7360c6ef41f7904e4c5c38586fd057a10dc219856704f21114369834f0c3e3b1c2378e3906ae202c0fb82630ffa341c3f9827b05220d7c91e921512522d44443922b1d1a378c2f08d390839098e15e856708663b1c1ab826310434b0453a4263a62e1c2c37e82bd00161c240fb8473004a068c6d1856708663b1c1ab8431001209e422286d304c6418c2dd4263869e193433a8031037e208491e8297220507de15e93170ace10cc76383570c3e03b421b846f0e161c2437e84450da61174683802703ee179c2ec92390cea4a1c13792c083ef0af421985670c3e03b422e8027086e4c5c6838ec706ae11bc38587090dfa10c400484450da616340fb90672582098a1abc665159a00ca131ca93247240946f141f786ae1fcc13181f706be4b54117526d9fae419a91bc5c30b8e26428e7ca2f148249b452851c199462662639c9e518e6264a8afc41f04d200ca427ca7114ea213c50c4fb9939606144d74f49a422199401992d324f62c2a66bd01706d52a8e0fb93308b9f173c51648e58a8e318230acaa3095f0c0c18389aa88df159c7638fb925fd0af613c8615095e209c15e861909f6499c420922c857b0b9c25788270c2a0d3c15e8279088a3d2473690350c3e3b1c07688e50cca20fc56f800d053a00cc65b8201159a0dac90f87f302d611bc258870f16e248f453789d1136a27ac1e98a6a88df473c23748e5904e48b41738615095e111415e88271e9239b481a800d053a187c0768ec7069e09e436986fd0e121c2c933846f004a14040d48cd706d60eec8af80310a62)) (q (ReplayFast.packedGroup 6 0x2c0c8e6884095372bac9e09387186e293c57593c10e0238e4369938927162bf49bc8c030f162a6c3fd896516424ca2784c28512c2167478488ac820b04143195375a3d24dd29e0d21115d620f43d387a500663e3496953bf850a4ef675191269aff450485f48fb8c3235fc31048ab84fe433a0c4c8fb115606229ddc77d032a1afa9dcd25515024e844eb53b793721a044d789b1137226942a3935ea76b284c4e38cbf131d4ece29584e4a763287c4f8834d13754ebe50e89ef069a26e29d6c02309c94eae5298b2313394b2e0ce92caa753002c3468cf0a74f005c4915291805e4a429d2c02f0012136c07b8620a74719e44e95307943e0ddc4eb52ef8c424bbc98353a18d024d7a8a0c52f22814e7e7ad8880a73b1fbc35582c09bc31a046f0495789be255a9bdd37b10814e66420939784a647329bdc2530ac24e04597914100654cd6199818f05914a36199928c9f770a147dd52f9a4aa4e5c4f8527b84d61062920c0230a163262911c7a707c6210a8bec47d226f0d345939126a1a70fbc0068f678ad24be22e7c68b0b9d3c46345879f0ebe44dc9bd873b22fa4cd47888b0b041131ce01984e51ecd2d964fe8ee91c122792552cee918e52a0e408927a91c7314c471813b2445295e7ee86be948f092c8b3860920b12766575939913e60ef49c393590da6303c9c4862315fa300c4ec8aa5152e19e452b8a470a8e282c1428a83103622b449b890f119e49045b290d2a0630a141c09030a73735ec2e7539987e60fc490a8032a6bf206c9af5397850a22b29cac3e323a516764af8ac312ca2c844b0830703620a142ce5393862625ca9c8c3eb23414e3e1f58840a71b4e3451743b58c160ed2167c6cd059e221a9c6ca4111ca29429bccafd0ef24de29c5c02f00621e941fa8842a71320f43e18826a70f15843309377242a21043d3938100654e1690a9384a48b0fc441f50e98b822a5c92285610cc243a29c2c83d10821e9c8e653818cc204fc09d93810c414e0e4db8a1b069a27b29c0c86911754dfe19f8420a6fb0fb43c0800ca5334a642ad861b244616429bdcc0f0cca150289bc023004a44da9bccafd0c7609b42a087d888df1a44270846e893f008424f521787c6485a9bbc661107944de89b8026a6eb0f94333884292b7159c4ad5373812a003289bc4d9226d2bae5758a749c27384c2664aeb95d6213453853718c6e156c4158827073a3d3c28484ff25da238a8f3cabf0c7a471e580882a8ba7174c51f512f8fd232fa712cafd04d6106a6cac8171c49248e19983a70c762bf40cc826b269a493c1608293038621e6127841a8cbb0ccc1d3863715fa18f40cc8d94824b44bc802401590fa21fc49188790cba005409249219c62248422c91e2924338c48f291e71ff506de0db91c68c67007c4908632a6df0bf4638536d840e05da9b5c11102260b0a6a1cd4323c534ae6958a44a6d329544248a589d771f6475d873ca3cb1794812454b8a96479442e53678ec64c7a9b2c29d06e139d60a18e74a6c709f44098679030a0be46818571126d4d86125836ca6bf09fc4434c998c32326430e535d970633129adc93f11ae0b62713c2851c4d4d6631b8c5120b2209c5ec8d1b021a47cc47153578a8e27929aac779075220ba9a9c779104d07e66bd87a303f14d468b983d7083d15c649588c30ae222b29a6c3330332077a9a5ccad053e1fca9a4c55b0b154cde1cf81ff25c61fbc1b8533393fe09fc4e65331940609fc4e85079853241e2972c29707aa31de8b992e48afb15f42bb806118ed08be3b2822e87330e640cc8291058141f60bc907ca373002c34891b8a6471144509531f89b2406a98bc69109c2173c66a8130a60b03b4310422f873209b40ff8199045d216e2b080f5053e216c5d483730cc64bfe10280328f031a4c14e8780a5fb406c6a984d922e54be614f885a8f371e6c24086c895d3459457452e586da0dac07692e49e53205c794495b8d22256a3cec1af0f3a4182972c1ff004d420e10e908291d70e5c417445591d6115296ec185207d4b5604f92d1890e00328d7c025235d4aee3ca8a06a57301b447152b181260032952c28f0d7e0b14346868f2561394e35987691ca53df603782c8998f1a0c36448698b7e129c2dc42d18b9211f41688cc6893f156c03a8f7c825b21a447f849e824b04b4092529f93ea4b7c58e527b870209fc1a85273911a3d6e3428f5a89e30c4c18e8988846b06bc11a4125824a02d224fc49d093e13c429b52678d62042291ec74f1d5948e61c9822106d52f6e14b8bdaa463459462952178f4e09a412a52158cca2c0a8e2ca3708fa2962873c03306ca136c31050d587d20f9c0194aeb95d64932820c29f20813fbe27084430e7214bc9a54f7da2ca1642703c475199d216e07a885b1e720db43109165023613f432541a592aa06940d04cf9866a467a66ac7a3040a1cea45dcebf0b7d173e26f87a10e7111ae1eb8cf8876b3ce48b2425d805622ec12e42798f2a33da107c02521cd07ee2e78a3e83ef33541b8824b04150696114836e8263159c01980f30c4104260d28279108204c40fd846b021104c60d28279108207ec10783b50212141c2388567034a381c310863d15fa002413c8f7d01ee04c40fb8713109e2e2499941f783f6083c1da81090a0e11c42b381a51c0e1884004863d1efa03dc098802d005e) (q (ReplayFast.packedGroup 6 0x2fc40c4847b0f1a1c3c19d8753193a4a04471c8e310814a0623d8bf10f1a062419d863522ca0664792d21f10062d142c282c8993b156c77592d70212186422e87890b1245223c6cbf1031211ec38a85e3178e487a355c841107a4a4485f43b7a5021e3454340f797e2156c0c48325051e3c949338705093e1a9c8d79165004e403c95c858b0bce03dc1db82c1032e3f3400684d5193903de2ad828f064a46bc8b2858b0bce4ae4807849f004e1aac0cb86bf09fe03da355c28f064a3f3497480a48d4f1aac35392a49e4b0a3c0c4832517e2156c23d922d256e1fcc95e877f195a042424f93570d2a05c40b58b5b1e4a4a2c1f9807301494d5e14787f3274a11047ca88fb175d4af695e8840a5f343143d491cca5d30a3c01683df037e3c925f8c7531e7e11ec7c991011536496c0c487050e06280c5368a2d0d023482364cbf10d914b6e0408fcca1470a4c8514f3f9e7e1d4c95bc56108f6183e4208a9b107a4e04861860ea37342dc2db514da5e225aa888c45114711d4e23d922c820b151c22885c30c0e4a1449b87550ea604126cbc4511b2d3cfe5018a6b03123cfc387847b245a4404934883d0f1628fc51690ff149d3cfe23d922d2202496c369921f1c72309441e878b1e7e293c4f582850c193cfe4dd89f125f23cfa880c47b245a487c7ced2b710812b861f183e515c13e4e23d922d184a487a2cdc831245911ee23d8c0f14ea29cc23d8c0f0b3620824c2c073067a179c7ce459b83121bf453581890e1211ec4c2859b0e161bf436989b5145a280c527847d22022744888925313d62f4417c8f93126d4446516847d0cf238d45b889990b820c444b988c711822c842a88833265144064da855b0da625b4717925313d626645e883cd220123364668936a203022c182935aa1f726c450a89cd061609fc65a507d922a2542833c337168a2f8a816c45119053eee09f841c97c711445f1827b110e24a44808b4d20fa15ea5f1c45105860b04029817917c52d0e0b2800c930b062437e847b0e161c244c28679257e26d45168a3f140644045278b431a3a274499885e1070232d418889989a4326d45278a3f13d611f42a393be9a3b158481685b892db0c944b64b438ac20cdc6e8896d16863afc3108619021e083c6bd81a3237244e4006804123bd2d0e2b08dd121ae16fc950895b11f6186c97884d9041e192c08d8dbc930b062437e8a6a92db3744147922f0fe63f3434892f088f729cc690847b14e9166e2ad8b3f1f76465223dca6d03121c246908a2d10421e5436981890e121bf4385847b14d61d2471c855b1a3a496c50189b5149e4ca49428937127e2c84222892b1286235c4c2903f198a25040bc89d1098a0cdc4b6849f01ee45344f583cd050a44442cd883881ef38d45a186350c3a327407b813b175d347659f919508ea29b42ec87490f2a34742228da90b1e00fc83392be88f711ec5394e6fa072296223dc1890dfa29ac0c48709145a1b4c0c486fd0e16348438492bb147e158471c92db24b61ee423d8a6c990700441e6830504ad11ee22887490f2a376c87d8929126211d423d847916a2218447a85b71906250439185c10bc205744da8a031cde266296dcd2114e94aee51f8a2d1f2329ac2288a7514da1d243ca9285149d3e061bb8cb4820b2dec0828c9e9cdf39bc2a584ed11fa14da6bfc00901450b6e71c925b05b632146bf8f9125be2ffc49b8b2112564b6c8be854708a23e04441517da5d227f2082c1050af540b62db8fbb9d7e23ea16dc5951c72496c6428d7f1f222ffc16d8937141a29247dd89f49f2326b45188a2713f6278c2a3902d1a050b6e5ff8937127e2c8446b898510720b6c2a39101115a3e064f6828514090b6e4fe89e51dd20a1416d859b8b36220a6bfcd7f1c1e4aec3ca854708fa26e49df89ee9c1f28c43ca8a389aff290c3ca8a4a9a43062438586fd0e121b4c4209387242a20f43c587a71a42156c01983f307ca04ec31084c51c1e27fc52c8d7f2099383e71c8e0f1e1129ee468893914f53c265068a37137e288c8be89f49c1f38e499489371afe250c5038941140935fe49b893f1286235c9d78941270534860c4883d108248549c3870b0dfa1c243699115270a1e2c5278e3924b6348450189d9050a27d44f689e31bf611449424d2198e6151c4ec924898e7220c3f58b2111ae29ee5ff826293b3284c51389e522fa26ba0c4caeb0312276442cca71181e21647478a1893b348440c48c0f15d5240e2e289031f0106269e0871103122764690871293b34f045758a7b0dfe27649e0871114f61bfc71c8aeb270e2a5c0c486d3270a30dc9c48a4f15fa300c70790f70ff6280c4af8ac312c24ebc40d8f0926ae22b253dcaeb27821c440c4871724ce3a5c3b8877b104e2c0c57e8541044a08a43ec86bf0f4e1fb43468c7310811c462ad8637178906269e08aeb0da61c44386870721d229c454d8a0310b2062450c485990b229ba0c4cc2513d6293c536881b1c7217cc53d8a6d14d61d140c44a7ba5f229e44b087fb23520c244eb899f274e22d20c4c28514de29b45358a3f0f1a151c44188871e5a433c58f8b21128e257c229848116962b746f08adb23523e440f681888e234f0453d8d210e212a6e41e8d7f10811dee3bd863b104d29ee9e08aeb0e022a6c4ecca7b108230dc4ec4a9b95d607ec9c28a9aa6f3) (ReplayFast.packedGroup 6 0x19e4690400f831203dc44480f70312197400786fd0c1e23ee3bd8e97108220f45e288270ace1d9c5d293b3217e0434910460f8312003c38186fd0cba183c07b8e9706ea33ac3828c3524ce210441e878b0da6188c57e8825045239c480886bf217e1aac57286770fde14ac47d8fcd05ea0cc44e88a3f1406293c13f8547165626444ce881b17fd003e07b81890cba20f43c5881f0da617cc007870f0e16183c5378a3f16734a24535407d9396274c4e690f91391003e6dc80f70312197441e884104a601f438a937b1f2649ac87b86ab07ea04ec96b86230c7a2bcc1ba800f13a217a450c8dbb147e2cde5278b2b1331003e07b81890cba01f47c9926b0d56210441e825307ea04ec96b8d2f1b0e1c549bd9291092618ec2a18db91cc243dc3c586d310060bd451f89d10976003c59b8a6b140626d452789eb0cf22ce44b1854717594b5e41e88270e521872953d2ef0fda1cfa59bca1b13c226ac33c81b1030a072c59b8cbc9cc326ec5048a7913ae287c73093b0a4d73e4c32e80f7031220f403e871526f636e44208e3324d642fc2958c890c4618ec95286130c4215143c690b594da2744501827f254e0ddc53589b50e8a42d2953c27f1036286c37689aa8f1b26ec50489d7143e4c1c185827f0f194a966558ea6a4d74be44204f9380fa1c5432e80f70312210441e8c31188a39fc74783e5217e14ac2928c8915fa20941138f930ffa0d0c00c84bb1fc730f42b393a49f27200c21185e902a101f66dc80f70312197441e884104a61c241188c0f186e2c0c00e93890c7618f47ca83f521da04d409d8ea700fa3c2c3fe92a69e17200c06885ea9d4f00242b493b30c4136e632e80f70312210441e8bf1024a42fc2958c890c7634747a78db901964cbc3554db981ee062432e8bf1024a20f442090bf0a56322468e90870ea61aac1929044991321044138c6d1911347631d8afd1e9e08ac414465d81ee062432e8c350dfa41fa675ce970ef63d3a32ecea701ee0624675865d0e1e1c2c9408d1d0ffa178400d907f15fa18ec6188b8904d608ac71281df10d3108c9598135179119766758561031203dc32e870910d2177447d85b70872149c83f8c311d1e3f8a32ec18919d63a9c32e80f70e2a4a0468e8c370c7a17845ec882906ea29ac87b8679147e26d451689d1143236e465a4ceb81ee06243698ceb0e1e1c2c6a3ca6f253229aa675c65d01ee062467587091a8e49ac5354ea783123e4c78587b901ee4a942b08ea7178a41fc95ccafd0c7a18ec1978b8904d6389421183df02a14a9653581891f261c3c78587b901ee1b4c94cd07f0f72207c2f98e8f076e28fc944ca2d020a293a7c9cf0b0f7219740c480f70e2a4a142b088690bba027c47d85b70872149c00682991a7a1a4c7c9528594d61ee4935d25524bf3a3c83f4e338bd238ca92aca3f244a452e99889b513a2293c92f8a6c9e170624785870b14dd3c2e0c48d471e161c242ee8b7120fd3c2e0c48ea70ac2197407b87151a3a30dc5e2863d17b220a41ba8a6b0cf228fc2ca9331188226d44e88a1913320c5c65a4d499e1615da6a3c65d01ee0624675870914122a3453c89d71376495440b867904fe221c49488c1198a258c3a18c31143d33ae07b8715186e19743698a6b1a8e33ac4158bc5104e0dd42a287431406489451f91051a9229d2882c9ad13923f1c5084d498cf2114487d92851e5a09fc8824ceb986e29ac311863d12462f646754d4794d61d8482c88290c460dd4491ce430cf228fc5608923249227ec9448d469583277451c89c11d1a3522491ca2d0cf2114487d8c9f123611f448088331581197607b818922962fc483f80cb867630c445a865d12462bf460480cb229132266448c98a297062407b8bf122031d4c83f4f9389ca008c31d90e50c351d4e5f88c31066e39fc1d388b515fa421c11591490ea60b025f8cc0315fa460a545c705064a1a9c67e4753808601e207bca7301ee3e4c87b818915162fc423d87030ea61c14880925b13a229bc90f81890ab6183c3698841107a0ef485f852b0c42036c5f989ff13be27ec23e914a97e72fcc46e8939253542de8268b271dd93cfe17c831113152ffe7518bfe9517062479f8a8b167e465485b8752951729cc535847b01ee0624545870f1e7e48b42f192990ea23e4c879921f10224a9487b867903121b4c7178803108220f417a83bd24d61e2c31192b90702249c41189a7130e25d4468894ea57343dc4d289c324ca4ade5938b1ca53319e42ad86d3141229544dd89d7030a09fc90f8c251c5e200c42089f1133e0bd41de930c95173cfc07b847b03121b4c3a99299141a276c13f8f9313ea487c52c8a3714fa3e747178841107a49a485f8a8b13420ef428782fb25714a6653581891e7e1d4c23d80f71f26293c36992b6a4d749ac94c52b98cf224dc49f892b11ae1a742248ce6a29738bc7ce8841131a281c1de808b05f6452a95bd21d108220f471789eb145a27441de878b1332253c59386068c1f158430752a5939a26c481889e6a517114479652818ac2186c30c8ebf25413c9612781c2993b142c3c448e39496296c59589a28f1b29545228b2b133d03de5f8878d24ce1d4c47187530f1a499c07b8bf1031211ec8b2819f1ce2327419b86aa993b2fc48b2878d0312067c31a847b1e4929ee49c8a7b209919c634786708f1b)))) (q (q (ReplayFast.packedGroup 6 0x159c08688010ffe11c430e843f0bd630a4293851f03ba12f21e1c9d1143243bc30983c311c5184e51f8a1921de14966ac8547149d126e0ca800f1002126c2928125066e0c9435545258c264af40ca8841107a184c1f98b2f001e20048cb8e1f0ffe126c45d90bf0bd6149425e84450e623a5c3bd88fb104a188c7a68677149e280c3ff85c1147e29b44e88547103609fc6a44731907a14ac644863d1fc5184e0ca800f0ffe126c45d880105ea20f44208253077a1e2c40f85f30c263a3c1fa813b25ae188c31d863d15fa34bc5798abf06ea087c95387311e9a2c341a285e91cc227646168b38961b43dc51f89d1149e2c34595898a961b2c3451f4613832a003c3ff849b11762004420883d0d5642fc8f48c3518620d041a18c45081214942959241003217ac41584bd254a184c6c385670c41126e42092151f2a126a29ac2ab26be230224dc195186e2fc46078231001e1ffc40082f5107a210412983bd0f16207c87b83f5027614d43f6854518e6126c5018d599c7235644f289e11386262c4f783771f01356671c8db91ab243cc50a904b131d35664e6898913aa356459150f39c720ddc586837714a626547c0d35f11823172586cb0d133136e651d89cb132636e4521449b85ea0d142f489d9093628144e289df1352085c22889fa98e71dec3b88f4c893743dc71c89d9093631cc4f689c3134e3e044f1449b9436285450e8a111036126a639ce3921ee43cc4e689d5103631ca879ce3921ee0ddc65a881b0fd6235c6398eec996b29dc5188cb5137131ce63987eb1856235c1a689b6a09728746dcc94f1ab3206c7a54c419ab228ea29ad215181e2f1431090f30c7618f495284e517b2002c220904a832b003c3ff8db927520cac29a819515360d0c1a0833705ea165400785dd245a2d4e87b819116a62a4c4fa89bf150a28dc373929f164e340a5a9d0f713a228fc5a9838114052d4e4e88a751332310453689eb136a3b8434087950dce2d4a54dc00f0ffe4e6445dc83d1536210486187ab11754ea690f800f032a1ffc4109399907a210490a87a711754a8e570819d03d2079413281c2a4a327ac1a689b49de31a2c67e4ae1832e3bc20cac00f032a2d8c0ca800f11b22b82741cb1d130d2c3602f82fb16192b865399399245a4e640ca8535001e210441e87ff10022df462283bd07c60d0c2f58ae10686006417a878b21ee496c3d892510a4a12f42228f431d060e049514f4394aa26c437090b69d070d0c17a8a3f0a8e3d0c7418987133a3e144cf5399832a14d400793991d471a2c3af86b9088a06449d28a03149e274451f89eb1d4626629d3cfcb04e212b43ee53a58bd238fa9ccca03149e003c0ca90f7271628fc2a38a75273227444f58a6d13320f347d488cf129d4e661a18800a717210490a911483230644768529d82f2332a768c68b0ebe1ae435d929d1da149de85e8301131106565398195104125e6345875f0d721aec94e819f032e44e20c8c68b0ebe1ae435d929d0336064489c4195801e49dc0ca87ff1c3e17aa0caca03032a487c0078c1312f1065650192770a6a4e2c90f92c5102243dc0078c0f107a1e9c3d2884110020fd41a2813b21e61fb42a285690ace312c0068b3b032a09cc3ee87430ee610fc311882312ea23444538681275d4e2e93b85350bd63e629c4d29d1fbb4c247ee873ea70b0d144005277a4ee20829c0c33d1dc949de93b921ea6f704540a25357931e0efc4c55277801e1ffc2f48a0312f3210441e87a50f4e47344208535001e20043ff85c1107a1e943d38c0f07ea04d409d8a3f12f20836420800f100220f43d287a7181e0acc0e092770fda1fc42b48567001a065c59e820d02ed49de09d92770c36188427e84e50d1a1fcc15a86bc92f3496c1d992c5068e43cc3f685690ace01ec0068191167a1aec35e811d0e861114311882312f221c42a28576a1e7186c31084fd09ca3a9c9d4449b8b86151c33c849a9d470a141c082fb1e8531ee142830118f52e161888b8489373a8c24d50bd85ee0bec4c7453594e614d49ab883d0f16309485e8db905ea0cdc1a090f314d64e043a889d126f627aa9c0c9d713e226ec33c89730db62d4e5a98cbca6f740c44da535b82f22d329abd0bd243d4ba636f8a2ea17b14d44209215222a14d44209215107a1e9c00787ff1176170440082f5077a303c71c925b25d228345248a7d14464e6452c89f50a8e0a1444187eb1642235c24d8b23069a42f2974c5351082485441e87a7001e1ffc45d8801181e38e492d92e9064a0cec51f8a03261b286452789eb136a151c977c2851e960d32974c5351082485441e87a7001e1ffc45d85c110020bd46078e3924b629ac51f8a03143229b49988a4f13a24b143a485471f8e221c4da890112de23041a28239104615d415548bb8ac21774019813b027e22ec3104c7d93f2286c50e92c518f914d629a88208c1f0a3c2b485671fea2d0c49d45358c1e36e417a8341065629cc5358a0314ea27444da89eb24a625cc1e68b9d1c11126e2a3867911062c7c22886d90c0e126c34e878b0a6949ae020810b00f140fe36d903ea44319e42288d4893b327f45208a3b0cf227627c9ca6b147e29d44e889b514da27ac738c6db26c534862858d209b73003c4004d218a061f7232ec5eb0ffd183e0078b6283131b9c4db40f794e629ac5018f2b145a) (q (ReplayFast.packedGroup 6 0x293c83f827f0a8e3e047408de31c8630ec85a8033142226ac23e88e519ee3464489878b164220fc66e83f113c142d60198a2d136a11f467b91371b8643144f54f8194323e045358e33143d3e0653589eb143e355c4da8d09a68e258a50fc6d5145a4a2447284510f76243c4958d08896f29e487184b68f1b293c090864d05ba28fc90f907f0f1a199c3328a1f1d2e0dd450c854720fe09fc92f8999006643148fe8c5c943f28642a382a3133200cc7c090c51ab242d23c6c2a3143e4c1c76b8d590f1a49726adc5e9002e1c3c7028675028204dc6ad44b794f228cc22888e5123612dc487478d84fe0a8c4cf878d18ba188c46088270ece4ee292fcf81133149761518a7913761e3464a8fc69f030ddc64d89ea9bc70d146984d59865e2e442f5880297231c3c5c842dd85ba280a25bc92b192a1a7216ec1210c9a09fc51f82dd1042293c6ac91a31c8612dc5088a25124711f440b91a6896f390c2a383c304fe248c3859021096e4894588cb111a31248e1bb82a314d6378c61586231245356652788211432151c13f837713320c3462e8b2b1182188c9af888720b2205c54342dd824228fc8cd82a314e60f0c16e91a323f6498472186670cca09fc32685471ab200cc50887a723a611f45238d19103628726acc3c324ba29aa16ec121233628fc5398a4f0786199c332827f0c9a0a8c2a382dd00661e9c8e983bd07e2291c4f090bd1ab10b7690c83c304fe0ddc16e870b0e12497492f42dd8a8e09fc151880105ba0d1c7c090c500653e061bb83c304fe49dc4cd8f8114ed49de92091fd91824d7c53642dd90020bd41e1902123fa35641de82dca4eb1d7c9315261942a294487dca2906ee43ea92ecde30c7618f457e854117b220a41128b8b0fb1378e61582a3104e416492e8743125244142288de2a4bf4e344cd890f1186317292ec2a3104e41643a18fc7276d49061bb827f18ba258c4c351fda0b21d843cf8afd04da1f521e1c6fd07861ffa8fdc70b2709466e8cd921ca37714142a151b180660a647ca93190fe5466e501881104fe193451f8a4f0a8e221c45688c1121e23948cd8999145a468e3848612a3370a8c962827f18ba28628abc26b033627628a7c465004d0f061e0929297c314fc5f0514780c215e26f5c755030e2d2a642d22519090d262ad834898fb37ac63e42d18dc60b42307c5610c1d429e00390a68d4f1aa435344038286100a412c8251ac944b637f912ca1e70e94879513d8ede4cda303c6d90c0d44863709278a0d71a4483550478a92411a1dbc7b9076d027614d809c9e8b2c347a24e4985364482375d1f11c91095e36c8256820b1bac08243498692162a2cec6e50b393c460fa8f10a1a31a048684239a43208e2279c5c309e522ce18888b2846f1b6c11b50a78536429a712cb0d1c492c961eb8b2483ef0a440fb51238b8a4982676c54719d9100e0168402904b20948d1510b804a455a880c1b1229d43ce01091469f7f1b9c7df48ef8dce23ba6bcc2911af139ae1eb8e6a8f3b1b6c3ce4cd7804a335a842c14324b941ae3f692d8a0c7159c99d4b858ba22e12825c68123f9411e407919a9c8f39247234d438fe2350a0fcc02103f124862ac892091cb170c47250158f564df2806c26b26993fde13f92f49fc720448424f45845a3d127f0c32723f53c8e36b87fa9d27156c89e4e61869e418a6dcc40124ed361e34793ba9a8f18dc9a44d2f8fda4c4264cc31f24e9322614991b0985b00c48914bc586be4cb259cc5b31fed2cde2198fe0961b08b480649d9867e411a2e7c7671d2504860ca8a7081cb0484072449b8f3206d492b443f8ee2209a0fac75f0b9d077601c81f4832b065424d81dd24be10fa30eca6f0c3a4ba46a348fb8d161d9c35c93890d75238e2dc910b0b7d22ee27f878290d317742dc92d50b6d20162f08804887f126c0ee800f087e236483f443f893607740ca843f20d606540078bc50ffe2004413882b045a159c2b081dd18da1e0c58b85090a0a3264017849310d22b4c19e833b202921a61a18341202910fe24d81dd032a41ac21f461da1c64a6221fc19503ba126c007843f1926440228fc45104c510fe24d8195001e10fc7c98afd1862089c115863b17120d04712886903c110fe24d907f03bb06540078bf103ba1d8482c88290c461cc41ba8d29096e387c40082f51406274413f843e896f4164398861320b21d844148afd17e243dc3988d29044a08a41ba8623186e12dc4e8843f21de286225bc7dd096e0bd421f44b7901212dc0f441dd832a003c3ff83c303ba1584694873117890f0e74b877118e6209c3468afd045208946a28f230fb9077624d8195001e0f0c40082f51c3e2fc40ee86230c7618f457e8bd910520dd411287d51b121edc952802d04a6094405282f304f610fe51f8b3713a10f0e0ca800f078610fc3098730887f30dc4138bc510562f643bb8567021a200430e843f068a4ecc018851f23751cc631d863d15fa2f6441486ab844a1492309c5e90ffd0f0e0ca8c3717e2003c1e185611a5220045e283470c7618f457e826d17b214963ee8d890a810f0e0ca8bf121ee126c61b800f1406418c1e18e970ee2209c57e87ff044a08a42f587dd095a35121e1cc3717e20774311863d15fa2f644148375044a08a41e187d51b121edc12881e105ea149451f41dd904e2f144158bd90eee) (ReplayFast.packedGroup 6 0x252e74b877b15f513b66778032802b34ac83f8a6b13a23b543fa80cf1f22479c3a18d2b0be6005450c4259995a3b3a00aca3f1c7220c440f8a4f02b229bc6e18a6d0daa151c0829289002a26d412c8f030dda24a4495828105062d44430894b199e37843e0848108fe13b47094015949e151c36a81c50e1e2e446ab880113d6266490c82f504fa022c44388ad1e5a433c49488c11136243c22984811bd60e1c00a8e7a9f234b844134ed59a56487a6f8cdf115723e440198e779daa0a7c07a8e769f2303cc621802d0cce434c27081309dab1eac10290150d2239be27087409be319947db84df0f522c64572926f0c42083c64e83670e79374e1078c9c9a571fd40678a1f19d7402431d863d15f62f644144a1f943e208266ec29705da43241794baf8d22414250fc7f5019e25b656692150f1b45543c649238db23e423c6cacd20be21023a9cd2b14951836408881715250e8e66e938a85b7067457082af83d2079412181c2819f033c53840f78d163b52067c0cf055e03dc4e882db143e48b406782af01ee274433c83371cfa29aa16dc6810cf21f9c3ef81950cca199c19b878d19d6248c5358d31041329bc1db860c81ef27440658753245a280c3a980cb032a193451f82090cea03dc75a88d916e2408436987090b8217ac879896d25762a4c51b927d1cdd03de84980cb16c61c2c38480f6841328fc3a980cb066e06540a18141026e2ebc20e8421074a2d141d19093149e29cc13881951ba619347ef86d30e121f243e682db09b237c439e869304113f7e2a388090b823f7c31880f69fbf20447ef508d920a15e27efc9eb16373d944cc496d92da1fb49cd47538196065432686650cce2c6c50140cb986a032c3a94b1b99d62f1c51f8b1b149d3c2649b91269637151c2e08a73102227ac1428f6516363462675c3e120ba3564019460f8bd2200a25bc27b220643da157ca03096e033c15789d1243e04946758e38855f0abc307886b97e22082307c82107864e8a157c681032a1934332866710d63bd434086771d020abc3078a529d0319e453542af8cee1bf43ff8c130b820abc3078a1c855f1f9433b8033055e27bc7cb899c90d719dc9d189d50c1f0abc01944b79406033c51f8e8120fe3a040ca864d0be619943338f09103e3f7c30784b713a1183e4e680330c1e0fc48db44b7824a33ac3078b91145a12dc6e1810514d5183e6758125051e0c9484390450c1e34743f9922f105632b44354fdf8be627440928ceb149e207c4f58a6f050a29b46e18a6b103604143068a2d1ac70cec6b14f97994632c463d4f099d02487a778cef112d93a067408f0910413d96142907d19453a067408f0997e22742740c1950cce19944e882b31d023bd60198ea387e2474a740ca7310224c326adcf0914b13566128883e819f033c5384d2f865a4722523ca4723a52f9e1a08f648d471c2c84642dd8f1e20e20c8ca1510962962090ca1b18ba266a067c121019e1a8c50f8a030fca19e434082dd0d4648b43268a3f032218c45f38a4e83230a8c53586fd032229b25f3cc37054648645358eb50dfa2f9c7518a93134227d496f8ca31962253a5f3ca850702483a351c2dd20fe0b7433c8821078629aa16ec6650cce1a8c16e4a1f986a3a3c71c4923876e294a351c68100660f8c41f87ab14d90ede655803285bb199c33282dd0cee19e4340803314d629b43b387ab24c620fa16ed21f147e199c332864d076e280c34086790cee0b7401987a723a6091453586fd1d0218763ed86a30fa90ede33b83c31c721e7c82c8761244e20fa16ec03323a60fc41db82dd14b10ede8e983f105464b1490782af14d50b7651189a113ea0ddc64d42afa4ea474a067c12105ba293c5018a3f019e374c157864d054617cc30e83b7245a207c61a8e8f14de29ac50f8d5b24a90ede13f8547054648649168c351d1e30c49128743115a220c4878b1f1cf602041db83ff1ab24a1453c8cc51375187651f80cf1ba60abc3268143028204dc1db8343245a30d46188421044e09d46ad861c876f09fc2a39219245a3a3c91288a7115a260c487892314de0edc7c0934f1071248e1958d591c31033e50182af0cca199c51f864d1246293c1a185471a5e30d440088030bd21c540198343100617a42e088010da630c43a18e8f186a0a8c1f18be704ca20fc067878b15be077c67b817908fa28c4517935f12522d2a697c547068609fc1518a6f14e600cc40883e3115a20fc48787ab11ca28b46ab8ee5229629aa655c3e32181248e33386650c9a0a8c4918e7f1bf200cc5f3cc311d1e30d41f1883f048e108420f834117120ea458681a909fe34bc588c61f19563f7a491d219149e09fc2a38923006644544d0883f15be1eac92d8a85115a299448789f51cf60cac5f349238a8e09fc1c08811115a1fac48788cb1cf602044cc803319463b844f58f7913690abe5018c370c9a0abc51f8cdd0c62390c527827f16222a4c4918a369623151c13f8811162118c61a185e91f2d0abe61b864d19ba28fc85a8a4f1d6a486413f864d0a8e266453a8a7314d6017c40b8d9507021fac443890f1196240473d82af1dea3cec0428631158947f638488d8a3373cec4d150b5949e266453989eb0702326a7c0c9a3194627da66ec6650cce1e369ca803285bb280c16e8121233619342f98a3f20fe1994333878d14de))) (q (ReplayFast.packedGroup 6 0x7e47478eb52459014600a876300a103b6694922c80a307e4076801500a239ac3d94051848604143238f93002a07e40828e2501da48b460286630cbe158482086fd212620043ff85af00a200343d9868d07ae09a47288c4b0fb6117c12693511a7221b2028c29f01ea00cc0289003022e40f2076c1f91cee389400a82432502083c32381050ac203b49a58131053a1fcc0b58da31f2504c66028561001a3e443f9813107b20f5c87341318ac200340988fd50146238c2df862109162f148af40ed802a301494085610dfa2004076840f07b20f5c69080330c9630a49824647802a191c3b1cd291ced191e712824303f200542b08e770c8e3e843b18e9f00191d8e331865f10b60f5c0194647802a15845d48e9f0c8e1d8c98b800c9cef38949164647802a158432392809c4b07e408280cb186a090c7478f929a7b0bec65f4105802a07e469b8105245903b600a85612082083c7b381310146238c2df8621001a03b47c884310c96142c35c4131805e00b4079800d0262082c27e886c9753216c07a83d907ae2ea401946478c9603b431084e1001904161a08c31072e42b46028afd1c4a09ac082424383f20f5432382970656005428b8e970ac2341c0b881bf048609241b98d390841209641290ac8c8f00540fc832b176e02841ea87af052e145c2b08e77124641e4019800d09b6122c310861901da4ae432585030a0e142c299895b0c8e09c438587dc92f3099c435c1bb03cd1cc6501925114310f0e2b086fd0d161d7c4bc87f30d76177415a895883f341fc43580151fde065432f907f1d4220841e181f91a5234f4398870b1f2534f62b0882b104e2b4c5ec810d0c3e1394004800b08820a8469e41f9802a3fbc0ca86630cbe41fc82c8afd0c1207e40194ea19daa3fbc83f8015204234a411e89d1147e29ac5018a19133226d4516933106ee0c5c75050418d1e4282801d36106e13e8634884e10f661e8c7d04fefa0fe33ac4104fb78fba1f4c12382729f23110421e8eca9dcb26d4373922a9aa300340518d509d97158495086209d3f0a747654e77865e248c3d94d9f868a2012660c4c1097e14042a14c77940628fc50c899913a20ddc62e4c718e0a0cec16d4c6594d629bc5168c6514d9305e08c807e95cf0cbc698461b8c4243d430d4941865e345a491c29707ce43323cdc2f705fe2692277c2f718e10f4611683ba871b026c60b4239a3ce3e4200ac015149d07d6210841b025f044c0a8410588460f647ea4015802a1fd406781f5020a04bc1488da3072208e41ed82b321060daa11cca3f025e005419b87f5019e0a441c882c3020a39ac6d18c3703ea29ac53a8a730cf208e41c68a6d06e21e543a4926b21fe18c4516423983ea29ac3fa80cf02b2151c00a812f1b4604146608d370472068c6158e43145a0094833438d9b3e420a11cc70916c504be08287f5019e25b41e88015020a30dc0fa879b147e202c71c854713a229ac53a8a6d14e63e4c4f587950e923f2c13e90ff0b823ea444187eb110e28b4467890f128e232c4808631128208e44cc84ef05f6022c651909516460e3411d85a5071604ba3cdca3f002a04141e891fd186e07d45358a73124628b21e8ca3f020a2b9c0fa8015186e1ee420087f5019e151c4e8815914d629d453989eb0cf209f44568887115e233c49b89291a6e26d492981850db60be43ce894903920b4c3cd83d104b92b9e3fa80cf002a0a5c1ea8c770ec64c7c19582ed11b22dc45d78709001a024c2f54105802a1fd406781051b460e4419b8ae707b62004735841b03b246ca573c015020a032c916410583ea00543fa80cf069e2b9c08283db10824dd441f864d0cca1e2c56f8ee51be249a451f854713a229ac5378a6d14e627ac87f83d304fa28b44da8fa91aae243c90c91c09be30f6c1cb90ad0c7633566b68824820b48b457381f5002a1fd406785f3103e30c41cb90ad1cfe2bf411391f7147e29ac5378dc31f2604141a08e25145a108c1ec8d5702a12b9e0fa80150fea033c7478df1002a287e747922c83eb00540fa9093002a07d419b87f5019e0a441c882c31b46067c6a58a1f178e0f6c80180c91d3d082626f8ae683eb1fd4067820912da00541048c350fea033c0fa8cd5147e3ad437e854713a229d45368a73136a494c4f5827d1f520be4467893720da48ac04586e713324e945164cd596fa00520fac6fd0d1607d407b875f19aa1aec73b8ed112aa414422d9173208200cc00683d925f939de37e8271274e312c3ee42098fea033c00a8a1f1cee4dd41ed883f1082199456f8ee516fa27440ac8cef04113b96195909c9cef00543fa80cf143e0f6c73b8d2b1f6e00ca50fc015129730d4916412586863b9200ac015024a2fc450f4125929604943fa80cf002a487c148839d105220ac6368afd1a3a088482091e0824b1fd4067812512da3fba82fcc0f242a4552660c2910d26081c660911d0f4200cc079837126ce405a605c54718153fbe00a886b024933063d182052239049600a8125243d159e2b384e119823fbc984929521ad41463b98cb88f0b008c0108784a02b00840cf8b3c9d3f3a7c4004fbd8cca3ef200ac01512971fd40678ed5129625b490f4fdf9e72082a76ac821078641fa74bc29705d5331e23f8cc69cf7207c4104e1394621b9c4dc40f78dfa03da695c66707de2102677c27d13d5) (q (ReplayFast.packedGroup 6 0xede1fa883b0276188430d800900161104678420d809a01dc1a483b70dfa20041a384ed07ea20ec10643b7809a01dc1a4878b26b2496c8c6855b1c7206246ad80330cce210400783bd02762004310861b05ea131422090b70fe629ec13d8945076e37ec51689991d4226d21dbc72114d90d2641e883f0cce0fd203bc04d076e4d648c68acd0f4e3a8c8e99377048a187437e870b1c72356c03b85e718120d2431a8541237e1d0c71c8a2d09ca27e44d589e1143640c44e344e594d626d45018c5513a101de02683b7231a2b3475187a726ee474c122861d0e161bf471c855b00ee1fcc13d8109145a293c23e89eb136a44dc5014109931e285450889ab1d42278203bd3590e161bf471c8d5b24b632b4084807709ca188c31a8541237e1d0c3bf8975104628641bd8a0289cb156c2c5859125da1ff4220800d09ca20346df4077995a4d6471c8d5b24b601dc31186350a8246fc3a1877f12ea274463e838910451dfe468873080ef156c2c892ed00ee11049d641098d5a04221dbc04d0efe20fc1f683b68eff01343bf85e7243e2a6e7a38d468eff094c126877f0f0a216e026921e8f0b156c31b937110563d1c7f985908eff013442d83b68c13178c38787fe876f222490f404d8f0a0e8c717855b009a19dc1db86651ed23094420883d1536003c1de878b0f5214ac5b188010ffe496c31090f705ea0d042f180db1e8630ec30489bf146e27d475089a08c1343dc4e88bf314050ede1db804d0fde0e8c73b8e2f00660f8c6558841107e32b4326866115be136c8818cf489b71c0c5b443b79cee156c1db86651ed2136a1dbc3b7009a1e141d18e771c5e3e3401983e30ace210441f80190c9a19843c5824720861824006868f15a2178c660926d0efd2b4638a8ad08c1301347178e7707460edc7c6803307c621043309043107e091c3c5864d0ace1e142ad868d1da21824568cb631da91e166f88c5a876f2b44026ce770ab61fcc0268007053a0edc019866509b720f429590ea876f39dc02683b70ab61fcc14e888902d20a4c14c8007074638bc1f18841107e159c32686610f16091c26d877f0ffe178c76a86bb0d7a1e147da858319fd136e7eb8076876f32ac7de8032809b156c3f98e77076e013426d8ba70cca3d8441e86351d4d2e9e2ad8e77076e1fcc02684db053e22240218ecf1b4e00241d18e2f0066186c1f1864d0cc220fc2b3878b048e1dfc3ff85e31daa39442c191f28eff156c5d392670efe04225d3c5910b1e3f5467144db995600cc3328ba6876f39dc2ad83b70cca003426d8f6921d50ede73b8e2f1f1a0edc7b34f919d4211f43f28b8c9f1b39dc61283e10656198441f8dcb26553d9e73b8e2f1ece00cc2b3c34107c6159c13288410842044c6fc4f678ab61fcc1d18e771c5e00cc1f1800d108220fc32686610f16091c76884910c122d8c1508df11daa11847284ed5987638e493f9269136a27ac65e89d1126e24ac66246098ab61c5471d92670c1216442c58fd70ffa4742768ce2f08b2178c5e391ca9d970f841958e189d4311f40d883050116422c8934e778cce3e32735d1b512d538964fe924913f6281450384512411385e4ff89fd2492277c7d3898c82a74dac0a94dd38a06150a6cdcb17206934ae016800d053e30a2665c21b041532d684183709857243c2d04c299fbe0dca5f4ca5b13ba27dc4a789a2978b11445148f3b13212ea691b8c9e96a7292c8cd8a5a965f07fc3b2873a9623008c6cd4a8d88a228a250fc9d304fa27b23efca4b147227744e089a3170a29fa0cac7df0329256e33d8ac080d301a44d0494b8d021c8a471c27d1c2d22ee2a38fa690b70a7c5f441899856062451747b394a228bc4f6931d136d1d8e4d589c7143a4d8c4f0464b9426285450890ff1435191e11581a68b5b292c52d89f713ba326c4d1456786824c02173c1110845090e7b8820f8e2a1ffa0cac7e31026290c65a89d481eb230466540ed803607a2065c27d212901a6424899e80a3296451b89a1137e10144fa4015802a014433081951ed201a49c393990ffd01a600a80510cc2065490f8661107a08e44208d2b07d642fc597852b1d95014600a80511a5248b407681f9002a01442ee806901962dc45f38f9281db07e400a80511a52252a028c069002a01440fc80ed1a6e301407a820f1f262d8c5e386d30b8228fc53a8a0313d626644da8a2d205a29aa107c1f901da00546028051032a198c32f832b041d03d600a81f901da301469b8c3700a2165475a86fd212620043ff82f516a503b6034801500a2065433181f90ac203b49168c31019639fc6028df901ea04c457e8b0d044e108c1a08f92826320ac1d488bb162103d6331865f16e223642d787151ef200ca076c94b03f101a600a81f91d1e03b40fc801500a20654331865f0ac203d412181311a6e30142b383371ba22d8c5e385ad006601a43f78295001a13844ad93090a120b9a034cbaf12d61e8c134800d00d235ec6fc8ebb049610822b3d0f700661e8c134861d0da6274451f899924a626d45168a6b030a22ca1eeca8d0ea229fa1e1c9dd221e276a121c05103f200540988d3707861bf47684131943e07e207ac1f91d1e005402881950cc6197c19580f502623014107c03303eb09a41ee81f4826300cc1ee87af1d8a00345d7869109c2159c6e98cff020b008c010878881eb) (ReplayFast.packedGroup 6 0x2ac132886a9833002c0c78ae1183200cc6758489217135069788457168a009c1358d409deb2d1493d80269d1f14e425e42b7856e0cfc2f480bf0bbe030c7478b93083a0f941f080ab1dab0a5461192109d1f0adc19f80c30bd20e9c73f921104e2309c6d28bf907ca2f2273fc70d24210ade19f80bf0bd20adc1648daf874e493215bc33f0bd202fc2ef8e8f1cfe49345a28c2319320a54055813f0e22076415b8dae9d1f1fbc6f64e7f8bd249340c78e7f001a177c05f833f002e0e9c6118c990fe202ac09f871103b20adc8f54e7f817e17a419f82951bdb308c9264daf8bbe063c0ce80bf0186179419f8017168a35041388daf097a11c40048fbb015536be2ef8543005e36bc0558295251936be147928c9a8334740f3841905d2070a68ec031005a09940f38bc90831306e19f80171b0a130425f814f0a022a465a291db004d0ade19f8017056e025424484870132003460d8032856f0cfc00b82b703ce27640b28a9118621f2c04981bb006612146754c31838600c40168c3095230a5414781c3005a02aa15bc33f002e324c5488295051e0a4c15780ab056e04fc0a6841c952309c419f8c23152133fe9b48a5a99d70034055818f03720792625c04d22f130d628487dd152130c62498bf1801202aa587c3e308412bae19b8e00954701d419e85e722ba0362120c273048209141b54a47953a1ae40188247148e1f4a54ec6b91b121f74523c4ad1895216e2a48a6890b31fc4754484d861a0e243138b2a8ef701343a081731bda44cc018802d22f101262db85bb0cd219ac024800d00661eac6d746f78d163d7435f819f032e44e4333c4fd004d19960268aea8cc3213453a42db802e1c1c16d45279496444453f43b793c2286c4c782851da90e8e8c98f22819f0f8c20d404d809a00541d180cf076e417c90843b7819e2c3c42c43a3819e0e8c06788591d1e291c58340cf809a033c330883d1082094c29380332282485400a83db160d033e0268015019e216a12cc14d26fd04c69ca9210819f013400a80cf0cce30dc0678667184a19941f0883f0f622a8c1238131186a0edc56f8259186239fc6e5832908360bac7628b89161a33fc26a800c8ccf0edc58392151de90ede3338d40819f013400a83b7186e0edc61a877b19d6013406790e926ea1bdc45a83a710522bf411392f7116a18ec57e8e7f1a3a0e9c9ba8c35009a20f485f92a50a5643ac3f88ae5259e45da3bdcceb009a0edc0678667186a43a458783e30dee22d41d3882915fa089c97b46f793d6274417e86f6876f01348748ceb160e2fc43bd80cf001e2a7437b83b71e1b1e9c41e477b960e2fc402690e919d6199433380330f4e474c06782451e1a1dec3b891bf0faa1bfc2a04f0d953a1bde51f8a6d14d6274437b895f1e4533ae6758f690cca199c551803299d7013400a8ceb160d3c1e88391e09dab285450e8b230cf63d2a768c9150b49186e079861a9d9f0a441614ea78ba626625bac0991efd149e2b0813f0276149c5ba4e7793d637ec16a41b58f2606d267ac9d902ca070a11dc677115900ae440887d10c600ac046823a98e701949654bf3833a1b02466c21d04150ede5818bf118e61fb442083b7107906d60da90608a330a3c04b88cc805700ac42e808d0a311bde5278a0314d6151c67a46f58dea1bdc4d64a899b822a245f98a789b83370478689bc957728fc55d8a6a9be300246f84dfb940627ac1df8a189be3121c8a14dbf8dba29ba550c3031541291e3d58a469b33106c2109173168a08b41dcc113077104c65518c3507c6199c332924520c62b7c12382f1186239fc9a18131161a107a551c3e3072e2a8c4154d5b8dc628b269fd0fb139933ee16f8a0299eb19ec9af4cf194da29ac4e88f0313692a8e57e860b1545338e51f8a2d11ca293a632cc65147d1dfe51f8c91149d0e8e65592d2818f107c063841a809b1dfc9ac804d074532b67ea841e8a4f149c3104c7d8bca3c6262dc01703c531563ba9202837b0fc40de829905e525e6196801712f11dfe3bf804d242238b45834bf38de226ea5d3c34b03c12da638391868a4f149c21c861a966b47a409d884495a30cfc6cc4a7b832e40420bac1750fe525b6527860714d5233619182ec90b748441d1c3a325a520ee136819903d1203600e80d08f1b1b5c3718a2e8eff013490891f1009a4b1c3bf804d2422316c413882b26e231b4783477f809a4b1c0269211215a2c1a078c0f10c350b7e4f582df14311d9627f882c8e23053467d46ad92c62ddc78144ed8cf6315224fc2991669101633c827d224e061446643f58d1644aa150c00900160a846e6423980ce163a03bc5e316f1013603b83f5047201321fac889009b013442d43498bce0d1a133ceeb08821cf2026c077242a46343cf8c0f0cce0134385861d04ce00ca026c96d00ee1e7c41f8c0f0cce485469f8077181e199c8c68f110f3e20fc2029215009a156c1a4824b048a3aec3a187651af64594220849f0b16179c87b83f51d0204221faca6b0cf20fd4272910487eb27fc4ef89a913f60fd44c644419dd61ab43a0420d8bce3dc203bc0770cca1c440269215243d01de03b820d0f62455441e420d92da101410685e70ffe4d6403b915508f510169c38e5a841b01dc10691cd09d9083603b878d04190fd675087e90809083603b804d0ab60d2410682b309da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365c6fcc637002935e61ce88291056142c6728291000e36cc57980271af201048854db3804204647e84d97873a20a4415850b19ca0a447e982211652009c783811902ce3f42660ce0519813396148839d105220ac5b58ba50efa043c883819703ed1b3e19b8b59074e22d436783a716b20cdc8438953974a21763598f7c8d9f1b3c20e8841022a37e2367c3e507c63f54211822704e91b2e65590c30b3b3ffc019438f8de24b7210cc2ad0552040c10c838e8793004409642d1860e06c485442359032254a119c7670d163b4a095c30712be2b0c0d88e0907920f2c142890d16be49cc2ce408d92be2b0c0d8830712ca2c8437286cb0fce0b5c169812b0d061b3c0d6890d10de0b44045808d1ea2217411982348f7b19e46464793957e20b236ecb5f0dba153c630847d19ca194c3c941c9915e24dc0e487bd20c1364e13f91809a1b34343674b8f8e162e3a6b0c1b105f209f40458f91196241b22b9c57305592cc62c785071a691e4e0468b310d9e1b343c98e6699a30a3c77e4c1b916a2d646368c1a82a70cf41478cd10a2e04d40a945c793ee296c52589a3144a283c2e38f969a3b45ec2c64d0b89921e5c3904cf5961a046c34886bf0a0e10cc7a4802699d715742308591161a1afa1ccc333073114563cf8fac8007203c0018039208e3c4c28a84ce90b315646d386710fe64bac00684610dee216265cc0210c9132d60f7835098f728644f5899918f6280a01fc96b007e39aa657c623009a460c25248ff91fe1282653ca3f157610442bb4c81852240241ce882917b2441c0878cb49893293c2a38a3e986b29444d889e714523a143798d9695bf3a34026886b95be21ac51d4c319d16398497d4191907219440c84bc99b66293203cc079023220ba5bcce5b1a522cea56fc86b1a1522867308e08816f228405b41bb83763122548cf3921960db243cc6890a35028e2ec84c101461bba41dc9d1143227ac1e384ee8faf204c40a8a608ecb4c0c01346ef8bb2156437747118bb215643048e5b10060834382833b065e130405186ef9e2a2cfa051c5d90ab2028c344c02f02822fac8ca40a38a36028c2c680090c7e11b233ac70b1cb513062ac858f239600fc0048b3f267a16ea11cc5e70abe08e2258c09b24b1120e0cf8026815f09f44948933158621cc465906d039602bc1564427884e120a252d0db14e5104651685d11331074617e827d0dde401a0ccc6891159031e0a082b6812b455c8a74093804e2e9465c40658fae02542f2833f002e031c1d380930962129c0e88a91004e01940648199201a104477a932f1e4907461d3833f03a2308c99a8295001a076427e876483a30194208800d01920e9c19f81d105821fbc3f88e1483b31fbc3f8844283a307642114093818e1f5c04a85e5067e005c0e8826b04ca009c0498065082200342528457194e12f421d87f3051e0ae41574093874e024c19f80171846358499a8295029a121400641d1818e0e9c19f801703ce074464c8879036d07463eb89d90332009c0c7833f002e079c06383a7012a01940648b431a3a074424244a5874e140c282882c890b115c01984851d1d031e04a85e90126031c25384a5242209c49268b99195e06da0e8c1d10cea070a063c095107603243eb8711018e00c42f48e7f098206dc4ec82bf190120ee3eb8711018e00c404a85e901260cfc00b8a911cfe130429c81b7097a2e6461a47d781260cfc037814f1ac11c460498017067e0534068802d012a17a473f84c113b206dc15f867587be1c42260c271242106de19f801719ea079a063c0950bd20cfc00b80c700ca00cc54882651cfe079c56f92110a7e1f5c28484bc818f02542f48e7f002e0cfc0db80950bd2484419f80171076009c00b853f097a115c0064095812a30c40498ad1002e0cfc06a84c1029a06dc0198f7904ca0abc0f382bf1792031a260cd57012a024c00b833f01aa019473f9211067e005c138853d03ce27642608165090a00320dbc18f036e00ca337c065001910f62438485056f19bc0268674812b02540498017067e0354032807316f210440068ad1029a12140198265087a10ec15b8bc903be0ae43f942b781262b4400b833f01aa01940398b79082200340a68485006609941d380c6812b005c19f809301aa01940398b79082200341d38095004e0664806826b249e070c12780c6812b115c25f84bb0e1a14e48dd85031059024e15b80950e1e1994049892116f233ac1d388b51a8320a460dc50b0c89306633485b696f30cfc0378437829e3612049c095056e0cfc00b8b7901260a3c60c8c1b00de02e467583a7082210dc978819903b2009c20c8457237a12146c94ceb812a30c63878e7e98372de404a870f0e1a32649084c19856e0cfc03991610b1e4a3428391e496f30254387870d056e0cfc00b8b79204e02ac05c8ed496f30254387870d067e053409f9211074e1072435c5490a8e2932208c18f05260e9c9144095856e0cfc00b8095005e026404b814d254641dc208800b2175104615b833f012a05346c28097002e04fc15782bf0839025615b833f002e21ac6c28c1b16f2025401984891c0a12142978ceb000e0a540498c230386079c20888432499025615b8c1b067e005c13289d903ce063c0dd8c31012a4b42435c2b7067e005c039806500de02e460c92f11a8212fc24284870066) (ReplayFast.packedGroup 6 0x1a2c39f8fdd12aa2bec04189248edb1db44138233962e141c1194ba79da225421fac5e307e92a4e3d087a300652a3e7a489dc87fb00bc1fe44a994fe27dc4e083f785f22422168c70d174d0a7e3af87610e860ef43c587a30e561e843e187c70e521e7c019813b026a3ef47e984a9152629f44fa82d113b62a3c1fb8a231f1a0dc417b81c30c8e0a7c484800d137e36d40f04a8f93b627d453e8135077a108c17a8909137e40641a08a8e921309f46628c0d16390b4633c89f5152612cc1fb8a0d172626fc36d8cbd1642108c19b88d305a22a3a259c29106e112a63cf87610ebe1e8c3d080331f7a3f4c09a87c70f861e2c3a183bd095229fc4fb867909660bd47f483f7141e0a147f78b9313821b6c4844fef941e0fdc4fb8a7f13ba40c44e0834124993fa63b0875f0f461cac3e187c70f3e1e84019813b026a1ca47de8fd309660bd453f874307b23e341b88a25038609ec148829f0c8e27740068389124e27046dacff903c61ffa259c423096512a63cf87611af61d7c39487a30f4200cc7de8fd3026a050c09d87c70f861cac6da83f71f1a0dc40e187f105220a7c3108647001a12a4259c8011ff112a67fc87ff03c60d1c2f380cd0c8604720f1c34503c6006c25484b303b136d609a87c70e860ef41ec84231fd243dc7f78a6b05ea36d41a0924a9b6b1e2c3a189b50db619e46da92650702249a6dac937127e230c46b8b1d1b693fbe17a8a0513be27144238a0b06820d0c87889a9131a1b6c66281b1015d3fa63e3813508460cdc9254fdf850a3d2c7044fbd8f863ef27e9c3df10413ef69268821081220027d3c7ed0e7614ac39f44ff8e761d0427f84e2846f30144cc8d37136a34a451689d1046e3e9600a8a3f14ba15245c24237980a266469b89b513a20c440c28d29145a00442ec8b710982494c22282369e831044694921896270c9c5db4ab58a0e163a4c0c3e71f4925f62f3833d00e6035241dc5e71c7d10be51f8a03079f27ac142922082c3345c00d40879ba63d02041c981002a190c6bc862301060f3c810870b010e21ac51f8a5d13a227ac527827d0caa355c5168ce31236243c53582351daa29b2043ca3f0e161ffc2e0880105ea08c47b98d6d2042297450c8f3113a227ac4cc8a750a9209f41e38fdf120225f456188e9110e20e441d8f77010e17f40b0823f085d0f3e00a8643162628fc7e98d6d156a26046bc862314ba27444f58549065e2b9c7ef8803120e2c7c63283cf07d641fa589cab5147e020c31189eb149e2e445738a2d123629aa55aca3f010600543218d790c462ad47b9886b1aae3dcc52e89d114de293c516827d08fa246c36f90d114d62c4c5364ab5947e00543218d790c462ad46b68fd314ba3cc44e88a2d0a9209f49108fdf14d6240438288871daa3e6e3408a6c96271c147234ab5947e020c00a86431af2188c43586548f5f2c4c670465798da20a232ac9d1149e266479d8ab51f4d0f3e14b907905da1ebc2d5800d0d22341a041ca3f0c9a00543218d790c46020c41e938f1082094c1de83ef00662c0c3d483cf10d6297479889d113d629bc5368a4f04fa1a043f5888311ae2c844a78f6f1332355c51643cf9ada3f4c1e784ef8a9229721e7c3cf10e2274452e8f3113d629b413e8f9a879f3f7c4e8408394ea00543218e0b1fa635b44c08d790c4629742a486570caa205450c89d11f7a27ac1e382f704fa3f7c4808ac310a213bc53791fb1332020c1e74fdf8af215dc02f8abb1bc626627e9cd6d0b823dc42084fbd9302408483f4d6d8e1e2d9a4c0c01514ba00543218d79147e359428583971ada0ef41ed83d50682191408a842304e21d0c2a48a7514de3cc44e889eb0f1e09f47de88391306260445382350cf229b45b58a6a9f7b15241a086231c16345c6028a2d082234c41bc8a6a9f77272447289cc99ab45cc66a4fb58c7200527d5c36d2472043c013406b80d6003269ec27d1a793e8651289f713820d345074f93935e290433c86db0d3d3e4614783251f9a00b409f81bf20b92a2e2f087fd0bb2428c14790451f9a1ad42d58a8a8c5f15242e88e4d0aee18bc02e80571f553e3610393649cab1a0c72a4b698abe157400687ed08ce2da2753cea714e13e063f88fe897ab39343138bd49eff0f641b54f7d87b200ca7b3c9a3061227da4cfc9f10612267a679c14319e51d961998e01168a1d926f4c7f10fde01342738de9107917be2c985910ab217ba074c0e90c3d3d368b983d9083d3bfe52589c1134627743ef8311225d2dde02f85d1030a0be413e8cbf16ee3bfa7a4cadf14b62d4c55a8f809a77205c40e8a5b009a2932676c8311a76382c5278a3f13d62864676899898b726544d88a2914762e145284ba798b62e9a66fc5cd19bd3d1e4ff828513cd145e19185169e331bfc8954f15857e20ba788c7f525a53c1e6818b2705a10b6e19c82da972f0cfc5cb4efd8a9e2ffa77bc3db10493bd63678b6284f3194413c4ed58d161d9c41386b90a0e3d32769cc5d01962782747cadf110e23040908a151d1626aa090c2a306ee0aa409092411f713a3650b8ef713653a2e1518a1b142606142a38bad276904860908a409d0b4a4441f85311081399e594858122ed3986284858a87fb00c41fe4d9788a226420fbc291073a0dc40fb8021004a088432290808f5b162c2c685090f5935e61ce882b1af2)) (q (ReplayFast.packedGroup 6 0x20ac1d590092042049c6188761244a200417a91fb230643dc0eb93590cea382c71c89eb1406229c3f5898311ae2fa44ae93aa824f1ffc2e0880105ea47ec03e9183201240842098bd91056346c1d583750eee1d843a181d7009a08c4742861d024e147c8c6878b1c7209042a289eb140605741de9357077e210450e8a150c9a2992120c5911fca40cc578415d940e43dc45387eb076e3f7c46e894511ae321c1a9835127562f240ae872103da315a093c83104622b7c02681d71c7243dc503853c80fb104c3bc8b2900fa1f1c0938231107e20f428f8801081e091415b827301064084742412780fa104c3bc8b2915fa1f14093808304e240843ff8a6123f617042e3412783ae104c3b0877915fa1f14594807d17b2043c5868743024e298431182410ffe271471c886b0fae27745348a8710322d4a3ebce3910d61f5c456893716a6274c4ea89a513861b6c6814b5394d6220c58f8b531f723e4a5a9c95110e2220c58f85c11e7635242288cc5130e17a44d649c594b6273451d89b114a2279c7388a52848309ec87b824106da103c40047c5882601f43bc8b2915fa075c3b087431a52200453087c5065634dc207882521ee0624818479d939645f43ce47c58ffe170453088011a52104c3bc8b2915fa1d8453a87c50ffe17845308801024e0d1a3e2c7d70c46020c19790f711c901f6209877916522bf43b0862310021ffc2e08a6100fa47ec041832f1a6e43dc50387c50b8e1774472c1d714d629745368a3f157619ec2a48d488b8f21ac70589c519da171a3e2c4130ec21de457e8b2903ae01f40418a0714c2200419790f71a6e47ec418823115be38e429ec7eb119631da28fc83f028620f203eca610ffe170440081d7082614f411888e500fa468c28f861d80660adc786451f8ef22ca441887611c720bd45ec8115021e2bf458686230e86147c1a38bcf07e6281c420883f0c9a1e2c3e2861d15af274c3b18a048c3b281c501801915be18743b189d5134a273c36d8e2119ee24a423a8ad71bb11d8e13f8e8e8c3b27344d88fc71429147e1f2841e80fb14f4472823114c21ffc2e0880108261de459481d70ec22c343118bd90e8617ac1a183310c3a1e9c019807d13da27944f390f913c501f611881d71652188c03e818915fa09f43b1851f0f3b29041fb89ae8a3f20c456f8e390c461e7442083ef140e22b46a48a6b119e147a3cec64d028605cc3ce48e59b162c0a3cec1891c72281c4568e25119e243c61a88e504c51d8e5948afd077a474c41f878b0c960efc0b98a071c4905ce0878fe706da05cc105453d88261d840eb8e3914c21ffc2e088010ef22ca457e86230e86049c29e81890f3a0d0c2f0886b1c16256c03e8a3f0fae27ac13e91cf151e0f1c3b14a8f9c7244248e78d4908a2383a3cec801068e1ffc2f58237846e29aa29ec76103ae38e43ff88010ef22ca45ec811515fa2c3431187770e8617742f4886b1c162d4c00c8347151e1f5c20f93511e9a0ef4019853d0fb61e2c2979109097a09ec81b90491879049e209876103ae38e453087ff0b821de45948afd0c461d0c70f8fa50bba2d4c3eb89d116a629ac43589b51c1633144948b51121a23a4443879d05020a0c52785a10b463d4474d81270bfe265a5a9c9dd138229fc9ae8b52a06329ac699ca6d14ba28b46998a3e9f4b29ac4e889b5145a3e944cc4e178fbe1f5c71c8e169b6727ec1bc89fc9a8b050c41f4c398bba2a7653689d1136a28b45358a1909da280a4adc9c114fe292c5438c3912b529863ff880108261de45948afd03ae1d845868bd90e862d8c1928d790566304c6d9883104622b7c54e8a071c723512503d18f140e20745304db38b82188c9128e391b66177481a903104f6441c0bc81891c7228fc535869f1a1e24a42288ac304c540d62778a3e90b7216c52550319c72489470bc95110e2329a6d9c86b153a351613d87eb1583235c3984a9da20e36cc0b59096951f38e491290f7114e25443f58983122a235c54786310e612a3e912921913d6385c9938a8f12bb0f3494745ad938229fc52585ad0db619e43188ac0901b20342f544ad938627b44ae89a68827209c414811b0ffe104c0138b89044a14942f18e45009a07e2209c80102360094690863f0a06104c7db808305660ec20ebc6fd0ee212b440088271052046c1128413004e141c2818d4503ae3eda4e2c9dd1312271c4e789c5139a270c3288f96895b1dc437e87dd0ffe209c4148d210236149401384ad04523512523ca9d148e1aea0fac02d03e9409e37f9050961f09a45874fab8a162c347d55019984a1f2c808cf49107d403600381be8d9b09a48fc415f8d0a22b40af86cc9b2f365c4c94d419a8220aa32bc3af0cad358e1d38e1b16b22bcc3b78d629c7b430c8628d2499eb022c1828ca3196238f23b6c76d19e9217642e8f5c9d7301bc75c4079857e01e27ffc56b0ce13fe63828c929b7b1a9c67e42e7874e2f643bc87cd05ce36f27f9c76116b139164138e4510513fbe010864483431a3c0d04a47948e088c1394b27964e495a7f4c82910562e9435991069fa701bc19182c28def33943b3900516d62d3c08d86f69f7b210441f91e91e9314c415b4ee38dfa4292720c68b0ebe3902768c1111b6b1074211824504e9358e08c83371ac636f267ac68b0ece2dac413811b004e08a467a8ee2924b) (q (ReplayFast.packedGroup 6 0x149e2a78a5c880b45b42a2853d00fa1c24385801d0da6075c5d185270bce192c25489850a9e018452f8a2b1366273c4f4859905f21012325c5e700fa075c603880300c2193459f8b7f017a16342c7863f1e09149e03e870903ae1b4c385916d174614f420b84a917ee028a254ca1514a228a44f389b113fe0d3424c8bf71399105e3f487e50a9e28ac4d989971d4227a2169c0611746018413e82d300fa1bcc29e870903ae105c3118e1b078e1e7220bc1d700fa1c2429e826304fa0b4c03086f30f8a390c325870b0a4e36cc20b84a91c3a386c3d947c58d321f1451c867514b51f161e68a028d3345f4525452784fa149c71489ae8a4f390c13e879d16f61a648f68e0d0a4d1e764878ce2882f075c03e86d30e161c2429e826304fa0b4c03086f31c86188c3eb864b1b6638743e28d8f1c8a0dd428185ad0f3a0f3420b82f9135a43e44d844179b1e0dd413e807d0e121c2c00e8eed05aa2cac744808100a63a0c1a180d1082e053454987d88faf1d0c3b08db3140e1f1664283cd0f672a3c3ce46f38a7a01f4384870b03ae42b46b286230ec21f346c883431c2d192e03e88d5122a1c2467142d384fa018429e807d0e16075c1188ba31dee21ac16988cf078e1d843cf8c0f1b1e20fc28f82b70a520ea489a43c79c72281c45642d380c201f4385827d04c60f1c1de82d305f226d2169c27d24a60b4a256c76122690f1e118853d174621ac03e870b1dee1c240eb8841107e14c415b87c30f921e7c09b88271c72281c2108623110e0bd41a1890118b62a945e28ba884c7075c535406183ae29ac0eb807d0e161c24030823104c6207c25689d1078e26ac4f081b105f222844fc821722da4c8a1e3c4ad13a227ac03e870b21de0184118870903ae207c1e389c11f420d348b6852715f10f1e13e83c7163a01f4279c70b136912b64e888cf125619e40eb807d0da61c2c38480610462098c1c284f3095a269c87b818522da2d344f2438591a62c8443788cf125619e44d589e10362449c0c282f9070a072a256c8cf118624ac0eb807d0e161c24030823104c643bc27989a7095a332466244f380fa1c2c36989b50933234c590886f119e24ac33c81b1224e0614902838589323ada131ca2f139226b450889e3147209f40c282f903620f1c7bb8909119e1d0c4618ca11051018629e807d0e121c2c0eb806122da43dc1c28a2f145227ec51582630a9e207433c8f4a870b075c535806122da01f4385838513fe273450a89e71a1226c21c2c06122da01f429e870b070a27844e189a713be27a42a7881d1b250e1603e870b00c245b41c2847d0cf2449c4da4385958224fa030ca3f00fa1c24516864b2012188c03e87091c861c2c36981d70de6274c50f89b714a227b450d938d05f211f44878913122e302c5bd88c311e62c8446b806109e60e149cf87b28de7192c804862300fa1c24721834f0a7a21ac385881f08a247b4480890d1aaa31847dd82171361192e29e886b00fa1c2438581d721ee192c37989fd13fe19d44fd46f390d6151c3798a2b0ec720742e34547947a20742a346f390d6192c87b86790cea34fc50a46758b8619e423e891b1a32188c82c8a068c9729045028a51145e170c9c18cb118c118264ee8a7f141e28944e08e1d1b2517d652889ff139a28546c989b08b8f28bc4e489fb135a364c5084547948227f44d789cb1b26284a29ed359002913b64e189a713ca262c5c289e2832b06544f4440f89da103a12bc01104ad13b64f58a030a9238e46188413a4a63f7a207c18914d2297c51589b3132e280451e902d13d107e64da89d116ee28b20caca5f145626cc4e7899716ee28f20aecb1f1699049e62d89cc80fb075c209876117b201f4804918310560eac09388010ffe0bd40ae81950bba17a40fc8831244a29ac29e8a4f081e29ac50189d1147e09fc2a38bad2481103e4e389ab142a27e413f8e8a876f00bc01687b683f3049c03e91831002104c5ec882b07561ffc0ca85e90bba057417a90090ec21d0c0eb81f9009a281c71c8ad71432280c4e88fc7136907e691289dd14fe2a1c507867b0ec506560ae87ff10020bd4093841317b201f441583ab230640243b0874303ae06540fc85e106622b7c1db89dd14fe2a1c5078a25147213b44e043b7a1ee075c0268e85140e187428f878b1c7206243258883115a27ac7128b21119e0efc82687b304c643fc5b241f98bd608c453a41958ffe049c2098bd900fa20ac1d5918320121d843a181d71872200417a807d10560dd48c1812708261d840eb815d032a20c45ec83ab20121d0c1db833114d643dc29e81f9081e221c4e489fb135a38ac50841f983f221aa29ec67b14d9103e4da8a3f0de64a2a1dbc15d0cb909064d4827f13490576093807d1002104c5ec882b07561ffc2f182f50ec21d0c0eb8a6b1c7226d48c189d110560dd48048185140634447e388c714222c7c379869e824f4084209807d1056346c8c190090eee075c0ae8545024e1824120412782ba104c5ec807d10560eac8049021024e1d8491287ff0b8247ec8c190f703f2171c69483b711ca17d452e43b780fa40248c1841317b220ac1d5902123f6049c618815d0ec207e491283b721ee260c4628c76876f48fc42d415d88262f6403e882b0756402481081270ec248948fd918303ae057471c90f70a7905762098bd900fa) (ReplayFast.packedGroup 6 0xbe405f8997131a042640e8d931746042205fc1b100223a840e589ff1a7621cc3f540a180f201f4384870b03ae274c4db8a2f148227b44cd80a31ac2294203cc0a1024e01f403c81210ada101429e87090e16075c13181f9180a0d0c7058e43017e3594414882721ee0dd431185ad13d638341699221139107e613180a100f204842b6840500fa1c243858f4109da07e487b827d215a35944e48623221907e60eb807d0e161c2420280a104c619e4093856d0fbe01e429e8195102a048445681f9126e188c70d8ee5145907e60eb807d0e12101405081270e1615b43ef80790a7a065440a8f4103f1028603e81210e16075c3d9409785da0bac8068dca80f301f4090832b017e209c5b8856d0a7a1c2c04b823d03ea391458b850300f238642d780a10b6200cc7ea85330f92108203cc1d700fa1c242028097047a049c385856d02420cac85380790fbe14f405f8d651c1a209c3118b710b820f7c10b8a931c724cc40fccabb1a9102fe3bb87cd17122d8204bc53d0ada04842cc832b16e2049c03e87091c1619b42f581f9048202fc061809719321b340198257042e1ddc3e68b890845095e090832b0d9a01f45b885c10ada101429e87090e16075c412841d08422e243e887cd162e209c43b85330c4638e45038475091e002c0df84b7239e35248d38a8c848307e4090832b0ada14f403e870b0482209c72282170a062bd470c424182422dc403e87090ada17ac5ec814f00fa1f34090832b0ada1c24385801d1e16346c2114217824215b429e8829104e39142058d2c83f304845b8807d0e1215b42f5853d024e382c2e0832b080a1c2c00e81d70f161f0c3e48b591aca20a4413862303f2071c3d08e39140e256c10b8e19077a103441c8f0b1306014c84642178b8202040618421077a442441c905b266507e612982510d9a030c17841c78066025c1ef8e18824f048403e870b04624e540938c251f5a3b2c3d280c6824f048403e870b03ae071c1a182e700fa1c2c0908ef70a7a4e5409380330f4a20fc2b68599160614a42568a07093a08c4384864d080a43dc45689eb121e0b4c7dd41c780fa1c2c0908ef70a7a4e5409380330f4a20fc2b68599160614a4256852304621c2436985eb10062f1c8b890f704c61d0c6994127846201f438581211dee15b4202853d0e12147c1f287c30f921e7c4208e43093a2d644138a07026e43dc3118263084227ac6a4834303f2365a090c56d080a14f40eb8217046209040e3825702423a1424c8caf1e82127430e8a6b0a3e11443c5879f0aee281c2174121842e3a8c9bc821704ae071c12082310ada101429e807d0e121c2c36981d70c9a17ac5cf8121024d095e0e38241042e08c42b6840500fa1c2438586d303ae32047a085eb093a049c4018347271e0fac326883f0f1640e20e3c217046201f438581d7038e320412b80610c9a103e4208b0307de18720e3c241042e08c42b684050a7a01f4384870b03ae103c24c8e43093a19d43b08a07038d19d629e851990522b4c72241c7838e17d224ec53d03ae19dc71c90590ec21e7c39c84fd1c89071e75186d308fa12743c5883d0c9a34640e389d304fe281224ec6d3207219349bc44998462101429e807d0e161b4c0eb806121ee193441e8c0f0f1638e45038bff0be9103e1208217046215b4202853d00fa1c240eb8caf081e390c742861d0a3e1e2c3cf8e39140e29ac2288577085f35247a3890116a2181a1dfc3bf1fbd103e6019183067a08c429e807d0e160a3c751919d04e6391428187d90f4a18749cb851884af4e3c198829707d60bb40a091a0848301f43848a2c842f01f43848a2d042e14f452e42178ada085c03e870b03ae12641208257064a2e7c1479045214e39ac0b5816516b616ac3f94257842e35e461884990ada098c228807d0e163d042078a251382283c4d189f71b76095a207c56d09323d0410b826308a235e403e870b0da6103c4d589e113f2320c4c7440f842e35e429e8e0d0ada12647a0807d04c61014384870b03ae36ec20790050c4610ba120c499042e098c202853d00fa1c2438586d3093a382c120449d8ada296c4e089a320023b2433c832511e24114495935a8933085c1318d79080a14f403e87090da6301c24c8e0b0482296c4fb8a0f050a19d2120c56d1c86090224cc07d042e301c13184050a7a1b4c5cf85c11c1629d4120ca4f0cf211f448d82790c464014536421783ae29ac03e870b136a101410b8241047a27441c2cb851331090629e8a5d14ea01f4202853d0e12075c12090091c16188c535856d1c8611442bb8901121a338a120c81500fa101429e870b0da6075c2fa8651038e29aa090c5c30ada318448788c3038e274c502899b143609fc1868120838f170c6308913164223cc487892b08fa114433c867517a212745a681c70481085e03e870b0da6075c40f8499143626ac4f089c708a206c417c83851142085a24cc1d714d627ac4e8807d0e16114436981d7103e26d413e879b036212641a68f7715f11f1652f89b313d229a450b89cf04fa06c417f84991eed1ece19b82e7874e0b9c41444058a7a101481a479d8ec21cea379c9b30a9226ba2ccc025004219149aa407999320a3c1738079127510165d184050b3217642a281d700fa1c2471a8b9f098245b440182e18dde0b8462887f315a640ca2ccc53d149e)))) (q (q (ReplayFast.packedGroup 6 0xb86211841b026a3f52169c01504ae2222131c2d3009a202c91282579bf2005454d882b0bce2bec6cd8784849f379412b8a84846f42b46b283db0a163352118d16f16521df48054047852e0fac9c7883f0a6247a43d89153049a3ccc1b983a1008e03e20edc9a51f0a27520cac24f038104860908aab0fe20cc40ca838d003906562f085590aca0cc425841219556158c2ac81db14de08c40ca8a75147e10444e8899900be3ca411b87f10a8a48b4131812102c229b4120868106562dc42d58bb705de280c0d58d95126e2b72131ca3f157629ac2bd86791202318c44387431aca4cc2090c705024108de0ed819520fd076e0ca8061104227442ac82371d6a158c3f686fd16f205e469b8a3f133228b44da89eb24a61b9c13e88b283af26d45c28a6a80d301a44d14149829218a4445889c832b15142b0855903ae076c1de819504c63e541f58e3d0cd2146441e87430f1628645038a3f13a2104452e8a6d14064cc4170868118ee231c460894710ea1c84173c5fb25250b8650c899914064cc41bb805f17023172131c55903ae15840ca8061147e2744131810905c20bc404188270e8627ac13e82e685e3018451f90f70a321d0c173ca5d145a29bc53586df0cf23cba170c56103b60b4c8618ab91406207452e42d382b2281a131c1d7032a01844e8854503b60d1c400871502c2098c94881590481098e03081d703b605847cc90bf0b5220f20cac5610ab2075c0ed8263125e3e5455c82770b820654385880105ea28fc539899914060b4c52e419584ee17041a388010dfa06545398a3f133228645018dbb05a73c844e842778ffe31a4401426383ae487a12bc81914cd08c636986df1876438c0908a2e83b73454420823103ae2aac3f887ed0b5219ac019883f0ffe200c6f981db068d09064f589b514da3c6c53742318aca158c420866b0cd22ce4992421394d629b43a28a6e83af075c2b0854514ba27444f58f3104fa084c6a78cab272a159c10bca6d14de3e144da421383ae27ac13e856114ba3cc42ac8545107a21047b4911514061e948618a6f14da1a047c2935f136a24a45be8c6483af2dc42d48c248317018483f416182121bac093c6f70ed9042638887051b3e0424346818b0036058409387670b9e1ae422f84331249062e2b1800b0012345c2ee8487065e16dc2dd81411aa105863888a3f0e220054277818b00c21c443828d9f16fa0054084868d0036049c53686810822158c5378999143229746e18a2d13a2017c1868f310dbe15ec22286bd0d7205e43a18161118e2c844a38721098a381c221418b80c21c443828d9f16fa0054084868d0036049c53686810ac6071434b8901121621844658a6f1332286452e8dc313a20c34798816102f21aec3a18ba512961c84109815b031622a407f84c7110105864e88d3d197e27ac6839330824f1c14638833b19a1048634791dc82132b9c382871116fa04240d58d9f024202fc4f589d104fa049c63b8b9d19f50426388801516fa1c146cf810902c2048487b8a0318ee28fc52e88c10a9220744438d6d0d0223ec53641619b3e01841978d170036079c13b82451d8a392400641279b7242f44e341218e0a367c638833b02c1042638880bf810645ba050cd4f06ad01f683f80799c5a29b2030c0bf00c201e4050807d173e176451f407d82120184050823d00f2101429e807d0e121c2c0eb81210bb2156440182e1098104862a389fc821301e408440a180f20284084d16d147d02865018079147e028403084050a7a01f438581d71c6a2fdc0848a5f1366285c4e78a4d132e3a342e588c11b26243470e8a0718c21934607410983ae01f43858405103a02845fb85f500c238d43698109024e1874581864d0242318448a8a6b0cf227440fcc27f12a104862e085cb0241049e28f83f30f161e7c4208e390c9a404c4cc410983ae01f43858405103a02845fb85f500c238d429e81090c1104864cd89871c6e364c4c441098212172c4cc4109a0ae243c53586791b2a2742051c47d1eaa3182050c079080a14f403e87090e16075c5158a2713f620745fb85c680c3101429e807d0e121c2c00e81d7014202fc084916d014626140308a2b0ec627ea030c1d714d602fc084807d0e16075c384801d0142028c4c280610c9a45b4202853d0da612a409086070f1620f430486510f89048649f88d7017e042403e870b22da1cc2084c079147d02fe03c8ba3147d028e05085590c9502860508bf7014235e403c84050a7a01f4384870b03ae29045138a3d135e27944c989fd1dd219e4182881d050a3a847ef8a3b04621a62050c079080a14f403e87090e161b4c0eb80a1014645b45138a3d135e27944c989cb1f723ba433c8311002209f40e59069115e310446188ad0462205477f40a3a1ee028403c84050a7a01f4384870b0da619e40518a27147a26bc4c989cb13fa3ee477483110022207459940a3814219e487b84050a7a01f4384870b03ae028c05f89a713d2277c08489c2817f01f438481d70146028433c90f7080a14f438580bf136626b44d88987135211f42e5808b103a2e9a05fc07d0e12075c05180a10cf243dc202853d036202fc5158a2913f627244c8808b103a0be47a582d6817f01f438481d70146028433c90f7017e262475089cc817f01f438481d70146028433c90f7080a14f438586d3030a) (q (ReplayFast.packedGroup 6 0x203c2ff85fd0006038c01484ce8a2709c41f08b990fae2fe409985128faf0f84193841a8fa337d40cb806c89ef13dc2bb47c9809a48923e2c28300b20ab23d9c7e10fca1fa42b841c1850a218c42f888d240232d20cac1951ab207023cdc06d0fe5028e33c80a2816f02dc2bc46dd8b921b72023c04d008d052602e81488ef7206c4554049809a01220e4c6d5039102be18280ae8edb01847de42798d0209e23b5d2ab159d1b3e03086ce8ed304f459a46cda66231da358d1e32299027604e9210852b158c14a46998dca3c1a338c6811a1518362b18df0871b0a641c6460981de34aa2b4c6d51bd5159655592f28abf2b9495445178ab615a2208c28f1fa506d636a81b487e32aac43441bd8ab2446a0aac297130103f6147851681f31574754406d8aba03e2006c06d001903ae075800c81df03bc006409f813e0032033c0670019010e021800c808b011400640f98abe0032020c0410019012e025800c806b00d40064009801203e2053c009014d001e00380fc82a7001c07c40a5800e0292055c007015504ae147812b0a2e026c84d83f307e246b433881bf18e60032095c7ed0fe215642b28aab0ac604ac17782ed037a06e45a183e11f2a353c0aa8f810bf600740a984108bf712242ef85bc82ab1fc409582ed1f2a0f840aa8a71125e2b2a208cb3b125e45d20aac807024104ae095809b167221041f08f9516062b2a095c5ab1556156404d90a314e2256409040d3903a04aa047c653011e3c3a04ecb7d243d01ee57b8bfc809f1d9c3af921f16fa18240aa87ff00f6055402787670c1a034c25288310ed61d7c3a1868b0e06487c65588031f3a1b2c13a83430c9a027456f8e4306ea29cc5278d27047235c4411407b8ece1d7c3cd807a87eb104451f407b8ed61da43b3875f00f50a6e37089b0852b353c2db41558ece1d7c3cd8155009e034c3b58f5d0ed21d9c3af868b052a01ee90f8cab04ea01ea14ad21f0bd632ac0a783431f3a09d46da8421022e0f9440680330156001c6f74155809e034c14a860d0ed61da43af868b0e0617a42ee80190d9a32ac400827505ea01ec7ce809d06ea102441f87a92376055422290b11ca1055687b9119147d02766558e7500663d246f785290ad61dec3f9407b9ed241c48b98e751e91013e3b3860d01a6190c14a8f5d0d161a6435890af0e06177446c83f51ca2116c006829b0fe601ec027804b218a06fc179809d07d605542fd46b19c7a1a64069876b0ed21d9c3af85eb0662487c65583e104ea366234cc7670ebe1ac21fac56b093d034e7ae868b01a60fd484f85590bb20a6414d8da908c200321fac0d30ece1d7c345876d0bce0fd43f8855f0aba00343d987c50ffa1a6441e883f1fea02948d8852907d63a423e2c7670ebe1f123d9c7ab0f523e543d987c591b2487a3d9c7fd012e21021fac0d307ea1dac3458d070fe63b3414d800d0f661ea439484911c751ece3bd883f09ba3e523b6c75f0ece034c358cb71243d1a661f9883e8c8f039c62143f5a15e1c0c2f1846700323d4c1fa460fa052029a101cd61133101460288a2281a718347ae875f09b6191c00e8c3b0406210441f864d0f161ea47a480c7026e034c527801d145a105c307847d24a63432069c0710bce034a307c5c10b96266403880d284073d7432384db003a0a54306876b0ece1a2c1de819504061b341ed8cab07ca00cc3d4883d0c9a14a43bd87410fe607ac2a2860f13b627d44df8a591342358451b460fa1ee136c3a18d270c1e170450188030ffe0bd435889d115060e0446e88df118a25ec155882300a6188c2c9460f949e08e448788db0c1e2744541898d135235cc4ef460f93922a0c4fd4239a636168c630808b1321080e7ae868b00e238bc2f387ff0d661ac46d482390b261fc42ae800d161a043c08a81771f1a034c10190ec852b3fe434c8293052a00343f8876b1eba1d9c3af860f00ea11842c88b0d022a487c19b8db48c1f1a6414a828f0c1e1db419e9381003a20043d9833d1eba01bc42e81131b8a03423d9c33d1eba01bc2f0880501b2044c42e476d8ece183c3af876d0f371b2c90f47859b76263c4d5830513c11db690f8bc71d3a2d8a3b1ca0313d628644cc8f97149d1a6634c8e53066e1b363b3875f243d1a663b3875f0ceb200419b921e8c97369c6e6800c8c8f17642ac8e5b0d6236a2307c7670ebe44fc3b48b45066e1dac7ae875f16c61c143598ed10591183602686098ece1d7c91646078c1a373c50645fb876604722fac6f1222d173e7ed88b48b8f1fbc17781711f99147603988b5066a462c8a48b28847f0c1c4b2895f011a2c84561890d2202449c04787e50fce3d6c28e823f111916c6711921e8b5f026c198801d214e054c92c45ad88fa153c2ccc681046a3c222b4c0710c7216322b3c073067a179c00e8aa319a625f40998567180e02ac4c2829508d23d6460a82c48acf25f419e85e719a604cc11c8e310155151e03984b48a7b3bac6548fe50e7113be13e867905f21b6c72c44ed8686183a25bc5ff0bfa04042148ac6896312b41cf8b011c9512b6415864115e512a633d849c81eb09f40c2888701e9127613e81851d0d12661ed841c88bf179c401442f80e63db2205ce9514e91016169804d24590d5e4cc82fb13d50bc632381a7004a1492078c55b01e218847f891ca81e315a4004802f01e1) (ReplayFast.packedGroup 6 0x31a11dc23b1d6a29ba11dc177118625c4408838104fe0a8c1a78a6f0dfa40844008e1f05ea2d5c0bc8e4114321b3452e89b514da26642ec915918de293c2a7823b0e86208c31586871d5908ee11d8a4682ef05dc5b882750ffd05de3ff817704eb1bf490e417791860e0413f82a310060bd41a182ab02ee2cb451f4177816a03b453a87ff11860e0413f880305ea0aac0298b5702f2013446d897110220d5c13a88230c460dfc2c685450fe201b4456819502ee1a0c0f58355007229744bc89b486af1fb435442758e8602d40768a750ffe1bf4461838104fe200c17a82ab00a62d5c0bc87030da60d0c026881f0d7e11a41ab8649022a046c07f802104ea1b2c37792830102494c83688d316424a6a13ac8c3070209fc15580b514ea013446d881104ea0ef47f18a6f00721eec3ab8a5d145a293c4da8bb11df909d620f82751f0611de018802d18950d5e69a858d0a8a29bc3df89eb136a266451688ef149d03b61a08da081cb0a8c36889a705f6261a05ac6b91096230c1c092e7143202d453580e51a2203b44da870b204220ec1ab40ed86220be44ae899881cb05e40c280ed136902d6973884b14321ae446d88c307021bf475a84db1076396c4f58a2d1332293c63a83cd01160bec2e58a83129e2d5c637805502b623540bc889f122a03b47e08477136a218c00888a301ca02d235cc01514ba2bf451f88310a92365433b92350a92189c535897107022044411874311862dec37e86b90d7611140bc85771a22170417a880895fb204413f8679206a22b257cc549147d2bbe17a8d66885b0c2c4da40ed9f961c2c1a082710bce178c076442b885610b2572c45920ca163a56ecdcd00192b660268a7495af01349264acf809a208230fc7f52499157e572855f1cda187a566c7f1209e2aaa560c67f15670a2c4434aa58fde09ec56c4aa3a38e209a074cae50236045c07484e125852a6e033858e951f002c34989e6951b08a408b8026950f4aac3f94a6999fe19444248a66947b28f49164a4b809e1a2c35d86b912aa119422d89e6947b28345258015147a1c0c6b28397215a2364526877d174a188c08a886b1c1636d41a18a6193d6297e32a8a3e949700543818a751406292c50688d9149a21ac705921913d626d44cc8cf5149d29363818b6694971c0c2f48e3f141928f6506870316c528e62f18bbf246928ae57b87f2945341bc01f4a2588c201ea50bce2f1041067e039819e941f283c50b4a23817a1bba50bcc051041283e602818a941b0a6c83f4a078bb2237c260451b8ab217648ca85bb0282146a502c4ef126d28063a1882293f3019c2c649e98276054a325c2910c96081c5778f8c93cf1cec39f852b09c50a6e030882081130a6c82640858112021455949e585a648b24eec0c705e5276e76e9345121d274e52789eb14ba27444d98998939f003416149258ab2176469a89250b1d271646c921c93832f0465246cf85a61b3c19d8ff9183622d45ac820d0fa112a652e89b514da29ac4f589d10a9e1d1425449b38a9e0bec13e902a8fa32ca4586822705c11a9e35387d119f926a62a78de6885f0cf42f38aa3085d1aa6354858e932f370c537498d852e2ebc2ad8d071d9a4ad46ee81550c3e3d8401990851a0126262948740900f1b9411a8c8e8bab0c742ea801116dd067e0ee819f1766163c161846123c50776162880705910006031800103b9068623387030bc6130c25f85210341260623e85cb1bfd201e3f78ceb23c500a601483ad96520eb44c040298fa2201c5d28075075e164435b84610051201e4c68989100e3c5435f48078d1e201a4c6c7d10b2226262348f4f105d26063208b29174a067c4c082c70fde478c4c2c4610d7d2606594819f0c822e942c486bf1b0e201a4bec83d107e0fb46a7451b8a3635fc236858e92f7045c1b749798c563ab247bc00915ed1e562a7902a88a319e47ef41f98cf211445c381f88da33cfc4c48305138518be313862e8d931d2431390f88b3f06c42cf86d08a6f06c41df444f9a6e29ac4da895d13d634dc5b885d90a6e113c5364537865607d47658c251f5a144629880c6899b0f5474b444f93d623643dc895d231a2dc42e085d914ea1b4c71c82630e9228b4527879508fa43f4666844f0892266449b893d0022250c48a86c90e42415c28884cd11ee14da096c011126e04b24aece3513d5256e2a786530112168a4accd4f037a2dd4019493b867210ba492c507206524261918f5891f72b344978d2291e3176419883250981239671a883b0e16159a46fc5d9178d22ce03380d4915f0c9c2ef8017071a25e46598aab029a395c70280329157153c2e48aae906b1b6c13e81850552231c4608b21158632f441a8b1c915317ac2ced395125e1672450c27d175a032a44ec0f315791ede3ea8d890f6d06661438198911b140c2a0488b94e61d26535874914d922262a78f5690ef0a1418385f4827321dc09c815290ef4ce409c800890e70c9414782eb16b604fc88f4869827e029242ecdd10019216e2f39064825b412c09645af8bc216ba406c09f0ddd068623391bb0a863bbc36080250341201e346800c895b12b48c49004900b02bc662412d8b9611f42a788f1121e16945af808902591f8638286ba8d8f1f9c36382d68fbf05fc3d98f268f931f245034607941a181c0268d268053478c16340038a92))) (q (ReplayFast.packedGroup 6 0x25e64bc861f134f30dc33049798fea19844bc89a7249a0194533cbdf21e635024d3c7f51b5d25e619a87f50bca01cc0f58dec92bb07ac7fd494f929e256618389ea929f01944da494b8846089c6da41eba3c61fc403981ea926b488c01948ef907e20f49318d4e917330947518d4e88e719a423948958f3e430c88a883e91230e441488f69164a353a1c6c32d07191aee0ce833304e21c0457081e903c222548ff932f0d763c9400d80c5112122561998701033a09c40f48ae1168a0e943b98b3d0d821a348ef84650cde006a0cdceb103362ca2442c7ed11031a3c3468a9a83b7076c4eb481184822742404cd27103a299a3fcc20703fe03bc07384d7004d1f860308a708fbb1a2c89647db910e2f923dfc70d20451eee50c8d3714dd1d667b48841107a48741f787a50c391d5e1cb8d8e8e9f09440db471d96d23aba354c2710d511aee383819d05821fbc60e91e28d530cfc6d246879f5620a2315c0eb004d18061d38bc317251746848818f00d9063613581b90319110614790aa8773179c5cf856686ff017c2e88c2e86a711642c543518de21fea178cd83027108ee27e873e83d711642c7418186662fd20bdc34104e21c2c5c782b303d205941784177800205dc921415b85fa27aa08fc41b240e3662070c67914a1016e3a4882280ab1a2c3cf873a800301340bb88db118620441c0881f04fe000451a92d314e229ac1dc811f00aa29b4345879f04761cec0f58351077a1a0c990405591860e0413f817714e201544da83130556014c5ab817b1c9e28d440f92d3009a297448c88db12e2204434380e110461d3c1bf80dd115a0d4c7fb85450a92153c2ab83bd0e3e28fc52781810c02016c32689992446210c2ed916312b21e945f585b681c3236c13f862b0c5a038208fc055136a230c0bb8a7106262d5c727800114d6013452e8a3511b625c4408838104fe1d0c3af8775104629b407f862b01c322042208fa880ab05dc538800114d6013452e881f25a628d446d88c310220e0413f870104e201541de83e507c20f8c5418fe313d600cc06f80e105fa143c6c48b570ebe056c53686870381015640f817725a628d4138800114d61c044618a710772013452e894311b625c4408838104fe0a8c35482ab00a617e43a1875f0ee6208c5368d990c461294343833f064e26644f58055023e210c3ed8d8b0a821ae62338b690b21047e3c587a50f4e00cc338894b023e07c40e045f984e21c048118d890bf21e9c0198a3f04b22cb2354c2710e020bd417e831503d210844f589990182053c81d8b3c87730e0440f82a3069e05e4688831305fa0c544da89eb133209c40cd83e10fae0ee45cb46858e02408a341c529166e1afa2fcc70104e21b046c487dd08d2119c2a0437f91b61a1c38e837e888317e472e815b1fed0006026800114b908ee39e81eb126a0d42000c177118624ac1c08a71088200040c38d110ff22d2a000c9710702204422088230c5618b44a1827f11020004536867b115a17dc72e81f10e4900064b8838110221104411862b0c5a220444a8885117221f4313817714e2207c969823b11b6230c13f871b0f3e3eb44f582fd16ae0aac0bf80011cba01543544441903e05dc969823b118629c49c989b504e21a5c46d8811070209fc3a187490eba1d6c3cf8fad20461f644f5870d22260bf439e8b571caa07ac0bf837f81ba0d5211dca3502ef08ec0bb8971070220441bf88230e921d0c05a88db14d61d44537879f0d06176472d8e3d0ab21c2c4f584ef13690dfe1bf827f0702230c05a86230d0a293c2208177102238e435c46858bb234d457788028883188c11d80b502ee236c34286bb243a4634607879f1af620fc1de8143150607ac220900f056e14a43a087ed0d221a4c03585908d7708ec1bf86cb149e05dc408827f0d7629aa342c623047602d41bf817711b6204413f868514d648743658a4f0d7719e435cc52711591aa67ba88ac8d071a0c41e4685a31a303c3cf883f077a050c54181eb0e7a099c294900f0c3902d605a8a7506fe05dc46d897110220e0440f84a510461d0c3a48685181e1e7c41f83bd02862a0c0f5873b0e7a1a44294803309c613e48df468594d61d445374683907e0ef40a18a83056e07ac294873c86ff013411dc0b514e905de05a8ad914ba20440bb823b1186207c13f837f094a17642f185e713d6293c4cc8a2d0a9e0bec4568b570cee05e43408d6114da26d402787e086ff230c1c08811016a29d44b888230e862024342868306fd1a1637e88010d760bd478b46838fca25c41c088111046246490e86810d0a1a0c53788110eb21d5c5368f9d01ba19342ff437f90121aa44b883811022208c3a180b502ee29d411d88c304fe0a8c35c80e50f762d5c0bc86bb0dfa1efc365837e90131aa44b883811022208c05a817714ea08ec461827f054619dc346868f0d1600d435c80e50f761efc2ce8e55115a153c56f8eb31362294c637923c8f7f22b42a4854f147e176494b8a548f7748741a38e7c8d73179c2f08adf11591aa64b883811022208c3a181770476230c13f87051a622df46f182f513322d5c7698179147e1aec2ec867706ff22b41abc54f149d08ee05a8a7502ee0e0413f823b0f724874461832b1a6229744da8357180a17644cc8ee1147d0d5e1f08a4f0a9e3ea45368f9d218a09d641f8ecb0f52) (q (ReplayFast.packedGroup 6 0x50c0668c53246218dc31a839310da088410d8175029a03c420d924d0bc61ff4292922c82eb0f6407980cd18a618d44368175246103360a183d9113a03a400580f30ab604dc1da8ec70abe13542c8858b077645cc4368021043641940668418876b04dc1ec80f322ca18d4436817584363d320a1c3d901d203cc2ad84e11d8e3a4c8b281ff10d903a6079804d15ee03a462992310c6e3ce41ec882081d305d457b855b028605041da80e91d8d05d62ad8af7005e186c0a180f306e605d430440e981e60db479c84d9188603a401343bb801600b42ad916504163b1c2c88ce109aa2bec08b9173077516a61f088428b4f257c486896516420b3e16785a48adf179c4cc44ef89de233a2a1c865114913a67238705024d09763818e46842b475c31f8b2917121df441441cd842a09720e5c1b100220c1448288b11272072c0e6888f042a18ba255c6e7095512be53c806114f912ae23e81b10116172c1828b8d1eae245c3f38f8e894b09f407284a51322266c4c3847d0cf24ef2252c27d0116129433c87eb115a235c48782d7130206c44d644a5936e3584517447199fe19445348a6285b3022c18282d887e7022c2d3423b88fa170c605416b82d6059c11d8a8e874b406c27e8a8e84d31f648df8272819f0bbc43482ea80a309a45068165019e0144192909c80a309a40678d79243e1ee41498a0d02d61fcc2a2804d032e059c0c78179001623ec2b5918d0312159c028875913320e9474c80bb018226d452e8a6d149e28b4495812c874b20fc1b982bb827a3d22067c29304d228340b587f30a8a064c0b28197031e05e415d909f019e487c8c6801d085e029474280510c3a0fcc41f879f07490fce5068143181e0e960608c0d0e6102965ad905d07e6029215dc29304d228340b587f3009a05940cb818f0ad60aec5ad85ab173d0aee506804d0826280c15d8e81077a0e92209c263226202e215dca0d009a210441f8d4f0b52474c3d58803243e195c15d8d40874b301c3c28545082627aa134c16b02ca065c0b3818f05262c1c969884f17ee01348c1826104d21f2471c87f308e215142b587a50f4e353c01988411f8a0ef41d24471852605ac58392d3109e059c13481971c722fdc026918304c21f240c787f3107a147c41f85450ad616cc1de892f23620e961d28a0b144226f497789f2874b280c1d28aa108af27ac92983be874b27844d584af1c4d09a63cf879c84c30e7479e8d4082633e5417540cf80c22ca441582bb1002200c2f18714818b200440185dd0e2903064da8a6b207e29b205dc7410a5213fa037c04d1835001e4ae85df124227ac4a78065066a1fd44bc89a70c86001c5a28391074a01bc232924d2422225429f86ff0eea409c25c850d09d2311205cc8090c0d01be1ba87f524221fd492689b514d6280c0d888950cf2093c0378545272a3f7c6a78f9e80df1fd49268895049e280c1428a6b0cf226d40d8916b0a7e12942ef806f0b7616e423a8d4f17a22c2c49b8b210e8624ac4b883c712ca208c34e87fb0ade2922037ca03050a1fd49268895136a06c48b5853f0bbe020404c82d7119e234c46b83c7164225a409887fb08ea2bfc60c8d4f00de2c2c0608509097501be3fa8033161e4932003c9a712f225742ef83350fea001c05c82c900de122406780c5017616e421182610cd64932130c033161e19ca067c7f5242209842dc80d7029a19cc0198269019d09863fa80990b6a00cc911924c80df0cd405c82c9000e01bc4ae85df0b7602ec13091e30581098622b84bb09f2076416040b980de00944bc8065066a1fd405c81a304c21a34813921084c3478c59540b982ce059405c897912ba187c1308d4e88471fd490842618fea485c90841318fca31e437940b9800e25744bc85df0fea108c2db8b75091200cc9119210800f01bc4d3897912ba0cd43fa87f115560b0405c8007029a04c4926400782ce008c30f813107ca02647bf8007028904c63fa9211125e24d205cc61f0fea04c46a7406f92ba0cd403787f115560b040c98cf880df25740378423066a02e46a783e308e2053c0138261083511c66a783e3066a107205cc5df1242019419a85b716ea18342dc848926e600cc570922307c611c42a184c3018210641308f83108901be4ae85df00ca0cd43fa806f029e05340138423095616dc05c8489126912ae0a78027066a353c13080ce884725e430f40b98bbe350c05c84a30e264e748d740d9827216ea037c95d0bbe0cd459984890956035c06c809900de00cc013826108452cce4bc895d0bbe0cd43fa924d242216dc5878d4e934f25e43fa8ad68173177c6a185bd01720b0a4bcc979009a269a4bcc06512ba24844bc4a67874e36d44a58c0092f30e9c19a8a6692bb27ac032833512f201344ae80d3074e299e5338d411052053c4a54499809a0cd41c8829117360f6c24c8d83029a00240a98b2b8cde0b0a069c979129e27ac0698b2a89330e4424c40d396f625740268b3300ca26d419a8a4f094a1fd454b8a5d01a61dfc501805307223b3a599c7f5152e019457e4b2b929e27ac4bc895d00ca1fd44b08a9715fb1fec577c6e513692a0e3fa87fb1b8226ec1a88a7892bb013403283350bca01cc78e81eb058a25746118179168a118c2c785930fda15140368b0d09fa32247ee824f14d6280c142916b1c72221c494888b0d3d) (ReplayFast.packedGroup 6 0x64e3478c5482b71fd454b8a9f0b82164c2338a6b0cf2021c3fa816b13a22a5c54f85c10b26118c0e28db102b609ec13e933113d6064c96981e795f602aa0c9c329174645cc1ea924d179e013484e8d830272357c7e6415b810e1fd40b589d10626293c54b8a9f0b82164c2338a6b088a061437886a11266232c49482a906ea02ac5d18a73249a3cac02681318a4e221a055cc5125a5021e0f585c10fea2a5c52789b5010e36c40ad8a9f0326118c013807101561c745358a6d088a079c0b589d11596145c52e8f310a9e19ec2c686d7026227ac13e8f2d0e861d24576413180da1fc43868017065a06e447b8b03026107ae2e08a9f0fea2a5c6d889b50326118c0ad802700e2079c42741e98fda16320cdc54f1e6222b20c9c5c1153e1fd454b89b5010e056c6d880170b2601c4013819b160e170454f87f5152e26d40438db1002e056c2c98071004e066c0c9921083371c3429f84c28327056c3fa8db1152e26d404385c10b2601c401380ab14da2a7c38e8a6b002e05ac4e88d470b1629742a2806d0aba2e8c53786e9032614146e3847509264344017827d2662054c47389ea832726d40438826815717043fa8a97136a021c6d880ab14e6066c2c980710325066e2e08a9f0fea2a5c4da815b1b62118c01380710336079e19f8436833702ac53989b5010e416456540ab8b822a7c3fa8a97136a021c6d880ab0336207c00b87f503ce39fc85941e78016207c3fa84931cfe31f20cdc06d0b1502ae0ad85c1153e1fd454b89b5010e05ac6d88463004e01c40cd881f002e1fd4055930f25a502ae40f87f50156053c96940ab9162361490580ab067e047409f86470765066e036858c82b726d40ad8a73153e1fd46d8819b0fea108c13692cd249a0cfc4ec8c270452445420d419b936a1fd473f4193957e209a0adc7f5010e056c1d4882a82b74d4c58340878fea05ac5278db1152e2a7c04382f5067e0cb44f5815b004a3c440cd863714d629742a78f31160e3144136822915f60b445018dfb035611420adc7f51b62021c19f81ea810f1fd46d88a9f002e2a5c2e08193010e2ca401384630a0639fc26140878446170454f87f5152e36c40c9816b13a2293c135815b14de36fc04387070cca29ac52e855f0cf2153c79883a903d227ac13e81e7110612043c88b2117a507a61d4826b0fae19820f3c67904fa0bf43f5888311ae2c84716841b1b860ef40c6ccc719cd021e00b80870062079c0db415b84462a7c3fa8db10e1a455c535801703d208ac10e81790d5206ac2e08a97032605ac4e886790dae2e8c539855f057a111422c85890d42063406a892913d6056c040930a857b29ac00b8c7d216611d42498bd1126e24ac5a58ad50e91088e54f87f51b62005c50c8223159607a4115822910aa2c520f4c70d04da07a2111c7f503d72a5c59492d2832701c408a8d8482d71fd46d88a97153e17040b589b5002e0ce40328223083105ae3fa8a971b6201cc2e08a9f03d6071429c8f35121212d40c9819f12d60dd40bc855b14d629743788f311166164c3118b0d0b8605ac539874914da0af441148b38fea2a5c54f8db1038a14e42e08f35033e01cc25a81eb121225ac2318b4500a114e63fa8db1153e001c50c8a9710aa29cc5fb8b0684473ae449d41938b82409479a819f03d601cc7ac84b512d6163c08d819308c6009a0c6c32d01aa3db40c692b083cf005c1968539004e42cc22c81e703724ac445941e783ca088c0f3453988c614e426148f79c0a031c15b813701ad22c61968d84912338cc38a8e1e906b20a46368d4085770cdc5cd8f6911220aec83842f98cf20be441a489d804a09bc0ff8a8f1b6d0bc61958bb707aa0bc45ed489590a229d2337c66f201d21e62ac85d9201e36a432445b38d1e16ca375c3eb1d464e440a0813d19b90a66607829884eb1b2c65583e104e90a66862883d05322102274c6eb09d121a60ec8af6901b0a447c34809806200b415b47e3809a21b41b5876911ed1e763308a708efb40144278b070f3e1d844148c031e9e0e7438fc4fd226a20fa1d7c119075e0b0a167c7e90fc62d4448682ce8de7495c91d46ab9f5e1cf213cc47d04f11a2609982ec8cdf34d443c86ee87f700bc016848d0016070a14cd2f907f5033e14c80ce8caf14bc2484521801a3e4488f44bf88ce12fc261852120863d4c89546438d121bba317c5071e0a146a30fc1b1163a3ddc1de8b0914e9186e14882070f351836027901b031d182619e80670d1a2c1219ec5e7067a067a1fdcdd507f5181e95b91208a3f01dc0309086893f127c23088f089b31db403084d9217e147a24fc55911e2127c40645d18c7e1aac594419b8e0e19045d2819a8b8f01b42c845c39cce01b20dec669037916d62ac8ee68b671a3495885c68abf009465c44e1801a16320cfc073033e322403642df8f0a29bc51682df133228644da80111381136615b80332592210226ac5930b1e2ca46c3806c89071b844db441980e60ce48b091e487771fc42e843b597b220bc594826f05c107760398339033a07721c9c6e714590d56241924e84371fb48bf806c83df1c7c1aa418f8d163f7435f41758dfe3ac20a1c827105218fc5c4408583de07c4042409188c60242079d1e3169103c6346868f0cdd03a60c78180819b03341698664819b013441080e9001603cc02683d9113a))))) (q (q (q (ReplayFast.packedGroup 6 0x303c5368681009a29742a78a031e56215c40082f50262274499881770fd6233c465815b2042387c4da89990d9a463451683930259056e398834518f504c640f88210c9a48746078a6d0d02013452e854f1e56324c8528456810f000440f80871c1648b40988b6313a2293c00a883b231a34dc46c8999145a26d46b089ea826300040438a75149e196c32c8833106e48cc40f922d1c161934369870908f61c2c37e8015145a26d44b68e2f08fa24f449f899911ea235c2e583c9035e0b644f5844f25ca00945744087949e193442080010c9a1d6450183e113d60a141de8f9d009a2974536854f103e02e43408fa9110e24dc4808087145a04c4318918d0e1228fc86d921916c62cb464841318d0201345379121136a355c3878b6313a5021e7ce8a6d009a29747b785ad14de34dc4da4001903e19345388a35149e4b4c9268005009a297479580011332193461289eb009a29742a79223000a056c04382fd060e27444da80d30d7609c45168a6b02d611f433c80330f4a210c1ed8a03050a066c08fcba7126e0b345e840878c9a488c0ad8c2513d6013452e864f0ca6153c3fd89651642047c9908131010e29b42d38289050e126c7a8411f877a0f6c08f8285140505ae1f2825882b71b940ad89b5222a00cc138825882b71b4c6ad86e5184e09c44da411f92c2257c72a8ac319cd021e3268c2513d6488c42181310f161e944568033119e24dc0a68b97136a0c1c2cf40018a9e3cc440f808713d60f842d48f69264204c43c58a0314da056c4e8933100024d7c18a8381100e258446082ab055226d4791817904e20c9c535811f0bf1056e0568513088226d40d586e5063a2ed43fd4087815a0c24043828504fa280c4e88b9b07b60e4469c884317261e2c4da808d8dca02343fd408781160c240438131077a2c8c46a88d7122a25a42d286c30ff504c69908f9a810f022c18488ad174e233c4b082d70d8a1fea031c96d145900d6892848d0a5e1ce2009c48b1a2500162e087f5153e2a5c6d8801314d6119c00284d500e22e9401a8eaf110218fc35f8a8d105100d626a8581104d00163fa80052421004e00287f52422293c0028a6f010e07140b586970fea2a5c6d8801319e238b456540138d2e29bc0e291d90fea24a49088acb0f3a38b40268a6d14ba19ec2a78f31110e12a413d933107aa4062002c7f502d627440438313153e36c454b85c1006a11642ae8063020629ac0c280130b1e014c002893311960ac41ba8c50800b021c3fa816b13a2170454f8a971b62018c0818a6b030a1bc401a8425092a2a5409887e709ea0012098ca9f149e1fd40b589d1010e00d42e08a971b62018c0818a6b0aba1164009858f00a6351c52e8f310a9e06141898e65055900163f3828105061a840028454802704c404387f502d6274452785c1153e2a5c6d88063020600d424a8a9514e6004c348855d08b24934026879f0e72135c6d540139e5629ac3dc80ad0fea004c53641318b822a7c3fa8a97006a157422c8da880c71fd454b80350aba2a7c22c85c11b521ee404387f502d627445278db1015a2a7c24a8a950eea35ec5ec8a6b14da29cc79580138262004a01ac7b9010e1fd40b589d1149e36c40568a9f092a2a5454b85c102b6018c6278a7303263cac01a87751af629ac0098a6c806b3cac627850b161a1d0c3118313004201c431c810f14ba153c01a8a030702208c4ba88c5114e0aa44b9867702f229ac23386ff0d7900d60e28af7039e29ac3c38f8d0069073e23386ff0b1e1fb435e895506e1064e3fa8a9702b6018c627816b13a236c4098c27d266209ac4f5406382b61fd40b589d1152e018c13e933113d604c431f8ba303cd04c63fa826b1b61040e23388852405018e0ad87b9010e1fd40b589d1149e36c40568a9f092a2a5454b85c10326018c536810314e63cac0098a6b08ce308490140138cf60e3c4948933110e232c2a9801282070c4c3fa863714ba153c79881030b1e1fb49018ba314d6061433d888711820aa41ba80aa820711142338a6b0de2061433d87da80c7056c04387f502d627445278db1152e2a7c2e080630c7e2ca431b81fd14ba01b42a78f31153611142338a6b0de2061408186770fb5040e12f89e680c7056c04387f502d627445278db1152a2a5c54f85c114e607ac036803514d6119c4408f18806b00d479587b9015a12540988013830a1bc418982ad0552040c1c5838900c6224c44b8f75117e21ec43380130eb6073c5e6869e83d73cac1898693240629ac0c28131055225cc1ba8a031f1a354c80d810f0c2227a2098c7f51182493402686790261064e0ad87f502d627440438313149e36c454b8a9f00a601c4033819314d61bc40c282ad118e230458f8ac3043a29b40f589eb044607f631f8b290c6e07f4547421d810e1bc43fa816b13a2293c54b92dd0cf629cc31b8a5d0a9e3cc4443415b8fea05ac4e88087062636c454b8a9f02b6014c0388067032629ac0c2826d055a231c58f821d010e05ac4e88d7b17b229b41c78a7284db09f499889eb201209ae969924d06520f846128bb70a2220fa10ec0870fea05ac4e88a4f153e2a5c6d8815b00e2019c0c98a6b030a1fdc0298313055a231c4608b1f1586087453681eb13d6209c111d2d30a2a493210ec08702d6274496e8aec83d70b2c0c281c524a619e45aa859705ad) (q (ReplayFast.packedGroup 6 0x353a152c33f1b190a1e2eb8e68809341d490e403588d211842338559009a013c34587f3006a01220f5c2071aa62c4454741d7954e01ea0e7c9d500be26720e5c2c905820cb48f1417b8da203944d2415f86560f5417882ed05d60e5409c8c4302aa06fa094c4cf0251038e4f48370816f3a146a2861c80a30cac4008b910e12073a01fc051007d02d6751892f1a4902767ca91528073272402f8990803f00e408080e28007207c00f922d016a007c40f809d009a29742a480b7000602d4381801f14de3cac065881110ae236450c40cb809a1c0c52540b7803e207c00180b50e0619d205ac01f000615b440f80b70e1e48b405a80cb13d6487c192828f173211044488a28819702d42b68003016e005452e854914d619e400f881f245a1c3c795815f178e0cdc15d80c5210e170461f8a03003a2c6a05ac56d000602dc00a8a5d0a9229ac33c90db003e207c916870f136a1b4c53787511e56274405a849d13d502de00f8a6f14d61d440018f2b0ada005452e90db0cf21b542a480cb13d6057c5b189d1093a02dc4da8d5717ce266479d8c3e82bf007c90e40cb803e271205ac01f14de1d440018f2b13a2032c0af897510ae208c50c83810169057e4e8892d198a25044da40cb8a92007c53780031e56207c52780b71e7626642f485b0816f19e43a88901120e24144438b1f12ea2ef41528822816b08ec501401f800634a400f8a750ada005486d8a5d003a293c00187091e561ffc8d188010b82266405a82f5143202dc19281eb13a24cc442640b79332293c2b6801514ba31244f58655011622ec7cb82b3121e245c4da925316f6246446b82d90efe327c2fe85ff05ae0f1402b805d08520a1c2a180e2816b312405a401f8ada005486d8c49003a000c384801f257e02d65b188d914c1007e40f82bc8007007c05a8343016e39f405a801f016e000c91a40b7816e28b4535856d002a436c0e540b7816a301400f40b58ada057c0658a6f016a274400f8f2b0ada1524313884914ea2f1c15d85eb14061b2c536817b016e27ac4708b7d136905ee6328b83194d032e00f80b513a215b41fa8999145a3cac3dc90931a6e29ac55d8189002a26d452e90db0cf200442a48ca71a1e0de4480890702f205f43ad88f31b4612847df8a030a9623f205ac56d02be05ec53a801f0196266402f856d07ea28b42a48e4d016a24044858eb516fa2d4446589eb1a7a05e47208ee482f7007c065856d009a29742a480b511524222065c99900be0a8c2b683f5003e3cac0bd9235009a297486d8e4d1202242c48288e9119625d40eb8a0320e208ec1ed8f6913d6193406586550bfe0dd46a780db1ed508ee838832b271e13345db8531218d075e5378f2b103e0e0413f88231dc21d444da809d14d505ee2b6854902bf005452e40b580362664516817b03ad007e2b6881f1432007c4e8921b14de02d44cc83f5165a057c4104211957615ea0afc30d071215b40268a5d21b615247908f1f140609f44f581498dd64e3a05ac01f243629bc4e88a19145a15b473d804d14ba152405a8a4f02921bf46f1842d1c3e057c4da89eb08fa245c13e859911ae187c53641498ada007c4e8921b14de39ec05a804d21b628b40e58a6a816b178435185af11f6280c39880b5119d007e00f8a191e5615b400a8a5d21b6152490d8a6f0dfa39ec77182b3211227ac60989b50f0a17ac47d8a030e6214dc1bd88cf0cee25c45008a46803f28642b6801514ba436c90d8a2d14d6072c53785490db215b455d82b3136a301c4cc83f5194e004418b8379120e05243ad875d11e6007c47f41cb949e007448d415f803a338a001c125145a0d0c795856d009a30144008a5d21b6390c4358a4f003a1b4c37e8c6108fa08ec537890f1226276c48c8b21088a111c22685ff0bfa3dbc0af803902021314536886510c612dc306868b009e229447c821122720d3c00140b7903e1ee405b809d136902de4cc8a2d00221be40e2856d07ea3cac3dc801521b629742a4885714320cac919880311b21b2c1f08a8b132e29b44e88b2d03961d1c18880b712ea051c77d882283972df44da8a4d145a30144cc856d07ea189c2a48905039615e44f58b2d173e2a2c852432da03a008476842d19332274451f8a2d080e1b344da8bcb06fd095e12b839705e10b365298a551362061472f8f0283db218444387210e460a2c26584c703d907f626584c703e207b60f68ac6835b1d1478186ed1252153c2aa855716a221845e981ad0ce207f215ec63125810ac633c8cba839319e40d88bed04fa22b40e442938bb2281c31787fe84eb0a5c4c680cd0ab62ebc7da916515263b346bd81ff1bba1cf40aa927084db21cc358426b8cf2281465e425f84fa13bc58e4223a5963f3210ec5e920a907f642f8eda83d71bac20741cf839e079e13a8f9c839f0f847de416582ca06fa0d7cba11cb60d0438a419383262494348869300cd064e0c9853d0c862b8a0c9c04d10f2403c01284fd193a1ce498487a91a9e00cc04c8b3e82630a4c82740c1821a04e202cc0591591021e00a855b1de1007640f864d0002021c50c921d1042215c607804d0eb229745278f2b14da280c2a7837b0d0204c436987090e161bf4516801d136a29ac3a486c909ca28fc2178999025a24ac4b883c70182376c63f8823051a11243168fce8263207c410864d243a) (ReplayFast.packedGroup 6 0x1a4036804500fe2bdc515807b0e6e0dc409f84b114e6087458884e30a521d6209fc4b10bb22bdc0368a2b00f61cdc1b88069008a01fc10e8b1107da353c89285b680f704fc25883ef07da00cc03d806d14562bdc0348045009625f441e852304760dc40ff872d04ee09d496180a90bce3dc4134921e84eb019c2c2827484ef01b40af80a9258601ac013850d0b0e09d613b921e847704fc25883ef00f62bdc034806d008a012c1ac873d07a22c34035815f01524b0a09fc07b00da28ac57b806900960ff410e913d165208ec019813f20d601ac55f879306b21cf211dc24b20062c0439e421d80d2208203dc069009607ac1f7829b1ba901a6036804500fe0ef40258e2d07b644ec03d8a2b00d219dc204845f1742274a03dc3db1c5a0f5c6e6869109ba0d8c3a087a1245901a602589eb07b601fc7168a7307b20f5c036804515ee01ec51583710cee07fc39687370e6601a49618e2f015228e4492420980da065c05485e7156a057a0cbc5d9166101a689d8a5d077a01ac9788067004e01a4291852d032e16140c841978a1a161c0c8c5650cd901a659f8149078601a44d98cfe8293463429d9212808b0a446e6814907224ab47c6804510b9052603f8a5d1af229cc40782911b9a0ef402581490fda01b42ac861b1f1a405c1cd864b0f16094c0f5802f07de29d40c88983127208241d2901b032e13ec27c849300c6178c95784b8841335ec90f4149852237340258e9f25d610a442e92c3027e05240f5820903fe0d647e8420989661cf48a8901683d72b8c75541498e6e12cc80b84fd09f6164203fc55b1d3e01fc2ad83d70412137c31a91650c4245cc0ff8e9906e21fbc4ab407f809a12c4410404b809601fc0268149131a18dc13a922c8293052403f832b05a62b3a0a4c07f0292200402682d3248d052603f82d314e6013402582cb1042113c91a407f83d601fc0a4823b243d07ae03f804b096212820d4c3d103d5057e03685e713f101fe03f84c714e505565368a4f0d024ca2099ca7300c2437424184ae80ff39ec195807f1cfa48d2090c13302a101fe73d804b052e0b2c91a8d3702be113a025c4d30242012c1d083e88097005403f821d035213940aa81bf00960e8474b83310cb9012e00a804b02ab0f9c0aa404b89ca01fc00a821d037e0e8414b804b05e508762b58ecc809700540aa84e50352087400c807f00c20a5c7e4840318860db43998afb0fe6012c59c8485271e3752174c9d1147e26d41c28a2c853b36046a041a987422a8c00a84e5053a1fb434986911af206a40308891182e0ba414b84030e660fa641f84c685d32a8c14b92c3021e2afc579864506b60d8458b82f30e7a05540df429d89ca005403f82970fe615ac14e8aa305d20e861f584c685d30a5c1798fa3037e2afc1028fe6853b005403f856b00c206a42728715009610ec21a82e9053a0cc43fe9197223e12ec551802f1ba50ba600a807f0ad6012c0d4806109ca0fa4448911e853b139400a829708063a5c10281be83530054274407f80fe0584090407f824201fc2ee8d7900c2139400a81a9053a341c74f869107e2027c3b5848905d200b41f480ef19b90ba601990c50ce50a7603084231556081c22b90d5074a055426a87b483531dbc58081a907421fb45558563040e0a746a990d51e660ba424485bd1bae02ea1d0cb01157e0a5c6838e9f04af1a4439680eb06e101fe09084e100fd048625084c680ff35e40908d0709ca095c2d78015052e3a7c348809f105239141d08b1700fe4b0c1ad83610d560bca270cd790242341c0308015052e138458688351a821cb479e44e589a6020c270c4c709ab2a8c25044d394e6133e0018a3e898f095c50640e381c60daa254c58b10b61642250c061008d122e34a879a890338e41318a6b13a6293c36a820d095111ee0bc8ebc88df0a3c177906f1f99118e3af868b0e76480c39c911323dd115e349907a8447175c76f40f18d1e03c49588323044503f607e8f95013619a42fd441185220c8c1f58411179e04e41764455891200ca226c68d13090c363cf830d107d112636385a4888f257c561896104fa4dbc456808117f510de1cb83db108220fc7a48e750f8e3592217c39707b63da441f87af1e9110b65d183971c5a0f6c8568829165218fc32082210fc5063e3b38b6b17122c5c232818e88530a445fe41a387220a4416382c30666068a212c85f2401108e55582071f4d106679186d705ea304492b440f9aa6310c09e83b3821a054a0cbd01708d21afc0cb82bf0b8d0d4e0368353076503060608372880f08140ff87f90066134c616862a87af0f5c7be42db8b4e1fea164c2710666106a0cec707033a0b2466882da88070dac1b983a10271055614b824d04a205541b580c105e50f264208b031f2909861f582970f4a3d24063813d04c10a7614e936c878f000c53943c59df22c1a1d9c06d0b161634231806b004d0e3e03684e0871703342378af71bba0dcc7b092fe83db2064456828d03d90e2674284d885270a4c33741038bca040a1bfd01118490d167ca832da50e2c0a186c3ef07da00cc3d28761160614a439e8359105107de427804d25a61df40fb42618806414c17941f7873a0a446a08261220e043c0b381f685e3460c0268ce5073a0a444148d41233a0984883833921050b6618e8e72859303c48ef42bd8f56))) (q (ReplayFast.packedGroup 6 0x146c98485bb0b6e145c14a80990a6219ca009c0690ab23a7c033804500d6009c0cb8041002602ee57b8cc31455004e2ac806900d6009c0cb80671b9a1a4422e84d70522004c98490650066026459f82bd141d01060208dcd0d22135c30b406b80d2156474f85d9008a07fc035858b1a6a02ec03fc7ef15ee10cc971406b808a15642ec806900d60e7c0ff802500fe3ce457b8ad50c9101fe02285590bb201a4035839f03fe009474f835f00fe1922035c1ff06d60dbc3f78af725c62b5421c80d880d3156474f85d900ce0114393813b0e561ca47a2879b25d628ac1b78069004e2afc6bd8f5d00d602f4434858f090e3b0c0c98a0e817b17642ac84310b6e182c2af406b8bb215642c58d3508623b0c2dd80bd100501a60108fe70f59019e022804b0f0201b403481ff040a019c3f78af700d61764082813b004e36a422c846108620a54507851a8277142c73041058e722ab426b8da9004d03962f1849080d701ac022883f141901ae034806706d20d7457b829104f61fbc0228781019a297410281ff00da012c4f58e2d20e229cc89d801d0cda01ac2e085e30bce183c07280530b0e41940118111028a00cc26e873910d211d4027897f1a6e062408289cd14a226c40708d0481cb012c03387ef008a1e04036806903fe033457b835d00d6179c30790710cda0da410280e50b2204ec39c84d709ba009c9bd8032827701143c0806d01ca164402580670fde01a40ff80cd15ee0d74148806b0bce178c2e090711c5a29cc00e913b04f629744f587430e5e21a423a804f193a34dc0c48105139a29444ca89b10362061440241058a9e346425293a281cb01143c0806d00d207fc06680670fde2bdc1ae806b0bce178c2e090710cda38b4539801d00960da413d8a5d040a27ac22e8583195210cc2188aad004e34dc08e814b006614cc3e7841b05ea293c2a78239032202a648b88d724a60b5a035ce2d015211746548aad00d6009c2c681150ffe1f3420f40a98b1636b428584fd0e7101ae716845d19522ab40138fd70f9a1ffa033c0450f0201a4066820503fe01b40258dcd0f362ff439b80e506da019c0af80a9071e162c2c6835320661404978866f091e01ac5889071027619b4082406b808a1e043cd804b00ce37340af806903fe02a41a9866f091e01b42c692f100d62ff42c590330a02039439b80cd040a20fc716866d02ae04162998145006502a625885d9008a1e0403480cd0f36012c6e680e506da0dd433b806d17fa27ac05492c310ba2a448388a75020a06444e6936914a234dc0a44191811615ba082c5d90b820642054c5d9008a1e0403480cd0f36012c2e08dcd00ce057c072836d06ea19dc0368bfd010202a40a081e880cf0114072836d06ea1e043cd867700da2ff46e68069019a07fc08d8b29004e141c08280672586065c2c78081018e17040f4c845141a064653a8a73003a012c52e804513d62af49168d3713a2203c13e813f14a2052617c89b0827f153c83e85a280cf01a41028105006601143c080cd03fe2ca453980e506da046c013850700da373442e92f100ce16145489071027605143368a39098104ee20a8802820b01143c08069019a07fc5948a7301ca0db408d80270f361cdc0368dcd009600bc082885d25e21614548907102762cfc0a49234827714b40c8410580da082496140e580d201143c0879b0e6e01b46e680cd040a07fc075804101de009c0198197020a141c281858f0bc60392082c0450f021e6c0368dcd008201a40ff80eb004e065c10280ef00661cdc06681e90b22178c28080e5891e14cc41f866c819b08140ff80cd15d2459401985291ec23bcc1b48bae80d301143c0806900fe1fbc7378af680ff37346ee837280d301143c0806900fe02ee6e6804106e501fe03f8069008a1e0403687ef05222bdc3a084330b16179c8328ec312f501fe03480451fce02ec03f8abf0c9101fe3c08bef0e76405c57d91730fde1a440208a9080d301fc03480bb8a1613f439e4069808a01fc7f3806880ff01143c0806d0b1a16442f18a2504cd01a6022878100da009c0348a2b228a2cbc65486490b2101a602280270f0201b43f7868b0afe1924034404589620112034c1e90b22178c133404580fe012c022836706ca3734034806d1bba0104075813b03d6487c6bd873d0176138c59b84fd0b2102ee1fe8529107901fe022836500d21e6c33b8dcd1bba01b45fe80eb267201041b3835b009627ac71683d707b64ab403f922d231a34dc6bd8267113a1cf4333859080ff38b489d8a7514ba0ef43c58e990f422cfc2388cff078620e42a788e280d301141b28dcd06ce3a7c349855b13d2008c4f380691c5a01fc14f810480ff3a7c2ac804b00d20f6c2ad8e2d227629d4539804513d20d94575840114ba151406d83bd13d62c642628e0b0c0a2474468884913a238bc3dd8999149e09f40728b2280d301141b38e9f0ab60d946e6869313d2008c4f3813b009607ac27f80bb07fa303c2588104808b01fc02280691d3e1a4c1038f8d027e2a3c22b92631f4e0f5c55c8b1100c21ed209fc0691f1a2c0409f83db072a08766bd922c827f01a47c68b01040e1a4c005804500fe0f444108ab90f5202ec6078105809e041203dc207161a0e92034c4b100f637341b1869100d204fc3a0873f053e487a09fc07b00d2137455c882080f7) (q (ReplayFast.packedGroup 6 0x42b41e340a7808a029c50c8d3700d248b2053c0a70bce011450c8341215a1f446b240a7808a44a450c407b808a012c02089eb00f601845398003014e28544e38a0d14260acc026918d0ace26ac20b8a110956263a053c04100f60184539801d0006004c02589eb13a20aec5e38b63147e170436987091e3a293c2058a6d13320fcc516407f82ce2332034c041002601a203dc041002601fc03d922d00d30f6c7de404588020114034807fa43e01ee6bc89d080d301142008a0d009a2974025804113d601845398003147e293c4e8918d0a9e0acc2b38a2d136a12ac4cc4045880228340268a5d0096010400989eb04fa01140308a73000628fc5278a6d231a153c5168fa908fa16b448789b5171a08344cc404585461004506804d0082004c025921f1f7a0ef45378045147e08c424040458802283402680410096004c7de83bd14de293c90f8a6d0d021364287899713d60bdc13e8a5d0ada01140cd8a6b119e24dc36a818c80cf178c38184be808b000c5398d79009601340098a5d04c602fc022404180ce01845398003147e019c0308a7311f629d44258a1900ce34a4020804b180a0a4a033c0670082004c02589eb132e01a403d85590bb2487c90e8d7902662744535826b136901ee034921f147e35e400a8a5d00ce004c131804b0a922042034c04100d21764269801500260e5c41a406980ce0104009806905a635e46028397215a20946b2883516520fe46368559035e088403d8ae501c6122a034c0670082012c4f5834f14e6000c0348a450ea626bc52082bb07a6272a034c069245901ee2ac804b05222bdc62685bb090e10c426040698ab201040258f691c5e06bc335806915ee313421e85ba80d341c47b48d4f049a38bc1ed82bb0ab20dcc1b58ec3032e45ca033c0670e2229cc0348d3711f639ea034c0670bb244a40338711243d019e51f800314e6020c6bc80150026010471c8263009627ac7b9882b06ea274452e854911422662020c04100ce0104034806b80c2134a034c041002a29740098263009601a42a4800314e635e44084069808228fa033c10909a5011657c8810808315642ec804100161a3423080f91b52011419e908f1ca21bf4033823100d5019e2c7802502761822022c5d900821564230858f1b521a34975906480831564820855900824bc42ec858f15ee32dc72d40418bb2156459f85bb0a5a136c246402f803a26a452740238bb215640cb858f08da10c428d4013804629cc0018013147d008e0118d65005e28344be8045057a2102017c013002a21ac0118d651af2012c4f589d109d22a8c414808306ea29ac33c8a1902b203d44da40239af2004c00a804b13d61d0c58087671546020c011829d077a274453583f71369008e55f8aa3021e2c04030804b0fe2008c395836f04a6011403387b5005e14c4297804080cf004c0118abf1546043c580872b06de011412983bd04f60454041876f0ece0054705886b14ba29d440a878b00c2012c4f58a0d0f6a36d4287910910720bd40709199130501163d48ab880472afc55180130106008c580804500ce283441f883d06c6262455c406795ee20941b183d709ba1d02022c7ef04ad01062db85bf0bc23132011c02316022afc7c6810f1545008e0098015040e0e94413401389620114011806d1886156c6a9810d02a600bc06d807b081e29742a2801300ce29cc03480411f3a087480d807f1c5e426203fc01d101e1e2c2628b370c0a164c48e85e3127248d407b806280d3008c2ad804500da103c103880d10822082020cc431aa604340d440239d3e0104011806701de2b8c54984b12459010601180451b9a1a441b480410e7e10cc0348fe71d8101a60118dcd06d21a44020873f0866135c74f8069052212a425886488083008c6e68369008a01047f3850b157e35ec035ca730c92013491a40419b9a0a4401180410b22162c085885a8083117422c846100822afc6bd8027044e01ac2c68dcd0522090c832406b9b9a008c1af80450bce34e420f921e8083019c011802101ce2a4c258878880473a7c0338045009602ec6e6829100461cac394836f045a2c34580804108ba1184013886d0f12069c08b87a30f8e1f0c2c681c31002078c1a440418b22162c08b885a8047011403380bb1b9a3a7c011804100fe163c2c884b100d501fe22e807f004d01ae2f180690026373403385830c92135c32b88688083011403380bb0046373414890650962010450b4069819a2b52020c79f1c5e487a011c04500ce02ec3488e9f0026012c0118117023201c4088836f071620b4307873500d211642308587008201ac5394069808a019c05d8dcd002621a46d4852f01c9008e02280670176008c21987351fce1642011c04500ce02ec6e6869100261cfc1ae80230bc601a457187a9092207642c1811d026e2102034c0130096011403380bb0d22008c2f3860f1d3e1cfc0668dcd06ba4c2453a866d014e20b408e806902964b02034c06914e5029e2c1811510d20514297803280473a7c022806701761a4439f80cd0042004c6d4858d03ae1164594811514e6008c020806b8cda0514034ca93246901063cf88030ffe1c541a0921e804729cc009804b17e2029c0a08759100629d41a192c08027019c022804b0ab23a7c0348013004603ac05d40238ab217646d480230d22116423084330862) (ReplayFast.packedGroup 6 0x293c02d80131406013452e854f007e02b41a389d1003202240d080cb0d9a29b49d088c080b7013452e854f0026280c40e89d11b2629aa027c04914de00fc0258a19005e26d418b80ad0026280c027933113a20d1c1bb885114ea013452e881d243e38f453686ad14d6293424f8a3f0d9a0fd404182d10a922cb4031404f8092004c506921f009a29742098013140600fc19289eb050a37ec0248a6f0096286401789b5062e494c02d84ad0dee28fc535854908a10126017806114e6000c51f8049231a013a024c06114e6000c51f803f009602b40098a4f003a20840268a5d231a01242a78a2d064a172c3b1404980c229cc0018a3f1042463401f802f009602b450c8089068d00fe01f8a0c808b0a3c4b585211f9900fe02280491002200c2e0803f0bba28fc0018a7300c229bc0098a03009a297440e804b143200bc4da8317015a1c540b08a6d11c227ac03d933113a2020c3668b2d05a20ddc031c743118e230478f894710ea0b9c6f0403f809228fc0018a73100620040098a03009a297440e8045005e26d402580ad143217ac3818a6b0082364c4e89045051e00fc2374049808a00bc02580ad1432004c5d088011006293c36985c10bc628b402480610dfa29cc535801d0ec6028c04481ab16b6029413640499006178c5d08801243e00bc02580ad14321c5402086a701110116506804d14ba153c2a48077149d00be506804d14ba0124022802f009602143888af900c50216024802f14e6000c03bcba1147d018e0098a03009a297440e8a6b015a01843888d6d14de28fc4008a2d07ea2aec369867900c63fac1bc90e1165a015c02e8623125240144308a6d132e1c8c0fe8de080c735b45168711147e018453780131406013452e881d0e861d144138a6d0c4638f41e74049808a00bc02580ad00260cec0248a730e2228fc3668b2d119221c4031804d14ba35b42a483f50421018e024818b14e501260178003147e17640244045805e04243828a730006396c51f402f805e1c2c400802f00c229cc527801314060cbc19d804502b500be527804b015a28640098a0314de00bc1978a0d009a297440e854f10ae29cc5738b911002200c5358a2d0bd61b4c2e0867908fa018c9988efd192e3462031ca4f145a11f4369804d14ba153c0098a03103a29bc256918b132e29b426c81550e86143c49b893d1286245456d8de10b4a132c042402f941a012c0568013149e31ec46a8915119e27ac0268a5d005e0104539402f8026280c0018177005e28fc4e88077145901060098a03009a297440e8a19009627ac18082851bf6293c02084e914d619e43ca404b814e012c0318a0c814f029c7b98998814f012c0308a190026280c4da80a7147e02dc99889d106ee0c2c05d804d14ba020c40e85490e8602f4408892709d229aa05ec04b0176266411e80628177062c02540b7809626645068c0700c5029e0258999014e0ee419e851e814f26642f389b5009601845378a1900262744185885114ea018c71a85950ab227ac6fd825f006a136c535404b809626645398003041a28fa025c99914e6000c51f85e70026280c71a8c090095018e4cc801300c229bc05b88cf121e24dc03180a70e61018e1068de31aae338c64b8062816f293c4958b7b118602dc1068de31aae390c51f8abb14d6438464a8c9e816f018450c804d0026280c4da80a7008213a48438a6b12c62742053c9b50dc20184527804d14ba153c0098a031c660cc471a8891145a390c093847d132e29b40aa877b21a224f44e8827b122a3ffc96d85a48113004c501804d14ba207452789b5145a4cc44e889990a9e0e4c23e85cb1b2629ac0448a6f014e193414c90d114d9029e2e5847d009a29742a7801314061684817890f14da05dc2748a728113013452e854f0026280c0308a73003a05dc61540838026146203dc3251742200c85280c508de16ac6de404f80c229cc267804f0dfa396a027c06114e6000c51f806114e616540098a0d174200d44f5832511e21bbc32182e308e600cc8628749153900d601a8a4f0bb2013c40183411369013e0278711136901a62ec85590b1a403c511866e809f487c2ec84f30ffd01060098388806b0714165804100d2293c00985590bb201ec345804f006a427c6d4858f0d7e05a442c82a1008501ee2ec820f0026303c3cf80b72186118c41f85590bb2353c125824504ce3aec6d48d7a80d301043658a4e808307141658013008229cc030899700d21db426c83bd25223d0c7178ef50da101a60e280611876265c0d882cb0026280c72d8715042a01a49d88b27150101a603081c51cb61c5410a85d917da004c501828500b70b2c5368dfb0c0d01060e282cb0026280c5278041133238bc2b3804b8e6201164e88177119d01062ec8393036207140098a03009a297440e82cb015a19bc311804108020d341bd82df119e42244b8805a80830c1405685d9072629b41658a190082265c8448292808317640d8801314060a1492b893f11ae0b5c04086ef09822f1c50c4013808a01a40448a730006020c02589eb00f609f40208013149e29b451f89b50d0246347178a2d1d422662034c08914e60114034923481130114041804b00f60104009826300c20b4c11b8825132e297453a8e0b077a29bc41c8983127202242a78240808b011450c4083808a28640538083147e)))) (q (q (ReplayFast.packedGroup 6 0x1254017800f11ca26643f487e50006002c01a802f001e237c7508a4e806b00940308a73005e003c1599093000627ac043844e804b00bc007800311be29741ab802f0006003c46f8a4f005e003c5e385c116c61b4c001806114e6237c00e83370016125447282b3212600944f58045019e06ac0518a6a804b002c23e802f0006003c46f8bc70b820184539801d2126018c0098a03050a3a0468c4003800600bc00783370016018c26982d316c62f1c1d38c0510d61b4c2e08a3f004a29ac00184d3005e003c19b8b63074e254c5ac4003805e003c19b8a3f000629cc0308b63074e00d45be81cb0d662d6201aca6b001e00bc51f800314e62d8c1698a5d0a92002c24a86d3074e0fd419b8063004b19e45f1402385d229aa00ac2e1105d003e005802f004600540128d371c5e00d40078eb500cd003e011803505a629cc00787ff003a0122007c02f0046009401a80151c5e34dc0058013001e19340248b7100cf27ac4e889b50406293a024c00b092a00bc0118015004a34dc0c482d3009a00d47178a7314ea004c50185c113a226d4527899914d60c444b9847d0aa2230201ac015005e38bc00584950bb2281c5d08e5b16e2499c3178068804b1014011c0250016125401780490b2a28fc2ec8023006a29d2011c5d9005e019c5b8802280cf38bc01740238026280c4f583cd0bb24cc44e8800b092a00bc4cc84c10cde0bec37785890102008c16a80ed119e234c0bb8b2114e638b4772404994ba0124012800b005e004c51f89d12662293c5368e2f0a9e11f44cc805121a2002c01784010026280c53787bb00c226d45398177025901460058495005e10041c986df0f7626d2024c02514ba002c0178013140628fc4e88a4f1c5a38bc2a78a73133200740bb85cb121e3182012ca5d0016125401780630026280c2b680030a9229cc0308a6f13a24cc436f80251c86293c23e877b14da13a470d8a6b0c464882012c00b000629cc0308a6f0dbe004c99889d1005e15b452e8549092a018c5018c0507ea266459681f914d62df409389b5048229b4008831106561a049af90d1046a226c23a8937016602bc7e19312801728b4005802513d600bc5b885dd00a1009603b802f0016019c012870f0e1201240358ef5178e421c53985c100060074042406b80ce002c0248077004a1c3c017807909a613b490c883115be01ac042801314060a144cc8083149d01ae0098a03050a00bc3268f9d00d5020e16588bb011602a203cc2cb02f617a45f64049805e13b4033800b00ee0094384802f0d96265c71c85dd178e1c3c369801314060a140268a5d00c6134c41a837500f215240ed88a1009101e652089af139629140d68a42804b184c5b3802f16c6004c501828510622b7c012807914e619344008f9d068201aa03cc07910622b7c0178b630026280c14282cb009a018c90c802514e6018440082f50682020c41a83751dae022451d8a411326290c33c8a6481130b2c90780891936266c3768986811329444ca805f0599020e017883115be2d8c0128a732432386c052808480f300bc5b189d080ef00bc005804d1062019c0098b7d024a1c0c52688d916c62b7c4f590f7004a29cc12e806b80c2018c10b4025a432004c5018003003a28ec4c989cb00ee328a005c067001600940358a3c804b2df4017400b80ce00bc04480a7005e2364041801514ea00bc384807909da2dc42538e0b015e02b401283a90756469405b8fb1001615ac0b88a86816f00bc19582ed0242336a012c02f0656009470d882f129631b40a883df0d11009617091a5004a3fba057c02f06561fbc3f892ab1c2a2e247228d41105604544a540ada432005452e802f06560bac17783bd010202b47e08a4e815b018c488898305ba29ba053c70f11b1022603389eb010600bc00a886b00d601e427692191c1602140448e391ac6386c052c6230ca9022600a8e0b10d629d40098a0313d60f34142806322121e3c5374085802a21ac0318013140628ec4c98d6b1ec9020e035802f0106005452e89eb0bba44a45e38a3f00c6152453789d1136a29ac0c281c8810717745b8802e80f329cc001875280cf019c5168079149e178c01787ff0da6136c5f38bc716e227ac8c685590d96265c04189bb14f209ac4eb40838bc600bc5b889eb231a013452e8bc7002643dc5f384db10060bd43658e39132e15643ff86d300c6280c04289b713721d1404184450946438479685bb1252155c2aa808116a2218456182d524ae19c41e58ab68107178c0178bc709b638bc36585591b52163c5728082810b178c0178b7113d646347178bc7002643dc26d880305ea1b2c71c89970ab21ffc3698cbd036224fc46b82d701022d7424384a31b52163c041d0990086122a01acb71006a27aa033ca2d0bc600bc8c6859500c6200c1958341066e0d0c4f5801900ce1ffc3698079009a29742a78a6f136a29ac92989d1133220440c280af1c5a2ef45394079805e46342f188030656004c19b90f713d60d0417a8013140629d41e6802f14de26d4916860700f101ee71686ce80ef05dc48740638026280c40e8817009d016e41e92451a9d013e56c8a5c8097013452e404993360ac44c340419422488450d403f85722b72017ca19007e0124537804f005e0c9442b8a7300822832017c04914de286444a8a19005e26d40258049009e) (q (ReplayFast.packedGroup 6 0x20bc44691be8133053404c40c98232177c00b90d90191024e04987be82cf09c40c440d99ad21dd204cc0990193177c56840b393d6274417e8054812b09c48118d891715024e354870d04e21d3a013c14f0096005c06c870723ae02545d280270126059c28184c3097a35943f687ef0d1a03240618c4501664b0a0c4c77717b22e24152417f862626d2007c707002e003a0bdcab30a95028661283e100b602848ea4173a04e40548cf4171886a2bc20b3c68f16d90496093812482c70f241308cd882c30f541b584cd164a106c6af8cca824b0494013415f8966400c03f4121873a407c5dc926b05860b1c1909082823f048408f803282b720a44138125171103ee0f880fa827b19ec0f8817f01f706cc0b140d1a37a47d2059c13d01f5017640c89190166132c2fe4057949e29ac00287491c72015c5398bf7147e1d0c41388291e9e140c2758b590792046c7af8bf705e21f24311864d1d463004191804b0a9e0a3c02e8a0314da034423f844b13b503461e4864d1d46012c2a787430e9a02cc48789370b46020417782ed08320d143c5827303aa1f4a059c919115a3c4c14580dc80bb0c8c147896112be2dec4868c910b46014c04084b505de03440e9816480af1b5c02b87490e86056a02bc04b0a9e00143a1802517ee209c31180b30f92280c5368999143228fc3a6831b22463c8c481895f00ba2b0402b415b96b229ca02bc0571ec5056637a89bb0df628ca0abc6810f2e2dca0aac96103da257a0a9ce3d085e063a05dc27b21ee0e5c343408587c202ea03ccaa100f20bfc042415184fe14d2015c7e50055052e3f382ce821711f408540f1804203c2073c68d01cd05262ce8436828b17cc32441418be6191209cc5f302a500262f98008826717cc27340fb8be603ea096c61914b9049e31e8a5c824b18ec52e41218cc6297208fc65f14b904762b08a5c80571f9c01540498db2012208bc81b0381044636d826a811b0c1c046410d9892297a085c5c9047d04262198de88183030494d410587c20dfa07cc54f04f103de40d887681eb0ca40e340f1823605ca026c04d0821000e001802e81df1bec16c40ed8df61752075c70d115d0256383809481cf478c07840e58b2a0a1a071c3a70b9d03865868d6e8143094405040db903219c206cc70722ad034e2ac8222819b0ce40ce40918c7e0242065cd5b00a903166df80548183476402a40bf93a20c3c50c40bd800200d205dc7a5107d02e63108a5c813f1a34347809e816f026c697400380060f12059c00303ed02ae00180aa815f000c54440ad800617ba054c0031d4d029e0018b06814b000c42740a380064932044c0030f39021e0018dc8810b000c4de40838006288203ec0030bd901ee001834a80f3000c4f9407780062a5a035c0030be101a6001871880cf000c389406380061c5a01ec003153100ee708854f007a00ec4a8891f0bfd01862c685910bae3f9202ac00314e100060018055000229c202ac79f061a1d8482c882900aa0ea438f8b8880ab416402a8761061a1e7c026811b0762089410f832d228a1a44623916680ab1d84186879f180620a4802871f1e9d000600192d320e60002022c0050026293c4f58a6b0a9e19e48d4827d1f150006001804500261e7c0268a5d004a3eb42ce800514e627ac5278a6b140619e436b82850a9e066c024890f12c228b40008d9d2352266406989d0805719f433f802a809319e42a788ab0b9211f402440518b9211f416d4049915a047a022c00300920c3496980450f3e1d7c22b868b0e72101c02683db0d0a2e6c99081a50d05012660780490d161e7c3af8739008a01342948809166e295a024c68b0f3e1d7c47740458ebe015201ac003006a3ccc14b83eb008a0bcc1248d5f009206fa01ac29707d60114179803502da09241b08c28806b000c0288045006a2c4c268403580a20a5c1f58373008a0bcc0268769006a4cfc14b83eb22a50146022805111f60a5c1f582f300c206fc12888092355018614b83eb06e6013401a813d271d0146001804996264b4a022c3eb052e013402280c106d5011602283eb052e0134024824d19b10126614820b004204e2022c3eb052e01340248201008901269068034808b4e3c0a08d4f1e92336201ac36b07660dca009c013049e01344054013802600be00192108027004c05c913b000641cc969402580064b4a009c00315ad003e2f284be80170a147a58c8680070114012800b092a004c0e280490e2a000c53980350dce00bc00785950b9600740288a7515b229742a784ab18c227ac489844107c2079c59081ab18d61bca028c0250016125400981c500921c542cd80038006003c01783a7075a20aa024c02f16c6003a009c013006b00bc0018e2f1331004e0098045006a00942a789e514b900d6017800f00060cdc0268a5d0a9e00d2009c013008b00bc0078003066e00d65d08a4e8027004c01a8a74802700bc0078595008a29cc00e8b630da6002c23e85cb00c6004c50189b516fa29ac33c9013262a31ac1f089ea808b003c0178b63004a01ec00140358016172c0288831004a000c005922d00fa0b4c13c8a5c804b003c1598035004a26d201ac00300161254017800f11ca2662012c035036201140058025009a003c01790930006004c46f8a7514060f340318305095603847ef4045801e0acc4da80030016) (ReplayFast.packedGroup 6 0x29ac4f58a3f1e6203ec52786e90e3600aa001c089001638b421687c921ee38e401e814318da02cc4e8804b14d627ac53680fb1406370c2ac8003037a175c0489115031e377c3c140038ab21d0c0e289d10096100451680fd1e461704043813b031e0cfc0018d4f07c6038207ec96112ca25a449588ad129a2c8409e869d19d239740da8ccf117a125c12d87c081f7001453589eb14da293c79886e904fa19ec0cd40f780160dd45c482a908ca11ea06fc99913a2317c51f40dd80160f547c440998136037404c8f7908a903761c685df15562aa206bc9eb1332337c52740d594ee28c40e78c6680bf27b44e1898b13c6017c633407b80f6002a066c4f1136901ee19a8a6680f329145408a0913ae26ec2a4827f02fe201a030c1070c6500ae3fd895f121a023c4b08b7b02e201ec5618919118624ac13e88ad0fbe19f401581870eaa0aa415687c50d4a0df42ba8863034a228c47c864f025101062a48d7c806f153c2fa400b806e02940538bdd087e046c020800b0096018403b814111f62b4a020c04100a9007e5bd801f1d4a150a020c037014a002c4e8804b00c202fc053800117ba10fc3b883750c4601e402089e11426287413e854910321a044038d490fd626ac22288cb0e023532020c0a7008201e601b80a517ba10fc08d80010016012c03080b50282058c569404193d6029c02080dd006e029421f862317ba0dd43b880010016274405f804b00f225843fd86d314da152440c86811a921fac22288cb253a1b0203cc0a700820374052804b0a920004031c23514d901060058cef13a100de02a80a500c200dc020807900ed010653580dd001602fc02e8961006e029c052800b0096152400080b50cf2058c3e49331115900de0528063014a012c0308af9014a002c4e88061008227ac13e80770b2a012c53688190ba6286471c80bf115a221c45388cf1252230446e8a3f070e29ac3fb80a702ea23ec44c8a031cee0ddc0c9803702a10106052804b0082029402580611062002c4e880cd01ba152405f805d12c238e445680a711f643da066cadf008202fc02e89611c7233bc456405d9e4629aa020c81914d9005e6b58fed13f9002e02a80a500c20104005805d015203f40fd400b814a018c02080a50096018400580a903f603346728a3f0a9201344678730801701042e080a50096018405481fb14da28644f58819060638e406f8a0301ba152400583bf010206ac9298acb0e1a0ce400b81e501aa035c15f8bc281bf010403080a9014e029403082f080bb0104030807680830174052804100f302d405340418082017414780a5014e300c1e48ea30ee22d3c0c58a7b04e606fc196834513b901760528063014a010402580dd0a92029c8c18c0319ca2f743b88f4f169e140c0c58fb700f21b4c02bc7fb12c2013653689eb14060a1411a4041814a018c5358a1914da02940208061009a029c05a8a4f1406460c31180dd10622b7c1e4864d0f920a3c025805d01ee26d419083af1e462f640a0831b169e140c02b83791332037c5168017121e1c3425e84751aed03de18c835081bf280c33d8061014a20c456f804b16f624644a188ad0aee31642ff85fd051a0a2c225872301be132442f87991561017633d896112be2dec48c88ad121a2b0403d85790bfe0a346bb805d0202037c3a681550f323d4206ec061147d013614780a500c20e741f5804d0241010653580a702be29b405291830c46012c030867b1032280c51f8549034e278407b8285135622b444388a70fd635244b089291202237448e8453089601042bc86d707461c340298339002e05bc0bc80fb0d3e1d0c3a6882901ba0dd40f7860282df0794162816f055d069e052804b00c228fc2a48a03103219ec4f58303050a32320afd183073a0a445ca8bd9220e043c0af41a596f63a945bd85490aee112c7938543003f15245bd89190af2007c78941758e9605d20d0d183180604920cec767104e2dac08d868b0e761ce410f8baa832f061440c85490cf61fec2fa896105020a0c4958b7b19d21a840b88f62831b1fec89189610c46230c780882e82eb33a443e41718a9218a48a340ff8e862f6434f869d01fe2b12067c54901ed02ae02c82ac80f71524229862480c3018405280638002029a030c0cf00c2029402589d100aa029c53680bf015645b40ba881914d619ec03185950ab2175c05a818f13d6353c8e98245077a097c03d818d0e1a26d203dc8271a363472031ca0304fe015402586d70339018606780a50096274403082310f9201540538a6d017e280c055843f032e1dc413f85d10da61a040ce406180aa033c05289d1009602fc0538a6d22da2064501827f1c721e340ce80b5019e029c055916d15a624bc2a0855900c2209c59485d10452089403187d90f4e353c0198841031e33cc2ed83fb00f6006a030cc4f1a3601842da81710159067652780050337153c55741978ee2065a0bac43f17ba1dc4594822902e9065e2ac843f17ba24bc594863f045208942a0844d0fb212343d38d4f1a3e00ca0c9c81d01be0f020b8d03302e106465368f311c0629ba030c55900c1063e8dc85b8819f2fdc05340838ab201b41dd81b9019d01e603c86150105010e0218c8a831b1e9c62787d483171c045f9401b83be0784386801a801b478c8c2800c83131fbc3498691139d053620692b307fe))) (q (ReplayFast.packedGroup 6 0x8e005802704e2010c02380230ee21c0476a8ffd00c201bc03140618ee21494281843e808f18040054023804e002c5d18027008629d451f800b004e008c0b3806f00aa07ec02380611f661f240ad806b8f1a01aa030c78d03f63a5440f80b30ff625844b28b21007224ac4618b7b016629ac4e88a6d1e5228b455d89eb17a633a43a587df04fa11e402c857d00c20aaa037c0990125011e013804314ea009c0118079008e002c3f0806f147d01e6005816702b501be3c681fb102a00e47d9806b94d601a62a489d1145a4cc4501867903f2401c44182a702b900e640a8a6b13a228b44f5867903a1008e013804314ea009c0218039008e018c3bc800b04e21c345f08b89004604944154063801609c43868be117121efc3db882f076e094c6564023804e00e402380a900aa28fc40a8e39004e1524031802300cf29ac4e8933113322cb418a869a80c7015c02fc6d714d5015e0598549102a38e400587fb12c224ac4568a1f21ee35944e8828301fd011e00582710e1a2f845c48d8e8073009c0218a7500d602a401380570072015402f8047147d017e08e800b064e008c0fa811f0b7216dc75f812d0172049c872404793a229ac3c680b30ff625844958b7b1c72002c013815b0e8603fc06a805f1026153201cc05700aa00e4011804680af002c013876100ae056a02dc76100161e8c984911315e9015e013800b0fc21d841388039064e00541cb8047947e27442a48815015229ac5018a2d165a07e201cca3f0f1a02a405987fb12c220542a48e81115a287c01c89d080871674005403d80160e5c0b04039902a02cc4f5854904fa074401c869a8057056c3bc8bd9024a30ca014c00b072e0f5c20f4027802e0152011c00b064e0e5c1ea88e7052e248c83c8f891a7249ec1054017804e002c044800301c60e9c45a804b1062008c0a08021023204546da8c9900f60bd4054802915be005c01580431376201c540402b801602240118003002e01bc01388b501c6012c0a0811500f600a403e883115be02a400c83a7004236d417a810f1736046464c8b5904f63fa488386b71db2056402b40178006009c0058089116a038c02580230282045403d802910622b7c0548019074e00846da82f5021e2e6c5ac87430c461d9c0578a8300ce2584495801704f61f9c88381790d3e29aa00bcb7b00fa02a400b8577088a3b6455d40298006009c0058089116a038c02580230282045403d811919320e9c0108db516b21b2c0378acd00561fcc01491e30862116c035818f0b7619ac626402b8fde1abc88340298016022436580270006038c02587f323c60ad435e8069090e110c084852b0265008e013800b000600a4716802305ea0c7c0158005015e1fec4b28b21018100ae001800b0112008c18f8b59116a2ca411582270b86147471680e3074e00ac41e8c45031e16fc8f48585189a2d1a015cd4f0cd60f8c97b40278016022400180e3116a012c19980230282002c0448003116a2d6419980e107c60f9401983db074e0ebc08c87ef23fe4cd46368def15c620f2011c00b16b222d428e87d08007002c044804b10622744001821523ae008c0bf8047000a2b7c015803d004e26ec52a89f1100e0234540878b033900ae00583e1020a20fc8f48ed502a601a2013c08913a2002c001802302fe011c002802b12be24344b28b2112c208544188adf004e012a023ca6f0016022436589d1004605fc00191d7042a011c1f08c250142016c6a786690cd602a47ea82470056107c4b0837517122c344618507154a027404f8b390fe5011e00580890d96008c00191d7042a012c01e804393d626d47988a3f14da15247c2402394de0224001800b016e0854418802315be001405989d1009600ac4b0896512be2c844868026807b002c87b83db0175009e46189eb1e62293c13e8e5500c61b745b580f71459008e04480030046002c8eb82150b8202a40fd833f004e03246c240238016022436580b7016627440158023188a21047b483bd0f9227ac5368681088d00ae06287fa8047002c0448003016e475c6a783e301761b2c10a804b15f2018c4b040038046002c044802b008e0f8441f91e9184a000c4e8804b1e92028401e80a900f205fc05480c6807b002c1f0883f23d230947a480a10a621ec412381430ab231b40688b89161a024428480ad2132419402140238006002c044802b184a0f8441f85310f1627440bf88311c7a38b4862800515be03d45418965164229ac03e801900ce437c23a8cc1004500ae537803d01122744001817f009603ec044800b0056050c01e89d1000615640ca80fd0b8204ec0c787831a9e089c11083e304aa1e2c4f58a6b022226d207ec003007a27440bf80c7950625844958cf0807b02244e8800302fe02bc0058e2d0d9610bc01590f714f219e401e40038112000c05bc00b184a0f8441f8531018e47a43d88f49016e09947f0812f0fad031e005832707c2309441f85311c7a43145718e1b018e04dc07082ed207610747bd873f09fa2e22001c00314dd00f6044800b009620c471686cb15be001421787fb14123fb44b04003800600ae01e80b30112002c4e8804b14d627ac51f8f3104fa152433c802b03a222b444388a70b2a1b2c49b8929118225141098a6d1b8606d4870856901b606443a58ccf111e109c47688b710fe39e40f9402b800a) (q (ReplayFast.packedGroup 6 0x12c00089d1004629b4007807d002a010400289eb136a09f44034015802a007c02589d100d228fc31389eb003a0432034c07100f1003e0148015003e012c00089d1004629b403e800f00f601bc038806880df1a040378a4f13d628b42a7805080e30f6c3808271067e05ac06c8094801f008c007801f009600044e8802314da01f4034c681000a293c4f5801d133209f40458068801f005423386ff000a27442f2800f0206221472887750d7a05a403889550b262c34087837100ee2bf203cc70104e20cfc0b580950eea053c58781b703f601e203ec055003e01f401189d1002a00a41f08001006a012c002807b00ee1bfc3fd8a030dca28fc4da8f2104e2266412c8c27056e309203ec0550052005400f89d10b3a0f8400080350096001403d80770ff6293c50186e514da153c1c089b50d020544138832700a6106c21086b9009e044c001407b800a01e603b80cb0ff501de4b08177140501be37286e31359005600a80548017002c0bd400380060512035c003017900ee005803a8093002c02440518016014201ac003006901a6005813e80cf002c0cc406380162b02030c00323890176001888a80b7002c25b40598016488202bc0031b3100960018024809f000c903402f800600ba023c00b1159011600587248087000c542403d800627d201cc003134100de0018a368057000c52c40278016208a00bc003137d00565358003005e000c539800b003e27440158a0300021b5c00b874914da4cc40bb838112c23c8c2e080050b2a156400a84451bb224cc58f88cb12ee0aac4118053004d00562c5858f0c46014c00a402b80060094025859d017a0112013c6231a39005e001802f00aa28fc53580030016005c059802703f61e3400f804b000200d40344029800629ca013ca3f0006002c01380bf01660bd44e8817f0e1a09c4014801f0096000405e83e10a9238e43eb907922b627640334029815203ac03b4027947e005e5358003004a274400b80770047167400f40178016007c02580010a9238e4646800304fa005c05e89ea803f000c051401784fe280a00ac00b05562f5c411401397aa002e009800380c6015400a89b5004e000c00b802b00163fcc00f802300860e9c5ee89eb000a00a45354023804e000c0058017003e3fcc0114029947e29b40678a02803f002c7f9815e8007015400580031746000c00f8771007200f40138015005201dc4f58a6d1406010c53a8699136900a6001801f007a1dc401c802721ee00ac0598015136a28fc5368549100d008e00a89b513d629d453686991405007e00580031746000c0158029000a000c01380b3002a29ac4da8a4f13d63cc44e88a3f0de20d440c2819704fa25844af857114da230c3ef890d0cfa3cdc0008761011e0dd453a8023105e19441a78623003d00a651f854913a2009c4f5827d14d600544da81850de2000c0218f310166002c200881f0cf2221c24e8037125223041a786a108a60862013c00b004e00a4147831f008e002c0d088b516b20ebc2858140808f002c1d38ffb1c020ed2014c0550052274201ec00b002a2dac82c8233171100a601380290056002c00a803d17461a2c3ee819d20b2016c06587a10c4603d406f403d8016009c0148a6d1746002c3b88039266200544da817f005628fc2a48807015207ec19485b3225900e66b2800a8053002c013801500aa00a401e8039072e0f54473829701ba3ecc0158ba31a7202a4066846b083e09bc1058d5f238604e407888eb0e8645ac3fd8961125627445358cc5136900f6013800b0eae00e60058027174600a405a8055002a01bc4e8803794ea05fc40a8a6b136a280c9988a3f030a152401b8679110e24a446085731d6d00de13f817f102e29ac4da8a3f0de206141a8896112562dec46187b31e4e22b41568e631cf21f1433e8f6309ee0162014c00b004e00a401b839707aa239c14b80dd007a0ca47e48d3905e611ac20f816d04de082a01bc06f0052015400a87c9000a29ac4da8a6d149e27449988313006d00a602a800b004e2e8c00087610eae008e53a8a0313a209fc00a817f000a205c53589b5149e312451f86f1030a0d440c689610856114c4618f271cc602aa00ac00b004e00543b887011ffa09c40308be117122f7200ac0270046011c5278027002a00a401c804f0016015c0a487c921ee008c02a80050166153c5358e391919015e00a8a74809f000453a4039802a013a014c0150046009c0058271064e29d400583c907c235d40824015804e01ac4188029001609c41d3833317260b247ec8d91026a2f6400a814c805301bc40a80291c720154011800500d6009c00580b300ba25845d18041147e22b450f86d700ad00a6005802717461d847f9806b00aa09c4011800500de010403c8a3f11d600e43868be11b12050408a802880f3205405990f70f7a29aa037c02b004d005600582710e1a2f840498b89002901ae02a8023000a01ac013802b14da01e4369806f01f2293a03cc02700160c9c138800b00f22e243bb8d21104d01e65b0800a805700ac005406b804e01e4005876100d6056a03cc00b064e0e5c1ea8c1e80d7205402a8023004e00140058ff300c601e424a806b147d01e640a80550046009c002876100163fcc031832704e201bc6c48ffd237a106c5c4853f00d6289a037c70d1459018e0138ba30015) (ReplayFast.packedGroup 6 0x1540008aef000a000c0108024800b017c000c025005e000c00f83db007a00dc0088005000e004c000859d001249ac01d801700562d0423b807e8013007c000800307b600f401b8005000e34e40088013083e11ac1378d5d00fe005c00c8df6800b00a4004801f005e000c003803f006a37f402588fb000a1fec4af890d000e007406b4005800623ec00240098012007c0128003000e004c008800b006e49ac00a4009800e000c0078009001a012c42a80a7142a263c000806b0b9a153c8c88a6d13c21fec045896112ca257c011806716422434144814b0936256c7a8400d814a002600180130022002c0208039004e00cc00680430036012c01b83db001200f4016807e8037010c71c8003008200cc029803902f200440078031000e211c0448045003629fc4d18a5b07aa051c34f85cd13ee3d9c498889f0161010e00180130022002c02080331b9a0032007c003003e003c47d80a6801f004c84f804b0022002c020859d004e00dc00786950ed20022018c749006200fe000802e8063211c052803107b900ce019804280631d240018031008200e401f8042801f0624007400d801a003a01fc03f001d0116164800e8087068c007404181d2003a01ec80d001d00ee098800e8073060400740379736003a019c399001d00c6117800e8057335c00740279c02003a010cd4b001d006e5c9800e803301d40074017858e003a00ac2c3001d004e148800e80230e44007400b8666003a003c025001e000c24c801e80070094001801b008a006c00f80030022004c00b8039000e001400a80370df6002c017401580ae00ba009c00300360134017800f0036007c0088007000a012c009802b0042039c2208057184a1dcc326880902ca1afc2228a4f147e28b423e89da8027003c008801b003e000c17a807319120134007806d009e00640398b990882039c0108015256211a402184fd088606fc0188490802300a400d8003009a00bc007801f1732026c0088001184a01743268809001e007c025804108820a3c015801b00060bd40b28a03249e0b044da8a6b149e13ac1ba8013147d004600d801f0022013400140118022003a00dc003007a00bc0078065004e00cc35d802903f6007c0258a03005629ac4f58a3f003628b2013c00f0066000c01d81dd0d76009c429899e807700bc01980030076011a01ec033008d00ee007801f0b3a0194019804b13d6280c5358a4f009228b2019c00f003e00cc289802e8067007c017800f051e06ec3e5808500650086007828f06aa008467c4039802e0c1c01e4027807a0c2401c40138b8a19e4013801312ea25bc496891111d2018c4a491690076016a024c285009101364ac89b4808f27ac1848998808b26d418e89988087003c2c8858d0d6a1184079402b8c4e28fa011c7fb12c2257c0238ac3121a112200dc549050a0162001c003005d0066007846700e6179476f859300da086c5868130802b003c19a8ae100da0a3c07387f2802311045cc800f00e60b945dd4003800600a2005c00f0002010c340804b08822e6445c81ab010200ac0308888800f003c191812a8007009400186e5001e002c35d89b48007001c005801f0002012c00a8011000600143fd8961149e153c0264011801e007c0058007002a1aec20080010f72021c3fd896512be259c4378b211586227c50189eb14da26d49298a2d13320a1424d8011163a03b4077815702460732001c00f00161aec00c801f0002012c00180a90089005600786bb00020a3c18f83e1088222e40fa81ab000a025c0df87fb0b522b844b2878b0dfe2c843794007801e0cd400586bb003e00040258023000e01440cf804f0b8227ac00a87fb0d02258400d828506ae011a028c01f0002012c0fd80458ff6258451f85490099008e00783350d76012c22088b9184a001440487fb037e05944b08c890a8e2dec0298e4d147d002e00580248037277c4ff89fb0a9e008a005c05f001e006c00f80011c721d24025804500161fec00281fb015222e4003400b92c2257c495897114d6280c8b48b4b147e26d422584530306189c2a4800b00d221f2022c00f0036007c02289610ff607ec03280a8808b003c0008749009624ac5359169147e2aec2a480650a26013200dc01b22d601443fd8045003d014600d916b003e00043a4805080d30e0c013405192c224ac4af8ac312ca2c844a18001009629ac5018a6d136a2d2c06d817d02f2014492989eb009a38242ab855508490146007828f063e0f842208547035607d492b878b0b5222e404b401b80be007c022801b0ff501162ce80048037003c00f805104e20ccc000874912c2257c5618a03008a003c495801f0002012c535804d13d645a45a5854f1c1211140bc8a4f035638c400d4045801e007c00087491c72280c4b0897100a2012c1de82c906ea009c4a188db009a29b44f585570aaa17dc06d83cb022e07c40224051801e2e641f0831f051e144c5fc80510eca020c061813a80af003c18f86ff051e039c0b9404f801e0cd42ed819e801f00bc012800f003e2744027817f00a9013e00780b305ea0f84000803504e21f5c210804f0226015c9a0805184e222e4612816b250e0ada011c6e300a1003e007802480071bfc2eb80d308ce039408c84c30a7e000a007c00f00a9005652989ef1462384c4dc85c902161fea007c029003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447209 : (runProg 6 (evenMask 217) (s2447209,get4 s2447209 0) p2447209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h48 h58 h59 h64 h112 h115 h122 h123 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u51 := (R (R (R Z4141 u48 48) u112 112) u115 115)
  have good : Claims4 f s2447209 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,Z4081,Z1041,Z1041⟩,Z1587,Z2300⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4158,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u51 Z1763 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u70 Z1944 70),Z2686⟩,⟨⟨Z856,Z3882,Z856,Z856⟩,Z1488,Z2150,Z2801⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3172 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1638 u128 128),(R Z2328 u125 125)⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,Z1263,Z1825,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3749,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,(R u71 Z1991 71),Z2721⟩,⟨⟨(R Z892 u66 66),Z4030,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1517,(R Z2191 u59 59),Z2835⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4116,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1685 65),Z2374⟩,⟨⟨Z558,Z3563,Z558,Z558⟩,(R Z1317 u122 122),Z1850,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3801,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,(R (R Z2059 u72 72) u112 112),(R Z2752 u125 125)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4047,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1537,Z2223,Z2882⟩⟩,⟨⟨⟨Z440,Z3320,Z440,Z440⟩,⟨Z1191,Z4135,Z1191,Z1191⟩,Z1727,Z2420⟩,⟨⟨Z599,Z3598,Z599,Z599⟩,Z1351,Z1895,(R u51 Z2654 51)⟩,⟨⟨(R u1 Z808 1),Z3859,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,(R u121 Z2102 121),Z2781⟩,⟨⟨Z999,Z4064,Z999,Z999⟩,Z1567,Z2259,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3104 u122 122) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1051 u69 69),Z4086,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2304⟩,⟨⟨Z481,Z3382,Z481,Z481⟩,⟨(R u57 Z1232 57),Z4162,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1777,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z661 70),Z3713,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u70 Z1950 70),Z2690⟩,⟨⟨(R Z866 u2 2),Z4016,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1494,Z2161,Z2805⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨(R Z525 u67 67),Z3491,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1291 u58 58),Z1834,Z2570⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1407,(R u71 Z1999 71),Z2729⟩,⟨⟨(R Z897 u66 66),Z4034,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1522,Z2197,Z2846⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u64 Z3266 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4121,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1696,(R Z2379 u112 112)⟩,⟨⟨Z566,Z3569,Z566,Z566⟩,(R Z1321 u122 122),Z1866,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z751,Z3823,Z751,Z751⟩,Z1423,(R u57 Z2070 57),Z2758⟩,⟨⟨Z973,Z4051,Z973,Z973⟩,Z1545,Z2231,Z2892⟩⟩,⟨⟨⟨Z453,Z3328,Z453,Z453⟩,⟨Z1198,Z4139,Z1198,Z1198⟩,Z1736,Z2425⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,Z1365,(R Z1904 u69 69),Z2658⟩,⟨⟨(R u65 Z826 65),Z3864,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,(R u121 Z2109 121),Z2785⟩,⟨⟨Z1003,Z4068,Z1003,Z1003⟩,Z1572,Z2269,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z3112 57),Z161,Z161⟩,⟨Z1057,Z4090,Z1057,Z1057⟩,Z1621,Z2311⟩,⟨⟨(R Z496 u3 3),Z3390,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u121 Z1249 121),Z4166,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1797 u67 67) u115 115),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3719,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u7 Z1962 7),(R Z2694 u115 115)⟩,⟨⟨Z875,Z4020,Z875,Z875⟩,Z1508,(R Z2168 u122 122),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4108,Z1110,Z1110⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨Z550,Z3510,Z550,Z550⟩,(R Z1295 u58 58),Z1839,Z2579⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1411,(R u71 Z2004 71),Z2738⟩,⟨⟨(R u51 Z907 51),Z4038,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1528,Z2205,(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z417,(R u64 Z3273 64),Z417,Z417⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1707,Z2394⟩,⟨⟨Z574,Z3575,Z574,Z574⟩,Z1339,Z1880,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3833,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1450,(R u57 Z2078 57),Z2764⟩,⟨⟨Z978,(R (R Z4055 u48 48) u112 112),Z978,Z978⟩,Z1553,Z2238,Z2904⟩⟩,⟨⟨⟨Z460,Z3337,Z460,Z460⟩,⟨Z1207,(R (R Z4144 u48 48) u112 112),Z1207,Z1207⟩,(R Z1744 u66 66),(R Z2431 u112 112)⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,(R Z1373 u123 123),(R u6 Z1918 6),Z2662⟩,⟨⟨(R u65 Z834 65),Z3874,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),Z2126,Z2790⟩,⟨⟨Z1022,Z4073,Z1022,Z1022⟩,Z1578,(R Z2275 u112 112),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z3122 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1077 6),(R (R Z4094 u48 48) u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1634,(R Z2323 u125 125)⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,(R u121 Z1257 121),Z1803,Z2547⟩,⟨⟨(R u70 Z677 70),Z3733,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u7 Z1976 7),(R Z2698 u115 115)⟩,⟨⟨Z882,(R (R Z4024 u48 48) u112 112),Z882,Z882⟩,Z1512,Z2181,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3237 u59 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z554,Z3524,Z554,Z554⟩,Z1303,Z1846,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,Z2038,(R Z2747 u125 125)⟩,⟨⟨Z926,Z4043,Z926,Z926⟩,Z1532,(R Z2219 u123 123),Z2859⟩⟩,⟨⟨⟨Z431,(R u64 Z3282 64),Z431,Z431⟩,⟨Z1181,Z4130,Z1181,Z1181⟩,Z1721,Z2399⟩,⟨⟨Z579,Z3589,Z579,Z579⟩,(R Z1347 u59 59),Z1886,(R u51 Z2650 51)⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R u121 Z2093 121),Z2768⟩,⟨⟨Z990,Z4060,Z990,Z990⟩,Z1563,Z2252,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3352,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1214 u72 72),Z4149,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u51 Z1749 51),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z628 u69 69),Z3665,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R u70 Z1935 70),Z2666⟩,⟨⟨Z845,Z3878,Z845,Z845⟩,Z1483,(R Z2140 u58 58),Z2794⟩,⟨⟨Z1034,Z4077,Z1034,Z1034⟩,Z1583,Z2283,(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1043,(R (R Z4082 u48 48) u112 112),Z1043,Z1043⟩,Z1589,Z2301⟩,⟨⟨Z477,Z3376,Z477,Z477⟩,⟨(R u57 Z1226 57),Z4159,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1768 u3 3),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1382,(R u70 Z1946 70),Z2687⟩,⟨⟨Z858,Z3883,Z858,Z858⟩,Z1491,Z2154,Z2802⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3183 u58 58),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1639 u128 128),Z2329⟩,⟨⟨(R Z521 u67 67),Z3445,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1269,Z1828,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1404,(R u71 Z1993 71),Z2722⟩,⟨⟨(R Z894 u66 66),Z4031,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1518,(R Z2193 u59 59),Z2836⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3261 u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),Z4118,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,(R Z2376 u112 112)⟩,⟨⟨Z560,Z3564,Z560,Z560⟩,(R Z1318 u122 122),Z1851,(R u51 Z2597 51)⟩,⟨⟨(R u71 Z732 71),Z3803,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,(R (R Z2061 u72 72) u112 112),Z2753⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4048,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1538,Z2225,Z2886⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3321,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1193,Z4136,Z1193,Z1193⟩,Z1730,Z2421⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1354,(R Z1900 u69 69),(R u51 Z2655 51)⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,Z1465,(R u121 Z2104 121),Z2782⟩,⟨⟨Z1000,Z4065,Z1000,Z1000⟩,Z1569,Z2263,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3106 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,Z2306⟩,⟨⟨Z484,Z3384,Z484,Z484⟩,⟨(R u57 Z1234 57),Z4163,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z664 70),Z3715,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u70 Z1951 70),Z2691⟩,⟨⟨(R Z868 u2 2),Z4017,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1499,(R Z2164 u122 122),Z2806⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨(R Z526 u67 67),Z3496,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1292 u58 58),Z1835,Z2571⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1408,(R u71 Z2000 71),Z2730⟩,⟨⟨Z898,Z4035,Z898,Z898⟩,Z1523,Z2200,Z2847⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u64 Z3268 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1701,(R Z2381 u112 112)⟩,⟨⟨Z568,Z3570,Z568,Z568⟩,Z1322,Z1869,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z768,Z3827,Z768,Z768⟩,Z1424,(R u57 Z2072 57),Z2759⟩,⟨⟨Z975,Z4052,Z975,Z975⟩,Z1546,Z2232,Z2897⟩⟩,⟨⟨⟨Z454,Z3331,Z454,Z454⟩,⟨Z1200,(R (R Z4140 u48 48) u112 112),Z1200,Z1200⟩,(R Z1741 u66 66),Z2427⟩,⟨⟨Z612,Z3641,Z612,Z612⟩,(R Z1370 u123 123),Z1905,Z2659⟩,⟨⟨(R u65 Z828 65),Z3866,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),Z2112,Z2786⟩,⟨⟨Z1004,(R (R Z4069 u48 48) u112 112),Z1004,Z1004⟩,Z1573,(R Z2271 u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z3116 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1063 6),Z4091,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1624,Z2313⟩,⟨⟨Z503,Z3412,Z503,Z503⟩,⟨(R u121 Z1251 121),Z4167,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1798 u67 67) u115 115),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3721,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u7 Z1965 7),(R Z2695 u115 115)⟩,⟨⟨Z876,Z4021,Z876,Z876⟩,Z1509,(R Z2169 u122 122),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u64 Z3219 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1116 7),Z4109,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),(R Z2353 u48 48)⟩,⟨⟨Z551,Z3512,Z551,Z551⟩,Z1296,Z1840,Z2580⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1412,Z2005,Z2739⟩,⟨⟨(R u51 Z913 51),Z4039,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1529,Z2209,Z2856⟩⟩,⟨⟨⟨Z421,(R u64 Z3275 64),Z421,Z421⟩,⟨(R u71 Z1156 71),Z4127,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1710,Z2395⟩,⟨⟨Z575,Z3577,Z575,Z575⟩,(R Z1344 u59 59),Z1881,Z2647⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3835,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1451,(R u57 Z2080 57),Z2765⟩,⟨⟨Z980,Z4056,Z980,Z980⟩,Z1558,Z2239,(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R Z1210 u72 72),(R (R Z4145 u48 48) u112 112),(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1745 u66 66),(R Z2432 u112 112)⟩,⟨⟨Z622,Z3656,Z622,Z622⟩,(R Z1374 u123 123),(R u6 Z1920 6),Z2663⟩,⟨⟨(R u65 Z835 65),Z3875,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),Z2132,Z2791⟩,⟨⟨(R Z1025 u5 5),Z4074,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1579,Z2276,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u57 Z3123 57),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1635 u128 128),(R Z2325 u125 125)⟩,⟨⟨Z510,Z3432,Z510,Z510⟩,(R u121 Z1258 121),Z1820,Z2557⟩,⟨⟨(R u70 Z679 70),Z3735,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u7 Z1977 7),Z2700⟩,⟨⟨Z884,Z4025,Z884,Z884⟩,Z1513,Z2183,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3257,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4113,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1681 65),Z2363⟩,⟨⟨Z555,Z3545,Z555,Z555⟩,Z1306,Z1847,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,Z2040,(R Z2748 u125 125)⟩,⟨⟨Z929,Z4044,Z929,Z929⟩,Z1533,(R Z2220 u123 123),(R u64 Z2861 64)⟩⟩,⟨⟨⟨Z433,Z3317,Z433,Z433⟩,⟨(R Z1184 u8 8),Z4131,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1722,Z2401⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,(R Z1348 u59 59),Z1889,(R u51 Z2651 51)⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R u121 Z2096 121),Z2770⟩,⟨⟨Z992,Z4061,Z992,Z992⟩,Z1564,Z2253,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3355,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨Z1216,Z4150,Z1216,Z1216⟩,(R u51 Z1752 51),(R u57 Z2493 57)⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1378,(R u70 Z1938 70),Z2667⟩,⟨⟨Z847,Z3879,Z847,Z847⟩,Z1485,(R Z2141 u58 58),Z2796⟩,⟨⟨Z1035,Z4078,Z1035,Z1035⟩,Z1584,Z2285,(R (R Z3076 u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3102 u122 122) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1595,Z2302⟩,⟨⟨Z478,Z3378,Z478,Z478⟩,⟨(R u57 Z1229 57),Z4160,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1773,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1383,(R u70 Z1947 70),Z2688⟩,⟨⟨Z860,Z3884,Z860,Z860⟩,Z1492,Z2156,Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3204,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4101,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,Z2334⟩,⟨⟨(R Z522 u67 67),Z3446,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1274,Z1830,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1405,(R u71 Z1994 71),Z2725⟩,⟨⟨(R Z895 u66 66),Z4032,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1519,(R Z2194 u59 59),Z2840⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z3263 u123 123) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4119,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,(R Z2377 u112 112)⟩,⟨⟨Z564,Z3566,Z564,Z564⟩,(R Z1319 u122 122),Z1852,(R u51 Z2604 51)⟩,⟨⟨Z735,Z3805,Z735,Z735⟩,Z1421,Z2064,Z2754⟩,⟨⟨Z951,Z4049,Z951,Z951⟩,Z1540,Z2226,Z2888⟩⟩,⟨⟨⟨Z450,Z3323,Z450,Z450⟩,⟨Z1194,Z4137,Z1194,Z1194⟩,Z1731,Z2422⟩,⟨⟨(R Z602 u5 5),Z3610,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1356,(R Z1901 u69 69),(R u51 Z2656 51)⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,(R u121 Z2106 121),Z2783⟩,⟨⟨Z1001,Z4066,Z1001,Z1001⟩,Z1570,Z2264,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z3110 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1054 u69 69),Z4088,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,Z2307⟩,⟨⟨Z490,Z3385,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1795 u67 67) u115 115),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z667 70),Z3716,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,Z1952,Z2692⟩,⟨⟨Z872,Z4018,Z872,Z872⟩,Z1500,(R Z2166 u122 122),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3209 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),(R (R Z4105 u48 48) u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,(R Z1293 u58 58),Z1836,Z2573⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,(R u71 Z2002 71),Z2733⟩,⟨⟨(R u51 Z902 51),Z4036,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1525,Z2201,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u64 Z3269 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1704,Z2382⟩,⟨⟨Z569,Z3572,Z569,Z569⟩,Z1330,(R Z1874 u5 5),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z771,Z3829,Z771,Z771⟩,Z1426,(R u57 Z2074 57),Z2760⟩,⟨⟨Z976,Z4053,Z976,Z976⟩,Z1547,Z2233,Z2898⟩⟩,⟨⟨⟨Z457,Z3333,Z457,Z457⟩,⟨Z1202,(R (R Z4142 u48 48) u112 112),Z1202,Z1202⟩,(R Z1742 u66 66),(R Z2429 u112 112)⟩,⟨⟨Z616,Z3644,Z616,Z616⟩,(R Z1371 u123 123),(R u6 Z1909 6),Z2660⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),Z2117,Z2787⟩,⟨⟨Z1013,Z4070,Z1013,Z1013⟩,Z1575,(R Z2272 u112 112),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z3117 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1069 6),Z4092,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1625,Z2315⟩,⟨⟨Z504,Z3415,Z504,Z504⟩,(R u121 Z1252 121),Z1799,(R Z2537 u115 115)⟩,⟨⟨(R u70 Z674 70),Z3722,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u7 Z1973 7),(R Z2696 u115 115)⟩,⟨⟨Z878,Z4022,Z878,Z878⟩,Z1510,Z2170,(R u51 Z2817 51)⟩⟩,⟨⟨⟨Z368,(R u64 Z3220 64),Z368,Z368⟩,⟨(R u7 Z1118 7),Z4110,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),Z2360⟩,⟨⟨Z552,Z3515,Z552,Z552⟩,Z1297,Z1841,Z2583⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1413,Z2011,Z2742⟩,⟨⟨(R u51 Z916 51),(R (R Z4040 u48 48) u112 112),(R u51 Z916 51),(R u51 Z916 51)⟩,Z1530,Z2214,(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z424,(R u64 Z3277 64),Z424,Z424⟩,⟨Z1158,Z4128,Z1158,Z1158⟩,(R Z1715 u2 2),Z2396⟩,⟨⟨Z577,Z3578,Z577,Z577⟩,(R Z1345 u59 59),Z1883,(R u51 Z2648 51)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z3837,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1453,(R u57 Z2081 57),Z2766⟩,⟨⟨Z984,Z4058,Z984,Z984⟩,Z1561,Z2243,(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R Z1212 u72 72),(R (R Z4146 u48 48) u112 112),(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1746,(R Z2433 u112 112)⟩,⟨⟨Z625,Z3658,Z625,Z625⟩,Z1375,(R u6 Z1924 6),Z2664⟩,⟨⟨(R u65 Z837 65),Z3876,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,Z2135,Z2792⟩,⟨⟨(R Z1027 u5 5),Z4075,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,Z2277,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u57 Z3124 57),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1089 70),Z4097,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1636 u128 128),(R Z2326 u125 125)⟩,⟨⟨Z512,Z3433,Z512,Z512⟩,(R u121 Z1260 121),Z1823,(R Z2562 u58 58)⟩,⟨⟨Z682,Z3737,Z682,Z682⟩,Z1395,(R u7 Z1978 7),Z2707⟩,⟨⟨Z886,Z4027,Z886,Z886⟩,Z1514,Z2185,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),Z4114,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z556,Z3547,Z556,Z556⟩,Z1307,Z1848,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3791,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,Z2043,(R Z2750 u125 125)⟩,⟨⟨Z935,Z4045,Z935,Z935⟩,Z1534,(R Z2221 u123 123),(R u64 Z2868 64)⟩⟩,⟨⟨⟨Z434,Z3318,Z434,Z434⟩,⟨(R Z1187 u8 8),(R (R Z4132 u48 48) u112 112),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1724,(R Z2406 u48 48)⟩,⟨⟨Z590,Z3593,Z590,Z590⟩,Z1349,Z1890,(R u51 Z2652 51)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1459,(R u121 Z2098 121),Z2771⟩,⟨⟨Z994,Z4062,Z994,Z994⟩,Z1565,Z2257,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3372,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u51 Z1754 51),(R u57 Z2496 57)⟩,⟨⟨(R Z631 u69 69),Z3689,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1379,(R u70 Z1940 70),Z2684⟩,⟨⟨Z849,Z3880,Z849,Z849⟩,Z1486,(R Z2143 u58 58),Z2797⟩,⟨⟨Z1037,Z4079,Z1037,Z1037⟩,Z1585,Z2297,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3103 u123 123) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,(R u64 Z1597 64),Z2303⟩,⟨⟨Z480,Z3380,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4161,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1774,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3712,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R u70 Z1949 70),Z2689⟩,⟨⟨Z863,Z4015,Z863,Z863⟩,Z1493,Z2158,Z2804⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨(R Z524 u67 67),Z3486,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1283,Z1833,Z2568⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,(R u71 Z1997 71),Z2727⟩,⟨⟨(R Z896 u66 66),Z4033,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1520,(R Z2195 u59 59),Z2841⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u64 Z3265 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4120,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1695,(R Z2378 u112 112)⟩,⟨⟨Z565,Z3568,Z565,Z565⟩,(R Z1320 u122 122),Z1860,(R u51 Z2610 51)⟩,⟨⟨Z739,Z3806,Z739,Z739⟩,Z1422,(R u57 Z2067 57),Z2755⟩,⟨⟨Z954,Z4050,Z954,Z954⟩,Z1541,Z2227,Z2889⟩⟩,⟨⟨⟨Z451,Z3327,Z451,Z451⟩,⟨Z1196,Z4138,Z1196,Z1196⟩,Z1733,Z2424⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,Z1360,(R Z1902 u69 69),(R u51 Z2657 51)⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,(R u121 Z2107 121),Z2784⟩,⟨⟨Z1002,Z4067,Z1002,Z1002⟩,Z1571,Z2265,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z3111 57),Z141,Z141⟩,⟨(R Z1056 u69 69),Z4089,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1618,Z2309⟩,⟨⟨Z493,Z3386,Z493,Z493⟩,⟨(R u121 Z1246 121),Z4165,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R Z1796 u67 67) u115 115),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z668 70),Z3718,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,Z1958,Z2693⟩,⟨⟨Z873,Z4019,Z873,Z873⟩,Z1505,(R Z2167 u122 122),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3210 u122 122) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4106,Z1105,Z1105⟩,(R u1 Z1659 1),Z2346⟩,⟨⟨Z529,Z3509,Z529,Z529⟩,(R Z1294 u58 58),Z1837,Z2574⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1410,(R u71 Z2003 71),Z2736⟩,⟨⟨(R u51 Z905 51),Z4037,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1526,Z2203,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u64 Z3271 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),(R (R Z4124 u48 48) u112 112),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1705,Z2393⟩,⟨⟨Z571,Z3574,Z571,Z571⟩,Z1336,(R Z1875 u5 5),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z777,Z3830,Z777,Z777⟩,Z1428,(R u57 Z2076 57),Z2761⟩,⟨⟨Z977,Z4054,Z977,Z977⟩,Z1552,Z2237,Z2901⟩⟩,⟨⟨⟨Z459,Z3335,Z459,Z459⟩,⟨Z1204,(R (R Z4143 u48 48) u112 112),Z1204,Z1204⟩,(R Z1743 u66 66),(R Z2430 u112 112)⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,(R Z1372 u123 123),(R u6 Z1912 6),Z2661⟩,⟨⟨(R u65 Z832 65),Z3873,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),Z2119,Z2788⟩,⟨⟨Z1019,Z4072,Z1019,Z1019⟩,Z1576,(R Z2274 u112 112),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u57 Z3118 57),Z187,Z187⟩,⟨(R u6 Z1071 6),Z4093,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,Z2317⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,(R u121 Z1255 121),Z1800,Z2541⟩,⟨⟨(R u70 Z676 70),Z3724,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u7 Z1974 7),(R Z2697 u115 115)⟩,⟨⟨Z880,Z4023,Z880,Z880⟩,Z1511,Z2179,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u64 Z3221 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4111,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),Z2361⟩,⟨⟨Z553,Z3519,Z553,Z553⟩,Z1300,Z1843,Z2586⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1414,(R (R Z2035 u8 8) u48 48),Z2745⟩,⟨⟨Z925,Z4041,Z925,Z925⟩,Z1531,(R Z2217 u123 123),(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z425,(R u64 Z3279 64),Z425,Z425⟩,⟨Z1163,Z4129,Z1163,Z1163⟩,Z1720,Z2398⟩,⟨⟨Z578,Z3579,Z578,Z578⟩,(R Z1346 u59 59),Z1884,(R u51 Z2649 51)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z3839,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1455,(R u57 Z2083 57),Z2767⟩,⟨⟨Z988,Z4059,Z988,Z988⟩,Z1562,Z2251,Z2908⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3351,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R Z1213 u72 72),Z4148,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1748,Z2488⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1376,(R u6 Z1925 6),Z2665⟩,⟨⟨Z840,Z3877,Z840,Z840⟩,Z1482,(R Z2138 u58 58),Z2793⟩,⟨⟨Z1032,Z4076,Z1032,Z1032⟩,Z1582,Z2281,(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3158,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1091 70),Z4098,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1637 u128 128),(R Z2327 u125 125)⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,(R u121 Z1261 121),Z1824,(R Z2563 u58 58)⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,Z1402,(R u71 Z1988 71),Z2710⟩,⟨⟨Z889,Z4028,Z889,Z889⟩,Z1516,Z2188,Z2834⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),(R (R Z4115 u48 48) u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1684 65),Z2372⟩,⟨⟨Z557,Z3548,Z557,Z557⟩,Z1312,Z1849,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3792,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2049,(R Z2751 u125 125)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4046,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1535,(R Z2222 u123 123),(R u64 Z2873 64)⟩⟩,⟨⟨⟨Z437,Z3319,Z437,Z437⟩,⟨Z1190,Z4133,Z1190,Z1190⟩,Z1725,Z2419⟩,⟨⟨Z596,Z3596,Z596,Z596⟩,Z1350,Z1892,(R u51 Z2653 51)⟩,⟨⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,(R u121 Z2100 121),Z2780⟩,⟨⟨Z998,Z4063,Z998,Z998⟩,Z1566,Z2258,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3373,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u57 Z1223 57),Z4152,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u51 Z1760 51),(R u57 Z2497 57)⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,Z1380,(R u70 Z1941 70),Z2685⟩,⟨⟨Z854,Z3881,Z854,Z854⟩,Z1487,Z2145,Z2800⟩,⟨⟨Z1039,Z4080,Z1039,Z1039⟩,Z1586,Z2299,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447209 ok2447209)
